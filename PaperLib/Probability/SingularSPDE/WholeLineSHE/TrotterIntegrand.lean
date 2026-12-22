module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildSemiflow
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterGrid
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall

/-!
# Discrete Trotter Walsh Integrand and Step Bounds

This module defines the discrete space-time Trotter Walsh integrand `trotterWalshIntegrand`,
proves its joint measurability and $I_k$-partition identity, and establishes the per-step $L^2$
bounds used for discretization error estimates and Volterra contraction arguments.

## Main declarations

* `trotterIdxTime`, `trotterWalshIntegrand`: clamped discrete grid time and cell-averaged Walsh
  integrand.
* `measurable_trotterWalshIntegrand`, `trotterWalshIntegrand_step_le`, `hcont_step_le`:
  measurability and weighted per-step second-moment estimates.
* `lintegral_triple_sub_sq_le`, `lintegral_time_partition_eq`: Tonelli $L^2$ splitting helpers.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section TrotterDiscretizationHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

public lemma measurable_lineHeatKernel_sub_const {α r : ℝ} (x : ℝ) :
    Measurable (fun y : ℝ ↦ lineHeatKernel α r (x - y)) :=
  (measurable_lineHeatKernel α).comp
    (measurable_const.prodMk (measurable_const.sub measurable_id))

public lemma continuous_lineHeatKernel_sub_const {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (x : ℝ) :
    Continuous (fun y : ℝ ↦ lineHeatKernel α r (x - y)) := by
  have heq : (fun y : ℝ ↦ lineHeatKernel α r (x - y)) =
      fun y ↦ (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - y) ^ 2) / (2 * α * r)) :=
    funext fun y ↦ lineHeatKernel_of_pos hα hr (x - y)
  rw [heq]; fun_prop

/-- Time grid point $t_k = \min(k \Delta t, T)$ viewed as an element of $[0, T]$. -/
@[expose] public noncomputable def trotterIdxTime {T : ℝ} (hT : 0 < T) (N k : ℕ) : Icc (0 : ℝ) T :=
  ⟨min (trotterTime T N k) T, le_min (trotterTime_nonneg hT N k) hT.le, min_le_right _ _⟩

public lemma trotterIdxTime_val {T : ℝ} (hT : 0 < T) {N k : ℕ} (hk : k ≤ N + 1) :
    (trotterIdxTime hT N k).val = trotterTime T N k :=
  min_eq_left (trotterTime_le_T hT hk)

/-- Cell-averaged space-time Trotter Walsh integrand approximating `lineSheMildIntegrand`. -/
@[expose] public noncomputable def trotterWalshIntegrand (T α lam : ℝ) (N m : ℕ)
    (V : ℕ → Ω × ℝ → ℝ) (x : ℝ) (z : ℝ × ℝ) (om : Ω) : ℝ :=
  ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
    trotterKernel T N k j z * ((lam / trotterH T N) *
      ∫ y in trotterCell T N j,
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * V k (om, y))

/-- Joint measurability of the discrete Trotter Walsh integrand on `(ℝ × ℝ) × Ω`. -/
public lemma measurable_trotterWalshIntegrand {T α lam : ℝ} (N m : ℕ)
    {V : ℕ → Ω × ℝ → ℝ} (hVm : ∀ k < m, Measurable (V k)) (x : ℝ) :
    Measurable (Function.uncurry (trotterWalshIntegrand T α lam N m V x)) := by
  change Measurable (fun p : (ℝ × ℝ) × Ω ↦
    ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
      trotterKernel T N k j p.1 * ((lam / trotterH T N) *
        ∫ y in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * V k (p.2, y)))
  refine Finset.measurable_sum _ fun k hk ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hk_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ trotterKernel T N k j p.1) := by
    have h1 : Measurable (trotterKernel T N k j) := by
      have heq : trotterKernel T N k j =
          (Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j).indicator
            (fun _ ↦ (1 : ℝ)) := funext fun z ↦ trotterKernel_def T N k j z
      rw [heq]
      exact measurable_const.indicator
        (measurableSet_Ioc.prod (by rw [trotterCell_def]; exact measurableSet_Ioc))
    exact h1.comp measurable_fst
  have hA_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ (lam / trotterH T N) *
      ∫ y in trotterCell T N j,
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * V k (p.2, y)) := by
    have hprod : Measurable (fun q : Ω × ℝ ↦
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - q.2) * V k q) :=
      ((measurable_lineHeatKernel_sub_const x).comp measurable_snd).mul
        (hVm k (Finset.mem_range.mp hk))
    exact measurable_const.mul ((measurable_integral_right
      (ν := volume.restrict (trotterCell T N j)) hprod).comp measurable_snd)
  exact hk_m.mul hA_m

omit mΩ in
/-- On the time slice $(t_k, t_{k+1}]$, `trotterWalshIntegrand` reduces to its $k$-th spatial
cell-average sum. -/
public lemma trotterWalshIntegrand_eq_on_Ioc {T α lam : ℝ} (hT : 0 < T) (N m : ℕ)
    (V : ℕ → Ω × ℝ → ℝ) (x : ℝ) {k : ℕ} (hkm : k < m) {s : ℝ}
    (hs : s ∈ Ioc (trotterTime T N k) (trotterTime T N (k + 1))) (y : ℝ) (om : Ω) :
    trotterWalshIntegrand T α lam N m V x (s, y) om =
      ∑ j : Fin (2 * (N + 1)), (trotterCell T N j).indicator (fun _ ↦
        (lam / trotterH T N) * ∫ y' in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
            V k (om, y')) y := by
  have hdt_pos : 0 < trotterDt T N := trotterDt_pos hT N
  dsimp only [trotterWalshIntegrand]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hy : y ∈ trotterCell T N j
    · rw [indicator_of_mem hy, trotterKernel_def,
        indicator_of_mem (Set.mk_mem_prod hs hy), one_mul]
    · have hn : (s, y) ∉
          Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j :=
        fun hm ↦ hy hm.2
      rw [indicator_of_notMem hy, trotterKernel_def, indicator_of_notMem hn, zero_mul]
  · intro k' _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hn : s ∉ Ioc (trotterTime T N k') (trotterTime T N (k' + 1)) := by
      intro hmem
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : trotterTime T N (k' + 1) ≤ trotterTime T N k := by
          rw [trotterTime_def, trotterTime_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hdt_pos.le
        linarith [hs.1, hmem.2]
      · have hle : trotterTime T N (k + 1) ≤ trotterTime T N k' := by
          rw [trotterTime_def, trotterTime_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hdt_pos.le
        linarith [hs.2, hmem.1]
    rw [trotterKernel_eq_zero_of_notMem_Ioc N k' j hn, zero_mul]
  · intro hn; exact (hn (Finset.mem_range.mpr hkm)).elim

omit mΩ in
/-- The discrete Trotter Walsh integrand vanishes strictly after time $t_m$. -/
public lemma trotterWalshIntegrand_eq_zero_of_gt {T α lam : ℝ} (hT : 0 < T) (N m : ℕ)
    (V : ℕ → Ω × ℝ → ℝ) (x : ℝ) {s : ℝ} (hgt : trotterTime T N m < s) (y : ℝ) (om : Ω) :
    trotterWalshIntegrand T α lam N m V x (s, y) om = 0 := by
  have hdt_pos : 0 < trotterDt T N := trotterDt_pos hT N
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hk1 : trotterTime T N (k + 1) ≤ trotterTime T N m := by
    rw [trotterTime_def, trotterTime_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hk) hdt_pos.le
  rw [trotterKernel_eq_zero_of_notMem_Ioc N k j (fun h ↦ not_lt.mpr (h.2.trans hk1) hgt),
    zero_mul]

/-- Per-step exponentially weighted $L^2$ bound for the discrete Trotter Walsh integrand on
$(t_k, t_{k+1}] \times S_y$. -/
public lemma trotterWalshIntegrand_step_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T) {N m k : ℕ} (hmT : m ≤ N + 1) (hkm : k < m)
    {V : ℕ → Ω × ℝ → ℝ} (hVk_m : Measurable (V k)) (x : ℝ)
    {w Bfac : ℝ} (hw : 0 ≤ w) (hBfac : 0 ≤ Bfac) {S_y : Set ℝ}
    (hV_bd : ∀ j : Fin (2 * (N + 1)), (trotterCell T N j ∩ S_y).Nonempty →
      ∀ y' ∈ trotterCell T N j, MemLp (fun om ↦ V k (om, y')) 2 μ ∧
        ∫ om, V k (om, y') ^ 2 ∂μ ≤ Bfac * Real.exp (w * |y'|)) :
    ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y in S_y, ∫⁻ om,
        ENNReal.ofReal (trotterWalshIntegrand T α lam N m V x (s, y) om ^ 2) ∂μ ≤
      ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
        Real.exp (w * |x|) * (trotterDt T N / √(trotterTime T N m - trotterTime T N k))) := by
  let Δt : ℝ := trotterDt T N
  let h : ℝ := trotterH T N
  have hdt_pos : 0 < Δt := trotterDt_pos hT N
  have hh_pos : 0 < h := trotterH_pos hT N
  have hr : 0 < trotterTime T N m - trotterTime T N k := by
    rw [trotterTime_sub N m k hkm.le]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) hdt_pos
  have hrT : trotterTime T N m - trotterTime T N k ≤ T := by
    have := trotterTime_le_T hT hmT; have := trotterTime_nonneg hT N k; linarith
  let Ak : Fin (2 * (N + 1)) → Ω → ℝ := fun j om ↦
    ∫ y' in trotterCell T N j,
      lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') * V k (om, y')
  have hKm : Measurable (fun p : Ω × ℝ ↦
      lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - p.2) * V k p) :=
    ((measurable_lineHeatKernel_sub_const x).comp measurable_snd).mul hVk_m
  have hcell_om : ∀ j : Fin (2 * (N + 1)), (trotterCell T N j ∩ S_y).Nonempty →
      ∫⁻ om, ENNReal.ofReal (((lam / h) * Ak j om) ^ 2) ∂μ ≤
      ENNReal.ofReal ((lam ^ 2 / h) * ∫ y' in trotterCell T N j,
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
          (Bfac * Real.exp (w * |y'|))) := fun j hne ↦ by
    have hdouble : ∫⁻ om, (∫⁻ y' in trotterCell T N j, ENNReal.ofReal
        ((lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
          V k (om, y')) ^ 2)) ∂μ ≤
        ENNReal.ofReal (∫ y' in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
            (Bfac * Real.exp (w * |y'|))) := by
      rw [lintegral_lintegral_swap (hKm.pow_const 2).ennreal_ofReal.aemeasurable]
      have hin : ∀ y' ∈ trotterCell T N j,
          ∫⁻ om, ENNReal.ofReal ((lineHeatKernel α (trotterTime T N m - trotterTime T N k)
            (x - y') * V k (om, y')) ^ 2) ∂μ ≤
          ENNReal.ofReal (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
            (Bfac * Real.exp (w * |y'|))) := fun y' hy' ↦ by
        have hcongr : (∫⁻ om, ENNReal.ofReal
            ((lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
              V k (om, y')) ^ 2) ∂μ) =
            ∫⁻ om, ENNReal.ofReal
              (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                V k (om, y') ^ 2) ∂μ := lintegral_congr fun _ ↦ by congr 1; ring
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
          ((hV_bd j hne y' hy').1.integrable_sq.const_mul _) (.of_forall fun _ ↦ by positivity),
          integral_const_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hV_bd j hne y' hy').2 (sq_nonneg _))
      calc _ ≤ ∫⁻ y' in trotterCell T N j, ENNReal.ofReal
            (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
              (Bfac * Real.exp (w * |y'|))) :=
          setLIntegral_mono_ae' (by rw [trotterCell_def]; exact measurableSet_Ioc) (.of_forall hin)
        _ = ENNReal.ofReal (∫ y' in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                (Bfac * Real.exp (w * |y'|))) := by
            have hint : IntegrableOn (fun y' ↦
                lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                  (Bfac * Real.exp (w * |y'|))) (trotterCell T N j) := by
              have h1 := ((integrable_lineHeatKernel_sq_mul_exp_abs hα hr w x).const_mul
                Bfac).integrableOn (s := trotterCell T N j)
              exact h1.congr_fun (fun _ _ ↦ by ring)
                (by rw [trotterCell_def]; exact measurableSet_Ioc)
            exact (ofReal_integral_eq_lintegral_ofReal hint
              (.of_forall fun _ ↦ by positivity)).symm
    have hae_fin : ∀ᵐ om ∂μ, ∫⁻ y' in trotterCell T N j, ENNReal.ofReal
        ((lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
          V k (om, y')) ^ 2) < ∞ :=
      ae_lt_top (Measurable.lintegral_prod_right' (hKm.pow_const 2).ennreal_ofReal)
        (hdouble.trans_lt ENNReal.ofReal_lt_top).ne
    have hpt : ∀ᵐ om ∂μ, ENNReal.ofReal (((lam / h) * Ak j om) ^ 2) ≤
        ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ y' in trotterCell T N j, ENNReal.ofReal
          ((lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
            V k (om, y')) ^ 2) := by
      filter_upwards [hae_fin] with om hfin
      have hsq_int : IntegrableOn (fun y' ↦
          (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
            V k (om, y')) ^ 2) (trotterCell T N j) := by
        refine ⟨((hKm.pow_const 2).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
        exact hfin
      have hcs := (sq_setIntegral_Ioc_le (a := trotterCellLeft T N j)
        (b := trotterCellLeft T N j + h) (by linarith)
        (f := fun y' ↦ lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
          V k (om, y'))
        (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (by simpa only [trotterCell_def] using hsq_int)).2
      rw [add_sub_cancel_left] at hcs
      have hmul : ((lam / h) * Ak j om) ^ 2 ≤ (lam ^ 2 / h) * ∫ y' in trotterCell T N j,
          (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
            V k (om, y')) ^ 2 := by
        calc ((lam / h) * Ak j om) ^ 2 = (lam / h) ^ 2 * Ak j om ^ 2 := by ring
          _ ≤ (lam / h) ^ 2 * (h * ∫ y' in trotterCell T N j,
                (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
                  V k (om, y')) ^ 2) := mul_le_mul_of_nonneg_left
                (by simpa only [Ak, trotterCell_def] using hcs) (sq_nonneg _)
          _ = (lam ^ 2 / h) * ∫ y' in trotterCell T N j,
                (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
                  V k (om, y')) ^ 2 := by field_simp [hh_pos.ne']
      refine (ENNReal.ofReal_le_ofReal hmul).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hsq_int
        (.of_forall fun _ ↦ sq_nonneg _)]
    calc _ ≤ ∫⁻ om, (ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ y' in trotterCell T N j, ENNReal.ofReal
              ((lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
                V k (om, y')) ^ 2)) ∂μ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (lam ^ 2 / h) * ∫⁻ om, (∫⁻ y' in trotterCell T N j, ENNReal.ofReal
              ((lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') *
                V k (om, y')) ^ 2)) ∂μ :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right'
              (hKm.pow_const 2).ennreal_ofReal)
      _ ≤ ENNReal.ofReal (lam ^ 2 / h) * ENNReal.ofReal (∫ y' in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                (Bfac * Real.exp (w * |y'|))) := mul_le_mul_of_nonneg_left hdouble zero_le
      _ = ENNReal.ofReal ((lam ^ 2 / h) * ∫ y' in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                (Bfac * Real.exp (w * |y'|))) := (ENNReal.ofReal_mul (by positivity)).symm
  have hy_step : ∀ s ∈ Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
      ∫⁻ y in S_y, ∫⁻ om,
        ENNReal.ofReal (trotterWalshIntegrand T α lam N m V x (s, y) om ^ 2) ∂μ ≤
      ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
        Real.exp (w * |x|) / √(trotterTime T N m - trotterTime T N k)) := fun s hs ↦ by
    have hcongr_y : ∀ y : ℝ, ∫⁻ om,
          ENNReal.ofReal (trotterWalshIntegrand T α lam N m V x (s, y) om ^ 2) ∂μ =
        ∑ j : Fin (2 * (N + 1)), (trotterCell T N j).indicator
          (fun _ ↦ ∫⁻ om, ENNReal.ofReal (((lam / h) * Ak j om) ^ 2) ∂μ) y := fun y ↦ by
      by_cases hy : ∃ j₀ : Fin (2 * (N + 1)), y ∈ trotterCell T N j₀
      · rcases hy with ⟨j₀, hj₀⟩
        have h1 : ∀ om, trotterWalshIntegrand T α lam N m V x (s, y) om =
            (lam / h) * Ak j₀ om := fun om ↦ by
          rw [trotterWalshIntegrand_eq_on_Ioc hT N m V x hkm hs y om,
            Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem
              (Set.disjoint_left.mp (trotterCell_pairwiseDisjoint hT N hne.symm) hj₀) _)
              (fun hn ↦ (hn (Finset.mem_univ _)).elim), indicator_of_mem hj₀]
        simp_rw [h1]
        rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem
          (Set.disjoint_left.mp (trotterCell_pairwiseDisjoint hT N hne.symm) hj₀) _)
          (fun hn ↦ (hn (Finset.mem_univ _)).elim), indicator_of_mem hj₀]
      · have h1 : ∀ om, trotterWalshIntegrand T α lam N m V x (s, y) om = 0 := fun om ↦ by
          rw [trotterWalshIntegrand_eq_on_Ioc hT N m V x hkm hs y om]
          exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ hy ⟨j, hj⟩) _
        simp_rw [h1]
        rw [Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ hy ⟨j, hj⟩) _]
        simp
    simp_rw [hcongr_y]
    rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator
      (by rw [trotterCell_def]; exact measurableSet_Ioc)]
    have hterm_le : ∀ j : Fin (2 * (N + 1)),
        ∫⁻ y in S_y, (trotterCell T N j).indicator
          (fun _ ↦ ∫⁻ om, ENNReal.ofReal (((lam / h) * Ak j om) ^ 2) ∂μ) y ≤
        ENNReal.ofReal (lam ^ 2 * ∫ y' in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
            (Bfac * Real.exp (w * |y'|))) := fun j ↦ by
      rw [setLIntegral_indicator (by rw [trotterCell_def]; exact measurableSet_Ioc),
        setLIntegral_const]
      by_cases hne : (trotterCell T N j ∩ S_y).Nonempty
      · have hvol : volume (trotterCell T N j ∩ S_y) ≤ ENNReal.ofReal h := by
          calc volume (trotterCell T N j ∩ S_y) ≤ volume (trotterCell T N j) :=
                measure_mono inter_subset_left
            _ = ENNReal.ofReal h := by
                rw [trotterCell_def, Real.volume_Ioc, add_sub_cancel_left]
        calc (∫⁻ om, ENNReal.ofReal (((lam / h) * Ak j om) ^ 2) ∂μ) *
                volume (trotterCell T N j ∩ S_y)
            ≤ ENNReal.ofReal ((lam ^ 2 / h) * ∫ y' in trotterCell T N j,
                  lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                    (Bfac * Real.exp (w * |y'|))) * ENNReal.ofReal h :=
              mul_le_mul' (hcell_om j hne) hvol
          _ = ENNReal.ofReal (lam ^ 2 * ∫ y' in trotterCell T N j,
                lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                  (Bfac * Real.exp (w * |y'|))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [mul_right_comm, div_mul_cancel₀ _ hh_pos.ne']
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, mul_zero]; exact zero_le
    calc ∑ j : Fin (2 * (N + 1)), ∫⁻ y in S_y, (trotterCell T N j).indicator
            (fun _ ↦ ∫⁻ om, ENNReal.ofReal (((lam / h) * Ak j om) ^ 2) ∂μ) y
        ≤ ∑ j : Fin (2 * (N + 1)), ENNReal.ofReal (lam ^ 2 * ∫ y' in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
              (Bfac * Real.exp (w * |y'|))) := Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ENNReal.ofReal (lam ^ 2 * ∑ j : Fin (2 * (N + 1)), ∫ y' in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
              (Bfac * Real.exp (w * |y'|))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (sq_nonneg _)
            (setIntegral_nonneg (by rw [trotterCell_def]; exact measurableSet_Ioc)
              fun _ _ ↦ by positivity)), Finset.mul_sum]
      _ ≤ ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp (w * |x|) / √(trotterTime T N m - trotterTime T N k)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hint_w : Integrable (fun y' : ℝ ↦
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                (Bfac * Real.exp (w * |y'|))) :=
            ((integrable_lineHeatKernel_sq_mul_exp_abs hα hr w x).const_mul Bfac).congr
              (.of_forall fun _ ↦ by ring)
          have hsum_le : ∑ j : Fin (2 * (N + 1)), ∫ y' in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 *
                (Bfac * Real.exp (w * |y'|)) ≤
              Bfac * ∫ y' : ℝ, lineHeatKernel α
                (trotterTime T N m - trotterTime T N k) (x - y') ^ 2 * Real.exp (w * |y'|) := by
            rw [← integral_biUnion_finset (s := fun j ↦ trotterCell T N j) Finset.univ
              (fun j _ ↦ by rw [trotterCell_def]; exact measurableSet_Ioc)
              (fun j₁ _ j₂ _ hne ↦ trotterCell_pairwiseDisjoint hT N hne)
              (fun j _ ↦ hint_w.integrableOn)]
            refine (setIntegral_le_integral hint_w (.of_forall fun _ ↦ by positivity)).trans
              (le_of_eq ?_)
            rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
          have hker := integral_lineHeatKernel_sq_mul_exp_abs_le hα hr hw x
          have hkerT : (Real.exp (w ^ 2 * α * (trotterTime T N m - trotterTime T N k) / 4) /
              √(Real.pi * α * (trotterTime T N m - trotterTime T N k))) * Real.exp (w * |x|) ≤
              (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) /
                √(trotterTime T N m - trotterTime T N k) := by
            calc Real.exp (w ^ 2 * α * (trotterTime T N m - trotterTime T N k) / 4) /
                    √(Real.pi * α * (trotterTime T N m - trotterTime T N k)) * Real.exp (w * |x|)
                = (Real.exp (w ^ 2 * α * (trotterTime T N m - trotterTime T N k) / 4) /
                    √(Real.pi * α)) * Real.exp (w * |x|) /
                    √(trotterTime T N m - trotterTime T N k) := by
                  rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]; ring
              _ ≤ (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) /
                    √(trotterTime T N m - trotterTime T N k) := by gcongr
          calc lam ^ 2 * ∑ j : Fin (2 * (N + 1)), _
              ≤ lam ^ 2 * (Bfac * ((Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
                  Real.exp (w * |x|) / √(trotterTime T N m - trotterTime T N k))) :=
                mul_le_mul_of_nonneg_left (hsum_le.trans
                  (mul_le_mul_of_nonneg_left (hker.trans hkerT) hBfac)) (sq_nonneg _)
            _ = _ := by ring
  calc ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y in S_y, ∫⁻ om,
          ENNReal.ofReal (trotterWalshIntegrand T α lam N m V x (s, y) om ^ 2) ∂μ
      ≤ ∫⁻ _s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp (w * |x|) / √(trotterTime T N m - trotterTime T N k)) :=
        setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hy_step)
    _ = ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
          Real.exp (w * |x|) * (Δt / √(trotterTime T N m - trotterTime T N k))) := by
        rw [setLIntegral_const, Real.volume_Ioc, trotterTime_succ, add_sub_cancel_left,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Per-step exponentially weighted $L^2$ bound for the continuous mild SHE integrand
`lineSheMildIntegrand` on $(t_k, t_{k+1}] \times S_y$. -/
public lemma hcont_step_le {μ : Measure Ω}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T) {N m k : ℕ} (hmT : m ≤ N + 1) (hkm : k < m)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {x : ℝ}
    {C c w Bfac : ℝ} (hw : 0 ≤ w) (hBfac : 0 ≤ Bfac) {S_y : Set ℝ} (hSm : MeasurableSet S_y)
    (hZ_bd : ∀ (t : Icc (0 : ℝ) T) (y : ℝ), MemLp (fun om ↦ Z om t y) 2 μ ∧
      ∫ om, Z om t y ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    (hy_w : ∀ y ∈ S_y, C * Real.exp (c * |y|) ≤ Bfac * Real.exp (w * |y|)) :
    let tm : Icc (0 : ℝ) T := trotterIdxTime hT N m
    ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y in S_y, ∫⁻ om,
        ENNReal.ofReal (lineSheMildIntegrand α lam Z tm x (s, y) om ^ 2) ∂μ ≤
      ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
        Real.exp (w * |x|) * ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          (√(trotterTime T N m - s))⁻¹) := by
  intro tm
  have htm_val : tm.val = trotterTime T N m := trotterIdxTime_val hT hmT
  have hdt_pos : 0 < trotterDt T N := trotterDt_pos hT N
  have hk1_le : trotterTime T N (k + 1) ≤ trotterTime T N m := by
    rw [trotterTime_def, trotterTime_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hdt_pos.le
  have hpt_s : ∀ᵐ s ∂(volume.restrict (Ioc (trotterTime T N k) (trotterTime T N (k + 1)))),
      ∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (lineSheMildIntegrand α lam Z tm x (s, y) om ^ 2) ∂μ ≤
      ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
        Real.exp (w * |x|) * (√(trotterTime T N m - s))⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ trotterTime T N m from
        ae_iff.mpr (by simp))] with s hs hne
    have hs_pos : 0 < s := (trotterTime_nonneg hT N k).trans_lt hs.1
    have hs_le : s ≤ trotterTime T N m := hs.2.trans hk1_le
    have hts : 0 < trotterTime T N m - s := sub_pos.mpr (lt_of_le_of_ne hs_le hne)
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs_pos.le, hs_le.trans (trotterTime_le_T hT hmT)⟩
    let st : Icc (0 : ℝ) T := ⟨s, hsT⟩
    have hy_in : ∀ y ∈ S_y,
        ∫⁻ om, ENNReal.ofReal (lineSheMildIntegrand α lam Z tm x (s, y) om ^ 2) ∂μ ≤
        ENNReal.ofReal (lam ^ 2 * Bfac *
          (lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2 * Real.exp (w * |y|))) := by
      intro y hy
      have hfn : ∀ om, lineSheMildIntegrand α lam Z tm x (s, y) om ^ 2 =
          (lam ^ 2 * lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2) * (Z om st y) ^ 2 := by
        intro om
        rw [lineSheMildIntegrand_def, dite_eq_left ⟨hs_pos, by rw [htm_val]; exact hs_le⟩]
        simp only [htm_val]; ring
      simp_rw [hfn]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hZ_bd st y).1.integrable_sq.const_mul _)
        (.of_forall fun _ ↦ by positivity), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (lam ^ 2 * lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2) *
            ∫ om, (Z om st y) ^ 2 ∂μ
          ≤ (lam ^ 2 * lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2) *
              (Bfac * Real.exp (w * |y|)) :=
            mul_le_mul_of_nonneg_left ((hZ_bd st y).2.trans (hy_w y hy)) (by positivity)
        _ = _ := by ring
    calc ∫⁻ y in S_y, ∫⁻ om,
            ENNReal.ofReal (lineSheMildIntegrand α lam Z tm x (s, y) om ^ 2) ∂μ
        ≤ ∫⁻ y in S_y, ENNReal.ofReal (lam ^ 2 * Bfac *
            (lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2 * Real.exp (w * |y|))) :=
          setLIntegral_mono_ae' hSm (.of_forall hy_in)
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (lam ^ 2 * Bfac *
            (lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2 * Real.exp (w * |y|))) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (lam ^ 2 * Bfac * ∫ y : ℝ,
            lineHeatKernel α (trotterTime T N m - s) (x - y) ^ 2 * Real.exp (w * |y|)) := by
          rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts w x).const_mul _)
            (.of_forall fun _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp (w * |x|) * (√(trotterTime T N m - s))⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hker := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts hw x
          have hkerT : (Real.exp (w ^ 2 * α * (trotterTime T N m - s) / 4) /
              √(Real.pi * α * (trotterTime T N m - s))) * Real.exp (w * |x|) ≤
              (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) *
                (√(trotterTime T N m - s))⁻¹ := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α), div_mul_eq_div_div,
              div_eq_mul_inv (Real.exp _ / _)]
            have htsT : trotterTime T N m - s ≤ T := by
              have := trotterTime_le_T hT hmT; linarith
            calc Real.exp (w ^ 2 * α * (trotterTime T N m - s) / 4) / √(Real.pi * α) *
                  (√(trotterTime T N m - s))⁻¹ * Real.exp (w * |x|)
                = (Real.exp (w ^ 2 * α * (trotterTime T N m - s) / 4) / √(Real.pi * α)) *
                    Real.exp (w * |x|) * (√(trotterTime T N m - s))⁻¹ := by ring
              _ ≤ (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (w * |x|) *
                    (√(trotterTime T N m - s))⁻¹ := by gcongr
          calc _ ≤ lam ^ 2 * Bfac * ((Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
                  Real.exp (w * |x|) * (√(trotterTime T N m - s))⁻¹) :=
                mul_le_mul_of_nonneg_left (hker.trans hkerT) (by positivity)
            _ = _ := by ring
  have hint_sqrt : IntegrableOn (fun s : ℝ ↦ (√(trotterTime T N m - s))⁻¹)
      (Ioc (trotterTime T N k) (trotterTime T N (k + 1))) :=
    ((integrableOn_inv_sqrt_sub (trotterTime_nonneg hT N m)).congr_set_ae
      Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc (trotterTime_nonneg hT N k) hk1_le)
  calc ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y in S_y, ∫⁻ om,
          ENNReal.ofReal (lineSheMildIntegrand α lam Z tm x (s, y) om ^ 2) ∂μ
      ≤ ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
          ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp (w * |x|) * (√(trotterTime T N m - s))⁻¹) := lintegral_mono_ae hpt_s
    _ = ENNReal.ofReal (lam ^ 2 * Bfac * (Real.exp (w ^ 2 * α * T / 4) / √(Real.pi * α)) *
          Real.exp (w * |x|) * ∫ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
            (√(trotterTime T N m - s))⁻¹) := by
        rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal (hint_sqrt.const_mul _)
          (.of_forall fun _ ↦ by positivity)]

/-- Elementary $(a - b)^2 \le 2 a^2 + 2 b^2$ splitting for iterated space-time-probability
`lintegral`s. -/
public lemma lintegral_triple_sub_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : ℝ × ℝ → Ω → ℝ}
    (hFm : Measurable (Function.uncurry F)) (hGm : Measurable (Function.uncurry G))
    {S_s S_y : Set ℝ} :
    ∫⁻ s in S_s, ∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal ((F (s, y) om - G (s, y) om) ^ 2) ∂μ ≤
      2 * (∫⁻ s in S_s, ∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) +
      2 * (∫⁻ s in S_s, ∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (G (s, y) om ^ 2) ∂μ) := by
  have hF2 : Measurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal (F p.1 p.2 ^ 2)) :=
    (hFm.pow_const 2).ennreal_ofReal
  have hG2 : Measurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal (G p.1 p.2 ^ 2)) :=
    (hGm.pow_const 2).ennreal_ofReal
  have hpt : ∀ s y om, ENNReal.ofReal ((F (s, y) om - G (s, y) om) ^ 2) ≤
      2 * ENNReal.ofReal (F (s, y) om ^ 2) + 2 * ENNReal.ofReal (G (s, y) om ^ 2) :=
    fun s y om ↦ by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F (s, y) om + G (s, y) om)])
  have hin1 : ∀ s y, ∫⁻ om, (2 * ENNReal.ofReal (F (s, y) om ^ 2) +
      2 * ENNReal.ofReal (G (s, y) om ^ 2)) ∂μ =
      2 * (∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) +
      2 * (∫⁻ om, ENNReal.ofReal (G (s, y) om ^ 2) ∂μ) := fun s y ↦ by
    have mf : Measurable (fun om ↦ ENNReal.ofReal (F (s, y) om ^ 2)) :=
      hF2.comp (measurable_const.prodMk measurable_id)
    have mg : Measurable (fun om ↦ ENNReal.ofReal (G (s, y) om ^ 2)) :=
      hG2.comp (measurable_const.prodMk measurable_id)
    have mf2 : Measurable (fun om ↦ 2 * ENNReal.ofReal (F (s, y) om ^ 2)) :=
      measurable_const.mul mf
    rw [lintegral_add_left mf2, lintegral_const_mul _ mf, lintegral_const_mul _ mg]
  have hmF1 : Measurable (fun z : ℝ × ℝ ↦ ∫⁻ om, ENNReal.ofReal (F z om ^ 2) ∂μ) :=
    Measurable.lintegral_prod_right' hF2
  have hmG1 : Measurable (fun z : ℝ × ℝ ↦ ∫⁻ om, ENNReal.ofReal (G z om ^ 2) ∂μ) :=
    Measurable.lintegral_prod_right' hG2
  have hin2 : ∀ s, ∫⁻ y in S_y,
      (2 * (∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) +
        2 * (∫⁻ om, ENNReal.ofReal (G (s, y) om ^ 2) ∂μ)) =
      2 * (∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) +
      2 * (∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (G (s, y) om ^ 2) ∂μ) := fun s ↦ by
    have mf : Measurable (fun y ↦ ∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) :=
      hmF1.comp (measurable_const.prodMk measurable_id)
    have mg : Measurable (fun y ↦ ∫⁻ om, ENNReal.ofReal (G (s, y) om ^ 2) ∂μ) :=
      hmG1.comp (measurable_const.prodMk measurable_id)
    have mf2 : Measurable (fun y ↦ 2 * ∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) :=
      measurable_const.mul mf
    rw [lintegral_add_left mf2, lintegral_const_mul _ mf, lintegral_const_mul _ mg]
  have hmF2 : Measurable (fun s : ℝ ↦
      ∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) :=
    Measurable.lintegral_prod_right' hmF1
  have hmG2 : Measurable (fun s : ℝ ↦
      ∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (G (s, y) om ^ 2) ∂μ) :=
    Measurable.lintegral_prod_right' hmG1
  calc _ ≤ ∫⁻ s in S_s, ∫⁻ y in S_y, ∫⁻ om,
            (2 * ENNReal.ofReal (F (s, y) om ^ 2) +
              2 * ENNReal.ofReal (G (s, y) om ^ 2)) ∂μ :=
          lintegral_mono fun s ↦ lintegral_mono fun y ↦ lintegral_mono fun om ↦ hpt s y om
    _ = ∫⁻ s in S_s, (2 * (∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) +
          2 * (∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (G (s, y) om ^ 2) ∂μ)) := by
          simp_rw [hin1, hin2]
    _ = _ := by
          have hmF2m : Measurable (fun s : ℝ ↦
              2 * ∫⁻ y in S_y, ∫⁻ om, ENNReal.ofReal (F (s, y) om ^ 2) ∂μ) :=
            measurable_const.mul hmF2
          rw [lintegral_add_left hmF2m, lintegral_const_mul _ hmF2, lintegral_const_mul _ hmG2]

/-- Tonelli decomposition of a squared `lintegral` supported on $(0, t_m]$ into the discrete
time slabs $(t_k, t_{k+1}]$ for $k < m$. -/
public lemma lintegral_time_partition_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {N m : ℕ} {D : ℝ × ℝ → Ω → ℝ}
    (hDm : Measurable (Function.uncurry D))
    (hvan : ∀ s ∈ Ioi (0 : ℝ), s ∉ Ioc 0 (trotterTime T N m) → ∀ y om, D (s, y) om = 0) :
    ∫⁻ p, ENNReal.ofReal (D p.1 p.2 ^ 2) ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      ∑ k ∈ Finset.range m, ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)),
        ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal (D (s, y) om ^ 2) ∂μ := by
  have hdt_pos : 0 < trotterDt T N := trotterDt_pos hT N
  have hD2 : Measurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal (D p.1 p.2 ^ 2)) :=
    (hDm.pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hD2.aemeasurable, posHalfLineSpaceTimeMeasure_def,
    lintegral_prod _ (Measurable.lintegral_prod_right' hD2).aemeasurable]
  have hIoc_eq : Ioc (0 : ℝ) (trotterTime T N m) =
      ⋃ k ∈ Finset.range m, Ioc (trotterTime T N k) (trotterTime T N (k + 1)) := by
    ext s; simp only [mem_Ioc, mem_iUnion, Finset.mem_range]
    constructor
    · intro ⟨hs0, hsm⟩
      let u : ℝ := s / trotterDt T N
      have hu_pos : 0 < u := div_pos hs0 hdt_pos
      let c' : ℕ := ⌈u⌉₊
      have hc'_pos : 1 ≤ c' := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        have : u ≤ 0 := by simpa [c', h0] using Nat.le_ceil u
        linarith
      have hc'_le : c' ≤ m := Nat.ceil_le.mpr (by
        rw [div_le_iff₀ hdt_pos]; rwa [trotterTime_def] at hsm)
      refine ⟨c' - 1, by omega, ?_, ?_⟩
      · rw [trotterTime_def]
        have hlt : ((c' - 1 : ℕ) : ℝ) < u := by
          by_contra hge
          have : c' ≤ c' - 1 := Nat.ceil_le.mpr (le_of_not_gt hge)
          omega
        exact (lt_div_iff₀ hdt_pos).mp hlt
      · rw [show c' - 1 + 1 = c' by omega, trotterTime_def]
        exact (div_le_iff₀ hdt_pos).mp (Nat.le_ceil u)
    · rintro ⟨k, hkm, h1, h2⟩
      refine ⟨(trotterTime_nonneg hT N k).trans_lt h1, h2.trans ?_⟩
      rw [trotterTime_def, trotterTime_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hdt_pos.le
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ)
      fun k ↦ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]; intro s h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : trotterTime T N (k₁ + 1) ≤ trotterTime T N k₂ := by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hdt_pos.le
      linarith [h1.2, h2.1]
    · have hle : trotterTime T N (k₂ + 1) ≤ trotterTime T N k₁ := by
        rw [trotterTime_def, trotterTime_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hdt_pos.le
      linarith [h2.2, h1.1]
  have hres : ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal (D (s, y) om ^ 2) ∂μ =
      ∫⁻ s in Ioc 0 (trotterTime T N m),
        ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal (D (s, y) om ^ 2) ∂μ := by
    have hsub : Ioc (0 : ℝ) (trotterTime T N m) ⊆ Ioi 0 := fun _ h ↦ h.1
    have hinter : Ioc (0 : ℝ) (trotterTime T N m) ∩ Ioi 0 = Ioc 0 (trotterTime T N m) :=
      inter_eq_left.mpr hsub
    rw [← hinter, ← setLIntegral_indicator measurableSet_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    by_cases hm : s ∈ Ioc 0 (trotterTime T N m)
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      simp_rw [hvan s hs hm]
      simp
  rw [hres, hIoc_eq, lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]

end TrotterDiscretizationHelpers

end ProbabilityTheory
