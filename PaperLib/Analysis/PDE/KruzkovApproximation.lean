module

public import PaperLib.Analysis.PDE.KruzkovCauchy

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovCompactness
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovGrid
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovScheme
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Kružkov Flux-Mollification Existence for Lipschitz Compact-Support Initial Data

Establishes global existence of a Borel-measurable boundary Kružkov entropy solution
(`ScalarConservation.IsBoundaryEntropySolution`) bounded by $B$ for one-dimensional scalar
conservation laws $\partial_t u + \partial_x (f_c(u)) = 0$ with globally bounded, globally
$L$-Lipschitz flux $f_c : \mathbb{R} \to \mathbb{R}$ and Lipschitz compactly supported initial
datum $g_0 : \mathbb{R} \to \mathbb{R}$, proved under standard Lean axioms via smooth flux
mollification and Lax–Friedrichs Fréchet–Kolmogorov diagonal extraction.

## Main declarations

* `ScalarConservation.exists_isBoundaryEntropySolution_of_lipschitz_compactSupport`: global
  existence of a Borel-measurable boundary Kružkov entropy solution bounded by $B$ for bounded
  Lipschitz fluxes and Lipschitz compactly supported initial data.

## References

* Fabio Ancona, Mohamed Bentaibi, Francesco Rossi, *On the continuum limit of the
  Follow-the-Leader model and its stability*, arXiv:2403.11526 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ScalarConservation

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

section FluxMollificationExistence

private lemma contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 1 g := hg.of_le (by simp)

private lemma deriv_snd_eq_fderiv_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasFDerivAt_id p.2)).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 harg).deriv

private lemma continuous_deriv_t_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
    fun p ↦ fderiv ℝ φ p (1, 0) from funext (deriv_fst_eq_fderiv h1)]; fun_prop

private lemma continuous_deriv_x_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
    fun p ↦ fderiv ℝ φ p (0, 1) from funext (deriv_snd_eq_fderiv_real h1)]; fun_prop

private lemma hasCompactSupport_deriv_t_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun p hp ↦
    Classical.byContradiction fun hnt ↦ hp (by
      change deriv (fun s ↦ φ (s, p.2)) p.1 = 0
      rw [deriv_fst_eq_fderiv h1 p, fderiv_eq_zero_of_notMem_tsupport hnt]; simp)

private lemma hasCompactSupport_deriv_x_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun p hp ↦
    Classical.byContradiction fun hnt ↦ hp (by
      change deriv (fun y ↦ φ (p.1, y)) p.2 = 0
      rw [deriv_snd_eq_fderiv_real h1 p, fderiv_eq_zero_of_notMem_tsupport hnt]; simp)

private lemma tendsto_zpow_two_neg_nat :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m :=
    funext fun m ↦ by simp [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

/-- Smooth mollification of a bounded globally $L$-Lipschitz flux $f_c : \mathbb{R} \to \mathbb{R}$
producing $g \in C^1(\mathbb{R})$ globally $L$-Lipschitz and uniformly within $L \varepsilon$ of
$f_c$. -/
private lemma exists_smooth_flux_approx {fc : ℝ → ℝ} {L : ℝ≥0} (hfc_lip : LipschitzWith L fc)
    {M_fc : ℝ} (_hM_fc : 0 ≤ M_fc) (hfc_bdd : ∀ r, |fc r| ≤ M_fc)
    {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith L g ∧ ∀ r, |g r - fc r| ≤ (L : ℝ) * ε := by
  obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ := exists_unit_mollifier (E := ℝ) hε
  have hρ1 : ContDiff ℝ 1 ρ := contDiff_one_of_infty hρ_cd
  have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
  have hdρ_cs : HasCompactSupport (deriv ρ) := hρ_cs.deriv
  have hdρ_int : Integrable (deriv ρ) volume :=
    (hρ1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hdρ_cs
  obtain ⟨C_dρ0, hC_dρ0⟩ := hdρ_cs.isCompact.exists_bound_of_continuousOn
    (hρ1.continuous_deriv le_rfl).continuousOn
  let C_dρ : ℝ := max C_dρ0 0
  have hC_dρ_nn : 0 ≤ C_dρ := le_max_right _ _
  have hdρ_bdd : ∀ y, |deriv ρ y| ≤ C_dρ := fun y ↦ by
    by_cases hy : y ∈ tsupport (deriv ρ)
    · exact (show |deriv ρ y| ≤ C_dρ0 by simpa [Real.norm_eq_abs] using hC_dρ0 y hy).trans
        (le_max_left _ _)
    · rw [eq_zero_of_notMem_tsupport hy, abs_zero]; exact hC_dρ_nn
  let g : ℝ → ℝ := fun r ↦ ∫ y : ℝ, ρ y * fc (r - y)
  have hg_int_y : ∀ r, Integrable (fun y ↦ ρ y * fc (r - y)) volume := fun r ↦
    Integrable.mono' (hρ_int.mul_const M_fc)
      (hρ_cd.continuous.aestronglyMeasurable.mul
        ((hfc_lip.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
        exact mul_le_mul_of_nonneg_left (hfc_bdd (r - y)) (hρ_nn y))
  have hg_eq_z : ∀ r, g r = ∫ z : ℝ, ρ (r - z) * fc z := fun r ↦ by
    simpa [g, sub_sub_cancel] using
      integral_sub_left_eq_self (μ := volume) (fun z ↦ ρ (r - z) * fc z) r
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← integral_sub (hg_int_y r₁) (hg_int_y r₂)]
    have hsub : (fun y ↦ ρ y * fc (r₁ - y) - ρ y * fc (r₂ - y)) =
        fun y ↦ ρ y * (fc (r₁ - y) - fc (r₂ - y)) := funext fun _ ↦ by ring
    rw [hsub]
    calc |∫ y, ρ y * (fc (r₁ - y) - fc (r₂ - y))|
        ≤ ∫ y, |ρ y * (fc (r₁ - y) - fc (r₂ - y))| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ y * ((L : ℝ) * |r₁ - r₂|) := by
          refine integral_mono (((hg_int_y r₁).sub (hg_int_y r₂)).congr
            (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)).abs
            (hρ_int.mul_const _) fun y ↦ ?_
          rw [abs_mul, abs_of_nonneg (hρ_nn y)]
          have hlip_y := hfc_lip.dist_le_mul (r₁ - y) (r₂ - y)
          rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at hlip_y
          exact mul_le_mul_of_nonneg_left hlip_y (hρ_nn y)
      _ = (L : ℝ) * |r₁ - r₂| := by rw [integral_mul_const, hρ_one, one_mul]
  have hg_err : ∀ r, |g r - fc r| ≤ (L : ℝ) * ε := fun r ↦ by
    have hfc_eq : fc r = ∫ y, ρ y * fc r := by rw [integral_mul_const, hρ_one, one_mul]
    have hsub : g r - fc r = ∫ y, ρ y * (fc (r - y) - fc r) := by
      conv_lhs => rw [show g r = ∫ y, ρ y * fc (r - y) from rfl, hfc_eq]
      rw [← integral_sub (hg_int_y r) (hρ_int.mul_const (fc r))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hsub]
    calc |∫ y, ρ y * (fc (r - y) - fc r)|
        ≤ ∫ y, |ρ y * (fc (r - y) - fc r)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ y * ((L : ℝ) * ε) := by
          refine integral_mono (((hg_int_y r).sub (hρ_int.mul_const (fc r))).congr
            (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)).abs
            (hρ_int.mul_const _) fun y ↦ ?_
          by_cases hy : y ∈ tsupport ρ
          · have hyb := hρ_ts hy
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hyb
            rw [abs_mul, abs_of_nonneg (hρ_nn y)]
            have hlip_y := hfc_lip.dist_le_mul (r - y) r
            rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg] at hlip_y
            exact mul_le_mul_of_nonneg_left
              (hlip_y.trans (mul_le_mul_of_nonneg_left hyb (NNReal.coe_nonneg L))) (hρ_nn y)
          · rw [eq_zero_of_notMem_tsupport hy, zero_mul, abs_zero, zero_mul]
      _ = (L : ℝ) * ε := by rw [integral_mul_const, hρ_one, one_mul]
  have hg_hd : ∀ r₀ : ℝ, HasDerivAt g (∫ y : ℝ, deriv ρ y * fc (r₀ - y)) r₀ := fun r₀ ↦ by
    let F : ℝ → ℝ → ℝ := fun r z ↦ ρ (r - z) * fc z
    let F' : ℝ → ℝ → ℝ := fun r z ↦ deriv ρ (r - z) * fc z
    let Kz : Set ℝ := Icc (r₀ - 2) (r₀ + 2)
    let bound : ℝ → ℝ := Kz.indicator (fun _ ↦ C_dρ * M_fc)
    have hFz_int : ∀ r, Integrable (F r) volume := fun r ↦ by
      have := (volume.measurePreserving_sub_left r).integrable_comp_emb
        (MeasurableEquiv.subLeft r).measurableEmbedding (g := fun z ↦ ρ (r - z) * fc z)
      exact this.mp (by simpa [Function.comp_def, sub_sub_cancel] using hg_int_y r)
    have hhd_z := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball r₀ 1)
      (bound := bound) (Metric.ball_mem_nhds r₀ zero_lt_one)
      (Filter.Eventually.of_forall fun r ↦ (hFz_int r).aestronglyMeasurable) (hFz_int r₀)
      (((hρ1.continuous_deriv le_rfl).comp
        (continuous_const.sub continuous_id)).mul hfc_lip.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z r hr ↦ by
        dsimp only [F', bound]
        by_cases hz : z ∈ Kz
        · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hdρ_bdd (r - z)) (hfc_bdd z) (abs_nonneg _) hC_dρ_nn
        · rw [indicator_of_notMem hz]
          have hnot : r - z ∉ tsupport ρ := fun hm ↦ by
            have hb := hρ_ts hm; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
            rw [Metric.mem_ball, Real.dist_eq] at hr
            exact hz ⟨by linarith [(abs_lt.mp hr).1, (abs_le.mp hb).2],
              by linarith [(abs_lt.mp hr).2, (abs_le.mp hb).1]⟩
          rw [deriv_eq_zero_of_notMem_tsupport hnot, zero_mul, norm_zero])
      ((integrableOn_const (C := C_dρ * M_fc) isCompact_Icc.measure_lt_top.ne).integrable_indicator
        measurableSet_Icc)
      (Filter.Eventually.of_forall fun z r _ ↦ by
        have h1 : HasDerivAt (fun s ↦ ρ (s - z)) (deriv ρ (r - z)) r :=
          ((hρ1.differentiable one_ne_zero (r - z)).hasDerivAt.comp r
            ((hasDerivAt_id r).sub_const z)).congr_deriv (by ring)
        exact h1.mul_const (fc z))).2
    have hval : ∫ z : ℝ, F' r₀ z = ∫ y : ℝ, deriv ρ y * fc (r₀ - y) := by
      simpa [F', sub_sub_cancel] using
        (integral_sub_left_eq_self (μ := volume) (fun z ↦ deriv ρ (r₀ - z) * fc z) r₀).symm
    rw [funext hg_eq_z]; rwa [← hval]
  have hd_cont : Continuous (fun r ↦ ∫ y : ℝ, deriv ρ y * fc (r - y)) := by
    let Cd : ℝ := (∫ y, |deriv ρ y|) * (L : ℝ)
    have hCd_nn : 0 ≤ Cd := mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (NNReal.coe_nonneg L)
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Cd) fun r₁ r₂ ↦ ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal Cd hCd_nn]
    have hi : ∀ r, Integrable (fun y ↦ deriv ρ y * fc (r - y)) volume := fun r ↦
      Integrable.mono' (hdρ_int.norm.mul_const M_fc)
        ((hρ1.continuous_deriv le_rfl).aestronglyMeasurable.mul
          ((hfc_lip.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hfc_bdd (r - y)) (abs_nonneg _))
    rw [← integral_sub (hi r₁) (hi r₂)]
    have hsub : (fun y ↦ deriv ρ y * fc (r₁ - y) - deriv ρ y * fc (r₂ - y)) =
        fun y ↦ deriv ρ y * (fc (r₁ - y) - fc (r₂ - y)) := funext fun _ ↦ by ring
    rw [hsub]
    calc |∫ y, deriv ρ y * (fc (r₁ - y) - fc (r₂ - y))|
        ≤ ∫ y, |deriv ρ y * (fc (r₁ - y) - fc (r₂ - y))| := abs_integral_le_integral_abs
      _ ≤ ∫ y, |deriv ρ y| * ((L : ℝ) * |r₁ - r₂|) := by
          refine integral_mono (((hi r₁).sub (hi r₂)).congr
            (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)).abs
            (hdρ_int.abs.mul_const _) fun y ↦ ?_
          rw [abs_mul]
          have hlip_y := hfc_lip.dist_le_mul (r₁ - y) (r₂ - y)
          rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at hlip_y
          exact mul_le_mul_of_nonneg_left hlip_y (abs_nonneg _)
      _ = Cd * |r₁ - r₂| := by rw [integral_mul_const]; dsimp only [Cd]; ring
  have hg_cd : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hg_hd r).differentiableAt, (funext fun r ↦ (hg_hd r).deriv) ▸ hd_cont⟩
  exact ⟨g, hg_cd, hg_lip, hg_err⟩

/-- Existence of a $C^1$-flux Kružkov entropy solution on `EuclideanSpace ℝ (Fin 1)` together with
explicit uniform spatial and temporal $L^1$ moduli controlled solely by `lfMaxSpeed F B` and the
initial datum. -/
private lemma exists_c1_solution_with_moduli {F : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B) {U₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {Lg : ℝ≥0} (hLip : LipschitzWith Lg U₀) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x ∉ Metric.closedBall 0 R, U₀ x = 0) (hU₀_b : ∀ x, |U₀ x| ≤ B) :
    let M := lfMaxSpeed F B
    let C₁ := (2 * R + 8) * (Lg : ℝ)
    let C_t := 3 * M * (2 * R + 8) * (Lg : ℝ)
    ∃ w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsKruzkovEntropySolution F U₀ w ∧
      Measurable (Function.uncurry w) ∧
      (∀ t x, |w t x| ≤ B) ∧
      (∀ t, Integrable (w t) volume) ∧
      (∀ t y, ∫ x, |w t (x + y) - w t x| ≤ C₁ * ∑ i : Fin 1, |y i|) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → ∫ x, |w t x - w s x| ≤ C_t * |t - s|) := by
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  let h₀ : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hh₀_pos : ∀ n, 0 < h₀ n := fun n ↦ by dsimp only [h₀]; positivity
  have hh₀_le1 : ∀ n, h₀ n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hh₀_lim : Tendsto h₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let useq : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n ↦ lfApprox F M U₀ (h₀ n)
  let C₁ : ℝ := (2 * R + 8) * (Lg : ℝ)
  let C_t : ℝ := 3 * M * (2 * R + 8) * (Lg : ℝ)
  let C₂ : ℝ := C_t * max 1 (lfLam 1 M)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hu_int : ∀ n t, Integrable (useq n t) volume := fun n t ↦ by
    have hh := hh₀_pos n
    have hU₀_0 : ∀ k ∉ gridBox (⌈R / h₀ n⌉₊ + 1), U₀ (gridPt (h₀ n) k) = 0 := fun k hk ↦
      hsupp _ (gridPt_notMem_closedBall hh (by simpa [max_eq_left hR] using hk))
    exact (integral_comp_gridIndex hh
      (lfIter_eq_zero_outside le_rfl F M hU₀_0 ⌊t / (lfLam 1 M * h₀ n)⌋₊)).1
  have hu_shift : ∀ n t y, ∫ x, |useq n t (x + y) - useq n t x| ≤ C₁ * ∑ i : Fin 1, |y i| :=
    fun n t y ↦ by
      simpa only [C₁, pow_one] using lfApprox_spatial_shift_le (d := 1) le_rfl hF hB hLip hR
        hsupp hU₀_b (hh₀_pos n) (hh₀_le1 n) t y
  have hu_time : ∀ n t s, 0 ≤ t → 0 ≤ s →
      ∫ x, |useq n t x - useq n s x| ≤ C₂ * (|t - s| + h₀ n) := fun n t s ht hs ↦ by
    have h1 := lfApprox_time_diff_le (d := 1) le_rfl hF hB hLip hR hsupp hU₀_b
      (hh₀_pos n) (hh₀_le1 n) ht hs
    simp only [Nat.cast_one, mul_one, pow_one] at h1
    have h2 : |t - s| + lfLam 1 M * h₀ n ≤ max 1 (lfLam 1 M) * (|t - s| + h₀ n) := by
      have ha : |t - s| ≤ max 1 (lfLam 1 M) * |t - s| :=
        le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
      have hb : lfLam 1 M * h₀ n ≤ max 1 (lfLam 1 M) * h₀ n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hh₀_pos n).le
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (by dsimp only [C₂, C_t]; ring))
  obtain ⟨diag, hdiag_mono, hdiag_cauchy⟩ := exists_diag_subseq_l1_cauchy hC₁ hC₂ hh₀_pos hh₀_lim
    (fun n t ↦ lfApprox_measurable_slice F M U₀ (h₀ n) t)
    (fun n t x ↦ lfApprox_abs_le le_rfl hF hB hU₀_b (h₀ n) t x)
    hu_int hu_shift hu_time
  let hseq : ℕ → ℝ := fun m ↦ h₀ (diag m)
  let wm : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦ lfApprox F M U₀ (hseq m)
  let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := seqLimsup B wm
  have hh_pos : ∀ m, 0 < hseq m := fun m ↦ hh₀_pos (diag m)
  have hh_le1 : ∀ m, hseq m ≤ 1 := fun m ↦ hh₀_le1 (diag m)
  have hh_lim : Tendsto hseq atTop (𝓝 0) := hh₀_lim.comp hdiag_mono.tendsto_atTop
  have hwm_meas : ∀ m, Measurable (Function.uncurry (wm m)) :=
    fun m ↦ lfApprox_measurable F M U₀ (hseq m)
  have hwm_bdd : ∀ m t x, 0 ≤ t → |wm m t x| ≤ B :=
    fun m t x _ ↦ lfApprox_abs_le le_rfl hF hB hU₀_b (hseq m) t x
  obtain ⟨hw_meas, hw_bdd_nn, _, hl1⟩ :=
    seqLimsup_l1_limit hB zero_le_one hwm_meas hwm_bdd (by simpa [wm, hseq] using hdiag_cauchy)
  have hw_bdd : ∀ t x, |w t x| ≤ B := fun t x ↦ by
    by_cases ht : 0 ≤ t
    · exact hw_bdd_nn t ht x
    · dsimp only [w]; rw [seqLimsup_of_neg B wm (lt_of_not_ge ht) x, abs_zero]; exact hB
  have hw_slice_meas : ∀ t, Measurable (w t) :=
    fun t ↦ hw_meas.comp (measurable_const.prodMk measurable_id)
  have hcs_U₀ : HasCompactSupport U₀ :=
    HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall 0 R)
      fun x hx ↦ Classical.byContradiction fun hn ↦ hx (hsupp x hn)
  have hint_bdd_ball : ∀ {f g : EuclideanSpace ℝ (Fin 1) → ℝ} (rad : ℝ),
      Measurable f → Measurable g → (∀ x, |f x| ≤ B) → (∀ x, |g x| ≤ B) →
      IntegrableOn (fun x ↦ |f x - g x|)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) rad) volume :=
    fun {f g} rad hf hg hfb hgb ↦ Integrable.mono'
      (integrableOn_const (C := 2 * B)
        (ProperSpace.isCompact_closedBall (0 : _) rad).measure_lt_top.ne)
      (continuous_abs.measurable.comp (hf.sub hg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h := abs_sub_le (f x) 0 (g x); rw [sub_zero, zero_sub, abs_neg] at h
        linarith [hfb x, hgb x])
  have hw_zero : w 0 =ᵐ[volume] U₀ := by
    have hball0 : ∀ K : ℕ, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ),
        |w 0 x - U₀ x| = 0 := fun K ↦ by
      let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (K + 1 : ℝ)
      have hle : ∀ m ≥ K, ∫ x in S, |w 0 x - U₀ x| ≤
          2 * (2 : ℝ) ^ (-(m : ℤ)) + ((2 * R + 6) * (Lg : ℝ) * Real.sqrt 1) * hseq m :=
        fun m hm ↦ by
          have hm_c : (K : ℝ) ≤ m := Nat.cast_le.mpr hm
          have hsub : S ⊆ Metric.closedBall 0 (m + 1 : ℝ) :=
            Metric.closedBall_subset_closedBall (by linarith)
          have hi1 := hint_bdd_ball (K + 1 : ℝ) (hw_slice_meas 0)
            (lfApprox_measurable_slice F M U₀ (hseq m) 0) (hw_bdd 0) (hwm_bdd m 0 · le_rfl)
          have hi2 := hint_bdd_ball (K + 1 : ℝ) (lfApprox_measurable_slice F M U₀ (hseq m) 0)
            hLip.continuous.measurable (hwm_bdd m 0 · le_rfl) hU₀_b
          have htri : ∫ x in S, |w 0 x - U₀ x| ≤
              (∫ x in S, |w 0 x - wm m 0 x|) + ∫ x in S, |wm m 0 x - U₀ x| := by
            rw [← integral_add hi1 hi2]
            exact setIntegral_mono (hint_bdd_ball (K + 1 : ℝ) (hw_slice_meas 0)
              hLip.continuous.measurable (hw_bdd 0) hU₀_b) (hi1.add hi2)
              fun x ↦ abs_sub_le (w 0 x) (wm m 0 x) (U₀ x)
          have hp1 : ∫ x in S, |w 0 x - wm m 0 x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
            have hbig := hint_bdd_ball (m + 1 : ℝ) (lfApprox_measurable_slice F M U₀ (hseq m) 0)
              (hw_slice_meas 0) (hwm_bdd m 0 · le_rfl) (hw_bdd 0)
            simp_rw [abs_sub_comm (w 0 _)]
            simpa only [mul_one] using (setIntegral_mono_set hbig
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Filter.Eventually.of_forall hsub)).trans (hl1 m 0 ⟨le_rfl, by positivity⟩)
          have hp2 : ∫ x in S, |wm m 0 x - U₀ x| ≤
              ((2 * R + 6) * (Lg : ℝ) * Real.sqrt 1) * hseq m := by
            have hint_all : Integrable (fun x ↦ |wm m 0 x - U₀ x|) volume :=
              ((hu_int (diag m) 0).sub
                (hLip.continuous.integrable_of_hasCompactSupport hcs_U₀)).abs
            have hbound := lfApprox_zero_l1_le (F := F) M hLip hR hsupp (hh_pos m) (hh_le1 m)
            simp only [pow_one, Nat.cast_one] at hbound
            exact (setIntegral_le_integral hint_all
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans hbound
          linarith
      have hlim : Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-(m : ℤ)) +
          ((2 * R + 6) * (Lg : ℝ) * Real.sqrt 1) * hseq m) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (tendsto_zpow_two_neg_nat.const_mul 2).add
          (hh_lim.const_mul _)
      have hle0 : ∫ x in S, |w 0 x - U₀ x| ≤ 0 := by
        have hge := ge_of_tendsto (hlim.sub tendsto_const_nhds)
          (eventually_atTop.mpr ⟨K, fun m hm ↦ sub_nonneg.mpr (hle m hm)⟩)
        linarith
      exact le_antisymm hle0 (integral_nonneg fun _ ↦ abs_nonneg _)
    have hball_ae : ∀ K : ℕ, ∀ᵐ x ∂volume,
        x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ) → w 0 x = U₀ x :=
      fun K ↦ by
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hint_bdd_ball (K + 1 : ℝ) (hw_slice_meas 0) hLip.continuous.measurable
            (hw_bdd 0) hU₀_b)).mp (hball0 K)
        filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp hae] with x hx hmem
        exact sub_eq_zero.mp (abs_eq_zero.mp (hx hmem))
    filter_upwards [ae_all_iff.mpr hball_ae] with x hx
    exact hx ⌈‖x‖⌉₊ (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [Nat.le_ceil ‖x‖])
  have hlip_t_ball : ∀ (K : Set (EuclideanSpace ℝ (Fin 1))), IsCompact K →
      ∀ t s, 0 ≤ t → 0 ≤ s → ∫ x in K, |w t x - w s x| ≤ C_t * |t - s| := by
    intro K hK t s ht hs
    obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let K₀ : ℕ := ⌈max R_K 0⌉₊
    have hK_sub : K ⊆ Metric.closedBall 0 (K₀ + 1 : ℝ) := hRK.trans
      (Metric.closedBall_subset_closedBall ((le_max_left R_K 0).trans
        ((Nat.le_ceil _).trans (by linarith))))
    let N := max K₀ ⌈max t s⌉₊
    have hK_bdd : ∀ f g : EuclideanSpace ℝ (Fin 1) → ℝ, Measurable f → Measurable g →
        (∀ x, |f x| ≤ B) → (∀ x, |g x| ≤ B) → IntegrableOn (fun x ↦ |f x - g x|) K volume :=
      fun f g hf hg hfb hgb ↦ Integrable.mono'
        (integrableOn_const (C := 2 * B) hK.measure_lt_top.ne)
        (continuous_abs.measurable.comp (hf.sub hg)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          have h := abs_sub_le (f x) 0 (g x); rw [sub_zero, zero_sub, abs_neg] at h
          linarith [hfb x, hgb x])
    have hstep : ∀ m ≥ N, ∫ x in K, |w t x - w s x| ≤
        4 * (2 : ℝ) ^ (-(m : ℤ)) + C_t * (|t - s| + lfLam 1 M * hseq m) := fun m hm ↦ by
      have hmK : (K₀ : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_left _ _).trans hm)
      have hmt : t ≤ (m + 1 : ℝ) := (le_max_left t s).trans ((Nat.le_ceil _).trans
        ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans (by linarith)))
      have hms : s ≤ (m + 1 : ℝ) := (le_max_right t s).trans ((Nat.le_ceil _).trans
        ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans (by linarith)))
      have hKm : K ⊆ Metric.closedBall 0 (m + 1 : ℝ) :=
        hK_sub.trans (Metric.closedBall_subset_closedBall (by linarith))
      have hi1 := hK_bdd _ _ (hw_slice_meas t) (lfApprox_measurable_slice F M U₀ (hseq m) t)
        (hw_bdd t) (hwm_bdd m t · ht)
      have hi2 := hK_bdd _ _ (lfApprox_measurable_slice F M U₀ (hseq m) t)
        (lfApprox_measurable_slice F M U₀ (hseq m) s) (hwm_bdd m t · ht) (hwm_bdd m s · hs)
      have hi3 := hK_bdd _ _ (lfApprox_measurable_slice F M U₀ (hseq m) s) (hw_slice_meas s)
        (hwm_bdd m s · hs) (hw_bdd s)
      have htri : ∫ x in K, |w t x - w s x| ≤
          (∫ x in K, |w t x - wm m t x|) + (∫ x in K, |wm m t x - wm m s x|) +
            ∫ x in K, |wm m s x - w s x| := by
        have hi12 : IntegrableOn
            (fun x ↦ |w t x - wm m t x| + |wm m t x - wm m s x|) K volume := hi1.add hi2
        rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
        refine setIntegral_mono (hK_bdd _ _ (hw_slice_meas t) (hw_slice_meas s)
          (hw_bdd t) (hw_bdd s)) (hi12.add hi3) fun x ↦ ?_
        dsimp only [Pi.add_apply]
        linarith [abs_sub_le (w t x) (wm m t x) (w s x), abs_sub_le (wm m t x) (wm m s x) (w s x)]
      have hp1 : ∫ x in K, |w t x - wm m t x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hbig := hint_bdd_ball (m + 1 : ℝ) (lfApprox_measurable_slice F M U₀ (hseq m) t)
          (hw_slice_meas t) (hwm_bdd m t · ht) (hw_bdd t)
        simp_rw [abs_sub_comm (w t _)]
        simpa only [mul_one] using (setIntegral_mono_set hbig
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hKm)).trans (hl1 m t ⟨ht, hmt⟩)
      have hp3 : ∫ x in K, |wm m s x - w s x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hbig := hint_bdd_ball (m + 1 : ℝ) (lfApprox_measurable_slice F M U₀ (hseq m) s)
          (hw_slice_meas s) (hwm_bdd m s · hs) (hw_bdd s)
        simpa only [mul_one] using (setIntegral_mono_set hbig
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hKm)).trans (hl1 m s ⟨hs, hms⟩)
      have hp2 : ∫ x in K, |wm m t x - wm m s x| ≤ C_t * (|t - s| + lfLam 1 M * hseq m) := by
        have hint_all : Integrable (fun x ↦ |wm m t x - wm m s x|) volume :=
          ((hu_int (diag m) t).sub (hu_int (diag m) s)).abs
        have htd :=
          lfApprox_time_diff_le le_rfl hF hB hLip hR hsupp hU₀_b (hh_pos m) (hh_le1 m) ht hs
        simp only [Nat.cast_one, mul_one, pow_one] at htd
        exact (setIntegral_le_integral hint_all
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans htd
      linarith
    have hlim : Tendsto (fun m : ℕ ↦ 4 * (2 : ℝ) ^ (-(m : ℤ)) +
        C_t * (|t - s| + lfLam 1 M * hseq m)) atTop (𝓝 (C_t * |t - s|)) := by
      simpa only [mul_zero, add_zero, zero_add] using (tendsto_zpow_two_neg_nat.const_mul 4).add
        (((tendsto_const_nhds (x := |t - s|)).add (hh_lim.const_mul (lfLam 1 M))).const_mul C_t)
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨N, hstep⟩)
  have hw_tendsto : ∀ K : Set (EuclideanSpace ℝ (Fin 1)), IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ w t x - w t₀ x) 1 (volume.restrict K))
        (nhdsWithin t₀ (Ici 0)) (𝓝 0) := fun K hK t₀ ht₀ ↦ by
    have htend_real : Tendsto (fun t ↦ ∫ x in K, |w t x - w t₀ x|)
        (nhdsWithin t₀ (Ici 0)) (𝓝 0) := by
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hlip_t_ball K hK t t₀ ht ht₀) ?_
      have hc : Continuous (fun t : ℝ ↦ C_t * |t - t₀|) :=
        continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
      simpa only [sub_self, abs_zero, mul_zero] using
        (hc.continuousWithinAt (s := Ici 0) (x := t₀)).tendsto
    have h0 : Tendsto (fun t ↦ ENNReal.ofReal (∫ x in K, |w t x - w t₀ x|))
        (nhdsWithin t₀ (Ici 0)) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
    refine h0.congr' (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
    dsimp only
    have hint : IntegrableOn (fun x ↦ w t x - w t₀ x) K volume :=
      Integrable.mono' (integrableOn_const (C := 2 * B) hK.measure_lt_top.ne)
        ((hw_slice_meas t).sub (hw_slice_meas t₀)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          have h := abs_sub_le (w t x) 0 (w t₀ x); rw [sub_zero, zero_sub, abs_neg] at h
          linarith [hw_bdd t x, hw_bdd t₀ x])
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]; simp only [Real.norm_eq_abs]
  have hl1_cyl : ∀ K : ℕ, Tendsto (fun m ↦ ∫ t in Icc (0 : ℝ) (K + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ), |wm m t x - w t x|)
      atTop (𝓝 0) := fun K ↦ by
    have hI_lt : volume (Icc (0 : ℝ) (K + 1 : ℝ)) < (∞ : ℝ≥0∞) := by simp
    have hS_lt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ)) <
        (∞ : ℝ≥0∞) :=
      (ProperSpace.isCompact_closedBall (0 : _) _).measure_lt_top
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩)
      (by simpa only [mul_zero] using (tendsto_zpow_two_neg_nat.const_mul 2).const_mul (K + 1 : ℝ))
    have hm_c : (K : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hprod_int : Integrable (Function.uncurry fun t x ↦ |wm m t x - w t x|)
        ((volume.restrict (Icc (0 : ℝ) (K + 1 : ℝ))).prod
          (volume.restrict (Metric.closedBall 0 (K + 1 : ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hcyl_lt : volume (Icc (0 : ℝ) (K + 1 : ℝ) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ)) < (∞ : ℝ≥0∞) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top hI_lt hS_lt
      refine Integrable.mono' (integrableOn_const (C := 2 * B) hcyl_lt.ne)
        (continuous_abs.measurable.comp ((hwm_meas m).sub hw_meas)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall)] with p hp
      dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h := abs_sub_le (wm m p.1 p.2) 0 (w p.1 p.2); rw [sub_zero, zero_sub, abs_neg] at h
      linarith [hwm_bdd m p.1 p.2 hp.1.1, hw_bdd p.1 p.2]
    calc ∫ t in Icc (0 : ℝ) (K + 1 : ℝ),
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ), |wm m t x - w t x|
        ≤ ∫ _t in Icc (0 : ℝ) (K + 1 : ℝ), 2 * (2 : ℝ) ^ (-(m : ℤ)) :=
          setIntegral_mono_on hprod_int.integral_prod_left (integrableOn_const hI_lt.ne)
            measurableSet_Icc fun t ht ↦ by
              have hbig := hint_bdd_ball (m + 1 : ℝ) (lfApprox_measurable_slice F M U₀ (hseq m) t)
                (hw_slice_meas t) (hwm_bdd m t · ht.1) (hw_bdd t)
              simpa only [mul_one] using (setIntegral_mono_set hbig
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Filter.Eventually.of_forall
                  (Metric.closedBall_subset_closedBall (by linarith)))).trans
                (hl1 m t ⟨ht.1, ht.2.trans (by linarith)⟩)
      _ = (K + 1 : ℝ) * (2 * (2 : ℝ) ^ (-(m : ℤ))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity)]
  have hw_mem_all : MemLp (Function.uncurry w) ∞ volume :=
    memLp_top_of_bound hw_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hw_bdd p.1 p.2)
  obtain ⟨M_F, hM_F⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hFw_mem : MemLp (F ∘ Function.uncurry w) ∞ volume :=
    memLp_top_of_bound (hF.continuous.measurable.comp hw_meas).aestronglyMeasurable (max M_F 0)
      (Filter.Eventually.of_forall fun p ↦
        (hM_F (w p.1 p.2) (abs_le.mp (hw_bdd p.1 p.2))).trans (le_max_left _ _))
  have hw_sol : IsKruzkovEntropySolution F U₀ w :=
    ⟨hw_mem_all.restrict _, fun t _ ↦ (memLp_top_of_bound (hw_slice_meas t).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using hw_bdd t x)).locallyIntegrable le_top,
      hw_zero, hw_tendsto, (hw_mem_all.locallyIntegrable le_top).locallyIntegrableOn _,
      (hFw_mem.locallyIntegrable le_top).locallyIntegrableOn _, fun k φ hφ ↦
        lfApprox_limit_entropy_ineq le_rfl hF hB hLip hR hsupp hU₀_b hh_pos hh_le1 hh_lim
          hw_meas hw_bdd_nn hl1_cyl k hφ⟩
  have hU₀_int : Integrable U₀ volume := hLip.continuous.integrable_of_hasCompactSupport hcs_U₀
  have hU₀_mem : MemLp U₀ ∞ volume := memLp_top_of_bound hLip.continuous.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hU₀_b x)
  have hw_int : ∀ t, Integrable (w t) volume := fun t ↦ by
    by_cases ht : 0 ≤ t
    · have hle := kruzkov_eLpNorm_sub_le le_rfl hF hU₀_mem (memLp_top_const 0)
        hw_sol (isKruzkovEntropySolution_const F 0) ht
      simp only [sub_zero] at hle
      exact ⟨(hw_slice_meas t).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm,
          ← eLpNorm_one_eq_lintegral_eNorm (hw_slice_meas t).aestronglyMeasurable]
        exact lt_of_le_of_lt hle (by
          rw [eLpNorm_one_eq_lintegral_eNorm hU₀_int.aestronglyMeasurable]
          exact hU₀_int.hasFiniteIntegral)⟩
    · have heq : w t = fun _ ↦ 0 := funext fun x ↦ seqLimsup_of_neg B wm (lt_of_not_ge ht) x
      rw [heq]; exact integrable_zero _ _ _
  have hball_to_univ : ∀ {g : EuclideanSpace ℝ (Fin 1) → ℝ} {A : ℝ},
      Integrable g volume → (∀ x, 0 ≤ g x) →
      (∀ k : ℕ, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (k + 1 : ℝ), g x ≤ A) →
      ∫ x, g x ≤ A := fun {g A} hg hgnn hbound ↦ by
    have htend : Tendsto
        (fun k : ℕ ↦ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (k + 1 : ℝ), g x)
        atTop (𝓝 (∫ x, g x)) := by
      simp_rw [← integral_indicator measurableSet_closedBall]
      refine tendsto_integral_of_dominated_convergence g
        (fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_closedBall) hg
        (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
          let S_k : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (k + 1 : ℝ)
          rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hgnn _) x)]
          by_cases hx : x ∈ S_k
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]; exact hgnn x)
        (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
          (eventually_atTop.mpr ⟨⌈‖x‖⌉₊, fun k hk ↦ by
            have hk_c : (⌈‖x‖⌉₊ : ℝ) ≤ k := Nat.cast_le.mpr hk
            let S_k : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (k + 1 : ℝ)
            change g x = S_k.indicator g x
            rw [indicator_of_mem (by
              rw [Metric.mem_closedBall, dist_zero_right]; linarith [Nat.le_ceil ‖x‖])]⟩))
    exact le_of_tendsto htend (Filter.Eventually.of_forall hbound)
  have hw_shift : ∀ t y, ∫ x, |w t (x + y) - w t x| ≤ C₁ * ∑ i : Fin 1, |y i| := fun t y ↦ by
    by_cases ht : 0 ≤ t
    · refine hball_to_univ (((hw_int t).comp_add_right y).sub (hw_int t)).abs
        (fun _ ↦ abs_nonneg _) fun k ↦ ?_
      let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (k + 1 : ℝ)
      let N := max (k + ⌈‖y‖⌉₊ + 1) ⌈t⌉₊
      have hstep : ∀ m ≥ N, ∫ x in S, |w t (x + y) - w t x| ≤
          4 * (2 : ℝ) ^ (-(m : ℤ)) + C₁ * ∑ i : Fin 1, |y i| := fun m hm ↦ by
        have hm1 : ((k + ⌈‖y‖⌉₊ + 1 : ℕ) : ℝ) ≤ m :=
          Nat.cast_le.mpr ((le_max_left _ _).trans hm)
        have hmt : t ≤ (m + 1 : ℝ) := (Nat.le_ceil t).trans
          ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans (by linarith))
        have hSm : S ⊆ Metric.closedBall 0 (m + 1 : ℝ) :=
          Metric.closedBall_subset_closedBall (by
            push_cast at hm1; linarith [Nat.cast_nonneg (α := ℝ) ⌈‖y‖⌉₊])
        have hSym : (fun x ↦ x + y) '' S ⊆ Metric.closedBall 0 (m + 1 : ℝ) := by
          rintro _ ⟨x, hx, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
          have h1 := norm_add_le x y; have h2 : ‖y‖ ≤ (⌈‖y‖⌉₊ : ℝ) := Nat.le_ceil _
          push_cast at hm1; linarith
        let m_sl := lfApprox_measurable_slice F M U₀ (hseq m) t
        have hi1 : IntegrableOn (fun x ↦ |w t (x + y) - wm m t (x + y)|) S volume :=
          hint_bdd_ball (k + 1 : ℝ) ((hw_slice_meas t).comp (measurable_id.add measurable_const))
            (m_sl.comp (measurable_id.add measurable_const))
            (fun x ↦ hw_bdd t (x + y)) (fun x ↦ hwm_bdd m t (x + y) ht)
        have hi2 : IntegrableOn (fun x ↦ |wm m t (x + y) - wm m t x|) S volume :=
          hint_bdd_ball (k + 1 : ℝ) (m_sl.comp (measurable_id.add measurable_const)) m_sl
            (fun x ↦ hwm_bdd m t (x + y) ht) (hwm_bdd m t · ht)
        have hi3 : IntegrableOn (fun x ↦ |wm m t x - w t x|) S volume :=
          hint_bdd_ball (k + 1 : ℝ) m_sl (hw_slice_meas t) (hwm_bdd m t · ht) (hw_bdd t)
        have htri : ∫ x in S, |w t (x + y) - w t x| ≤
            (∫ x in S, |w t (x + y) - wm m t (x + y)|) +
              (∫ x in S, |wm m t (x + y) - wm m t x|) + ∫ x in S, |wm m t x - w t x| := by
          have hi12 : IntegrableOn
              (fun x ↦ |w t (x + y) - wm m t (x + y)| + |wm m t (x + y) - wm m t x|) S volume :=
            hi1.add hi2
          rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
          refine setIntegral_mono (hint_bdd_ball (k + 1 : ℝ)
            ((hw_slice_meas t).comp (measurable_id.add measurable_const)) (hw_slice_meas t)
            (fun x ↦ hw_bdd t (x + y)) (hw_bdd t)) (hi12.add hi3) fun x ↦ ?_
          dsimp only [Pi.add_apply]
          linarith [abs_sub_le (w t (x + y)) (wm m t (x + y)) (w t x),
            abs_sub_le (wm m t (x + y)) (wm m t x) (w t x)]
        have hp3 : ∫ x in S, |wm m t x - w t x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
          have hbig := hint_bdd_ball (m + 1 : ℝ) m_sl (hw_slice_meas t)
            (hwm_bdd m t · ht) (hw_bdd t)
          simpa only [mul_one] using (setIntegral_mono_set hbig
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hSm)).trans (hl1 m t ⟨ht, hmt⟩)
        have hp1 : ∫ x in S, |w t (x + y) - wm m t (x + y)| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
          have hbig := hint_bdd_ball (m + 1 : ℝ) m_sl (hw_slice_meas t)
            (hwm_bdd m t · ht) (hw_bdd t)
          have hsh : ∫ x in S, |w t (x + y) - wm m t (x + y)| =
              ∫ z in (fun x ↦ x + y) '' S, |wm m t z - w t z| := by
            have hmp := measurePreserving_add_right volume y
            have hemb := (Homeomorph.addRight y).measurableEmbedding
            exact (setIntegral_congr_fun measurableSet_closedBall fun x _ ↦
              abs_sub_comm _ _).trans
              (hmp.setIntegral_image_emb hemb (fun z ↦ |wm m t z - w t z|) S).symm
          rw [hsh]
          simpa only [mul_one] using (setIntegral_mono_set hbig
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hSym)).trans (hl1 m t ⟨ht, hmt⟩)
        have hp2 : ∫ x in S, |wm m t (x + y) - wm m t x| ≤ C₁ * ∑ i : Fin 1, |y i| :=
          (setIntegral_le_integral (((hu_int (diag m) t).comp_add_right y).sub
            (hu_int (diag m) t)).abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
            (hu_shift (diag m) t y)
        linarith
      have hlim : Tendsto (fun m : ℕ ↦ 4 * (2 : ℝ) ^ (-(m : ℤ)) + C₁ * ∑ i : Fin 1, |y i|)
          atTop (𝓝 (C₁ * ∑ i : Fin 1, |y i|)) := by
        simpa only [mul_zero, zero_add] using
          (tendsto_zpow_two_neg_nat.const_mul 4).add tendsto_const_nhds
      exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨N, hstep⟩)
    · have heq : w t = fun _ ↦ 0 := funext fun x ↦ seqLimsup_of_neg B wm (lt_of_not_ge ht) x
      simp only [heq, sub_self, abs_zero, integral_zero]
      exact mul_nonneg hC₁ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hw_time : ∀ t s, 0 ≤ t → 0 ≤ s → ∫ x, |w t x - w s x| ≤ C_t * |t - s| := fun t s ht hs ↦
    hball_to_univ ((hw_int t).sub (hw_int s)).abs (fun _ ↦ abs_nonneg _) fun k ↦
      hlip_t_ball _ (ProperSpace.isCompact_closedBall 0 (k + 1 : ℝ)) t s ht hs
  exact ⟨w, hw_sol, hw_meas, hw_bdd, hw_int, hw_shift, hw_time⟩

/-- **Boundary Kružkov existence for bounded Lipschitz fluxes and regular initial data**: for any
globally $L$-Lipschitz flux $f_c : \mathbb{R} \to \mathbb{R}$ uniformly bounded by $M_{f_c} \ge 0$
and any Lipschitz compactly supported initial datum $g_0 : \mathbb{R} \to \mathbb{R}$ bounded by
$B \ge 0$, there exists a Borel-measurable boundary Kružkov entropy solution $v$ bounded by $B$ on
$[0, \infty) \times \mathbb{R}$. -/
theorem exists_isBoundaryEntropySolution_of_lipschitz_compactSupport {fc : ℝ → ℝ} {L : ℝ≥0}
    (hfc_lip : LipschitzWith L fc) {M_fc : ℝ} (hM_fc : 0 ≤ M_fc) (hfc_bdd : ∀ r, |fc r| ≤ M_fc)
    {B : ℝ} (hB : 0 ≤ B) {g₀ : ℝ → ℝ} {Lg : ℝ≥0} (hLip_g : LipschitzWith Lg g₀)
    (hcs_g : HasCompactSupport g₀) (hg₀_b : ∀ x, |g₀ x| ≤ B) :
    ∃ v : ℝ → ℝ → ℝ,
      IsBoundaryEntropySolution fc g₀ v ∧
      Measurable (Function.uncurry v) ∧
      ∀ t ≥ 0, ∀ x : ℝ, |v t x| ≤ B := by
  let U₀ : EuclideanSpace ℝ (Fin 1) → ℝ := g₀ ∘ euclid1Equiv.symm
  have hLip_U₀ : LipschitzWith Lg U₀ := by
    simpa only [mul_one] using hLip_g.comp euclid1Equiv.symm.lipschitzWith
  have hcs_U₀ : HasCompactSupport U₀ :=
    hcs_g.comp_homeomorph euclid1Equiv.symm.toHomeomorph
  have hU₀_b : ∀ x, |U₀ x| ≤ B := fun x ↦ hg₀_b _
  obtain ⟨R₀, hR₀⟩ := hcs_U₀.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsupp_U₀ : ∀ x ∉ Metric.closedBall 0 R, U₀ x = 0 := fun x hx ↦
    eq_zero_of_notMem_tsupport fun hm ↦
      hx (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ hm))
  let εn : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hεn_pos : ∀ n, 0 < εn n := fun n ↦ by dsimp only [εn]; positivity
  have hεn_le1 : ∀ n, εn n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hεn_lim : Tendsto εn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hflux_ex : ∀ n : ℕ, ∃ g : ℝ → ℝ,
      ContDiff ℝ 1 g ∧ LipschitzWith L g ∧ ∀ r, |g r - fc r| ≤ (L : ℝ) * εn n :=
    fun n ↦ exists_smooth_flux_approx hfc_lip hM_fc hfc_bdd (hεn_pos n) (hεn_le1 n)
  let fn : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (hflux_ex n)
  have hfn_cd : ∀ n, ContDiff ℝ 1 (fn n) := fun n ↦ (Classical.choose_spec (hflux_ex n)).1
  have hfn_lip : ∀ n, LipschitzWith L (fn n) := fun n ↦ (Classical.choose_spec (hflux_ex n)).2.1
  have hfn_err : ∀ n r, |fn n r - fc r| ≤ (L : ℝ) * εn n :=
    fun n ↦ (Classical.choose_spec (hflux_ex n)).2.2
  let Fn : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun n ↦ euclid1Equiv ∘ fn n
  have hFn_cd : ∀ n, ContDiff ℝ 1 (Fn n) :=
    fun n ↦ euclid1Equiv.toContinuousLinearEquiv.contDiff.comp (hfn_cd n)
  have hFn_speed : ∀ n, lfMaxSpeed (Fn n) B ≤ max (L : ℝ) 1 := fun n ↦ by
    have hFn_lip : LipschitzWith L (Fn n) := by
      simpa only [one_mul] using euclid1Equiv.lipschitzWith.comp (hfn_lip n)
    have hd_le : ∀ s : ℝ, ‖deriv (Fn n) s‖ ≤ (L : ℝ) := fun _ ↦ norm_deriv_le_of_lipschitz hFn_lip
    refine max_le ?_ (le_max_right _ _)
    have hne : ((fun s : ℝ ↦ ‖deriv (Fn n) s‖) '' Icc (-B) B).Nonempty :=
      ⟨‖deriv (Fn n) 0‖, 0, ⟨by linarith, hB⟩, rfl⟩
    refine (csSup_le hne ?_).trans (le_max_left _ _)
    rintro _ ⟨s, _, rfl⟩; exact hd_le s
  have hsol_n : ∀ n : ℕ, ∃ w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsKruzkovEntropySolution (Fn n) U₀ w ∧
      Measurable (Function.uncurry w) ∧
      (∀ t x, |w t x| ≤ B) ∧
      (∀ t, Integrable (w t) volume) ∧
      (∀ t y, ∫ x, |w t (x + y) - w t x| ≤ ((2 * R + 8) * (Lg : ℝ)) * ∑ i : Fin 1, |y i|) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s →
        ∫ x, |w t x - w s x| ≤ (3 * lfMaxSpeed (Fn n) B * (2 * R + 8) * (Lg : ℝ)) * |t - s|) :=
    fun n ↦ exists_c1_solution_with_moduli (hFn_cd n) hB hLip_U₀ hR hsupp_U₀ hU₀_b
  let wn : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n ↦ Classical.choose (hsol_n n)
  have hwn_sol : ∀ n, IsKruzkovEntropySolution (Fn n) U₀ (wn n) :=
    fun n ↦ (Classical.choose_spec (hsol_n n)).1
  have hwn_meas : ∀ n, Measurable (Function.uncurry (wn n)) :=
    fun n ↦ (Classical.choose_spec (hsol_n n)).2.1
  have hwn_bdd : ∀ n t x, |wn n t x| ≤ B := fun n ↦ (Classical.choose_spec (hsol_n n)).2.2.1
  have hwn_int : ∀ n t, Integrable (wn n t) volume :=
    fun n ↦ (Classical.choose_spec (hsol_n n)).2.2.2.1
  have hwn_shift : ∀ n t y, ∫ x, |wn n t (x + y) - wn n t x| ≤
      ((2 * R + 8) * (Lg : ℝ)) * ∑ i : Fin 1, |y i| :=
    fun n ↦ (Classical.choose_spec (hsol_n n)).2.2.2.2.1
  let C₂ : ℝ := 3 * max (L : ℝ) 1 * (2 * R + 8) * (Lg : ℝ)
  have hwn_time : ∀ n t s, 0 ≤ t → 0 ≤ s → ∫ x, |wn n t x - wn n s x| ≤ C₂ * (|t - s| + εn n) :=
    fun n t s ht hs ↦ by
      have h1 := (Classical.choose_spec (hsol_n n)).2.2.2.2.2 t s ht hs
      have h2 : 3 * lfMaxSpeed (Fn n) B * (2 * R + 8) * (Lg : ℝ) ≤ C₂ := by
        dsimp only [C₂]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hFn_speed n) (by positivity))
            (by positivity)) (NNReal.coe_nonneg Lg)
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hεn_pos n]) (by dsimp only [C₂]; positivity)))
  obtain ⟨diag, hdiag_mono, hdiag_cauchy⟩ := exists_diag_subseq_l1_cauchy (useq := wn)
    (show 0 ≤ (2 * R + 8) * (Lg : ℝ) by positivity) (show 0 ≤ C₂ by dsimp only [C₂]; positivity)
    hεn_pos hεn_lim
    (fun n t ↦ (hwn_meas n).comp (measurable_const.prodMk measurable_id))
    hwn_bdd hwn_int hwn_shift hwn_time
  let W : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := seqLimsup B (fun m ↦ wn (diag m))
  obtain ⟨hW_meas, hW_bdd, hW_ae_slice, _⟩ := seqLimsup_l1_limit hB zero_le_one
    (fun m ↦ hwn_meas (diag m)) (fun m t x _ ↦ hwn_bdd (diag m) t x)
    (by simpa only [one_mul] using hdiag_cauchy)
  let v : ℝ → ℝ → ℝ := fun t x ↦ W t (euclid1Equiv x)
  let vm : ℕ → ℝ → ℝ → ℝ := fun m t x ↦ wn (diag m) t (euclid1Equiv x)
  have hv_meas : Measurable (Function.uncurry v) :=
    hW_meas.comp (measurable_fst.prodMk (euclid1Equiv.continuous.measurable.comp measurable_snd))
  have hvm_meas : ∀ m, Measurable (Function.uncurry (vm m)) := fun m ↦
    (hwn_meas (diag m)).comp (measurable_fst.prodMk
      (euclid1Equiv.continuous.measurable.comp measurable_snd))
  have hv_bdd : ∀ t ≥ 0, ∀ x : ℝ, |v t x| ≤ B := fun t ht x ↦ hW_bdd t ht _
  have hv_bdd_all : ∀ p : ℝ × ℝ, |v p.1 p.2| ≤ B := fun p ↦ by
    by_cases hp : 0 ≤ p.1
    · exact hv_bdd p.1 hp p.2
    · dsimp only [v, W]
      rw [seqLimsup_of_neg B _ (lt_of_not_ge hp) _, abs_zero]; exact hB
  have hvm_bdd_all : ∀ m (p : ℝ × ℝ), |vm m p.1 p.2| ≤ B :=
    fun m p ↦ hwn_bdd (diag m) p.1 _
  have hg₀_mem : MemLp g₀ ∞ volume := memLp_top_of_bound hLip_g.continuous.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg₀_b x)
  have hvm_bdry : ∀ m, IsBoundaryEntropySolution (fn (diag m)) g₀ (vm m) := fun m ↦ by
    have h1d : TauCeti.PDE.IsKruzkovEntropySolution1D (fn (diag m)) g₀ (vm m) := by
      rw [TauCeti.PDE.isKruzkovEntropySolution1D_iff_euclid1]
      simp only [vm, Function.comp_def, euclid1Equiv.apply_symm_apply]
      exact hwn_sol (diag m)
    exact isBoundaryEntropySolution_of_isKruzkovEntropySolution1D (hfn_lip (diag m)).continuous
      hg₀_mem h1d
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hae_D : ∀ᵐ p ∂volume.restrict D,
      Tendsto (fun m ↦ vm m p.1 p.2) atTop (𝓝 (v p.1 p.2)) := by
    let S_conv : Set (ℝ × ℝ) := {p | Tendsto (fun m ↦ vm m p.1 p.2 - v p.1 p.2) atTop (𝓝 0)}
    have hmeas_conv : MeasurableSet S_conv :=
      measurableSet_tendsto (𝓝 0) fun m ↦ (hvm_meas m).sub hv_meas
    have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict D =
        (volume.restrict (Ioi (0 : ℝ))).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    have hae_sub : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, p ∈ S_conv := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hmeas_conv]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      filter_upwards [euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae
        (hW_ae_slice t ht.le)] with x hx
      have hx' : Tendsto (fun m ↦ vm m t x) atTop (𝓝 (v t x)) := hx
      change Tendsto (fun m ↦ vm m t x - v t x) atTop (𝓝 0)
      simpa [sub_self] using hx'.sub_const (v t x)
    rw [hprod_eq]
    filter_upwards [hae_sub] with p hp
    simpa [sub_add_cancel] using hp.add_const (v p.1 p.2)
  have hv_top : MemLp (Function.uncurry v) ∞ (volume.restrict D) :=
    memLp_top_of_bound hv_meas.aestronglyMeasurable.restrict B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hv_bdd_all p)
  have hv_bdry : IsBoundaryEntropySolution fc g₀ v := by
    rw [isBoundaryEntropySolution_iff]
    refine ⟨hv_top, hg₀_mem.locallyIntegrable le_top,
      locallyIntegrableOn_flux_of_locallyLipschitz hfc_lip.locallyLipschitz hv_top, fun k φ hφ ↦ ?_⟩
    have hφs := hφ.isSpacetimeTest
    have hφ1 := contDiff_one_of_infty hφs.contDiff
    let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
    let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
    have hdt_int : IntegrableOn (fun p ↦ |dtφ p|) D volume :=
      ((continuous_deriv_t_real hφ1).integrable_of_hasCompactSupport
        (hasCompactSupport_deriv_t_real hφ1 hφs.hasCompactSupport)).abs.integrableOn
    have hdx_int : IntegrableOn (fun p ↦ |dxφ p|) D volume :=
      ((continuous_deriv_x_real hφ1).integrable_of_hasCompactSupport
        (hasCompactSupport_deriv_x_real hφ1 hφs.hasCompactSupport)).abs.integrableOn
    let bound : ℝ × ℝ → ℝ :=
      fun p ↦ (B + |k|) * |dtφ p| + ((L : ℝ) * (B + |k|) + 2 * (L : ℝ)) * |dxφ p|
    have hbound_int : Integrable bound (volume.restrict D) :=
      (hdt_int.const_mul (B + |k|)).add (hdx_int.const_mul ((L : ℝ) * (B + |k|) + 2 * (L : ℝ)))
    let Gm : ℕ → ℝ × ℝ → ℝ := fun m p ↦
      |vm m p.1 p.2 - k| * dtφ p +
        Real.sign (vm m p.1 p.2 - k) * (fn (diag m) (vm m p.1 p.2) - fn (diag m) k) * dxφ p
    let G : ℝ × ℝ → ℝ := fun p ↦
      |v p.1 p.2 - k| * dtφ p +
        Real.sign (v p.1 p.2 - k) * (fc (v p.1 p.2) - fc k) * dxφ p
    have hkflux_eq : ∀ (g : ℝ → ℝ) (u : ℝ),
        Real.sign (u - k) * (g u - g k) = TauCeti.PDE.kruzkovFlux g k u :=
      fun g u ↦ TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux g k u
    have hGm_meas : ∀ m, AEStronglyMeasurable (Gm m) (volume.restrict D) := fun m ↦ by
      simp_rw [Gm, hkflux_eq]
      have hk_cont : Continuous (TauCeti.PDE.kruzkovFlux (fn (diag m)) k) := by
        have hlip : LipschitzWith L (TauCeti.PDE.kruzkovFlux (fn (diag m)) k) :=
          LipschitzWith.of_dist_le_mul fun a b ↦ by
            simpa [Real.dist_eq] using TauCeti.PDE.abs_kruzkovFlux_sub_le
              (fun x z ↦ by simpa [Real.dist_eq] using (hfn_lip (diag m)).dist_le_mul x z) k a b
        exact hlip.continuous
      exact (((continuous_abs.measurable.comp ((hvm_meas m).sub measurable_const)).mul
        (continuous_deriv_t_real hφ1).measurable).add
        ((hk_cont.measurable.comp (hvm_meas m)).mul
          (continuous_deriv_x_real hφ1).measurable)).aestronglyMeasurable.restrict
    have hGm_dom : ∀ m, ∀ᵐ p ∂volume.restrict D, ‖Gm m p‖ ≤ bound p := fun m ↦
      Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Gm, bound]
        rw [hkflux_eq]
        have hu_k : |vm m p.1 p.2 - k| ≤ B + |k| := by
          have h := abs_sub_le (vm m p.1 p.2) 0 k; rw [sub_zero, zero_sub, abs_neg] at h
          linarith [hvm_bdd_all m p]
        have hkf : |TauCeti.PDE.kruzkovFlux (fn (diag m)) k (vm m p.1 p.2)| ≤
            (L : ℝ) * (B + |k|) + 2 * (L : ℝ) := by
          have h1 := TauCeti.PDE.abs_kruzkovFlux_sub_le
            (fun x z ↦ by simpa [Real.dist_eq] using (hfn_lip (diag m)).dist_le_mul x z)
            k (vm m p.1 p.2) k
          rw [TauCeti.PDE.kruzkovFlux_self, sub_zero] at h1
          exact h1.trans (by
            have := mul_le_mul_of_nonneg_left hu_k (NNReal.coe_nonneg L)
            linarith [NNReal.coe_nonneg L])
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_abs]
        exact add_le_add (mul_le_mul_of_nonneg_right hu_k (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hkf (abs_nonneg _))
    have hGm_lim : ∀ᵐ p ∂volume.restrict D, Tendsto (fun m ↦ Gm m p) atTop (𝓝 (G p)) := by
      filter_upwards [hae_D] with p hp
      dsimp only [Gm, G]; simp_rw [hkflux_eq]
      have h1 : Tendsto (fun m ↦ |vm m p.1 p.2 - k| * dtφ p) atTop
          (𝓝 (|v p.1 p.2 - k| * dtφ p)) := ((hp.sub_const k).abs).mul_const _
      refine h1.add (Tendsto.mul_const (dxφ p) ?_)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1_lim : Tendsto (fun m ↦ 2 * ((L : ℝ) * εn (diag m)) +
          (L : ℝ) * |vm m p.1 p.2 - v p.1 p.2|) atTop (𝓝 0) := by
        have hv_diff : Tendsto (fun m ↦ |vm m p.1 p.2 - v p.1 p.2|) atTop (𝓝 0) := by
          simpa [sub_self] using (hp.sub_const (v p.1 p.2)).abs
        simpa only [Function.comp_def, mul_zero, add_zero] using
          (((hεn_lim.comp hdiag_mono.tendsto_atTop).const_mul (L : ℝ)).const_mul 2).add
            (hv_diff.const_mul (L : ℝ))
      filter_upwards [(Metric.tendsto_nhds.mp h1_lim) ε hε] with m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have := hεn_pos (diag m); positivity)] at hm
      rw [Real.dist_eq]
      have hflux_diff : |TauCeti.PDE.kruzkovFlux (fn (diag m)) k (vm m p.1 p.2) -
            TauCeti.PDE.kruzkovFlux fc k (vm m p.1 p.2)| ≤ 2 * ((L : ℝ) * εn (diag m)) := by
        rw [← hkflux_eq, ← hkflux_eq, ← mul_sub, abs_mul]
        have hs : |Real.sign (vm m p.1 p.2 - k)| ≤ 1 := by
          rcases lt_trichotomy (vm m p.1 p.2 - k) 0 with hn | hz | hpo
          · simp [Real.sign_of_neg hn]
          · simp [hz]
          · simp [Real.sign_of_pos hpo]
        have hf_sub : |(fn (diag m) (vm m p.1 p.2) - fn (diag m) k) -
              (fc (vm m p.1 p.2) - fc k)| ≤ 2 * ((L : ℝ) * εn (diag m)) := by
          rw [show (fn (diag m) (vm m p.1 p.2) - fn (diag m) k) - (fc (vm m p.1 p.2) - fc k) =
            (fn (diag m) (vm m p.1 p.2) - fc (vm m p.1 p.2)) - (fn (diag m) k - fc k) by ring]
          have htri := abs_sub_le (fn (diag m) (vm m p.1 p.2) - fc (vm m p.1 p.2)) 0
            (fn (diag m) k - fc k)
          rw [sub_zero, zero_sub, abs_neg] at htri
          linarith [hfn_err (diag m) (vm m p.1 p.2), hfn_err (diag m) k]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hf_sub
      have hstate_diff : |TauCeti.PDE.kruzkovFlux fc k (vm m p.1 p.2) -
            TauCeti.PDE.kruzkovFlux fc k (v p.1 p.2)| ≤
          (L : ℝ) * |vm m p.1 p.2 - v p.1 p.2| :=
        TauCeti.PDE.abs_kruzkovFlux_sub_le
          (fun x z ↦ by simpa [Real.dist_eq] using hfc_lip.dist_le_mul x z)
          k (vm m p.1 p.2) (v p.1 p.2)
      exact (abs_sub_le _ (TauCeti.PDE.kruzkovFlux fc k (vm m p.1 p.2)) _).trans_lt
        (lt_of_le_of_lt (add_le_add hflux_diff hstate_diff) hm)
    have hint_lim := (tendsto_integral_of_dominated_convergence bound hGm_meas hbound_int
      hGm_dom hGm_lim).add (tendsto_const_nhds (x := ∫ x : ℝ, |g₀ x - k| * φ (0, x)))
    exact ge_of_tendsto hint_lim
      (Filter.Eventually.of_forall fun m ↦ (hvm_bdry m).entropy_ineq k hφ)
  exact ⟨v, hv_bdry, hv_meas, hv_bdd⟩

end FluxMollificationExistence

end ScalarConservation
