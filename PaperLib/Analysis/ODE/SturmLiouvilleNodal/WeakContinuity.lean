/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.Spectral
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Defs.Sequences

import PaperLib.MeasureTheory.Function.LpSmooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Variational.MinimizingSequence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Semicontinuity.Sequences

/-!
# Complete $L^p$ Weak Continuity of Sturm–Liouville Solutions, Eigenvalues, and Nodal Points

Sequential weak-to-uniform and weak-to-real complete continuity on
`Lp ℝ p (volume.restrict (Icc a b))` (`1 < p`) and constrained $L^p$ norm minimization (`1 < p < ∞`)
for regular Carathéodory Sturm–Liouville operators `-y'' + q(x) y = λ y`:

1. **Uniform weak-convergence continuity of IVP solutions and Prüfer phase**:
   when `u_n ⇀ u₀` weakly in `Lp ℝ p (volume.restrict (Icc a b))` (`1 < p`, `a ≤ b`) and
   `λ_n → λ₀` in `ℝ`, the pairs `(slIVPSol (u n) (lam n), slIVPSolDeriv (u n) (lam n))` — in
   particular `(S, S')` and `(C, C')` — and the Prüfer phases `slPruferPhase (u n) (lam n)`
   converge uniformly on `Icc a b` via Hölder subinterval equicontinuity, Arzelà–Ascoli
   precompactness, weak-times-uniform Volterra passage to the limit, and ODE uniqueness.
2. **Weak sequential continuity of Dirichlet eigenvalues, eigenfunctions, and interior nodes**:
   under `u_n ⇀ u₀` on `Icc a b` (`a < b`, `1 < p`), Prüfer phase order sandwiches yield
   `slDirichletEigenvalue (u n) a b m → slDirichletEigenvalue u₀ a b m`, uniform convergence of
   `slDirichletEigenfun` and `slDirichletEigenfunDeriv` on `Icc a b` (with `slDirichletNorm`
   convergence), and `slDirichletNode (u n) a b i m → slDirichletNode u₀ a b i m` (`1 ≤ i < m`),
   together with norm continuity on `Lp ℝ p (volume.restrict (Icc a b))`.
3. **Weak sequential closedness of spectral/nodal level sets and Tonelli $L^p$ existence**:
   for `1 < p`, the weak images of the eigenvalue level set
   `{u | slDirichletEigenvalue u a b m = lam_star}` and interior nodal level set
   `{u | slDirichletNode u a b i m = t_star}` satisfy `IsSeqClosed`; for `1 < p < ∞` (`p ≠ ∞`),
   reflexivity of `L^p([a, b])` and Tonelli's direct method yield nearest-$L^p$ potentials attaining
   `inf ‖u - q₀‖` on both level sets.
4. **Boundary sharpness and active `[Nontrivial]` non-norm-convergent weak-convergence witness**:
   emptiness of `{u | slDirichletNode u a b i m = t_star}` outside `Ioo a b` (and exact nonemptiness
   characterization `t_star ∈ Ioo a b`), plus the explicit high-frequency sequence
   `u_n(x) = sin (2 * π * (n + 1) * x)` in `Lp ℝ 2 (volume.restrict (Icc 0 1))` satisfying
   `‖u_n‖ = (√2)⁻¹`, `¬ (u_n → 0)` in norm, `u_n ⇀ 0`, `slDirichletNode (u_n) 0 1 1 2 → 1 / 2`,
   and `slDirichletEigenvalue (u_n) 0 1 1 → π ^ 2`.

## Main declarations

* `ODE.tendstoUniformlyOn_slIVPSol_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slIVPSolDeriv_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slFundamentalS_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slFundamentalSDeriv_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slFundamentalC_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slFundamentalCDeriv_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slPruferPhase_of_tendsto_toWeakSpace`,
  `ODE.tendsto_slPruferPhase_terminal_of_tendsto_toWeakSpace`.
* `ODE.tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace`,
  `ODE.tendsto_slDirichletNorm_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slDirichletEigenfun_of_tendsto_toWeakSpace`,
  `ODE.tendstoUniformlyOn_slDirichletEigenfunDeriv_of_tendsto_toWeakSpace`,
  `ODE.tendsto_slDirichletNode_of_tendsto_toWeakSpace`,
  `ODE.continuous_slDirichletEigenvalue_lp`, `ODE.continuous_slDirichletNorm_lp`,
  `ODE.continuous_slDirichletNode_lp`.
* `ODE.isWeakSeqClosed_setOf_slDirichletEigenvalue_eq`,
  `ODE.isWeakSeqClosed_setOf_slDirichletNode_eq`,
  `ODE.exists_isMinOn_norm_sub_slDirichletNode_eq`,
  `ODE.exists_isMinOn_norm_sub_slDirichletEigenvalue_eq`.
* `ODE.setOf_slDirichletNode_eq_empty_of_notMem_Ioo`,
  `ODE.nonempty_setOf_slDirichletNode_eq_iff`,
  `ODE.exists_tendsto_toWeakSpace_not_norm_slDirichlet_witness`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Bornology Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ODE

/-! ### Internal Helpers: Hölder Subinterval Bounds, Arzelà–Ascoli, and Bilinear Limits -/

section Helpers

private lemma one_sub_inv_toReal_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < 1 - p.toReal⁻¹ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
    linarith [inv_lt_one_of_one_lt₀ hr1]

private lemma integrableOn_lp_Icc {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (v : Lp ℝ p (volume.restrict (Icc a b))) : IntegrableOn v (Icc a b) := by
  have : Fact (volume (Icc a b) < ∞) := ⟨measure_Icc_lt_top⟩
  exact (Lp.memLp v).integrable Fact.out

private lemma setIntegral_abs_lp_subinterval_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (v : Lp ℝ p (volume.restrict (Icc a b))) :
    ∫ t in Icc c d, |v t| ≤ ‖v‖ * (d - c) ^ (1 - p.toReal⁻¹) := by
  let μ := volume.restrict (Icc a b)
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hres : μ.restrict (Icc c d) = volume.restrict (Icc c d) :=
    Measure.restrict_restrict_of_subset hsub
  have hv_int : Integrable v (volume.restrict (Icc c d)) :=
    (integrableOn_lp_Icc v).mono_set hsub
  have hmeas_cd : volume (Icc c d) = ENNReal.ofReal (d - c) := Real.volume_Icc
  have hnn : 0 ≤ ‖v‖ * (d - c) ^ (1 - p.toReal⁻¹) :=
    mul_nonneg (norm_nonneg v) (Real.rpow_nonneg (sub_nonneg.mpr hcd) _)
  have henn : ENNReal.ofReal (∫ t in Icc c d, ‖v t‖) ≤
      ENNReal.ofReal (‖v‖ * (d - c) ^ (1 - p.toReal⁻¹)) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hv_int, ← hres,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v).restrict]
    calc eLpNorm v 1 (μ.restrict (Icc c d))
        ≤ eLpNorm v p (μ.restrict (Icc c d)) *
            (μ.restrict (Icc c d) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out (Lp.aestronglyMeasurable v).restrict
      _ ≤ eLpNorm v p μ * (μ.restrict (Icc c d) univ) ^ (1 - p.toReal⁻¹) := by
          simp only [ENNReal.toReal_one, div_one, one_div]
          gcongr
          exact Measure.restrict_le_self
      _ = ENNReal.ofReal (‖v‖ * (d - c) ^ (1 - p.toReal⁻¹)) := by
          have hexp_nn : 0 ≤ 1 - p.toReal⁻¹ := by
            rcases eq_or_ne p ∞ with rfl | hp_top
            · simp
            · have hr1 : 1 ≤ p.toReal := by
                simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
              linarith [inv_le_one_of_one_le₀ hr1]
          rw [hres, Measure.restrict_apply_univ, ← Lp.eNorm_def, ← ofReal_norm, hmeas_cd,
            ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hcd) hexp_nn,
            ← ENNReal.ofReal_mul (norm_nonneg v)]
  simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff hnn).mp henn

private lemma intervalIntegral_abs_lp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (v : Lp ℝ p (volume.restrict (Icc a b))) :
    ∫ t in c..d, |v t| ≤ ‖v‖ * (d - c) ^ (1 - p.toReal⁻¹) := by
  rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_abs_lp_subinterval_le hac hcd hdb v

private lemma intervalIntegrable_abs_lp_subinterval {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (v : Lp ℝ p (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun t ↦ |v t|) volume c d := by
  have hv_abs : IntegrableOn (fun t ↦ |v t|) (Icc a b) := (integrableOn_lp_Icc v).norm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
    (hv_abs.mono_set (Icc_subset_Icc hac hdb))

private lemma intervalIntegrable_cont_mul_lp_subinterval {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b))
    (v : Lp ℝ p (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun t ↦ φ t * v t) volume c d := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hv_int : IntegrableOn v (Icc a b) := integrableOn_lp_Icc v
  have hmul : IntegrableOn (fun t ↦ φ t * v t) (Icc a b) := by
    refine (hv_int.norm.const_mul (max K 0)).mono'
      ((hφ.aestronglyMeasurable measurableSet_Icc).mul hv_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hK t ht).trans (le_max_left K 0)) (norm_nonneg _)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
    (hmul.mono_set (Icc_subset_Icc hac hdb))

private lemma exists_norm_and_abs_bound_of_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))} {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀)) :
    ∃ M Λ : ℝ, 0 ≤ M ∧ 0 ≤ Λ ∧ (∀ n, ‖u n‖ ≤ M) ∧ (∀ n, |lam n| ≤ Λ) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  obtain ⟨Λ₀, hΛ₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto lam hlam)
  refine ⟨max M₀ 0, max Λ₀ 0, le_max_right _ _, le_max_right _ _,
    fun n ↦ (hM₀ (u n) (mem_range_self n)).trans (le_max_left _ _),
    fun n ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (hΛ₀ (lam n) (mem_range_self n)).trans (le_max_left _ _)

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {a b x : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) {ψ : ℕ → ℝ → ℝ} {ψ₀ : ℝ → ℝ}
    (hψ_cont : ∀ n, ContinuousOn (ψ n) (Icc a b)) (hψ₀_cont : ContinuousOn ψ₀ (Icc a b))
    (hψ_unif : TendstoUniformlyOn ψ ψ₀ atTop (Icc a b)) :
    Tendsto (fun n ↦ ∫ t in a..x, ψ n t) atTop (𝓝 (∫ t in a..x, ψ₀ t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L : ℝ := b - a + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hev := Metric.tendstoUniformlyOn_iff.mp hψ_unif (ε / L) (div_pos hε hL_pos)
  filter_upwards [hev] with n hn
  rw [Real.dist_eq]
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  have hi_n : IntervalIntegrable (ψ n) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      ((hψ_cont n).integrableOn_Icc.mono_set hsub)
  have hi_0 : IntervalIntegrable ψ₀ volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hψ₀_cont.integrableOn_Icc.mono_set hsub)
  rw [← intervalIntegral.integral_sub hi_n hi_0, ← Real.norm_eq_abs]
  have hbnd : ‖∫ t in a..x, (ψ n t - ψ₀ t)‖ ≤ ∫ _ in a..x, (ε / L) :=
    intervalIntegral.norm_integral_le_of_norm_le hx.1
      (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hn t ⟨ht.1.le, ht.2.trans hx.2⟩).le)
      intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbnd
  have hxa : x - a < L := by dsimp [L]; linarith [hx.2]
  exact hbnd.trans_lt ((mul_lt_mul_of_pos_right hxa (div_pos hε hL_pos)).trans_eq
    (mul_div_cancel₀ ε hL_pos.ne'))

private lemma tendsto_intervalIntegral_mul_fixed_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x : ℝ} (hx : x ∈ Icc a b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {ψ₀ : ℝ → ℝ} (hψ₀_cont : ContinuousOn ψ₀ (Icc a b)) :
    Tendsto (fun n ↦ ∫ t in a..x, ψ₀ t * u n t) atTop (𝓝 (∫ t in a..x, ψ₀ t * u₀ t)) := by
  let μ := volume.restrict (Icc a b)
  have hfin : Fact (volume (Icc a b) < ∞) := ⟨measure_Icc_lt_top⟩
  let q := p.conjExponent
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let g : ℝ → ℝ := (Icc a x).indicator ψ₀
  obtain ⟨Kψ, hKψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ₀_cont
  have hg_top : MemLp g ∞ μ := by
    refine memLp_top_of_bound
      ((hψ₀_cont.aestronglyMeasurable measurableSet_Icc).indicator measurableSet_Icc)
      (max Kψ 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [g]
    by_cases htx : t ∈ Icc a x
    · rw [Set.indicator_of_mem htx]; exact (hKψ t ht).trans (le_max_left Kψ 0)
    · rw [Set.indicator_of_notMem htx, norm_zero]; exact le_max_right Kψ 0
  have hg_q : MemLp g q μ := hg_top.mono_exponent le_top
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  have hrew_g : ∀ v : Lp ℝ p μ, ∫ t, g t * v t ∂μ = ∫ t in a..x, ψ₀ t * v t := fun v ↦ by
    have h1 : (fun t ↦ g t * v t) = (Icc a x).indicator (fun t ↦ ψ₀ t * v t) := by
      ext t; dsimp [g]; by_cases ht : t ∈ Icc a x <;> simp [ht]
    rw [h1, integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hsub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]
  have hw := MeasureTheory.Lp.tendsto_integral_mul_of_tendsto_toWeakSpace hu hg_q
  simpa only [μ, hrew_g] using hw

private lemma tendsto_intervalIntegral_mul_of_tendsto_toWeakSpace_of_tendstoUniformlyOn
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {ψ : ℕ → ℝ → ℝ} {ψ₀ : ℝ → ℝ}
    (hψ_cont : ∀ n, ContinuousOn (ψ n) (Icc a b)) (hψ₀_cont : ContinuousOn ψ₀ (Icc a b))
    (hψ_unif : TendstoUniformlyOn ψ ψ₀ atTop (Icc a b)) :
    Tendsto (fun n ↦ ∫ t in a..x, ψ n t * u n t) atTop (𝓝 (∫ t in a..x, ψ₀ t * u₀ t)) := by
  have hmain := tendsto_intervalIntegral_mul_fixed_of_tendsto_toWeakSpace hx hu hψ₀_cont
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  let C : ℝ := max M₀ 0 * (b - a) ^ (1 - p.toReal⁻¹) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ max M₀ 0 * (b - a) ^ (1 - p.toReal⁻¹) :=
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
    dsimp [C]; linarith
  have hrem : Tendsto (fun n ↦ (∫ t in a..x, ψ n t * u n t) - (∫ t in a..x, ψ₀ t * u n t))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / C
    have hδ_pos : 0 < δ := div_pos hε hC_pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hψ_unif δ hδ_pos] with n hn
    rw [Real.dist_eq, sub_zero, ← intervalIntegral.integral_sub
        (intervalIntegrable_cont_mul_lp_subinterval le_rfl hx.1 hx.2 (hψ_cont n) (u n))
        (intervalIntegrable_cont_mul_lp_subinterval le_rfl hx.1 hx.2 hψ₀_cont (u n)),
      ← Real.norm_eq_abs]
    have hbnd₁ : ‖∫ t in a..x, (ψ n t * u n t - ψ₀ t * u n t)‖ ≤ ∫ t in a..x, δ * |u n t| :=
      intervalIntegral.norm_integral_le_of_norm_le hx.1
        (Eventually.of_forall fun t ht ↦ by
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hn t ⟨ht.1.le, ht.2.trans hx.2⟩).le (abs_nonneg _))
        ((intervalIntegrable_abs_lp_subinterval le_rfl hx.1 hx.2 (u n)).const_mul δ)
    rw [intervalIntegral.integral_const_mul] at hbnd₁
    have hl1 : ∫ t in a..x, |u n t| ≤ max M₀ 0 * (b - a) ^ (1 - p.toReal⁻¹) :=
      ((intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (intervalIntegrable_abs_lp_subinterval le_rfl hab le_rfl (u n))).trans
        (intervalIntegral_abs_lp_le le_rfl hab le_rfl (u n))).trans
        (mul_le_mul_of_nonneg_right ((hM₀ (u n) (mem_range_self n)).trans (le_max_left _ _))
          (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
    have hlt_C : ∫ t in a..x, |u n t| < C := by dsimp [C]; linarith
    exact hbnd₁.trans_lt ((mul_lt_mul_of_pos_left hlt_C hδ_pos).trans_eq
      (div_mul_cancel₀ ε hC_pos.ne'))
  simpa only [add_sub_cancel, add_zero] using hmain.add hrem

private lemma tendstoUniformlyOn_Icc_of_modulus_and_limit_unique
    {Y : Type*} [MetricSpace Y] {a b : ℝ} {F : ℕ → ℝ → Y} {f₀ : ℝ → Y} {Q : Set Y} {ω : ℝ → ℝ}
    (hQ : IsCompact Q) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hF_cont : ∀ n, ContinuousOn (F n) (Icc a b)) (hf₀_cont : ContinuousOn f₀ (Icc a b))
    (hmem : ∀ n, ∀ x ∈ Icc a b, F n x ∈ Q)
    (hmod : ∀ n, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (F n x) (F n y) ≤ ω |x - y|)
    (huniq : ∀ (φ : ℕ → ℕ) (g : BoundedContinuousFunction (Icc a b) Y), StrictMono φ →
      TendstoUniformly (fun k (x : Icc a b) ↦ F (φ k) x) g atTop → ∀ x : Icc a b, g x = f₀ x) :
    TendstoUniformlyOn F f₀ atTop (Icc a b) := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hval_cont : Continuous (Subtype.val : Icc a b → ℝ) := continuous_subtypeVal
  let w : ℕ → BoundedContinuousFunction (Icc a b) Y := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc a b ↦ F n x, (hF_cont n).comp_continuous hval_cont Subtype.prop⟩
  let w₀ : BoundedContinuousFunction (Icc a b) Y :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc a b ↦ f₀ x, hf₀_cont.comp_continuous hval_cont Subtype.prop⟩
  suffices htw : Tendsto w atTop (𝓝 w₀) by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp htw
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  let A : Set (BoundedContinuousFunction (Icc a b) Y) := range (fun k ↦ w (ν (σ k)))
  have hA_in : ∀ (f : BoundedContinuousFunction (Icc a b) Y) (x : Icc a b),
      f ∈ A → f x ∈ Q := by
    rintro f x ⟨k, rfl⟩
    exact hmem (ν (σ k)) x x.property
  have hA_eq : Equicontinuous ((↑) : A → Icc a b → Y) :=
    Metric.equicontinuous_of_continuity_modulus ω hω _ fun x y ⟨_, k, rfl⟩ ↦ by
      simpa only [w, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        Subtype.dist_eq, Real.dist_eq] using hmod (ν (σ k)) x x.property y y.property
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli Q hQ A hA_in hA_eq
  obtain ⟨g, -, τ, hτ, hg_lim⟩ :=
    hcomp.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  have hg_unif : TendstoUniformly (fun j (x : Icc a b) ↦ F (ν (σ (τ j))) x) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg_lim
  have hg_eq : g = w₀ := BoundedContinuousFunction.ext (huniq _ g (hνσ.comp hτ) hg_unif)
  exact ⟨fun j ↦ σ (τ j), hg_eq ▸ hg_lim⟩

end Helpers

/-! ### 1. Uniform Weak-Convergence Continuity of IVP Solutions and Prüfer Phase -/

section WeakUniformIVPAndPrufer

private lemma abs_slIVPSol_and_deriv_le_of_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b M Λ y₀ v₀ : ℝ}
    (hab : a ≤ b) {v : Lp ℝ p (volume.restrict (Icc a b))} {lam : ℝ}
    (hv : ‖v‖ ≤ M) (hlam : |lam| ≤ Λ) {x : ℝ} (hx : x ∈ Icc a b) :
    let B := (|y₀| + |v₀|) *
      Real.exp ((1 + Λ) * (b - a) + M * (b - a) ^ (1 - p.toReal⁻¹)) + 1
    |slIVPSol v lam a b y₀ v₀ x| ≤ B ∧ |slIVPSolDeriv v lam a b y₀ v₀ x| ≤ B := by
  intro B
  have hsol := isCaratheodorySLSolOn_slIVPSol hab (integrableOn_lp_Icc v) lam y₀ v₀
  have hgr := abs_sub_add_abs_sub_le_of_isCaratheodorySLSolOn hsol
    (IsCaratheodorySLSolOn.zero (lam := lam) hab (integrableOn_lp_Icc v)) x hx
  simp only [Pi.zero_apply, sub_zero, abs_zero, mul_zero, intervalIntegral.integral_zero,
    add_zero, slIVPSol_initial, slIVPSolDeriv_initial] at hgr
  have hi_abs := intervalIntegrable_abs_lp_subinterval le_rfl hab le_rfl v
  have hint_k : (∫ t in a..b, (1 + |v t - lam|)) ≤
      (1 + Λ) * (b - a) + M * (b - a) ^ (1 - p.toReal⁻¹) := by
    have hi1 : IntervalIntegrable (fun t ↦ (1 + Λ) + |v t|) volume a b :=
      intervalIntegrable_const.add hi_abs
    have hi0 : IntervalIntegrable (fun t ↦ 1 + |v t - lam|) volume a b :=
      intervalIntegrable_const.add ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        hsol.integrableOn_potential_sub.norm)
    calc ∫ t in a..b, (1 + |v t - lam|)
        ≤ ∫ t in a..b, ((1 + Λ) + |v t|) :=
          intervalIntegral.integral_mono_on hab hi0 hi1 fun t _ ↦ by
            linarith [abs_sub (v t) lam, hlam]
      _ = (1 + Λ) * (b - a) + ∫ t in a..b, |v t| := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hi_abs,
            intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
      _ ≤ (1 + Λ) * (b - a) + M * (b - a) ^ (1 - p.toReal⁻¹) := by
          linarith [intervalIntegral_abs_lp_le le_rfl hab le_rfl v,
            mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg (sub_nonneg.mpr hab) (1 - p.toReal⁻¹))]
  have hsum : |slIVPSol v lam a b y₀ v₀ x| + |slIVPSolDeriv v lam a b y₀ v₀ x| ≤ B := by
    have h1 := hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_k) (by positivity))
    dsimp [B]; linarith
  exact ⟨by linarith [abs_nonneg (slIVPSolDeriv v lam a b y₀ v₀ x)],
    by linarith [abs_nonneg (slIVPSol v lam a b y₀ v₀ x)]⟩

private lemma dist_slIVPPair_le_modulus {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b M Λ B y₀ v₀ : ℝ}
    (hab : a ≤ b) (hM_nn : 0 ≤ M) (hB_pos : 0 < B)
    {v : Lp ℝ p (volume.restrict (Icc a b))} {lam : ℝ}
    (hv : ‖v‖ ≤ M) (hlam : |lam| ≤ Λ)
    (hbnd : ∀ x ∈ Icc a b, |slIVPSol v lam a b y₀ v₀ x| ≤ B ∧
      |slIVPSolDeriv v lam a b y₀ v₀ x| ≤ B)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) :
    dist (slIVPSol v lam a b y₀ v₀ x₁, slIVPSolDeriv v lam a b y₀ v₀ x₁)
      (slIVPSol v lam a b y₀ v₀ x₂, slIVPSolDeriv v lam a b y₀ v₀ x₂) ≤
      B * ((1 + Λ) * |x₁ - x₂| + M * |x₁ - x₂| ^ (1 - p.toReal⁻¹)) := by
  have hsol := isCaratheodorySLSolOn_slIVPSol hab (integrableOn_lp_Icc v) lam y₀ v₀
  rw [Prod.dist_eq]
  dsimp only
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (slIVPSol v lam a b y₀ v₀ x₁),
    abs_sub_comm (slIVPSolDeriv v lam a b y₀ v₀ x₁), abs_sub_comm x₁ x₂,
    abs_of_nonneg (sub_nonneg.mpr hx₁₂)]
  have hdy : |slIVPSol v lam a b y₀ v₀ x₂ - slIVPSol v lam a b y₀ v₀ x₁| ≤ B * (x₂ - x₁) := by
    rw [hsol.sub_eq_intervalIntegral_left hx₁ hx₂, ← Real.norm_eq_abs]
    calc ‖∫ t in x₁..x₂, slIVPSolDeriv v lam a b y₀ v₀ t‖
        ≤ ∫ _ in x₁..x₂, B :=
          intervalIntegral.norm_integral_le_of_norm_le hx₁₂
            (Eventually.of_forall fun t ht ↦ by
              rw [Real.norm_eq_abs]; exact (hbnd t ⟨hx₁.1.trans ht.1.le, ht.2.trans hx₂.2⟩).2)
            intervalIntegrable_const
      _ = B * (x₂ - x₁) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hdy' : |slIVPSolDeriv v lam a b y₀ v₀ x₂ - slIVPSolDeriv v lam a b y₀ v₀ x₁| ≤
      B * (Λ * (x₂ - x₁) + M * (x₂ - x₁) ^ (1 - p.toReal⁻¹)) := by
    rw [hsol.sub_eq_intervalIntegral_right hx₁ hx₂, ← Real.norm_eq_abs]
    have hi_abs := intervalIntegrable_abs_lp_subinterval hx₁.1 hx₁₂ hx₂.2 v
    calc ‖∫ t in x₁..x₂, (v t - lam) * slIVPSol v lam a b y₀ v₀ t‖
        ≤ ∫ t in x₁..x₂, B * (Λ + |v t|) :=
          intervalIntegral.norm_integral_le_of_norm_le hx₁₂
            (Eventually.of_forall fun t ht ↦ by
              rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul (hbnd t ⟨hx₁.1.trans ht.1.le, ht.2.trans hx₂.2⟩).1
                (by linarith [abs_sub (v t) lam, hlam]) (abs_nonneg _) hB_pos.le)
            ((intervalIntegrable_const.add hi_abs).const_mul B)
      _ = B * (Λ * (x₂ - x₁) + ∫ t in x₁..x₂, |v t|) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const hi_abs,
            intervalIntegral.integral_const, smul_eq_mul, mul_comm (x₂ - x₁)]
      _ ≤ B * (Λ * (x₂ - x₁) + M * (x₂ - x₁) ^ (1 - p.toReal⁻¹)) := by
          gcongr
          exact (intervalIntegral_abs_lp_le hx₁.1 hx₁₂ hx₂.2 v).trans
            (mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg (sub_nonneg.mpr hx₁₂) _))
  have hnn_pow : 0 ≤ M * (x₂ - x₁) ^ (1 - p.toReal⁻¹) :=
    mul_nonneg hM_nn (Real.rpow_nonneg (sub_nonneg.mpr hx₁₂) (1 - p.toReal⁻¹))
  have hnn_dx : 0 ≤ x₂ - x₁ := sub_nonneg.mpr hx₁₂
  have hΛ_nn : 0 ≤ Λ := (abs_nonneg lam).trans hlam
  exact max_le (hdy.trans (mul_le_mul_of_nonneg_left (by nlinarith) hB_pos.le))
    (hdy'.trans (mul_le_mul_of_nonneg_left (by nlinarith) hB_pos.le))

private lemma isCaratheodorySLSolOn_of_subseq_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (hab : a ≤ b) {v : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (v k))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {μk : ℕ → ℝ} {lam₀ y₀ v₀ : ℝ} (hμ : Tendsto μk atTop (𝓝 lam₀))
    {g₁ g₂ : ℝ → ℝ} (hg₁_cont : ContinuousOn g₁ (Icc a b)) (hg₂_cont : ContinuousOn g₂ (Icc a b))
    (hg₁_a : g₁ a = y₀) (hg₂_a : g₂ a = v₀)
    (hunif₁ : TendstoUniformlyOn (fun k ↦ slIVPSol (v k) (μk k) a b y₀ v₀) g₁ atTop (Icc a b))
    (hunif₂ : TendstoUniformlyOn (fun k ↦ slIVPSolDeriv (v k) (μk k) a b y₀ v₀)
      g₂ atTop (Icc a b)) :
    IsCaratheodorySLSolOn u₀ lam₀ a b g₁ g₂ := by
  have hsol_k : ∀ k, IsCaratheodorySLSolOn (v k) (μk k) a b
      (slIVPSol (v k) (μk k) a b y₀ v₀) (slIVPSolDeriv (v k) (μk k) a b y₀ v₀) :=
    fun k ↦ isCaratheodorySLSolOn_slIVPSol hab (integrableOn_lp_Icc (v k)) (μk k) y₀ v₀
  refine ⟨hab, integrableOn_lp_Icc u₀, hg₁_cont, hg₂_cont, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hrhs := (tendsto_intervalIntegral_of_tendstoUniformlyOn hab hx
      (fun k ↦ (hsol_k k).continuousOn_right) hg₂_cont hunif₂).const_add (g₁ a)
    exact tendsto_nhds_unique (hunif₁.tendsto_at hx) (hrhs.congr fun k ↦ by
      rw [(hsol_k k).eq_add_intervalIntegral_left x hx, slIVPSol_initial, hg₁_a])
  · have hterm₁ := tendsto_intervalIntegral_mul_of_tendsto_toWeakSpace_of_tendstoUniformlyOn
      hab hx hv (fun k ↦ (hsol_k k).continuousOn_left) hg₁_cont hunif₁
    have hterm₂ := hμ.mul (tendsto_intervalIntegral_of_tendstoUniformlyOn hab hx
      (fun k ↦ (hsol_k k).continuousOn_left) hg₁_cont hunif₁)
    have heq_k : ∀ k, slIVPSolDeriv (v k) (μk k) a b y₀ v₀ x =
        g₂ a + ((∫ t in a..x, slIVPSol (v k) (μk k) a b y₀ v₀ t * v k t) -
          μk k * ∫ t in a..x, slIVPSol (v k) (μk k) a b y₀ v₀ t) := fun k ↦ by
      have hyk_cont := (hsol_k k).continuousOn_left
      have hi_uy := intervalIntegrable_cont_mul_lp_subinterval le_rfl hx.1 hx.2 hyk_cont (v k)
      have hi_ly : IntervalIntegrable
          (fun t ↦ μk k * slIVPSol (v k) (μk k) a b y₀ v₀ t) volume a x :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          ((continuousOn_const.mul hyk_cont).integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
      rw [(hsol_k k).eq_add_intervalIntegral_right x hx, slIVPSolDeriv_initial, hg₂_a]
      congr 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_uy hi_ly]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hlim_eq : g₂ x = g₂ a + ((∫ t in a..x, g₁ t * u₀ t) - lam₀ * ∫ t in a..x, g₁ t) :=
      tendsto_nhds_unique (hunif₂.tendsto_at hx)
        (((hterm₁.sub hterm₂).const_add (g₂ a)).congr fun k ↦ (heq_k k).symm)
    have hi_u₀g₁ := intervalIntegrable_cont_mul_lp_subinterval le_rfl hx.1 hx.2 hg₁_cont u₀
    have hi_l₀g₁ : IntervalIntegrable (fun t ↦ lam₀ * g₁ t) volume a x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        ((continuousOn_const.mul hg₁_cont).integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
    rw [hlim_eq]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_u₀g₁ hi_l₀g₁]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma tendstoUniformlyOn_slIVPPair_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀))
    (y₀ v₀ : ℝ) :
    TendstoUniformlyOn
      (fun n x ↦ (slIVPSol (u n) (lam n) a b y₀ v₀ x, slIVPSolDeriv (u n) (lam n) a b y₀ v₀ x))
      (fun x ↦ (slIVPSol u₀ lam₀ a b y₀ v₀ x, slIVPSolDeriv u₀ lam₀ a b y₀ v₀ x))
      atTop (Icc a b) := by
  obtain ⟨M, Λ, hM_nn, -, hM, hΛ⟩ := exists_norm_and_abs_bound_of_tendsto hu hlam
  let α : ℝ := 1 - p.toReal⁻¹
  have hα_pos : 0 < α := one_sub_inv_toReal_pos hp
  have hsol_n : ∀ n, IsCaratheodorySLSolOn (u n) (lam n) a b
      (slIVPSol (u n) (lam n) a b y₀ v₀) (slIVPSolDeriv (u n) (lam n) a b y₀ v₀) :=
    fun n ↦ isCaratheodorySLSolOn_slIVPSol hab (integrableOn_lp_Icc (u n)) (lam n) y₀ v₀
  have hsol_0 := isCaratheodorySLSolOn_slIVPSol hab (integrableOn_lp_Icc u₀) lam₀ y₀ v₀
  let B : ℝ := (|y₀| + |v₀|) * Real.exp ((1 + Λ) * (b - a) + M * (b - a) ^ α) + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ (|y₀| + |v₀|) * Real.exp ((1 + Λ) * (b - a) + M * (b - a) ^ α) := by positivity
    dsimp [B]; linarith
  have hbnd_n : ∀ n, ∀ x ∈ Icc a b,
      |slIVPSol (u n) (lam n) a b y₀ v₀ x| ≤ B ∧
        |slIVPSolDeriv (u n) (lam n) a b y₀ v₀ x| ≤ B :=
    fun n _ hx ↦ abs_slIVPSol_and_deriv_le_of_bounds hab (hM n) (hΛ n) hx
  let ω : ℝ → ℝ := fun r ↦ B * ((1 + Λ) * |r| + M * |r| ^ α)
  have hω_lim : Tendsto ω (𝓝 0) (𝓝 0) := by
    have hc : Continuous ω := continuous_const.mul ((continuous_const.mul continuous_abs).add
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le)))
    simpa [ω, Real.zero_rpow hα_pos.ne'] using hc.tendsto 0
  refine tendstoUniformlyOn_Icc_of_modulus_and_limit_unique
    (Q := Icc (-B) B ×ˢ Icc (-B) B) (isCompact_Icc.prod isCompact_Icc) hω_lim
    (fun n ↦ (hsol_n n).continuousOn_left.prodMk (hsol_n n).continuousOn_right)
    (hsol_0.continuousOn_left.prodMk hsol_0.continuousOn_right)
    (fun n x hx ↦ ⟨abs_le.mp (hbnd_n n x hx).1, abs_le.mp (hbnd_n n x hx).2⟩)
    (fun n x hx y hy ↦ (le_total x y).elim
      (fun hxy ↦ by
        simpa only [ω, α, abs_abs] using
          dist_slIVPPair_le_modulus hab hM_nn hB_pos (hM n) (hΛ n) (hbnd_n n) hx hy hxy)
      fun hyx ↦ by
        rw [dist_comm, abs_sub_comm]
        simpa only [ω, α, abs_abs] using
          dist_slIVPPair_le_modulus hab hM_nn hB_pos (hM n) (hΛ n) (hbnd_n n) hy hx hyx)
    fun φ g hφ hg_unif ↦ ?_
  let g₁ : ℝ → ℝ := IccExtend hab (fun x ↦ (g x).1)
  let g₂ : ℝ → ℝ := IccExtend hab (fun x ↦ (g x).2)
  have hg₁_cont : ContinuousOn g₁ (Icc a b) :=
    (Continuous.Icc_extend' (continuous_fst.comp g.continuous)).continuousOn
  have hg₂_cont : ContinuousOn g₂ (Icc a b) :=
    (Continuous.Icc_extend' (continuous_snd.comp g.continuous)).continuousOn
  have hg₁_eq : ∀ x (hx : x ∈ Icc a b), g₁ x = (g ⟨x, hx⟩).1 :=
    fun x hx ↦ IccExtend_of_mem hab (fun y ↦ (g y).1) hx
  have hg₂_eq : ∀ x (hx : x ∈ Icc a b), g₂ x = (g ⟨x, hx⟩).2 :=
    fun x hx ↦ IccExtend_of_mem hab (fun y ↦ (g y).2) hx
  have hunif₁ : TendstoUniformlyOn (fun k ↦ slIVPSol (u (φ k)) (lam (φ k)) a b y₀ v₀)
      g₁ atTop (Icc a b) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
    filter_upwards [Metric.tendstoUniformly_iff.mp hg_unif ε hε] with k hk t ht
    rw [hg₁_eq t ht]; exact (le_max_left _ _).trans_lt (hk ⟨t, ht⟩)
  have hunif₂ : TendstoUniformlyOn (fun k ↦ slIVPSolDeriv (u (φ k)) (lam (φ k)) a b y₀ v₀)
      g₂ atTop (Icc a b) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
    filter_upwards [Metric.tendstoUniformly_iff.mp hg_unif ε hε] with k hk t ht
    rw [hg₂_eq t ht]; exact (le_max_right _ _).trans_lt (hk ⟨t, ht⟩)
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hg₁_a : g₁ a = y₀ := tendsto_nhds_unique (hunif₁.tendsto_at ha)
    (by simp only [slIVPSol_initial]; exact tendsto_const_nhds)
  have hg₂_a : g₂ a = v₀ := tendsto_nhds_unique (hunif₂.tendsto_at ha)
    (by simp only [slIVPSolDeriv_initial]; exact tendsto_const_nhds)
  have hg_sol := isCaratheodorySLSolOn_of_subseq_limit hab (hu.comp hφ.tendsto_atTop)
    (hlam.comp hφ.tendsto_atTop) hg₁_cont hg₂_cont hg₁_a hg₂_a hunif₁ hunif₂
  have huniq_sol := eqOn_of_isCaratheodorySLSolOn hg_sol hsol_0 ha
    (by simp [hg₁_a]) (by simp [hg₂_a])
  intro ⟨x, hx⟩
  exact Prod.ext ((hg₁_eq x hx).symm.trans (huniq_sol.1 hx))
    ((hg₂_eq x hx).symm.trans (huniq_sol.2 hx))

/-- **Uniform weak-convergence continuity of `ODE.slIVPSol`** on `Icc a b` (`1 < p`, `a ≤ b`): if
`u_n ⇀ u₀` weakly in `Lp ℝ p (volume.restrict (Icc a b))` and `lam_n → lam₀` in `ℝ`, then
`slIVPSol (u n) (lam n) a b y₀ v₀` converges uniformly on `Icc a b` to
`slIVPSol u₀ lam₀ a b y₀ v₀`. -/
theorem tendstoUniformlyOn_slIVPSol_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀))
    (y₀ v₀ : ℝ) :
    TendstoUniformlyOn (fun n ↦ slIVPSol (u n) (lam n) a b y₀ v₀)
      (slIVPSol u₀ lam₀ a b y₀ v₀) atTop (Icc a b) := by
  have hpair := tendstoUniformlyOn_slIVPPair_of_tendsto_toWeakSpace hp hab hu hlam y₀ v₀
  rw [Metric.tendstoUniformlyOn_iff] at hpair ⊢
  intro ε hε
  filter_upwards [hpair ε hε] with n hn x hx using (le_max_left _ _).trans_lt (hn x hx)

/-- **Uniform weak-convergence continuity of `ODE.slIVPSolDeriv`** on `Icc a b` (`1 < p`, `a ≤ b`):
if `u_n ⇀ u₀` weakly in `Lp ℝ p (volume.restrict (Icc a b))` and `lam_n → lam₀` in `ℝ`, then
`slIVPSolDeriv (u n) (lam n) a b y₀ v₀` converges uniformly on `Icc a b` to
`slIVPSolDeriv u₀ lam₀ a b y₀ v₀`. -/
theorem tendstoUniformlyOn_slIVPSolDeriv_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀))
    (y₀ v₀ : ℝ) :
    TendstoUniformlyOn (fun n ↦ slIVPSolDeriv (u n) (lam n) a b y₀ v₀)
      (slIVPSolDeriv u₀ lam₀ a b y₀ v₀) atTop (Icc a b) := by
  have hpair := tendstoUniformlyOn_slIVPPair_of_tendsto_toWeakSpace hp hab hu hlam y₀ v₀
  rw [Metric.tendstoUniformlyOn_iff] at hpair ⊢
  intro ε hε
  filter_upwards [hpair ε hε] with n hn x hx using (le_max_right _ _).trans_lt (hn x hx)

/-- **Uniform weak-convergence continuity of `ODE.slFundamentalS`** on `Icc a b` (`1 < p`,
`a ≤ b`). -/
theorem tendstoUniformlyOn_slFundamentalS_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀)) :
    TendstoUniformlyOn (fun n ↦ slFundamentalS (u n) (lam n) a b)
      (slFundamentalS u₀ lam₀ a b) atTop (Icc a b) := by
  simp_rw [slFundamentalS_def]
  exact tendstoUniformlyOn_slIVPSol_of_tendsto_toWeakSpace hp hab hu hlam 0 1

/-- **Uniform weak-convergence continuity of `ODE.slFundamentalSDeriv`** on `Icc a b` (`1 < p`,
`a ≤ b`). -/
theorem tendstoUniformlyOn_slFundamentalSDeriv_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀)) :
    TendstoUniformlyOn (fun n ↦ slFundamentalSDeriv (u n) (lam n) a b)
      (slFundamentalSDeriv u₀ lam₀ a b) atTop (Icc a b) := by
  simp_rw [slFundamentalSDeriv_def]
  exact tendstoUniformlyOn_slIVPSolDeriv_of_tendsto_toWeakSpace hp hab hu hlam 0 1

/-- **Uniform weak-convergence continuity of `ODE.slFundamentalC`** on `Icc a b` (`1 < p`,
`a ≤ b`). -/
theorem tendstoUniformlyOn_slFundamentalC_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀)) :
    TendstoUniformlyOn (fun n ↦ slFundamentalC (u n) (lam n) a b)
      (slFundamentalC u₀ lam₀ a b) atTop (Icc a b) := by
  simp_rw [slFundamentalC_def]
  exact tendstoUniformlyOn_slIVPSol_of_tendsto_toWeakSpace hp hab hu hlam 1 0

/-- **Uniform weak-convergence continuity of `ODE.slFundamentalCDeriv`** on `Icc a b` (`1 < p`,
`a ≤ b`). -/
theorem tendstoUniformlyOn_slFundamentalCDeriv_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀)) :
    TendstoUniformlyOn (fun n ↦ slFundamentalCDeriv (u n) (lam n) a b)
      (slFundamentalCDeriv u₀ lam₀ a b) atTop (Icc a b) := by
  simp_rw [slFundamentalCDeriv_def]
  exact tendstoUniformlyOn_slIVPSolDeriv_of_tendsto_toWeakSpace hp hab hu hlam 1 0

private lemma abs_cos_sq_sub_cos_sq_le_two_mul (x y : ℝ) :
    |Real.cos x ^ 2 - Real.cos y ^ 2| ≤ 2 * |x - y| := by
  have h1 : Real.cos x ^ 2 - Real.cos y ^ 2 =
      (Real.cos x + Real.cos y) * (Real.cos x - Real.cos y) := by ring
  rw [h1, abs_mul]
  have hsum : |Real.cos x + Real.cos y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])
  have hdiff : |Real.cos x - Real.cos y| ≤ |x - y| := by
    simpa only [Real.dist_eq, one_mul, NNReal.coe_one] using Real.lipschitzWith_cos.dist_le_mul x y
  exact mul_le_mul hsum hdiff (abs_nonneg _) zero_le_two

private lemma abs_sin_sq_sub_sin_sq_le_two_mul (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ 2 * |x - y| := by
  have h1 : Real.sin x ^ 2 - Real.sin y ^ 2 = -(Real.cos x ^ 2 - Real.cos y ^ 2) := by
    linarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  rw [h1, abs_neg]
  exact abs_cos_sq_sub_cos_sq_le_two_mul x y

private lemma abs_slPruferPhase_sub_le_modulus {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b M Λ : ℝ}
    (hab : a ≤ b) {v : Lp ℝ p (volume.restrict (Icc a b))} {lam : ℝ}
    (hv : ‖v‖ ≤ M) (hlam : |lam| ≤ Λ) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) :
    |slPruferPhase v lam a b x₂ - slPruferPhase v lam a b x₁| ≤
      (1 + Λ) * (x₂ - x₁) + M * (x₂ - x₁) ^ (1 - p.toReal⁻¹) := by
  let θ := slPruferPhase v lam a b
  let fn : ℝ → ℝ := fun t ↦ Real.cos (θ t) ^ 2 + (lam - v t) * Real.sin (θ t) ^ 2
  have hv_int := integrableOn_lp_Icc v
  have hθ_cont := continuousOn_slPruferPhase hab hv_int lam
  have hfn_int : IntegrableOn fn (Icc a b) := by
    have hcos_int : IntegrableOn (fun t ↦ Real.cos (θ t) ^ 2) (Icc a b) :=
      ((Real.continuous_cos.comp_continuousOn hθ_cont).pow 2).integrableOn_Icc
    have hsin_cont : ContinuousOn (fun t ↦ Real.sin (θ t) ^ 2) (Icc a b) :=
      (Real.continuous_sin.comp_continuousOn hθ_cont).pow 2
    obtain ⟨Ks, hKs⟩ := isCompact_Icc.exists_bound_of_continuousOn hsin_cont
    have hl_int : IntegrableOn (fun t ↦ lam - v t) (Icc a b) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hv_int
    refine hcos_int.add ((hl_int.norm.mul_const (max Ks 0)).mono'
      (hl_int.aestronglyMeasurable.mul (hsin_cont.aestronglyMeasurable measurableSet_Icc)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hKs t ht).trans (le_max_left Ks 0)) (norm_nonneg _)
  have hsub_eq : θ x₂ - θ x₁ = ∫ t in x₁..x₂, fn t := by
    have h2 := slPruferPhase_eq_intervalIntegral (lam := lam) hab hv_int hx₂
    have h1 := slPruferPhase_eq_intervalIntegral (lam := lam) hab hv_int hx₁
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx₁.1).mpr
        (hfn_int.mono_set (Icc_subset_Icc_right hx₁.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx₁₂).mpr
        (hfn_int.mono_set (Icc_subset_Icc hx₁.1 hx₂.2)))
    change (∫ t in a..x₁, fn t) + (∫ t in x₁..x₂, fn t) = ∫ t in a..x₂, fn t at hadj
    change θ x₂ = ∫ t in a..x₂, fn t at h2
    change θ x₁ = ∫ t in a..x₁, fn t at h1
    linarith
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hi_abs := intervalIntegrable_abs_lp_subinterval hx₁.1 hx₁₂ hx₂.2 v
  calc ‖∫ t in x₁..x₂, fn t‖
      ≤ ∫ t in x₁..x₂, ((1 + Λ) + |v t|) :=
        intervalIntegral.norm_integral_le_of_norm_le hx₁₂
          (Eventually.of_forall fun t _ ↦ by
            dsimp only [fn]
            rw [Real.norm_eq_abs]
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (sq_nonneg (Real.cos (θ t))), abs_mul,
              abs_of_nonneg (sq_nonneg (Real.sin (θ t)))]
            have hm1 : |lam - v t| * Real.sin (θ t) ^ 2 ≤ Λ + |v t| :=
              ((mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (abs_nonneg _)).trans_eq
                (mul_one _)).trans (by linarith [abs_sub lam (v t), hlam])
            linarith [Real.cos_sq_le_one (θ t)])
          (intervalIntegrable_const.add hi_abs)
    _ = (1 + Λ) * (x₂ - x₁) + ∫ t in x₁..x₂, |v t| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hi_abs,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (x₂ - x₁)]
    _ ≤ (1 + Λ) * (x₂ - x₁) + M * (x₂ - x₁) ^ (1 - p.toReal⁻¹) := by
        linarith [intervalIntegral_abs_lp_le hx₁.1 hx₁₂ hx₂.2 v,
          mul_le_mul_of_nonneg_right hv
            (Real.rpow_nonneg (sub_nonneg.mpr hx₁₂) (1 - p.toReal⁻¹))]

private lemma slPruferPhase_volterra_of_subseq_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (hab : a ≤ b) {v : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (v k))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {μk : ℕ → ℝ} {lam₀ : ℝ} (hμ : Tendsto μk atTop (𝓝 lam₀))
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc a b))
    (hθ_unif : TendstoUniformlyOn (fun k ↦ slPruferPhase (v k) (μk k) a b) ψ atTop (Icc a b)) :
    ∀ x ∈ Icc a b,
      ψ x = ∫ t in a..x, (Real.cos (ψ t) ^ 2 + (lam₀ - u₀ t) * Real.sin (ψ t) ^ 2) := by
  have hθk_cont : ∀ k, ContinuousOn (slPruferPhase (v k) (μk k) a b) (Icc a b) :=
    fun k ↦ continuousOn_slPruferPhase hab (integrableOn_lp_Icc (v k)) (μk k)
  have hcos_unif : TendstoUniformlyOn
      (fun k t ↦ Real.cos (slPruferPhase (v k) (μk k) a b t) ^ 2)
      (fun t ↦ Real.cos (ψ t) ^ 2) atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hθ_unif (ε / 2) (half_pos hε)]
        with k hk t ht
      have hlt := hk t ht; rw [Real.dist_eq] at hlt ⊢
      linarith [abs_cos_sq_sub_cos_sq_le_two_mul (ψ t) (slPruferPhase (v k) (μk k) a b t)]
  have hsin_unif : TendstoUniformlyOn
      (fun k t ↦ Real.sin (slPruferPhase (v k) (μk k) a b t) ^ 2)
      (fun t ↦ Real.sin (ψ t) ^ 2) atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hθ_unif (ε / 2) (half_pos hε)]
        with k hk t ht
      have hlt := hk t ht; rw [Real.dist_eq] at hlt ⊢
      linarith [abs_sin_sq_sub_sin_sq_le_two_mul (ψ t) (slPruferPhase (v k) (μk k) a b t)]
  have hcos_k : ∀ k, ContinuousOn (fun t ↦ Real.cos (slPruferPhase (v k) (μk k) a b t) ^ 2)
      (Icc a b) := fun k ↦ (Real.continuous_cos.comp_continuousOn (hθk_cont k)).pow 2
  have hsin_k : ∀ k, ContinuousOn (fun t ↦ Real.sin (slPruferPhase (v k) (μk k) a b t) ^ 2)
      (Icc a b) := fun k ↦ (Real.continuous_sin.comp_continuousOn (hθk_cont k)).pow 2
  have hcos₀ : ContinuousOn (fun t ↦ Real.cos (ψ t) ^ 2) (Icc a b) :=
    (Real.continuous_cos.comp_continuousOn hψ_cont).pow 2
  have hsin₀ : ContinuousOn (fun t ↦ Real.sin (ψ t) ^ 2) (Icc a b) :=
    (Real.continuous_sin.comp_continuousOn hψ_cont).pow 2
  intro x hx
  have hcos_lim := tendsto_intervalIntegral_of_tendstoUniformlyOn hab hx hcos_k hcos₀ hcos_unif
  have hsin_lim := hμ.mul
    (tendsto_intervalIntegral_of_tendstoUniformlyOn hab hx hsin_k hsin₀ hsin_unif)
  have humul_lim := tendsto_intervalIntegral_mul_of_tendsto_toWeakSpace_of_tendstoUniformlyOn
    hab hx hv hsin_k hsin₀ hsin_unif
  have heq_k : ∀ k, slPruferPhase (v k) (μk k) a b x =
      ((∫ t in a..x, Real.cos (slPruferPhase (v k) (μk k) a b t) ^ 2) +
        μk k * ∫ t in a..x, Real.sin (slPruferPhase (v k) (μk k) a b t) ^ 2) -
        ∫ t in a..x, Real.sin (slPruferPhase (v k) (μk k) a b t) ^ 2 * v k t := fun k ↦ by
    have hi_cos : IntervalIntegrable
        (fun t ↦ Real.cos (slPruferPhase (v k) (μk k) a b t) ^ 2) volume a x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        ((hcos_k k).integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
    have hi_lsin : IntervalIntegrable
        (fun t ↦ μk k * Real.sin (slPruferPhase (v k) (μk k) a b t) ^ 2) volume a x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        ((continuousOn_const.mul (hsin_k k)).integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
    have hi_usin := intervalIntegrable_cont_mul_lp_subinterval le_rfl hx.1 hx.2 (hsin_k k) (v k)
    rw [slPruferPhase_eq_intervalIntegral hab (integrableOn_lp_Icc (v k)) hx,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_cos hi_lsin,
      ← intervalIntegral.integral_sub (hi_cos.add hi_lsin) hi_usin]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hlim_eq : ψ x =
      ((∫ t in a..x, Real.cos (ψ t) ^ 2) + lam₀ * ∫ t in a..x, Real.sin (ψ t) ^ 2) -
        ∫ t in a..x, Real.sin (ψ t) ^ 2 * u₀ t :=
    tendsto_nhds_unique (hθ_unif.tendsto_at hx)
      (((hcos_lim.add hsin_lim).sub humul_lim).congr fun k ↦ (heq_k k).symm)
  have hcos₀_iv : IntervalIntegrable (fun t ↦ Real.cos (ψ t) ^ 2) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hcos₀.integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
  have hlsin₀_iv : IntervalIntegrable (fun t ↦ lam₀ * Real.sin (ψ t) ^ 2) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      ((continuousOn_const.mul hsin₀).integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
  have husin₀_iv := intervalIntegrable_cont_mul_lp_subinterval le_rfl hx.1 hx.2 hsin₀ u₀
  rw [hlim_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hcos₀_iv hlsin₀_iv,
    ← intervalIntegral.integral_sub (hcos₀_iv.add hlsin₀_iv) husin₀_iv]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- **Uniform weak-convergence continuity of `ODE.slPruferPhase`** on `Icc a b` (`1 < p`, `a ≤ b`):
if `u_n ⇀ u₀` weakly in `Lp ℝ p (volume.restrict (Icc a b))` and `lam_n → lam₀` in `ℝ`, then
`slPruferPhase (u n) (lam n) a b` converges uniformly on `Icc a b` to
`slPruferPhase u₀ lam₀ a b`. -/
theorem tendstoUniformlyOn_slPruferPhase_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀)) :
    TendstoUniformlyOn (fun n ↦ slPruferPhase (u n) (lam n) a b)
      (slPruferPhase u₀ lam₀ a b) atTop (Icc a b) := by
  obtain ⟨M, Λ, hM_nn, hΛ_nn, hM, hΛ⟩ := exists_norm_and_abs_bound_of_tendsto hu hlam
  let α : ℝ := 1 - p.toReal⁻¹
  have hα_pos : 0 < α := one_sub_inv_toReal_pos hp
  let ω : ℝ → ℝ := fun r ↦ (1 + Λ) * |r| + M * |r| ^ α
  have hω_lim : Tendsto ω (𝓝 0) (𝓝 0) := by
    have hc : Continuous ω := (continuous_const.mul continuous_abs).add
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le))
    simpa [ω, Real.zero_rpow hα_pos.ne'] using hc.tendsto 0
  let B : ℝ := ω (b - a)
  have hbnd_n : ∀ n, ∀ x ∈ Icc a b, slPruferPhase (u n) (lam n) a b x ∈ Icc (-B) B := by
    intro n x hx
    have h0 := abs_slPruferPhase_sub_le_modulus hab (hM n) (hΛ n) (left_mem_Icc.mpr hab) hx hx.1
    rw [slPruferPhase_initial, sub_zero] at h0
    have hxa : x - a ≤ b - a := by linarith [hx.2]
    have hmono : (1 + Λ) * (x - a) + M * (x - a) ^ α ≤ B := by
      dsimp [B, ω]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact add_le_add (mul_le_mul_of_nonneg_left hxa (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) hxa hα_pos.le) hM_nn)
    exact abs_le.mp (h0.trans hmono)
  refine tendstoUniformlyOn_Icc_of_modulus_and_limit_unique
    (Q := Icc (-B) B) isCompact_Icc hω_lim
    (fun n ↦ continuousOn_slPruferPhase hab (integrableOn_lp_Icc (u n)) (lam n))
    (continuousOn_slPruferPhase hab (integrableOn_lp_Icc u₀) lam₀) hbnd_n
    (fun n x hx y hy ↦ (le_total x y).elim
      (fun hxy ↦ by
        rw [Real.dist_eq, abs_sub_comm, abs_sub_comm x y]
        simpa only [ω, abs_of_nonneg (sub_nonneg.mpr hxy)] using
          abs_slPruferPhase_sub_le_modulus hab (hM n) (hΛ n) hx hy hxy)
      (fun hyx ↦ by
        rw [Real.dist_eq]
        simpa only [ω, abs_of_nonneg (sub_nonneg.mpr hyx)] using
          abs_slPruferPhase_sub_le_modulus hab (hM n) (hΛ n) hy hx hyx))
    fun φ g hφ hg_unif ↦ ?_
  let ψ : ℝ → ℝ := IccExtend hab g
  have hψ_cont : ContinuousOn ψ (Icc a b) := (Continuous.Icc_extend' g.continuous).continuousOn
  have hψ_eq : ∀ x (hx : x ∈ Icc a b), ψ x = g ⟨x, hx⟩ := fun x hx ↦ IccExtend_of_mem hab g hx
  have hθ_sub_unif : TendstoUniformlyOn (fun k ↦ slPruferPhase (u (φ k)) (lam (φ k)) a b)
      ψ atTop (Icc a b) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
    filter_upwards [Metric.tendstoUniformly_iff.mp hg_unif ε hε] with k hk t ht
    rw [hψ_eq t ht]; exact hk ⟨t, ht⟩
  have huniq_θ := eqOn_slPruferPhase_of_eq_intervalIntegral hab (integrableOn_lp_Icc u₀) hψ_cont
    (slPruferPhase_volterra_of_subseq_limit hab (hu.comp hφ.tendsto_atTop)
      (hlam.comp hφ.tendsto_atTop) hψ_cont hθ_sub_unif)
  exact fun ⟨x, hx⟩ ↦ (hψ_eq x hx).symm.trans (huniq_θ hx)

/-- **Weak-convergence continuity of the terminal Prüfer phase** `slPruferPhase (u n) (lam n) a b b`
(`1 < p`, `a ≤ b`). -/
theorem tendsto_slPruferPhase_terminal_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀)) :
    Tendsto (fun n ↦ slPruferPhase (u n) (lam n) a b b)
      atTop (𝓝 (slPruferPhase u₀ lam₀ a b b)) :=
  (tendstoUniformlyOn_slPruferPhase_of_tendsto_toWeakSpace hp hab hu hlam).tendsto_at
    (right_mem_Icc.mpr hab)

end WeakUniformIVPAndPrufer

/-! ### 2. Weak Sequential Continuity of Dirichlet Eigenvalues, Eigenfunctions, and Nodes -/

section WeakDirichletSpectrum

/-- **Weak sequential continuity of Dirichlet eigenvalues** on `Lp ℝ p (volume.restrict (Icc a b))`
(`1 < p`, `a < b`, `1 ≤ m`): if `u_n ⇀ u₀` weakly, then
`slDirichletEigenvalue (u n) a b m → slDirichletEigenvalue u₀ a b m`. -/
theorem tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀))) :
    Tendsto (fun n ↦ slDirichletEigenvalue (u n) a b m)
      atTop (𝓝 (slDirichletEigenvalue u₀ a b m)) := by
  have hq₀ := integrableOn_lp_Icc u₀
  refine tendsto_order.mpr ⟨fun μ_lo hlo ↦ ?_, fun μ_hi hhi ↦ ?_⟩
  · have hθ_lt : slPruferPhase u₀ μ_lo a b b < (m : ℝ) * Real.pi :=
      (slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue hab hq₀ hm).mpr hlo
    have hlim := tendsto_slPruferPhase_terminal_of_tendsto_toWeakSpace hp hab.le hu
      (tendsto_const_nhds (x := μ_lo))
    filter_upwards [hlim.eventually (Iio_mem_nhds hθ_lt)] with n hn
    exact (slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue hab
      (integrableOn_lp_Icc (u n)) hm).mp hn
  · have hθ_gt : (m : ℝ) * Real.pi < slPruferPhase u₀ μ_hi a b b :=
      (nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt hab hq₀ hm).mpr hhi
    have hlim := tendsto_slPruferPhase_terminal_of_tendsto_toWeakSpace hp hab.le hu
      (tendsto_const_nhds (x := μ_hi))
    filter_upwards [hlim.eventually (Ioi_mem_nhds hθ_gt)] with n hn
    exact (nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt hab
      (integrableOn_lp_Icc (u n)) hm).mp hn

private lemma tendstoUniformlyOn_sq_of_tendstoUniformlyOn {a b : ℝ} {F : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf₀_cont : ContinuousOn f₀ (Icc a b)) (hF : TendstoUniformlyOn F f₀ atTop (Icc a b)) :
    TendstoUniformlyOn (fun n x ↦ (F n x) ^ 2) (fun x ↦ (f₀ x) ^ 2) atTop (Icc a b) := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₀_cont
  let K : ℝ := max K₀ 0 + 1
  have hK_pos : 0 < K := by have := le_max_right K₀ 0; dsimp [K]; linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos two_pos hK_pos))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF δ hδ_pos] with n hn x hx
  have hd := hn x hx; rw [Real.dist_eq] at hd ⊢
  have hf₀_le : |f₀ x| ≤ max K₀ 0 := by
    simpa only [Real.norm_eq_abs] using (hK₀ x hx).trans (le_max_left K₀ 0)
  have hFn_le : |F n x| ≤ K := by
    have hd1 : |F n x - f₀ x| ≤ 1 := (abs_sub_comm (f₀ x) (F n x) ▸ hd.le).trans (min_le_left 1 _)
    dsimp [K]; linarith [abs_sub_abs_le_abs_sub (F n x) (f₀ x)]
  have hsum_le : |f₀ x + F n x| ≤ 2 * K :=
    (abs_add_le _ _).trans (by dsimp [K] at hFn_le ⊢; linarith)
  calc |(f₀ x) ^ 2 - (F n x) ^ 2|
      = |f₀ x + F n x| * |f₀ x - F n x| := by rw [← abs_mul]; ring_nf
    _ ≤ (2 * K) * |f₀ x - F n x| := mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
    _ < (2 * K) * (ε / (2 * K)) :=
        mul_lt_mul_of_pos_left (hd.trans_le (min_le_right 1 _)) (mul_pos two_pos hK_pos)
    _ = ε := mul_div_cancel₀ ε (mul_pos two_pos hK_pos).ne'

/-- **Weak sequential continuity of `ODE.slDirichletNorm`** (`1 < p`, `a < b`, `1 ≤ m`). -/
theorem tendsto_slDirichletNorm_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀))) :
    Tendsto (fun n ↦ slDirichletNorm (u n) a b m)
      atTop (𝓝 (slDirichletNorm u₀ a b m)) := by
  have hlam := tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace hp hab hm hu
  have hS_unif := tendstoUniformlyOn_slFundamentalS_of_tendsto_toWeakSpace hp hab.le hu hlam
  let S₀ := slFundamentalS u₀ (slDirichletEigenvalue u₀ a b m) a b
  have hS₀_cont : ContinuousOn S₀ (Icc a b) :=
    (isCaratheodorySLSolOn_slFundamentalS hab.le (integrableOn_lp_Icc u₀) _).continuousOn_left
  have hint_lim : Tendsto
      (fun n ↦ ∫ x in a..b,
        (slFundamentalS (u n) (slDirichletEigenvalue (u n) a b m) a b x) ^ 2)
      atTop (𝓝 (∫ x in a..b, (S₀ x) ^ 2)) :=
    tendsto_intervalIntegral_of_tendstoUniformlyOn hab.le (right_mem_Icc.mpr hab.le)
      (fun n ↦ (isCaratheodorySLSolOn_slFundamentalS hab.le (integrableOn_lp_Icc (u n))
        _).continuousOn_left.pow 2)
      (hS₀_cont.pow 2) (tendstoUniformlyOn_sq_of_tendstoUniformlyOn hS₀_cont hS_unif)
  have hset_lim : Tendsto
      (fun n ↦ ∫ x in Icc a b,
        (slFundamentalS (u n) (slDirichletEigenvalue (u n) a b m) a b x) ^ 2)
      atTop (𝓝 (∫ x in Icc a b, (S₀ x) ^ 2)) := by
    simpa only [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
      using hint_lim
  simp_rw [slDirichletNorm_def]
  exact (Real.continuous_sqrt.tendsto _).comp hset_lim

private lemma tendstoUniformlyOn_div_const_of_tendstoUniformlyOn {a b : ℝ}
    {F : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {c : ℕ → ℝ} {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hf₀_cont : ContinuousOn f₀ (Icc a b))
    (hF : TendstoUniformlyOn F f₀ atTop (Icc a b))
    (hc : Tendsto c atTop (𝓝 c₀)) :
    TendstoUniformlyOn (fun n x ↦ F n x / c n) (fun x ↦ f₀ x / c₀) atTop (Icc a b) := by
  have hinv : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 c₀⁻¹) := hc.inv₀ hc₀
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₀_cont
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by have := le_max_right M₀ 0; dsimp [M]; linarith
  have hc₀_pos : 0 < |c₀⁻¹| := abs_pos.mpr (inv_ne_zero hc₀)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev_F := Metric.tendstoUniformlyOn_iff.mp hF (ε / (2 * (|c₀⁻¹| + 1)))
    (div_pos hε (by positivity))
  have hev_c := Metric.tendsto_nhds.mp hinv (min 1 (ε / (2 * M)))
    (lt_min zero_lt_one (div_pos hε (mul_pos two_pos hM_pos)))
  filter_upwards [hev_F, hev_c] with n hnF hnc x hx
  rw [Real.dist_eq, div_eq_mul_inv, div_eq_mul_inv]
  have hdF := hnF x hx
  have hdc := hnc
  rw [Real.dist_eq] at hdF hdc
  have hf₀_le : |f₀ x| < M := by
    have h1 : |f₀ x| ≤ max M₀ 0 := by
      simpa only [Real.norm_eq_abs] using (hM₀ x hx).trans (le_max_left M₀ 0)
    dsimp [M]; linarith
  have hcn_le : |(c n)⁻¹| ≤ |c₀⁻¹| + 1 := by
    linarith [abs_sub_abs_le_abs_sub ((c n)⁻¹) c₀⁻¹, hdc.trans_le (min_le_left 1 _)]
  have hsplit : f₀ x * c₀⁻¹ - F n x * (c n)⁻¹ =
      f₀ x * (c₀⁻¹ - (c n)⁻¹) + (f₀ x - F n x) * (c n)⁻¹ := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_sub_comm c₀⁻¹]
  have h1 : |f₀ x| * |(c n)⁻¹ - c₀⁻¹| < ε / 2 := by
    calc |f₀ x| * |(c n)⁻¹ - c₀⁻¹|
        ≤ M * |(c n)⁻¹ - c₀⁻¹| := mul_le_mul_of_nonneg_right hf₀_le.le (abs_nonneg _)
      _ < M * (ε / (2 * M)) :=
          mul_lt_mul_of_pos_left (hdc.trans_le (min_le_right 1 _)) hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have h2 : |f₀ x - F n x| * |(c n)⁻¹| < ε / 2 := by
    calc |f₀ x - F n x| * |(c n)⁻¹|
        ≤ |f₀ x - F n x| * (|c₀⁻¹| + 1) :=
          mul_le_mul_of_nonneg_left hcn_le (abs_nonneg _)
      _ < (ε / (2 * (|c₀⁻¹| + 1))) * (|c₀⁻¹| + 1) :=
          mul_lt_mul_of_pos_right hdF (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : |c₀⁻¹| + 1 ≠ 0)]
  linarith

/-- **Uniform weak-convergence continuity of `ODE.slDirichletEigenfun`** on `Icc a b`
(`1 < p`, `a < b`, `1 ≤ m`). -/
theorem tendstoUniformlyOn_slDirichletEigenfun_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀))) :
    TendstoUniformlyOn (fun n ↦ slDirichletEigenfun (u n) a b m)
      (slDirichletEigenfun u₀ a b m) atTop (Icc a b) := by
  have hlam := tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace hp hab hm hu
  have hS := tendstoUniformlyOn_slFundamentalS_of_tendsto_toWeakSpace hp hab.le hu hlam
  have hN := tendsto_slDirichletNorm_of_tendsto_toWeakSpace hp hab hm hu
  have hN_ne := (slDirichletNorm_pos (m := m) hab (integrableOn_lp_Icc u₀)).ne'
  have hS₀_cont :=
    (isCaratheodorySLSolOn_slFundamentalS hab.le (integrableOn_lp_Icc u₀)
      (slDirichletEigenvalue u₀ a b m)).continuousOn_left
  exact tendstoUniformlyOn_div_const_of_tendstoUniformlyOn hN_ne hS₀_cont hS hN

/-- **Uniform weak-convergence continuity of `ODE.slDirichletEigenfunDeriv`** on `Icc a b`
(`1 < p`, `a < b`, `1 ≤ m`). -/
theorem tendstoUniformlyOn_slDirichletEigenfunDeriv_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀))) :
    TendstoUniformlyOn (fun n ↦ slDirichletEigenfunDeriv (u n) a b m)
      (slDirichletEigenfunDeriv u₀ a b m) atTop (Icc a b) := by
  have hlam := tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace hp hab hm hu
  have hS' := tendstoUniformlyOn_slFundamentalSDeriv_of_tendsto_toWeakSpace hp hab.le hu hlam
  have hN := tendsto_slDirichletNorm_of_tendsto_toWeakSpace hp hab hm hu
  have hN_ne := (slDirichletNorm_pos (m := m) hab (integrableOn_lp_Icc u₀)).ne'
  have hS'₀_cont :=
    (isCaratheodorySLSolOn_slFundamentalS hab.le (integrableOn_lp_Icc u₀)
      (slDirichletEigenvalue u₀ a b m)).continuousOn_right
  exact tendstoUniformlyOn_div_const_of_tendstoUniformlyOn hN_ne hS'₀_cont hS' hN

/-- **Weak sequential continuity of interior Dirichlet nodes** `ODE.slDirichletNode` on
`Lp ℝ p (volume.restrict (Icc a b))` (`1 < p`, `a < b`, `1 ≤ i < m`): if `u_n ⇀ u₀` weakly, then
`slDirichletNode (u n) a b i m → slDirichletNode u₀ a b i m`. -/
theorem tendsto_slDirichletNode_of_tendsto_toWeakSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m)
    {u : ℕ → Lp ℝ p (volume.restrict (Icc a b))}
    {u₀ : Lp ℝ p (volume.restrict (Icc a b))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) (u n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) u₀))) :
    Tendsto (fun n ↦ slDirichletNode (u n) a b i m)
      atTop (𝓝 (slDirichletNode u₀ a b i m)) := by
  have hm : 1 ≤ m := by omega
  have hq₀ := integrableOn_lp_Icc u₀
  have ht₀_mem := slDirichletNode_mem_Ioo hab hq₀ hi him
  have hlam := tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace hp hab hm hu
  have hθ_unif := tendstoUniformlyOn_slPruferPhase_of_tendsto_toWeakSpace hp hab.le hu hlam
  refine tendsto_order.mpr ⟨fun x_lo hlo ↦ ?_, fun x_hi hhi ↦ ?_⟩
  · let x₁ : ℝ := max a x_lo
    have hx₁_lt : x₁ < slDirichletNode u₀ a b i m := max_lt ht₀_mem.1 hlo
    have hx₁_mem : x₁ ∈ Icc a b := ⟨le_max_left a x_lo, hx₁_lt.le.trans ht₀_mem.2.le⟩
    have hθ₁_lt : slPruferPhase u₀ (slDirichletEigenvalue u₀ a b m) a b x₁ <
        (i : ℝ) * Real.pi :=
      (lt_slDirichletNode_iff_slPruferPhase_lt hab hq₀ hi him hx₁_mem).mp hx₁_lt
    filter_upwards [(hθ_unif.tendsto_at hx₁_mem).eventually (Iio_mem_nhds hθ₁_lt)] with n hn
    exact (le_max_right a x_lo).trans_lt
      ((lt_slDirichletNode_iff_slPruferPhase_lt hab (integrableOn_lp_Icc (u n)) hi him
        hx₁_mem).mpr hn)
  · let x₂ : ℝ := min b x_hi
    have hx₂_gt : slDirichletNode u₀ a b i m < x₂ := lt_min ht₀_mem.2 hhi
    have hx₂_mem : x₂ ∈ Icc a b := ⟨ht₀_mem.1.le.trans hx₂_gt.le, min_le_left b x_hi⟩
    have hθ₂_gt : (i : ℝ) * Real.pi <
        slPruferPhase u₀ (slDirichletEigenvalue u₀ a b m) a b x₂ :=
      (slDirichletNode_lt_iff_lt_slPruferPhase hab hq₀ hi him hx₂_mem).mp hx₂_gt
    filter_upwards [(hθ_unif.tendsto_at hx₂_mem).eventually (Ioi_mem_nhds hθ₂_gt)] with n hn
    exact ((slDirichletNode_lt_iff_lt_slPruferPhase hab (integrableOn_lp_Icc (u n)) hi him
      hx₂_mem).mpr hn).trans_le (min_le_right b x_hi)

/-- Norm continuity of `u ↦ slDirichletEigenvalue u a b m` on `Lp ℝ p (volume.restrict (Icc a b))`
(`1 < p`, `a < b`, `1 ≤ m`). -/
theorem continuous_slDirichletEigenvalue_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun u : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue u a b m) :=
  continuous_iff_seqContinuous.mpr fun _ u₀ hlim ↦
    tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace hp hab hm
      (((toWeakSpaceCLM ℝ _).continuous.tendsto u₀).comp hlim)

/-- Norm continuity of `u ↦ slDirichletNorm u a b m` on `Lp ℝ p (volume.restrict (Icc a b))`
(`1 < p`, `a < b`, `1 ≤ m`). -/
theorem continuous_slDirichletNorm_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun u : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletNorm u a b m) :=
  continuous_iff_seqContinuous.mpr fun _ u₀ hlim ↦
    tendsto_slDirichletNorm_of_tendsto_toWeakSpace hp hab hm
      (((toWeakSpaceCLM ℝ _).continuous.tendsto u₀).comp hlim)

/-- Norm continuity of `u ↦ slDirichletNode u a b i m` on `Lp ℝ p (volume.restrict (Icc a b))`
(`1 < p`, `a < b`, `1 ≤ i < m`). -/
theorem continuous_slDirichletNode_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) :
    Continuous (fun u : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletNode u a b i m) :=
  continuous_iff_seqContinuous.mpr fun _ u₀ hlim ↦
    tendsto_slDirichletNode_of_tendsto_toWeakSpace hp hab hi him
      (((toWeakSpaceCLM ℝ _).continuous.tendsto u₀).comp hlim)

end WeakDirichletSpectrum

/-! ### 3. Weak Sequential Closedness of Level Sets and Tonelli $L^p$ Existence -/

section LevelSetsAndDirectMethod

/-- **Weak sequential closedness of Dirichlet eigenvalue level sets** in
`Lp ℝ p (volume.restrict (Icc a b))` (`1 < p`, `a < b`, `1 ≤ m`). -/
theorem isWeakSeqClosed_setOf_slDirichletEigenvalue_eq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (lam_star : ℝ) :
    IsSeqClosed
      (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) ''
        {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletEigenvalue u a b m = lam_star}) := by
  rw [TauCeti.isSeqClosed_toWeakSpace_image_iff]
  intro u u₀ hu hlim
  exact tendsto_nhds_unique
    (tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace hp hab hm hlim)
    (tendsto_const_nhds.congr fun n ↦ (hu n).symm)

/-- **Weak sequential closedness of interior Dirichlet nodal level sets** in
`Lp ℝ p (volume.restrict (Icc a b))` (`1 < p`, `a < b`, `1 ≤ i < m`). -/
theorem isWeakSeqClosed_setOf_slDirichletNode_eq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) {a b : ℝ} (hab : a < b) {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (t_star : ℝ) :
    IsSeqClosed
      (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) ''
        {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletNode u a b i m = t_star}) := by
  rw [TauCeti.isSeqClosed_toWeakSpace_image_iff]
  intro u u₀ hu hlim
  exact tendsto_nhds_unique
    (tendsto_slDirichletNode_of_tendsto_toWeakSpace hp hab hi him hlim)
    (tendsto_const_nhds.congr fun n ↦ (hu n).symm)

private lemma exists_isMinOn_norm_sub_of_isWeakSeqClosed
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {a b : ℝ}
    {C : Set (Lp ℝ p (volume.restrict (Icc a b)))} (hC_ne : C.Nonempty)
    (hC_closed : IsSeqClosed (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc a b))) '' C))
    (q₀ : Lp ℝ p (volume.restrict (Icc a b))) :
    ∃ q_hat ∈ C, IsMinOn (fun u ↦ ‖u - q₀‖) C q_hat := by
  let E := Lp ℝ p (volume.restrict (Icc a b))
  have hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top
  let f : E → ℝ := fun u ↦ ‖u - q₀‖
  have hf_conv : ConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ by
    have hcomb : (s • x + t • y) - q₀ = s • (x - q₀) + t • (y - q₀) := by
      calc (s • x + t • y) - q₀
          = (s • x + t • y) - (s + t) • q₀ := by rw [hst, one_smul]
        _ = s • (x - q₀) + t • (y - q₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    dsimp only [f]
    rw [hcomb]
    calc ‖s • (x - q₀) + t • (y - q₀)‖
        ≤ ‖s • (x - q₀)‖ + ‖t • (y - q₀)‖ := norm_add_le _ _
      _ = s * ‖x - q₀‖ + t * ‖y - q₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]⟩
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).norm
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
  have hf_lsc : TauCeti.SeqLowerSemicontinuousOn
      (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)) (toWeakSpace ℝ E '' C) :=
    ((hf_conv.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      hf_cont.lowerSemicontinuous).lowerSemicontinuousOn _).seqLowerSemicontinuousOn
  have hcoerc : TauCeti.HasBoundedSublevelsOn f C := by
    have htr : TauCeti.HasBoundedSublevelsOn (fun u : E ↦ ‖u + (-q₀)‖) ((· + (-q₀)) ⁻¹' univ) :=
      TauCeti.hasBoundedSublevelsOn_norm.comp_add_right (-q₀)
    simpa only [f, sub_eq_add_neg, preimage_univ] using htr.mono (subset_univ C)
  exact TauCeti.exists_isMinOn_of_isSeqClosed hE hC_ne hC_closed hf_lsc hcoerc

/-- **Existence of nearest-$L^p$ potentials with prescribed interior node** (`1 < p < ∞`, `a < b`,
`1 ≤ i < m`, `t_star ∈ Ioo a b`): for every reference potential `q₀ ∈ L^p([a, b])`, there exists
`q_hat ∈ L^p([a, b])` with `slDirichletNode q_hat a b i m = t_star` minimizing `‖u - q₀‖` over
`{u | slDirichletNode u a b i m = t_star}`. -/
theorem exists_isMinOn_norm_sub_slDirichletNode_eq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {a b t_star : ℝ} {i m : ℕ} (hab : a < b) (hi : 1 ≤ i) (him : i < m)
    (ht : t_star ∈ Ioo a b) (q₀ : Lp ℝ p (volume.restrict (Icc a b))) :
    ∃ q_hat ∈ {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletNode u a b i m = t_star},
      IsMinOn (fun u ↦ ‖u - q₀‖)
        {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletNode u a b i m = t_star} q_hat := by
  have hne : {u : Lp ℝ p (volume.restrict (Icc a b)) |
      slDirichletNode u a b i m = t_star}.Nonempty :=
    exists_lp_slDirichletNode_eq p hab hi him ht
  exact exists_isMinOn_norm_sub_of_isWeakSeqClosed hp hp_top hne
    (isWeakSeqClosed_setOf_slDirichletNode_eq hp hab hi him t_star) q₀

/-- **Existence of nearest-$L^p$ potentials with prescribed Dirichlet eigenvalue** (`1 < p < ∞`,
`a < b`, `1 ≤ m`): for every `lam_star : ℝ` and reference potential `q₀ ∈ L^p([a, b])`, there exists
`q_hat ∈ L^p([a, b])` with `slDirichletEigenvalue q_hat a b m = lam_star` minimizing `‖u - q₀‖`
over `{u | slDirichletEigenvalue u a b m = lam_star}`. -/
theorem exists_isMinOn_norm_sub_slDirichletEigenvalue_eq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m)
    (lam_star : ℝ) (q₀ : Lp ℝ p (volume.restrict (Icc a b))) :
    ∃ q_hat ∈
        {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletEigenvalue u a b m = lam_star},
      IsMinOn (fun u ↦ ‖u - q₀‖)
        {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletEigenvalue u a b m = lam_star}
        q_hat := by
  let μ := volume.restrict (Icc a b)
  have : Fact (volume (Icc a b) < ∞) := ⟨measure_Icc_lt_top⟩
  let c : ℝ := lam_star - slDirichletEigenvalue q₀ a b m
  have hc_memLp : MemLp (fun _ : ℝ ↦ c) p μ := memLp_const c
  let u₁ : Lp ℝ p μ := q₀ + hc_memLp.toLp (fun _ ↦ c)
  have hu₁_ae : (u₁ : ℝ → ℝ) =ᵐ[μ] fun x ↦ q₀ x + c := by
    filter_upwards [Lp.coeFn_add q₀ (hc_memLp.toLp (fun _ ↦ c)), hc_memLp.coeFn_toLp]
      with x hadd hc_x
    rw [hadd, Pi.add_apply, hc_x]
  have hu₁_ev : slDirichletEigenvalue u₁ a b m = lam_star := by
    rw [slDirichletEigenvalue_congr_ae hu₁_ae,
      slDirichletEigenvalue_add_const hab (integrableOn_lp_Icc q₀) hm c]
    dsimp [c]; ring
  exact exists_isMinOn_norm_sub_of_isWeakSeqClosed hp hp_top ⟨u₁, hu₁_ev⟩
    (isWeakSeqClosed_setOf_slDirichletEigenvalue_eq hp hab hm lam_star) q₀

end LevelSetsAndDirectMethod

/-! ### 4. Boundary Sharpness and Active `[Nontrivial]` Weak-Convergence Witness -/

section SharpnessAndWitnesses

/-- **Boundary sharpness of nodal level sets**: when `t_star ∉ Ioo a b`, no potential in
`Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p`, `a < b`, `1 ≤ i < m`) satisfies
`slDirichletNode u a b i m = t_star`. -/
theorem setOf_slDirichletNode_eq_empty_of_notMem_Ioo
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b t_star : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (ht : t_star ∉ Ioo a b) :
    {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletNode u a b i m = t_star} = ∅ :=
  eq_empty_of_forall_notMem fun u hu ↦
    ht (hu ▸ slDirichletNode_mem_Ioo hab (integrableOn_lp_Icc u) hi him)

/-- **Exact nonemptiness characterization of nodal level sets** in
`Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p`, `a < b`, `1 ≤ i < m`). -/
theorem nonempty_setOf_slDirichletNode_eq_iff
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b t_star : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    {u : Lp ℝ p (volume.restrict (Icc a b)) | slDirichletNode u a b i m = t_star}.Nonempty ↔
      t_star ∈ Ioo a b :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ slDirichletNode_mem_Ioo hab (integrableOn_lp_Icc u) hi him,
    exists_lp_slDirichletNode_eq p hab hi him⟩

private lemma tendsto_toWeakSpace_orthonormal_lp_two
    {φ : ℕ → ℝ → ℝ} (hφ_cont : ∀ n, ContinuousOn (φ n) (Icc (0 : ℝ) 1))
    (hφ_memLp : ∀ n, MemLp (φ n) 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hφ_sq : ∀ n, ∫ x in Icc (0 : ℝ) 1, (φ n x) ^ 2 = 1)
    (hφ_orth : ∀ i j, j ≠ i → ∫ x in Icc (0 : ℝ) 1, φ i x * φ j x = 0) :
    let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
    let e : ℕ → Lp ℝ 2 μ₀ := fun n ↦ (hφ_memLp n).toLp (φ n)
    (∀ n, ‖e n‖ = 1) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ₀) (e n)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ₀) 0)) := by
  intro μ₀ e
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    have hsq : ‖e n‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow two_ne_zero ENNReal.ofNat_ne_top (e n)]
      have hcongr : (fun x ↦ ‖e n x‖ ^ (2 : ℝ≥0∞).toReal) =ᵐ[μ₀] fun x ↦ (φ n x) ^ 2 := by
        filter_upwards [(hφ_memLp n).coeFn_toLp] with x hex
        rw [ENNReal.toReal_ofNat, hex, Real.norm_eq_abs, Real.rpow_two, sq_abs]
      rw [integral_congr_ae hcongr]; exact hφ_sq n
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
    nlinarith [norm_nonneg (e n)]
  refine ⟨he_norm, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ℓ ↦ ?_⟩
  let g : ℕ → ℝ := fun n ↦ ℓ (e n)
  have hsum : Summable (fun n ↦ g n ^ 2) := by
    refine summable_of_sum_le (c := ‖ℓ‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    let z : Lp ℝ 2 μ₀ := ∑ n ∈ s, g n • e n
    have hz_ae : (z : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ ∑ n ∈ s, g n * φ n x := by
      have h1 : ∀ n ∈ s, ((g n • e n : Lp ℝ 2 μ₀) : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ g n * φ n x :=
        fun n _ ↦ by
          filter_upwards [Lp.coeFn_smul (g n) (e n), (hφ_memLp n).coeFn_toLp] with x hsx hex
          rw [hsx, Pi.smul_apply, hex, smul_eq_mul]
      filter_upwards [(Lp.coeFn_finsetSum s (fun n ↦ g n • e n)),
        (ae_ball_iff s.countable_toSet).mpr h1] with x hsum_x hx
      rw [hsum_x, Finset.sum_apply]; exact Finset.sum_congr rfl hx
    have hnorm_sq : ‖z‖ ^ 2 = ∑ n ∈ s, g n ^ 2 := by
      have hrpow := (Lp.integral_norm_rpow_eq_norm_rpow two_ne_zero ENNReal.ofNat_ne_top z).symm
      rw [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow; rw [hrpow]
      have hcongr : (fun x ↦ ‖z x‖ ^ (2 : ℝ)) =ᵐ[μ₀]
          fun x ↦ ∑ i ∈ s, ∑ j ∈ s, (g i * g j) * (φ i x * φ j x) := by
        filter_upwards [hz_ae] with x hzx
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, hzx, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint_ij : ∀ i j, Integrable (fun x ↦ (g i * g j) * (φ i x * φ j x)) μ₀ :=
        fun i j ↦ (((hφ_cont i).mul (hφ_cont j)).integrableOn_Icc).const_mul (g i * g j)
      rw [integral_congr_ae hcongr,
        integral_finsetSum s fun i _ ↦ integrable_finsetSum s fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_finsetSum s fun j _ ↦ hint_ij i j]
      have hinner : ∀ j ∈ s, ∫ x, (g i * g j) * (φ i x * φ j x) ∂μ₀ =
          if j = i then g i ^ 2 else 0 := fun j _ ↦ by
        rw [integral_const_mul]
        by_cases hji : j = i
        · subst hji; have hsq_i : ∫ x, φ j x * φ j x ∂μ₀ = 1 := by simpa only [sq] using hφ_sq j
          simp only [↓reduceIte, hsq_i, mul_one, sq]
        · have horth : ∫ x, φ i x * φ j x ∂μ₀ = 0 := hφ_orth i j hji
          simp only [hji, ↓reduceIte, horth, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' s i]; simp only [hi, ↓reduceIte]
    have hℓz : ∑ n ∈ s, g n ^ 2 = ℓ z := by simp only [z, map_sum, map_smul, smul_eq_mul, g, sq]
    have hle : ∑ n ∈ s, g n ^ 2 ≤ ‖ℓ‖ * ‖z‖ :=
      hℓz.trans_le ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm z))
    nlinarith [sq_nonneg (‖ℓ‖ - ‖z‖), norm_nonneg ℓ, norm_nonneg z]
  have habs0 : Tendsto (fun n ↦ |g n|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  have hg0 : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs0)
  simpa only [g, map_zero] using hg0

/-- **Active `[Nontrivial]` non-norm-convergent weak-convergence witness**: on
`Lp ℝ 2 (volume.restrict (Icc 0 1))`, the oscillatory sequence
`u_n(x) = sin (2 * π * (n + 1) * x)` has constant positive norm `(√2)⁻¹` (so `u_n` does NOT converge
to `0` in norm), yet converges weakly to `0` and satisfies
`slDirichletNode (u n) 0 1 1 2 → 1 / 2` and `slDirichletEigenvalue (u n) 0 1 1 → π ^ 2`. -/
theorem exists_tendsto_toWeakSpace_not_norm_slDirichlet_witness :
    let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ u : ℕ → Lp ℝ 2 μ₀,
      Nontrivial (Lp ℝ 2 μ₀) ∧
      (∀ n, u n =ᵐ[μ₀] fun x ↦ Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x)) ∧
      (∀ n, ‖u n‖ = (Real.sqrt 2)⁻¹) ∧
      ¬ Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ₀) (u n)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ₀) 0)) ∧
      Tendsto (fun n ↦ slDirichletNode (u n) 0 1 1 2) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n ↦ slDirichletEigenvalue (u n) 0 1 1) atTop (𝓝 (Real.pi ^ 2)) := by
  intro μ₀
  have hfin : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  let φ : ℕ → ℝ → ℝ := fun n ↦ slDirichletEigenfun (fun _ ↦ 0) 0 1 (2 * (n + 1))
  have hφ_cont : ∀ n, ContinuousOn (φ n) (Icc 0 1) := fun n ↦
    continuousOn_slDirichletEigenfun zero_lt_one (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hφ_memLp : ∀ n, MemLp (φ n) 2 μ₀ := fun n ↦
    ((hφ_cont n).memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
      Subset.rfl).mono_exponent le_top
  let e : ℕ → Lp ℝ 2 μ₀ := fun n ↦ (hφ_memLp n).toLp (φ n)
  let f : ℕ → ℝ → ℝ := fun n x ↦ Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x)
  have hf_memLp : ∀ n, MemLp (f n) 2 μ₀ := fun n ↦
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      |>.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
        Subset.rfl).mono_exponent le_top
  let u : ℕ → Lp ℝ 2 μ₀ := fun n ↦ (hf_memLp n).toLp (f n)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hu_eq_smul : ∀ n, u n = (Real.sqrt 2)⁻¹ • e n := fun n ↦ by
    refine Lp.ext ?_
    filter_upwards [(hf_memLp n).coeFn_toLp, Lp.coeFn_smul (Real.sqrt 2)⁻¹ (e n),
      (hφ_memLp n).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with x hux hsm hex hx
    rw [hux, hsm, Pi.smul_apply, hex, smul_eq_mul]
    have hclosed := slDirichletEigenfun_const_eq zero_lt_one (m := 2 * (n + 1)) (by omega) 0 hx
    change φ n x = _ at hclosed; rw [hclosed]
    have harg : ((2 * (n + 1) : ℕ) : ℝ) * Real.pi * (x - 0) / (1 - 0) =
        2 * Real.pi * ((n : ℝ) + 1) * x := by push_cast; ring
    rw [show (2 : ℝ) / (1 - 0) = 2 by ring, harg]; dsimp [f]; field_simp [hsqrt2_ne]
  obtain ⟨he_norm, he_weak⟩ := tendsto_toWeakSpace_orthonormal_lp_two hφ_cont hφ_memLp
    (fun n ↦ setIntegral_slDirichletEigenfun_sq zero_lt_one
      (integrableOn_const (hs := measure_Icc_lt_top.ne)))
    (fun i j hji ↦ setIntegral_slDirichletEigenfun_mul_eq_zero_of_ne zero_lt_one
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (by omega) (by omega) (by omega))
  have hu_norm : ∀ n, ‖u n‖ = (Real.sqrt 2)⁻¹ := fun n ↦ by
    rw [hu_eq_smul n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      he_norm n, mul_one]
  have hnot_norm : ¬ Tendsto u atTop (𝓝 0) := fun hlim ↦ by
    have hn0 : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
      have hc := (continuous_norm.tendsto (0 : Lp ℝ 2 μ₀)).comp hlim; rwa [norm_zero] at hc
    exact (inv_ne_zero hsqrt2_ne)
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hu_norm n).symm) hn0)
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ₀) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ₀) 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at he_weak ⊢
    intro ℓ
    simpa only [hu_eq_smul, map_smul, map_zero, smul_eq_mul, mul_zero] using
      (he_weak ℓ).const_mul (Real.sqrt 2)⁻¹
  have h0_ae : ((0 : Lp ℝ 2 μ₀) : ℝ → ℝ) =ᵐ[μ₀] (0 : ℝ → ℝ) := Lp.coeFn_zero ℝ 2 μ₀
  have hnode_lim : Tendsto (fun n ↦ slDirichletNode (u n) 0 1 1 2) atTop (𝓝 (1 / 2)) := by
    have h := tendsto_slDirichletNode_of_tendsto_toWeakSpace
      (by norm_num : (1 : ℝ≥0∞) < 2) zero_lt_one le_rfl one_lt_two hu_weak
    rw [slDirichletNode_congr_ae h0_ae, slDirichletNode_zero_unit le_rfl one_lt_two] at h
    norm_num at h ⊢; exact h
  have hev_lim : Tendsto (fun n ↦ slDirichletEigenvalue (u n) 0 1 1) atTop (𝓝 (Real.pi ^ 2)) := by
    have h := tendsto_slDirichletEigenvalue_of_tendsto_toWeakSpace
      (by norm_num : (1 : ℝ≥0∞) < 2) zero_lt_one le_rfl hu_weak
    rwa [slDirichletEigenvalue_congr_ae h0_ae, slDirichletEigenvalue_zero_unit_one] at h
  exact ⟨u, MeasureTheory.Lp.nontrivial_lp_two_Icc_zero_one,
    fun n ↦ (hf_memLp n).coeFn_toLp, hu_norm, hnot_norm, hu_weak, hnode_lim, hev_lim⟩

end SharpnessAndWitnesses

end ODE
