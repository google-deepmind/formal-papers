/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.NodalKernel
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fréchet Differentiability of Sturm–Liouville Dirichlet Eigenvalues

Variational `C¹` and strict Fréchet differentiability of regular Carathéodory Dirichlet
Sturm–Liouville eigenvalues `λ_m(q; a, b)` (`1 ≤ m`) on `Lp ℝ 1 (volume.restrict (Icc a b))` and
`Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p ≤ ∞`, `a < b`):

1. **Eigenvalue Fréchet derivative (`ODE.slEigenvalueFDeriv`)**: pairing of `φ_m(·; u)^2` against
   `Lp ℝ p (volume.restrict (Icc a b))`, with `L¹` continuity of `λ_m` and `N_m`, and uniform
   `Icc a b` convergence of `(φ_m, φ_m')`.
2. **`C¹` and strict Fréchet differentiability**: direct Green–Lagrange Wronskian proof of
   `HasFDerivAt` on `L¹(Icc a b)`, operator-norm continuity of `ODE.slEigenvalueFDeriv`,
   `ContDiff ℝ 1` and `HasStrictFDerivAt` on `Lp ℝ p (volume.restrict (Icc a b))` for every
   `1 ≤ p ≤ ∞`, and nonvanishing `ODE.slEigenvalueFDeriv_ne_zero`.

## Main declarations

* `ODE.slEigenvalueFDeriv`, `ODE.slEigenvalueFDeriv_def`, `ODE.slEigenvalueFDeriv_apply`,
  `ODE.continuous_slDirichletEigenvalue_l1`, `ODE.continuous_slDirichletNorm_l1`,
  `ODE.tendstoUniformlyOn_slDirichletEigenfun_l1`,
  `ODE.tendstoUniformlyOn_slDirichletEigenfunDeriv_l1`,
  `ODE.hasFDerivAt_slDirichletEigenvalue_l1`, `ODE.continuous_slEigenvalueFDeriv_l1`,
  `ODE.contDiff_one_slDirichletEigenvalue_l1`, `ODE.hasStrictFDerivAt_slDirichletEigenvalue_l1`,
  `ODE.contDiff_one_slDirichletEigenvalue_lp`, `ODE.hasStrictFDerivAt_slDirichletEigenvalue_lp`,
  `ODE.hasFDerivAt_slDirichletEigenvalue_lp`, `ODE.slEigenvalueFDeriv_ne_zero`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace ODE

section EigenvalueFDeriv

/-- Continuous linear functional `h ↦ ∫ x in Icc a b, φ_m(x; u) ^ 2 * h x` on
`Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p ≤ ∞`) representing the Fréchet derivative of
`ODE.slDirichletEigenvalue`. -/
noncomputable def slEigenvalueFDeriv (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (m : ℕ)
    (u : Lp ℝ p (volume.restrict (Icc a b))) :
    StrongDual ℝ (Lp ℝ p (volume.restrict (Icc a b))) :=
  pairedIntegralDual p a b (fun x ↦ slDirichletEigenfun u a b m x ^ 2)
    (memLp_top_slEigenfun_sq_uncond (lpIntegrableOn u))

@[simp, grind =]
theorem slEigenvalueFDeriv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (m : ℕ)
    (u h : Lp ℝ p (volume.restrict (Icc a b))) :
    slEigenvalueFDeriv p a b m u h =
      ∫ x in Icc a b, slDirichletEigenfun u a b m x ^ 2 * h x :=
  pairedIntegralDual_apply _ _ _ _ _ _

/-- Underlying function characterization of `ODE.slEigenvalueFDeriv`. -/
theorem slEigenvalueFDeriv_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (m : ℕ)
    (u : Lp ℝ p (volume.restrict (Icc a b))) :
    ⇑(slEigenvalueFDeriv p a b m u) =
      fun h ↦ ∫ x in Icc a b, slDirichletEigenfun u a b m x ^ 2 * h x := by
  ext h; exact slEigenvalueFDeriv_apply p a b m u h

/-- **$L^1([a, b])$ continuity of `ODE.slDirichletEigenvalue`** (`a < b`, `1 ≤ m`). -/
theorem continuous_slDirichletEigenvalue_l1 {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) :
    Continuous (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue u a b m) := by
  rw [continuous_iff_continuousAt]; intro u; rw [Metric.continuousAt_iff]; intro ε hε
  have hu_int := lpIntegrableOn u
  let lam₀ := slDirichletEigenvalue u a b m
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hlt_lo := (slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue
    hab hu_int hm).mpr (show lam₀ - ε / 2 < lam₀ by linarith)
  have hgt_hi := (nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt
    hab hu_int hm).mpr (show lam₀ < lam₀ + ε / 2 by linarith)
  let E := max (Real.exp (∫ t in Icc a b, (1 + |(lam₀ - ε / 2) - u t|)))
    (Real.exp (∫ t in Icc a b, (1 + |(lam₀ + ε / 2) - u t|)))
  let gap := min ((m : ℝ) * Real.pi - slPruferPhase u (lam₀ - ε / 2) a b b)
    (slPruferPhase u (lam₀ + ε / 2) a b b - (m : ℝ) * Real.pi)
  have hE_pos : 0 < E := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨gap / E, div_pos (lt_min (sub_pos.mpr hlt_lo) (sub_pos.mpr hgt_hi)) hE_pos,
    fun {v} hv_dist ↦ ?_⟩
  have hv_int := lpIntegrableOn v
  have hprod_lt : ‖u - v‖ * E < gap :=
    (lt_div_iff₀ hE_pos).mp (by rwa [dist_comm, dist_eq_norm] at hv_dist)
  have hbnd₁ := abs_slPruferPhase_sub_le (lam₁ := lam₀ - ε / 2) (lam₂ := lam₀ - ε / 2)
    hu_int hv_int hb_mem
  rw [sub_self, abs_zero, mul_zero, zero_add, setIntegral_abs_sub_eq_norm] at hbnd₁
  have hbnd₂ := abs_slPruferPhase_sub_le (lam₁ := lam₀ + ε / 2) (lam₂ := lam₀ + ε / 2)
    hu_int hv_int hb_mem
  rw [sub_self, abs_zero, mul_zero, zero_add, setIntegral_abs_sub_eq_norm] at hbnd₂
  have hθ_lo : slPruferPhase v (lam₀ - ε / 2) a b b < (m : ℝ) * Real.pi := by
    have h1 := (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg (u - v))).trans_lt hprod_lt
    have hm1 := min_le_left ((m : ℝ) * Real.pi - slPruferPhase u (lam₀ - ε / 2) a b b)
      (slPruferPhase u (lam₀ + ε / 2) a b b - (m : ℝ) * Real.pi)
    linarith [(abs_le.mp hbnd₁).1]
  have hθ_hi : (m : ℝ) * Real.pi < slPruferPhase v (lam₀ + ε / 2) a b b := by
    have h2 := (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (norm_nonneg (u - v))).trans_lt hprod_lt
    have hm2 := min_le_right ((m : ℝ) * Real.pi - slPruferPhase u (lam₀ - ε / 2) a b b)
      (slPruferPhase u (lam₀ + ε / 2) a b b - (m : ℝ) * Real.pi)
    linarith [(abs_le.mp hbnd₂).2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(slPruferPhase_terminal_lt_nat_mul_pi_iff_lt_slDirichletEigenvalue
      hab hv_int hm).mp hθ_lo],
    by linarith [(nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt
      hab hv_int hm).mp hθ_hi]⟩

private lemma tendsto_sup_slFundamentalS_l1 {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m)
    (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    ∀ ε > 0, ∀ᶠ v : Lp ℝ 1 (volume.restrict (Icc a b)) in 𝓝 u, ∀ x ∈ Icc a b,
      |slFundamentalS v (slDirichletEigenvalue v a b m) a b x -
          slFundamentalS u (slDirichletEigenvalue u a b m) a b x| +
        |slFundamentalSDeriv v (slDirichletEigenvalue v a b m) a b x -
          slFundamentalSDeriv u (slDirichletEigenvalue u a b m) a b x| < ε := by
  have hu_int := lpIntegrableOn u
  let lam_u := slDirichletEigenvalue u a b m
  have hS_cont := (isCaratheodorySLSolOn_slFundamentalS hab.le hu_int lam_u).continuousOn_left
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_cont
  let B : ℝ := max M 0
  have hB_nn : 0 ≤ B := le_max_right M 0
  have hlam_cont := (continuous_slDirichletEigenvalue_l1 (m := m) hab hm).continuousAt (x := u)
  let R : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun v ↦
    B * (‖v - u‖ + (b - a) * |slDirichletEigenvalue v a b m - lam_u|) *
      Real.exp ((b - a) * (1 + |slDirichletEigenvalue v a b m|) + ‖v‖)
  have hR_cont : ContinuousAt R u := by fun_prop
  have hR0 : R u = 0 := by simp [R, lam_u]
  intro ε hε
  filter_upwards [hR_cont.eventually (gt_mem_nhds (hR0 ▸ hε))] with v hv x hx
  have hv_int := lpIntegrableOn v
  let lam_v := slDirichletEigenvalue v a b m
  have hsol_v := isCaratheodorySLSolOn_slFundamentalS hab.le hv_int lam_v
  have hsol_u := isCaratheodorySLSolOn_slFundamentalS hab.le hu_int lam_u
  have hgr := abs_sub_add_abs_sub_le_of_isCaratheodorySLSolOn hsol_v hsol_u x hx
  simp only [slFundamentalS_initial, slFundamentalSDeriv_initial, sub_self, abs_zero,
    add_zero, zero_add] at hgr
  have hint₁ : (∫ t in a..b, |(v t - lam_v) - (u t - lam_u)| *
      |slFundamentalS u lam_u a b t|) ≤ B * (‖v - u‖ + (b - a) * |lam_v - lam_u|) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    have hd := hsol_v.integrableOn_potential_sub.sub hsol_u.integrableOn_potential_sub
    have hS_bound : ∀ t ∈ Icc a b, |slFundamentalS u lam_u a b t| ≤ B := fun t ht ↦ by
      have hMt : |slFundamentalS u lam_u a b t| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM t ht
      exact hMt.trans (le_max_left M 0)
    have hi_lhs : IntegrableOn (fun t ↦ |(v t - lam_v) - (u t - lam_u)| *
        |slFundamentalS u lam_u a b t|) (Icc a b) :=
      (hd.norm.mul_const B).mono' (hd.norm.aestronglyMeasurable.mul
        ((continuous_abs.comp_continuousOn hS_cont).aestronglyMeasurable measurableSet_Icc))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
            exact mul_le_mul_of_nonneg_left (hS_bound t ht) (abs_nonneg _))
    calc (∫ t in Icc a b, |(v t - lam_v) - (u t - lam_u)| * |slFundamentalS u lam_u a b t|)
        ≤ ∫ t in Icc a b, B * (|v t - u t| + |lam_v - lam_u|) := by
          refine integral_mono_ae hi_lhs (((hv_int.sub hu_int).norm.add
            (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul B) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have htri : |(v t - lam_v) - (u t - lam_u)| ≤ |v t - u t| + |lam_v - lam_u| := by
            rw [show (v t - lam_v) - (u t - lam_u) = (v t - u t) - (lam_v - lam_u) by ring]
            exact abs_sub _ _
          calc |(v t - lam_v) - (u t - lam_u)| * |slFundamentalS u lam_u a b t|
              ≤ (|v t - u t| + |lam_v - lam_u|) * B :=
                mul_le_mul htri (hS_bound t ht) (abs_nonneg _) (by positivity)
            _ = B * (|v t - u t| + |lam_v - lam_u|) := by ring
      _ = B * (‖v - u‖ + (b - a) * |lam_v - lam_u|) := by
          have hint_sub : (∫ t in Icc a b, |v t - u t|) = ‖v - u‖ :=
            setIntegral_abs_sub_eq_norm v u
          have hi_vu : IntegrableOn (fun t ↦ |v t - u t|) (Icc a b) :=
            show Integrable (fun t ↦ ‖(v - u : ℝ → ℝ) t‖) (volume.restrict (Icc a b)) from
              (hv_int.sub hu_int).norm
          have hi_c : IntegrableOn (fun _ : ℝ ↦ |lam_v - lam_u|) (Icc a b) :=
            integrableOn_const (hs := measure_Icc_lt_top.ne)
          rw [integral_const_mul, integral_add hi_vu hi_c, hint_sub,
            setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
  have hint₂ : (∫ t in a..b, (1 + |v t - lam_v|)) ≤ (b - a) * (1 + |lam_v|) + ‖v‖ := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    calc (∫ t in Icc a b, (1 + |v t - lam_v|))
        ≤ ∫ t in Icc a b, ((1 + |lam_v|) + |v t|) :=
          integral_mono_ae ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
            hsol_v.integrableOn_potential_sub.norm)
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hv_int.norm)
            (Eventually.of_forall fun t ↦ by linarith [abs_sub (v t) lam_v])
      _ = (b - a) * (1 + |lam_v|) + ‖v‖ := by
          have hint_v : (∫ t in Icc a b, |v t|) = ‖v‖ := (l1_norm_eq_setIntegral v).symm
          have hi_v : IntegrableOn (fun t ↦ |v t|) (Icc a b) :=
            show Integrable (fun t ↦ ‖(v : ℝ → ℝ) t‖) (volume.restrict (Icc a b)) from hv_int.norm
          have hi_c : IntegrableOn (fun _ : ℝ ↦ 1 + |lam_v|) (Icc a b) :=
            integrableOn_const (hs := measure_Icc_lt_top.ne)
          rw [integral_add hi_c hi_v, setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, hint_v]
  exact (hgr.trans (mul_le_mul hint₁ (Real.exp_le_exp.mpr hint₂) (Real.exp_nonneg _)
    (mul_nonneg hB_nn (by positivity)))).trans_lt hv

/-- **$L^1([a, b])$ continuity of `ODE.slDirichletNorm`** (`a < b`, `1 ≤ m`). -/
theorem continuous_slDirichletNorm_l1 {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) :
    Continuous (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletNorm u a b m) := by
  rw [continuous_iff_continuousAt]; intro u
  have hunifS : TendstoUniformlyOn
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        slFundamentalS v (slDirichletEigenvalue v a b m) a b)
      (slFundamentalS u (slDirichletEigenvalue u a b m) a b) (𝓝 u) (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦
      (tendsto_sup_slFundamentalS_l1 hab hm u δ hδ).mono fun v hv x hx ↦ by
        rw [Real.dist_eq, abs_sub_comm]
        linarith [hv x hx, abs_nonneg (slFundamentalSDeriv v (slDirichletEigenvalue v a b m)
          a b x - slFundamentalSDeriv u (slDirichletEigenvalue u a b m) a b x)]
  have hint := tendsto_setIntegral_of_tendstoUniformlyOn hab.le Subset.rfl
    (fun v ↦ (isCaratheodorySLSolOn_slFundamentalS hab.le (lpIntegrableOn v) _).continuousOn_left
      |>.pow 2)
    ((isCaratheodorySLSolOn_slFundamentalS hab.le (lpIntegrableOn u) _).continuousOn_left.pow 2)
    (tendstoUniformlyOn_sq_of_tendstoUniformlyOn
      (isCaratheodorySLSolOn_slFundamentalS hab.le (lpIntegrableOn u) _).continuousOn_left hunifS)
  change ContinuousAt (fun v ↦ Real.sqrt _) u
  exact Real.continuous_sqrt.continuousAt.comp hint

private lemma tendstoUniformlyOn_div_norm_l1 {a b : ℝ} {m : ℕ}
    {F : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ → ℝ}
    (hab : a < b) (hm : 1 ≤ m) (u : Lp ℝ 1 (volume.restrict (Icc a b)))
    (hFu : ContinuousOn (F u) (Icc a b))
    (hF : ∀ δ > 0, ∀ᶠ v : Lp ℝ 1 (volume.restrict (Icc a b)) in 𝓝 u,
      ∀ x ∈ Icc a b, |F v x - F u x| < δ) :
    TendstoUniformlyOn (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      fun x ↦ F v x / slDirichletNorm v a b m)
      (fun x ↦ F u x / slDirichletNorm u a b m) (𝓝 u) (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let Nu := slDirichletNorm u a b m
  have hNu : 0 < Nu := slDirichletNorm_pos hab (lpIntegrableOn u)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFu
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by linarith [le_max_right M 0]
  let δN : ℝ := min (Nu / 2) (ε * Nu ^ 2 / (4 * B))
  have hδN : 0 < δN := lt_min (half_pos hNu) (div_pos (mul_pos hε (pow_pos hNu 2))
    (mul_pos (by norm_num) hB))
  filter_upwards [hF (ε * Nu / 4) (by positivity),
    ((continuous_slDirichletNorm_l1 (m := m) hab hm).continuousAt (x := u)).eventually
      (Metric.ball_mem_nhds Nu hδN)] with v hvF hvN x hx
  change dist (slDirichletNorm v a b m) Nu < δN at hvN
  rw [Real.dist_eq] at hvN
  let Nv := slDirichletNorm v a b m
  have hmin1 : δN ≤ Nu / 2 := min_le_left _ _
  have hNv_ge : Nu / 2 ≤ Nv := by linarith [(abs_lt.mp hvN).1]
  have hNv : 0 < Nv := lt_of_lt_of_le (half_pos hNu) hNv_ge
  rw [Real.dist_eq, show F u x / Nu - F v x / Nv =
      (F u x - F v x) / Nv + F u x * (Nv - Nu) / (Nu * Nv) by
      field_simp [hNu.ne', hNv.ne']; ring]
  have ht₁ : |(F u x - F v x) / Nv| < ε / 2 := by
    rw [abs_div, abs_of_pos hNv, abs_sub_comm]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hNu) hNv_ge).trans_lt
      ((div_lt_div_of_pos_right (hvF x hx) (half_pos hNu)).trans_eq
        (by field_simp [hNu.ne']; ring))
  have ht₂ : |F u x * (Nv - Nu) / (Nu * Nv)| < ε / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hNu hNv)]
    have hFu_le : |F u x| ≤ B := by
      have hM' : |F u x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hx
      linarith [le_max_left M 0]
    have hNvNu : |Nv - Nu| < ε * Nu ^ 2 / (4 * B) := hvN.trans_le (min_le_right _ _)
    exact (div_le_div₀ (mul_nonneg hB.le (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hFu_le (abs_nonneg _))
        (mul_pos hNu (half_pos hNu)) (mul_le_mul_of_nonneg_left hNv_ge hNu.le)).trans_lt
      ((div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hNvNu hB)
        (mul_pos hNu (half_pos hNu))).trans_eq (by field_simp [hNu.ne', hB.ne']; ring))
  linarith [abs_add_le ((F u x - F v x) / Nv) (F u x * (Nv - Nu) / (Nu * Nv))]

/-- **Uniform convergence on `Icc a b` of `ODE.slDirichletEigenfun`** along `$L^1([a, b])$`
(`a < b`, `1 ≤ m`). -/
theorem tendstoUniformlyOn_slDirichletEigenfun_l1 {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    TendstoUniformlyOn
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenfun v a b m)
      (slDirichletEigenfun u a b m) (𝓝 u) (Icc a b) :=
  tendstoUniformlyOn_div_norm_l1 hab hm u
    (isCaratheodorySLSolOn_slFundamentalS hab.le (lpIntegrableOn u) _).continuousOn_left
    fun δ hδ ↦ (tendsto_sup_slFundamentalS_l1 hab hm u δ hδ).mono fun v hv x hx ↦
      by linarith [hv x hx, abs_nonneg (slFundamentalSDeriv v (slDirichletEigenvalue v a b m)
        a b x - slFundamentalSDeriv u (slDirichletEigenvalue u a b m) a b x)]

/-- **Uniform convergence on `Icc a b` of `ODE.slDirichletEigenfunDeriv`** along `$L^1([a, b])$`
(`a < b`, `1 ≤ m`). -/
theorem tendstoUniformlyOn_slDirichletEigenfunDeriv_l1 {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    TendstoUniformlyOn
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenfunDeriv v a b m)
      (slDirichletEigenfunDeriv u a b m) (𝓝 u) (Icc a b) :=
  tendstoUniformlyOn_div_norm_l1 hab hm u
    (isCaratheodorySLSolOn_slFundamentalS hab.le (lpIntegrableOn u) _).continuousOn_right
    fun δ hδ ↦ (tendsto_sup_slFundamentalS_l1 hab hm u δ hδ).mono fun v hv x hx ↦
      by linarith [hv x hx, abs_nonneg (slFundamentalS v (slDirichletEigenvalue v a b m)
        a b x - slFundamentalS u (slDirichletEigenvalue u a b m) a b x)]

/-- **Fréchet differentiability of `ODE.slDirichletEigenvalue` on `$L^1([a, b])$`** proved directly
via the Green–Lagrange Wronskian identity. -/
theorem hasFDerivAt_slDirichletEigenvalue_l1 {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    HasFDerivAt (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue v a b m)
      (slEigenvalueFDeriv 1 a b m u) u := by
  have hu_int := lpIntegrableOn u
  let φ := slDirichletEigenfun u a b m
  have hφ_cont := continuousOn_slDirichletEigenfun (m := m) hab hu_int
  let B : ℝ := supIcc a b φ + 1
  have hB : 0 < B := by linarith [supIcc_nonneg hab.le φ]
  have hadd : Tendsto (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ u + h) (𝓝 0) (𝓝 u) := by
    simpa using (show ContinuousAt (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ u + h) 0
      by fun_prop).tendsto
  have hunif_h : TendstoUniformlyOn
      (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        slDirichletEigenfun ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b m)
      φ (𝓝 0) (Icc a b) := by
    have hunif_u := tendstoUniformlyOn_slDirichletEigenfun_l1 hab hm u
    rw [Metric.tendstoUniformlyOn_iff] at hunif_u ⊢
    intro ε hε
    exact hadd.eventually (hunif_u ε hε)
  let eφ : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    supIcc a b (fun x ↦
      slDirichletEigenfun ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b m x - φ x)
  have heφ : Tendsto eφ (𝓝 0) (𝓝 0) := tendsto_supIcc_sub_zero hab.le hunif_h
  let Ih : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    ∫ t in Icc a b,
      φ t * slDirichletEigenfun ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b m t
  have hIh_tend : Tendsto Ih (𝓝 0) (𝓝 1) := by
    rw [← setIntegral_slDirichletEigenfun_sq (m := m) hab hu_int]
    refine tendsto_setIntegral_of_tendstoUniformlyOn hab.le Subset.rfl
      (fun h ↦ hφ_cont.mul (continuousOn_slDirichletEigenfun hab (lpIntegrableOn (u + h))))
      (hφ_cont.pow 2) (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_h) (ε / B) (div_pos hε hB)]
      with h hh x hx
    rw [Real.dist_eq, show φ x ^ 2 - φ x *
        slDirichletEigenfun ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b m x =
      φ x * (φ x - slDirichletEigenfun ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ)
        a b m x) by ring, abs_mul]
    have h1 : |φ x| < B := (le_supIcc hφ_cont hx).trans_lt (by dsimp [B]; linarith)
    have h2 : |φ x - slDirichletEigenfun ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ)
        a b m x| < ε / B := by
      simpa [Real.dist_eq] using hh x hx
    exact (mul_lt_mul' h1.le h2 (abs_nonneg _) hB).trans_eq (mul_div_cancel₀ _ hB.ne')
  let c : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    |1 - Ih h| * (4 * B ^ 2) + B * eφ h
  have hc0 : Tendsto c (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h ↦ |1 - Ih h| * (4 * B ^ 2)) (𝓝 0) (𝓝 (|1 - 1| * (4 * B ^ 2))) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hIh_tend) |>.mul tendsto_const_nhds
    have h2 : Tendsto (fun h ↦ B * eφ h) (𝓝 0) (𝓝 (B * 0)) := tendsto_const_nhds.mul heφ
    simpa using h1.add h2
  refine hasFDerivAt_of_eventually_le_mul_norm hc0 ?_
  filter_upwards [heφ.eventually (gt_mem_nhds zero_lt_one),
    hIh_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with h he_lt1 hIh_gt
  let v := u + h
  have hv_int := lpIntegrableOn v
  let φ_v := slDirichletEigenfun v a b m
  have hφ_v_cont := continuousOn_slDirichletEigenfun (m := m) hab hv_int
  have hgl := green_lagrange_wronskian
    (isCaratheodorySLSolOn_slDirichletEigenfun (m := m) hab hu_int)
    (isCaratheodorySLSolOn_slDirichletEigenfun (m := m) hab hv_int)
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [slDirichletEigenfun_left, slDirichletEigenfun_left, slDirichletEigenfun_right hab hu_int hm,
    slDirichletEigenfun_right hab hv_int hm] at hgl
  simp only [zero_mul, mul_zero, sub_self] at hgl
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at hgl
  have hprod_int : IntegrableOn (fun t ↦ φ t * φ_v t * h t) (Icc a b) :=
    (integrableOn_continuousOn_mul_l1 Subset.rfl (hφ_cont.mul hφ_v_cont) h).congr_fun
      (fun t _ ↦ rfl) measurableSet_Icc
  have hwron : (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m) * Ih h =
      ∫ t in Icc a b, φ t * φ_v t * h t := by
    have hi₂ : IntegrableOn (fun t ↦
        (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m) * (φ t * φ_v t))
        (Icc a b) := (hφ_cont.mul hφ_v_cont).integrableOn_Icc.const_mul _
    have hae : (∫ t in Icc a b, ((v t - u t) -
        (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m)) * φ t * φ_v t) =
        (∫ t in Icc a b, φ t * φ_v t * h t) -
          (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m) * Ih h := by
      have hIh_mul : (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m) * Ih h =
          ∫ t in Icc a b,
            (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m) * (φ t * φ_v t) := by
        dsimp only [Ih]; rw [← integral_const_mul]
      rw [hIh_mul, ← integral_sub hprod_int hi₂]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u h] with t ht
      simp only [v, Pi.add_apply] at ht ⊢; rw [ht]; ring
    linarith
  have hφ_le : ∀ x ∈ Icc a b, |φ x| ≤ B := fun x hx ↦
    le_trans (le_supIcc hφ_cont hx) (by dsimp [B]; linarith)
  have hdiff_le : ∀ x ∈ Icc a b, |φ_v x - φ x| ≤ eφ h := fun x hx ↦
    le_supIcc (hφ_v_cont.sub hφ_cont) hx
  have he_ltB : eφ h ≤ B := by
    have : 0 ≤ supIcc a b φ := supIcc_nonneg hab.le φ
    dsimp [B]; linarith
  have hφv_le : ∀ x ∈ Icc a b, |φ_v x| ≤ 2 * B := fun x hx ↦ by
    have htri := abs_add_le (φ_v x - φ x) (φ x); rw [sub_add_cancel] at htri
    have := hdiff_le x hx; have := hφ_le x hx
    linarith
  have hprod_le : |∫ t in Icc a b, φ t * φ_v t * h t| ≤ 2 * B ^ 2 * ‖h‖ :=
    abs_setIntegral_sub_mul_l1_le Subset.rfl (hφ_cont.mul hφ_v_cont) (by positivity)
      (fun t ht ↦ by
        change |φ t * φ_v t| ≤ 2 * B ^ 2
        rw [abs_mul]; nlinarith [hφ_le t ht, hφv_le t ht, abs_nonneg (φ t)]) h
  have hlam_le : |slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m| ≤
      4 * B ^ 2 * ‖h‖ := by
    have hmul : |slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m| * (1 / 2) ≤
        2 * B ^ 2 * ‖h‖ :=
      (mul_le_mul_of_nonneg_left (hIh_gt.le.trans (le_abs_self (Ih h))) (abs_nonneg _)).trans
        (by rw [← abs_mul, hwron]; exact hprod_le)
    linarith
  have hdecomp : slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m -
      slEigenvalueFDeriv 1 a b m u h =
      (1 - Ih h) * (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m) +
        ∫ t in Icc a b, φ t * (φ_v t - φ t) * h t := by
    rw [slEigenvalueFDeriv_apply]
    have hdiff : (∫ t in Icc a b, φ t * (φ_v t - φ t) * h t) =
        (∫ t in Icc a b, φ t * φ_v t * h t) - ∫ t in Icc a b, φ t ^ 2 * h t := by
      have hi_sq : IntegrableOn (fun t ↦ φ t ^ 2 * h t) (Icc a b) :=
        integrableOn_continuousOn_mul_l1 Subset.rfl (hφ_cont.pow 2) h
      rw [← integral_sub hprod_int hi_sq]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp [φ]; ring)
    linarith [hwron, hdiff]
  have hrem_le : |∫ t in Icc a b, φ t * (φ_v t - φ t) * h t| ≤ B * eφ h * ‖h‖ :=
    abs_setIntegral_sub_mul_l1_le Subset.rfl (hφ_cont.mul (hφ_v_cont.sub hφ_cont))
      (mul_nonneg hB.le (supIcc_nonneg hab.le _))
      (fun t ht ↦ by
        change |φ t * (φ_v t - φ t)| ≤ B * eφ h
        rw [abs_mul]; exact mul_le_mul (hφ_le t ht) (hdiff_le t ht) (abs_nonneg _) hB.le) h
  rw [hdecomp]; dsimp only [c]
  have hp₁ : |(1 - Ih h) * (slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m)| ≤
      |1 - Ih h| * (4 * B ^ 2) * ‖h‖ := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hlam_le (abs_nonneg _)
  linarith [abs_add_le ((1 - Ih h) * (slDirichletEigenvalue v a b m -
    slDirichletEigenvalue u a b m)) (∫ t in Icc a b, φ t * (φ_v t - φ t) * h t)]

/-- Operator-norm continuity of `ODE.slEigenvalueFDeriv 1` on `$L^1([a, b])$` (`a < b`,
`1 ≤ m`). -/
theorem continuous_slEigenvalueFDeriv_l1 {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) :
    Continuous (slEigenvalueFDeriv 1 a b m) :=
  continuous_iff_continuousAt.mpr fun u ↦ continuousAt_pairedIntegralDual_one
    (fun v ↦ memLp_top_slEigenfun_sq_uncond (lpIntegrableOn v))
    (tendstoUniformlyOn_sq_of_tendstoUniformlyOn
      (continuousOn_slDirichletEigenfun hab (lpIntegrableOn u))
      (tendstoUniformlyOn_slDirichletEigenfun_l1 hab hm u))

/-- **`C¹` regularity of `ODE.slDirichletEigenvalue` on `$L^1([a, b])$`** (`a < b`, `1 ≤ m`). -/
theorem contDiff_one_slDirichletEigenvalue_l1 {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) :
    ContDiff ℝ 1
      (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue u a b m) :=
  contDiff_one_iff_fderiv.mpr
    ⟨fun u ↦ (hasFDerivAt_slDirichletEigenvalue_l1 hab hm u).differentiableAt,
      (continuous_slEigenvalueFDeriv_l1 hab hm).congr fun u ↦
        (hasFDerivAt_slDirichletEigenvalue_l1 hab hm u).fderiv.symm⟩

/-- **Strict Fréchet differentiability of `ODE.slDirichletEigenvalue` on `$L^1([a, b])$`**
(`a < b`, `1 ≤ m`). -/
theorem hasStrictFDerivAt_slDirichletEigenvalue_l1 {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    HasStrictFDerivAt
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue v a b m)
      (slEigenvalueFDeriv 1 a b m u) u :=
  (contDiff_one_slDirichletEigenvalue_l1 hab hm).contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_slDirichletEigenvalue_l1 hab hm u) one_ne_zero

/-- **`C¹` regularity of `ODE.slDirichletEigenvalue` on `Lp ℝ p (volume.restrict (Icc a b))`** for
every `1 ≤ p ≤ ∞` (`a < b`, `1 ≤ m`). -/
theorem contDiff_one_slDirichletEigenvalue_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) :
    ContDiff ℝ 1
      (fun u : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue u a b m) := by
  have hcomp : (fun u : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue u a b m) =
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue v a b m) ∘
        lpToL1CLM p a b := by
    ext u; exact (slDirichletEigenvalue_congr_ae (coeFn_lpToL1CLM p a b u)).symm
  rw [hcomp]; exact (contDiff_one_slDirichletEigenvalue_l1 hab hm).comp (lpToL1CLM p a b).contDiff

/-- **Strict Fréchet differentiability of `ODE.slDirichletEigenvalue` on
`Lp ℝ p (volume.restrict (Icc a b))`** for every `1 ≤ p ≤ ∞` (`a < b`, `1 ≤ m`). -/
theorem hasStrictFDerivAt_slDirichletEigenvalue_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (u : Lp ℝ p (volume.restrict (Icc a b))) :
    HasStrictFDerivAt
      (fun v : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue v a b m)
      (slEigenvalueFDeriv p a b m u) u := by
  have hcomp : (fun v : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue v a b m) =
      (fun w : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue w a b m) ∘
        lpToL1CLM p a b := by
    ext v; exact (slDirichletEigenvalue_congr_ae (coeFn_lpToL1CLM p a b v)).symm
  have hfderiv_eq : (slEigenvalueFDeriv 1 a b m (lpToL1CLM p a b u)).comp (lpToL1CLM p a b) =
      slEigenvalueFDeriv p a b m u := by
    ext h; rw [ContinuousLinearMap.comp_apply, slEigenvalueFDeriv_apply, slEigenvalueFDeriv_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, coeFn_lpToL1CLM p a b h] with x hx hxh
    rw [eqOn_slDirichletEigenfun_of_ae_eq hab.le (lpIntegrableOn (lpToL1CLM p a b u))
      (coeFn_lpToL1CLM p a b u) hx, hxh]
  rw [hcomp, ← hfderiv_eq]
  exact (hasStrictFDerivAt_slDirichletEigenvalue_l1 hab hm (lpToL1CLM p a b u)).comp u
    (lpToL1CLM p a b).hasStrictFDerivAt

/-- **Fréchet differentiability of `ODE.slDirichletEigenvalue` on
`Lp ℝ p (volume.restrict (Icc a b))`** for every `1 ≤ p ≤ ∞` (`a < b`, `1 ≤ m`). -/
theorem hasFDerivAt_slDirichletEigenvalue_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (u : Lp ℝ p (volume.restrict (Icc a b))) :
    HasFDerivAt
      (fun v : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletEigenvalue v a b m)
      (slEigenvalueFDeriv p a b m u) u :=
  (hasStrictFDerivAt_slDirichletEigenvalue_lp p hab hm u).hasFDerivAt

/-- **Nonvanishing of `ODE.slEigenvalueFDeriv`** on `Lp ℝ p (volume.restrict (Icc a b))` (`a < b`,
`1 ≤ p ≤ ∞`). -/
theorem slEigenvalueFDeriv_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {m : ℕ}
    (hab : a < b) (u : Lp ℝ p (volume.restrict (Icc a b))) :
    slEigenvalueFDeriv p a b m u ≠ 0 := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  let h₁ : Lp ℝ p (volume.restrict (Icc a b)) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  intro hzero
  have heval : slEigenvalueFDeriv p a b m u h₁ = 0 := by rw [hzero]; simp
  rw [slEigenvalueFDeriv_apply] at heval
  have hone : ∫ x in Icc a b, slDirichletEigenfun u a b m x ^ 2 * h₁ x = 1 := by
    rw [← setIntegral_slDirichletEigenfun_sq (m := m) hab (lpIntegrableOn u)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx; rw [hx, mul_one]
  linarith

end EigenvalueFDeriv

end ODE
