/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.EigenvalueDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fréchet Differentiability of Sturm–Liouville Interior Nodal Points

Variational `C¹` and strict Fréchet differentiability of interior Dirichlet Sturm–Liouville nodal
points `T_{i, m}(q; a, b)` (`1 ≤ i < m`) on `Lp ℝ 1 (volume.restrict (Icc a b))` and
`Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p ≤ ∞`, `a < b`), together with concrete unit-interval
witnesses:

1. **Nodal Fréchet derivative (`ODE.slNodeFDeriv`)**: pairing of the `C¹([a, b])` nodal gradient
   kernel `K_{i, m}(·; u)` against `Lp ℝ p (volume.restrict (Icc a b))`, `L¹` continuity of
   `T_{i, m}`, `slNodeWeightLeft`, and `slNodeWeightRight`, and uniform `Icc a b` convergence of
   `K_{i, m}`.
2. **`C¹` and strict Fréchet differentiability**: direct Green–Lagrange Wronskian proof on
   `[a, T_{i, m}(u + h)]` establishing `HasFDerivAt` on `L¹(Icc a b)`, operator-norm continuity of
   `ODE.slNodeFDeriv`, `ContDiff ℝ 1` and `HasStrictFDerivAt` on
   `Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p ≤ ∞`), and nonvanishing `ODE.slNodeFDeriv_ne_zero`.
3. **Concrete unit-interval witnesses**: `slNodeWeightRight 0 0 1 1 2 = 1 / (16 * π ^ 2)`,
   `slNodeWeightLeft 0 0 1 1 2 = 1 / (16 * π ^ 2)`, discontinuity of `slNodeStepH 0 0 1 1 2`,
   and `slNodeFDeriv 2 0 1 1 2 0 ≠ 0`.

## Main declarations

* `ODE.slNodeFDeriv`, `ODE.slNodeFDeriv_def`, `ODE.slNodeFDeriv_apply`,
  `ODE.continuous_slDirichletNode_l1`, `ODE.continuous_slNodeWeightLeft_l1`,
  `ODE.continuous_slNodeWeightRight_l1`, `ODE.tendstoUniformlyOn_slNodeGradKernel_l1`,
  `ODE.hasFDerivAt_slDirichletNode_l1`, `ODE.continuous_slNodeFDeriv_l1`,
  `ODE.contDiff_one_slDirichletNode_l1`, `ODE.hasStrictFDerivAt_slDirichletNode_l1`,
  `ODE.contDiff_one_slDirichletNode_lp`, `ODE.hasStrictFDerivAt_slDirichletNode_lp`,
  `ODE.hasFDerivAt_slDirichletNode_lp`, `ODE.slNodeFDeriv_ne_zero`.
* `ODE.slNodeWeightLeft_zero_unit`, `ODE.slNodeWeightRight_zero_unit`,
  `ODE.not_continuousOn_slNodeStepH_zero_unit`, `ODE.slNodeFDeriv_two_zero_unit_ne_zero`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace ODE

/-! ### 1. $L^1$ and $L^p$ Strict Fréchet Differentiability of Interior Nodes -/

section NodeFDeriv

/-- Continuous linear functional `h ↦ ∫ x in Icc a b, slNodeGradKernel u a b i m x * h x` on
`Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p ≤ ∞`) representing the Fréchet derivative of
`ODE.slDirichletNode`. -/
noncomputable def slNodeFDeriv (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (i m : ℕ)
    (u : Lp ℝ p (volume.restrict (Icc a b))) :
    StrongDual ℝ (Lp ℝ p (volume.restrict (Icc a b))) :=
  pairedIntegralDual p a b (slNodeGradKernel u a b i m)
    (memLp_top_slNodeGradKernel_uncond (lpIntegrableOn u))

@[simp, grind =]
theorem slNodeFDeriv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (i m : ℕ)
    (u h : Lp ℝ p (volume.restrict (Icc a b))) :
    slNodeFDeriv p a b i m u h = ∫ x in Icc a b, slNodeGradKernel u a b i m x * h x :=
  pairedIntegralDual_apply _ _ _ _ _ _

/-- Underlying function characterization of `ODE.slNodeFDeriv`. -/
theorem slNodeFDeriv_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (i m : ℕ)
    (u : Lp ℝ p (volume.restrict (Icc a b))) :
    ⇑(slNodeFDeriv p a b i m u) =
      fun h ↦ ∫ x in Icc a b, slNodeGradKernel u a b i m x * h x := by
  ext h; exact slNodeFDeriv_apply p a b i m u h

private lemma continuousAt_slPruferPhase_eigenvalue_l1 {a b x : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hx : x ∈ Icc a b) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    ContinuousAt (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      slPruferPhase v (slDirichletEigenvalue v a b m) a b x) u := by
  rw [Metric.continuousAt_iff']; intro ε hε
  let R : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun v ↦
    ((b - a) * |slDirichletEigenvalue u a b m - slDirichletEigenvalue v a b m| + ‖u - v‖) *
      Real.exp (∫ t in Icc a b, (1 + |slDirichletEigenvalue u a b m - u t|))
  have hlam := (continuous_slDirichletEigenvalue_l1 (m := m) hab hm).continuousAt (x := u)
  have hR_cont : ContinuousAt R u := by fun_prop
  have hR0 : R u = 0 := by simp [R]
  filter_upwards [hR_cont.eventually (gt_mem_nhds (hR0 ▸ hε))] with v hv
  rw [Real.dist_eq, abs_sub_comm]
  have hbnd := abs_slPruferPhase_sub_le (lam₁ := slDirichletEigenvalue u a b m)
    (lam₂ := slDirichletEigenvalue v a b m) (lpIntegrableOn u) (lpIntegrableOn v) hx
  rw [setIntegral_abs_sub_eq_norm] at hbnd; exact hbnd.trans_lt hv

/-- **$L^1([a, b])$ continuity of `ODE.slDirichletNode`** (`a < b`, `1 ≤ i < m`). -/
theorem continuous_slDirichletNode_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    Continuous (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletNode u a b i m) := by
  have hm : 1 ≤ m := by omega
  rw [continuous_iff_continuousAt]; intro u; rw [Metric.continuousAt_iff']; intro ε hε
  have hu_int := lpIntegrableOn u
  let T := slDirichletNode u a b i m
  have hT := slDirichletNode_mem_Ioo hab hu_int hi him
  let tLo := max ((a + T) / 2) (T - ε / 2)
  let tHi := min ((T + b) / 2) (T + ε / 2)
  have htLo_ab : tLo ∈ Icc a b := ⟨le_trans (by linarith [hT.1]) (le_max_left _ _),
    (max_lt (by linarith [hT.1]) (by linarith)).le.trans hT.2.le⟩
  have htHi_ab : tHi ∈ Icc a b := ⟨hT.1.le.trans (lt_min (by linarith [hT.2]) (by linarith)).le,
    (min_le_left _ _).trans (by linarith [hT.2])⟩
  filter_upwards [(continuousAt_slPruferPhase_eigenvalue_l1 hab hm htLo_ab u).eventually
      (gt_mem_nhds ((lt_slDirichletNode_iff_slPruferPhase_lt hab hu_int hi him htLo_ab).mp
        (max_lt (by linarith [hT.1]) (by linarith)))),
    (continuousAt_slPruferPhase_eigenvalue_l1 hab hm htHi_ab u).eventually
      (lt_mem_nhds ((slDirichletNode_lt_iff_lt_slPruferPhase hab hu_int hi him htHi_ab).mp
        (lt_min (by linarith [hT.2]) (by linarith))))] with v hvLo hvHi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(lt_slDirichletNode_iff_slPruferPhase_lt hab (lpIntegrableOn v)
      hi him htLo_ab).mpr hvLo, le_max_right ((a + T) / 2) (T - ε / 2)],
    by linarith [(slDirichletNode_lt_iff_lt_slPruferPhase hab (lpIntegrableOn v)
      hi him htHi_ab).mpr hvHi, min_le_right ((T + b) / 2) (T + ε / 2)]⟩

private lemma continuous_slDirichletEigenfunDeriv_at_node_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    Continuous (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      slDirichletEigenfunDeriv u a b m (slDirichletNode u a b i m)) := by
  have hm : 1 ≤ m := by omega
  rw [continuous_iff_continuousAt]; intro u; rw [Metric.continuousAt_iff']; intro ε hε
  have hT := slDirichletNode_mem_Ioo hab (lpIntegrableOn u) hi him
  have hφ'_at := (continuousOn_slDirichletEigenfunDeriv (m := m) hab
    (lpIntegrableOn u)).continuousAt (Icc_mem_nhds hT.1 hT.2)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_slDirichletEigenfunDeriv_l1 hab hm u)) (ε / 2) (half_pos hε),
    ((continuous_slDirichletNode_l1 hab hi him).continuousAt (x := u)).eventually
      (Metric.ball_mem_nhds _ (half_pos hε) |> hφ'_at.eventually)] with v hv₁ hv₂
  change dist (slDirichletEigenfunDeriv u a b m (slDirichletNode v a b i m))
    (slDirichletEigenfunDeriv u a b m (slDirichletNode u a b i m)) < ε / 2 at hv₂
  rw [Real.dist_eq] at hv₂
  have hv_mem := Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab (lpIntegrableOn v) hi him)
  have hd₁ : |slDirichletEigenfunDeriv v a b m (slDirichletNode v a b i m) -
      slDirichletEigenfunDeriv u a b m (slDirichletNode v a b i m)| < ε / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hv₁ _ hv_mem
  rw [Real.dist_eq]
  linarith [abs_sub_le (slDirichletEigenfunDeriv v a b m (slDirichletNode v a b i m))
    (slDirichletEigenfunDeriv u a b m (slDirichletNode v a b i m))
    (slDirichletEigenfunDeriv u a b m (slDirichletNode u a b i m))]

private lemma continuous_left_sq_integral_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    Continuous (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      ∫ s in Icc a (slDirichletNode u a b i m), slDirichletEigenfun u a b m s ^ 2) := by
  have hm : 1 ≤ m := by omega
  rw [continuous_iff_continuousAt]; intro u
  have hu_int := lpIntegrableOn u
  let T := slDirichletNode u a b i m
  have hT := slDirichletNode_mem_Ioo hab hu_int hi him
  have hφ_cont := continuousOn_slDirichletEigenfun (m := m) hab hu_int
  have h1 : Tendsto (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      ∫ s in Icc a T, slDirichletEigenfun v a b m s ^ 2)
      (𝓝 u) (𝓝 (∫ s in Icc a T, slDirichletEigenfun u a b m s ^ 2)) :=
    tendsto_setIntegral_of_tendstoUniformlyOn hT.1.le (Icc_subset_Icc_right hT.2.le)
      (fun v ↦ (continuousOn_slDirichletEigenfun hab (lpIntegrableOn v)).pow 2) (hφ_cont.pow 2)
      (tendstoUniformlyOn_sq_of_tendstoUniformlyOn hφ_cont
        (tendstoUniformlyOn_slDirichletEigenfun_l1 hab hm u))
  have h2 : Tendsto (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      ∫ s in T..(slDirichletNode v a b i m), slDirichletEigenfun v a b m s ^ 2) (𝓝 u) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let B : ℝ := supIcc a b (slDirichletEigenfun u a b m) + 2
    have hB : 0 < B := by linarith [supIcc_nonneg hab.le (slDirichletEigenfun u a b m)]
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_slDirichletEigenfun_l1 hab hm u)) 1 zero_lt_one,
      ((continuous_slDirichletNode_l1 hab hi him).continuousAt (x := u)).eventually
        (Metric.ball_mem_nhds T (show 0 < ε / (2 * B ^ 2) by positivity))] with v hvφ hvT
    change dist (slDirichletNode v a b i m) T < ε / (2 * B ^ 2) at hvT
    rw [Real.dist_eq] at hvT
    rw [Real.dist_eq, sub_zero]
    have hTv := slDirichletNode_mem_Ioo hab (lpIntegrableOn v) hi him
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := B ^ 2)
      (f := fun s ↦ slDirichletEigenfun v a b m s ^ 2) (a := T)
      (b := slDirichletNode v a b i m) fun s hs ↦ by
        have hs_ab : s ∈ Icc a b :=
          uIcc_subset_Icc ⟨hT.1.le, hT.2.le⟩ ⟨hTv.1.le, hTv.2.le⟩ (Ioc_subset_Icc_self hs)
        have hd : |slDirichletEigenfun v a b m s - slDirichletEigenfun u a b m s| < 1 := by
          simpa only [Real.dist_eq, abs_sub_comm] using hvφ s hs_ab
        have htri := abs_add_le (slDirichletEigenfun v a b m s - slDirichletEigenfun u a b m s)
          (slDirichletEigenfun u a b m s)
        rw [sub_add_cancel] at htri
        have hsv : |slDirichletEigenfun v a b m s| ≤ B := by
          dsimp [B]; linarith [le_supIcc hφ_cont hs_ab]
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hsv 2
    rw [Real.norm_eq_abs] at hle
    have hmul := mul_lt_mul_of_pos_left hvT (pow_pos hB 2)
    have hmul_eq : B ^ 2 * (ε / (2 * B ^ 2)) = ε / 2 := by field_simp [hB.ne']
    linarith
  have hsum : ContinuousAt (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      (∫ s in Icc a T, slDirichletEigenfun v a b m s ^ 2) +
        ∫ s in T..(slDirichletNode v a b i m), slDirichletEigenfun v a b m s ^ 2) u := by
    change Tendsto _ (𝓝 u) (𝓝 _)
    simpa only [show T = slDirichletNode u a b i m from rfl,
      intervalIntegral.integral_same, add_zero] using h1.add h2
  refine hsum.congr (Eventually.of_forall fun v ↦ ?_)
  have hv_int := lpIntegrableOn v
  have hTv := slDirichletNode_mem_Ioo hab hv_int hi him
  have hφv := (continuousOn_slDirichletEigenfun (m := m) hab hv_int).pow 2
  dsimp only
  have hi1 : IntervalIntegrable (fun s ↦ slDirichletEigenfun v a b m s ^ 2) volume a T :=
    (hφv.mono (Icc_subset_Icc_right hT.2.le)).intervalIntegrable_of_Icc hT.1.le
  have hi2 : IntervalIntegrable (fun s ↦ slDirichletEigenfun v a b m s ^ 2) volume T
      (slDirichletNode v a b i m) :=
    ContinuousOn.intervalIntegrable
      (hφv.mono (uIcc_subset_Icc ⟨hT.1.le, hT.2.le⟩ ⟨hTv.1.le, hTv.2.le⟩))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.1.le,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTv.1.le]
  exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

/-- **$L^1([a, b])$ continuity of `ODE.slNodeWeightRight`** (`a < b`, `1 ≤ i < m`). -/
theorem continuous_slNodeWeightRight_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    Continuous (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slNodeWeightRight u a b i m) := by
  simp_rw [slNodeWeightRight_eq_div]
  exact (continuous_left_sq_integral_l1 hab hi him).div
    ((continuous_slDirichletEigenfunDeriv_at_node_l1 hab hi him).pow 2)
    fun u ↦ (sq_pos_of_ne_zero
      (slDirichletEigenfunDeriv_slDirichletNode_ne_zero hab (lpIntegrableOn u) hi him)).ne'

/-- **$L^1([a, b])$ continuity of `ODE.slNodeWeightLeft`** (`a < b`, `1 ≤ i < m`). -/
theorem continuous_slNodeWeightLeft_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    Continuous (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slNodeWeightLeft u a b i m) := by
  have heq : (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slNodeWeightLeft u a b i m) =
      fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        (1 - ∫ s in Icc a (slDirichletNode u a b i m), slDirichletEigenfun u a b m s ^ 2) /
          slDirichletEigenfunDeriv u a b m (slDirichletNode u a b i m) ^ 2 := by
    ext u; rw [slNodeWeightLeft_eq_div]
    congr 1; linarith [setIntegral_slDirichletEigenfun_sq_left_add_right_eq_one
      hab (lpIntegrableOn u) hi him]
  rw [heq]
  exact (continuous_const.sub (continuous_left_sq_integral_l1 hab hi him)).div
    ((continuous_slDirichletEigenfunDeriv_at_node_l1 hab hi him).pow 2)
    fun u ↦ (sq_pos_of_ne_zero
      (slDirichletEigenfunDeriv_slDirichletNode_ne_zero hab (lpIntegrableOn u) hi him)).ne'

private lemma abs_slDirichletEigenfun_le_mul_sub_node {q : ℝ → ℝ} {a b x M' : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m)
    (hM' : ∀ s ∈ Icc a b, |slDirichletEigenfunDeriv q a b m s| ≤ M') (hx : x ∈ Icc a b) :
    |slDirichletEigenfun q a b m x| ≤ M' * |x - slDirichletNode q a b i m| := by
  have hT := Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab hq hi him)
  have hsub := (isCaratheodorySLSolOn_slDirichletEigenfun (m := m) hab
    hq).sub_eq_intervalIntegral_left hT hx
  rw [slDirichletEigenfun_slDirichletNode hab hq hi him, sub_zero] at hsub
  rw [hsub, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
    rw [Real.norm_eq_abs]; exact hM' s (uIcc_subset_Icc hT hx (Ioc_subset_Icc_self hs))

/-- **Uniform convergence on `Icc a b` of `ODE.slNodeGradKernel`** along `$L^1([a, b])$` (`a < b`,
`1 ≤ i < m`). -/
theorem tendstoUniformlyOn_slNodeGradKernel_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    TendstoUniformlyOn
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slNodeGradKernel v a b i m)
      (slNodeGradKernel u a b i m) (𝓝 u) (Icc a b) := by
  have hm : 1 ≤ m := by omega
  have hu_int := lpIntegrableOn u
  let T := slDirichletNode u a b i m
  let φ := slDirichletEigenfun u a b m
  have hφ_cont := continuousOn_slDirichletEigenfun (m := m) hab hu_int
  have hφ'_cont := continuousOn_slDirichletEigenfunDeriv (m := m) hab hu_int
  let M' : ℝ := supIcc a b (slDirichletEigenfunDeriv u a b m) + 1
  have hM' : 0 < M' := by linarith [supIcc_nonneg hab.le (slDirichletEigenfunDeriv u a b m)]
  let W : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun v ↦
    max |slNodeWeightLeft v a b i m| |slNodeWeightRight v a b i m| + 1
  let e_sq : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun v ↦
    supIcc a b (fun x ↦ slDirichletEigenfun v a b m x ^ 2 - φ x ^ 2)
  let e_φ : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun v ↦
    supIcc a b (fun x ↦ slDirichletEigenfun v a b m x - φ x)
  let R : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun v ↦
    max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
          |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0 *
        (supIcc a b (fun x ↦ φ x ^ 2) + e_sq v) + W u * e_sq v +
      (W v + W u) * (e_φ v + M' * |slDirichletNode v a b i m - T|) ^ 2
  have hW_cont : Continuous W :=
    ((continuous_abs.comp (continuous_slNodeWeightLeft_l1 hab hi him)).max
      (continuous_abs.comp (continuous_slNodeWeightRight_l1 hab hi him))).add continuous_const
  have he_sq : Tendsto e_sq (𝓝 u) (𝓝 0) :=
    tendsto_supIcc_sub_zero hab.le (tendstoUniformlyOn_sq_of_tendstoUniformlyOn hφ_cont
      (tendstoUniformlyOn_slDirichletEigenfun_l1 hab hm u))
  have he_φ : Tendsto e_φ (𝓝 u) (𝓝 0) :=
    tendsto_supIcc_sub_zero hab.le (tendstoUniformlyOn_slDirichletEigenfun_l1 hab hm u)
  have hR_tend : Tendsto R (𝓝 u) (𝓝 0) := by
    have hw_sub : Tendsto (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
          |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0) (𝓝 u) (𝓝 0) := by
      have hc : Continuous (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
          max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
            |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0) :=
        (((continuous_abs.comp ((continuous_slNodeWeightLeft_l1 hab hi him).sub
          continuous_const)).add (continuous_abs.comp
          ((continuous_slNodeWeightRight_l1 hab hi him).sub continuous_const))).max
          continuous_const)
      simpa using hc.continuousAt (x := u).tendsto
    have ht_sub : Tendsto (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        |slDirichletNode v a b i m - T|) (𝓝 u) (𝓝 0) := by
      have hc : Continuous (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
          |slDirichletNode v a b i m - T|) :=
        continuous_abs.comp ((continuous_slDirichletNode_l1 hab hi him).sub continuous_const)
      simpa [T] using hc.continuousAt (x := u).tendsto
    have hp1 : Tendsto (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
          |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0 *
          (supIcc a b (fun x ↦ φ x ^ 2) + e_sq v)) (𝓝 u)
        (𝓝 (0 * (supIcc a b (fun x ↦ φ x ^ 2) + 0))) :=
      hw_sub.mul (tendsto_const_nhds.add he_sq)
    have hp2 : Tendsto (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ W u * e_sq v)
        (𝓝 u) (𝓝 (W u * 0)) := tendsto_const_nhds.mul he_sq
    have hp3 : Tendsto (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        (W v + W u) * (e_φ v + M' * |slDirichletNode v a b i m - T|) ^ 2) (𝓝 u)
        (𝓝 ((W u + W u) * (0 + M' * 0) ^ 2)) :=
      (hW_cont.continuousAt.tendsto.add tendsto_const_nhds).mul
        ((he_φ.add (tendsto_const_nhds.mul ht_sub)).pow 2)
    simpa [R] using (hp1.add hp2).add hp3
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hR_tend.eventually (gt_mem_nhds hε)] with v hv x hx
  rw [Real.dist_eq, abs_sub_comm]
  have hv_int := lpIntegrableOn v
  let Tv := slDirichletNode v a b i m
  let φ_v := slDirichletEigenfun v a b m
  have hφv_cont := continuousOn_slDirichletEigenfun (m := m) hab hv_int
  have hsq_diff : |φ_v x ^ 2 - φ x ^ 2| ≤ e_sq v :=
    le_supIcc ((hφv_cont.pow 2).sub (hφ_cont.pow 2)) hx
  have hφ_sq_le : |φ x ^ 2| ≤ supIcc a b (fun y ↦ φ y ^ 2) :=
    le_supIcc (hφ_cont.pow 2) hx
  have hφv_sq_le : φ_v x ^ 2 ≤ supIcc a b (fun y ↦ φ y ^ 2) + e_sq v := by
    have h1 : φ_v x ^ 2 - φ x ^ 2 ≤ |φ_v x ^ 2 - φ x ^ 2| := le_abs_self _
    have h2 : φ x ^ 2 ≤ |φ x ^ 2| := le_abs_self _
    linarith
  have hWu_nn : 0 ≤ W u := by dsimp [W]; positivity
  have hWv_nn : 0 ≤ W v := by dsimp [W]; positivity
  have hR_term3_nn : 0 ≤ (W v + W u) * (e_φ v + M' * |Tv - T|) ^ 2 := by positivity
  have hR_term12_nn : 0 ≤ max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
      |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0 *
      (supIcc a b (fun y ↦ φ y ^ 2) + e_sq v) + W u * e_sq v := by
    have := supIcc_nonneg hab.le (fun y ↦ φ y ^ 2)
    have := supIcc_nonneg hab.le (fun y ↦ φ_v y ^ 2 - φ y ^ 2)
    dsimp [e_sq]; positivity
  by_cases hside : (x ≤ T ∧ x ≤ Tv) ∨ (T < x ∧ Tv < x)
  · rcases hside with ⟨hxT, hxTv⟩ | ⟨hxT, hxTv⟩
    · have hdiff_eq : slNodeGradKernel v a b i m x - slNodeGradKernel u a b i m x =
          (slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m) * φ_v x ^ 2 +
            slNodeWeightLeft u a b i m * (φ_v x ^ 2 - φ x ^ 2) := by
        rw [slNodeGradKernel_of_le hxTv, slNodeGradKernel_of_le hxT]; ring
      rw [hdiff_eq]
      have h1 : |(slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m) * φ_v x ^ 2| ≤
          max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
            |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0 *
            (supIcc a b (fun y ↦ φ y ^ 2) + e_sq v) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (φ_v x))]
        have hdiff_le : |slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| ≤
            max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
              |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0 :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_max_left _ _)
        exact mul_le_mul hdiff_le hφv_sq_le (sq_nonneg _) (by positivity)
      have h2 : |slNodeWeightLeft u a b i m * (φ_v x ^ 2 - φ x ^ 2)| ≤ W u * e_sq v := by
        rw [abs_mul]
        have hWu_le : |slNodeWeightLeft u a b i m| ≤ W u := by
          dsimp [W]; linarith [le_max_left |slNodeWeightLeft u a b i m|
            |slNodeWeightRight u a b i m|]
        exact mul_le_mul hWu_le hsq_diff (abs_nonneg _) hWu_nn
      exact ((abs_add_le _ _).trans (by dsimp [R, Tv] at hv ⊢; linarith)).trans_lt hv
    · have hdiff_eq : slNodeGradKernel v a b i m x - slNodeGradKernel u a b i m x =
          -(slNodeWeightRight v a b i m - slNodeWeightRight u a b i m) * φ_v x ^ 2 -
            slNodeWeightRight u a b i m * (φ_v x ^ 2 - φ x ^ 2) := by
        rw [slNodeGradKernel_of_gt hxTv, slNodeGradKernel_of_gt hxT]; ring
      rw [hdiff_eq]
      have h1 : |-(slNodeWeightRight v a b i m - slNodeWeightRight u a b i m) * φ_v x ^ 2| ≤
          max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
            |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0 *
            (supIcc a b (fun y ↦ φ y ^ 2) + e_sq v) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (φ_v x))]
        have hdiff_le : |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m| ≤
            max (|slNodeWeightLeft v a b i m - slNodeWeightLeft u a b i m| +
              |slNodeWeightRight v a b i m - slNodeWeightRight u a b i m|) 0 :=
          le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_left _ _)
        exact mul_le_mul hdiff_le hφv_sq_le (sq_nonneg _) (by positivity)
      have h2 : |slNodeWeightRight u a b i m * (φ_v x ^ 2 - φ x ^ 2)| ≤ W u * e_sq v := by
        rw [abs_mul]
        have hWu_le : |slNodeWeightRight u a b i m| ≤ W u := by
          dsimp [W]; linarith [le_max_right |slNodeWeightLeft u a b i m|
            |slNodeWeightRight u a b i m|]
        exact mul_le_mul hWu_le hsq_diff (abs_nonneg _) hWu_nn
      have htri := abs_sub (-(slNodeWeightRight v a b i m - slNodeWeightRight u a b i m) *
        φ_v x ^ 2) (slNodeWeightRight u a b i m * (φ_v x ^ 2 - φ x ^ 2))
      exact (htri.trans (by dsimp [R, Tv] at hv ⊢; linarith)).trans_lt hv
  · have hxT_le : |x - T| ≤ |Tv - T| := by
      push Not at hside
      rcases le_or_gt x T with hx1 | hx1
      · have hgt : Tv < x := hside.1 hx1
        rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_neg (sub_neg.mpr (hgt.trans_le hx1))]
        linarith
      · have hle : x ≤ Tv := hside.2 hx1
        rw [abs_of_pos (sub_pos.mpr hx1), abs_of_pos (sub_pos.mpr (hx1.trans_le hle))]
        linarith
    have hφx_le : |φ x| ≤ M' * |Tv - T| :=
      (abs_slDirichletEigenfun_le_mul_sub_node hab hu_int hi him
        (fun s hs ↦ le_trans (le_supIcc hφ'_cont hs) (by dsimp [M']; linarith)) hx).trans
        (mul_le_mul_of_nonneg_left hxT_le hM'.le)
    have hφx_le' : |φ x| ≤ e_φ v + M' * |Tv - T| :=
      by linarith [supIcc_nonneg hab.le (fun y ↦ slDirichletEigenfun v a b m y - φ y)]
    have hφvx_le : |φ_v x| ≤ e_φ v + M' * |Tv - T| := by
      have htri := abs_add_le (φ_v x - φ x) (φ x); rw [sub_add_cancel] at htri
      have hd : |φ_v x - φ x| ≤ e_φ v := le_supIcc (hφv_cont.sub hφ_cont) hx
      linarith
    have hKu : |slNodeGradKernel u a b i m x| ≤ W u * (e_φ v + M' * |Tv - T|) ^ 2 := by
      rw [slNodeGradKernel_apply, abs_mul, abs_pow]
      have hHu : |slNodeStepH u a b i m x| ≤ W u := by
        rw [slNodeStepH_apply]; split_ifs
        · dsimp [W]; linarith [le_max_left |slNodeWeightLeft u a b i m|
            |slNodeWeightRight u a b i m|]
        · rw [abs_neg]; dsimp [W]; linarith [le_max_right |slNodeWeightLeft u a b i m|
            |slNodeWeightRight u a b i m|]
      exact mul_le_mul hHu (pow_le_pow_left₀ (abs_nonneg _) hφx_le' 2) (sq_nonneg _) hWu_nn
    have hKv : |slNodeGradKernel v a b i m x| ≤ W v * (e_φ v + M' * |Tv - T|) ^ 2 := by
      rw [slNodeGradKernel_apply, abs_mul, abs_pow]
      have hHv : |slNodeStepH v a b i m x| ≤ W v := by
        rw [slNodeStepH_apply]; split_ifs
        · dsimp [W]; linarith [le_max_left |slNodeWeightLeft v a b i m|
            |slNodeWeightRight v a b i m|]
        · rw [abs_neg]; dsimp [W]; linarith [le_max_right |slNodeWeightLeft v a b i m|
            |slNodeWeightRight v a b i m|]
      exact mul_le_mul hHv (pow_le_pow_left₀ (abs_nonneg _) hφvx_le 2) (sq_nonneg _) hWv_nn
    have htri := abs_sub (slNodeGradKernel v a b i m x) (slNodeGradKernel u a b i m x)
    exact (htri.trans (by dsimp [R, Tv] at hv ⊢; linarith)).trans_lt hv

private lemma tendsto_secant_slDirichletEigenfun_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    let T := slDirichletNode u a b i m
    let D := slDirichletEigenfunDeriv u a b m T
    Tendsto (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      let Th := slDirichletNode ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b i m
      if Th = T then 0 else (slDirichletEigenfun u a b m Th - (Th - T) * D) / (Th - T))
      (𝓝 0) (𝓝 0) := by
  intro T D
  have hu_int := lpIntegrableOn u
  have hT := slDirichletNode_mem_Ioo hab hu_int hi him
  have hφ'_cont := continuousOn_slDirichletEigenfunDeriv (m := m) hab hu_int
  have hadd : Tendsto (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ u + h) (𝓝 0) (𝓝 u) := by
    simpa using (show ContinuousAt (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ u + h) 0
      by fun_prop).tendsto
  have hTh_tend : Tendsto (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
      slDirichletNode ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b i m)
      (𝓝 0) (𝓝 T) :=
    ((continuous_slDirichletNode_l1 hab hi him).continuousAt (x := u)).tendsto.comp hadd
  rw [Metric.tendsto_nhds]; intro ε hε
  have hφ'_at := hφ'_cont.continuousAt (Icc_mem_nhds hT.1 hT.2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ'_at (ε / 2) (half_pos hε)
  filter_upwards [hTh_tend.eventually (Metric.ball_mem_nhds T hδ_pos)] with h hh_ball
  let Th := slDirichletNode ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b i m
  change dist Th T < δ at hh_ball
  rw [Real.dist_eq] at hh_ball
  rw [Real.dist_eq, sub_zero]
  dsimp only
  split_ifs with heq
  · simpa using hε
  · have hsub_ne : Th - T ≠ 0 := sub_ne_zero.mpr heq
    have hTh_ab := Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab (lpIntegrableOn (u + h))
      hi him)
    have hftc := (isCaratheodorySLSolOn_slDirichletEigenfun (m := m) hab
      hu_int).sub_eq_intervalIntegral_left (Ioo_subset_Icc_self hT) hTh_ab
    rw [slDirichletEigenfun_slDirichletNode hab hu_int hi him, sub_zero] at hftc
    have hint_diff : slDirichletEigenfun u a b m Th - (Th - T) * D =
        ∫ s in T..Th, (slDirichletEigenfunDeriv u a b m s - D) := by
      rw [hftc, intervalIntegral.integral_sub
        (hφ'_cont.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hT) hTh_ab) |>.intervalIntegrable)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (a := T) (b := Th) (f := fun s ↦ slDirichletEigenfunDeriv u a b m s - D) fun s hs ↦ by
        have hs_le : |s - T| < δ := by
          have hs_cc := Ioc_subset_Icc_self hs
          rcases le_total T Th with hle | hle
          · have hle' : s ∈ Icc T Th := by
              simpa only [min_eq_left hle, max_eq_right hle] using hs_cc
            rw [abs_of_nonneg (sub_nonneg.mpr hle'.1)]
            exact (sub_le_sub_right hle'.2 T).trans_lt (by rwa [abs_of_nonneg
              (sub_nonneg.mpr hle)] at hh_ball)
          · have hle' : s ∈ Icc Th T := by
              simpa only [min_eq_right hle, max_eq_left hle] using hs_cc
            rw [abs_of_nonpos (sub_nonpos.mpr hle'.2)]
            have := sub_le_sub_left hle'.1 T
            rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hh_ball; linarith
        simpa [Real.dist_eq, D] using (hδ hs_le).le
    rw [← hint_diff, Real.norm_eq_abs] at hbnd
    rw [abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr hsub_ne)).mpr hbnd).trans_lt (half_lt_self hε)

private lemma slNodeFDeriv_mul_deriv_sq_eq {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m)
    (u h : Lp ℝ 1 (volume.restrict (Icc a b))) :
    let T := slDirichletNode u a b i m
    let φ := slDirichletEigenfun u a b m
    slDirichletEigenfunDeriv u a b m T ^ 2 * slNodeFDeriv 1 a b i m u h =
      (∫ t in Icc a T, φ t ^ 2 * h t) -
        slEigenvalueFDeriv 1 a b m u h * ∫ t in Icc a T, φ t ^ 2 := by
  intro T φ
  have hu_int := lpIntegrableOn u
  have hT := slDirichletNode_mem_Ioo hab hu_int hi him
  have hφ_cont := continuousOn_slDirichletEigenfun (m := m) hab hu_int
  let IL := ∫ t in Icc a T, φ t ^ 2
  let IR := ∫ t in Icc T b, φ t ^ 2
  have hIL_IR : IL + IR = 1 :=
    setIntegral_slDirichletEigenfun_sq_left_add_right_eq_one hab hu_int hi him
  have hK_int : IntegrableOn (fun x ↦ slNodeGradKernel u a b i m x * h x) (Icc a b) :=
    integrableOn_continuousOn_mul_l1 Subset.rfl (continuousOn_slNodeGradKernel hab hu_int hi him) h
  have hφ2_int : IntegrableOn (fun x ↦ φ x ^ 2 * h x) (Icc a b) :=
    integrableOn_continuousOn_mul_l1 Subset.rfl (hφ_cont.pow 2) h
  have hunion : Icc a T ∪ Ioc T b = Icc a b := Icc_union_Ioc_eq_Icc hT.1.le hT.2.le
  have hdisj : Disjoint (Icc a T) (Ioc T b) :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.1.not_ge hx₁.2
  have hsplit_fn : ∀ f : ℝ → ℝ, IntegrableOn f (Icc a b) →
      (∫ x in Icc a b, f x) = (∫ x in Icc a T, f x) + ∫ x in Ioc T b, f x := fun f hf ↦ by
    rw [← setIntegral_union hdisj measurableSet_Ioc (hf.mono_set (Icc_subset_Icc_right hT.2.le))
      (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hT.1.le))), hunion]
  have hsplit_K : slNodeFDeriv 1 a b i m u h =
      slNodeWeightLeft u a b i m * (∫ t in Icc a T, φ t ^ 2 * h t) -
        slNodeWeightRight u a b i m * ∫ t in Icc T b, φ t ^ 2 * h t := by
    rw [slNodeFDeriv_apply, hsplit_fn _ hK_int]
    have hl : (∫ x in Icc a T, slNodeGradKernel u a b i m x * h x) =
        slNodeWeightLeft u a b i m * ∫ x in Icc a T, φ x ^ 2 * h x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        rw [slNodeGradKernel_of_le hx.2]; ring
    have hr : (∫ x in Ioc T b, slNodeGradKernel u a b i m x * h x) =
        -(slNodeWeightRight u a b i m * ∫ x in Icc T b, φ x ^ 2 * h x) := by
      rw [← integral_const_mul, ← integral_neg, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        have := eqOn_slNodeGradKernel_Icc_right hab hu_int hi him hx
        dsimp only [φ] at *; rw [this]; ring
    rw [hl, hr]; ring
  have hsplit_φ2 : slEigenvalueFDeriv 1 a b m u h =
      (∫ t in Icc a T, φ t ^ 2 * h t) + ∫ t in Icc T b, φ t ^ 2 * h t := by
    rw [slEigenvalueFDeriv_apply, hsplit_fn _ hφ2_int,
      integral_Icc_eq_integral_Ioc (x := T) (y := b)]
  rw [hsplit_K, hsplit_φ2, slNodeWeightLeft_eq_div, slNodeWeightRight_eq_div]
  change slDirichletEigenfunDeriv u a b m T ^ 2 * (IR / _ * _ - IL / _ * _) = _ - _ * IL
  have hIR_eq : IR = 1 - IL := by linarith
  have hD_ne : slDirichletEigenfunDeriv u a b m T ≠ 0 :=
    slDirichletEigenfunDeriv_slDirichletNode_ne_zero hab hu_int hi him
  dsimp only [T] at hD_ne ⊢
  rw [hIR_eq]
  field_simp [hD_ne]
  ring

/-- **Fréchet differentiability of `ODE.slDirichletNode` on `$L^1([a, b])$`** proved directly via
the Green–Lagrange Wronskian identity on `[a, T_{i, m}(u + h)]`. -/
theorem hasFDerivAt_slDirichletNode_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    HasFDerivAt (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletNode v a b i m)
      (slNodeFDeriv 1 a b i m u) u := by
  have hm : 1 ≤ m := by omega
  have hu_int := lpIntegrableOn u
  let T := slDirichletNode u a b i m
  have hT := slDirichletNode_mem_Ioo hab hu_int hi him
  let φ := slDirichletEigenfun u a b m
  let φ' := slDirichletEigenfunDeriv u a b m
  have hφ_cont := continuousOn_slDirichletEigenfun (m := m) hab hu_int
  have hφ'_cont := continuousOn_slDirichletEigenfunDeriv (m := m) hab hu_int
  let D := φ' T
  have hD_ne : D ≠ 0 := slDirichletEigenfunDeriv_slDirichletNode_ne_zero hab hu_int hi him
  have hD_sq : 0 < D ^ 2 := sq_pos_of_ne_zero hD_ne
  let B : ℝ := supIcc a b φ + 1
  have hB : 0 < B := by linarith [supIcc_nonneg hab.le φ]
  let M' : ℝ := supIcc a b φ' + 1
  have hM' : 0 < M' := by linarith [supIcc_nonneg hab.le φ']
  have hadd : Tendsto (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ u + h) (𝓝 0) (𝓝 u) := by
    simpa using (show ContinuousAt (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ u + h) 0
      by fun_prop).tendsto
  let Th : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    slDirichletNode ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b i m
  have hTh_tend : Tendsto Th (𝓝 0) (𝓝 T) :=
    ((continuous_slDirichletNode_l1 hab hi him).continuousAt (x := u)).tendsto.comp hadd
  let r₁ : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    if Th h = T then 0 else (φ (Th h) - (Th h - T) * D) / (Th h - T)
  have hr₁_tend : Tendsto r₁ (𝓝 0) (𝓝 0) := tendsto_secant_slDirichletEigenfun_l1 hab hi him u
  let qh : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    (D + r₁ h) * slDirichletEigenfunDeriv
      ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b m (Th h)
  have hqh_tend : Tendsto qh (𝓝 0) (𝓝 (D ^ 2)) := by
    have hp₁ : Tendsto (fun h ↦ D + r₁ h) (𝓝 0) (𝓝 (D + 0)) := tendsto_const_nhds.add hr₁_tend
    have hp₂ : Tendsto (fun h : Lp ℝ 1 (volume.restrict (Icc a b)) ↦
        slDirichletEigenfunDeriv ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b m
          (Th h)) (𝓝 0) (𝓝 D) :=
      (((continuous_slDirichletEigenfunDeriv_at_node_l1 hab hi him).continuousAt
        (x := u)).tendsto.comp hadd)
    simpa [qh, D, sq] using hp₁.mul hp₂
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
  classical
  let elam : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    if h = 0 then 0 else
      |slDirichletEigenvalue ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b m -
        slDirichletEigenvalue u a b m - slEigenvalueFDeriv 1 a b m u h| / ‖h‖
  have helam : Tendsto elam (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hdf := hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (hasFDerivAt_slDirichletEigenvalue_l1 hab hm u)
    filter_upwards [(Asymptotics.isLittleO_iff.mp hdf) (half_pos hε)] with h hh
    rw [Real.dist_eq, sub_zero]; dsimp only [elam]
    split_ifs with hz
    · simpa using hε
    · rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
      rw [Real.norm_eq_abs] at hh
      exact ((div_le_iff₀ (norm_pos_iff.mpr hz)).mpr hh).trans_lt (half_lt_self hε)
  let Lnorm : ℝ := ‖slEigenvalueFDeriv 1 a b m u‖ + 1
  let c₃ : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    M' * |Th h - T| * (2 * B) * (1 + (b - a) * (Lnorm + elam h)) +
      B * eφ h + elam h * ((b - a) * (2 * B ^ 2)) + Lnorm * ((b - a) * B * eφ h)
  have hc₃_tend : Tendsto c₃ (𝓝 0) (𝓝 0) := by
    have ht_diff : Tendsto (fun h ↦ |Th h - T|) (𝓝 0) (𝓝 0) := by
      have hsub : Tendsto (fun h ↦ Th h - T) (𝓝 0) (𝓝 (T - T)) :=
        hTh_tend.sub tendsto_const_nhds
      rw [sub_self] at hsub
      have hcomp : Tendsto (fun h ↦ |Th h - T|) (𝓝 0) (𝓝 |0|) :=
        (continuous_abs.tendsto (0 : ℝ)).comp hsub
      rwa [abs_zero] at hcomp
    have hL_lim : Tendsto (fun h ↦ 1 + (b - a) * (Lnorm + elam h)) (𝓝 0)
        (𝓝 (1 + (b - a) * (Lnorm + 0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add helam))
    have hp1 : Tendsto (fun h ↦ M' * |Th h - T| * (2 * B) *
        (1 + (b - a) * (Lnorm + elam h))) (𝓝 0)
        (𝓝 (M' * 0 * (2 * B) * (1 + (b - a) * (Lnorm + 0)))) :=
      (((tendsto_const_nhds (x := M')).mul ht_diff).mul
        (tendsto_const_nhds (x := 2 * B))).mul hL_lim
    have hp2 : Tendsto (fun h ↦ B * eφ h) (𝓝 0) (𝓝 (B * 0)) := tendsto_const_nhds.mul heφ
    have hp3 : Tendsto (fun h ↦ elam h * ((b - a) * (2 * B ^ 2))) (𝓝 0)
        (𝓝 (0 * ((b - a) * (2 * B ^ 2)))) := helam.mul tendsto_const_nhds
    have hp4 : Tendsto (fun h ↦ Lnorm * ((b - a) * B * eφ h)) (𝓝 0)
        (𝓝 (Lnorm * ((b - a) * B * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul heφ)
    simpa [c₃] using ((hp1.add hp2).add hp3).add hp4
  let c_tot : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ := fun h ↦
    c₃ h / |qh h| + |D ^ 2 / qh h - 1| * ‖slNodeFDeriv 1 a b i m u‖
  have hc_tot : Tendsto c_tot (𝓝 0) (𝓝 0) := by
    have hq_abs : Tendsto (fun h ↦ |qh h|) (𝓝 0) (𝓝 (D ^ 2)) := by
      have hcomp : Tendsto (fun h ↦ |qh h|) (𝓝 0) (𝓝 |D ^ 2|) :=
        (continuous_abs.tendsto (D ^ 2)).comp hqh_tend
      rwa [abs_of_pos hD_sq] at hcomp
    have hp1 : Tendsto (fun h ↦ c₃ h / |qh h|) (𝓝 0) (𝓝 (0 / D ^ 2)) :=
      hc₃_tend.div hq_abs hD_sq.ne'
    have hp2 : Tendsto (fun h ↦ |D ^ 2 / qh h - 1| * ‖slNodeFDeriv 1 a b i m u‖) (𝓝 0)
        (𝓝 (|D ^ 2 / D ^ 2 - 1| * ‖slNodeFDeriv 1 a b i m u‖)) :=
      ((continuous_abs.tendsto (D ^ 2 / D ^ 2 - 1)).comp
        ((tendsto_const_nhds.div hqh_tend hD_sq.ne').sub tendsto_const_nhds)).mul
        tendsto_const_nhds
    simpa [c_tot, div_self hD_sq.ne'] using hp1.add hp2
  refine hasFDerivAt_of_eventually_le_mul_norm hc_tot ?_
  filter_upwards [heφ.eventually (gt_mem_nhds zero_lt_one),
    hqh_tend.eventually (lt_mem_nhds (half_lt_self hD_sq))] with h he_lt1 hqh_gt
  let v := u + h
  have hv_int := lpIntegrableOn v
  let φ_v := slDirichletEigenfun v a b m
  let φ'_v := slDirichletEigenfunDeriv v a b m
  have hφ_v_cont := continuousOn_slDirichletEigenfun (m := m) hab hv_int
  have hTv : Th h ∈ Ioo a b := slDirichletNode_mem_Ioo hab hv_int hi him
  have hgl := green_lagrange_wronskian
    (isCaratheodorySLSolOn_slDirichletEigenfun (m := m) hab hu_int)
    (isCaratheodorySLSolOn_slDirichletEigenfun (m := m) hab hv_int)
    (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hTv) hTv.1.le
  rw [slDirichletEigenfun_left, slDirichletEigenfun_left,
    slDirichletEigenfun_slDirichletNode hab hv_int hi him] at hgl
  simp only [zero_mul, mul_zero, sub_self, sub_zero] at hgl
  have hφTh_eq : φ (Th h) = (Th h - T) * (D + r₁ h) := by
    dsimp only [r₁]; split_ifs with heq
    · rw [heq, sub_self, zero_mul]
      exact slDirichletEigenfun_slDirichletNode hab hu_int hi him
    · have hne : Th h - T ≠ 0 := sub_ne_zero.mpr heq; field_simp [hne]; ring
  have hlhs_eq : φ (Th h) * φ'_v (Th h) = (Th h - T) * qh h := by
    dsimp only [qh, φ'_v, v]; rw [hφTh_eq]; ring
  let Δlam := slDirichletEigenvalue v a b m - slDirichletEigenvalue u a b m
  have helam_le : |Δlam - slEigenvalueFDeriv 1 a b m u h| ≤ elam h * ‖h‖ := by
    dsimp only [elam, Δlam, v]; split_ifs with hz
    · rw [hz, add_zero, sub_self, map_zero, sub_zero, abs_zero, zero_mul]
    · rw [div_mul_cancel₀ _ (norm_pos_iff.mpr hz).ne']
  have hΔlam_le : |Δlam| ≤ (Lnorm + elam h) * ‖h‖ := by
    have h1 := abs_add_le (Δlam - slEigenvalueFDeriv 1 a b m u h) (slEigenvalueFDeriv 1 a b m u h)
    rw [sub_add_cancel] at h1
    have h2 : |slEigenvalueFDeriv 1 a b m u h| ≤ Lnorm * ‖h‖ := by
      have hop := (slEigenvalueFDeriv 1 a b m u).le_opNorm h
      rw [Real.norm_eq_abs] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right (by dsimp [Lnorm]; linarith) (norm_nonneg h))
    nlinarith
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
  let g_int : ℝ → ℝ := fun t ↦ (h t - Δlam) * φ t * φ_v t
  have hg_int_ab : IntegrableOn g_int (Icc a b) := by
    have h1 := integrableOn_continuousOn_mul_l1 Subset.rfl (hφ_cont.mul hφ_v_cont) h
    have h2 : IntegrableOn (fun t ↦ Δlam * (φ t * φ_v t)) (Icc a b) :=
      (hφ_cont.mul hφ_v_cont).integrableOn_Icc.const_mul _
    exact (h1.sub h2).congr_fun (fun t _ ↦ by dsimp [g_int]; ring) measurableSet_Icc
  have hgl_g : φ (Th h) * φ'_v (Th h) = ∫ t in a..(Th h), g_int t := by
    change slDirichletEigenfun u a b m (Th h) * slDirichletEigenfunDeriv v a b m (Th h) =
      ∫ t in a..(Th h), g_int t
    rw [hgl, intervalIntegral.integral_of_le hTv.1.le, intervalIntegral.integral_of_le hTv.1.le]
    refine integral_congr_ae ?_
    have hae := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hTv.2.le)) (Lp.coeFn_add u h)
    refine hae.mono fun t ht ↦ ?_
    have ht' : (v : ℝ → ℝ) t = u t + h t := by simpa only [v, Pi.add_apply] using ht
    change ((v : ℝ → ℝ) t - u t - Δlam) *
      slDirichletEigenfun u a b m t * slDirichletEigenfun v a b m t = g_int t
    dsimp [g_int]; rw [ht', add_sub_cancel_left]
  have hiv_aT : IntervalIntegrable g_int volume a T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.1.le).mpr
      (hg_int_ab.mono_set (Icc_subset_Icc_right hT.2.le))
  have hsub_uIoc : Ι T (Th h) ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans
      (uIcc_subset_Icc (Ioo_subset_Icc_self hT) (Ioo_subset_Icc_self hTv))
  have hiv_TTh : IntervalIntegrable g_int volume T (Th h) :=
    intervalIntegrable_iff.mpr (hg_int_ab.mono_set hsub_uIoc)
  have hsplit : φ (Th h) * φ'_v (Th h) =
      (∫ t in Icc a T, g_int t) + ∫ t in T..(Th h), g_int t := by
    rw [hgl_g, ← intervalIntegral.integral_add_adjacent_intervals hiv_aT hiv_TTh,
      intervalIntegral.integral_of_le hT.1.le, ← integral_Icc_eq_integral_Ioc]
  have hb_TTh : |∫ t in T..(Th h), g_int t| ≤
      M' * |Th h - T| * (2 * B) * (1 + (b - a) * (Lnorm + elam h)) * ‖h‖ := by
    let C₀ : ℝ := M' * |Th h - T| * (2 * B)
    have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hpt : ∀ t ∈ Ι T (Th h), |g_int t| ≤ C₀ * (|h t| + |Δlam|) := fun t ht ↦ by
      have ht_ab := hsub_uIoc ht
      have ht_sub : |t - T| ≤ |Th h - T| := by
        have ht_cc := Ioc_subset_Icc_self ht
        rcases le_total T (Th h) with hle | hle
        · have hle' : t ∈ Icc T (Th h) := by
            simpa only [min_eq_left hle, max_eq_right hle] using ht_cc
          rw [abs_of_nonneg (sub_nonneg.mpr hle'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hle'.2]
        · have hle' : t ∈ Icc (Th h) T := by
            simpa only [min_eq_right hle, max_eq_left hle] using ht_cc
          rw [abs_of_nonpos (sub_nonpos.mpr hle'.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hle'.1]
      have hφt : |φ t| ≤ M' * |Th h - T| :=
        (abs_slDirichletEigenfun_le_mul_sub_node hab hu_int hi him
          (fun s hs ↦ le_trans (le_supIcc hφ'_cont hs) (by dsimp [M']; linarith)) ht_ab).trans
          (mul_le_mul_of_nonneg_left ht_sub hM'.le)
      dsimp only [g_int]; rw [abs_mul, abs_mul]
      have h1 : |h t - Δlam| ≤ |h t| + |Δlam| := abs_sub _ _
      have h2 : |φ t| * |φ_v t| ≤ C₀ := by
        dsimp [C₀]; exact mul_le_mul hφt (hφv_le t ht_ab) (abs_nonneg _) (by positivity)
      calc |h t - Δlam| * |φ t| * |φ_v t|
          = |h t - Δlam| * (|φ t| * |φ_v t|) := by ring
        _ ≤ (|h t| + |Δlam|) * C₀ :=
            mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _ = C₀ * (|h t| + |Δlam|) := by ring
    have hi_h : IntegrableOn (fun t ↦ |h t|) (Icc a b) :=
      show Integrable (fun t ↦ ‖(h : ℝ → ℝ) t‖) (volume.restrict (Icc a b)) from
        (lpIntegrableOn h).norm
    have hi_lam : IntegrableOn (fun _ : ℝ ↦ |Δlam|) (Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hdom_int : IntegrableOn (fun t ↦ C₀ * (|h t| + |Δlam|)) (Icc a b) :=
      (hi_h.add hi_lam).const_mul C₀
    have hint_h : (∫ t in Icc a b, |h t|) = ‖h‖ := (l1_norm_eq_setIntegral h).symm
    calc |∫ t in T..(Th h), g_int t|
        = ‖∫ t in Ι T (Th h), g_int t‖ := by
          rw [← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
      _ ≤ ∫ t in Ι T (Th h), ‖g_int t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ι T (Th h), C₀ * (|h t| + |Δlam|) := by
          refine integral_mono_ae (hg_int_ab.mono_set hsub_uIoc).norm
            (hdom_int.mono_set hsub_uIoc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simpa only [Real.norm_eq_abs] using hpt t ht
      _ ≤ ∫ t in Icc a b, C₀ * (|h t| + |Δlam|) :=
          setIntegral_mono_set hdom_int
            (Eventually.of_forall fun t ↦ mul_nonneg hC₀_nn (by positivity))
            (Eventually.of_forall fun t ht ↦ hsub_uIoc ht)
      _ = C₀ * (‖h‖ + (b - a) * |Δlam|) := by
          rw [integral_const_mul, integral_add hi_h hi_lam, hint_h,
            setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
      _ ≤ C₀ * (‖h‖ + (b - a) * ((Lnorm + elam h) * ‖h‖)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hΔlam_le (sub_nonneg.mpr hab.le)])
            hC₀_nn
      _ = M' * |Th h - T| * (2 * B) * (1 + (b - a) * (Lnorm + elam h)) * ‖h‖ := by
          dsimp [C₀]; ring
  have hJ_eq := slNodeFDeriv_mul_deriv_sq_eq hab hi him u h
  have hsub_aT : Icc a T ⊆ Icc a b := Icc_subset_Icc_right hT.2.le
  have haT_decomp : (∫ t in Icc a T, g_int t) - D ^ 2 * slNodeFDeriv 1 a b i m u h =
      (∫ t in Icc a T, φ t * (φ_v t - φ t) * h t) -
        (Δlam - slEigenvalueFDeriv 1 a b m u h) * (∫ t in Icc a T, φ t * φ_v t) -
        slEigenvalueFDeriv 1 a b m u h * ∫ t in Icc a T, φ t * (φ_v t - φ t) := by
    have hi1 : IntegrableOn (fun t ↦ φ t * φ_v t * h t) (Icc a T) :=
      (integrableOn_continuousOn_mul_l1 hsub_aT ((hφ_cont.mul hφ_v_cont).mono hsub_aT) h).congr_fun
        (fun t _ ↦ rfl) measurableSet_Icc
    have hi2 : IntegrableOn (fun t ↦ φ t ^ 2 * h t) (Icc a T) :=
      integrableOn_continuousOn_mul_l1 hsub_aT ((hφ_cont.pow 2).mono hsub_aT) h
    have hi3 : IntegrableOn (fun t ↦ Δlam * (φ t * φ_v t)) (Icc a T) :=
      ((hφ_cont.mul hφ_v_cont).mono hsub_aT).integrableOn_Icc.const_mul _
    have hg_split : (∫ t in Icc a T, g_int t) =
        (∫ t in Icc a T, φ t * φ_v t * h t) - Δlam * ∫ t in Icc a T, φ t * φ_v t := by
      rw [← integral_const_mul, ← integral_sub hi1 hi3]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by dsimp [g_int]; ring
    have hφ_split : (∫ t in Icc a T, φ t * (φ_v t - φ t) * h t) =
        (∫ t in Icc a T, φ t * φ_v t * h t) - ∫ t in Icc a T, φ t ^ 2 * h t := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring
    have hi_prod : IntegrableOn (fun t ↦ φ t * φ_v t) (Icc a T) :=
      ((hφ_cont.mul hφ_v_cont).mono hsub_aT).integrableOn_Icc
    have hi_sq : IntegrableOn (fun t ↦ φ t ^ 2) (Icc a T) :=
      ((hφ_cont.pow 2).mono hsub_aT).integrableOn_Icc
    have hsq_split : (∫ t in Icc a T, φ t * (φ_v t - φ t)) =
        (∫ t in Icc a T, φ t * φ_v t) - ∫ t in Icc a T, φ t ^ 2 := by
      rw [← integral_sub hi_prod hi_sq]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring
    rw [hg_split, hJ_eq, hφ_split, hsq_split]; ring
  have hb_aT1 : |∫ t in Icc a T, φ t * (φ_v t - φ t) * h t| ≤ B * eφ h * ‖h‖ :=
    abs_setIntegral_sub_mul_l1_le hsub_aT ((hφ_cont.mul (hφ_v_cont.sub hφ_cont)).mono hsub_aT)
      (mul_nonneg hB.le (supIcc_nonneg hab.le _))
      (fun t ht ↦ by
        change |φ t * (φ_v t - φ t)| ≤ B * eφ h
        rw [abs_mul]; exact mul_le_mul (hφ_le t (hsub_aT ht))
          (hdiff_le t (hsub_aT ht)) (abs_nonneg _) hB.le) h
  have hb_int_prod : |∫ t in Icc a T, φ t * φ_v t| ≤ (b - a) * (2 * B ^ 2) := by
    calc |∫ t in Icc a T, φ t * φ_v t|
        ≤ ∫ t in Icc a T, |φ t * φ_v t| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Icc a T, 2 * B ^ 2 := by
          refine integral_mono_ae ((hφ_cont.mul hφ_v_cont).mono hsub_aT).integrableOn_Icc.norm
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [abs_mul]; nlinarith [hφ_le t (hsub_aT ht), hφv_le t (hsub_aT ht), abs_nonneg (φ t)]
      _ = (T - a) * (2 * B ^ 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hT.1.le), smul_eq_mul]
      _ ≤ (b - a) * (2 * B ^ 2) := mul_le_mul_of_nonneg_right (by linarith [hT.2]) (by positivity)
  have hb_int_diff : |∫ t in Icc a T, φ t * (φ_v t - φ t)| ≤ (b - a) * B * eφ h := by
    calc |∫ t in Icc a T, φ t * (φ_v t - φ t)|
        ≤ ∫ t in Icc a T, |φ t * (φ_v t - φ t)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Icc a T, B * eφ h := by
          refine integral_mono_ae
            ((hφ_cont.mul (hφ_v_cont.sub hφ_cont)).mono hsub_aT).integrableOn_Icc.norm
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [abs_mul]; exact mul_le_mul (hφ_le t (hsub_aT ht)) (hdiff_le t (hsub_aT ht))
            (abs_nonneg _) hB.le
      _ = (T - a) * (B * eφ h) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hT.1.le), smul_eq_mul]
      _ ≤ (b - a) * B * eφ h := by
          have he_nn : 0 ≤ eφ h := supIcc_nonneg hab.le (fun x ↦
            slDirichletEigenfun (u + h : Lp ℝ 1 (volume.restrict (Icc a b))) a b m x - φ x)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right hT.2.le a) (mul_nonneg hB.le he_nn)
  have hb_aT2 : |(Δlam - slEigenvalueFDeriv 1 a b m u h) * ∫ t in Icc a T, φ t * φ_v t| ≤
      elam h * ((b - a) * (2 * B ^ 2)) * ‖h‖ := by
    rw [abs_mul]
    have helam_nn : 0 ≤ elam h := by
      dsimp [elam]; split_ifs <;> positivity
    calc |Δlam - slEigenvalueFDeriv 1 a b m u h| * |∫ t in Icc a T, φ t * φ_v t|
        ≤ (elam h * ‖h‖) * ((b - a) * (2 * B ^ 2)) :=
          mul_le_mul helam_le hb_int_prod (abs_nonneg _) (mul_nonneg helam_nn (norm_nonneg h))
      _ = elam h * ((b - a) * (2 * B ^ 2)) * ‖h‖ := by ring
  have hb_aT3 : |slEigenvalueFDeriv 1 a b m u h * ∫ t in Icc a T, φ t * (φ_v t - φ t)| ≤
      Lnorm * ((b - a) * B * eφ h) * ‖h‖ := by
    rw [abs_mul]
    have hL_le : |slEigenvalueFDeriv 1 a b m u h| ≤ Lnorm * ‖h‖ := by
      have hop := (slEigenvalueFDeriv 1 a b m u).le_opNorm h
      rw [Real.norm_eq_abs] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right (by dsimp [Lnorm]; linarith) (norm_nonneg h))
    calc |slEigenvalueFDeriv 1 a b m u h| * |∫ t in Icc a T, φ t * (φ_v t - φ t)|
        ≤ (Lnorm * ‖h‖) * ((b - a) * B * eφ h) :=
          mul_le_mul hL_le hb_int_diff (abs_nonneg _)
            (mul_nonneg (by dsimp [Lnorm]; positivity) (norm_nonneg h))
      _ = Lnorm * ((b - a) * B * eφ h) * ‖h‖ := by ring
  have hmain_err : |(Th h - T) * qh h - D ^ 2 * slNodeFDeriv 1 a b i m u h| ≤ c₃ h * ‖h‖ := by
    have heq : (Th h - T) * qh h - D ^ 2 * slNodeFDeriv 1 a b i m u h =
        (∫ t in T..(Th h), g_int t) +
          ((∫ t in Icc a T, g_int t) - D ^ 2 * slNodeFDeriv 1 a b i m u h) := by
      linarith [hlhs_eq, hsplit]
    rw [heq, haT_decomp]
    have ht1 := abs_add_le (∫ t in T..(Th h), g_int t)
      ((∫ t in Icc a T, φ t * (φ_v t - φ t) * h t) -
        (Δlam - slEigenvalueFDeriv 1 a b m u h) * (∫ t in Icc a T, φ t * φ_v t) -
        slEigenvalueFDeriv 1 a b m u h * ∫ t in Icc a T, φ t * (φ_v t - φ t))
    have ht2 := abs_sub ((∫ t in Icc a T, φ t * (φ_v t - φ t) * h t) -
      (Δlam - slEigenvalueFDeriv 1 a b m u h) * (∫ t in Icc a T, φ t * φ_v t))
      (slEigenvalueFDeriv 1 a b m u h * ∫ t in Icc a T, φ t * (φ_v t - φ t))
    have ht3 := abs_sub (∫ t in Icc a T, φ t * (φ_v t - φ t) * h t)
      ((Δlam - slEigenvalueFDeriv 1 a b m u h) * (∫ t in Icc a T, φ t * φ_v t))
    dsimp only [c₃]; linarith
  have hqh_pos : 0 < qh h := lt_trans (half_pos hD_sq) hqh_gt
  have hfin_eq : slDirichletNode ((u + h : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) a b i m -
      slDirichletNode u a b i m - slNodeFDeriv 1 a b i m u h =
      ((Th h - T) * qh h - D ^ 2 * slNodeFDeriv 1 a b i m u h) / qh h +
        (D ^ 2 / qh h - 1) * slNodeFDeriv 1 a b i m u h := by
    change Th h - T - slNodeFDeriv 1 a b i m u h = _
    field_simp [hqh_pos.ne']; ring
  rw [hfin_eq]
  have hp1 : |((Th h - T) * qh h - D ^ 2 * slNodeFDeriv 1 a b i m u h) / qh h| ≤
      (c₃ h / |qh h|) * ‖h‖ := by
    rw [abs_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmain_err (abs_nonneg _)
  have hp2 : |(D ^ 2 / qh h - 1) * slNodeFDeriv 1 a b i m u h| ≤
      |D ^ 2 / qh h - 1| * ‖slNodeFDeriv 1 a b i m u‖ * ‖h‖ := by
    rw [abs_mul, mul_assoc]
    have hop := (slNodeFDeriv 1 a b i m u).le_opNorm h
    rw [Real.norm_eq_abs] at hop
    exact mul_le_mul_of_nonneg_left hop (abs_nonneg _)
  dsimp only [c_tot]
  linarith [abs_add_le (((Th h - T) * qh h - D ^ 2 * slNodeFDeriv 1 a b i m u h) / qh h)
    ((D ^ 2 / qh h - 1) * slNodeFDeriv 1 a b i m u h)]

/-- Operator-norm continuity of `ODE.slNodeFDeriv 1` on `$L^1([a, b])$` (`a < b`, `1 ≤ i < m`). -/
theorem continuous_slNodeFDeriv_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    Continuous (slNodeFDeriv 1 a b i m) :=
  continuous_iff_continuousAt.mpr fun u ↦ continuousAt_pairedIntegralDual_one
    (fun v ↦ memLp_top_slNodeGradKernel_uncond (lpIntegrableOn v))
    (tendstoUniformlyOn_slNodeGradKernel_l1 hab hi him u)

/-- **`C¹` regularity of `ODE.slDirichletNode` on `$L^1([a, b])$`** (`a < b`, `1 ≤ i < m`). -/
theorem contDiff_one_slDirichletNode_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    ContDiff ℝ 1 (fun u : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletNode u a b i m) :=
  contDiff_one_iff_fderiv.mpr
    ⟨fun u ↦ (hasFDerivAt_slDirichletNode_l1 hab hi him u).differentiableAt,
      (continuous_slNodeFDeriv_l1 hab hi him).congr fun u ↦
        (hasFDerivAt_slDirichletNode_l1 hab hi him u).fderiv.symm⟩

/-- **Strict Fréchet differentiability of `ODE.slDirichletNode` on `$L^1([a, b])$`** (`a < b`,
`1 ≤ i < m`). -/
theorem hasStrictFDerivAt_slDirichletNode_l1 {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    HasStrictFDerivAt
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletNode v a b i m)
      (slNodeFDeriv 1 a b i m u) u :=
  (contDiff_one_slDirichletNode_l1 hab hi him).contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_slDirichletNode_l1 hab hi him u) one_ne_zero

/-- **`C¹` regularity of `ODE.slDirichletNode` on `Lp ℝ p (volume.restrict (Icc a b))`** for every
`1 ≤ p ≤ ∞` (`a < b`, `1 ≤ i < m`). -/
theorem contDiff_one_slDirichletNode_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) :
    ContDiff ℝ 1 (fun u : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletNode u a b i m) := by
  have hcomp : (fun u : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletNode u a b i m) =
      (fun v : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletNode v a b i m) ∘
        lpToL1CLM p a b := by
    ext u; exact (slDirichletNode_congr_ae (coeFn_lpToL1CLM p a b u)).symm
  rw [hcomp]; exact (contDiff_one_slDirichletNode_l1 hab hi him).comp (lpToL1CLM p a b).contDiff

/-- **Strict Fréchet differentiability of `ODE.slDirichletNode` on
`Lp ℝ p (volume.restrict (Icc a b))`** for every `1 ≤ p ≤ ∞` (`a < b`, `1 ≤ i < m`). -/
theorem hasStrictFDerivAt_slDirichletNode_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ p (volume.restrict (Icc a b))) :
    HasStrictFDerivAt
      (fun v : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletNode v a b i m)
      (slNodeFDeriv p a b i m u) u := by
  have hcomp : (fun v : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletNode v a b i m) =
      (fun w : Lp ℝ 1 (volume.restrict (Icc a b)) ↦ slDirichletNode w a b i m) ∘
        lpToL1CLM p a b := by
    ext v; exact (slDirichletNode_congr_ae (coeFn_lpToL1CLM p a b v)).symm
  have hfderiv_eq : (slNodeFDeriv 1 a b i m (lpToL1CLM p a b u)).comp (lpToL1CLM p a b) =
      slNodeFDeriv p a b i m u := by
    ext h; rw [ContinuousLinearMap.comp_apply, slNodeFDeriv_apply, slNodeFDeriv_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, coeFn_lpToL1CLM p a b h] with x hx hxh
    rw [eqOn_slNodeGradKernel_of_ae_eq hab.le (lpIntegrableOn (lpToL1CLM p a b u))
      (coeFn_lpToL1CLM p a b u) hx, hxh]
  rw [hcomp, ← hfderiv_eq]
  exact (hasStrictFDerivAt_slDirichletNode_l1 hab hi him (lpToL1CLM p a b u)).comp u
    (lpToL1CLM p a b).hasStrictFDerivAt

/-- **Fréchet differentiability of `ODE.slDirichletNode` on
`Lp ℝ p (volume.restrict (Icc a b))`** for every `1 ≤ p ≤ ∞` (`a < b`, `1 ≤ i < m`). -/
theorem hasFDerivAt_slDirichletNode_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ p (volume.restrict (Icc a b))) :
    HasFDerivAt
      (fun v : Lp ℝ p (volume.restrict (Icc a b)) ↦ slDirichletNode v a b i m)
      (slNodeFDeriv p a b i m u) u :=
  (hasStrictFDerivAt_slDirichletNode_lp p hab hi him u).hasFDerivAt

/-- **Nonvanishing of `ODE.slNodeFDeriv`** on `Lp ℝ p (volume.restrict (Icc a b))` (`a < b`,
`1 ≤ i < m`, `1 ≤ p ≤ ∞`). -/
theorem slNodeFDeriv_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ p (volume.restrict (Icc a b))) :
    slNodeFDeriv p a b i m u ≠ 0 := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  have hu_int := lpIntegrableOn u
  let T := slDirichletNode u a b i m
  have hT := slDirichletNode_mem_Ioo hab hu_int hi him
  let h_fn : ℝ → ℝ := (Icc a T).indicator (fun _ ↦ (1 : ℝ))
  have hh_mem : MemLp h_fn p (volume.restrict (Icc a b)) :=
    (memLp_top_of_bound
      ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by
        dsimp [h_fn]; rw [indicator_apply]; split_ifs <;> simp)).mono_exponent le_top
  intro hzero
  have heval : slNodeFDeriv p a b i m u (hh_mem.toLp h_fn) = 0 := by rw [hzero]; simp
  rw [slNodeFDeriv_apply] at heval
  have hind : (∫ x in Icc a b, slNodeGradKernel u a b i m x * (hh_mem.toLp h_fn) x) =
      slNodeWeightLeft u a b i m * ∫ x in Icc a T, slDirichletEigenfun u a b m x ^ 2 := by
    have hae : (∫ x in Icc a b, slNodeGradKernel u a b i m x * (hh_mem.toLp h_fn) x) =
        ∫ x in Icc a b, (Icc a T).indicator (slNodeGradKernel u a b i m) x := by
      refine integral_congr_ae ?_
      filter_upwards [hh_mem.coeFn_toLp] with x hx
      rw [hx]; dsimp [h_fn]; rw [indicator_apply, indicator_apply]; split_ifs <;> simp
    rw [hae, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc_right hT.2.le), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ slNodeGradKernel_of_le hx.2
  have hpos : 0 < slNodeWeightLeft u a b i m *
      ∫ x in Icc a T, slDirichletEigenfun u a b m x ^ 2 :=
    mul_pos (slNodeWeightLeft_pos hab hu_int hi him)
      (setIntegral_slDirichletEigenfun_sq_Icc_left_pos hab hu_int hi him)
  linarith

end NodeFDeriv

/-! ### 2. Concrete Zero-Potential Unit-Interval Witnesses -/

section Witnesses

private lemma slDirichletEigenfunDeriv_zero_unit_two_half :
    slDirichletEigenfunDeriv 0 0 1 2 (1 / 2) = -2 * Real.sqrt 2 * Real.pi := by
  have hsol := isCaratheodorySLSolOn_slDirichletEigenfun (q := (0 : ℝ → ℝ)) (a := 0) (b := 1)
    (m := 2) zero_lt_one (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hd₁ := hsol.hasDerivWithinAt_left hmem
  have hd_sin : HasDerivAt (fun x : ℝ ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * x))
      (Real.sqrt 2 * (Real.cos (2 * Real.pi * (1 / 2)) * (2 * Real.pi))) (1 / 2) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) (1 / 2) := by
      simpa using (hasDerivAt_id' (1 / 2 : ℝ)).const_mul (2 * Real.pi)
    exact hlin.sin.const_mul (Real.sqrt 2)
  have hd₂ : HasDerivWithinAt (slDirichletEigenfun 0 0 1 2)
      (-2 * Real.sqrt 2 * Real.pi) (Icc 0 1) (1 / 2) := by
    refine (hd_sin.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_).congr_deriv ?_
    · have hc := slDirichletEigenfun_const_eq (a := 0) (b := 1) (m := 2) zero_lt_one
        (by decide) 0 hx
      simpa [Pi.zero_def, sub_zero, div_one, Nat.cast_ofNat, mul_assoc] using hc
    · have hc := slDirichletEigenfun_const_eq (a := 0) (b := 1) (m := 2) zero_lt_one
        (by decide) 0 hmem
      simpa [Pi.zero_def, sub_zero, div_one, Nat.cast_ofNat, mul_assoc] using hc
    · rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]; ring
  exact (hd₁.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hmem)).symm.trans
    (hd₂.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hmem))

private lemma setIntegral_slDirichletEigenfun_zero_unit_two_left :
    ∫ v in Icc (0 : ℝ) (1 / 2), slDirichletEigenfun 0 0 1 2 v ^ 2 = 1 / 2 := by
  let F : ℝ → ℝ := fun t ↦ t - Real.sin (4 * Real.pi * t) / (4 * Real.pi)
  have hdF : ∀ t : ℝ, HasDerivAt F (2 * Real.sin (2 * Real.pi * t) ^ 2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi)
    refine ((hasDerivAt_id' t).sub (hlin.sin.div_const (4 * Real.pi))).congr_deriv ?_
    have hcos : Real.cos (4 * Real.pi * t) = 1 - 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
      rw [show (4 : ℝ) * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    rw [hcos]; field_simp [Real.pi_ne_zero]; ring
  have hcongr : ∫ v in Icc (0 : ℝ) (1 / 2), slDirichletEigenfun 0 0 1 2 v ^ 2 =
      ∫ v in (0 : ℝ)..(1 / 2), 2 * Real.sin (2 * Real.pi * v) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
    have hc := slDirichletEigenfun_const_eq (a := 0) (b := 1) (m := 2) zero_lt_one
      (by decide) 0 ⟨hv.1, hv.2.trans (by norm_num)⟩
    have hv_eq : slDirichletEigenfun 0 0 1 2 v = Real.sqrt 2 * Real.sin (2 * Real.pi * v) := by
      simpa [Pi.zero_def, sub_zero, div_one, Nat.cast_ofNat, mul_assoc] using hc
    rw [hv_eq, mul_pow, Real.sq_sqrt zero_le_two]
  have hiv : IntervalIntegrable (fun v : ℝ ↦ 2 * Real.sin (2 * Real.pi * v) ^ 2) volume 0 (1 / 2) :=
    (continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id')).pow 2)).intervalIntegrable 0 (1 / 2)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdF t) hiv]
  dsimp [F]
  rw [show (4 : ℝ) * Real.pi * (1 / 2) = ((2 : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]
  simp

/-- Explicit evaluation `slNodeWeightRight 0 0 1 1 2 = 1 / (16 * π ^ 2)` on `[0, 1]`. -/
theorem slNodeWeightRight_zero_unit :
    slNodeWeightRight 0 0 1 1 2 = 1 / (16 * Real.pi ^ 2) := by
  have hT : slDirichletNode 0 0 1 1 2 = 1 / 2 := by
    simpa using slDirichletNode_zero_unit (i := 1) (m := 2) le_rfl one_lt_two
  rw [slNodeWeightRight_eq_div, hT, setIntegral_slDirichletEigenfun_zero_unit_two_left,
    slDirichletEigenfunDeriv_zero_unit_two_half]
  have hsq : (-2 * Real.sqrt 2 * Real.pi) ^ 2 = 8 * Real.pi ^ 2 := by
    calc (-2 * Real.sqrt 2 * Real.pi) ^ 2
        = 4 * (Real.sqrt 2) ^ 2 * Real.pi ^ 2 := by ring
      _ = 8 * Real.pi ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
  rw [hsq]; ring

/-- Explicit evaluation `slNodeWeightLeft 0 0 1 1 2 = 1 / (16 * π ^ 2)` on `[0, 1]`. -/
theorem slNodeWeightLeft_zero_unit :
    slNodeWeightLeft 0 0 1 1 2 = 1 / (16 * Real.pi ^ 2) := by
  have hT : slDirichletNode 0 0 1 1 2 = 1 / 2 := by
    simpa using slDirichletNode_zero_unit (i := 1) (m := 2) le_rfl one_lt_two
  have hsum := setIntegral_slDirichletEigenfun_sq_left_add_right_eq_one (q := (0 : ℝ → ℝ))
    (a := 0) (b := 1) (i := 1) (m := 2) zero_lt_one
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) le_rfl one_lt_two
  rw [hT, setIntegral_slDirichletEigenfun_zero_unit_two_left] at hsum
  have hright : ∫ v in Icc (1 / 2 : ℝ) 1, slDirichletEigenfun 0 0 1 2 v ^ 2 = 1 / 2 := by linarith
  rw [slNodeWeightLeft_eq_div, hT, hright, slDirichletEigenfunDeriv_zero_unit_two_half]
  have hsq : (-2 * Real.sqrt 2 * Real.pi) ^ 2 = 8 * Real.pi ^ 2 := by
    calc (-2 * Real.sqrt 2 * Real.pi) ^ 2
        = 4 * (Real.sqrt 2) ^ 2 * Real.pi ^ 2 := by ring
      _ = 8 * Real.pi ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
  rw [hsq]; ring

/-- Sharpness witness: the step factor `slNodeStepH 0 0 1 1 2` is genuinely discontinuous on
`[0, 1]`, contrasting with `ContDiffOn ℝ 1 (slNodeGradKernel 0 0 1 1 2) (Icc 0 1)`. -/
theorem not_continuousOn_slNodeStepH_zero_unit :
    ¬ ContinuousOn (slNodeStepH 0 0 1 1 2) (Icc 0 1) := by
  intro hcont
  have hT : slDirichletNode 0 0 1 1 2 = 1 / 2 := by
    simpa using slDirichletNode_zero_unit (i := 1) (m := 2) le_rfl one_lt_two
  have hat : ContinuousAt (slNodeStepH 0 0 1 1 2) (1 / 2) :=
    hcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hpos : 0 < 1 / (16 * Real.pi ^ 2) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hat
    (1 / (16 * Real.pi ^ 2)) hpos
  let y : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
  have hy_dist : dist y (1 / 2) < δ := by
    rw [Real.dist_eq, show y - 1 / 2 = min (δ / 2) (1 / 4) by dsimp [y]; ring,
      abs_of_pos (lt_min (half_pos hδ_pos) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hy_gt : slDirichletNode 0 0 1 1 2 < y := by
    rw [hT]; dsimp [y]; linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hval := hδ hy_dist
  rw [Real.dist_eq, slNodeStepH_of_gt hy_gt, slNodeStepH_of_le (by rw [hT]),
    slNodeWeightRight_zero_unit, slNodeWeightLeft_zero_unit] at hval
  have habs : |-(1 / (16 * Real.pi ^ 2)) - 1 / (16 * Real.pi ^ 2)| =
      2 * (1 / (16 * Real.pi ^ 2)) := by
    rw [show -(1 / (16 * Real.pi ^ 2)) - 1 / (16 * Real.pi ^ 2) =
      -(2 * (1 / (16 * Real.pi ^ 2))) by ring, abs_neg, abs_of_pos (by positivity)]
  linarith

/-- Concrete `$L^2([0, 1])$` nondegeneracy witness `slNodeFDeriv 2 0 1 1 2 0 ≠ 0`. -/
theorem slNodeFDeriv_two_zero_unit_ne_zero :
    slNodeFDeriv 2 0 1 1 2 0 ≠ 0 :=
  slNodeFDeriv_ne_zero 2 zero_lt_one le_rfl one_lt_two 0

end Witnesses

end ODE
