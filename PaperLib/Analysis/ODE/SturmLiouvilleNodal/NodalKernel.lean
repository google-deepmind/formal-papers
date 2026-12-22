/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.Spectral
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
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Nodal Gradient Kernels and `Lp` Dual Infrastructure for Sturm–Liouville Nodes

Nodal gradient weights, piecewise-constant step factor, `C¹` nodal gradient kernel, and
`Lp`-dual / uniform-norm infrastructure supporting `C¹` Fréchet differentiability of Dirichlet
eigenvalues and interior nodal points on `Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p ≤ ∞`):

1. **Nodal gradient weights, step factor, and kernel (`ODE.slNodeWeightLeft`,
   `ODE.slNodeWeightRight`, `ODE.slNodeStepH`, `ODE.slNodeGradKernel`)**: piecewise evaluation
   identities, almost-everywhere congruence, additive potential-shift invariance, strict weight
   positivity, `C¹([a, b])` regularity across the nodal jump of `H_{i, m}` at `T_{i, m}`, `L^r`
   integrability for every `r : ℝ≥0∞`, and zero-mean balance identities.
2. **Public `Lp` inclusion and paired-dual helpers (`ODE.lpToL1CLM`,
   `ODE.l1PairedDual`, `ODE.pairedIntegralDual`, `ODE.continuousAt_pairedIntegralDual_one`,
   `ODE.supIcc`)**: canonical `Lp` → `L¹` embedding on `Icc a b`, `L¹` norm and set-integral
   identities, paired `StrongDual` functionals for `L^∞` kernels, and uniform-convergence transfer
   lemmas for `L¹` Fréchet differentiation.

## Main declarations

* `ODE.slNodeWeightLeft`, `ODE.slNodeWeightLeft_def`, `ODE.slNodeWeightLeft_eq_div`,
  `ODE.slNodeWeightRight`, `ODE.slNodeWeightRight_def`, `ODE.slNodeWeightRight_eq_div`,
  `ODE.slNodeStepH`, `ODE.slNodeStepH_def`, `ODE.slNodeStepH_apply`,
  `ODE.slNodeStepH_of_le`, `ODE.slNodeStepH_of_gt`,
  `ODE.slNodeGradKernel`, `ODE.slNodeGradKernel_def`, `ODE.slNodeGradKernel_apply`,
  `ODE.slNodeGradKernel_of_le`, `ODE.slNodeGradKernel_of_gt`, `ODE.slNodeGradKernel_node`,
  `ODE.slNodeGradKernel_left`, `ODE.slNodeGradKernel_right`,
  `ODE.slNodeWeightLeft_congr_ae`, `ODE.slNodeWeightRight_congr_ae`, `ODE.slNodeStepH_congr_ae`,
  `ODE.eqOn_slNodeGradKernel_of_ae_eq`,
  `ODE.slNodeWeightLeft_add_const`, `ODE.slNodeWeightRight_add_const`, `ODE.slNodeStepH_add_const`,
  `ODE.eqOn_slNodeGradKernel_add_const`,
  `ODE.slNodeWeightLeft_pos`, `ODE.slNodeWeightRight_pos`,
  `ODE.continuousOn_slNodeGradKernel`, `ODE.hasDerivWithinAt_slNodeGradKernel`,
  `ODE.contDiffOn_one_slNodeGradKernel`, `ODE.memLp_slNodeGradKernel`,
  `ODE.setIntegral_slNodeWeightLeft_mul_sq_eq_right`, `ODE.setIntegral_slNodeGradKernel_eq_zero`,
  `ODE.intervalIntegral_slNodeGradKernel_eq_zero`.
* `ODE.lpIntegrableOn`, `ODE.l1_norm_eq_setIntegral`, `ODE.setIntegral_abs_sub_eq_norm`,
  `ODE.integrableOn_continuousOn_mul_l1`, `ODE.abs_setIntegral_sub_mul_l1_le`,
  `ODE.supIcc`, `ODE.le_supIcc`, `ODE.supIcc_nonneg`, `ODE.tendsto_supIcc_sub_zero`,
  `ODE.hasFDerivAt_of_eventually_le_mul_norm`,
  `ODE.lpToL1CLM`, `ODE.coeFn_lpToL1CLM`,
  `ODE.pairedIntegralDual`, `ODE.pairedIntegralDual_apply`,
  `ODE.continuousAt_pairedIntegralDual_one`, `ODE.tendstoUniformlyOn_sq_of_tendstoUniformlyOn`,
  `ODE.tendsto_setIntegral_of_tendstoUniformlyOn`,
  `ODE.memLp_top_slEigenfun_sq_uncond`, `ODE.memLp_top_slNodeGradKernel_uncond`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace ODE

/-! ### 1. Nodal Gradient Weights, Step Factor, and Kernel -/

section NodalKernel

/-- Left nodal gradient weight
`a_{i, m}(q; a, b) = ∫ v in Icc T_{i, m} b, (φ_m(v) / φ_m'(T_{i, m})) ^ 2`. -/
@[expose] noncomputable def slNodeWeightLeft (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) : ℝ :=
  ∫ v in Icc (slDirichletNode q a b i m) b,
    (slDirichletEigenfun q a b m v /
      slDirichletEigenfunDeriv q a b m (slDirichletNode q a b i m)) ^ 2

/-- Definitional unfolding of `ODE.slNodeWeightLeft`. -/
theorem slNodeWeightLeft_def (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slNodeWeightLeft q a b i m = ∫ v in Icc (slDirichletNode q a b i m) b,
      (slDirichletEigenfun q a b m v /
        slDirichletEigenfunDeriv q a b m (slDirichletNode q a b i m)) ^ 2 := rfl

/-- Quotient representation of `ODE.slNodeWeightLeft` pulling out `φ_m'(T_{i, m}) ^ 2`. -/
theorem slNodeWeightLeft_eq_div (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slNodeWeightLeft q a b i m =
      (∫ v in Icc (slDirichletNode q a b i m) b, slDirichletEigenfun q a b m v ^ 2) /
        slDirichletEigenfunDeriv q a b m (slDirichletNode q a b i m) ^ 2 := by
  simp_rw [slNodeWeightLeft_def, div_pow, integral_div]

/-- Right nodal gradient weight
`b_{i, m}(q; a, b) = ∫ v in Icc a T_{i, m}, (φ_m(v) / φ_m'(T_{i, m})) ^ 2`. -/
@[expose] noncomputable def slNodeWeightRight (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) : ℝ :=
  ∫ v in Icc a (slDirichletNode q a b i m),
    (slDirichletEigenfun q a b m v /
      slDirichletEigenfunDeriv q a b m (slDirichletNode q a b i m)) ^ 2

/-- Definitional unfolding of `ODE.slNodeWeightRight`. -/
theorem slNodeWeightRight_def (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slNodeWeightRight q a b i m = ∫ v in Icc a (slDirichletNode q a b i m),
      (slDirichletEigenfun q a b m v /
        slDirichletEigenfunDeriv q a b m (slDirichletNode q a b i m)) ^ 2 := rfl

/-- Quotient representation of `ODE.slNodeWeightRight` pulling out `φ_m'(T_{i, m}) ^ 2`. -/
theorem slNodeWeightRight_eq_div (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slNodeWeightRight q a b i m =
      (∫ v in Icc a (slDirichletNode q a b i m), slDirichletEigenfun q a b m v ^ 2) /
        slDirichletEigenfunDeriv q a b m (slDirichletNode q a b i m) ^ 2 := by
  simp_rw [slNodeWeightRight_def, div_pow, integral_div]

/-- Piecewise constant nodal step factor `H_{i, m}(x; q)` equal to `slNodeWeightLeft` for
`x ≤ T_{i, m}` and `-slNodeWeightRight` for `T_{i, m} < x`. -/
@[expose] noncomputable def slNodeStepH (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) (x : ℝ) : ℝ :=
  if x ≤ slDirichletNode q a b i m then slNodeWeightLeft q a b i m
  else -slNodeWeightRight q a b i m

/-- Function-level definitional unfolding of `ODE.slNodeStepH`. -/
theorem slNodeStepH_def (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slNodeStepH q a b i m = fun x ↦
      if x ≤ slDirichletNode q a b i m then slNodeWeightLeft q a b i m
      else -slNodeWeightRight q a b i m := rfl

/-- Pointwise evaluation formula for `ODE.slNodeStepH`. -/
theorem slNodeStepH_apply (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) (x : ℝ) :
    slNodeStepH q a b i m x =
      if x ≤ slDirichletNode q a b i m then slNodeWeightLeft q a b i m
      else -slNodeWeightRight q a b i m := rfl

@[simp, grind =]
theorem slNodeStepH_of_le {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hx : x ≤ slDirichletNode q a b i m) :
    slNodeStepH q a b i m x = slNodeWeightLeft q a b i m := by simp [slNodeStepH_apply, hx]

@[simp, grind =]
theorem slNodeStepH_of_gt {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hx : slDirichletNode q a b i m < x) :
    slNodeStepH q a b i m x = -slNodeWeightRight q a b i m := by
  simp [slNodeStepH_apply, hx.not_ge]

/-- Nodal Fréchet gradient kernel `K_{i, m}(x; q) = H_{i, m}(x; q) * φ_m(x; q) ^ 2`. -/
@[expose] noncomputable def slNodeGradKernel (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) (x : ℝ) : ℝ :=
  slNodeStepH q a b i m x * slDirichletEigenfun q a b m x ^ 2

/-- Function-level definitional unfolding of `ODE.slNodeGradKernel`. -/
theorem slNodeGradKernel_def (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slNodeGradKernel q a b i m =
      fun x ↦ slNodeStepH q a b i m x * slDirichletEigenfun q a b m x ^ 2 := rfl

/-- Pointwise evaluation formula for `ODE.slNodeGradKernel`. -/
theorem slNodeGradKernel_apply (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) (x : ℝ) :
    slNodeGradKernel q a b i m x =
      slNodeStepH q a b i m x * slDirichletEigenfun q a b m x ^ 2 := rfl

/-- Left branch evaluation `K_{i, m}(x; q) = a_{i, m}(q) * φ_m(x; q) ^ 2` for `x ≤ T_{i, m}`. -/
theorem slNodeGradKernel_of_le {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hx : x ≤ slDirichletNode q a b i m) :
    slNodeGradKernel q a b i m x = slNodeWeightLeft q a b i m * slDirichletEigenfun q a b m x ^ 2 :=
  by rw [slNodeGradKernel_apply, slNodeStepH_of_le hx]

/-- Right branch evaluation `K_{i, m}(x; q) = -b_{i, m}(q) * φ_m(x; q) ^ 2` for `T_{i, m} < x`. -/
theorem slNodeGradKernel_of_gt {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hx : slDirichletNode q a b i m < x) :
    slNodeGradKernel q a b i m x =
      -slNodeWeightRight q a b i m * slDirichletEigenfun q a b m x ^ 2 := by
  rw [slNodeGradKernel_apply, slNodeStepH_of_gt hx]

@[simp, grind =]
theorem slNodeGradKernel_left (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    slNodeGradKernel q a b i m a = 0 := by simp [slNodeGradKernel_apply]

/-- Right-endpoint vanishing `K_{i, m}(b; q) = 0` (`1 ≤ m`). -/
theorem slNodeGradKernel_right {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m) :
    slNodeGradKernel q a b i m b = 0 := by
  rw [slNodeGradKernel_apply, slDirichletEigenfun_right hab hq hm, zero_pow two_ne_zero, mul_zero]

/-- Interior nodal vanishing `K_{i, m}(T_{i, m}; q) = 0` (`1 ≤ i < m`). -/
theorem slNodeGradKernel_node {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    slNodeGradKernel q a b i m (slDirichletNode q a b i m) = 0 := by
  rw [slNodeGradKernel_apply, slDirichletEigenfun_slDirichletNode hab hq hi him,
    zero_pow two_ne_zero, mul_zero]

private lemma slDirichletNode_mem_Icc_of_le {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ} (hab : a ≤ b) :
    slDirichletNode q a b i m ∈ Icc a b := by
  classical
  rw [slDirichletNode_def]; split_ifs with h
  · exact Ioo_subset_Icc_self
      (existsUnique_mem_Ioo_slDirichletNode h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1.1
  · exact left_mem_Icc.mpr hab

/-- Almost-everywhere congruence of `ODE.slNodeWeightLeft` on `Icc a b`. -/
theorem slNodeWeightLeft_congr_ae {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    slNodeWeightLeft q₁ a b i m = slNodeWeightLeft q₂ a b i m := by
  have hT := slDirichletNode_mem_Icc_of_le (q := q₂) (i := i) (m := m) hab
  rw [slNodeWeightLeft_eq_div, slNodeWeightLeft_eq_div, slDirichletNode_congr_ae heq,
    eqOn_slDirichletEigenfunDeriv_of_ae_eq hab hq₁ heq hT]
  exact congrArg (· / _) (setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by
    rw [eqOn_slDirichletEigenfun_of_ae_eq hab hq₁ heq ⟨hT.1.trans hv.1, hv.2⟩])

/-- Almost-everywhere congruence of `ODE.slNodeWeightRight` on `Icc a b`. -/
theorem slNodeWeightRight_congr_ae {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    slNodeWeightRight q₁ a b i m = slNodeWeightRight q₂ a b i m := by
  have hT := slDirichletNode_mem_Icc_of_le (q := q₂) (i := i) (m := m) hab
  rw [slNodeWeightRight_eq_div, slNodeWeightRight_eq_div, slDirichletNode_congr_ae heq,
    eqOn_slDirichletEigenfunDeriv_of_ae_eq hab hq₁ heq hT]
  exact congrArg (· / _) (setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by
    rw [eqOn_slDirichletEigenfun_of_ae_eq hab hq₁ heq ⟨hv.1, hv.2.trans hT.2⟩])

/-- Almost-everywhere congruence of `ODE.slNodeStepH` under `q₁ =ᵐ q₂` on `Icc a b`. -/
theorem slNodeStepH_congr_ae {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    slNodeStepH q₁ a b i m = slNodeStepH q₂ a b i m := by
  ext x; rw [slNodeStepH_apply, slNodeStepH_apply, slDirichletNode_congr_ae heq,
    slNodeWeightLeft_congr_ae hab hq₁ heq, slNodeWeightRight_congr_ae hab hq₁ heq]

/-- Almost-everywhere congruence of `ODE.slNodeGradKernel` on `Icc a b`. -/
theorem eqOn_slNodeGradKernel_of_ae_eq {q₁ q₂ : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a ≤ b) (hq₁ : IntegrableOn q₁ (Icc a b))
    (heq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    EqOn (slNodeGradKernel q₁ a b i m) (slNodeGradKernel q₂ a b i m) (Icc a b) := fun x hx ↦ by
  rw [slNodeGradKernel_apply, slNodeGradKernel_apply, slNodeStepH_congr_ae hab hq₁ heq,
    eqOn_slDirichletEigenfun_of_ae_eq hab hq₁ heq hx]

/-- Additive potential-shift invariance of `ODE.slNodeWeightLeft`. -/
theorem slNodeWeightLeft_add_const {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (c : ℝ) :
    slNodeWeightLeft (fun x ↦ q x + c) a b i m = slNodeWeightLeft q a b i m := by
  have hT := Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab hq hi him)
  rw [slNodeWeightLeft_eq_div, slNodeWeightLeft_eq_div, slDirichletNode_add_const hab hq hi him c,
    eqOn_slDirichletEigenfunDeriv_add_const hab hq (by omega) c hT]
  exact congrArg (· / _) (setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by
    rw [eqOn_slDirichletEigenfun_add_const hab hq (by omega) c ⟨hT.1.trans hv.1, hv.2⟩])

/-- Additive potential-shift invariance of `ODE.slNodeWeightRight`. -/
theorem slNodeWeightRight_add_const {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (c : ℝ) :
    slNodeWeightRight (fun x ↦ q x + c) a b i m = slNodeWeightRight q a b i m := by
  have hT := Ioo_subset_Icc_self (slDirichletNode_mem_Ioo hab hq hi him)
  rw [slNodeWeightRight_eq_div, slNodeWeightRight_eq_div, slDirichletNode_add_const hab hq hi him c,
    eqOn_slDirichletEigenfunDeriv_add_const hab hq (by omega) c hT]
  exact congrArg (· / _) (setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by
    rw [eqOn_slDirichletEigenfun_add_const hab hq (by omega) c ⟨hv.1, hv.2.trans hT.2⟩])

/-- Additive potential-shift invariance of `ODE.slNodeStepH`. -/
theorem slNodeStepH_add_const {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (c : ℝ) :
    slNodeStepH (fun x ↦ q x + c) a b i m = slNodeStepH q a b i m := by
  ext x; rw [slNodeStepH_apply, slNodeStepH_apply, slDirichletNode_add_const hab hq hi him c,
    slNodeWeightLeft_add_const hab hq hi him c, slNodeWeightRight_add_const hab hq hi him c]

/-- Additive potential-shift invariance of `ODE.slNodeGradKernel` on `Icc a b`. -/
theorem eqOn_slNodeGradKernel_add_const {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (c : ℝ) :
    EqOn (slNodeGradKernel (fun x ↦ q x + c) a b i m)
      (slNodeGradKernel q a b i m) (Icc a b) := fun x hx ↦ by
  rw [slNodeGradKernel_apply, slNodeGradKernel_apply, slNodeStepH_add_const hab hq hi him c,
    eqOn_slDirichletEigenfun_add_const hab hq (by omega) c hx]

/-- Strict positivity `0 < slNodeWeightLeft q a b i m` (`a < b`, `q ∈ L¹([a, b])`, `1 ≤ i < m`). -/
theorem slNodeWeightLeft_pos {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    0 < slNodeWeightLeft q a b i m := by
  rw [slNodeWeightLeft_eq_div]
  exact div_pos (setIntegral_slDirichletEigenfun_sq_Icc_right_pos hab hq hi him)
    (sq_pos_of_ne_zero (slDirichletEigenfunDeriv_slDirichletNode_ne_zero hab hq hi him))

/-- Strict positivity `0 < slNodeWeightRight q a b i m` (`a < b`, `q ∈ L¹([a, b])`, `1 ≤ i < m`). -/
theorem slNodeWeightRight_pos {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    0 < slNodeWeightRight q a b i m := by
  rw [slNodeWeightRight_eq_div]
  exact div_pos (setIntegral_slDirichletEigenfun_sq_Icc_left_pos hab hq hi him)
    (sq_pos_of_ne_zero (slDirichletEigenfunDeriv_slDirichletNode_ne_zero hab hq hi him))

/-- Right-branch congruence of `ODE.slNodeGradKernel` on `Icc T_{i, m} b`. -/
theorem eqOn_slNodeGradKernel_Icc_right {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    EqOn (slNodeGradKernel q a b i m)
      (fun x ↦ -slNodeWeightRight q a b i m * slDirichletEigenfun q a b m x ^ 2)
      (Icc (slDirichletNode q a b i m) b) := fun x hx ↦ by
  rcases hx.1.eq_or_lt with rfl | hgt
  · simp [slNodeGradKernel_node hab hq hi him, slDirichletEigenfun_slDirichletNode hab hq hi him]
  · exact slNodeGradKernel_of_gt hgt

/-- Continuity of `ODE.slNodeGradKernel` on `Icc a b`. -/
theorem continuousOn_slNodeGradKernel {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    ContinuousOn (slNodeGradKernel q a b i m) (Icc a b) := by
  have hT := slDirichletNode_mem_Ioo hab hq hi him
  have hφ := continuousOn_slDirichletEigenfun (m := m) hab hq
  rw [← Icc_union_Icc_eq_Icc hT.1.le hT.2.le, continuousOn_union_iff_of_isClosed isClosed_Icc
    isClosed_Icc]
  exact ⟨((continuousOn_const (c := slNodeWeightLeft q a b i m)).mul
      ((hφ.mono (Icc_subset_Icc_right hT.2.le)).pow 2)).congr
      (fun x hx ↦ slNodeGradKernel_of_le hx.2),
    ((continuousOn_const (c := -slNodeWeightRight q a b i m)).mul
      ((hφ.mono (Icc_subset_Icc_left hT.1.le)).pow 2)).congr
      (eqOn_slNodeGradKernel_Icc_right hab hq hi him)⟩

/-- Everywhere directional differentiability of `ODE.slNodeGradKernel` within `Icc a b`, matching
smoothly across the jump of `H_{i, m}` at `T_{i, m}` because `φ_m(T_{i, m}) = 0`. -/
theorem hasDerivWithinAt_slNodeGradKernel {q : ℝ → ℝ} {a b x : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (slNodeGradKernel q a b i m)
      (2 * slNodeStepH q a b i m x * slDirichletEigenfun q a b m x *
        slDirichletEigenfunDeriv q a b m x) (Icc a b) x := by
  let T := slDirichletNode q a b i m
  have hT : T ∈ Ioo a b := slDirichletNode_mem_Ioo hab hq hi him
  have hsol := isCaratheodorySLSolOn_slDirichletEigenfun (m := m) hab hq
  have hsq : ∀ y ∈ Icc a b, HasDerivWithinAt (fun z ↦ slDirichletEigenfun q a b m z ^ 2)
      (2 * slDirichletEigenfun q a b m y * slDirichletEigenfunDeriv q a b m y) (Icc a b) y :=
    fun y hy ↦ (((hsol.hasDerivWithinAt_left hy).mul
      (hsol.hasDerivWithinAt_left hy)).congr_deriv (by ring)).congr
      (fun z _ ↦ sq (slDirichletEigenfun q a b m z)) (sq (slDirichletEigenfun q a b m y))
  rcases lt_trichotomy x T with hlt | rfl | hgt
  · refine (((hsq x hx).const_mul (slNodeWeightLeft q a b i m)).congr_of_eventuallyEq ?_
      (slNodeGradKernel_of_le hlt.le)).congr_deriv (by rw [slNodeStepH_of_le hlt.le]; ring)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy
    exact slNodeGradKernel_of_le (mem_Iio.mp hy).le
  · have hφT := slDirichletEigenfun_slDirichletNode hab hq hi him
    have hT_ab : T ∈ Icc a b := Ioo_subset_Icc_self hT
    have hd_l : HasDerivWithinAt (slNodeGradKernel q a b i m) 0 (Icc a T) T :=
      ((((hsq T hT_ab).mono (Icc_subset_Icc_right hT.2.le)).const_mul
        (slNodeWeightLeft q a b i m)).congr (fun y hy ↦ slNodeGradKernel_of_le hy.2)
        (slNodeGradKernel_of_le le_rfl)).congr_deriv (by simp [T, hφT])
    have hd_r : HasDerivWithinAt (slNodeGradKernel q a b i m) 0 (Icc T b) T :=
      ((((hsq T hT_ab).mono (Icc_subset_Icc_left hT.1.le)).const_mul
        (-slNodeWeightRight q a b i m)).congr (eqOn_slNodeGradKernel_Icc_right hab hq hi him)
        (eqOn_slNodeGradKernel_Icc_right hab hq hi him (left_mem_Icc.mpr hT.2.le))).congr_deriv
        (by simp [T, hφT])
    have h_union : HasDerivWithinAt (slNodeGradKernel q a b i m)
        (2 * slNodeStepH q a b i m T * slDirichletEigenfun q a b m T *
          slDirichletEigenfunDeriv q a b m T) (Icc a T ∪ Icc T b) T :=
      (hd_l.union hd_r).congr_deriv (by
        dsimp only [T]; rw [hφT, mul_zero, zero_mul])
    exact (Icc_union_Icc_eq_Icc hT.1.le hT.2.le) ▸ h_union
  · refine (((hsq x hx).const_mul (-slNodeWeightRight q a b i m)).congr_of_eventuallyEq ?_
      (slNodeGradKernel_of_gt hgt)).congr_deriv (by rw [slNodeStepH_of_gt hgt]; ring)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with y hy
    exact slNodeGradKernel_of_gt (mem_Ioi.mp hy)

/-- **`C¹([a, b])` regularity of `ODE.slNodeGradKernel`** across the jump of `H_{i, m}` at
`T_{i, m}`. -/
theorem contDiffOn_one_slNodeGradKernel {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    ContDiffOn ℝ 1 (slNodeGradKernel q a b i m) (Icc a b) := by
  have hs := uniqueDiffOn_Icc hab
  let K' : ℝ → ℝ := fun x ↦ 2 * slNodeStepH q a b i m x * slDirichletEigenfun q a b m x *
    slDirichletEigenfunDeriv q a b m x
  have hT := slDirichletNode_mem_Ioo hab hq hi him
  have hφ := continuousOn_slDirichletEigenfun (m := m) hab hq
  have hφ' := continuousOn_slDirichletEigenfunDeriv (m := m) hab hq
  have hK' : ContinuousOn K' (Icc a b) := by
    rw [← Icc_union_Icc_eq_Icc hT.1.le hT.2.le,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨(((continuousOn_const (c := 2 * slNodeWeightLeft q a b i m)).mul
        (hφ.mono (Icc_subset_Icc_right hT.2.le))).mul
        (hφ'.mono (Icc_subset_Icc_right hT.2.le))).congr fun x hx ↦ ?_,
      (((continuousOn_const (c := 2 * (-slNodeWeightRight q a b i m))).mul
        (hφ.mono (Icc_subset_Icc_left hT.1.le))).mul
        (hφ'.mono (Icc_subset_Icc_left hT.1.le))).congr fun x hx ↦ ?_⟩
    · dsimp only [K']; rw [slNodeStepH_of_le hx.2]; rfl
    · dsimp only [K']; rcases hx.1.eq_or_lt with rfl | hgt
      · simp [slDirichletEigenfun_slDirichletNode hab hq hi him]
      · rw [slNodeStepH_of_gt hgt]; rfl
  exact (contDiffOn_one_iff_derivWithin hs).mpr
    ⟨fun x hx ↦ (hasDerivWithinAt_slNodeGradKernel hab hq hi him hx).differentiableWithinAt,
      hK'.congr fun x hx ↦ (hasDerivWithinAt_slNodeGradKernel hab hq hi him hx).derivWithin
        (hs x hx)⟩

private lemma memLp_top_restrict_Icc_of_lt {a b : ℝ} {f : ℝ → ℝ}
    (h : a < b → MemLp f ⊤ (volume.restrict (Icc a b))) :
    MemLp f ⊤ (volume.restrict (Icc a b)) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact h hab
  · have hzero : volume.restrict (Icc a a) = 0 := by simp
    rw [hzero]; exact memLp_top_of_bound (aestronglyMeasurable_zero_measure _) 0 (by simp)
  · have hzero : volume.restrict (Icc a b) = 0 := by simp [Icc_eq_empty hba.not_ge]
    rw [hzero]; exact memLp_top_of_bound (aestronglyMeasurable_zero_measure _) 0 (by simp)

/-- Unconditional `L^∞(Icc a b)` membership of `φ_m(·; q)^2` whenever `q ∈ L¹([a, b])`. -/
theorem memLp_top_slEigenfun_sq_uncond {q : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hq : IntegrableOn q (Icc a b)) :
    MemLp (fun x ↦ slDirichletEigenfun q a b m x ^ 2) ⊤ (volume.restrict (Icc a b)) :=
  memLp_top_restrict_Icc_of_lt fun hab ↦ by
    have hcont := (continuousOn_slDirichletEigenfun (m := m) hab hq).pow 2
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact memLp_top_of_bound (hcont.aestronglyMeasurable measurableSet_Icc) M
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hM x hx)

/-- Unconditional `L^∞(Icc a b)` membership of `slNodeGradKernel q a b i m` whenever
`q ∈ L¹([a, b])`. -/
theorem memLp_top_slNodeGradKernel_uncond {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hq : IntegrableOn q (Icc a b)) :
    MemLp (slNodeGradKernel q a b i m) ⊤ (volume.restrict (Icc a b)) :=
  memLp_top_restrict_Icc_of_lt fun hab ↦ by
    have hH : Measurable (slNodeStepH q a b i m) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hcont := (continuousOn_slDirichletEigenfun (m := m) hab hq).pow 2
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    let B : ℝ := max |slNodeWeightLeft q a b i m| |slNodeWeightRight q a b i m|
    refine memLp_top_of_bound (hH.aestronglyMeasurable.mul
      (hcont.aestronglyMeasurable measurableSet_Icc)) (B * max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [slNodeGradKernel_apply, Real.norm_eq_abs, abs_mul]
    have hH_le : |slNodeStepH q a b i m x| ≤ B := by
      rw [slNodeStepH_apply]; split_ifs
      · exact le_max_left _ _
      · rw [abs_neg]; exact le_max_right _ _
    exact mul_le_mul hH_le ((Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left M 0))
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))

/-- Membership `MemLp (slNodeGradKernel q a b i m) r (volume.restrict (Icc a b))` for every
exponent `r : ℝ≥0∞` whenever `q ∈ L¹([a, b])`. -/
theorem memLp_slNodeGradKernel {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hq : IntegrableOn q (Icc a b)) (r : ℝ≥0∞) :
    MemLp (slNodeGradKernel q a b i m) r (volume.restrict (Icc a b)) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact (memLp_top_slNodeGradKernel_uncond hq).mono_exponent le_top

/-- **Nodal weight balance identity**:
`∫ v in Icc a T_{i, m}, a_{i, m} * φ_m(v)^2 = ∫ v in Icc T_{i, m} b, b_{i, m} * φ_m(v)^2`. -/
theorem setIntegral_slNodeWeightLeft_mul_sq_eq_right (q : ℝ → ℝ) (a b : ℝ) (i m : ℕ) :
    ∫ v in Icc a (slDirichletNode q a b i m),
      slNodeWeightLeft q a b i m * slDirichletEigenfun q a b m v ^ 2 =
    ∫ v in Icc (slDirichletNode q a b i m) b,
      slNodeWeightRight q a b i m * slDirichletEigenfun q a b m v ^ 2 := by
  rw [integral_const_mul, integral_const_mul, slNodeWeightLeft_eq_div, slNodeWeightRight_eq_div]
  ring

/-- **Zero-mean identity for `ODE.slNodeGradKernel`** on `Icc a b`. -/
theorem setIntegral_slNodeGradKernel_eq_zero {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    ∫ v in Icc a b, slNodeGradKernel q a b i m v = 0 := by
  let T := slDirichletNode q a b i m
  have hat : a ≤ T := (lt_slDirichletNode hab hq hi him).le
  have htb : T ≤ b := (slDirichletNode_lt hab hq hi him).le
  have hK : IntegrableOn (slNodeGradKernel q a b i m) (Icc a b) volume :=
    (continuousOn_slNodeGradKernel hab hq hi him).integrableOn_Icc
  have hiv₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
    (hK.mono_set (Icc_subset_Icc_right htb))
  have hiv₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le htb).mpr
    (hK.mono_set (Icc_subset_Icc_left hat))
  have hr : (∫ v in Icc T b, slNodeGradKernel q a b i m v) =
      -∫ v in Icc T b, slNodeWeightRight q a b i m * slDirichletEigenfun q a b m v ^ 2 := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by
      simpa only [neg_mul] using eqOn_slNodeGradKernel_Icc_right hab hq hi him hv
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    ← intervalIntegral.integral_add_adjacent_intervals hiv₁ hiv₂,
    intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le htb,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc (fun v hv ↦ slNodeGradKernel_of_le hv.2), hr,
    setIntegral_slNodeWeightLeft_mul_sq_eq_right, add_neg_cancel]

/-- Interval-integral zero-mean identity `∫ v in a..b, slNodeGradKernel q a b i m v = 0`. -/
theorem intervalIntegral_slNodeGradKernel_eq_zero {q : ℝ → ℝ} {a b : ℝ} {i m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hi : 1 ≤ i) (him : i < m) :
    ∫ v in a..b, slNodeGradKernel q a b i m v = 0 := by
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_slNodeGradKernel_eq_zero hab hq hi him]

end NodalKernel

/-! ### 2. `Lp` Inclusion, Uniform-Norm, and Paired Integral Dual Infrastructure -/

section LpDualHelpers

private lemma memLp_one_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (u : Lp ℝ p (volume.restrict (Icc a b))) : MemLp u 1 (volume.restrict (Icc a b)) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact (Lp.memLp u).mono_exponent Fact.out

/-- Any element of `Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p`) is `IntegrableOn` `Icc a b`. -/
theorem lpIntegrableOn {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (u : Lp ℝ p (volume.restrict (Icc a b))) : IntegrableOn u (Icc a b) :=
  memLp_one_iff_integrable.mp (memLp_one_of_lp u)

/-- Norm identity `‖h‖ = ∫ x in Icc a b, |h x|` for `h ∈ Lp ℝ 1 (volume.restrict (Icc a b))`. -/
theorem l1_norm_eq_setIntegral {a b : ℝ}
    (h : Lp ℝ 1 (volume.restrict (Icc a b))) : ‖h‖ = ∫ x in Icc a b, |h x| := by
  simpa only [Real.norm_eq_abs] using L1.norm_eq_integral_norm h

/-- Distance identity `∫ x in Icc a b, |u x - v x| = ‖u - v‖` on `L¹(Icc a b)`. -/
theorem setIntegral_abs_sub_eq_norm {a b : ℝ}
    (u v : Lp ℝ 1 (volume.restrict (Icc a b))) :
    (∫ x in Icc a b, |u x - v x|) = ‖u - v‖ := by
  rw [l1_norm_eq_setIntegral]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v] with x hx; simp only [Pi.sub_apply] at hx; rw [hx]

/-- Product of a continuous function on `Icc c d ⊆ Icc a b` with an `L¹` function is integrable on
`Icc c d`. -/
theorem integrableOn_continuousOn_mul_l1 {a b c d : ℝ} {f : ℝ → ℝ}
    (hsub : Icc c d ⊆ Icc a b) (hf : ContinuousOn f (Icc c d))
    (h : Lp ℝ 1 (volume.restrict (Icc a b))) : IntegrableOn (fun t ↦ f t * h t) (Icc c d) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ((lpIntegrableOn h).mono_set hsub).bdd_mul (hf.aestronglyMeasurable measurableSet_Icc)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hC t ht)

/-- Set-integral pairing bound `|∫ t in Icc c d, f t * h t| ≤ C * ‖h‖` on `L¹(Icc a b)`. -/
theorem abs_setIntegral_sub_mul_l1_le {a b c d C : ℝ} {f : ℝ → ℝ}
    (hsub : Icc c d ⊆ Icc a b) (hf : ContinuousOn f (Icc c d)) (hC : 0 ≤ C)
    (hbnd : ∀ t ∈ Icc c d, |f t| ≤ C) (h : Lp ℝ 1 (volume.restrict (Icc a b))) :
    |∫ t in Icc c d, f t * h t| ≤ C * ‖h‖ := by
  calc |∫ t in Icc c d, f t * h t|
      ≤ ∫ t in Icc c d, |f t * h t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Icc c d, C * |h t| := by
        refine integral_mono_ae (integrableOn_continuousOn_mul_l1 hsub hf h).norm
          (((lpIntegrableOn h).mono_set hsub).norm.const_mul C) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbnd t ht) (abs_nonneg _)
    _ ≤ ∫ t in Icc a b, C * |h t| :=
        setIntegral_mono_set ((lpIntegrableOn h).norm.const_mul C)
          (Eventually.of_forall fun t ↦ mul_nonneg hC (abs_nonneg _))
          (Eventually.of_forall fun t ht ↦ hsub ht)
    _ = C * ‖h‖ := by rw [integral_const_mul, l1_norm_eq_setIntegral]

/-- Supremum of `|g x|` over `x ∈ Icc a b`. -/
@[expose] noncomputable def supIcc (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Icc a b)

/-- Definitional unfolding of `ODE.supIcc`. -/
theorem supIcc_def (a b : ℝ) (g : ℝ → ℝ) :
    supIcc a b g = sSup ((fun x ↦ |g x|) '' Icc a b) := rfl

/-- Pointwise bound `|g x| ≤ supIcc a b g` for continuous functions on `Icc a b`. -/
theorem le_supIcc {a b x : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) : |g x| ≤ supIcc a b g :=
  le_csSup (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hg)).bddAbove
    (mem_image_of_mem _ hx)

/-- Nonnegativity `0 ≤ supIcc a b g` whenever `a ≤ b`. -/
theorem supIcc_nonneg {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) : 0 ≤ supIcc a b g := by
  by_cases hbdd : BddAbove ((fun x ↦ |g x|) '' Icc a b)
  · exact le_trans (abs_nonneg (g a)) (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.mpr hab)))
  · simp [supIcc, csSup_of_not_bddAbove hbdd]

/-- Uniform convergence on `Icc a b` implies `supIcc a b (F v - f) → 0`. -/
theorem tendsto_supIcc_sub_zero {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a ≤ b)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hF : TendstoUniformlyOn F f l (Icc a b)) :
    Tendsto (fun v ↦ supIcc a b (fun x ↦ F v x - f x)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF) (ε / 2) (half_pos hε)] with v hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supIcc_nonneg hab _)]
  exact (csSup_le ((nonempty_Icc.mpr hab).image _) (by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [Real.dist_eq, abs_sub_comm] using (hv x hx).le)).trans_lt (half_lt_self hε)

/-- Helper converting an eventual linear error bound `|f (u + h) - f u - f' h| ≤ c h * ‖h‖` with
`c h → 0` into `HasFDerivAt f f' u`. -/
theorem hasFDerivAt_of_eventually_le_mul_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : StrongDual ℝ E} {u : E} {c : E → ℝ}
    (hc : Tendsto c (𝓝 0) (𝓝 0))
    (hle : ∀ᶠ h in 𝓝 0, |f (u + h) - f u - f' h| ≤ c h * ‖h‖) : HasFDerivAt f f' u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [hle, hc.eventually (gt_mem_nhds hε)] with h hh hc_lt
  rw [Real.norm_eq_abs]; exact hh.trans (mul_le_mul_of_nonneg_right hc_lt.le (norm_nonneg h))

private noncomputable def lpToL1LM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) :
    Lp ℝ p (volume.restrict (Icc a b)) →ₗ[ℝ] Lp ℝ 1 (volume.restrict (Icc a b)) where
  toFun u := (memLp_one_of_lp u).toLp u
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_one_of_lp (u + v)).coeFn_toLp, (memLp_one_of_lp u).coeFn_toLp,
      (memLp_one_of_lp v).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((memLp_one_of_lp u).toLp u) ((memLp_one_of_lp v).toLp v)]
      with x hx₁ hx₂ hx₃ hx₄ hx₅
    simp only [Pi.add_apply] at hx₄ hx₅ ⊢; rw [hx₁, hx₄, hx₅, hx₂, hx₃]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_one_of_lp (c • u)).coeFn_toLp, (memLp_one_of_lp u).coeFn_toLp,
      Lp.coeFn_smul c u, Lp.coeFn_smul c ((memLp_one_of_lp u).toLp u)] with x hx₁ hx₂ hx₃ hx₄
    simp only [RingHom.id_apply, Pi.smul_apply] at hx₃ hx₄ ⊢; rw [hx₁, hx₃, hx₄, hx₂]

/-- Continuous linear inclusion `Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] L¹(Icc a b)` (`1 ≤ p`). -/
noncomputable def lpToL1CLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) :
    Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ 1 (volume.restrict (Icc a b)) := by
  let μ := volume.restrict (Icc a b)
  have hμ_ne : μ Set.univ ≠ ⊤ := by simp [μ]
  refine LinearMap.mkContinuous (lpToL1LM p a b)
    ((μ Set.univ).toReal ^ ((1 : ℝ) - 1 / p.toReal)) fun u ↦ ?_
  have henorm : ‖lpToL1LM p a b u‖ₑ ≤
      ‖u‖ₑ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
    rw [Lp.eNorm_def, Lp.eNorm_def]
    change eLpNorm ((memLp_one_of_lp u).toLp u) 1 μ ≤ _
    rw [eLpNorm_congr_ae (memLp_one_of_lp u).coeFn_toLp]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out (Lp.aestronglyMeasurable u)
  have hpow_ne : μ Set.univ ^ ((1 : ℝ) - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · simp
      · linarith [div_le_one_of_le₀
          (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)) (by positivity)]) hμ_ne
  have hu_ne : ‖u‖ₑ ≠ ⊤ := by rw [Lp.eNorm_def]; exact (Lp.memLp u).eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hu_ne hpow_ne)
    (by simpa only [ENNReal.toReal_one, div_one] using henorm)
  rw [toReal_eNorm, ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow, mul_comm] at htoReal
  exact htoReal

/-- Almost-everywhere pointwise identity `lpToL1CLM p a b u =ᵐ u` on `Icc a b`. -/
theorem coeFn_lpToL1CLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (u : Lp ℝ p (volume.restrict (Icc a b))) :
    lpToL1CLM p a b u =ᵐ[volume.restrict (Icc a b)] u := (memLp_one_of_lp u).coeFn_toLp

private noncomputable def l1PairedDual (a b : ℝ) (K : ℝ → ℝ)
    (hK : MemLp K ⊤ (volume.restrict (Icc a b))) :
    StrongDual ℝ (Lp ℝ 1 (volume.restrict (Icc a b))) := by
  let μ := volume.restrict (Icc a b)
  let M : ℝ := (eLpNorm K ⊤ μ).toReal
  have hK_ae : ∀ᵐ x ∂μ, |K x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := μ)] with x hx
    have hx' : ‖K x‖ₑ ≤ eLpNorm K ⊤ μ := by rwa [eLpNorm_exponent_top hK.aestronglyMeasurable]
    simpa [M, Real.norm_eq_abs, toReal_eNorm] using ENNReal.toReal_mono hK.eLpNorm_lt_top.ne hx'
  refine LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x in Icc a b, K x * h x
      map_add' := fun h₁ h₂ ↦ by
        have hi₁ : Integrable (fun x ↦ K x * h₁ x) μ := (lpIntegrableOn h₁).mul_of_top_right hK
        have hi₂ : Integrable (fun x ↦ K x * h₂ x) μ := (lpIntegrableOn h₂).mul_of_top_right hK
        rw [← integral_add hi₁ hi₂]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
        simp only [Pi.add_apply] at hx; rw [hx, mul_add]
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring }
    M fun h ↦ ?_
  calc ‖∫ x in Icc a b, K x * h x‖
      ≤ ∫ x in Icc a b, ‖K x * h x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Icc a b, M * |h x| := by
        refine integral_mono_ae ((lpIntegrableOn h).mul_of_top_right hK).norm
          ((lpIntegrableOn h).norm.const_mul M) ?_
        filter_upwards [hK_ae] with x hx
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = M * ‖h‖ := by rw [integral_const_mul, l1_norm_eq_setIntegral]

private lemma norm_l1PairedDual_sub_le {a b C : ℝ} {K₁ K₂ : ℝ → ℝ}
    (hK₁ : MemLp K₁ ⊤ (volume.restrict (Icc a b)))
    (hK₂ : MemLp K₂ ⊤ (volume.restrict (Icc a b)))
    (hC_nn : 0 ≤ C) (hbnd : ∀ x ∈ Icc a b, |K₁ x - K₂ x| ≤ C) :
    ‖l1PairedDual a b K₁ hK₁ - l1PairedDual a b K₂ hK₂‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun h ↦ ?_
  let μ := volume.restrict (Icc a b)
  have hi₁ : Integrable (fun x ↦ K₁ x * h x) μ := (lpIntegrableOn h).mul_of_top_right hK₁
  have hi₂ : Integrable (fun x ↦ K₂ x * h x) μ := (lpIntegrableOn h).mul_of_top_right hK₂
  change ‖(∫ x in Icc a b, K₁ x * h x) - ∫ x in Icc a b, K₂ x * h x‖ ≤ C * ‖h‖
  rw [← integral_sub hi₁ hi₂]
  calc ‖∫ x in Icc a b, (K₁ x * h x - K₂ x * h x)‖
      ≤ ∫ x in Icc a b, ‖K₁ x * h x - K₂ x * h x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Icc a b, C * |h x| := by
        refine integral_mono_ae (hi₁.sub hi₂).norm ((lpIntegrableOn h).norm.const_mul C) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbnd x hx) (abs_nonneg _)
    _ = C * ‖h‖ := by rw [integral_const_mul, l1_norm_eq_setIntegral]

/-- Continuous linear functional `h ↦ ∫ x in Icc a b, K x * h x` on
`Lp ℝ p (volume.restrict (Icc a b))` (`1 ≤ p ≤ ∞`) induced by an `L^∞` kernel `K`. -/
noncomputable def pairedIntegralDual (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (K : ℝ → ℝ) (hK : MemLp K ⊤ (volume.restrict (Icc a b))) :
    StrongDual ℝ (Lp ℝ p (volume.restrict (Icc a b))) :=
  (l1PairedDual a b K hK).comp (lpToL1CLM p a b)

/-- Pointwise integral evaluation of `ODE.pairedIntegralDual`. -/
@[simp, grind =]
theorem pairedIntegralDual_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (K : ℝ → ℝ) (hK : MemLp K ⊤ (volume.restrict (Icc a b)))
    (h : Lp ℝ p (volume.restrict (Icc a b))) :
    pairedIntegralDual p a b K hK h = ∫ x in Icc a b, K x * h x := by
  rw [pairedIntegralDual, ContinuousLinearMap.comp_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpToL1CLM p a b h] with x hx; rw [hx]

/-- Operator-norm continuity of `v ↦ pairedIntegralDual 1 a b (K v)` from uniform convergence of
`K v` on `Icc a b`. -/
theorem continuousAt_pairedIntegralDual_one {a b : ℝ}
    {K : Lp ℝ 1 (volume.restrict (Icc a b)) → ℝ → ℝ}
    (hK : ∀ v, MemLp (K v) ⊤ (volume.restrict (Icc a b)))
    {u : Lp ℝ 1 (volume.restrict (Icc a b))}
    (hunif : TendstoUniformlyOn K (K u) (𝓝 u) (Icc a b)) :
    ContinuousAt (fun v ↦ pairedIntegralDual 1 a b (K v) (hK v)) u := by
  rw [Metric.continuousAt_iff']; intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)] with v hv
  rw [dist_eq_norm]
  have hid : lpToL1CLM 1 a b = ContinuousLinearMap.id ℝ (Lp ℝ 1 (volume.restrict (Icc a b))) := by
    ext h : 1; exact Lp.ext (coeFn_lpToL1CLM 1 a b h)
  have heq : pairedIntegralDual 1 a b (K v) (hK v) - pairedIntegralDual 1 a b (K u) (hK u) =
      l1PairedDual a b (K v) (hK v) - l1PairedDual a b (K u) (hK u) := by
    ext h; simp [pairedIntegralDual, hid]
  rw [heq]
  exact (norm_l1PairedDual_sub_le (hK v) (hK u) (half_pos hε).le fun x hx ↦ by
    simpa only [Real.dist_eq, abs_sub_comm] using (hv x hx).le).trans_lt (half_lt_self hε)

/-- Uniform convergence on `Icc a b` is preserved under squaring when the limit is continuous. -/
theorem tendstoUniformlyOn_sq_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {a b : ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hF : TendstoUniformlyOn F f l (Icc a b)) :
    TendstoUniformlyOn (fun v x ↦ F v x ^ 2) (fun x ↦ f x ^ 2) l (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let C : ℝ := 2 * max M 0 + 1
  have hC : 0 < C := by linarith [le_max_right M 0]
  let δ : ℝ := min 1 (ε / (2 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos two_pos hC))
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF) δ hδ] with v hv x hx
  have hd : |F v x - f x| < δ := by simpa only [Real.dist_eq, abs_sub_comm] using hv x hx
  have hsum : |F v x + f x| ≤ C := by
    have h1 := abs_add_le (F v x - f x) (2 * f x)
    rw [show (F v x - f x) + 2 * f x = F v x + f x by ring] at h1
    rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at h1
    have hfx : |f x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hx
    dsimp [C]; linarith [hfx, le_max_left M 0, min_le_left 1 (ε / (2 * C))]
  rw [Real.dist_eq, abs_sub_comm, show F v x ^ 2 - f x ^ 2 = (F v x - f x) * (F v x + f x) by ring,
    abs_mul]
  exact (mul_le_mul hd.le hsum (abs_nonneg _) hδ.le).trans_lt
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_lt
      (by field_simp [hC.ne']; linarith))

/-- Uniform convergence of continuous functions on `Icc a b` implies convergence of their set
integrals over any subinterval `Icc c d ⊆ Icc a b`. -/
theorem tendsto_setIntegral_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {a b c d : ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
    (hF_cont : ∀ v, ContinuousOn (F v) (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hF : TendstoUniformlyOn F f l (Icc a b)) :
    Tendsto (fun v ↦ ∫ x in Icc c d, F v x) l (𝓝 (∫ x in Icc c d, f x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let L : ℝ := d - c + 1
  have hL : 0 < L := by dsimp [L]; linarith
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF) (ε / (2 * L)) (by positivity)] with v hv
  have hi_v : IntegrableOn (F v) (Icc c d) volume := ((hF_cont v).mono hsub).integrableOn_Icc
  have hi_u : IntegrableOn f (Icc c d) volume := (hf_cont.mono hsub).integrableOn_Icc
  rw [Real.dist_eq, ← integral_sub hi_v hi_u]
  calc |∫ x in Icc c d, (F v x - f x)|
      ≤ ∫ x in Icc c d, |F v x - f x| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Icc c d, (ε / (2 * L)) := by
        refine integral_mono_ae (hi_v.sub hi_u).norm
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        simpa only [Real.dist_eq, abs_sub_comm] using (hv x (hsub hx)).le
    _ = (d - c) * (ε / (2 * L)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), smul_eq_mul]
    _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (by positivity)
    _ < ε := by field_simp [hL.ne']; linarith

end LpDualHelpers

end ODE
