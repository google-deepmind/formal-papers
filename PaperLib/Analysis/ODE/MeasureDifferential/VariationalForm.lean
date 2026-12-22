/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MeasureDifferential.Basic
public import PaperLib.Analysis.Spectral.CompactCoercive
public import PaperLib.Analysis.Spectral.VariationalInertia
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Variational Formulation of Second-Order Linear MDEs on `H₀¹(a, b)`

Variational framework on `H₀¹(a, b) := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2` for
second-order Sturm–Liouville measure differential equations `d y• + y dμ = h dt` with homogeneous
Dirichlet boundary conditions `y(a) = y(b) = 0`.

## Main declarations

* Continuous representatives, Agmon's 1D inequality, and compactness:
  `ODE.h10RepL`, `ODE.h10RepL_def`, `ODE.h10RepL_apply`, `ODE.h10RepL_left`, `ODE.h10RepL_right`,
  `ODE.h10RepL_injective`, `ODE.valueL_h10_injective`, `ODE.agmon_h10RepL_sq_le`,
  `ODE.norm_h10RepL_sq_le_eps`, `ODE.norm_h10RepL_sq_le_half_norm_sq`,
  `ODE.isCompactOperator_h10RepL`, `ODE.isCompact_closure_sq_image_closedBall_h10RepL`,
  `ODE.exists_tendsto_h10RepL_of_bounded`.
* Bilinear forms, Gårding coercivity, and shifted spectral sequence:
  `ODE.sturmForm`, `ODE.sturmForm_def`, `ODE.sturmForm_symm`, `ODE.sturmFormL`,
  `ODE.sturmFormL_apply`, `ODE.l2Form`, `ODE.l2Form_def`, `ODE.l2FormL`, `ODE.l2FormL_apply`,
  `ODE.isPosDefOn_l2FormL`, `ODE.sturmFormL_add_smul_coercive_bound`,
  `ODE.sturmFormL_add_smul_isCoercive`, `ODE.exists_shifted_hilbertBasis_nat_mde`.
* Weak-to-MDE and MDE-to-weak equivalences and concrete Dirichlet sine witness:
  `ODE.intervalIntegral_mdeIntegral_mul_gradient_eq`,
  `ODE.sturmForm_eq_zero_of_isMeasureDiffEqSol`, `ODE.isMeasureDiffEqSol_of_forall_sturmForm_eq`,
  `ODE.sturmForm_eigenvalue_iff_isMeasureDiffEqSol`, `ODE.sturmForm_sine_groundState_witness`.

## References

* Gang Meng, Yuzhou Tian, Bing Xie, Meirong Zhang, *Characterization of Maximizers for Sums of
  the First Two Eigenvalues of Sturm-Liouville Operators*, arXiv:2603.06019 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

namespace ODE

section RepresentativesAndAgmon

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Continuous representative map `H₀¹(a, b) →L[ℝ] C([a, b], ℝ)` obtained from
`TauCeti.W1p.intervalRepresentativeL`. -/
def h10RepL (hab : a < b) :
    TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] C(Icc a b, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL hab).comp
    (TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.subtypeL

/-- Definitional unfolding of `ODE.h10RepL`. -/
theorem h10RepL_def (hab : a < b) (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    h10RepL hab u = TauCeti.W1p.intervalRepresentativeL hab u.val := (rfl)

/-- Pointwise application of `ODE.h10RepL`. -/
@[grind =]
theorem h10RepL_apply (hab : a < b) (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    h10RepL hab u = TauCeti.W1p.intervalRepresentativeL hab u.val := (rfl)

/-- Left Dirichlet boundary trace vanishes for `u ∈ H₀¹(a, b)`. -/
@[simp↓, grind =]
theorem h10RepL_left (hab : a < b) (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    h10RepL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.property
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [h10RepL_apply]
  exact congrArg Prod.fst htr

/-- Right Dirichlet boundary trace vanishes for `u ∈ H₀¹(a, b)`. -/
@[simp↓, grind =]
theorem h10RepL_right (hab : a < b) (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    h10RepL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.property
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [h10RepL_apply]
  exact congrArg Prod.snd htr

/-- Injectivity of `TauCeti.W1p0.valueL` on `H₀¹(a, b)`. -/
theorem valueL_h10_injective :
    Function.Injective (TauCeti.W1p0.valueL (mu := volume)
      (Omega := (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (p := 2)) := fun u v h ↦ by
  simp only [TauCeti.W1p0.valueL_apply] at h
  exact Subtype.ext (TauCeti.W1p.ext_value h)

/-- Injectivity of `ODE.h10RepL`. -/
theorem h10RepL_injective (hab : a < b) : Function.Injective (h10RepL hab) := fun _ _ h ↦
  Subtype.ext (TauCeti.W1p.intervalRepresentativeL_injective hab h)

/-- The continuous representative agrees a.e. on `(a, b)` with `TauCeti.W1p.value`. -/
theorem value_ae_eq_h10RepL (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u.val

/-- `L²` inner product of two `H₀¹(a, b)` functions via their continuous representatives. -/
theorem inner_valueL_eq_intervalIntegral_h10RepL (hab : a < b)
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ =
      ∫ t in a..b, h10RepL hab u (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t) := by
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, TauCeti.W1p.inner_value_eq_setIntegral,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (value_ae_eq_h10RepL hab u),
    (ae_restrict_iff' measurableSet_Ioo).1 (value_ae_eq_h10RepL hab v)] with t htu htv ht
  rw [htu ht, htv ht]

/-- `L²` inner product of gradients on `H₀¹(a, b)` as an interval integral on `a..b`. -/
theorem inner_gradient_eq_intervalIntegral (hab : a < b)
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ =
      ∫ t in a..b, TauCeti.W1p.gradient u.val t * TauCeti.W1p.gradient v.val t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t _ ↦
    Real.inner_apply _ _)

private lemma h10RepL_sq_eq_two_mul_left (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    (h10RepL hab u t) ^ 2 =
      2 * ∫ s in a..t.val, h10RepL hab u (Set.projIcc a b hab.le s) *
        TauCeti.W1p.gradient u.val s := by
  let f : ℝ → ℝ := fun s ↦ h10RepL hab u (Set.projIcc a b hab.le s)
  have hf_ac : AbsolutelyContinuousOnInterval f a t.val :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u.val).mono
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc t.property))
  have hf_der : ∀ᵐ s, s ∈ uIoc a t.val →
      HasDerivAt f (TauCeti.W1p.gradient u.val s) s := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u.val] with s hs hmem
    rw [uIoc_of_le t.property.1] at hmem
    exact hs (by rw [uIoc_of_le hab.le]; exact ⟨hmem.1, hmem.2.trans t.property.2⟩)
  have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hf_ac hf_der hf_der
  have hfa : f a = 0 := by
    dsimp only [f]
    rw [Set.projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), h10RepL_left]
  have hft : f t.val = h10RepL hab u t := by simp [f, Set.projIcc_of_mem hab.le t.property]
  have hswap : ∫ s in a..t.val, TauCeti.W1p.gradient u.val s * f s =
      ∫ s in a..t.val, f s * TauCeti.W1p.gradient u.val s :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hswap, hfa, hft] at hibp; linarith

private lemma h10RepL_sq_eq_neg_two_mul_right (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    (h10RepL hab u t) ^ 2 =
      -2 * ∫ s in t.val..b, h10RepL hab u (Set.projIcc a b hab.le s) *
        TauCeti.W1p.gradient u.val s := by
  let f : ℝ → ℝ := fun s ↦ h10RepL hab u (Set.projIcc a b hab.le s)
  have hf_ac : AbsolutelyContinuousOnInterval f t.val b :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u.val).mono
      (uIcc_subset_uIcc (Icc_subset_uIcc t.property) right_mem_uIcc)
  have hf_der : ∀ᵐ s, s ∈ uIoc t.val b →
      HasDerivAt f (TauCeti.W1p.gradient u.val s) s := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u.val] with s hs hmem
    rw [uIoc_of_le t.property.2] at hmem
    exact hs (by rw [uIoc_of_le hab.le]; exact ⟨t.property.1.trans_lt hmem.1, hmem.2⟩)
  have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hf_ac hf_der hf_der
  have hfb : f b = 0 := by
    dsimp only [f]
    rw [Set.projIcc_of_mem hab.le (right_mem_Icc.2 hab.le), h10RepL_right]
  have hft : f t.val = h10RepL hab u t := by simp [f, Set.projIcc_of_mem hab.le t.property]
  have hswap : ∫ s in t.val..b, TauCeti.W1p.gradient u.val s * f s =
      ∫ s in t.val..b, f s * TauCeti.W1p.gradient u.val s :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hswap, hfb, hft] at hibp; linarith

private lemma agmon_weighted_sq_le (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) {r : ℝ} (hr : 0 < r) :
    (h10RepL hab u t) ^ 2 ≤
      (r / 2) * ‖TauCeti.W1p.value u.val‖ ^ 2 +
        (1 / (2 * r)) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ h10RepL hab u (Set.projIcc a b hab.le s)
  let g : ℝ → ℝ := fun s ↦ TauCeti.W1p.gradient u.val s
  have hf_mem : MemLp f 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp (TauCeti.W1p.value u.val)).ae_eq (value_ae_eq_h10RepL hab u)
  have hg_mem : MemLp g 2 (volume.restrict (Ioo a b)) := Lp.memLp _
  have hfg_ii : IntervalIntegrable (fun s ↦ f s * g s) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (hf_mem.integrable_mul hg_mem)
  have hf2_ii : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact (hf_mem.integrable_mul hf_mem).congr (Eventually.of_forall fun s ↦ (pow_two (f s)).symm)
  have hg2_ii : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact (hg_mem.integrable_mul hg_mem).congr (Eventually.of_forall fun s ↦ (pow_two (g s)).symm)
  have h1 := h10RepL_sq_eq_two_mul_left hab u t
  have h2 := h10RepL_sq_eq_neg_two_mul_right hab u t
  have h_abs1 : |∫ s in a..t.val, f s * g s| ≤ ∫ s in a..t.val, |f s * g s| :=
    intervalIntegral.abs_integral_le_integral_abs t.property.1
  have h_abs2 : |∫ s in t.val..b, f s * g s| ≤ ∫ s in t.val..b, |f s * g s| :=
    intervalIntegral.abs_integral_le_integral_abs t.property.2
  have hsum_sq : (h10RepL hab u t) ^ 2 ≤ ∫ s in a..b, |f s * g s| := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hfg_ii.abs.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc t.property)))
      (hfg_ii.abs.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc t.property) right_mem_uIcc))
    have hle1 : ∫ s in a..t.val, f s * g s ≤ ∫ s in a..t.val, |f s * g s| :=
      (le_abs_self _).trans h_abs1
    have hle2 : -(∫ s in t.val..b, f s * g s) ≤ ∫ s in t.val..b, |f s * g s| :=
      (neg_le_abs _).trans h_abs2
    linarith [h1, h2, hsplit, hle1, hle2]
  have hpt : ∫ s in a..b, |f s * g s| ≤
      ∫ s in a..b, (r / 2) * (f s) ^ 2 + (1 / (2 * r)) * (g s) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le hfg_ii.abs
      ((hf2_ii.const_mul (r / 2)).add (hg2_ii.const_mul (1 / (2 * r)))) fun s _ ↦ ?_
    have h_half : 1 / (2 * r) = (1 / 2) * (1 / r) := by ring
    rcases le_or_gt 0 (f s * g s) with hfg | hfg
    · rw [abs_of_nonneg hfg]
      have hsq : 0 ≤ (Real.sqrt r * f s - (1 / Real.sqrt r) * g s) ^ 2 := sq_nonneg _
      have hr1 : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.le
      have hr2 : Real.sqrt r * (1 / Real.sqrt r) = 1 :=
        mul_one_div_cancel (Real.sqrt_pos.2 hr).ne'
      have hexp : (Real.sqrt r * f s - (1 / Real.sqrt r) * g s) ^ 2 =
          r * (f s) ^ 2 + (1 / r) * (g s) ^ 2 - 2 * (f s * g s) := by
        calc (Real.sqrt r * f s - (1 / Real.sqrt r) * g s) ^ 2
            = (Real.sqrt r) ^ 2 * (f s) ^ 2 + (1 / (Real.sqrt r) ^ 2) * (g s) ^ 2 -
                2 * (Real.sqrt r * (1 / Real.sqrt r)) * (f s * g s) := by ring
          _ = r * (f s) ^ 2 + (1 / r) * (g s) ^ 2 - 2 * (f s * g s) := by rw [hr1, hr2]; ring
      rw [h_half]; linarith
    · rw [abs_of_neg hfg]
      have hsq : 0 ≤ (Real.sqrt r * f s + (1 / Real.sqrt r) * g s) ^ 2 := sq_nonneg _
      have hr1 : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.le
      have hr2 : Real.sqrt r * (1 / Real.sqrt r) = 1 :=
        mul_one_div_cancel (Real.sqrt_pos.2 hr).ne'
      have hexp : (Real.sqrt r * f s + (1 / Real.sqrt r) * g s) ^ 2 =
          r * (f s) ^ 2 + (1 / r) * (g s) ^ 2 + 2 * (f s * g s) := by
        calc (Real.sqrt r * f s + (1 / Real.sqrt r) * g s) ^ 2
            = (Real.sqrt r) ^ 2 * (f s) ^ 2 + (1 / (Real.sqrt r) ^ 2) * (g s) ^ 2 +
                2 * (Real.sqrt r * (1 / Real.sqrt r)) * (f s * g s) := by ring
          _ = r * (f s) ^ 2 + (1 / r) * (g s) ^ 2 + 2 * (f s * g s) := by rw [hr1, hr2]; ring
      rw [h_half]; linarith
  have hf_int : ∫ s in a..b, (f s) ^ 2 = ‖TauCeti.W1p.value u.val‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u.val,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (value_ae_eq_h10RepL hab u)] with s hs hm
    rw [hs hm]
  have hg_int : ∫ s in a..b, (g s) ^ 2 = ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.val,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    simp [g, Real.norm_eq_abs, sq_abs]
  rw [intervalIntegral.integral_add (hf2_ii.const_mul _) (hg2_ii.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hf_int, hg_int] at hpt
  exact hsum_sq.trans hpt

/-- **One-dimensional Agmon inequality** on `H₀¹(a, b)`:
`‖ũ‖_∞² ≤ ‖u‖_{L²} ‖u'‖_{L²}`. -/
theorem agmon_h10RepL_sq_le (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖h10RepL hab u‖ ^ 2 ≤
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ := by
  have hpt : ∀ t : Icc a b, (h10RepL hab u t) ^ 2 ≤
      ‖TauCeti.W1p.value u.val‖ * ‖TauCeti.W1p.gradient u.val‖ := fun t ↦ by
    let A := ‖TauCeti.W1p.value u.val‖
    let B := ‖TauCeti.W1p.gradient u.val‖
    rcases (norm_nonneg (TauCeti.W1p.value u.val)).eq_or_lt with hA0 | hApos
    · have hu0 : TauCeti.W1p.value u.val = 0 := norm_eq_zero.1 hA0.symm
      have hu_zero : u = 0 :=
        TauCeti.W1p0.valueL_injective (by rw [TauCeti.W1p0.valueL_apply, hu0, map_zero])
      rw [hu_zero, map_zero, zero_apply]
      norm_num
    · rcases (norm_nonneg (TauCeti.W1p.gradient u.val)).eq_or_lt with hB0 | hBpos
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h := agmon_weighted_sq_le hab u t (r := ε / A ^ 2) (div_pos hε (sq_pos_of_pos hApos))
        change 0 < A at hApos
        change 0 = B at hB0
        change (h10RepL hab u t) ^ 2 ≤ (ε / A ^ 2 / 2) * A ^ 2 + (1 / (2 * (ε / A ^ 2))) * B ^ 2
          at h
        rw [← hB0, zero_pow two_ne_zero, mul_zero, add_zero] at h
        have h_eq : ε / A ^ 2 / 2 * A ^ 2 = ε / 2 := by field_simp [hApos.ne']
        change (h10RepL hab u t) ^ 2 ≤ A * B + ε
        rw [← hB0, mul_zero, zero_add]; linarith
      · have h := agmon_weighted_sq_le hab u t (r := B / A) (div_pos hBpos hApos)
        change 0 < A at hApos
        change 0 < B at hBpos
        change (h10RepL hab u t) ^ 2 ≤
          (B / A / 2) * A ^ 2 + (1 / (2 * (B / A))) * B ^ 2 at h
        have h_eq : B / A / 2 * A ^ 2 + 1 / (2 * (B / A)) * B ^ 2 = A * B := by
          field_simp [hApos.ne', hBpos.ne']; ring
        change (h10RepL hab u t) ^ 2 ≤ A * B
        rwa [h_eq] at h
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  have hsup := (ContinuousMap.norm_le (h10RepL hab u)
    (Real.sqrt_nonneg (‖TauCeti.W1p.value u.val‖ * ‖TauCeti.W1p.gradient u.val‖))).2 fun t ↦
    Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; exact hpt t)
  exact (pow_le_pow_left₀ (norm_nonneg _) hsup 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Epsilon-weighted Agmon bound on `H₀¹(a, b)`:
`‖ũ‖_∞² ≤ (ε / 2) ‖u'‖_{L²}² + (1 / (2 ε)) ‖u‖_{L²}²` for any `ε > 0`. -/
theorem norm_h10RepL_sq_le_eps (hab : a < b) (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ‖h10RepL hab u‖ ^ 2 ≤
      (ε / 2) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      (1 / (2 * ε)) * ‖TauCeti.W1p0.valueL u‖ ^ 2 := by
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  have hle : ‖h10RepL hab u‖ ≤
      Real.sqrt ((ε / 2) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 +
        (1 / (2 * ε)) * ‖TauCeti.W1p0.valueL u‖ ^ 2) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2 fun t ↦ Real.le_sqrt_of_sq_le ?_
    have h := agmon_weighted_sq_le hab u t (r := ε⁻¹) (inv_pos.2 hε)
    rw [TauCeti.W1p0.valueL_apply]
    have h1 : ε⁻¹ / 2 = 1 / (2 * ε) := by field_simp [hε.ne']
    have h2 : 1 / (2 * ε⁻¹) = ε / 2 := by field_simp [hε.ne']
    rw [h1, h2] at h; rw [Real.norm_eq_abs, sq_abs]; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (Real.sq_sqrt (by positivity))

/-- Agmon uniform norm bound in terms of the full `H₀¹` norm: `‖ũ‖_∞² ≤ (1/2) ‖u‖_{H₀¹}²`. -/
theorem norm_h10RepL_sq_le_half_norm_sq (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖h10RepL hab u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  have h := norm_h10RepL_sq_le_eps hab u one_pos
  have hnorm : ‖u‖ ^ 2 =
      ‖TauCeti.W1p.value u.val‖ ^ 2 + ‖TauCeti.W1p.gradient u.val‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val
  rw [TauCeti.W1p0.valueL_apply] at h; linarith

/-- Compactness of `ODE.h10RepL` into `C([a, b], ℝ)` via Rellich–Kondrachov and Agmon 1D. -/
theorem isCompactOperator_h10RepL (hab : a < b) : IsCompactOperator (h10RepL hab) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (h10RepL hab).toLinearMap zero_lt_one).2 ?_
  rw [_root_.isCompact_iff_isSeqCompact]
  intro y hy
  have hy_sub : ∀ n : ℕ, ∃ u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      u ∈ Metric.closedBall 0 1 ∧ ‖h10RepL hab u - y n‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨w, ⟨u, hu, rfl⟩, hdw⟩ :=
      Metric.mem_closure_iff.1 (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, by rw [dist_eq_norm, norm_sub_rev] at hdw; exact hdw⟩
  choose u hu_ball hu_dist using hy_sub
  have hVal : IsCompactOperator (TauCeti.W1p0.valueL (mu := volume)
      (Omega := (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (by norm_num) (by simpa using Metric.isBounded_Ioo a b)
  have hValK := hVal.isCompact_closure_image_closedBall 1
  have hseq_v := hValK.isSeqCompact fun n ↦ subset_closure ⟨u n, hu_ball n, rfl⟩
  obtain ⟨v₀, _, φ, hφ, hφ_lim⟩ := hseq_v
  have hcauchy_v : CauchySeq (fun n ↦ TauCeti.W1p0.valueL (u (φ n))) := hφ_lim.cauchySeq
  have hcauchy_rep : CauchySeq (fun n ↦ h10RepL hab (u (φ n))) := by
    rw [Metric.cauchySeq_iff] at hcauchy_v ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_v (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hv := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at hv ⊢
    let w := u (φ m) - u (φ n)
    have hdiff := agmon_h10RepL_sq_le hab w
    have hgrad : ‖TauCeti.W1p.gradient w.val‖ ≤ 2 := by
      have hm1 : ‖u (φ m)‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball (φ m)
      have hn1 : ‖u (φ n)‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball (φ n)
      exact (TauCeti.W1p.norm_gradient_le w.val).trans
        ((norm_sub_le (u (φ m)) (u (φ n))).trans (by linarith))
    rw [TauCeti.W1p0.valueL_apply] at hv
    have hsq : ‖h10RepL hab w‖ ^ 2 < ε ^ 2 := calc
      ‖h10RepL hab w‖ ^ 2
          ≤ ‖TauCeti.W1p.value w.val‖ * ‖TauCeti.W1p.gradient w.val‖ := hdiff
      _ ≤ ‖TauCeti.W1p.value w.val‖ * 2 := mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)
      _ < (ε ^ 2 / 4) * 2 := mul_lt_mul_of_pos_right hv two_pos
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hcauchy_rep
  refine ⟨w₀, mem_closure_of_tendsto hw₀
    (Eventually.of_forall fun n ↦ ⟨u (φ n), hu_ball (φ n), rfl⟩), φ, hφ, ?_⟩
  rw [Metric.tendsto_atTop] at hw₀ ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hw₀ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  have h2 := hu_dist (φ n)
  have h3 : (1 / ((φ n : ℝ) + 1)) ≤ 1 / ((N₂ : ℝ) + 1) := by
    gcongr; exact_mod_cast (le_max_right N₁ N₂).trans (hn.trans (hφ.id_le n))
  rw [dist_eq_norm] at h1 ⊢
  calc ‖y (φ n) - w₀‖ ≤ ‖y (φ n) - h10RepL hab (u (φ n))‖ + ‖h10RepL hab (u (φ n)) - w₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖h10RepL hab (u (φ n)) - y (φ n)‖ + ‖h10RepL hab (u (φ n)) - w₀‖ := by rw [norm_sub_rev]
    _ < 1 / ((φ n : ℝ) + 1) + ε / 2 := add_lt_add h2 h1
    _ ≤ 1 / ((N₂ : ℝ) + 1) + ε / 2 := by linarith
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Compactness of the closure of `(u ↦ (h10RepL hab u) ^ 2) '' closedBall 0 R` in `C([a, b], ℝ)`.
-/
theorem isCompact_closure_sq_image_closedBall_h10RepL (hab : a < b) (R : ℝ) :
    IsCompact (closure ((fun u ↦ (h10RepL hab u) ^ 2) '' Metric.closedBall 0 R)) := by
  obtain ⟨K, hK_comp, hK_sub⟩ := (isCompactOperator_h10RepL hab).image_closedBall_subset_compact R
  have hsq_comp : IsCompact ((fun g : C(Icc a b, ℝ) ↦ g ^ 2) '' K) :=
    hK_comp.image (continuous_pow 2)
  refine hsq_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hsq_comp.isClosed)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨h10RepL hab u, hK_sub ⟨u, hu, rfl⟩, rfl⟩

/-- Any norm-bounded sequence in `H₀¹(a, b)` admits a subsequence whose continuous representatives
converge uniformly on `[a, b]`. -/
theorem exists_tendsto_h10RepL_of_bounded (hab : a < b)
    {u : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ w₀ : C(Icc a b, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ h10RepL hab (u (φ n))) atTop (𝓝 w₀) := by
  have hK : IsCompact (closure (h10RepL hab '' Metric.closedBall 0 R)) :=
    (isCompactOperator_h10RepL hab).isCompact_closure_image_closedBall R
  obtain ⟨w₀, _, φ, hφ, hlim⟩ := hK.isSeqCompact fun n ↦
    subset_closure ⟨u n, by simpa [Metric.mem_closedBall, dist_zero_right] using hu n, rfl⟩
  exact ⟨w₀, φ, hφ, hlim⟩

end RepresentativesAndAgmon

section SturmFormsAndCoercivity

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Variational quadratic/bilinear form `∫_a^b u' v' - ∫_{[a, b]} u v dμ` on `H₀¹(a, b)`. -/
def sturmForm (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ :=
  ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
    TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ -
    mdeIntegral μ (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
      h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b)

/-- Definitional unfolding of `ODE.sturmForm`. -/
theorem sturmForm_def (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab μ u v =
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ -
      mdeIntegral μ (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) := (rfl)

/-- Symmetry of `ODE.sturmForm`. -/
theorem sturmForm_symm (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab μ u v = sturmForm hab μ v u := by
  simp only [sturmForm_def, real_inner_comm]
  congr 1; exact mdeIntegral_congr_Icc μ (fun _ _ ↦ mul_comm _ _) (Icc a b)

private lemma sturmForm_bound (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    |sturmForm hab μ u v| ≤ (1 + (1 / 2 : ℝ) * ‖μ‖) * ‖u‖ * ‖v‖ := by
  have hcont : ContinuousOn (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
      h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) :=
    (((h10RepL hab u).continuous.comp continuous_projIcc).mul
      ((h10RepL hab v).continuous.comp continuous_projIcc)).continuousOn
  have hmde : |mdeIntegral μ (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
      h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b)| ≤
      (1 / 2 : ℝ) * ‖μ‖ * ‖u‖ * ‖v‖ := by
    have hbd : ∀ t ∈ Icc a b ∩ Icc a b,
        |h10RepL hab u (Set.projIcc a b hab.le t) *
          h10RepL hab v (Set.projIcc a b hab.le t)| ≤ ‖h10RepL hab u‖ * ‖h10RepL hab v‖ :=
      fun t ht ↦ by
        rw [abs_mul, Set.projIcc_of_mem hab.le ht.1]
        exact mul_le_mul ((h10RepL hab u).norm_coe_le_norm _) ((h10RepL hab v).norm_coe_le_norm _)
          (abs_nonneg _) (norm_nonneg _)
    have hm := abs_mdeIntegral_le_of_bound μ measurableSet_Icc
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbd
    have hu_b : ‖h10RepL hab u‖ ≤ Real.sqrt (1 / 2) * ‖u‖ := by
      have h := norm_h10RepL_sq_le_half_norm_sq hab u
      have h' : ‖h10RepL hab u‖ ^ 2 ≤ (Real.sqrt (1 / 2) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact h
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h'
    have hv_b : ‖h10RepL hab v‖ ≤ Real.sqrt (1 / 2) * ‖v‖ := by
      have h := norm_h10RepL_sq_le_half_norm_sq hab v
      have h' : ‖h10RepL hab v‖ ^ 2 ≤ (Real.sqrt (1 / 2) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact h
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h'
    calc |mdeIntegral μ _ (Icc a b)| ≤ ‖h10RepL hab u‖ * ‖h10RepL hab v‖ * ‖μ‖ := hm
      _ ≤ (Real.sqrt (1 / 2) * ‖u‖) * (Real.sqrt (1 / 2) * ‖v‖) * ‖μ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hu_b hv_b (norm_nonneg _) (by positivity))
            (norm_nonneg _)
      _ = (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) * ‖μ‖ * ‖u‖ * ‖v‖ := by ring
      _ = (1 / 2 : ℝ) * ‖μ‖ * ‖u‖ * ‖v‖ := by rw [Real.mul_self_sqrt (by norm_num)]
  have hgrad : |⟪TauCeti.W1p.gradient u.val, TauCeti.W1p.gradient v.val⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (TauCeti.W1p.norm_gradient_le u.val) (TauCeti.W1p.norm_gradient_le v.val)
        (norm_nonneg _) (norm_nonneg _))
  calc |sturmForm hab μ u v|
      ≤ |⟪TauCeti.W1p.gradient u.val, TauCeti.W1p.gradient v.val⟫_ℝ| +
          |mdeIntegral μ _ (Icc a b)| := abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + (1 / 2 : ℝ) * ‖μ‖ * ‖u‖ * ‖v‖ := add_le_add hgrad hmde
    _ = (1 + (1 / 2 : ℝ) * ‖μ‖) * ‖u‖ * ‖v‖ := by ring

private lemma mdeIntegral_rep_add_left (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u₁ u₂ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    mdeIntegral μ (fun t ↦ h10RepL hab (u₁ + u₂) (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) =
      mdeIntegral μ (fun t ↦ h10RepL hab u₁ (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) +
      mdeIntegral μ (fun t ↦ h10RepL hab u₂ (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) := by
  have hc (w : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ContinuousOn
      (fun t ↦ h10RepL hab w (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) :=
    (((h10RepL hab w).continuous.comp continuous_projIcc).mul
      ((h10RepL hab v).continuous.comp continuous_projIcc)).continuousOn
  rw [← mdeIntegral_add_fun μ (hc u₁) (hc u₂) (Icc a b)]
  refine mdeIntegral_congr_Icc μ (fun t _ ↦ ?_) (Icc a b)
  simp only [map_add, add_apply, Pi.add_apply]; ring

private lemma mdeIntegral_rep_smul_left (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (c : ℝ) (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    mdeIntegral μ (fun t ↦ h10RepL hab (c • u) (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) =
      c * mdeIntegral μ (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
        h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) := by
  rw [← mdeIntegral_smul_fun μ c _ (Icc a b)]
  refine mdeIntegral_congr_Icc μ (fun t _ ↦ ?_) (Icc a b)
  simp only [map_smul, smul_apply, smul_eq_mul, Pi.smul_apply]; ring

private lemma sturmForm_add_left (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u₁ u₂ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab μ (u₁ + u₂) v = sturmForm hab μ u₁ v + sturmForm hab μ u₂ v := by
  have hadd : ((u₁ + u₂ : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = u₁.val + u₂.val := rfl
  rw [sturmForm_def, sturmForm_def, sturmForm_def, mdeIntegral_rep_add_left,
    hadd, map_add TauCeti.W1p.gradient, inner_add_left]
  ring

private lemma sturmForm_smul_left (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (c : ℝ) (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab μ (c • u) v = c * sturmForm hab μ u v := by
  have hsmul : ((c • u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = c • u.val := rfl
  have hgrad : TauCeti.W1p.gradient (c • u.val) = c • TauCeti.W1p.gradient u.val :=
    map_smul TauCeti.W1p.gradient c u.val
  rw [sturmForm_def, sturmForm_def, mdeIntegral_rep_smul_left,
    hsmul, hgrad, real_inner_smul_left]
  ring

private def sturmFormAlg (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) :
    TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →ₗ[ℝ]
      TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (sturmForm hab μ)
    (sturmForm_add_left hab μ)
    (sturmForm_smul_left hab μ)
    (fun u v₁ v₂ ↦ by
      rw [sturmForm_symm, sturmForm_symm hab μ u v₁, sturmForm_symm hab μ u v₂]
      exact sturmForm_add_left hab μ v₁ v₂ u)
    (fun c u v ↦ by
      rw [sturmForm_symm, sturmForm_symm hab μ u v]
      exact sturmForm_smul_left hab μ c v u)

/-- Continuous symmetric Sturm–Liouville bilinear form on `H₀¹(a, b)`. -/
def sturmFormL (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) :
    TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
      TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  (sturmFormAlg hab μ).mkContinuousOfOneSidedBound (1 + (1 / 2 : ℝ) * ‖μ‖)
    fun u v ↦ (le_abs_self _).trans (sturmForm_bound hab μ u v)

/-- Evaluation of `ODE.sturmFormL`. -/
@[simp↓, grind =]
theorem sturmFormL_apply (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmFormL hab μ u v = sturmForm hab μ u v := (rfl)

/-- `L²` inner product form on `H₀¹(a, b)`. -/
def l2Form (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ :=
  ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ

/-- Definitional unfolding of `ODE.l2Form`. -/
theorem l2Form_def (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    l2Form u v = ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ := (rfl)

/-- Continuous `L²` inner product bilinear form on `H₀¹(a, b)`. -/
def l2FormL :
    TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
      TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfOneSidedBound
    (LinearMap.mk₂ ℝ l2Form
      (fun u₁ u₂ v ↦ by simp only [l2Form_def, map_add, inner_add_left])
      (fun c u v ↦ by simp only [l2Form_def, map_smul, real_inner_smul_left, smul_eq_mul])
      (fun u v₁ v₂ ↦ by simp only [l2Form_def, map_add, inner_add_right])
      (fun c u v ↦ by simp only [l2Form_def, map_smul, real_inner_smul_right, smul_eq_mul])) 1
    fun u v ↦ by
      dsimp only [LinearMap.mk₂_apply, l2Form]
      rw [one_mul, TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (TauCeti.W1p.norm_value_le u.val) (TauCeti.W1p.norm_value_le v.val)
          (norm_nonneg _) (norm_nonneg _)))

/-- Evaluation of `ODE.l2FormL`. -/
@[simp↓, grind =]
theorem l2FormL_apply (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    l2FormL u v = ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ := (rfl)

/-- Strict positive definiteness of `ODE.l2FormL` on `H₀¹(a, b)`. -/
theorem isPosDefOn_l2FormL (a b : ℝ) :
    LinearMap.BilinForm.IsPosDefOn (l2FormL (a := a) (b := b)).toBilinForm ⊤ :=
  fun u _ hne ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero fun h0 ↦
      hne (TauCeti.W1p0.valueL_injective ((norm_eq_zero.1 h0).trans (map_zero _).symm))

/-- Additivity of `ODE.sturmForm` under `μ + c • lebesgueIcc a b`. -/
theorem sturmForm_add_smul_lebesgueIcc (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (c : ℝ) (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab (μ + c • lebesgueIcc a b) u v =
      sturmForm hab μ u v - c * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ := by
  have hc : ContinuousOn (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
      h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) :=
    (((h10RepL hab u).continuous.comp continuous_projIcc).mul
      ((h10RepL hab v).continuous.comp continuous_projIcc)).continuousOn
  rw [sturmForm_def, mdeIntegral_add_smul_lebesgueIcc μ c hc measurableSet_Icc,
    inter_self, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    ← inner_valueL_eq_intervalIntegral_h10RepL hab u v, sturmForm_def]; ring

/-- Gårding coercivity bound for `sturmFormL hab μ + C • l2FormL` when
`C ≥ (‖μ‖ + 1) * ‖μ‖ / 2 + 1`. -/
theorem sturmFormL_add_smul_coercive_bound (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {C : ℝ} (hC : (‖μ‖ + 1) * ‖μ‖ / 2 + 1 ≤ C)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) u u := by
  have hmde : |mdeIntegral μ (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
      h10RepL hab u (Set.projIcc a b hab.le t)) (Icc a b)| ≤
      ‖h10RepL hab u‖ ^ 2 * ‖μ‖ := by
    refine abs_mdeIntegral_le_of_bound μ measurableSet_Icc (sq_nonneg _) fun t ht ↦ ?_
    rw [Set.projIcc_of_mem hab.le ht.1, abs_mul, ← sq]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using (h10RepL hab u).norm_coe_le_norm ⟨t, ht.1⟩) 2
  have hag := norm_h10RepL_sq_le_eps hab u (ε := (‖μ‖ + 1)⁻¹) (inv_pos.2 (by positivity))
  have hmde_eps : ‖h10RepL hab u‖ ^ 2 * ‖μ‖ ≤
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 +
      ((‖μ‖ + 1) * ‖μ‖ / 2) * ‖TauCeti.W1p0.valueL u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hag (norm_nonneg μ)
    have h1 : (‖μ‖ + 1)⁻¹ / 2 * ‖μ‖ ≤ (1 / 2 : ℝ) := by
      have : ‖μ‖ / (‖μ‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith [show (‖μ‖ + 1)⁻¹ / 2 * ‖μ‖ = (‖μ‖ / (‖μ‖ + 1)) / 2 by ring]
    have h2 : 1 / (2 * (‖μ‖ + 1)⁻¹) * ‖μ‖ = (‖μ‖ + 1) * ‖μ‖ / 2 := by
      have hne : ‖μ‖ + 1 ≠ 0 := by positivity
      field_simp [hne]
    calc ‖h10RepL hab u‖ ^ 2 * ‖μ‖
        ≤ ((‖μ‖ + 1)⁻¹ / 2 * ‖TauCeti.W1p.gradient u.val‖ ^ 2 +
            1 / (2 * (‖μ‖ + 1)⁻¹) * ‖TauCeti.W1p0.valueL u‖ ^ 2) * ‖μ‖ := hmul
      _ = ((‖μ‖ + 1)⁻¹ / 2 * ‖μ‖) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 +
            (1 / (2 * (‖μ‖ + 1)⁻¹) * ‖μ‖) * ‖TauCeti.W1p0.valueL u‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient u.val‖ ^ 2 +
            ((‖μ‖ + 1) * ‖μ‖ / 2) * ‖TauCeti.W1p0.valueL u‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by rw [h2])
  have hnorm : ‖u‖ ^ 2 = ‖TauCeti.W1p0.valueL u‖ ^ 2 + ‖TauCeti.W1p.gradient u.val‖ ^ 2 := by
    rw [TauCeti.W1p0.valueL_apply]
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val
  have hCval : ((‖μ‖ + 1) * ‖μ‖ / 2 + 1 / 2) * ‖TauCeti.W1p0.valueL u‖ ^ 2 ≤
      C * ‖TauCeti.W1p0.valueL u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  simp only [add_apply, smul_apply, smul_eq_mul, sturmFormL_apply, l2FormL_apply, sturmForm_def,
    real_inner_self_eq_norm_sq]
  linarith [(abs_le.mp hmde).2, hmde_eps, hnorm, hCval]

/-- Coercivity of `sturmFormL hab μ + C • l2FormL` when `C ≥ (‖μ‖ + 1) * ‖μ‖ / 2 + 1`. -/
theorem sturmFormL_add_smul_isCoercive (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {C : ℝ} (hC : (‖μ‖ + 1) * ‖μ‖ / 2 + 1 ≤ C) :
    IsCoercive (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) :=
  ⟨1 / 2, by norm_num, fun u ↦ by
    simpa [sq, mul_assoc] using sturmFormL_add_smul_coercive_bound hab μ hC u⟩

/-- Shifted Hilbert eigenbasis and variational spectral sequence on `L²(a, b)` for `B_C`. -/
theorem exists_shifted_hilbertBasis_nat_mde (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {C : ℝ} (hC : (‖μ‖ + 1) * ‖μ‖ / 2 + 1 ≤ C) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
      (eigval : ℕ → ℝ) (eigvec : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, TauCeti.W1p0.valueL (eigvec n) = basis n) ∧
      ∀ (n : ℕ) (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
        sturmForm hab μ (eigvec n) v + C * ⟪TauCeti.W1p0.valueL (eigvec n),
          TauCeti.W1p0.valueL v⟫_ℝ = eigval n * ⟪TauCeti.W1p0.valueL (eigvec n),
            TauCeti.W1p0.valueL v⟫_ℝ := by
  have hcoerc := sturmFormL_add_smul_isCoercive hab μ hC
  have hJ : IsCompactOperator (TauCeti.W1p0.valueL (mu := volume)
      (Omega := (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (by norm_num) (by simpa using Metric.isBounded_Ioo a b)
  have hdense : DenseRange (TauCeti.W1p0.valueL (mu := volume)
      (Omega := (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (p := 2)) := TauCeti.W1p0.denseRange_valueL_two
  have hsymm : ∀ u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) u v =
        (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) v u := fun u v ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, sturmFormL_apply, l2FormL_apply,
      sturmForm_symm hab μ u v, real_inner_comm]
  have hinf : ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
    MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume isOpen_Ioo
      (nonempty_Ioo.2 hab)
  obtain ⟨basis, eigval, eigvec, hmono, htop, hpos, hval, heq, -, -⟩ :=
    hcoerc.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf
  refine ⟨basis, eigval, eigvec, hpos, hmono, htop, hval, fun n v ↦ ?_⟩
  simpa only [add_apply, smul_apply, smul_eq_mul, sturmFormL_apply, l2FormL_apply] using heq n v

end SturmFormsAndCoercivity

section WeakToMDE

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Fubini integration-by-parts identity for any `y ∈ C([a, b])` and `v ∈ H₀¹(a, b)`:
`∫_a^b (∫_{[a, t]} y dμ) v'(t) dt = - ∫_{[a, b]} y(s) v(s) dμ(s)`. -/
theorem intervalIntegral_mdeIntegral_mul_gradient_eq (hab : a < b)
    (μ : RadonSignedMeasure (Icc a b)) {y : ℝ → ℝ} (hy : ContinuousOn y (Icc a b))
    (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ t in a..b, mdeIntegral μ y (Icc a t) * TauCeti.W1p.gradient v.val t =
      -mdeIntegral μ (fun s ↦ y s * h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b) := by
  let vp : ℝ → ℝ := TauCeti.W1p.gradient v.val
  let vr : ℝ → ℝ := fun s ↦ h10RepL hab v (Set.projIcc a b hab.le s)
  have hy_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, |y t| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
    exact ⟨max M 0, le_max_right _ _,
      fun t ht ↦ (Real.norm_eq_abs (y t) ▸ hM t ht).trans (le_max_left _ _)⟩
  obtain ⟨M, _, hM⟩ := hy_bd
  let μ₁ : Measure ℝ := volume.restrict (Ioc a b)
  have hfin₁ : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  have hvp_int : Integrable vp μ₁ :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).1
      ((Lp.memLp (TauCeti.W1p.gradient v.val)).integrable one_le_two)
  have hSm : MeasurableSet {p : ℝ × Icc a b | p.2.val ∈ Icc a p.1} :=
    (measurableSet_le measurable_const (measurable_subtypeVal.comp measurable_snd)).inter
      (measurableSet_le (measurable_subtypeVal.comp measurable_snd) measurable_fst)
  have hy_meas : Measurable (fun x : Icc a b ↦ y x.val) :=
    (hy.comp_continuous continuous_subtypeVal fun x ↦ x.property).measurable
  let F : ℝ → Icc a b → ℝ := fun t x ↦
    {p : ℝ × Icc a b | p.2.val ∈ Icc a p.1}.indicator (fun p ↦ vp p.1 * y p.2.val) (t, x)
  have hFi (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
      Integrable (Function.uncurry F) (μ₁.prod ρ) := by
    have hprod : Integrable (fun p : ℝ × Icc a b ↦ vp p.1 * y p.2.val) (μ₁.prod ρ) :=
      hvp_int.mul_prod (Continuous.integrable_of_hasCompactSupport
        (hy.comp_continuous continuous_subtypeVal fun x ↦ x.property)
        (HasCompactSupport.of_compactSpace _))
    exact hprod.indicator hSm
  have hpart (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
      ∫ t in a..b, (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val ∂ρ) * vp t =
        -∫ x in {x : Icc a b | x.val ∈ Icc a b}, y x.val * vr x.val ∂ρ := by
    have hL (t : ℝ) : (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val ∂ρ) * vp t =
        ∫ x, F t x ∂ρ := by
      have hSx : MeasurableSet {x : Icc a b | x.val ∈ Icc a t} :=
        hSm.preimage (measurable_const.prodMk measurable_id)
      rw [← integral_mul_const, ← integral_indicator hSx]; congr 1; ext x
      simp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> ring
    simp_rw [hL, intervalIntegral.integral_of_le hab.le]
    change ∫ t, ∫ x, F t x ∂ρ ∂μ₁ = _
    rw [MeasureTheory.integral_integral_swap (hFi ρ)]
    have huniv : {x : Icc a b | x.val ∈ Icc a b} = Set.univ := by ext x; simp
    rw [huniv, Measure.restrict_univ, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hSt : MeasurableSet {t : ℝ | x.val ∈ Icc a t} :=
      hSm.preimage (measurable_id.prodMk measurable_const)
    have hFx : (fun t ↦ F t x) =
        {t : ℝ | x.val ∈ Icc a t}.indicator (fun t ↦ vp t * y x.val) := rfl
    dsimp only; rw [hFx, integral_indicator hSt, Measure.restrict_restrict hSt, Set.inter_comm]
    have hset : Ioc a b ∩ {t : ℝ | x.val ∈ Icc a t} =ᵐ[volume] Ioc x.val b := by
      rcases x.property.1.eq_or_lt with hxa | hax
      · rw [show Ioc a b ∩ {t : ℝ | x.val ∈ Icc a t} = Ioc x.val b from by
          rw [← hxa]; ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl, h.1.le⟩⟩]
      · rw [show Ioc a b ∩ {t : ℝ | x.val ∈ Icc a t} = Icc x.val b from by
          ext t; exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h2, h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨hax.trans_le h1, h2⟩, x.property.1, h1⟩⟩]; exact Ioc_ae_eq_Icc.symm
    have hset_int : ∫ t in Ioc a b ∩ {t : ℝ | x.val ∈ Icc a t}, vp t * y x.val =
        ∫ t in x.val..b, vp t * y x.val := by
      rw [setIntegral_congr_set hset, intervalIntegral.integral_of_le x.property.2]
    rw [hset_int, intervalIntegral.integral_mul_const]
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab v.val
      x ⟨b, right_mem_Icc.2 hab.le⟩
    have hvb : TauCeti.W1p.intervalRepresentativeL hab v.val ⟨b, right_mem_Icc.2 hab.le⟩ = 0 :=
      h10RepL_right hab v
    have hvx : vr x.val = TauCeti.W1p.intervalRepresentativeL hab v.val x := by
      dsimp only [vr]
      rw [Set.projIcc_of_mem hab.le x.property, h10RepL_apply]
    rw [hvb, zero_sub] at hftc
    change (∫ t in x.val..b, vp t) * y x.val = -(y x.val * vr x.val)
    rw [hftc, hvx]; ring
  have hp := hpart μ.toSignedMeasure.toJordanDecomposition.posPart
  have hn := hpart μ.toSignedMeasure.toJordanDecomposition.negPart
  have hip : IntervalIntegrable
      (fun t ↦ (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val
        ∂μ.toSignedMeasure.toJordanDecomposition.posPart) * vp t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine ((hFi μ.toSignedMeasure.toJordanDecomposition.posPart).integral_prod_left).congr
      (ae_of_all _ fun t ↦ ?_)
    have hSx : MeasurableSet {x : Icc a b | x.val ∈ Icc a t} :=
      hSm.preimage (measurable_const.prodMk measurable_id)
    dsimp only; rw [← integral_mul_const, ← integral_indicator hSx]; congr 1; ext x
    simp only [F, Function.uncurry_apply_pair, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hin : IntervalIntegrable
      (fun t ↦ (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val
        ∂μ.toSignedMeasure.toJordanDecomposition.negPart) * vp t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine ((hFi μ.toSignedMeasure.toJordanDecomposition.negPart).integral_prod_left).congr
      (ae_of_all _ fun t ↦ ?_)
    have hSx : MeasurableSet {x : Icc a b | x.val ∈ Icc a t} :=
      hSm.preimage (measurable_const.prodMk measurable_id)
    dsimp only; rw [← integral_mul_const, ← integral_indicator hSx]; congr 1; ext x
    simp only [F, Function.uncurry_apply_pair, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have heq : (fun t ↦ mdeIntegral μ y (Icc a t) * vp t) =
      fun t ↦ (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val
        ∂μ.toSignedMeasure.toJordanDecomposition.posPart) * vp t -
      (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val
        ∂μ.toSignedMeasure.toJordanDecomposition.negPart) * vp t := by
    ext t; simp [mdeIntegral_def, sub_mul]
  change ∫ t in a..b, mdeIntegral μ y (Icc a t) * vp t =
    -mdeIntegral μ (fun s ↦ y s * vr s) (Icc a b)
  rw [heq, intervalIntegral.integral_sub hip hin, hp, hn, mdeIntegral_def]; ring

private lemma intervalIntegrable_mdeIntegral_mul (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {y : ℝ → ℝ} (hy : ContinuousOn y (Icc a b)) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ mdeIntegral μ y (Icc a t) * g t) volume a b := by
  let μ₁ : Measure ℝ := volume.restrict (Ioc a b)
  have hg_int : Integrable g μ₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hg
  have hSm : MeasurableSet {p : ℝ × Icc a b | p.2.val ∈ Icc a p.1} :=
    (measurableSet_le measurable_const (measurable_subtypeVal.comp measurable_snd)).inter
      (measurableSet_le (measurable_subtypeVal.comp measurable_snd) measurable_fst)
  have hpart (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
      IntervalIntegrable
        (fun t ↦ (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val ∂ρ) * g t) volume a b := by
    have hFi : Integrable (Function.uncurry fun t (x : Icc a b) ↦
        {p : ℝ × Icc a b | p.2.val ∈ Icc a p.1}.indicator (fun p ↦ g p.1 * y p.2.val) (t, x))
        (μ₁.prod ρ) :=
      (hg_int.mul_prod (Continuous.integrable_of_hasCompactSupport
        (hy.comp_continuous continuous_subtypeVal fun x ↦ x.property)
        (HasCompactSupport.of_compactSpace _))).indicator hSm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine hFi.integral_prod_left.congr (ae_of_all _ fun t ↦ ?_)
    have hSx : MeasurableSet {x : Icc a b | x.val ∈ Icc a t} :=
      hSm.preimage (measurable_const.prodMk measurable_id)
    dsimp only; rw [← integral_mul_const, ← integral_indicator hSx]; congr 1; ext x
    dsimp only [Function.uncurry]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have heq : (fun t ↦ mdeIntegral μ y (Icc a t) * g t) =
      fun t ↦ (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val
        ∂μ.toSignedMeasure.toJordanDecomposition.posPart) * g t -
      (∫ x in {x : Icc a b | x.val ∈ Icc a t}, y x.val
        ∂μ.toSignedMeasure.toJordanDecomposition.negPart) * g t := by
    ext t; simp [mdeIntegral_def, sub_mul]
  rw [heq]
  exact (hpart μ.toSignedMeasure.toJordanDecomposition.posPart).sub
    (hpart μ.toSignedMeasure.toJordanDecomposition.negPart)

/-- **MDE solution to weak variational solution**: any Dirichlet MDE solution
`d y• + y dμ = 0`, `y(a) = y(b) = 0`, represents a weak solution `u ∈ H₀¹(a, b)` of
`sturmForm hab μ u v = 0` for all `v ∈ H₀¹(a, b)`. -/
theorem sturmForm_eq_zero_of_isMeasureDiffEqSol (hab : a < b)
    {μ : RadonSignedMeasure (Icc a b)} {y dy : ℝ → ℝ} {z₀ : ℝ}
    (hsol : IsMeasureDiffEqSol a b μ 0 y dy 0 z₀) (hyb : y b = 0) :
    ∃ u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, h10RepL hab u t = y t.val) ∧
      (∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2, sturmForm hab μ u v = 0) := by
  obtain ⟨u_top, huv, hug⟩ := exists_w1p_top_of_isMeasureDiffEqSol hab.le hsol
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  let u₂ : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.ofExponentLE (by norm_num : (2 : ℝ≥0∞) ≤ ⊤) u_top
  have huv₂ : TauCeti.W1p.value u₂ =ᵐ[volume.restrict (Ioo a b)] y :=
    (TauCeti.W1p.coeFn_value_ofExponentLE (by norm_num) u_top).eventuallyEq.trans huv
  have hug₂ : TauCeti.W1p.gradient u₂ =ᵐ[volume.restrict (Ioo a b)] dy :=
    (TauCeti.W1p.coeFn_gradient_ofExponentLE (by norm_num) u_top).eventuallyEq.trans hug
  let yC : C(Icc a b, ℝ) := ⟨fun x ↦ y x.val,
    hsol.continuousOn_y.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hab u₂ = yC := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff hab u₂ yC]
    filter_upwards [huv₂, ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa [yC, Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self hm)] using ht
  have htr : TauCeti.W1p.intervalTraceL hab u₂ = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    exact Prod.ext (hsol.y_eq (left_mem_Icc.2 hab.le) |>.trans (by simp)) hyb
  have hum : u₂ ∈ TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hab u₂).2 htr
  let u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := ⟨u₂, hum⟩
  refine ⟨u, fun t ↦ ?_, fun v ↦ ?_⟩
  · rw [h10RepL_apply]
    exact congrArg (fun f : C(Icc a b, ℝ) ↦ f t) hrep
  rw [sturmForm_def, inner_gradient_eq_intervalIntegral hab u v]
  have hgrad_congr : ∫ t in a..b, TauCeti.W1p.gradient u.val t *
        TauCeti.W1p.gradient v.val t =
      ∫ t in a..b, (z₀ - mdeIntegral μ y (Icc a t)) *
        TauCeti.W1p.gradient v.val t := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hug₂] with t ht hmem
    have hdy := hsol.dy_eq (Ioo_subset_Ioc_self hmem)
    simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero] at hdy
    rw [ht hmem, hdy]
  have hfub := intervalIntegral_mdeIntegral_mul_gradient_eq hab μ hsol.continuousOn_y v
  have hv_ii : IntervalIntegrable (fun t ↦ TauCeti.W1p.gradient v.val t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp (TauCeti.W1p.gradient v.val)).integrable one_le_two)
  have hz_ii : IntervalIntegrable (fun t ↦ z₀ * TauCeti.W1p.gradient v.val t) volume a b :=
    hv_ii.const_mul z₀
  have hmde_ii : IntervalIntegrable
      (fun t ↦ mdeIntegral μ y (Icc a t) * TauCeti.W1p.gradient v.val t) volume a b :=
    intervalIntegrable_mdeIntegral_mul hab μ hsol.continuousOn_y hv_ii
  have hz_int : ∫ t in a..b, z₀ * TauCeti.W1p.gradient v.val t = 0 := by
    rw [intervalIntegral.integral_const_mul,
      TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab v.val
        ⟨a, left_mem_Icc.2 hab.le⟩ ⟨b, right_mem_Icc.2 hab.le⟩]
    have hva : TauCeti.W1p.intervalRepresentativeL hab v.val ⟨a, left_mem_Icc.2 hab.le⟩ = 0 :=
      h10RepL_left hab v
    have hvb : TauCeti.W1p.intervalRepresentativeL hab v.val ⟨b, right_mem_Icc.2 hab.le⟩ = 0 :=
      h10RepL_right hab v
    rw [hva, hvb]; ring
  have hmde_eq : mdeIntegral μ (fun s ↦ y s * h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b) =
      mdeIntegral μ (fun s ↦ h10RepL hab u (Set.projIcc a b hab.le s) *
        h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b) :=
    mdeIntegral_congr_Icc μ (fun s hs ↦ by
      rw [Set.projIcc_of_mem hab.le hs]
      have hsu : h10RepL hab u ⟨s, hs⟩ = y s := by
        rw [h10RepL_apply]
        exact congrArg (fun f : C(Icc a b, ℝ) ↦ f ⟨s, hs⟩) hrep
      rw [hsu]) (Icc a b)
  calc (∫ t in a..b, TauCeti.W1p.gradient u.val t * TauCeti.W1p.gradient v.val t) -
        mdeIntegral μ (fun s ↦ h10RepL hab u (Set.projIcc a b hab.le s) *
          h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b)
      = (∫ t in a..b, z₀ * TauCeti.W1p.gradient v.val t -
          mdeIntegral μ y (Icc a t) * TauCeti.W1p.gradient v.val t) -
          mdeIntegral μ (fun s ↦ y s * h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b) := by
          rw [hgrad_congr, hmde_eq]; congr 1
          exact intervalIntegral.integral_congr fun t _ ↦ by ring
    _ = (0 - (-mdeIntegral μ (fun s ↦ y s * h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b))) -
          mdeIntegral μ (fun s ↦ y s * h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b) := by
          rw [intervalIntegral.integral_sub hz_ii hmde_ii, hz_int, hfub]
    _ = 0 := by ring

private lemma exists_h10_of_testFunction (hab : a < b)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo a b) :
    ∃ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      TauCeti.W1p.gradient v.val =ᵐ[volume.restrict (Ioo a b)] deriv ψ := by
  have hψc : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
  let φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ) := ⟨ψ, hψ, hψc, hψs⟩
  let v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  refine ⟨v, ?_⟩
  have hv_rep : ∀ t ∈ Icc a b, h10RepL hab v (Set.projIcc a b hab.le t) = ψ t := by
    let ψC : C(Icc a b, ℝ) := ⟨fun x ↦ ψ x.val, hψ.continuous.comp continuous_subtypeVal⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL hab v.val = ψC := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff hab v.val ψC]
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
        (Omega := (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (p := 2) φ,
        ae_restrict_mem measurableSet_Ioo] with t ht hm
      rw [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self hm)]
      exact ht
    intro t ht
    rw [Set.projIcc_of_mem hab.le ht, h10RepL_apply, hrep]; rfl
  have hrep_ae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab v.val
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (fun s ↦ h10RepL hab v (Set.projIcc a b hab.le s))
        (TauCeti.W1p.gradient v.val t) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hrep_ae] with t ht hm
    exact ht (by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self hm)
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with t hdt hm
  have h_eq : (fun s ↦ h10RepL hab v (Set.projIcc a b hab.le s)) =ᶠ[𝓝 t] ψ := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with s hs
    exact hv_rep s (Ioo_subset_Icc_self hs)
  exact ((hdt.congr_of_eventuallyEq h_eq.symm).deriv).symm

private lemma integral_deriv_smul_gradient_add_mdeIntegral_eq_zero (hab : a < b)
    {μ : RadonSignedMeasure (Icc a b)}
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2, sturmForm hab μ u v = 0)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo a b) :
    ∫ x, deriv ψ x • (TauCeti.W1p.gradient u.val x +
      mdeIntegral μ (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)) (Icc a x)) = 0 := by
  let y : ℝ → ℝ := fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)
  let F : ℝ → ℝ := fun t ↦ TauCeti.W1p.gradient u.val t + mdeIntegral μ y (Icc a t)
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  have hy_c : ContinuousOn y (Icc a b) :=
    ((h10RepL hab u).continuous.comp continuous_projIcc).continuousOn
  obtain ⟨v, hv_grad_ae⟩ := exists_h10_of_testFunction hab ψ hψ hψs
  have huv0 := hu v
  rw [sturmForm_def, inner_gradient_eq_intervalIntegral hab u v] at huv0
  have hfub := intervalIntegral_mdeIntegral_mul_gradient_eq hab μ hy_c v
  have hmde_congr : mdeIntegral μ (fun s ↦ h10RepL hab u (Set.projIcc a b hab.le s) *
        h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b) =
      mdeIntegral μ (fun s ↦ y s * h10RepL hab v (Set.projIcc a b hab.le s)) (Icc a b) := rfl
  rw [hmde_congr] at huv0
  have h_int_eq : ∫ t in a..b, F t * deriv ψ t = 0 := by
    have hsub_ae : (fun t ↦ TauCeti.W1p.gradient u.val t * TauCeti.W1p.gradient v.val t +
          mdeIntegral μ y (Icc a t) * TauCeti.W1p.gradient v.val t) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ F t * deriv ψ t := by
      filter_upwards [hv_grad_ae] with t ht
      dsimp only [F]; rw [ht, add_mul]
    have hug_vg_ii : IntervalIntegrable
        (fun t ↦ TauCeti.W1p.gradient u.val t * TauCeti.W1p.gradient v.val t) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp (TauCeti.W1p.gradient u.val)).integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient v.val)))
    have hmde_vg_ii : IntervalIntegrable
        (fun t ↦ mdeIntegral μ y (Icc a t) * TauCeti.W1p.gradient v.val t) volume a b :=
      intervalIntegrable_mdeIntegral_mul hab μ hy_c
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
          ((Lp.memLp (TauCeti.W1p.gradient v.val)).integrable one_le_two))
    have hcongr_int : ∫ t in a..b, F t * deriv ψ t =
        ∫ t in a..b, TauCeti.W1p.gradient u.val t * TauCeti.W1p.gradient v.val t +
          mdeIntegral μ y (Icc a t) * TauCeti.W1p.gradient v.val t := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).1 hsub_ae)).symm
    rw [hcongr_int, intervalIntegral.integral_add hug_vg_ii hmde_vg_ii, hfub, ← sub_eq_add_neg]
    exact huv0
  have hsupp : ∀ x ∉ Ioo a b, deriv ψ x • F x = 0 := fun x hx ↦ by
    have hdx : deriv ψ x = 0 := by
      by_contra hne
      exact hx (hψs (support_deriv_subset hne))
    rw [hdx, zero_smul]
  change ∫ x, deriv ψ x • F x = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hsupp x (fun h ↦ hx (Ioo_subset_Ioc_self h)),
    ← intervalIntegral.integral_of_le hab.le,
    show (fun x ↦ deriv ψ x • F x) = fun x ↦ F x * deriv ψ x from
      funext fun x ↦ by rw [smul_eq_mul, mul_comm]]
  exact h_int_eq

/-- **Weak variational solution to MDE solution**: any `u ∈ H₀¹(a, b)` satisfying
`sturmForm hab μ u v = 0` for all `v ∈ H₀¹(a, b)` yields an MDE solution
`IsMeasureDiffEqSol a b μ 0 y dy 0 z₀` for its continuous representative `y = h10RepL hab u` with
`y(a) = y(b) = 0` and `u ≠ 0 ↔ z₀ ≠ 0`. -/
theorem isMeasureDiffEqSol_of_forall_sturmForm_eq (hab : a < b)
    {μ : RadonSignedMeasure (Icc a b)}
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2, sturmForm hab μ u v = 0) :
    ∃ z₀ : ℝ, ∃ dy : ℝ → ℝ,
      IsMeasureDiffEqSol a b μ 0 (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)) dy 0 z₀ ∧
      dy =ᵐ[volume.restrict (Ioo a b)]
        TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∧
      (u ≠ 0 ↔ z₀ ≠ 0) := by
  let y : ℝ → ℝ := fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  have hy_c : ContinuousOn y (Icc a b) :=
    ((h10RepL hab u).continuous.comp continuous_projIcc).continuousOn
  have hmde_ii : IntervalIntegrable (fun t ↦ mdeIntegral μ y (Icc a t)) volume a b := by
    simpa only [mul_one] using
      intervalIntegrable_mdeIntegral_mul hab μ hy_c (intervalIntegrable_const (c := (1 : ℝ)))
  have hgrad_ii : IntervalIntegrable (fun t ↦ TauCeti.W1p.gradient u.val t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp (TauCeti.W1p.gradient u.val)).integrable one_le_two)
  let F : ℝ → ℝ := fun t ↦ TauCeti.W1p.gradient u.val t + mdeIntegral μ y (Icc a t)
  have hF_loc : LocallyIntegrableOn F (Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (hgrad_ii.add hmde_ii)).locallyIntegrableOn
  have hF_orth : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv ψ x • F x = 0 :=
    integral_deriv_smul_gradient_add_mdeIntegral_eq_zero hab hu
  obtain ⟨z₀, hz₀⟩ := hF_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hF_orth
  let dy : ℝ → ℝ := fun t ↦ if t ≤ a then z₀ else z₀ - mdeIntegral μ y (Icc a t)
  have hdy_ae : dy =ᵐ[volume.restrict (Ioo a b)]
      TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
    filter_upwards [hz₀, ae_restrict_mem measurableSet_Ioo] with t ht hm
    dsimp only [dy, F] at ht ⊢
    split_ifs with hle
    · exact absurd hle (not_le.2 hm.1)
    · linarith
  have hsol : IsMeasureDiffEqSol a b μ 0 y dy 0 z₀ := by
    refine ⟨hy_c, IntervalIntegrable.zero, fun t ht ↦ ?_, by simp [dy], fun t ht ↦ ?_⟩
    · have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u.val
        ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
      have hua : TauCeti.W1p.intervalRepresentativeL hab u.val ⟨a, left_mem_Icc.2 hab.le⟩ = 0 :=
        h10RepL_left hab u
      have hut : y t = TauCeti.W1p.intervalRepresentativeL hab u.val ⟨t, ht⟩ := by
        dsimp only [y]; rw [Set.projIcc_of_mem hab.le ht, h10RepL_apply]
      rw [hua, sub_zero, ← hut] at hftc
      rw [zero_add, ← hftc]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      have hne_b : ∀ᵐ s ∂volume, s ≠ b := ae_iff.2 (by simp)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hdy_ae, hne_b] with s hs hsb hmem
      exact (hs ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans ht.2) hsb⟩).symm
    · dsimp only [dy]
      split_ifs with hle
      · exact absurd hle (not_le.2 ht.1)
      · simp
  refine ⟨z₀, dy, hsol, hdy_ae, ?_⟩
  constructor
  · intro hune hz0
    subst hz0
    have hy0 := eqOn_zero_of_isMeasureDiffEqSol_zero_at hab.le hsol (left_mem_Icc.2 hab.le)
      (by dsimp only [y]; rw [Set.projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), h10RepL_left])
      (by simp [dy])
    exact hune (h10RepL_injective hab (ContinuousMap.ext fun t ↦ by
      have := hy0.1 t.property; simpa [y, Set.projIcc_of_mem hab.le t.property] using this))
  · intro hz0 hu0
    subst hu0
    have hy0 : y = 0 := funext fun t ↦ by simp [y]
    have hgrad0 : (TauCeti.W1p.gradient ((0 : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2).val) :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] 0 := by
      rw [Submodule.coe_zero, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    have hzero : (fun _ : ℝ ↦ z₀) =ᵐ[volume.restrict (Ioo a b)] 0 := by
      filter_upwards [hdy_ae, hgrad0, ae_restrict_mem measurableSet_Ioo] with t ht hg hm
      have hd0 : dy t = z₀ := by
        dsimp only [dy]
        split_ifs with hle
        · exact absurd hle (not_le.2 hm.1)
        · simp [hy0]
      dsimp only [Pi.zero_apply] at hg ⊢; linarith
    have : (ae (volume.restrict (Ioo a b))).NeBot :=
      MeasureTheory.ae_neBot.2 (mt Measure.restrict_eq_zero.1 (by simp [Real.volume_Ioo, hab]))
    obtain ⟨_, hmem⟩ := (hzero.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact hz0 hmem.1

/-- Equivalence between the weak variational eigenvalue equation and the homogeneous Dirichlet MDE
`d y• + y d(μ + lam • lebesgueIcc a b) = 0`, `y(a) = y(b) = 0`. -/
theorem sturmForm_eigenvalue_iff_isMeasureDiffEqSol (hab : a < b)
    (μ : RadonSignedMeasure (Icc a b)) (lam : ℝ)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v = lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) ↔
      ∃ z₀ : ℝ, ∃ dy : ℝ → ℝ,
        IsMeasureDiffEqSol a b (μ + lam • lebesgueIcc a b) 0
          (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)) dy 0 z₀ ∧
        dy =ᵐ[volume.restrict (Ioo a b)]
          TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∧
        (u ≠ 0 ↔ z₀ ≠ 0) := by
  constructor
  · intro huv
    refine isMeasureDiffEqSol_of_forall_sturmForm_eq hab fun v ↦ ?_
    rw [sturmForm_add_smul_lebesgueIcc hab μ lam u v, huv v, sub_self]
  · rintro ⟨z₀, dy, hsol, _, _⟩ v
    have hyb : h10RepL hab u (Set.projIcc a b hab.le b) = 0 := by
      rw [Set.projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
      exact h10RepL_right hab u
    obtain ⟨w, hwy, hw_weak⟩ := sturmForm_eq_zero_of_isMeasureDiffEqSol hab hsol hyb
    have huw : u = w := h10RepL_injective hab (ContinuousMap.ext fun t ↦ by
      rw [hwy t, Set.projIcc_of_mem hab.le t.property])
    rw [huw]
    have h0 := hw_weak v
    rwa [sturmForm_add_smul_lebesgueIcc hab μ lam w v, sub_eq_zero] at h0

/-- Concrete Dirichlet sine witness on `[0, 1]` with `μ = 0`: `y(t) = sin (π t)` belongs to
`H₀¹(0, 1)` and satisfies the weak eigenvalue equation with `λ = π²`. -/
theorem sturmForm_sine_groundState_witness :
    ∃ u : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      u ≠ 0 ∧ (∀ t : Icc (0 : ℝ) 1, h10RepL zero_lt_one u t = Real.sin (Real.pi * t.val)) ∧
      ∀ v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        sturmForm zero_lt_one (0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) u v =
          Real.pi ^ 2 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ := by
  let y : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t)
  let dy : ℝ → ℝ := fun t ↦ Real.pi * Real.cos (Real.pi * t)
  have hy_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (dy t) (Icc (0 : ℝ) 1) t := fun t _ ↦
    ((((Real.hasDerivAt_sin (Real.pi * t)).scomp t
      ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv (by ring)).hasDerivWithinAt)
  have hdy_c : ContinuousOn dy (Icc (0 : ℝ) 1) := Continuous.continuousOn (by fun_prop)
  have hdy_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt dy (0 - Real.pi ^ 2 * y t) t := fun t _ ↦
    (((Real.hasDerivAt_cos (Real.pi * t)).scomp t
      ((hasDerivAt_id t).const_mul Real.pi)).const_mul Real.pi).congr_deriv (by dsimp [y]; ring)
  have hq : IntegrableOn (fun _ : ℝ ↦ Real.pi ^ 2) (Icc (0 : ℝ) 1) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hsol_q := isMeasureDiffEqSol_of_classical zero_le_one hq IntervalIntegrable.zero
    hy_d hdy_c hdy_d
  have hmu : radonSignedMeasureOfIntegrable hq =
      (0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) + Real.pi ^ 2 • lebesgueIcc 0 1 := by
    ext s hs
    change (radonSignedMeasureOfIntegrable hq) s =
      (((0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) + Real.pi ^ 2 • lebesgueIcc 0 1) s)
    rw [zero_add, RadonSignedMeasure.smul_apply, lebesgueIcc_def,
      radonSignedMeasureOfIntegrable_apply hq hs, radonSignedMeasureOfIntegrable_apply _ hs,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]; ring
  have hsol : IsMeasureDiffEqSol 0 1 ((0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) +
      Real.pi ^ 2 • lebesgueIcc 0 1) 0 y dy 0 Real.pi := by
    rw [← hmu]
    simpa [y, dy] using hsol_q
  obtain ⟨u, huy, hu_weak⟩ := sturmForm_eq_zero_of_isMeasureDiffEqSol zero_lt_one hsol
    (by simp [y])
  refine ⟨u, fun hu0 ↦ ?_, huy, fun v ↦ ?_⟩
  · have h := huy ⟨1 / 2, by constructor <;> norm_num⟩
    rw [hu0, map_zero, zero_apply] at h
    dsimp only [y] at h
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h
    exact one_ne_zero h.symm
  · have h0 := hu_weak v
    rwa [sturmForm_add_smul_lebesgueIcc zero_lt_one _ _ u v, sub_eq_zero] at h0

end WeakToMDE

end ODE

