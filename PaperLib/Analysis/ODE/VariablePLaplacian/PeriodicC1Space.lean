/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# The Banach Space of `T`-Periodic `C¹` Functions on `[0, T]`

This module constructs the Banach space
`C_T¹ = {v ∈ C¹([0, T]; ℝ) | v(0) = v(T) and v'(0) = v'(T)}` equipped with the
`C¹`-norm `‖v‖₁ = ‖v‖_∞ + ‖v'‖_∞`, together with its calculus interface, constant-function
embedding, rank-one projection `P`, and Arzelà–Ascoli compactness criterion.

An element `u : PaperLib.ODE.PeriodicC1 T` bundles a pair `(toFun, derivFun)` of continuous maps on
`Set.Icc (0 : ℝ) T` satisfying the fundamental theorem of calculus relation
`toFun t = toFun 0 + ∫ s in 0..t, Set.IccExtend hT derivFun s` and the periodic boundary
conditions `toFun 0 = toFun T` and `derivFun 0 = derivFun T` whenever `0 ≤ T`.

## Main declarations

* `PaperLib.ODE.PeriodicC1`: the structure of `T`-periodic `C¹` functions on `[0, T]`, with
  `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace`
  instances, and norm `‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖`.
* `PaperLib.ODE.PeriodicC1.val`, `PaperLib.ODE.PeriodicC1.derivVal`: continuous clamped extensions
  to `ℝ`, together with `hasDerivWithinAt_val`, `hasDerivAt_val`, `contDiffOn_val`,
  `integral_derivVal_eq_zero`, `ext_toFun`, `ofHasDerivWithinAt`, and `ofIntegral`.
* `PaperLib.ODE.PeriodicC1.const`, `PaperLib.ODE.PeriodicC1.constCLM`,
  `PaperLib.ODE.PeriodicC1.evalZero`, `PaperLib.ODE.PeriodicC1.projP`: constant embedding,
  evaluation at `0`, and rank-one projection `P u = const T (u(0))`, together with
  `isCompact_closure_projP_image` and preimage lemmas for `const T`.
* `PaperLib.ODE.PeriodicC1.isCompact_closure_of_equicontinuous`: Arzelà–Ascoli relative compactness
  criterion in `PeriodicC1 T` from bounded initial values, uniformly bounded derivatives, and
  equicontinuous derivatives.
* `PaperLib.ODE.PeriodicC1.constWitness`, `PaperLib.ODE.PeriodicC1.sinWitness`: concrete constant
  and nonconstant witnesses on `[0, 1]`.

## References

* Petru Jebelean, Jean Mawhin, Calin Serban, *Periodic solutions for p(t)-Lienard equations with
  a singular nonlinearity of attractive type*, arXiv:2506.04927 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace PaperLib.ODE

/-! ### 1. Definition and Algebraic Structure -/

/-- The space `C_T¹` of `T`-periodic `C¹` real-valued functions on `[0, T]`, represented by a
continuous function `toFun` and its continuous derivative `derivFun` linked via the fundamental
theorem of calculus and satisfying `v(0) = v(T)` and `v'(0) = v'(T)` whenever `0 ≤ T`. -/
@[ext]
structure PeriodicC1 (T : ℝ) where
  /-- The underlying continuous function on `[0, T]`. -/
  toFun : C(Set.Icc (0 : ℝ) T, ℝ)
  /-- The continuous first derivative on `[0, T]`. -/
  derivFun : C(Set.Icc (0 : ℝ) T, ℝ)
  /-- Fundamental theorem of calculus linking `toFun` and `derivFun` on `[0, T]`. -/
  eq_add_integral' : ∀ (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T),
    toFun t = toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ +
      ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT derivFun s
  /-- Periodic boundary condition `v(0) = v(T)`. -/
  periodic_val' : ∀ hT : 0 ≤ T,
    toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ = toFun ⟨T, Set.right_mem_Icc.mpr hT⟩
  /-- Periodic derivative boundary condition `v'(0) = v'(T)`. -/
  periodic_deriv' : ∀ hT : 0 ≤ T,
    derivFun ⟨0, Set.left_mem_Icc.mpr hT⟩ = derivFun ⟨T, Set.right_mem_Icc.mpr hT⟩

namespace PeriodicC1

private lemma intervalIntegrable_iccExtend {T : ℝ} (hT : 0 ≤ T)
    (w : C(Set.Icc (0 : ℝ) T, ℝ)) (a b : ℝ) :
    IntervalIntegrable (Set.IccExtend hT w) volume a b :=
  (continuous_IccExtend_iff.mpr w.continuous).intervalIntegrable a b

private lemma integral_iccExtend_zero {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Set.IccExtend hT (0 : Set.Icc (0 : ℝ) T → ℝ) s = 0 := by
  have h0 : (fun s ↦ Set.IccExtend hT (0 : Set.Icc (0 : ℝ) T → ℝ) s) = fun _ ↦ (0 : ℝ) := rfl
  rw [h0, intervalIntegral.integral_zero]

private lemma norm_integral_iccExtend_sub_le {T : ℝ} (hT : 0 ≤ T)
    (f g : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    |∫ s in (0 : ℝ)..t.val, (Set.IccExtend hT f s - Set.IccExtend hT g s)| ≤
      dist f g * t.val := by
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t.val,
      ‖Set.IccExtend hT f s - Set.IccExtend hT g s‖ ≤ dist f g := fun s _ ↦ by
    rw [dist_eq_norm]
    exact (f - g).norm_coe_le_norm (Set.projIcc 0 T hT s)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.property.1] at hint

private lemma tendsto_eval_at {T : ℝ} {f : ℕ → C(Set.Icc (0 : ℝ) T, ℝ)}
    {f₀ : C(Set.Icc (0 : ℝ) T, ℝ)} (hf : Tendsto f atTop (𝓝 f₀))
    (t : Set.Icc (0 : ℝ) T) : Tendsto (fun n ↦ f n t) atTop (𝓝 (f₀ t)) :=
  (continuous_eval_const t).continuousAt.tendsto.comp hf

private lemma eq_of_tendsto_endpoint {T : ℝ} {f : ℕ → C(Set.Icc (0 : ℝ) T, ℝ)}
    {f₀ : C(Set.Icc (0 : ℝ) T, ℝ)} (hf : Tendsto f atTop (𝓝 f₀)) {a b : Set.Icc (0 : ℝ) T}
    (hseq : ∀ n, f n a = f n b) : f₀ a = f₀ b := by
  have ha := tendsto_eval_at hf a
  rw [show (fun n ↦ f n a) = fun n ↦ f n b from funext hseq] at ha
  exact tendsto_nhds_unique ha (tendsto_eval_at hf b)

section Algebra

variable {T : ℝ}

/-- Zero element of `PeriodicC1 T`. -/
instance instZero : Zero (PeriodicC1 T) where
  zero :=
    { toFun := 0
      derivFun := 0
      eq_add_integral' := fun hT t ↦ by simp [integral_iccExtend_zero hT t.val]
      periodic_val' := fun _ ↦ rfl
      periodic_deriv' := fun _ ↦ rfl }

/-- Addition in `PeriodicC1 T`. -/
instance instAdd : Add (PeriodicC1 T) where
  add u v :=
    { toFun := u.toFun + v.toFun
      derivFun := u.derivFun + v.derivFun
      eq_add_integral' := fun hT t ↦ by
        have h1 : (fun s ↦ Set.IccExtend hT (u.derivFun + v.derivFun) s) =
            fun s ↦ Set.IccExtend hT u.derivFun s + Set.IccExtend hT v.derivFun s := rfl
        rw [add_apply, add_apply, h1,
          intervalIntegral.integral_add
            (intervalIntegrable_iccExtend hT u.derivFun 0 t.val)
            (intervalIntegrable_iccExtend hT v.derivFun 0 t.val),
          u.eq_add_integral' hT t, v.eq_add_integral' hT t]
        ring
      periodic_val' := fun hT ↦ by simp [u.periodic_val' hT, v.periodic_val' hT]
      periodic_deriv' := fun hT ↦ by simp [u.periodic_deriv' hT, v.periodic_deriv' hT] }

/-- Negation in `PeriodicC1 T`. -/
instance instNeg : Neg (PeriodicC1 T) where
  neg u :=
    { toFun := -u.toFun
      derivFun := -u.derivFun
      eq_add_integral' := fun hT t ↦ by
        have h1 : (fun s ↦ Set.IccExtend hT (-u.derivFun) s) =
            fun s ↦ -Set.IccExtend hT u.derivFun s := rfl
        rw [neg_apply, neg_apply, h1,
          intervalIntegral.integral_neg, u.eq_add_integral' hT t]
        ring
      periodic_val' := fun hT ↦ by simp [u.periodic_val' hT]
      periodic_deriv' := fun hT ↦ by simp [u.periodic_deriv' hT] }

/-- Subtraction in `PeriodicC1 T`. -/
instance instSub : Sub (PeriodicC1 T) where
  sub u v :=
    { toFun := u.toFun - v.toFun
      derivFun := u.derivFun - v.derivFun
      eq_add_integral' := fun hT t ↦ by
        have h1 : (fun s ↦ Set.IccExtend hT (u.derivFun - v.derivFun) s) =
            fun s ↦ Set.IccExtend hT u.derivFun s - Set.IccExtend hT v.derivFun s := rfl
        rw [sub_apply, sub_apply, h1,
          intervalIntegral.integral_sub
            (intervalIntegrable_iccExtend hT u.derivFun 0 t.val)
            (intervalIntegrable_iccExtend hT v.derivFun 0 t.val),
          u.eq_add_integral' hT t, v.eq_add_integral' hT t]
        ring
      periodic_val' := fun hT ↦ by simp [u.periodic_val' hT, v.periodic_val' hT]
      periodic_deriv' := fun hT ↦ by simp [u.periodic_deriv' hT, v.periodic_deriv' hT] }

/-- Scalar multiplication by `ℝ` in `PeriodicC1 T`. -/
instance instSMul : SMul ℝ (PeriodicC1 T) where
  smul c u :=
    { toFun := c • u.toFun
      derivFun := c • u.derivFun
      eq_add_integral' := fun hT t ↦ by
        have h1 : (fun s ↦ Set.IccExtend hT (c • u.derivFun) s) =
            fun s ↦ c * Set.IccExtend hT u.derivFun s := rfl
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h1,
          intervalIntegral.integral_const_mul, u.eq_add_integral' hT t]
        ring
      periodic_val' := fun hT ↦ by simp [u.periodic_val' hT]
      periodic_deriv' := fun hT ↦ by simp [u.periodic_deriv' hT] }

@[simp] theorem toFun_zero : (0 : PeriodicC1 T).toFun = 0 := rfl

@[simp] theorem derivFun_zero : (0 : PeriodicC1 T).derivFun = 0 := rfl

@[simp] theorem toFun_add (u v : PeriodicC1 T) : (u + v).toFun = u.toFun + v.toFun := rfl

@[simp] theorem derivFun_add (u v : PeriodicC1 T) :
    (u + v).derivFun = u.derivFun + v.derivFun := rfl

@[simp] theorem toFun_neg (u : PeriodicC1 T) : (-u).toFun = -u.toFun := rfl

@[simp] theorem derivFun_neg (u : PeriodicC1 T) : (-u).derivFun = -u.derivFun := rfl

@[simp] theorem toFun_sub (u v : PeriodicC1 T) : (u - v).toFun = u.toFun - v.toFun := rfl

@[simp] theorem derivFun_sub (u v : PeriodicC1 T) :
    (u - v).derivFun = u.derivFun - v.derivFun := rfl

@[simp] theorem toFun_smul (c : ℝ) (u : PeriodicC1 T) : (c • u).toFun = c • u.toFun := rfl

@[simp] theorem derivFun_smul (c : ℝ) (u : PeriodicC1 T) :
    (c • u).derivFun = c • u.derivFun := rfl

/-- Additive commutative group structure on `PeriodicC1 T`. -/
instance instAddCommGroup : AddCommGroup (PeriodicC1 T) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]

/-- Real vector space structure on `PeriodicC1 T`. -/
instance instModule : Module ℝ (PeriodicC1 T) where
  one_smul u := by ext <;> simp
  mul_smul a b u := by ext <;> simp [mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a u v := by ext <;> simp [smul_add]
  add_smul a b u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

end Algebra

/-! ### 2. Norm, Metric, and Completeness (Banach Space Structure) -/

section Banach

variable {T : ℝ}

/-- The `C¹` norm `‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖` on `PeriodicC1 T`. -/
noncomputable instance instNorm : Norm (PeriodicC1 T) where
  norm u := ‖u.toFun‖ + ‖u.derivFun‖

/-- Norm formula `‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖` for `u : PeriodicC1 T`. -/
@[simp]
theorem norm_eq (u : PeriodicC1 T) : ‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖ := rfl

/-- Core normed-space axioms for `PeriodicC1 T`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (PeriodicC1 T) where
  norm_nonneg u := add_nonneg (norm_nonneg u.toFun) (norm_nonneg u.derivFun)
  norm_eq_zero_iff u := by
    constructor
    · intro h
      rw [norm_eq] at h
      have h1 : ‖u.toFun‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg u.derivFun]) (norm_nonneg u.toFun)
      have h2 : ‖u.derivFun‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg u.toFun]) (norm_nonneg u.derivFun)
      ext t
      · simp [norm_eq_zero.mp h1]
      · simp [norm_eq_zero.mp h2]
    · rintro rfl
      simp
  norm_smul c u := by
    simp only [norm_eq, toFun_smul, derivFun_smul, norm_smul, mul_add]
  norm_triangle u v := by
    simp only [norm_eq, toFun_add, derivFun_add]
    linarith [norm_add_le u.toFun v.toFun, norm_add_le u.derivFun v.derivFun]

/-- Normed additive commutative group structure on `PeriodicC1 T`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicC1 T) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `PeriodicC1 T`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (PeriodicC1 T) :=
  NormedSpace.ofCore normedSpaceCore

/-- Distance formula `dist u v = ‖u.toFun - v.toFun‖ + ‖u.derivFun - v.derivFun‖`. -/
theorem dist_eq (u v : PeriodicC1 T) :
    dist u v = ‖u.toFun - v.toFun‖ + ‖u.derivFun - v.derivFun‖ := by
  rw [dist_eq_norm, norm_eq, toFun_sub, derivFun_sub]

/-- The supremum norm of `u.toFun` is bounded by `‖u‖`. -/
theorem norm_toFun_le (u : PeriodicC1 T) : ‖u.toFun‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (norm_nonneg u.derivFun)

/-- The supremum norm of `u.derivFun` is bounded by `‖u‖`. -/
theorem norm_derivFun_le (u : PeriodicC1 T) : ‖u.derivFun‖ ≤ ‖u‖ :=
  le_add_of_nonneg_left (norm_nonneg u.toFun)

/-- Pointwise bound `|u.toFun t| ≤ ‖u‖` for all `t ∈ [0, T]`. -/
theorem abs_toFun_le_norm (u : PeriodicC1 T) (t : Set.Icc (0 : ℝ) T) :
    |u.toFun t| ≤ ‖u‖ :=
  (Real.norm_eq_abs (u.toFun t) ▸ u.toFun.norm_coe_le_norm t).trans (norm_toFun_le u)

/-- Pointwise bound `|u.derivFun t| ≤ ‖u‖` for all `t ∈ [0, T]`. -/
theorem abs_derivFun_le_norm (u : PeriodicC1 T) (t : Set.Icc (0 : ℝ) T) :
    |u.derivFun t| ≤ ‖u‖ :=
  (Real.norm_eq_abs (u.derivFun t) ▸ u.derivFun.norm_coe_le_norm t).trans (norm_derivFun_le u)

/-- The forgetful map `u ↦ u.toFun` is `1`-Lipschitz, hence continuous. -/
theorem continuous_toFun_map : Continuous (fun u : PeriodicC1 T ↦ u.toFun) :=
  LipschitzWith.continuous (K := 1) fun u v ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq]
    exact le_add_of_nonneg_right (norm_nonneg _)

/-- The derivative map `u ↦ u.derivFun` is `1`-Lipschitz, hence continuous. -/
theorem continuous_derivFun_map : Continuous (fun u : PeriodicC1 T ↦ u.derivFun) :=
  LipschitzWith.continuous (K := 1) fun u v ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq]
    exact le_add_of_nonneg_left (norm_nonneg _)

private lemma tendsto_integral_iccExtend {T : ℝ} (hT : 0 ≤ T)
    {w : ℕ → C(Set.Icc (0 : ℝ) T, ℝ)} {w₀ : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hw : Tendsto w atTop (𝓝 w₀)) (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT (w n) s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t.val, Set.IccExtend hT w₀ s)) := by
  rw [Metric.tendsto_nhds] at hw ⊢
  intro ε hε
  have hT1 : 0 < T + 1 := by linarith
  filter_upwards [hw (ε / (T + 1)) (div_pos hε hT1)] with n hn
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (intervalIntegrable_iccExtend hT (w n) 0 t.val)
    (intervalIntegrable_iccExtend hT w₀ 0 t.val)]
  calc
    |∫ s in (0 : ℝ)..t.val, (Set.IccExtend hT (w n) s - Set.IccExtend hT w₀ s)|
        ≤ dist (w n) w₀ * t.val := norm_integral_iccExtend_sub_le hT (w n) w₀ t
    _ ≤ dist (w n) w₀ * (T + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [t.property.2]) dist_nonneg
    _ < (ε / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_right hn hT1
    _ = ε := div_mul_cancel₀ ε hT1.ne'

/-- Completeness of `PeriodicC1 T`: it is a real Banach space. -/
instance instCompleteSpace : CompleteSpace (PeriodicC1 T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_cau_toFun : CauchySeq (fun n ↦ (u n).toFun) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        have hdist := hN m hm n hn; rw [dist_eq] at hdist; rw [dist_eq_norm]
        linarith [norm_nonneg ((u m).derivFun - (u n).derivFun)]⟩
  have h_cau_deriv : CauchySeq (fun n ↦ (u n).derivFun) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        have hdist := hN m hm n hn; rw [dist_eq] at hdist; rw [dist_eq_norm]
        linarith [norm_nonneg ((u m).toFun - (u n).toFun)]⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete h_cau_toFun
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h_cau_deriv
  have heq : ∀ (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T),
      f t = f ⟨0, Set.left_mem_Icc.mpr hT⟩ +
        ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT g s := fun hT t ↦ by
    have hlhs := tendsto_eval_at hf t
    have hrhs := (tendsto_eval_at hf ⟨0, Set.left_mem_Icc.mpr hT⟩).add
      (tendsto_integral_iccExtend hT hg t)
    rw [show (fun n ↦ (u n).toFun t) =
      fun n ↦ (u n).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ +
        ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT (u n).derivFun s from
      funext fun n ↦ (u n).eq_add_integral' hT t] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  refine ⟨⟨f, g, heq,
    fun hT ↦ eq_of_tendsto_endpoint hf fun n ↦ (u n).periodic_val' hT,
    fun hT ↦ eq_of_tendsto_endpoint hg fun n ↦ (u n).periodic_deriv' hT⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with n hfn hgn
  rw [dist_eq]; rw [dist_eq_norm] at hfn hgn; linarith

end Banach

/-! ### 3. Clamped Extensions and Calculus Bridge -/

section Calculus

variable {T : ℝ}

/-- The clamped continuous extension of `u.toFun` from `[0, T]` to `ℝ`. -/
noncomputable def val (u : PeriodicC1 T) (hT : 0 ≤ T) : ℝ → ℝ :=
  Set.IccExtend hT u.toFun

/-- The clamped continuous extension of `u.derivFun` from `[0, T]` to `ℝ`. -/
noncomputable def derivVal (u : PeriodicC1 T) (hT : 0 ≤ T) : ℝ → ℝ :=
  Set.IccExtend hT u.derivFun

/-- Unfolding lemma for `PeriodicC1.val`. -/
theorem val_def (u : PeriodicC1 T) (hT : 0 ≤ T) :
    u.val hT = Set.IccExtend hT u.toFun := by rfl

/-- Unfolding lemma for `PeriodicC1.derivVal`. -/
theorem derivVal_def (u : PeriodicC1 T) (hT : 0 ≤ T) :
    u.derivVal hT = Set.IccExtend hT u.derivFun := by rfl

/-- On `[0, T]`, `u.val hT` agrees with `u.toFun`. -/
@[simp]
theorem val_of_mem_Icc (u : PeriodicC1 T) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    u.val hT t = u.toFun ⟨t, ht⟩ :=
  Set.IccExtend_of_mem hT u.toFun ht

/-- On `[0, T]`, `u.derivVal hT` agrees with `u.derivFun`. -/
@[simp]
theorem derivVal_of_mem_Icc (u : PeriodicC1 T) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    u.derivVal hT t = u.derivFun ⟨t, ht⟩ :=
  Set.IccExtend_of_mem hT u.derivFun ht

/-- Continuity of `u.val hT : ℝ → ℝ`. -/
theorem continuous_val (u : PeriodicC1 T) (hT : 0 ≤ T) : Continuous (u.val hT) :=
  continuous_IccExtend_iff.mpr u.toFun.continuous

/-- Continuity of `u.derivVal hT : ℝ → ℝ`. -/
theorem continuous_derivVal (u : PeriodicC1 T) (hT : 0 ≤ T) : Continuous (u.derivVal hT) :=
  continuous_IccExtend_iff.mpr u.derivFun.continuous

/-- Periodic boundary identity `u.val hT 0 = u.val hT T`. -/
theorem val_zero_eq_val_T (u : PeriodicC1 T) (hT : 0 ≤ T) :
    u.val hT 0 = u.val hT T := by
  rw [val_of_mem_Icc u hT (Set.left_mem_Icc.mpr hT),
    val_of_mem_Icc u hT (Set.right_mem_Icc.mpr hT)]
  exact u.periodic_val' hT

/-- Periodic derivative boundary identity `u.derivVal hT 0 = u.derivVal hT T`. -/
theorem derivVal_zero_eq_derivVal_T (u : PeriodicC1 T) (hT : 0 ≤ T) :
    u.derivVal hT 0 = u.derivVal hT T := by
  rw [derivVal_of_mem_Icc u hT (Set.left_mem_Icc.mpr hT),
    derivVal_of_mem_Icc u hT (Set.right_mem_Icc.mpr hT)]
  exact u.periodic_deriv' hT

/-- The integral of `u.derivVal hT` over `[0, T]` vanishes by periodicity. -/
theorem integral_derivVal_eq_zero (u : PeriodicC1 T) (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, u.derivVal hT s = 0 := by
  have h := u.eq_add_integral' hT ⟨T, Set.right_mem_Icc.mpr hT⟩
  rw [← u.periodic_val' hT] at h
  change u.toFun ⟨0, _⟩ = u.toFun ⟨0, _⟩ + ∫ s in (0 : ℝ)..T, u.derivVal hT s at h
  linarith

/-- For `0 < T` and every `t ∈ [0, T]`, `u.val hT.le` has derivative `u.derivVal hT.le t` within
`[0, T]`. -/
theorem hasDerivWithinAt_val (u : PeriodicC1 T) (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (u.val hT.le) (u.derivVal hT.le t) (Set.Icc (0 : ℝ) T) t := by
  have hcont : Continuous (u.derivVal hT.le) := u.continuous_derivVal hT.le
  have hprim : HasDerivAt (fun x ↦ u.toFun ⟨0, Set.left_mem_Icc.mpr hT.le⟩ +
      ∫ s in (0 : ℝ)..x, u.derivVal hT.le s) (u.derivVal hT.le t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt
    simpa using h1.const_add (u.toFun ⟨0, Set.left_mem_Icc.mpr hT.le⟩)
  refine hprim.hasDerivWithinAt.congr ?_ ?_
  · intro x hx
    rw [val_of_mem_Icc u hT.le hx]
    exact u.eq_add_integral' hT.le ⟨x, hx⟩
  · rw [val_of_mem_Icc u hT.le ht]
    exact u.eq_add_integral' hT.le ⟨t, ht⟩

/-- For `0 < T` and every interior point `t ∈ (0, T)`, `u.val hT.le` has derivative
`u.derivVal hT.le t` at `t`. -/
theorem hasDerivAt_val (u : PeriodicC1 T) (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (u.val hT.le) (u.derivVal hT.le t) t :=
  (u.hasDerivWithinAt_val hT (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- For `0 < T`, `u.val hT.le` is `C¹` on `[0, T]`. -/
theorem contDiffOn_val (u : PeriodicC1 T) (hT : 0 < T) :
    ContDiffOn ℝ 1 (u.val hT.le) (Set.Icc (0 : ℝ) T) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  rw [contDiffOn_one_iff_derivWithin huniq]
  refine ⟨fun t ht ↦ (u.hasDerivWithinAt_val hT ht).differentiableWithinAt, ?_⟩
  refine (u.continuous_derivVal hT.le).continuousOn.congr fun t ht ↦ ?_
  exact (u.hasDerivWithinAt_val hT ht).derivWithin (huniq t ht)

/-- For `0 < T`, a `PeriodicC1 T` element is uniquely determined by its underlying function
`toFun`. -/
theorem ext_toFun (hT : 0 < T) {u v : PeriodicC1 T} (h : u.toFun = v.toFun) : u = v := by
  ext t
  · exact congrArg (fun f ↦ f t) h
  · have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
    have hu := (u.hasDerivWithinAt_val hT t.property).derivWithin (huniq t.val t.property)
    have hv := (v.hasDerivWithinAt_val hT t.property).derivWithin (huniq t.val t.property)
    have hval : u.val hT.le = v.val hT.le := by simp only [val_def, h]
    rw [hval] at hu
    have hEq : u.derivVal hT.le t.val = v.derivVal hT.le t.val := hu.symm.trans hv
    simpa only [derivVal_of_mem_Icc _ hT.le t.property] using hEq

/-- Construct an element of `PeriodicC1 T` for `0 < T` from functions `v, v' : ℝ → ℝ` that are
continuous on `[0, T]`, satisfy `HasDerivAt v (v' t) t` on `(0, T)`, and obey the periodic
boundary conditions `v 0 = v T` and `v' 0 = v' T`. -/
def ofHasDerivWithinAt (hT : 0 < T) (v v' : ℝ → ℝ)
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) T))
    (hv' : ContinuousOn v' (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt v (v' t) t)
    (hper : v 0 = v T) (hper' : v' 0 = v' T) : PeriodicC1 T where
  toFun := ⟨fun t ↦ v t.val, hv.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
  derivFun := ⟨fun t ↦ v' t.val, hv'.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
  eq_add_integral' := fun _ t ↦ by
    change v t.val = v 0 + ∫ s in (0 : ℝ)..t.val,
      Set.IccExtend hT.le (fun x : Set.Icc (0 : ℝ) T ↦ v' x.val) s
    have hsub : Set.Icc (0 : ℝ) t.val ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right t.property.2
    have hint_eq : ∫ s in (0 : ℝ)..t.val,
        Set.IccExtend hT.le (fun x : Set.Icc (0 : ℝ) T ↦ v' x.val) s =
        ∫ s in (0 : ℝ)..t.val, v' s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.property.1] at hs
      exact Set.IccExtend_of_mem hT.le (fun x : Set.Icc (0 : ℝ) T ↦ v' x.val) (hsub hs)
    rw [hint_eq]
    have hftc : ∫ s in (0 : ℝ)..t.val, v' s = v t.val - v 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1 (hv.mono hsub)
        (fun s hs ↦ hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 t.property.2⟩)
        ((hv'.mono hsub).intervalIntegrable_of_Icc t.property.1)
    linarith
  periodic_val' := fun _ ↦ hper
  periodic_deriv' := fun _ ↦ hper'

/-- Underlying function of `PeriodicC1.ofHasDerivWithinAt`. -/
@[simp]
theorem ofHasDerivWithinAt_toFun (hT : 0 < T) (v v' : ℝ → ℝ)
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) T))
    (hv' : ContinuousOn v' (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt v (v' t) t)
    (hper : v 0 = v T) (hper' : v' 0 = v' T) (t : Set.Icc (0 : ℝ) T) :
    (ofHasDerivWithinAt hT v v' hv hv' hderiv hper hper').toFun t = v t.val := by rfl

/-- Derivative function of `PeriodicC1.ofHasDerivWithinAt`. -/
@[simp]
theorem ofHasDerivWithinAt_derivFun (hT : 0 < T) (v v' : ℝ → ℝ)
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) T))
    (hv' : ContinuousOn v' (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt v (v' t) t)
    (hper : v 0 = v T) (hper' : v' 0 = v' T) (t : Set.Icc (0 : ℝ) T) :
    (ofHasDerivWithinAt hT v v' hv hv' hderiv hper hper').derivFun t = v' t.val := by rfl

/-- Construct an element of `PeriodicC1 T` for `0 ≤ T` by integrating a continuous mean-zero
periodic derivative `w : C([0, T], ℝ)` starting from initial value `c`. -/
@[expose] noncomputable def ofIntegral (hT : 0 ≤ T) (c : ℝ) (w : C(Set.Icc (0 : ℝ) T, ℝ))
    (hw_per : w ⟨0, Set.left_mem_Icc.mpr hT⟩ = w ⟨T, Set.right_mem_Icc.mpr hT⟩)
    (hw_int : ∫ s in (0 : ℝ)..T, Set.IccExtend hT w s = 0) : PeriodicC1 T where
  toFun :=
    ⟨fun t ↦ c + ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT w s,
      continuous_const.add
        ((intervalIntegral.continuous_primitive
          (fun a b ↦ (continuous_IccExtend_iff.mpr w.continuous).intervalIntegrable a b) 0).comp
          continuous_subtypeVal)⟩
  derivFun := w
  eq_add_integral' := fun _ t ↦ by
    change c + ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT w s =
      (c + ∫ s in (0 : ℝ)..(0 : ℝ), Set.IccExtend hT w s) +
        ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT w s
    simp
  periodic_val' := fun _ ↦ by
    change c + ∫ s in (0 : ℝ)..(0 : ℝ), Set.IccExtend hT w s =
      c + ∫ s in (0 : ℝ)..T, Set.IccExtend hT w s
    rw [intervalIntegral.integral_same, hw_int]
  periodic_deriv' := fun _ ↦ hw_per

/-- Initial value of `PeriodicC1.ofIntegral` at `0`. -/
theorem ofIntegral_toFun_zero (hT : 0 ≤ T) (c : ℝ) (w : C(Set.Icc (0 : ℝ) T, ℝ))
    (hw_per : w ⟨0, Set.left_mem_Icc.mpr hT⟩ = w ⟨T, Set.right_mem_Icc.mpr hT⟩)
    (hw_int : ∫ s in (0 : ℝ)..T, Set.IccExtend hT w s = 0) :
    (ofIntegral hT c w hw_per hw_int).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ = c := by
  change c + ∫ s in (0 : ℝ)..(0 : ℝ), Set.IccExtend hT w s = c; simp

/-- Formula for `PeriodicC1.ofIntegral` at any `t ∈ [0, T]`. -/
@[simp] theorem ofIntegral_toFun (hT : 0 ≤ T) (c : ℝ) (w : C(Set.Icc (0 : ℝ) T, ℝ))
    (hw_per : w ⟨0, Set.left_mem_Icc.mpr hT⟩ = w ⟨T, Set.right_mem_Icc.mpr hT⟩)
    (hw_int : ∫ s in (0 : ℝ)..T, Set.IccExtend hT w s = 0) (t : Set.Icc (0 : ℝ) T) :
    (ofIntegral hT c w hw_per hw_int).toFun t =
      c + ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT w s := by rfl

/-- Derivative of `PeriodicC1.ofIntegral`. -/
@[simp] theorem ofIntegral_derivFun (hT : 0 ≤ T) (c : ℝ) (w : C(Set.Icc (0 : ℝ) T, ℝ))
    (hw_per : w ⟨0, Set.left_mem_Icc.mpr hT⟩ = w ⟨T, Set.right_mem_Icc.mpr hT⟩)
    (hw_int : ∫ s in (0 : ℝ)..T, Set.IccExtend hT w s = 0) :
    (ofIntegral hT c w hw_per hw_int).derivFun = w := by rfl

end Calculus

/-! ### 4. Constant Embedding and Rank-One Projection `P` -/

section ConstAndProjection

/-- The constant function `t ↦ a` as an element of `PeriodicC1 T`. -/
@[expose] def const (T a : ℝ) : PeriodicC1 T where
  toFun := ContinuousMap.const (Set.Icc (0 : ℝ) T) a
  derivFun := 0
  eq_add_integral' := fun hT t ↦ by simp [integral_iccExtend_zero hT t.val]
  periodic_val' := fun _ ↦ rfl
  periodic_deriv' := fun _ ↦ rfl

@[simp]
theorem const_toFun (T a : ℝ) :
    (const T a).toFun = ContinuousMap.const (Set.Icc (0 : ℝ) T) a := by rfl

@[simp] theorem const_derivFun (T a : ℝ) : (const T a).derivFun = 0 := by rfl

@[simp] theorem const_zero (T : ℝ) : const T 0 = 0 := by ext t <;> rfl

@[simp] theorem const_add (T a b : ℝ) : const T (a + b) = const T a + const T b := by
  ext t <;> simp

@[simp] theorem const_sub (T a b : ℝ) : const T (a - b) = const T a - const T b := by
  ext t <;> simp

@[simp] theorem const_neg (T a : ℝ) : const T (-a) = -const T a := by ext t <;> simp

@[simp] theorem const_smul (T c a : ℝ) : const T (c * a) = c • const T a := by ext t <;> simp

/-- For any `T` and `a`, `‖const T a‖ ≤ |a|`. -/
theorem norm_const_le (T a : ℝ) : ‖const T a‖ ≤ |a| := by
  rw [norm_eq, const_toFun, const_derivFun, norm_zero, add_zero,
    ContinuousMap.norm_le _ (abs_nonneg a)]
  exact fun _ ↦ by simp [Real.norm_eq_abs]

/-- For `0 ≤ T`, the constant embedding preserves norms: `‖const T a‖ = |a|`. -/
theorem norm_const {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : ‖const T a‖ = |a| :=
  le_antisymm (norm_const_le T a)
    (by simpa using abs_toFun_le_norm (const T a) ⟨0, Set.left_mem_Icc.mpr hT⟩)

/-- For `0 ≤ T`, the constant embedding is isometric: `dist (const T a) (const T b) = dist a b`. -/
@[simp] theorem dist_const {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    dist (const T a) (const T b) = dist a b := by
  rw [dist_eq_norm, ← const_sub, norm_const hT, Real.dist_eq]

/-- The constant-function embedding `ℝ →L[ℝ] PeriodicC1 T` as a continuous linear map. -/
@[expose] noncomputable def constCLM (T : ℝ) : ℝ →L[ℝ] PeriodicC1 T :=
  LinearMap.mkContinuous
    { toFun := const T, map_add' := const_add T, map_smul' := fun c a ↦ by simp }
    1 (fun a ↦ by rw [one_mul, Real.norm_eq_abs]; exact norm_const_le T a)

/-- Evaluation formula for `PeriodicC1.constCLM`. -/
@[simp] theorem constCLM_apply (T a : ℝ) : constCLM T a = const T a := by rfl

/-- The operator norm of `constCLM T` is at most `1`. -/
theorem opNorm_constCLM_le (T : ℝ) : ‖constCLM T‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For `0 ≤ T`, `constCLM T` is an isometry. -/
theorem isometry_constCLM {T : ℝ} (hT : 0 ≤ T) : Isometry (constCLM T) :=
  Isometry.of_dist_eq fun a b ↦ dist_const hT a b

/-- Continuous linear functional `u ↦ u.toFun ⟨0, _⟩` evaluating at `0`. -/
@[expose] noncomputable def evalZero (T : ℝ) (hT : 0 ≤ T) : PeriodicC1 T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.toFun ⟨0, Set.left_mem_Icc.mpr hT⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_toFun_le_norm u ⟨0, Set.left_mem_Icc.mpr hT⟩)

/-- Evaluation formula for `PeriodicC1.evalZero`. -/
@[simp] theorem evalZero_apply {T : ℝ} (hT : 0 ≤ T) (u : PeriodicC1 T) :
    evalZero T hT u = u.toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ := by rfl

/-- The operator norm of `evalZero T hT` is at most `1`. -/
theorem opNorm_evalZero_le {T : ℝ} (hT : 0 ≤ T) : ‖evalZero T hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The rank-one continuous linear projection `P : PeriodicC1 T →L[ℝ] PeriodicC1 T` defined by
`P u = const T (u(0))`. -/
@[expose] noncomputable def projP (T : ℝ) (hT : 0 ≤ T) : PeriodicC1 T →L[ℝ] PeriodicC1 T :=
  (constCLM T).comp (evalZero T hT)

/-- Evaluation formula for `PeriodicC1.projP`. -/
@[simp] theorem projP_apply {T : ℝ} (hT : 0 ≤ T) (u : PeriodicC1 T) :
    projP T hT u = const T (u.toFun ⟨0, Set.left_mem_Icc.mpr hT⟩) := by rfl

/-- Constant functions are fixed by `projP`. -/
theorem projP_const {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    projP T hT (const T a) = const T a := by rfl

/-- `projP` is idempotent: `projP (projP u) = projP u`. -/
theorem projP_projP {T : ℝ} (hT : 0 ≤ T) (u : PeriodicC1 T) :
    projP T hT (projP T hT u) = projP T hT u := by rfl

/-- The image of a bounded set `S ⊆ PeriodicC1 T` under `projP T hT` is relatively compact. -/
theorem isCompact_closure_projP_image {T : ℝ} (hT : 0 ≤ T) {S : Set (PeriodicC1 T)}
    (hS : Bornology.IsBounded S) :
    IsCompact (closure (projP T hT '' S)) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : PeriodicC1 T)
  have hK : IsCompact (const T '' Metric.closedBall (0 : ℝ) R) :=
    (isCompact_closedBall (0 : ℝ) R).image (constCLM T).continuous
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨u, huS, rfl⟩
  refine ⟨u.toFun ⟨0, Set.left_mem_Icc.mpr hT⟩, ?_, rfl⟩
  have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR huS
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (abs_toFun_le_norm u ⟨0, Set.left_mem_Icc.mpr hT⟩).trans huR

/-- The preimage of an open set in `PeriodicC1 T` under `const T` is open in `ℝ`. -/
theorem isOpen_preimage_const (T : ℝ) {U : Set (PeriodicC1 T)} (hU : IsOpen U) :
    IsOpen (const T ⁻¹' U) :=
  hU.preimage (constCLM T).continuous

/-- For `0 ≤ T`, the preimage of a bounded set in `PeriodicC1 T` under `const T` is bounded. -/
theorem isBounded_preimage_const {T : ℝ} (hT : 0 ≤ T) {U : Set (PeriodicC1 T)}
    (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (const T ⁻¹' U) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : PeriodicC1 T)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun a ha ↦ ?_
  have h1 : ‖const T a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ha
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  rwa [norm_const hT] at h1

/-- The frontier of `const T ⁻¹' U` maps into `frontier U` under `const T`. -/
theorem frontier_preimage_const_subset (T : ℝ) (U : Set (PeriodicC1 T)) :
    frontier (const T ⁻¹' U) ⊆ const T ⁻¹' frontier U :=
  (constCLM T).continuous.frontier_preimage_subset U

end ConstAndProjection

/-! ### 5. Arzelà–Ascoli Compactness Criterion in `PeriodicC1 T` -/

section Compactness

private lemma isCompact_closure_of_seq_cluster {α : Type*} [PseudoMetricSpace α] {S : Set α}
    (hseq : ∀ u : ℕ → α, (∀ n, u n ∈ S) →
      ∃ v ∈ closure S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v)) :
    IsCompact (closure S) := by
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have happrox : ∀ n : ℕ, ∃ y ∈ S, dist (x n) y < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hyS hydist using happrox
  obtain ⟨v, hv, φ, hφ, hvlim⟩ := hseq y hyS
  refine ⟨v, hv, φ, hφ, ?_⟩
  rw [Metric.tendsto_nhds] at hvlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [hvlim (ε / 2) (half_pos hε), eventually_ge_atTop N] with n hyn hn
  rw [Function.comp_apply] at hyn ⊢
  have hφn : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
  have hinv : 1 / ((φ n : ℝ) + 1) < ε / 2 := by
    have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 2 / ε < (φ n : ℝ) + 1 := by linarith
    have h2 : 2 < ε * ((φ n : ℝ) + 1) := by rwa [div_lt_iff₀ hε, mul_comm] at h1
    linarith
  linarith [dist_triangle (x (φ n)) (y (φ n)) v, hydist (φ n)]

/-- **Arzelà–Ascoli compactness criterion in `PeriodicC1 T`.** If `0 ≤ T` and `S ⊆ PeriodicC1 T`
has bounded initial values at `0`, uniformly bounded derivatives, and equicontinuous derivatives
on `[0, T]`, then `closure S` is compact in `PeriodicC1 T`. -/
theorem isCompact_closure_of_equicontinuous {T : ℝ} (hT : 0 ≤ T) {S : Set (PeriodicC1 T)}
    (h0 : ∃ M₀ : ℝ, ∀ u ∈ S, |u.toFun ⟨0, Set.left_mem_Icc.mpr hT⟩| ≤ M₀)
    (h1 : ∃ M₁ : ℝ, ∀ u ∈ S, ‖u.derivFun‖ ≤ M₁)
    (heq : Equicontinuous (fun u : S ↦ (u.val.derivFun : Set.Icc (0 : ℝ) T → ℝ))) :
    IsCompact (closure S) := by
  obtain ⟨M₀, hM₀⟩ := h0
  obtain ⟨M₁, hM₁⟩ := h1
  have hKderiv : IsCompact (closure (Set.range (fun u : S ↦ u.val.derivFun))) := by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun t ↦ ?_
    refine ⟨Set.Icc (-M₁) M₁, isCompact_Icc, fun u ↦ ?_⟩
    exact abs_le.mp ((Real.norm_eq_abs _ ▸ u.val.derivFun.norm_coe_le_norm t).trans
      (hM₁ u.val u.property))
  refine isCompact_closure_of_seq_cluster fun u hu ↦ ?_
  obtain ⟨w, -, φ₁, hφ₁, hderiv_lim⟩ := hKderiv.tendsto_subseq
    (x := fun n ↦ (u n).derivFun)
    (fun n ↦ subset_closure ⟨⟨u n, hu n⟩, rfl⟩)
  obtain ⟨c, -, φ₂, hφ₂, h0_sub⟩ := (isCompact_Icc (a := -M₀) (b := M₀)).tendsto_subseq
    (x := fun n ↦ (u (φ₁ n)).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩)
    (fun n ↦ abs_le.mp (hM₀ (u (φ₁ n)) (hu (φ₁ n))))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hderiv_sub : Tendsto (fun n ↦ (u (φ n)).derivFun) atTop (𝓝 w) :=
    hderiv_lim.comp hφ₂.tendsto_atTop
  have hw_per : w ⟨0, Set.left_mem_Icc.mpr hT⟩ = w ⟨T, Set.right_mem_Icc.mpr hT⟩ :=
    eq_of_tendsto_endpoint hderiv_sub fun n ↦ (u (φ n)).periodic_deriv' hT
  have hw_int : ∫ s in (0 : ℝ)..T, Set.IccExtend hT w s = 0 := by
    have hint := tendsto_integral_iccExtend hT hderiv_sub ⟨T, Set.right_mem_Icc.mpr hT⟩
    have hzero : (fun n ↦ ∫ s in (0 : ℝ)..T, Set.IccExtend hT (u (φ n)).derivFun s) =
        fun _ ↦ (0 : ℝ) := funext fun n ↦ (u (φ n)).integral_derivVal_eq_zero hT
    rw [hzero] at hint
    exact tendsto_nhds_unique hint tendsto_const_nhds
  let v : PeriodicC1 T := ofIntegral hT c w hw_per hw_int
  have htoFun_sub : Tendsto (fun n ↦ (u (φ n)).toFun) atTop (𝓝 v.toFun) := by
    rw [Metric.tendsto_nhds] at h0_sub hderiv_sub ⊢
    intro ε hε
    have hT1 : 0 < T + 1 := by linarith
    filter_upwards [h0_sub (ε / 2) (half_pos hε),
      hderiv_sub (ε / (2 * (T + 1))) (div_pos hε (by positivity))] with n h0n hdn
    rw [dist_eq_norm]
    have hle : ‖(u (φ n)).toFun - v.toFun‖ ≤
        |(u (φ n)).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ - c| +
          dist (u (φ n)).derivFun w * (T + 1) := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      rw [sub_apply, Real.norm_eq_abs,
        (u (φ n)).eq_add_integral' hT t, ofIntegral_toFun]
      have hsub := intervalIntegral.integral_sub
        (intervalIntegrable_iccExtend hT (u (φ n)).derivFun 0 t.val)
        (intervalIntegrable_iccExtend hT w 0 t.val)
      have hint_le :
          |∫ s in (0 : ℝ)..t.val,
            (Set.IccExtend hT (u (φ n)).derivFun s - Set.IccExtend hT w s)| ≤
            dist (u (φ n)).derivFun w * (T + 1) :=
        (norm_integral_iccExtend_sub_le hT (u (φ n)).derivFun w t).trans
          (mul_le_mul_of_nonneg_left (by linarith [t.property.2]) dist_nonneg)
      have htri := abs_add_le ((u (φ n)).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ - c)
        (∫ s in (0 : ℝ)..t.val,
          (Set.IccExtend hT (u (φ n)).derivFun s - Set.IccExtend hT w s))
      have heq : ((u (φ n)).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ +
          ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT (u (φ n)).derivFun s) -
          (c + ∫ s in (0 : ℝ)..t.val, Set.IccExtend hT w s) =
          ((u (φ n)).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ - c) +
          ∫ s in (0 : ℝ)..t.val,
            (Set.IccExtend hT (u (φ n)).derivFun s - Set.IccExtend hT w s) := by
        rw [hsub]; ring
      rw [heq]; linarith
    rw [Real.dist_eq] at h0n
    change |(u (φ n)).toFun ⟨0, Set.left_mem_Icc.mpr hT⟩ - c| < ε / 2 at h0n
    have hmul : dist (u (φ n)).derivFun w * (T + 1) < ε / 2 := by
      have := mul_lt_mul_of_pos_right hdn hT1
      rwa [show ε / (2 * (T + 1)) * (T + 1) = ε / 2 by field_simp [hT1.ne']] at this
    linarith
  have hv_lim : Tendsto (u ∘ φ) atTop (𝓝 v) := by
    rw [Metric.tendsto_nhds] at htoFun_sub hderiv_sub ⊢
    intro ε hε
    filter_upwards [htoFun_sub (ε / 2) (half_pos hε),
      hderiv_sub (ε / 2) (half_pos hε)] with n hfn hdn
    rw [Function.comp_apply, dist_eq]; rw [dist_eq_norm] at hfn hdn
    change ‖(u (φ n)).toFun - v.toFun‖ + ‖(u (φ n)).derivFun - w‖ < ε; linarith
  exact ⟨v, mem_closure_of_tendsto hv_lim (Eventually.of_forall fun n ↦ hu (φ n)), φ, hφ, hv_lim⟩

end Compactness

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete constant witness `const 1 3 : PeriodicC1 1` with norm `3`. -/
def constWitness : PeriodicC1 1 := const 1 3

/-- The constant witness `constWitness` has norm `3`. -/
theorem norm_constWitness : ‖constWitness‖ = 3 := by
  rw [constWitness, norm_const zero_le_one]
  norm_num

/-- Concrete nonconstant witness `t ↦ Real.sin (2 * Real.pi * t)` in `PeriodicC1 1`. -/
noncomputable def sinWitness : PeriodicC1 1 :=
  ofHasDerivWithinAt zero_lt_one
    (fun t ↦ Real.sin (2 * Real.pi * t))
    (fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t))
    (by fun_prop)
    (by fun_prop)
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1
      have h3 : Real.cos (2 * Real.pi * t) * (2 * Real.pi) =
          2 * Real.pi * Real.cos (2 * Real.pi * t) := mul_comm _ _
      rwa [h3] at h2)
    (by simp)
    (by simp)

/-- The nonconstant witness `sinWitness` is not equal to any constant function. -/
theorem sinWitness_ne_const (a : ℝ) : sinWitness ≠ const 1 a := by
  intro h
  have h0 : sinWitness.toFun ⟨0, by norm_num⟩ = (const 1 a).toFun ⟨0, by norm_num⟩ :=
    congrArg (fun u ↦ u.toFun ⟨0, by norm_num⟩) h
  have hq : sinWitness.toFun ⟨1 / 4, by norm_num⟩ = (const 1 a).toFun ⟨1 / 4, by norm_num⟩ :=
    congrArg (fun u ↦ u.toFun ⟨1 / 4, by norm_num⟩) h
  simp only [sinWitness, ofHasDerivWithinAt_toFun, const_toFun, ContinuousMap.const_apply] at h0 hq
  have ha : a = 0 := by simpa using h0.symm
  have hsin : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    have : (2 * Real.pi * (1 / 4 : ℝ)) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  rw [hsin, ha] at hq
  norm_num at hq

end Witnesses

end PeriodicC1

end PaperLib.ODE
