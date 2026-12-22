/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Analytic.NemytskiiContinuousMap
import PaperLib.Analysis.Calculus.AnalyticImplicit
import PaperLib.Analysis.Fourier.CosineSeries
import PaperLib.Analysis.PDE.IntervalNeumann.Poincare
import PaperLib.Analysis.PDE.IntervalNeumann.Resolvent
import PaperLib.Analysis.PDE.IntervalNeumann.ResolventSpectral
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Real-Analytic Lyapunov–Schmidt Reduction for 1D Neumann Semilinear Equilibria

Establishes the real-analytic Lyapunov–Schmidt reduction of the one-dimensional Neumann
Dirichlet–reaction energy near a classical `C²([0, L])` steady state `w` solving
`d₁ w'' + f(w) = 0` with `w'(0⁺) = w'(L⁻) = 0`, proved under standard Lean axioms.

## Main results

* `PaperLib.PDE.exists_neumann_lyapunov_schmidt_reduction`: produces a finite-dimensional
  real-analytic reduced energy `E_red : EuclideanSpace ℝ (Fin (N + 1)) → ℝ` matching `E(w)` at the
  low-mode projection `a₀`, together with quadratic energy-lifting and gradient-comparison bounds
  for all `C²([0, L])` Neumann perturbations sufficiently close to `w` in `C⁰([0, L])`.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Real InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PaperLib.PDE

open PaperLib _root_.PDE

/-! ### Section 2: Orthonormal Cosine Embedding, Integration CLM, and Derivative CLMs -/

private def intCLM (L : ℝ) (hL : 0 < L) : C(Icc 0 L, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le g x
      map_add' := fun g₁ g₂ ↦ by
        change ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (g₁ + g₂) x = _
        rw [show Set.IccExtend hL.le (g₁ + g₂) =
            fun x ↦ Set.IccExtend hL.le g₁ x + Set.IccExtend hL.le g₂ x by
          ext x; simp [Set.IccExtend_apply]]
        exact intervalIntegral.integral_add ((g₁.continuous.Icc_extend').intervalIntegrable 0 L)
          ((g₂.continuous.Icc_extend').intervalIntegrable 0 L)
      map_smul' := fun c g ↦ by
        change ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (c • g) x =
          c * ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le g x
        rw [show Set.IccExtend hL.le (c • g) = fun x ↦ c * Set.IccExtend hL.le g x by
          ext x; simp [Set.IccExtend_apply], intervalIntegral.integral_const_mul] } L fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact (intervalIntegral.abs_integral_le_integral_abs hL.le).trans
        ((intervalIntegral.integral_mono_on hL.le
          ((g.continuous.Icc_extend').abs.intervalIntegrable 0 L) intervalIntegrable_const
          fun x hx ↦ by rw [Set.IccExtend_of_mem hL.le g hx]; exact g.norm_coe_le_norm ⟨x, hx⟩
          ).trans_eq (by simp))

private def cosNormFactor (L : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (Real.sqrt L)⁻¹ else Real.sqrt (2 / L)

private lemma cosNormFactor_sq (L : ℝ) (hL : 0 < L) (j : ℕ) :
    cosNormFactor L j ^ 2 = if j = 0 then L⁻¹ else 2 / L := by
  unfold cosNormFactor
  split_ifs with h
  · rw [inv_pow, Real.sq_sqrt hL.le]
  · rw [Real.sq_sqrt (by positivity)]

private def orthoCosMode (L : ℝ) (j : ℕ) : C(Icc 0 L, ℝ) :=
  cosNormFactor L j • neumannCosMode L j

private lemma intCLM_orthoCosMode_mul (L : ℝ) (hL : 0 < L) (j m : ℕ) :
    intCLM L hL (orthoCosMode L j * orthoCosMode L m) = if j = m then 1 else 0 := by
  change ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (orthoCosMode L j * orthoCosMode L m) x = _
  have heq : Set.EqOn (Set.IccExtend hL.le (orthoCosMode L j * orthoCosMode L m))
      (fun x ↦ cosNormFactor L j * cosNormFactor L m *
        (Real.cos (j * π * (x - 0) / (L - 0)) * Real.cos (m * π * (x - 0) / (L - 0))))
      (uIcc 0 L) := fun x hx ↦ by
    rw [Set.uIcc_of_le hL.le] at hx; dsimp only
    rw [Set.IccExtend_of_mem hL.le (orthoCosMode L j * orthoCosMode L m) hx]
    simp only [mul_apply, orthoCosMode, smul_apply, smul_eq_mul,
      neumannCosMode_apply, sub_zero]; ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  by_cases hjm : j = m
  · subst hjm; simp only [↓reduceIte, ← sq]
    rw [TauCeti.integral_cos_sq, sub_zero, cosNormFactor_sq L hL j]
    split_ifs <;> field_simp [hL.ne']
  · simp only [hjm, ↓reduceIte]; rw [TauCeti.integral_cos_mul_cos_eq_zero hjm, mul_zero]

private def iotaV (L : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] C(Icc 0 L, ℝ) :=
  ∑ j : Fin (N + 1), (EuclideanSpace.proj j).smulRight (orthoCosMode L j.val)

private lemma iotaV_apply (L : ℝ) (N : ℕ) (a : EuclideanSpace ℝ (Fin (N + 1))) :
    iotaV L N a = ∑ j : Fin (N + 1), a.ofLp j • orthoCosMode L j.val := by simp [iotaV]

private def piV (L : ℝ) (hL : 0 < L) (N : ℕ) :
    C(Icc 0 L, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin (N + 1) ↦
      (intCLM L hL).comp (ContinuousLinearMap.mul ℝ C(Icc 0 L, ℝ) (orthoCosMode L j.val)))

private lemma piV_apply_ofLp (L : ℝ) (hL : 0 < L) (N : ℕ) (g : C(Icc 0 L, ℝ))
    (j : Fin (N + 1)) : (piV L hL N g).ofLp j = intCLM L hL (g * orthoCosMode L j.val) := by
  change intCLM L hL (orthoCosMode L j.val * g) = intCLM L hL (g * orthoCosMode L j.val)
  rw [mul_comm]

private lemma iotaV_comp_piV (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (iotaV L N).comp (piV L hL N) = neumannCosProj L hL N := by
  ext1 g; simp only [ContinuousLinearMap.comp_apply, iotaV_apply, neumannCosProj_eq_sum]
  calc ∑ j : Fin (N + 1), (piV L hL N g).ofLp j • orthoCosMode L j.val
      = ∑ j : Fin (N + 1), neumannCosCoeff L hL j.val g • neumannCosMode L j.val :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [orthoCosMode, smul_smul, piV_apply_ofLp, neumannCosCoeff_apply]
          have heq : Set.EqOn (Set.IccExtend hL.le (g * orthoCosMode L j.val))
              (fun x ↦ cosNormFactor L j.val *
                (Set.IccExtend hL.le g x * Real.cos (j.val * π * x / L))) (uIcc 0 L) :=
            fun x hx ↦ by
              rw [Set.uIcc_of_le hL.le] at hx; dsimp only
              rw [Set.IccExtend_of_mem hL.le (g * orthoCosMode L j.val) hx,
                Set.IccExtend_of_mem hL.le g hx]
              simp only [mul_apply, orthoCosMode, smul_apply, smul_eq_mul, neumannCosMode_apply]
              ring
          change ((∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (g * orthoCosMode L j.val) x) *
            cosNormFactor L j.val) • neumannCosMode L j.val = _
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
            ← cosNormFactor_sq L hL j.val]; congr 1; ring
    _ = ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j g • neumannCosMode L j :=
        Fin.sum_univ_eq_sum_range (fun j ↦ neumannCosCoeff L hL j g • neumannCosMode L j) (N + 1)

private lemma piV_comp_iotaV (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (piV L hL N).comp (iotaV L N) = ContinuousLinearMap.id ℝ _ := by
  ext1 a; apply PiLp.ext; intro k
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [piV_apply_ofLp, iotaV_apply, Finset.sum_mul, map_sum]
  calc ∑ j : Fin (N + 1), intCLM L hL (a.ofLp j • orthoCosMode L j.val * orthoCosMode L k.val)
      = ∑ j : Fin (N + 1), if j = k then a.ofLp j else 0 := Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_mul_assoc, map_smul, smul_eq_mul, intCLM_orthoCosMode_mul]
          by_cases h : j = k
          · subst h; simp
          · have h' : j.val ≠ k.val := fun heq ↦ h (Fin.ext heq); simp [h, h']
    _ = a.ofLp k := by simp

private lemma inner_piV_eq_intCLM_iotaV (L : ℝ) (hL : 0 < L) (N : ℕ)
    (g : C(Icc 0 L, ℝ)) (b : EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪piV L hL N g, b⟫_ℝ = intCLM L hL (g * iotaV L N b) := by
  rw [PiLp.inner_apply, iotaV_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piV_apply_ofLp, mul_smul_comm, map_smul, smul_eq_mul, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, RCLike.re_to_real]

private lemma norm_piV_eq_sqrt_intCLM_sq (L : ℝ) (hL : 0 < L) (N : ℕ)
    {g : C(Icc 0 L, ℝ)} (hg : g ∈ neumannCosSubspace L N) :
    ‖piV L hL N g‖ = Real.sqrt (intCLM L hL (g * g)) := by
  have hfix : iotaV L N (piV L hL N g) = g := by
    simpa [ContinuousLinearMap.comp_apply, neumannCosProj_fix L hL N hg] using
      DFunLike.congr_fun (iotaV_comp_piV L hL N) g
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_piV_eq_intCLM_iotaV, hfix]

private lemma intCLM_mul_eq_zero_of_ker (L : ℝ) (hL : 0 < L) (N : ℕ)
    {g z : C(Icc 0 L, ℝ)} (hg : g ∈ neumannCosSubspace L N)
    (hz : neumannCosProj L hL N z = 0) : intCLM L hL (g * z) = 0 := by
  have hfix : iotaV L N (piV L hL N g) = g := by
    simpa [ContinuousLinearMap.comp_apply, neumannCosProj_fix L hL N hg] using
      DFunLike.congr_fun (iotaV_comp_piV L hL N) g
  have hpi_z : piV L hL N z = 0 := by
    have h1 := DFunLike.congr_fun (piV_comp_iotaV L hL N) (piV L hL N z)
    have h2 := DFunLike.congr_fun (iotaV_comp_piV L hL N) z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, h2, hz, map_zero]
  rw [mul_comm, ← hfix, ← inner_piV_eq_intCLM_iotaV, hpi_z, inner_zero_left]

private def neumannResolventDerivCLM (L : ℝ) (hL : 0 < L) :
    C(Icc 0 L, ℝ) →L[ℝ] C(Icc 0 L, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun x ↦ intervalNeumannResolventDeriv L (Set.IccExtend hL.le g) x.val,
        (continuousOn_intervalNeumannResolventDeriv hL
          (g.continuous.Icc_extend').continuousOn).comp_continuous
          continuous_subtypeVal (·.property)⟩
      map_add' := fun g₁ g₂ ↦ by
        ext x
        have h1 : ContinuousOn (Set.IccExtend hL.le g₁) (Icc 0 L) :=
          (g₁.continuous.Icc_extend').continuousOn
        have h2 : ContinuousOn (Set.IccExtend hL.le g₂) (Icc 0 L) :=
          (g₂.continuous.Icc_extend').continuousOn
        have hsum : Set.IccExtend hL.le (⇑(g₁ + g₂)) =
            Set.IccExtend hL.le g₁ + Set.IccExtend hL.le g₂ := by
          ext s; simp [Set.IccExtend_apply]
        change intervalNeumannResolventDeriv L (Set.IccExtend hL.le (⇑(g₁ + g₂))) x.val = _
        rw [hsum, ← deriv_intervalNeumannResolvent hL (h1.add h2) x.property,
          show intervalNeumannResolvent L (Set.IccExtend hL.le g₁ + Set.IccExtend hL.le g₂) =
            fun t ↦ intervalNeumannResolvent L (Set.IccExtend hL.le g₁) t +
              intervalNeumannResolvent L (Set.IccExtend hL.le g₂) t by
            ext t; exact intervalNeumannResolvent_add (h1.intervalIntegrable_of_Icc hL.le)
              (h2.intervalIntegrable_of_Icc hL.le) t]
        exact ((hasDerivAt_intervalNeumannResolvent hL h1 x.property).add
          (hasDerivAt_intervalNeumannResolvent hL h2 x.property)).deriv
      map_smul' := fun c g ↦ by
        ext x
        have hg : ContinuousOn (Set.IccExtend hL.le g) (Icc 0 L) :=
          (g.continuous.Icc_extend').continuousOn
        have hsm : Set.IccExtend hL.le (⇑(c • g)) = c • Set.IccExtend hL.le g := by
          ext s; simp [Set.IccExtend_apply]
        change intervalNeumannResolventDeriv L (Set.IccExtend hL.le (⇑(c • g))) x.val = _
        rw [hsm, ← deriv_intervalNeumannResolvent hL (hg.const_smul c) x.property,
          show intervalNeumannResolvent L (c • Set.IccExtend hL.le g) =
            fun t ↦ c * intervalNeumannResolvent L (Set.IccExtend hL.le g) t by
            ext t; exact intervalNeumannResolvent_smul L c (Set.IccExtend hL.le g) t]
        exact ((hasDerivAt_intervalNeumannResolvent hL hg x.property).const_mul c).deriv }
      1 fun g ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]; intro x
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Real.norm_eq_abs]
      exact abs_intervalNeumannResolventDeriv_le hL (g.continuous.Icc_extend').continuousOn
        x.property fun s hs ↦ by
          rw [Set.IccExtend_of_mem hL.le g hs]; exact g.norm_coe_le_norm ⟨s, hs⟩

private def neumannCosProjDerivCLM (L : ℝ) (hL : 0 < L) (N : ℕ) :
    C(Icc 0 L, ℝ) →L[ℝ] C(Icc 0 L, ℝ) :=
  ∑ j ∈ Finset.range (N + 1),
    ((-((j : ℝ) * π / L)) • neumannCosCoeff L hL j).smulRight
      ⟨fun x ↦ Real.sin (j * π * x.val / L), by fun_prop⟩

private lemma neumannCosProjDerivCLM_apply (L : ℝ) (hL : 0 < L) (N : ℕ)
    (g : C(Icc 0 L, ℝ)) (x : Icc 0 L) :
    neumannCosProjDerivCLM L hL N g x = ∑ j ∈ Finset.range (N + 1),
        -((j : ℝ) * π / L) * neumannCosCoeff L hL j g * Real.sin (j * π * x.val / L) := by
  simp only [neumannCosProjDerivCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, ContinuousMap.coe_mk]

private lemma hasDerivAt_cosMode_fun (L : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (j * π * t / L))
      (-((j : ℝ) * π / L) * Real.sin (j * π * x / L)) x := by
  have hcos := (show HasDerivAt (fun t : ℝ ↦ (j : ℝ) * π / L * t) ((j : ℝ) * π / L) x by
    simpa using (hasDerivAt_id x).const_mul ((j : ℝ) * π / L)).cos
  rw [show (fun t : ℝ ↦ Real.cos ((j : ℝ) * π / L * t)) =
      fun t : ℝ ↦ Real.cos (j * π * t / L) by ext t; ring_nf] at hcos
  exact hcos.congr_deriv (by rw [show (j : ℝ) * π / L * x = j * π * x / L by ring]; ring)

private lemma hasDerivAt_sinMode_fun (L : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (j * π * t / L))
      (((j : ℝ) * π / L) * Real.cos (j * π * x / L)) x := by
  have hsin := (show HasDerivAt (fun t : ℝ ↦ (j : ℝ) * π / L * t) ((j : ℝ) * π / L) x by
    simpa using (hasDerivAt_id x).const_mul ((j : ℝ) * π / L)).sin
  rw [show (fun t : ℝ ↦ Real.sin ((j : ℝ) * π / L * t)) =
      fun t : ℝ ↦ Real.sin (j * π * t / L) by ext t; ring_nf] at hsin
  exact hsin.congr_deriv (by rw [show (j : ℝ) * π / L * x = j * π * x / L by ring]; ring)

private lemma hasDerivAt_resolvent_add_cosProj (L : ℝ) (hL : 0 < L) (N : ℕ)
    (g₁ g₂ : C(Icc 0 L, ℝ)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivAt
      (fun t ↦ intervalNeumannResolvent L (Set.IccExtend hL.le g₁) t +
        ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j g₂ * Real.cos (j * π * t / L))
      ((neumannResolventDerivCLM L hL g₁ + neumannCosProjDerivCLM L hL N g₂) ⟨x, hx⟩) x := by
  have h1 := hasDerivAt_intervalNeumannResolvent hL
    (show ContinuousOn (Set.IccExtend hL.le g₁) (Icc 0 L) from
      (g₁.continuous.Icc_extend').continuousOn) hx
  have h2 : HasDerivAt
      (fun t ↦ ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j g₂ * Real.cos (j * π * t / L))
      (∑ j ∈ Finset.range (N + 1),
        neumannCosCoeff L hL j g₂ * (-((j : ℝ) * π / L) * Real.sin (j * π * x / L))) x :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_cosMode_fun L j x).const_mul _
  convert h1.add h2 using 1
  simp only [add_apply, neumannCosProjDerivCLM_apply]
  change intervalNeumannResolventDeriv L (Set.IccExtend hL.le g₁) x + _ =
    intervalNeumannResolventDeriv L (Set.IccExtend hL.le g₁) x + _
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Section 3: `C²` Neumann Bundle, Integration Helpers, IBP, Taylor, and Cauchy–Schwarz -/

private structure C2Neumann (L : ℝ) where
  val : ℝ → ℝ
  d1 : ℝ → ℝ
  d2 : ℝ → ℝ
  cont : ContinuousOn val (Icc 0 L)
  cont1 : ContinuousOn d1 (Icc 0 L)
  cont2 : ContinuousOn d2 (Icc 0 L)
  bc0 : d1 0 = 0
  bcL : d1 L = 0
  hd : ∀ x ∈ Ioo 0 L, HasDerivAt val (d1 x) x
  hd1 : ∀ x ∈ Ioo 0 L, HasDerivAt d1 (d2 x) x

private lemma continuousOn_sq_fun {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ f x ^ 2) s := by simpa [sq] using hf.fun_mul hf

private lemma int_congr_Ioo {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Ioo 0 L, f x = g x) :
    ∫ x in (0 : ℝ)..L, f x = ∫ x in (0 : ℝ)..L, g x := by
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma int_add {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, (f x + g x) = (∫ x in (0 : ℝ)..L, f x) + ∫ x in (0 : ℝ)..L, g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc hL.le)
    (hg.intervalIntegrable_of_Icc hL.le)

private lemma int_sub {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, (f x - g x) = (∫ x in (0 : ℝ)..L, f x) - ∫ x in (0 : ℝ)..L, g x :=
  intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hL.le)
    (hg.intervalIntegrable_of_Icc hL.le)

private lemma continuousOn_finset_sum' {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma int_sum {ι : Type*} {L : ℝ} (hL : 0 < L) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..L, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [int_add hL (hf a (Finset.mem_insert_self a t))
        (continuousOn_finset_sum' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def c2NeumannOfContDiff {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc 0 L))
    (hbc0 : HasDerivWithinAt v 0 (Ici 0) 0) (hbcL : HasDerivWithinAt v 0 (Iic L) L) :
    C2Neumann L := by
  have hU : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hv₁ : ContDiffOn ℝ 1 (derivWithin v (Icc 0 L)) (Icc 0 L) := hv.derivWithin hU (by norm_num)
  have hv₂ : ContDiffOn ℝ 0 (derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L)) (Icc 0 L) :=
    hv₁.derivWithin hU (by norm_num)
  exact
    { val := v, d1 := derivWithin v (Icc 0 L)
      d2 := derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L)
      cont := hv.continuousOn, cont1 := hv₁.continuousOn, cont2 := hv₂.continuousOn
      bc0 := (hbc0.mono Icc_subset_Ici_self).derivWithin (hU 0 (left_mem_Icc.2 hL.le))
      bcL := (hbcL.mono Icc_subset_Iic_self).derivWithin (hU L (right_mem_Icc.2 hL.le))
      hd := fun x hx ↦ (hv.differentiableOn (by norm_num) x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      hd1 := fun x hx ↦ (hv₁.differentiableOn (by norm_num) x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2) }

private lemma c2NeumannOfContDiff_val {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc 0 L)) (hbc0 : HasDerivWithinAt v 0 (Ici 0) 0)
    (hbcL : HasDerivWithinAt v 0 (Iic L) L) : (c2NeumannOfContDiff hL hv hbc0 hbcL).val = v := rfl

private lemma c2NeumannOfContDiff_d2_eq {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc 0 L)) (hbc0 : HasDerivWithinAt v 0 (Ici 0) 0)
    (hbcL : HasDerivWithinAt v 0 (Iic L) L) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    (c2NeumannOfContDiff hL hv hbc0 hbcL).d2 x = deriv (deriv v) x := by
  let c := c2NeumannOfContDiff hL hv hbc0 hbcL
  have hval : c.val = v := rfl
  have hEv : c.d1 =ᶠ[𝓝 x] deriv v := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simpa [hval] using (c.hd y hy).deriv.symm
  rw [← (c.hd1 x hx).deriv, hEv.deriv_eq]

private lemma integral_mul_deriv_of_Ioo {L : ℝ} (hL : 0 < L) {u u' v v' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hu' : ContinuousOn u' (Icc 0 L)) (hv' : ContinuousOn v' (Icc 0 L))
    (hdu : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x)
    (hdv : ∀ x ∈ Ioo 0 L, HasDerivAt v (v' x) x) :
    ∫ x in (0 : ℝ)..L, u x * v' x = u L * v L - u 0 * v 0 - ∫ x in (0 : ℝ)..L, u' x * v x := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le (hu.fun_mul hv)
    (fun x hx ↦ (hdu x hx).mul (hdv x hx))
    (((hu'.fun_mul hv).fun_add (hu.fun_mul hv')).intervalIntegrable_of_Icc hL.le)
  rw [int_add hL (hu'.fun_mul hv) (hu.fun_mul hv')] at hftc
  linarith

private lemma integral_cos_mul_d2_eq_zero {L : ℝ} (hL : 0 < L) (j : ℕ) (z : C2Neumann L)
    (hortho : ∫ x in (0 : ℝ)..L, z.val x * Real.cos (j * π * x / L) = 0) :
    ∫ x in (0 : ℝ)..L, Real.cos (j * π * x / L) * z.d2 x = 0 := by
  have h1 := integral_mul_deriv_of_Ioo hL
    (by fun_prop : Continuous fun x ↦ Real.cos (j * π * x / L)).continuousOn z.cont1
    (by fun_prop : Continuous fun x ↦ -((j : ℝ) * π / L) * Real.sin (j * π * x / L)).continuousOn
    z.cont2 (fun x _ ↦ hasDerivAt_cosMode_fun L j x) z.hd1
  have h2 := integral_mul_deriv_of_Ioo hL
    (by fun_prop : Continuous fun x ↦ Real.sin (j * π * x / L)).continuousOn z.cont
    (by fun_prop : Continuous fun x ↦ ((j : ℝ) * π / L) * Real.cos (j * π * x / L)).continuousOn
    z.cont1 (fun x _ ↦ hasDerivAt_sinMode_fun L j x) z.hd
  have hsinL : Real.sin (j * π * L / L) = 0 := by
    rw [mul_div_cancel_right₀ _ hL.ne', Real.sin_nat_mul_pi]
  have h3 : ∫ x in (0 : ℝ)..L, ((j : ℝ) * π / L) * Real.cos (j * π * x / L) * z.val x = 0 := by
    rw [show (fun x ↦ ((j : ℝ) * π / L) * Real.cos (j * π * x / L) * z.val x) =
        fun x ↦ ((j : ℝ) * π / L) * (z.val x * Real.cos (j * π * x / L)) by ext x; ring,
      intervalIntegral.integral_const_mul, hortho, mul_zero]
  have h4 : ∫ x in (0 : ℝ)..L, Real.sin (j * π * x / L) * z.d1 x = 0 := by
    rw [h2, hsinL, show Real.sin (j * π * 0 / L) = 0 by simp, h3]; ring
  have h5 : ∫ x in (0 : ℝ)..L, -((j : ℝ) * π / L) * Real.sin (j * π * x / L) * z.d1 x = 0 := by
    rw [show (fun x ↦ -((j : ℝ) * π / L) * Real.sin (j * π * x / L) * z.d1 x) =
        fun x ↦ -((j : ℝ) * π / L) * (Real.sin (j * π * x / L) * z.d1 x) by ext x; ring,
      intervalIntegral.integral_const_mul, h4, mul_zero]
  rw [h1, z.bcL, z.bc0, h5]; ring

private lemma abs_antideriv_taylor_le {a b Lf : ℝ} {f F : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_lip : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, |f s₁ - f s₂| ≤ Lf * |s₁ - s₂|)
    (hF_deriv : ∀ s ∈ Icc a b, HasDerivAt F (f s) s)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) :
    |F s₂ - F s₁ - f s₁ * (s₂ - s₁)| ≤ Lf / 2 * (s₂ - s₁) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ F (s₁ + t * (s₂ - s₁)) - F s₁ - t * (f s₁ * (s₂ - s₁))
  let g' : ℝ → ℝ := fun t ↦ (f (s₁ + t * (s₂ - s₁)) - f s₁) * (s₂ - s₁)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, s₁ + t * (s₂ - s₁) ∈ Icc a b := fun t ht ↦ by
    have hconv := convex_Icc a b hs₁ hs₂ (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    simpa [smul_eq_mul, show (1 - t) * s₁ + t * s₂ = s₁ + t * (s₂ - s₁) by ring] using hconv
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 := (hF_deriv _ (hseg t ht)).comp t
      (HasDerivAt.const_add s₁ (by simpa using (hasDerivAt_id t).mul_const (s₂ - s₁)))
    have h2 : HasDerivAt (fun u : ℝ ↦ u * (f s₁ * (s₂ - s₁))) (f s₁ * (s₂ - s₁)) t := by
      simpa using (hasDerivAt_id t).mul_const (f s₁ * (s₂ - s₁))
    exact ((h1.sub_const (F s₁)).fun_sub h2).congr_deriv (by dsimp [g']; ring)
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    ((hf_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ s₁ + t * (s₂ - s₁)).continuousOn
      hseg).fun_sub continuousOn_const).fun_mul continuousOn_const
  rw [show F s₂ - F s₁ - f s₁ * (s₂ - s₁) = g 1 - g 0 by
      dsimp [g]; simp only [one_mul, zero_mul, add_zero, add_sub_cancel, sub_self, sub_zero],
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hdg t (by simpa using ht))
      (hg'_cont.intervalIntegrable_of_Icc zero_le_one)]
  calc |∫ t in (0 : ℝ)..1, g' t|
      ≤ ∫ t in (0 : ℝ)..1, |g' t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, Lf * (s₂ - s₁) ^ 2 * t :=
        intervalIntegral.integral_mono_on zero_le_one
          (hg'_cont.abs.intervalIntegrable_of_Icc zero_le_one)
          ((by fun_prop : Continuous fun t : ℝ ↦ Lf * (s₂ - s₁) ^ 2 * t).intervalIntegrable 0 1)
          fun t ht ↦ by
            dsimp [g']; rw [abs_mul]
            have hlip := hf_lip _ (hseg t ht) _ hs₁
            rw [show s₁ + t * (s₂ - s₁) - s₁ = t * (s₂ - s₁) by ring, abs_mul,
              abs_of_nonneg ht.1] at hlip
            have hsq : |s₂ - s₁| * |s₂ - s₁| = (s₂ - s₁) ^ 2 := by rw [← sq, sq_abs]
            calc _ ≤ (Lf * (t * |s₂ - s₁|)) * |s₂ - s₁| :=
                  mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
              _ = Lf * t * (|s₂ - s₁| * |s₂ - s₁|) := by ring
              _ = Lf * (s₂ - s₁) ^ 2 * t := by rw [hsq]; ring
    _ = Lf / 2 * (s₂ - s₁) ^ 2 := by
        have hint : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t)
            (fun t _ ↦ by convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring)
            (continuous_id.intervalIntegrable 0 1)
          norm_num at this; exact this
        rw [intervalIntegral.integral_const_mul, hint]; ring

private lemma cauchy_schwarz_intervalIntegral {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L)) :
    |∫ x in (0 : ℝ)..L, f x * g x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..L, f x ^ 2) * Real.sqrt (∫ x in (0 : ℝ)..L, g x ^ 2) := by
  let A : ℝ := ∫ x in (0 : ℝ)..L, f x ^ 2
  let B : ℝ := ∫ x in (0 : ℝ)..L, f x * g x
  let C : ℝ := ∫ x in (0 : ℝ)..L, g x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
    rw [show (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 + (2 * t * (f x * g x) + g x ^ 2) by ext x; ring,
      int_add hL (continuousOn_const.fun_mul (continuousOn_sq_fun hf))
        ((continuousOn_const.fun_mul (hf.fun_mul hg)).fun_add (continuousOn_sq_fun hg)),
      int_add hL (continuousOn_const.fun_mul (hf.fun_mul hg)) (continuousOn_sq_fun hg),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have := hquad (-(C + 1) / (2 * B)); rw [hA0] at this
        have hsimp : (-(C + 1) / (2 * B)) ^ 2 * 0 + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
          field_simp [hne]; ring
        linarith
      simp [hA0, hB0]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (-B / A)
      rw [show (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A by
        field_simp [hApos.ne']; ring] at this
      have := mul_nonneg this hApos.le; rw [div_mul_cancel₀ _ hApos.ne'] at this; linarith
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-! ### Section 4: Lyapunov–Schmidt Reduction and Reduced Energy -/

private lemma exists_lipschitz_const_of_analyticOnNhd {m M δ : ℝ} {U : Set ℝ} {f : ℝ → ℝ}
    (hmM : m ≤ M) (hδ : 0 < δ) (hIoo_sub : Ioo (m - δ) (M + δ) ⊆ U)
    (hf_anal : AnalyticOnNhd ℝ f U) :
    ∃ Lf ≥ (0 : ℝ), ∀ s₁ ∈ Icc (m - δ / 2) (M + δ / 2),
      ∀ s₂ ∈ Icc (m - δ / 2) (M + δ / 2), |f s₁ - f s₂| ≤ Lf * |s₁ - s₂| := by
  have hsub : Icc (m - δ / 2) (M + δ / 2) ⊆ U :=
    (show Icc (m - δ / 2) (M + δ / 2) ⊆ Ioo (m - δ) (M + δ) from
      fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans hIoo_sub
  obtain ⟨s₀, -, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨m, by constructor <;> linarith⟩ : (Icc (m - δ / 2) (M + δ / 2)).Nonempty)
    ((hf_anal.deriv.continuousOn).mono hsub).abs
  refine ⟨|deriv f s₀|, abs_nonneg _, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  simpa [Real.norm_eq_abs, dist_eq_norm] using
    (convex_Icc (m - δ / 2) (M + δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ ((hf_anal s (hsub hs)).differentiableAt.hasDerivAt).hasDerivWithinAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hs₀_max hs) hs₂ hs₁

private lemma neumann_ode_resolvent_fixed {L d₁ m M : ℝ} {U : Set ℝ} {f w : ℝ → ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hU_sub : Icc m M ⊆ U) (hf_anal : AnalyticOnNhd ℝ f U)
    (hw_reg : ContDiffOn ℝ 2 w (Icc 0 L)) (hw_bds : ∀ x ∈ Icc 0 L, m ≤ w x ∧ w x ≤ M)
    (hw_ode : ∀ x ∈ Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0)
    (hw_bc : HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L) :
    let h : ℝ → ℝ := fun s ↦ d₁⁻¹ * f s + s
    let wC : C(Icc 0 L, ℝ) :=
      ⟨fun x ↦ w x.val,
        hw_reg.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
    neumannResolventCLM L hL (ContinuousMap.nemytskii h wC) = wC := by
  intro h wC
  let wc := c2NeumannOfContDiff hL hw_reg hw_bc.1 hw_bc.2
  have hval : wc.val = w := rfl
  have hcomp_cont : Continuous (fun x : Icc 0 L ↦ h (wC x)) :=
    ((continuousOn_const.fun_mul (hf_anal.continuousOn.mono hU_sub)).fun_add
      continuousOn_id).comp_continuous wC.continuous fun x ↦ hw_bds x.val x.property
  have heq := eq_intervalNeumannResolvent_of_ode hL
    ((ContinuousMap.nemytskii h wC).continuous.Icc_extend').continuousOn hw_reg.continuousOn
    (fun x hx ↦ by simpa [hval] using (wc.hd x hx).differentiableAt)
    (fun x hx ↦ by
      have hEv : wc.d1 =ᶠ[𝓝 x] deriv w := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        simpa [hval] using (wc.hd y hy).deriv.symm
      exact ((wc.hd1 x hx).congr_of_eventuallyEq hEv.symm).differentiableAt)
    (fun x hx ↦ by
      have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
      rw [Set.IccExtend_of_mem hL.le _ hxIcc, ContinuousMap.nemytskii_apply hcomp_cont ⟨x, hxIcc⟩]
      have hode := hw_ode x hx; have hd1ne : d₁ ≠ 0 := hd₁.ne'
      dsimp [h, wC]
      have : -deriv (deriv w) x = d₁⁻¹ * f (w x) := by field_simp [hd1ne]; linarith
      linarith)
    hw_bc.1 hw_bc.2
  ext x; rw [neumannResolventCLM_apply]; exact (heq x.val x.property).symm

private lemma exists_implicit_complement_map {L : ℝ} (hL : 0 < L) (N : ℕ)
    {h : ℝ → ℝ} {wC : C(Icc 0 L, ℝ)}
    (hh_an : ∀ x : Icc 0 L, AnalyticAt ℝ h (wC x))
    (hw_fix : neumannResolventCLM L hL (ContinuousMap.nemytskii h wC) = wC)
    (hsmall : ‖(neumannResolventCLM L hL).comp
      (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)‖ *
      ‖ContinuousLinearMap.mul ℝ C(Icc 0 L, ℝ) (ContinuousMap.nemytskii (deriv h) wC)‖ < 1 / 2) :
    let W : Submodule ℝ C(Icc 0 L, ℝ) := LinearMap.ker (neumannCosProj L hL N).toLinearMap
    ∃ (U_V : Set (EuclideanSpace ℝ (Fin (N + 1))))
      (ψ : EuclideanSpace ℝ (Fin (N + 1)) → W),
      IsOpen U_V ∧ piV L hL N wC ∈ U_V ∧
      (ψ (piV L hL N wC)).val = wC - neumannCosProj L hL N wC ∧
      AnalyticOnNhd ℝ ψ U_V ∧
      ∀ a ∈ U_V,
        (ψ a).val =
          (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)
            (neumannResolventCLM L hL
              (ContinuousMap.nemytskii h (iotaV L N a + (ψ a).val))) := by
  intro W
  have : CompleteSpace W :=
    (isClosed_eq (neumannCosProj L hL N).continuous continuous_const).completeSpace_coe
  let incW : W →L[ℝ] C(Icc 0 L, ℝ) := W.subtypeL
  have hmemW : ∀ g : C(Icc 0 L, ℝ),
      (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N) g ∈ W := fun g ↦ by
    change neumannCosProj L hL N (g - neumannCosProj L hL N g) = 0
    rw [map_sub, ← ContinuousLinearMap.comp_apply, neumannCosProj_idem, sub_self]
  let projW : C(Icc 0 L, ℝ) →L[ℝ] W :=
    (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N).codRestrict W hmemW
  let R := neumannResolventCLM L hL
  let a₀ : EuclideanSpace ℝ (Fin (N + 1)) := piV L hL N wC
  let z₀ : W := projW wC
  have hwC_decomp : iotaV L N a₀ + incW z₀ = wC := by
    have h1 := DFunLike.congr_fun (iotaV_comp_piV L hL N) wC
    change iotaV L N (piV L hL N wC) + (wC - neumannCosProj L hL N wC) = wC
    simp only [ContinuousLinearMap.comp_apply] at h1; rw [h1, add_sub_cancel]
  let Ψ : EuclideanSpace ℝ (Fin (N + 1)) × W → W :=
    fun p ↦ p.2 - projW (R (ContinuousMap.nemytskii h (iotaV L N p.1 + incW p.2)))
  have hΨ0 : Ψ (a₀, z₀) = 0 := by dsimp [Ψ]; rw [hwC_decomp, hw_fix, sub_self]
  have hΨ_an : AnalyticAt ℝ Ψ (a₀, z₀) := by
    let lin : EuclideanSpace ℝ (Fin (N + 1)) × W →L[ℝ] C(Icc 0 L, ℝ) :=
      (iotaV L N).comp (ContinuousLinearMap.fst ℝ _ _) +
        incW.comp (ContinuousLinearMap.snd ℝ _ _)
    have hnem : AnalyticAt ℝ (ContinuousMap.nemytskii h) (lin (a₀, z₀)) := by
      change AnalyticAt ℝ (ContinuousMap.nemytskii h) (iotaV L N a₀ + incW z₀)
      rw [hwC_decomp]; exact ContinuousMap.analyticAt_nemytskii hh_an
    exact analyticAt_snd.sub (((projW.comp R).analyticAt _).comp (hnem.comp (lin.analyticAt _)))
  let M_dh : C(Icc 0 L, ℝ) →L[ℝ] C(Icc 0 L, ℝ) :=
    ContinuousLinearMap.mul ℝ C(Icc 0 L, ℝ) (ContinuousMap.nemytskii (deriv h) wC)
  let T : W →L[ℝ] W := (projW.comp R).comp (M_dh.comp incW)
  have hprojR_le : ‖projW.comp R‖ ≤
      ‖R.comp (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    have hcomm := DFunLike.congr_fun (neumannResolventCLM_comp_neumannCosProj L hL N) g
    have hval : ((projW.comp R) g).val =
        (R.comp (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)) g := by
      change R g - neumannCosProj L hL N (R g) = R (g - neumannCosProj L hL N g)
      simp only [ContinuousLinearMap.comp_apply] at hcomm; rw [map_sub, hcomm]
    calc ‖(projW.comp R) g‖ = ‖((projW.comp R) g).val‖ := rfl
      _ = ‖(R.comp (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)) g‖ := by
        rw [hval]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ g
  have hT_lt : ‖T‖ < 1 := by
    have hincW_le : ‖incW‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by rw [one_mul]; rfl
    have h1 := (ContinuousLinearMap.opNorm_comp_le (projW.comp R) (M_dh.comp incW)).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le M_dh incW) (norm_nonneg _))
    have h2 : ‖M_dh‖ * ‖incW‖ ≤ ‖M_dh‖ := by
      simpa using mul_le_mul_of_nonneg_left hincW_le (norm_nonneg M_dh)
    have h3 : ‖T‖ ≤ ‖R.comp (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)‖ *
        ‖M_dh‖ :=
      h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hprojR_le (norm_nonneg _)))
    linarith
  let L_iso : W ≃L[ℝ] W := ContinuousLinearEquiv.ofUnit (Units.oneSub T hT_lt)
  have hderiv : HasFDerivAt (fun z : W ↦ Ψ (a₀, z)) (L_iso : W →L[ℝ] W) z₀ := by
    rw [show (L_iso : W →L[ℝ] W) = ContinuousLinearMap.id ℝ W - T by ext z; rfl]
    have h1 : HasFDerivAt (fun z : W ↦ iotaV L N a₀ + incW z) incW z₀ := by
      simpa using (hasFDerivAt_const (iotaV L N a₀) z₀).fun_add incW.hasFDerivAt
    have h2 : HasFDerivAt (ContinuousMap.nemytskii h) M_dh (iotaV L N a₀ + incW z₀) := by
      rw [hwC_decomp]; exact ContinuousMap.hasFDerivAt_nemytskii hh_an
    exact (hasFDerivAt_id z₀).sub ((projW.comp R).hasFDerivAt.comp z₀ (h2.comp z₀ h1))
  obtain ⟨U_V, _, ψ, hU_open, ha₀_mem, _, _, hψ0, hψ_an, hψ_inV, hψ_sol⟩ :=
    hΨ_an.exists_analyticOnNhd_implicit hΨ0 L_iso hderiv
  exact ⟨U_V, ψ, hU_open, ha₀_mem, by rw [hψ0]; rfl, hψ_an, fun a ha ↦
    sub_eq_zero.1 (congrArg Subtype.val ((hψ_sol a ha (ψ a) (hψ_inV a ha)).2 rfl))⟩

private lemma reduced_point_ode_and_grad {L d₁ m M δ : ℝ} {U : Set ℝ} {f F : ℝ → ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hδ : 0 < δ) (hIoo_sub : Ioo (m - δ) (M + δ) ⊆ U)
    (hf_anal : AnalyticOnNhd ℝ f U)
    (hF_anal : AnalyticOnNhd ℝ F (Ioo (m - δ) (M + δ)))
    (hF_deriv : ∀ s ∈ Ioo (m - δ) (M + δ), HasDerivAt F (f s) s)
    (N : ℕ) {U_V : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    {ψ : EuclideanSpace ℝ (Fin (N + 1)) → LinearMap.ker (neumannCosProj L hL N).toLinearMap}
    (hUV_open : IsOpen U_V) (hψ_an : AnalyticOnNhd ℝ ψ U_V)
    {a : EuclideanSpace ℝ (Fin (N + 1))} (ha_UV : a ∈ U_V)
    (hψ_eq : ∀ b ∈ U_V,
      (ψ b).val = (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)
        (neumannResolventCLM L hL
          (ContinuousMap.nemytskii (fun s ↦ d₁⁻¹ * f s + s) (iotaV L N b + (ψ b).val))))
    (hball_range : ∀ x : Icc 0 L, (iotaV L N a + (ψ a).val) x ∈ Ioo (m - δ / 2) (M + δ / 2)) :
    let h : ℝ → ℝ := fun s ↦ d₁⁻¹ * f s + s
    let uStar : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) := fun b ↦ iotaV L N b + (ψ b).val
    let qMap : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) :=
      fun b ↦ ContinuousMap.nemytskii h (uStar b)
    let pMap : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) :=
      fun b ↦ iotaV L N b - neumannResolventCLM L hL (qMap b)
    let uStarDeriv : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) :=
      fun b ↦ neumannResolventDerivCLM L hL (qMap b) + neumannCosProjDerivCLM L hL N (pMap b)
    let rStar : C(Icc 0 L, ℝ) := ∑ j ∈ Finset.range (N + 1),
      (-d₁ * (1 + ((j : ℝ) * π / L) ^ 2) * neumannCosCoeff L hL j (pMap a)) • neumannCosMode L j
    let E_red : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun b ↦
      intCLM L hL ((d₁ / 2) • (uStarDeriv b * uStarDeriv b) - ContinuousMap.nemytskii F (uStar b))
    ∃ ua : C2Neumann L,
      (∀ x (hx : x ∈ Icc 0 L), ua.val x = uStar a ⟨x, hx⟩ ∧ ua.d1 x = uStarDeriv a ⟨x, hx⟩) ∧
      (∀ x ∈ Ioo 0 L, d₁ * ua.d2 x + f (ua.val x) = Set.IccExtend hL.le rStar x) ∧
      rStar ∈ neumannCosSubspace L N ∧
      E_red a = ∫ x in (0 : ℝ)..L, (d₁ / 2 * ua.d1 x ^ 2 - F (ua.val x)) ∧
      ‖gradient E_red a‖ = Real.sqrt (∫ x in (0 : ℝ)..L, Set.IccExtend hL.le rStar x ^ 2) := by
  intro h uStar qMap pMap uStarDeriv rStar E_red
  let W : Submodule ℝ C(Icc 0 L, ℝ) := LinearMap.ker (neumannCosProj L hL N).toLinearMap
  let incW : W →L[ℝ] C(Icc 0 L, ℝ) := W.subtypeL
  let R := neumannResolventCLM L hL
  have hh_anal : AnalyticOnNhd ℝ h U := (analyticOnNhd_const.mul hf_anal).add analyticOnNhd_id
  have hu_in_Ioo : ∀ x : Icc 0 L, uStar a x ∈ Ioo (m - δ) (M + δ) := fun x ↦
    ⟨by linarith [(hball_range x).1], by linarith [(hball_range x).2]⟩
  have huStar_eq_RP : ∀ b ∈ U_V, uStar b = R (qMap b) + neumannCosProj L hL N (pMap b) :=
    fun b hb ↦ by
      have hproj_iota : neumannCosProj L hL N (iotaV L N b) = iotaV L N b := by
        have h1 := DFunLike.congr_fun (iotaV_comp_piV L hL N) (iotaV L N b)
        have h2 := DFunLike.congr_fun (piV_comp_iotaV L hL N) b
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, h2]
      change iotaV L N b + (ψ b).val =
        R (qMap b) + neumannCosProj L hL N (iotaV L N b - R (qMap b))
      rw [hψ_eq b hb, map_sub, hproj_iota]
      change iotaV L N b + (R (qMap b) - neumannCosProj L hL N (R (qMap b))) =
        R (qMap b) + (iotaV L N b - neumannCosProj L hL N (R (qMap b)))
      abel
  let Ua : ℝ → ℝ := fun t ↦ intervalNeumannResolvent L (Set.IccExtend hL.le (qMap a)) t +
    ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j (pMap a) * Real.cos (j * π * t / L)
  let Ua₁ : ℝ → ℝ := fun t ↦ intervalNeumannResolventDeriv L (Set.IccExtend hL.le (qMap a)) t +
    ∑ j ∈ Finset.range (N + 1),
      -((j : ℝ) * π / L) * neumannCosCoeff L hL j (pMap a) * Real.sin (j * π * t / L)
  let Ua₂ : ℝ → ℝ := fun t ↦
    (intervalNeumannResolvent L (Set.IccExtend hL.le (qMap a)) t - Set.IccExtend hL.le (qMap a) t) +
    ∑ j ∈ Finset.range (N + 1),
      -(((j : ℝ) * π / L) ^ 2) * neumannCosCoeff L hL j (pMap a) * Real.cos (j * π * t / L)
  have hqa_cont : ContinuousOn (Set.IccExtend hL.le (qMap a)) (Icc 0 L) :=
    ((qMap a).continuous.Icc_extend').continuousOn
  have hUa_eq : ∀ x (hx : x ∈ Icc 0 L), Ua x = uStar a ⟨x, hx⟩ ∧ Ua₁ x = uStarDeriv a ⟨x, hx⟩ :=
    fun x hx ↦ ⟨by
      dsimp only [Ua]; rw [huStar_eq_RP a ha_UV, add_apply]
      change intervalNeumannResolvent L (Set.IccExtend hL.le (qMap a)) x + _ =
        neumannResolventCLM L hL (qMap a) ⟨x, hx⟩ + neumannCosProj L hL N (pMap a) ⟨x, hx⟩
      rw [neumannResolventCLM_apply, neumannCosProj_apply]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [neumannCosMode_apply],
      by dsimp only [Ua₁, uStarDeriv]; rw [add_apply, neumannCosProjDerivCLM_apply]
         rfl⟩
  let ua : C2Neumann L :=
    { val := Ua, d1 := Ua₁, d2 := Ua₂
      cont := (continuous_intervalNeumannResolvent hL hqa_cont).continuousOn.fun_add (by fun_prop)
      cont1 := (continuousOn_intervalNeumannResolventDeriv hL hqa_cont).fun_add (by fun_prop)
      cont2 := ((continuous_intervalNeumannResolvent hL hqa_cont).continuousOn.fun_sub
        hqa_cont).fun_add (by fun_prop)
      bc0 := by dsimp [Ua₁]; rw [intervalNeumannResolventDeriv_zero]; simp
      bcL := by
        dsimp [Ua₁]; rw [intervalNeumannResolventDeriv_right, zero_add]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [show Real.sin (j * π * L / L) = 0 by
            rw [mul_div_cancel_right₀ _ hL.ne', Real.sin_nat_mul_pi], mul_zero]
      hd := fun x hx ↦ by
        rw [(hUa_eq x (Ioo_subset_Icc_self hx)).2]
        exact hasDerivAt_resolvent_add_cosProj L hL N (qMap a) (pMap a) (Ioo_subset_Icc_self hx)
      hd1 := fun x hx ↦ by
        have ha2 : HasDerivAt (fun t ↦ ∑ j ∈ Finset.range (N + 1),
              -((j : ℝ) * π / L) * neumannCosCoeff L hL j (pMap a) * Real.sin (j * π * t / L))
            (∑ j ∈ Finset.range (N + 1), -((j : ℝ) * π / L) * neumannCosCoeff L hL j (pMap a) *
                (((j : ℝ) * π / L) * Real.cos (j * π * x / L))) x :=
          HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_sinMode_fun L j x).const_mul _
        convert (hasDerivAt_intervalNeumannResolventDeriv hL hqa_cont hx).add ha2 using 1
        dsimp [Ua₂]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hrStar_mem : rStar ∈ neumannCosSubspace L N := by
    rw [neumannCosSubspace_def]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩)
  have hUa_ode : ∀ x ∈ Ioo 0 L, d₁ * ua.d2 x + f (ua.val x) = Set.IccExtend hL.le rStar x :=
    fun x hx ↦ by
      have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
      have hq_cont : Continuous (fun y : Icc 0 L ↦ h (uStar a y)) :=
        hh_anal.continuousOn.comp_continuous (uStar a).continuous fun y ↦ hIoo_sub (hu_in_Ioo y)
      have hq_x : Set.IccExtend hL.le (qMap a) x = d₁⁻¹ * f (Ua x) + Ua x := by
        rw [Set.IccExtend_of_mem hL.le (qMap a) hxIcc,
          ContinuousMap.nemytskii_apply hq_cont ⟨x, hxIcc⟩, (hUa_eq x hxIcc).1]
      rw [Set.IccExtend_of_mem hL.le rStar hxIcc]
      have hsum_r : rStar ⟨x, hxIcc⟩ = ∑ j ∈ Finset.range (N + 1),
          (-d₁ * (1 + ((j : ℝ) * π / L) ^ 2) * neumannCosCoeff L hL j (pMap a)) *
            Real.cos (j * π * x / L) := by
        simp only [rStar, FunLike.coe_sum, Finset.sum_apply, smul_apply,
          smul_eq_mul, neumannCosMode_apply]
      rw [hsum_r]; change d₁ * Ua₂ x + f (Ua x) = _; dsimp only [Ua₂]; rw [hq_x]
      have hcancel : intervalNeumannResolvent L (Set.IccExtend hL.le (qMap a)) x -
          (d₁⁻¹ * f (Ua x) + Ua x) = -d₁⁻¹ * f (Ua x) - ∑ j ∈ Finset.range (N + 1),
            neumannCosCoeff L hL j (pMap a) * Real.cos (j * π * x / L) := by dsimp only [Ua]; ring
      rw [hcancel, show d₁ * (-d₁⁻¹ * f (Ua x) -
            ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j (pMap a) * Real.cos (j * π * x / L) +
            ∑ j ∈ Finset.range (N + 1), -(((j : ℝ) * π / L) ^ 2) *
              neumannCosCoeff L hL j (pMap a) * Real.cos (j * π * x / L)) + f (Ua x) =
          d₁ * ∑ j ∈ Finset.range (N + 1),
            (-(neumannCosCoeff L hL j (pMap a) * Real.cos (j * π * x / L)) +
              -(((j : ℝ) * π / L) ^ 2) * neumannCosCoeff L hL j (pMap a) *
                Real.cos (j * π * x / L)) by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have hfd : d₁ * (-d₁⁻¹ * f (Ua x)) + f (Ua x) = 0 := by field_simp [hd₁.ne']; ring
        linarith, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hE_eq : E_red a = ∫ x in (0 : ℝ)..L, (d₁ / 2 * ua.d1 x ^ 2 - F (ua.val x)) := by
    change ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le
      ((d₁ / 2) • (uStarDeriv a * uStarDeriv a) - ContinuousMap.nemytskii F (uStar a)) x = _
    have hF_c : Continuous (fun y : Icc 0 L ↦ F (uStar a y)) :=
      hF_anal.continuousOn.comp_continuous (uStar a).continuous hu_in_Ioo
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hx; rw [Set.IccExtend_of_mem hL.le _ hx]
    simp only [sub_apply, smul_apply, mul_apply, smul_eq_mul,
      ContinuousMap.nemytskii_apply hF_c ⟨x, hx⟩]
    rw [← (hUa_eq x hx).1, ← (hUa_eq x hx).2]; ring
  have hgrad : ‖gradient E_red a‖ =
      Real.sqrt (∫ x in (0 : ℝ)..L, Set.IccExtend hL.le rStar x ^ 2) := by
    have hu_an : AnalyticAt ℝ uStar a :=
      ((iotaV L N).analyticAt a).add ((incW.analyticAt _).comp (hψ_an a ha_UV))
    have hq_an : AnalyticAt ℝ qMap a :=
      (ContinuousMap.analyticAt_nemytskii fun x ↦ hh_anal (uStar a x) (hIoo_sub (hu_in_Ioo x))).comp
        hu_an
    have hp_an : AnalyticAt ℝ pMap a := ((iotaV L N).analyticAt a).sub ((R.analyticAt _).comp hq_an)
    have hu_d1 : HasFDerivAt uStar (iotaV L N + incW.comp (fderiv ℝ ψ a)) a :=
      (iotaV L N).hasFDerivAt.add
        (incW.hasFDerivAt.comp a (hψ_an a ha_UV).differentiableAt.hasFDerivAt)
    have hq_d := hq_an.differentiableAt.hasFDerivAt
    have hp_d := hp_an.differentiableAt.hasFDerivAt
    have hu_d2 : HasFDerivAt uStar
        (R.comp (fderiv ℝ qMap a) + (neumannCosProj L hL N).comp (fderiv ℝ pMap a)) a :=
      ((R.hasFDerivAt.comp a hq_d).add
        ((neumannCosProj L hL N).hasFDerivAt.comp a hp_d)).congr_of_eventuallyEq
        (by filter_upwards [hUV_open.mem_nhds ha_UV] with b hb; exact huStar_eq_RP b hb)
    have hu'_d : HasFDerivAt uStarDeriv
        ((neumannResolventDerivCLM L hL).comp (fderiv ℝ qMap a) +
          (neumannCosProjDerivCLM L hL N).comp (fderiv ℝ pMap a)) a :=
      ((neumannResolventDerivCLM L hL).hasFDerivAt.comp a hq_d).add
        ((neumannCosProjDerivCLM L hL N).hasFDerivAt.comp a hp_d)
    let du := fderiv ℝ uStar a
    let du' := fderiv ℝ uStarDeriv a
    have hdu1 : du = iotaV L N + incW.comp (fderiv ℝ ψ a) := hu_d1.fderiv
    have hdu2 : du = R.comp (fderiv ℝ qMap a) + (neumannCosProj L hL N).comp (fderiv ℝ pMap a) :=
      hu_d2.fderiv
    have hdu' : du' = (neumannResolventDerivCLM L hL).comp (fderiv ℝ qMap a) +
        (neumannCosProjDerivCLM L hL N).comp (fderiv ℝ pMap a) := hu'_d.fderiv
    let mulDF := ContinuousLinearMap.mul ℝ C(Icc 0 L, ℝ)
      (ContinuousMap.nemytskii (deriv F) (uStar a))
    have hF_d : HasFDerivAt (ContinuousMap.nemytskii F) mulDF (uStar a) :=
      ContinuousMap.hasFDerivAt_nemytskii fun x ↦ hF_anal (uStar a x) (hu_in_Ioo x)
    have hE_d : HasFDerivAt E_red
        ((intCLM L hL).comp ((d₁ / 2) • (uStarDeriv a • du' + uStarDeriv a • du') -
          mulDF.comp du)) a :=
      (intCLM L hL).hasFDerivAt.comp a
        ((((hu'_d.congr_fderiv hdu'.symm).mul (hu'_d.congr_fderiv hdu'.symm)).const_smul
          (d₁ / 2)).sub (hF_d.comp a (hu_d1.congr_fderiv hdu1.symm)))
    have hf_c : Continuous (fun x : Icc 0 L ↦ f (uStar a x)) :=
      hf_anal.continuousOn.comp_continuous (uStar a).continuous fun x ↦ hIoo_sub (hu_in_Ioo x)
    have hderivF_eq : ContinuousMap.nemytskii (deriv F) (uStar a) =
        ContinuousMap.nemytskii f (uStar a) := by
      have hfun : (fun x : Icc 0 L ↦ deriv F (uStar a x)) = fun x ↦ f (uStar a x) :=
        funext fun x ↦ (hF_deriv (uStar a x) (hu_in_Ioo x)).deriv
      ext x
      rw [ContinuousMap.nemytskii_apply (hfun.symm ▸ hf_c) x, ContinuousMap.nemytskii_apply hf_c x]
      exact (hF_deriv (uStar a x) (hu_in_Ioo x)).deriv
    have hDE_eq : ∀ ξ : EuclideanSpace ℝ (Fin (N + 1)),
        fderiv ℝ E_red a ξ = (InnerProductSpace.toDual ℝ _ (-piV L hL N rStar)) ξ := fun ξ ↦ by
      let dq := fderiv ℝ qMap a ξ
      let dp := fderiv ℝ pMap a ξ
      let η : ℝ → ℝ := fun t ↦ intervalNeumannResolvent L (Set.IccExtend hL.le dq) t +
        ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j dp * Real.cos (j * π * t / L)
      let η' : ℝ → ℝ := Set.IccExtend hL.le (du' ξ)
      have hη_eq : ∀ x (hx : x ∈ Icc 0 L), η x = du ξ ⟨x, hx⟩ := fun x hx ↦ by
        rw [hdu2]
        simp only [add_apply, ContinuousLinearMap.comp_apply]
        change intervalNeumannResolvent L (Set.IccExtend hL.le dq) x + _ =
          neumannResolventCLM L hL dq ⟨x, hx⟩ + neumannCosProj L hL N dp ⟨x, hx⟩
        rw [neumannResolventCLM_apply, neumannCosProj_apply]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [neumannCosMode_apply]
      have hη_cont : ContinuousOn η (Icc 0 L) :=
        (continuous_intervalNeumannResolvent hL
          (dq.continuous.Icc_extend').continuousOn).continuousOn.fun_add (by fun_prop)
      have hη'_cont : ContinuousOn η' (Icc 0 L) := ((du' ξ).continuous.Icc_extend').continuousOn
      have hIBP : ∫ x in (0 : ℝ)..L, Ua₁ x * η' x = -∫ x in (0 : ℝ)..L, Ua₂ x * η x := by
        have h := integral_mul_deriv_of_Ioo hL ua.cont1 hη_cont ua.cont2 hη'_cont ua.hd1
          (fun x hx ↦ by
            have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
            have hval : η' x = (neumannResolventDerivCLM L hL dq +
                neumannCosProjDerivCLM L hL N dp) ⟨x, hxIcc⟩ := by
              dsimp [η']; rw [Set.IccExtend_of_mem hL.le (du' ξ) hxIcc, hdu']; rfl
            rw [hval]; exact hasDerivAt_resolvent_add_cosProj L hL N dq dp hxIcc)
        rw [ua.bcL, ua.bc0] at h; linarith
      have hfu_cont : ContinuousOn (fun x ↦ f (Ua x)) (Icc 0 L) :=
        hf_anal.continuousOn.comp ua.cont fun x hx ↦
          hIoo_sub (by rw [(hUa_eq x hx).1]; exact hu_in_Ioo ⟨x, hx⟩)
      have hstep1 : intCLM L hL ((d₁ / 2) • (uStarDeriv a * du' ξ + uStarDeriv a * du' ξ) -
            ContinuousMap.nemytskii f (uStar a) * du ξ) = -intCLM L hL (rStar * du ξ) := by
        change ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le _ x =
          -∫ x in (0 : ℝ)..L, Set.IccExtend hL.le _ x
        have hlhs : ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le
            ((d₁ / 2) • (uStarDeriv a * du' ξ + uStarDeriv a * du' ξ) -
              ContinuousMap.nemytskii f (uStar a) * du ξ) x =
            ∫ x in (0 : ℝ)..L, (d₁ * (Ua₁ x * η' x) - f (Ua x) * η x) :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [Set.uIcc_of_le hL.le] at hx; rw [Set.IccExtend_of_mem hL.le _ hx]
            simp only [sub_apply, smul_apply, add_apply, mul_apply, smul_eq_mul,
              ContinuousMap.nemytskii_apply hf_c ⟨x, hx⟩]
            rw [← (hUa_eq x hx).1, ← (hUa_eq x hx).2, ← hη_eq x hx,
              show du' ξ ⟨x, hx⟩ = η' x from (Set.IccExtend_of_mem hL.le (du' ξ) hx).symm]; ring
        have hrhs : ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (rStar * du ξ) x =
            ∫ x in (0 : ℝ)..L, (d₁ * (Ua₂ x * η x) + f (Ua x) * η x) :=
          int_congr_Ioo hL fun x hx ↦ by
            have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
            rw [Set.IccExtend_of_mem hL.le _ hxIcc, mul_apply, ← hη_eq x hxIcc,
              ← Set.IccExtend_of_mem hL.le rStar hxIcc, ← hUa_ode x hx]
            change (d₁ * Ua₂ x + f (Ua x)) * η x = _; ring
        rw [hlhs, hrhs, int_sub hL (continuousOn_const.fun_mul (ua.cont1.fun_mul hη'_cont))
            (hfu_cont.fun_mul hη_cont),
          int_add hL (continuousOn_const.fun_mul (ua.cont2.fun_mul hη_cont))
            (hfu_cont.fun_mul hη_cont),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIBP]
        ring
      have hdu_split : intCLM L hL (rStar * du ξ) = intCLM L hL (rStar * iotaV L N ξ) := by
        rw [hdu1, add_apply, ContinuousLinearMap.comp_apply, mul_add, map_add]
        change intCLM L hL (rStar * iotaV L N ξ) + intCLM L hL (rStar * (fderiv ℝ ψ a ξ).val) = _
        rw [intCLM_mul_eq_zero_of_ker L hL N hrStar_mem (fderiv ℝ ψ a ξ).property, add_zero]
      rw [hE_d.fderiv, InnerProductSpace.toDual_apply_apply, inner_neg_left,
        inner_piV_eq_intCLM_iotaV, ← hdu_split, ← hstep1]
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, add_apply, mulDF,
        ContinuousLinearMap.mul_apply', hderivF_eq]
      rfl
    have hgrad_at : HasGradientAt E_red (-piV L hL N rStar) a := by
      rw [hasGradientAt_iff_hasFDerivAt,
        ← show fderiv ℝ E_red a = InnerProductSpace.toDual ℝ _ (-piV L hL N rStar) from
          ContinuousLinearMap.ext hDE_eq]
      exact hE_d.differentiableAt.hasFDerivAt
    rw [hgrad_at.gradient, norm_neg, norm_piV_eq_sqrt_intCLM_sq L hL N hrStar_mem]
    change Real.sqrt (∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (rStar * rStar) x) = _
    congr 1
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hL.le] at hx
      rw [Set.IccExtend_of_mem hL.le _ hx, Set.IccExtend_of_mem hL.le _ hx]; simp [sq]
  exact ⟨ua, hUa_eq, hUa_ode, hrStar_mem, hE_eq, hgrad⟩

/-! ### Section 5: Lifting Estimate, Main Theorem, and Concrete Witnesses -/

private lemma lift_estimate_of_reduced_point {L d₁ m M δ Lf : ℝ} {f F : ℝ → ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hLf : 0 ≤ Lf) (N : ℕ)
    (hN_poinc : Lf * (L / ((N + 1 : ℝ) * π)) ^ 2 ≤ d₁ / 2)
    (hf_cont : ContinuousOn f (Icc (m - δ / 2) (M + δ / 2)))
    (hf_lip : ∀ s₁ ∈ Icc (m - δ / 2) (M + δ / 2), ∀ s₂ ∈ Icc (m - δ / 2) (M + δ / 2),
      |f s₁ - f s₂| ≤ Lf * |s₁ - s₂|)
    (hF_deriv : ∀ s ∈ Icc (m - δ / 2) (M + δ / 2), HasDerivAt F (f s) s)
    (v u : C2Neumann L) {rStar : C(Icc 0 L, ℝ)}
    (hv_mem : ∀ x ∈ Icc 0 L, v.val x ∈ Icc (m - δ / 2) (M + δ / 2))
    (hu_mem : ∀ x ∈ Icc 0 L, u.val x ∈ Icc (m - δ / 2) (M + δ / 2))
    (hr_sub : rStar ∈ neumannCosSubspace L N)
    (hr_eq : ∀ x ∈ Ioo 0 L, d₁ * u.d2 x + f (u.val x) = Set.IccExtend hL.le rStar x)
    (hortho : ∀ j ≤ N, ∫ x in (0 : ℝ)..L, (v.val x - u.val x) * Real.cos (j * π * x / L) = 0) :
    let lam : ℝ := L / ((N + 1 : ℝ) * π)
    let Ca : ℝ := (2 / d₁) * lam
    let Cb : ℝ := lam * Ca
    let Ce : ℝ := (d₁ / 2) * Ca ^ 2 + (Lf / 2) * Cb ^ 2
    let rv : ℝ → ℝ := fun x ↦ d₁ * v.d2 x + f (v.val x)
    Real.sqrt (∫ x in (0 : ℝ)..L, Set.IccExtend hL.le rStar x ^ 2) ≤
      (1 + Lf * Cb) * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) ∧
    |(∫ x in (0 : ℝ)..L, (d₁ / 2 * v.d1 x ^ 2 - F (v.val x))) -
      (∫ x in (0 : ℝ)..L, (d₁ / 2 * u.d1 x ^ 2 - F (u.val x)))| ≤
      Ce * ∫ x in (0 : ℝ)..L, rv x ^ 2 := by
  intro lam Ca Cb Ce rv
  let z : C2Neumann L :=
    { val := fun x ↦ v.val x - u.val x, d1 := fun x ↦ v.d1 x - u.d1 x
      d2 := fun x ↦ v.d2 x - u.d2 x
      cont := v.cont.fun_sub u.cont, cont1 := v.cont1.fun_sub u.cont1
      cont2 := v.cont2.fun_sub u.cont2
      bc0 := by simp [v.bc0, u.bc0], bcL := by simp [v.bcL, u.bcL]
      hd := fun x hx ↦ (v.hd x hx).sub (u.hd x hx)
      hd1 := fun x hx ↦ (v.hd1 x hx).sub (u.hd1 x hx) }
  let rs : ℝ → ℝ := Set.IccExtend hL.le rStar
  have hrs_cont : ContinuousOn rs (Icc 0 L) := (rStar.continuous.Icc_extend').continuousOn
  have hfv_cont : ContinuousOn (fun x ↦ f (v.val x)) (Icc 0 L) := hf_cont.comp v.cont hv_mem
  have hfu_cont : ContinuousOn (fun x ↦ f (u.val x)) (Icc 0 L) := hf_cont.comp u.cont hu_mem
  have hrv_cont : ContinuousOn rv (Icc 0 L) := (continuousOn_const.fun_mul v.cont2).fun_add hfv_cont
  have hlam_pos : 0 < lam := by positivity
  have hrs_ortho : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 L) →
      (∀ j ≤ N, ∫ x in (0 : ℝ)..L, g x * Real.cos (j * π * x / L) = 0) →
      ∫ x in (0 : ℝ)..L, rs x * g x = 0 := fun g hg hgo ↦ by
    have hcongr : ∫ x in (0 : ℝ)..L, rs x * g x = ∫ x in (0 : ℝ)..L, ∑ j ∈ Finset.range (N + 1),
        neumannCosCoeff L hL j rStar * (g x * Real.cos (j * π * x / L)) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hL.le] at hx; dsimp [rs]; rw [Set.IccExtend_of_mem hL.le rStar hx]
        conv_lhs => rw [← neumannCosProj_fix L hL N hr_sub]
        rw [neumannCosProj_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [neumannCosMode_apply]; ring
    rw [hcongr, int_sum hL (Finset.range (N + 1)) _ fun j _ ↦ continuousOn_const.fun_mul
      (hg.fun_mul (by fun_prop : Continuous fun x ↦ Real.cos (j * π * x / L)).continuousOn)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [intervalIntegral.integral_const_mul, hgo j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
        mul_zero]
  have hrs_ortho_z : ∫ x in (0 : ℝ)..L, rs x * z.val x = 0 := hrs_ortho z.val z.cont hortho
  have hrs_ortho_z₂ : ∫ x in (0 : ℝ)..L, rs x * z.d2 x = 0 :=
    hrs_ortho z.d2 z.cont2 fun j hj ↦ by
      simpa [mul_comm] using integral_cos_mul_d2_eq_zero hL j z (hortho j hj)
  have hpoinc : ∫ x in (0 : ℝ)..L, z.val x ^ 2 ≤ lam ^ 2 * ∫ x in (0 : ℝ)..L, z.d1 x ^ 2 := by
    simpa [lam, sub_zero] using interval_neumann_poincare_of_continuousOn_deriv hL N z.cont z.cont1
      z.hd (fun j hj ↦ by simpa [sub_zero] using hortho j hj)
  have hz_norm_le : Real.sqrt (∫ x in (0 : ℝ)..L, z.val x ^ 2) ≤
      lam * Real.sqrt (∫ x in (0 : ℝ)..L, z.d1 x ^ 2) :=
    (Real.sqrt_le_sqrt hpoinc).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le])
  have hIBP_z : ∫ x in (0 : ℝ)..L, z.val x * z.d2 x = -∫ x in (0 : ℝ)..L, z.d1 x ^ 2 := by
    have h := integral_mul_deriv_of_Ioo hL z.cont z.cont1 z.cont1 z.cont2 z.hd z.hd1
    rw [z.bcL, z.bc0, show (fun x ↦ z.d1 x * z.d1 x) = fun x ↦ z.d1 x ^ 2 by ext x; ring] at h
    linarith
  have hdiff_id : ∫ x in (0 : ℝ)..L, rv x * z.val x =
      -d₁ * (∫ x in (0 : ℝ)..L, z.d1 x ^ 2) +
        ∫ x in (0 : ℝ)..L, (f (v.val x) - f (u.val x)) * z.val x := by
    have h1 : ∫ x in (0 : ℝ)..L, (rv x - rs x) * z.val x = ∫ x in (0 : ℝ)..L, rv x * z.val x := by
      rw [show (fun x ↦ (rv x - rs x) * z.val x) = fun x ↦ rv x * z.val x - rs x * z.val x by
          ext x; ring,
        int_sub hL (hrv_cont.fun_mul z.cont) (hrs_cont.fun_mul z.cont), hrs_ortho_z, sub_zero]
    have h2 : ∫ x in (0 : ℝ)..L, (rv x - rs x) * z.val x =
        ∫ x in (0 : ℝ)..L, (d₁ * (z.val x * z.d2 x) + (f (v.val x) - f (u.val x)) * z.val x) :=
      int_congr_Ioo hL fun x hx ↦ by
        have hre := hr_eq x hx; dsimp [rv, rs, z]; rw [← hre]; ring
    rw [← h1, h2, int_add hL (continuousOn_const.fun_mul (z.cont.fun_mul z.cont2))
        ((hfv_cont.fun_sub hfu_cont).fun_mul z.cont),
      intervalIntegral.integral_const_mul, hIBP_z]
    ring
  have hhalf_z₁ : (d₁ / 2) * ∫ x in (0 : ℝ)..L, z.d1 x ^ 2 ≤
      lam * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, z.d1 x ^ 2) := by
    have hlip_int : |∫ x in (0 : ℝ)..L, (f (v.val x) - f (u.val x)) * z.val x| ≤
        Lf * ∫ x in (0 : ℝ)..L, z.val x ^ 2 :=
      (intervalIntegral.abs_integral_le_integral_abs hL.le).trans
        ((intervalIntegral.integral_mono_on hL.le
          (((hfv_cont.fun_sub hfu_cont).fun_mul z.cont).abs.intervalIntegrable_of_Icc hL.le)
          ((continuousOn_const.fun_mul (continuousOn_sq_fun z.cont)).intervalIntegrable_of_Icc
            hL.le) fun x hx ↦ by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (hf_lip _ (hv_mem x hx) _ (hu_mem x hx))
              (abs_nonneg _)).trans_eq (by rw [mul_assoc, ← sq, sq_abs])).trans_eq
          (intervalIntegral.integral_const_mul _ _))
    have h2 : ∫ x in (0 : ℝ)..L, (f (v.val x) - f (u.val x)) * z.val x ≤
        (d₁ / 2) * ∫ x in (0 : ℝ)..L, z.d1 x ^ 2 :=
      (le_abs_self _).trans <| hlip_int.trans <|
        ((mul_le_mul_of_nonneg_left hpoinc hLf).trans_eq (by ring)).trans <|
          mul_le_mul_of_nonneg_right hN_poinc
            (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    have h3 : -∫ x in (0 : ℝ)..L, rv x * z.val x ≤
        lam * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..L, z.d1 x ^ 2) :=
      (neg_le_abs _).trans ((cauchy_schwarz_intervalIntegral hL hrv_cont z.cont).trans
        ((mul_le_mul_of_nonneg_left hz_norm_le (Real.sqrt_nonneg _)).trans_eq (by ring)))
    linarith [hdiff_id]
  have hz₁_norm_le : Real.sqrt (∫ x in (0 : ℝ)..L, z.d1 x ^ 2) ≤
      Ca * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) := by
    set S₁ := Real.sqrt (∫ x in (0 : ℝ)..L, z.d1 x ^ 2)
    by_cases h0 : S₁ = 0
    · rw [h0]; positivity
    · have hmul : (d₁ / 2 * S₁) * S₁ ≤ (lam * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2)) * S₁ := by
        rw [mul_assoc, ← sq, Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le fun _ _ ↦
          sq_nonneg _)]
        exact hhalf_z₁
      have hdiv := le_of_mul_le_mul_right hmul (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))
      dsimp [Ca]; rw [show S₁ = (2 / d₁) * (d₁ / 2 * S₁) by field_simp [hd₁.ne'], mul_assoc]
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hz_norm_rv : Real.sqrt (∫ x in (0 : ℝ)..L, z.val x ^ 2) ≤
      Cb * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) :=
    hz_norm_le.trans
      ((mul_le_mul_of_nonneg_left hz₁_norm_le hlam_pos.le).trans_eq (by dsimp [Cb]; ring))
  have hrs_norm_le : Real.sqrt (∫ x in (0 : ℝ)..L, rs x ^ 2) ≤
      (1 + Lf * Cb) * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) := by
    have hrs_sq_eq : ∫ x in (0 : ℝ)..L, rs x ^ 2 = (∫ x in (0 : ℝ)..L, rs x * rv x) -
        ∫ x in (0 : ℝ)..L, rs x * (f (v.val x) - f (u.val x)) := by
      have hc : ∫ x in (0 : ℝ)..L, rs x ^ 2 = ∫ x in (0 : ℝ)..L,
          (rs x * rv x - d₁ * (rs x * z.d2 x) - rs x * (f (v.val x) - f (u.val x))) :=
        int_congr_Ioo hL fun x hx ↦ by
          have hre := hr_eq x hx; dsimp [rv, rs, z]; rw [← hre]; ring
      rw [hc, int_sub hL ((hrs_cont.fun_mul hrv_cont).fun_sub
          (continuousOn_const.fun_mul (hrs_cont.fun_mul z.cont2)))
        (hrs_cont.fun_mul (hfv_cont.fun_sub hfu_cont)),
        int_sub hL (hrs_cont.fun_mul hrv_cont)
          (continuousOn_const.fun_mul (hrs_cont.fun_mul z.cont2)),
        intervalIntegral.integral_const_mul, hrs_ortho_z₂, mul_zero, sub_zero]
    have hlip_L2 : Real.sqrt (∫ x in (0 : ℝ)..L, (f (v.val x) - f (u.val x)) ^ 2) ≤
        Lf * Real.sqrt (∫ x in (0 : ℝ)..L, z.val x ^ 2) := by
      have h1 : ∫ x in (0 : ℝ)..L, (f (v.val x) - f (u.val x)) ^ 2 ≤
          Lf ^ 2 * ∫ x in (0 : ℝ)..L, z.val x ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hL.le
          ((continuousOn_sq_fun (hfv_cont.fun_sub hfu_cont)).intervalIntegrable_of_Icc hL.le)
          ((continuousOn_const.fun_mul (continuousOn_sq_fun z.cont)).intervalIntegrable_of_Icc
            hL.le) fun x hx ↦ ?_
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hf_lip _ (hv_mem x hx) _ (hu_mem x hx)) 2
        rwa [sq_abs, mul_pow, sq_abs] at hsq
      exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLf])
    set Sr := Real.sqrt (∫ x in (0 : ℝ)..L, rs x ^ 2)
    by_cases h0 : Sr = 0
    · rw [h0]; positivity
    · have hterm1 : ∫ x in (0 : ℝ)..L, rs x * rv x ≤
          Sr * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) :=
        (le_abs_self _).trans (cauchy_schwarz_intervalIntegral hL hrs_cont hrv_cont)
      have hterm2 : -∫ x in (0 : ℝ)..L, rs x * (f (v.val x) - f (u.val x)) ≤
          Sr * (Lf * Cb * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2)) :=
        (neg_le_abs _).trans ((cauchy_schwarz_intervalIntegral hL hrs_cont
          (hfv_cont.fun_sub hfu_cont)).trans
          ((mul_le_mul_of_nonneg_left (hlip_L2.trans (mul_le_mul_of_nonneg_left hz_norm_rv hLf))
            (Real.sqrt_nonneg _)).trans_eq (by ring)))
      have hSr_sq : Sr ^ 2 = ∫ x in (0 : ℝ)..L, rs x ^ 2 :=
        Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
      exact le_of_mul_le_mul_right (by nlinarith [hSr_sq, hrs_sq_eq])
        (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))
  have hE_diff : |(∫ x in (0 : ℝ)..L, (d₁ / 2 * v.d1 x ^ 2 - F (v.val x))) -
      (∫ x in (0 : ℝ)..L, (d₁ / 2 * u.d1 x ^ 2 - F (u.val x)))| ≤
      Ce * ∫ x in (0 : ℝ)..L, rv x ^ 2 := by
    have hF_cont : ContinuousOn F (Icc (m - δ / 2) (M + δ / 2)) := fun s hs ↦
      (hF_deriv s hs).continuousAt.continuousWithinAt
    have hFv_cont : ContinuousOn (fun x ↦ F (v.val x)) (Icc 0 L) := hF_cont.comp v.cont hv_mem
    have hFu_cont : ContinuousOn (fun x ↦ F (u.val x)) (Icc 0 L) := hF_cont.comp u.cont hu_mem
    have hIBP_uz : ∫ x in (0 : ℝ)..L, u.d1 x * z.d1 x = -∫ x in (0 : ℝ)..L, u.d2 x * z.val x := by
      have h := integral_mul_deriv_of_Ioo hL u.cont1 z.cont u.cont2 z.cont1 u.hd1 z.hd
      rw [u.bcL, u.bc0] at h; linarith
    have hcross : ∫ x in (0 : ℝ)..L, (d₁ * u.d1 x * z.d1 x - f (u.val x) * z.val x) = 0 := by
      rw [int_sub hL ((continuousOn_const.fun_mul u.cont1).fun_mul z.cont1)
          (hfu_cont.fun_mul z.cont),
        show (fun x ↦ d₁ * u.d1 x * z.d1 x) = fun x ↦ d₁ * (u.d1 x * z.d1 x) by ext x; ring,
        intervalIntegral.integral_const_mul, hIBP_uz]
      have hzero : ∫ x in (0 : ℝ)..L, (d₁ * (u.d2 x * z.val x) + f (u.val x) * z.val x) = 0 :=
        (int_congr_Ioo hL fun x hx ↦ by
          have hre := hr_eq x hx; dsimp [rs]; rw [← hre]; ring).trans hrs_ortho_z
      rw [int_add hL (continuousOn_const.fun_mul (u.cont2.fun_mul z.cont))
          (hfu_cont.fun_mul z.cont), intervalIntegral.integral_const_mul] at hzero
      linarith
    have hE_eq : (∫ x in (0 : ℝ)..L, (d₁ / 2 * v.d1 x ^ 2 - F (v.val x))) -
        (∫ x in (0 : ℝ)..L, (d₁ / 2 * u.d1 x ^ 2 - F (u.val x))) =
        (d₁ / 2) * (∫ x in (0 : ℝ)..L, z.d1 x ^ 2) -
          ∫ x in (0 : ℝ)..L, (F (v.val x) - F (u.val x) - f (u.val x) * z.val x) := by
      rw [← int_sub hL ((continuousOn_const.fun_mul (continuousOn_sq_fun v.cont1)).fun_sub hFv_cont)
          ((continuousOn_const.fun_mul (continuousOn_sq_fun u.cont1)).fun_sub hFu_cont),
        show (fun x ↦ (d₁ / 2 * v.d1 x ^ 2 - F (v.val x)) - (d₁ / 2 * u.d1 x ^ 2 - F (u.val x))) =
          fun x ↦ (d₁ / 2 * z.d1 x ^ 2 - (F (v.val x) - F (u.val x) - f (u.val x) * z.val x)) +
            (d₁ * u.d1 x * z.d1 x - f (u.val x) * z.val x) by ext x; dsimp [z]; ring,
        int_add hL ((continuousOn_const.fun_mul (continuousOn_sq_fun z.cont1)).fun_sub
            ((hFv_cont.fun_sub hFu_cont).fun_sub (hfu_cont.fun_mul z.cont)))
          (((continuousOn_const.fun_mul u.cont1).fun_mul z.cont1).fun_sub
            (hfu_cont.fun_mul z.cont)),
        hcross, add_zero,
        int_sub hL (continuousOn_const.fun_mul (continuousOn_sq_fun z.cont1))
          ((hFv_cont.fun_sub hFu_cont).fun_sub (hfu_cont.fun_mul z.cont)),
        intervalIntegral.integral_const_mul]
    have htay : |∫ x in (0 : ℝ)..L, (F (v.val x) - F (u.val x) - f (u.val x) * z.val x)| ≤
        (Lf / 2) * ∫ x in (0 : ℝ)..L, z.val x ^ 2 :=
      (intervalIntegral.abs_integral_le_integral_abs hL.le).trans
        ((intervalIntegral.integral_mono_on hL.le
          (((hFv_cont.fun_sub hFu_cont).fun_sub
            (hfu_cont.fun_mul z.cont)).abs.intervalIntegrable_of_Icc hL.le)
          ((continuousOn_const.fun_mul (continuousOn_sq_fun z.cont)).intervalIntegrable_of_Icc
            hL.le)
          fun x hx ↦ abs_antideriv_taylor_le hf_cont hf_lip hF_deriv (hu_mem x hx)
            (hv_mem x hx)).trans_eq (intervalIntegral.integral_const_mul _ _))
    have hsq_of : ∀ {g : ℝ → ℝ} {c : ℝ},
        Real.sqrt (∫ x in (0 : ℝ)..L, g x ^ 2) ≤ c * Real.sqrt (∫ x in (0 : ℝ)..L, rv x ^ 2) →
        ∫ x in (0 : ℝ)..L, g x ^ 2 ≤ c ^ 2 * ∫ x in (0 : ℝ)..L, rv x ^ 2 := fun h ↦ by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _), mul_pow,
        Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)] at h1
    rw [hE_eq]
    have hnn_z1 : 0 ≤ (d₁ / 2) * ∫ x in (0 : ℝ)..L, z.d1 x ^ 2 :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    calc _ ≤ (d₁ / 2) * (∫ x in (0 : ℝ)..L, z.d1 x ^ 2) +
            |∫ x in (0 : ℝ)..L, (F (v.val x) - F (u.val x) - f (u.val x) * z.val x)| :=
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hnn_z1])
      _ ≤ (d₁ / 2) * (Ca ^ 2 * ∫ x in (0 : ℝ)..L, rv x ^ 2) +
            (Lf / 2) * (Cb ^ 2 * ∫ x in (0 : ℝ)..L, rv x ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsq_of hz₁_norm_le) (by positivity))
            (htay.trans (mul_le_mul_of_nonneg_left (hsq_of hz_norm_rv) (by positivity)))
      _ = Ce * ∫ x in (0 : ℝ)..L, rv x ^ 2 := by dsimp [Ce]; ring
  exact ⟨hrs_norm_le, hE_diff⟩


/-- **Real-analytic Lyapunov–Schmidt reduction for 1D Neumann equilibria.**
Near a classical `C²([0, L])` steady state `w` of `d₁ w'' + f(w) = 0` with homogeneous Neumann
boundary conditions and values in `[m, M]`, where `f` is real-analytic on `U ⊇ (m - δ, M + δ)`
with real-analytic antiderivative `F` (`F' = f`) on `(m - δ, M + δ)`, there exist a cutoff
`N : ℕ`, a center `a₀ ∈ EuclideanSpace ℝ (Fin (N + 1))`, a real-analytic reduced energy `E_red`
around `a₀` with `E_red a₀ = E(w)`, and constants `Ce, Cg ≥ 0` such that for every `r > 0` there
is `σ > 0` for which every `C²([0, L])` homogeneous Neumann function `v` with `‖v - w‖_∞ < σ`
admits a projected coordinate `a ∈ B(a₀, r)` satisfying the quadratic energy-lifting bound
`|E(v) - E_red a| ≤ Ce * ‖d₁ v'' + f(v)‖_{L²}²` and the gradient comparison bound
`‖∇ E_red a‖ ≤ Cg * ‖d₁ v'' + f(v)‖_{L²}`. -/
theorem exists_neumann_lyapunov_schmidt_reduction
    {L d₁ m M δ : ℝ} {U : Set ℝ} {f F w : ℝ → ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hmM : m ≤ M) (hδ : 0 < δ)
    (hU_sub : Set.Icc m M ⊆ U)
    (hIoo_sub : Set.Ioo (m - δ) (M + δ) ⊆ U)
    (hf_anal : AnalyticOnNhd ℝ f U)
    (hF_anal : AnalyticOnNhd ℝ F (Set.Ioo (m - δ) (M + δ)))
    (hF_deriv : ∀ s ∈ Set.Ioo (m - δ) (M + δ), HasDerivAt F (f s) s)
    (hw_reg : ContDiffOn ℝ 2 w (Set.Icc 0 L))
    (hw_bds : ∀ x ∈ Set.Icc 0 L, m ≤ w x ∧ w x ≤ M)
    (hw_ode : ∀ x ∈ Set.Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0)
    (hw_bc : HasDerivWithinAt w 0 (Set.Ici 0) 0 ∧ HasDerivWithinAt w 0 (Set.Iic L) L) :
    ∃ (N : ℕ) (a₀ : EuclideanSpace ℝ (Fin (N + 1)))
      (E_red : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (Ce Cg : ℝ),
      0 ≤ Ce ∧ 0 ≤ Cg ∧ AnalyticAt ℝ E_red a₀ ∧
      E_red a₀ = ∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin w (Set.Icc 0 L) x ^ 2 - F (w x)) ∧
      ∀ r > (0 : ℝ), ∃ σ > (0 : ℝ),
        ∀ v : ℝ → ℝ,
          ContDiffOn ℝ 2 v (Set.Icc 0 L) →
          HasDerivWithinAt v 0 (Set.Ici 0) 0 →
          HasDerivWithinAt v 0 (Set.Iic L) L →
          (∀ x ∈ Set.Icc 0 L, |v x - w x| < σ) →
          ∃ a ∈ Metric.ball a₀ r,
            |(∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin v (Set.Icc 0 L) x ^ 2 - F (v x))) -
              E_red a| ≤ Ce * ∫ x in (0 : ℝ)..L, (d₁ * deriv (deriv v) x + f (v x)) ^ 2 ∧
            ‖gradient E_red a‖ ≤
              Cg * Real.sqrt (∫ x in (0 : ℝ)..L, (d₁ * deriv (deriv v) x + f (v x)) ^ 2) := by
  let h : ℝ → ℝ := fun s ↦ d₁⁻¹ * f s + s
  let wC : C(Icc 0 L, ℝ) :=
    ⟨fun x ↦ w x.val,
      hw_reg.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hh_anal : AnalyticOnNhd ℝ h U := (analyticOnNhd_const.mul hf_anal).add analyticOnNhd_id
  have hw_fix : neumannResolventCLM L hL (ContinuousMap.nemytskii h wC) = wC :=
    neumann_ode_resolvent_fixed hL hd₁ hU_sub hf_anal hw_reg hw_bds hw_ode hw_bc
  obtain ⟨Lf, hLf_nn, hf_lip⟩ := exists_lipschitz_const_of_analyticOnNhd hmM hδ hIoo_sub hf_anal
  let M_dh : ℝ := ‖ContinuousLinearMap.mul ℝ C(Icc 0 L, ℝ) (ContinuousMap.nemytskii (deriv h) wC)‖
  let K_N : ℝ := max (2 * L ^ 2 * (M_dh + 1) / π) (Real.sqrt (2 * Lf / d₁) * L / π)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt K_N
  have hN_gt' : K_N < (N + 1 : ℝ) := hN_gt.trans (by linarith)
  have hN_small : ‖(neumannResolventCLM L hL).comp
      (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - neumannCosProj L hL N)‖ * M_dh < 1 / 2 := by
    have h2' := (div_lt_iff₀ Real.pi_pos).1 ((le_max_left _ _).trans_lt hN_gt')
    calc _ ≤ (L ^ 2 / ((N + 1 : ℝ) * π)) * M_dh :=
          mul_le_mul_of_nonneg_right (norm_neumannResolventCLM_comp_sub_neumannCosProj_le L hL N)
            (norm_nonneg _)
      _ < (L ^ 2 / ((N + 1 : ℝ) * π)) * (M_dh + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ < 1 / 2 := by rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hN_poinc : Lf * (L / ((N + 1 : ℝ) * π)) ^ 2 ≤ d₁ / 2 := by
    have h2' := (div_lt_iff₀ Real.pi_pos).1 ((le_max_right _ _).trans_lt hN_gt')
    have h3 : Real.sqrt (2 * Lf / d₁) * (L / ((N + 1 : ℝ) * π)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]; linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h4
    have h6 := mul_le_mul_of_nonneg_left
      (show (2 / d₁) * (Lf * (L / ((N + 1 : ℝ) * π)) ^ 2) ≤ 1 by convert h4 using 1; ring)
      (show 0 ≤ d₁ / 2 by positivity)
    have hsimp : d₁ / 2 * (2 / d₁ * (Lf * (L / ((N + 1 : ℝ) * π)) ^ 2)) =
        Lf * (L / ((N + 1 : ℝ) * π)) ^ 2 := by field_simp [hd₁.ne']
    linarith
  obtain ⟨U_V, ψ, hUV_open, ha₀_mem, hψ0_val, hψ_an, hψ_eq⟩ :=
    exists_implicit_complement_map hL N
      (fun x ↦ hh_anal (wC x) (hU_sub (hw_bds x.val x.property))) hw_fix hN_small
  let a₀ : EuclideanSpace ℝ (Fin (N + 1)) := piV L hL N wC
  let W : Submodule ℝ C(Icc 0 L, ℝ) := LinearMap.ker (neumannCosProj L hL N).toLinearMap
  let incW : W →L[ℝ] C(Icc 0 L, ℝ) := W.subtypeL
  let uStar : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) := fun a ↦ iotaV L N a + incW (ψ a)
  let qMap : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) :=
    fun a ↦ ContinuousMap.nemytskii h (uStar a)
  let pMap : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) :=
    fun a ↦ iotaV L N a - neumannResolventCLM L hL (qMap a)
  let uStarDeriv : EuclideanSpace ℝ (Fin (N + 1)) → C(Icc 0 L, ℝ) :=
    fun a ↦ neumannResolventDerivCLM L hL (qMap a) + neumannCosProjDerivCLM L hL N (pMap a)
  let E_red : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun a ↦
    intCLM L hL ((d₁ / 2) • (uStarDeriv a * uStarDeriv a) - ContinuousMap.nemytskii F (uStar a))
  have huStar_a₀ : uStar a₀ = wC := by
    have h1 := DFunLike.congr_fun (iotaV_comp_piV L hL N) wC
    simp only [ContinuousLinearMap.comp_apply] at h1
    change iotaV L N a₀ + (ψ a₀).val = wC; rw [hψ0_val, h1, add_sub_cancel]
  have huStar_cont : ContinuousAt uStar a₀ :=
    (iotaV L N).continuous.continuousAt.add
      (incW.continuous.continuousAt.comp (hψ_an a₀ ha₀_mem).continuousAt)
  obtain ⟨r_bds, hr_bds_pos, hr_bds_sub⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (hUV_open.mem_nhds ha₀_mem)
      (huStar_cont.preimage_mem_nhds (huStar_a₀.symm ▸ Metric.ball_mem_nhds wC (half_pos hδ))))
  have huStar_range : ∀ a ∈ Metric.ball a₀ r_bds, ∀ x : Icc 0 L,
      uStar a x ∈ Ioo (m - δ / 2) (M + δ / 2) := fun a ha x ↦ by
    have hdist : |uStar a x - w x.val| < δ / 2 :=
      lt_of_le_of_lt (by simpa [wC, Real.norm_eq_abs] using (uStar a - wC).norm_coe_le_norm x)
        (by simpa [dist_eq_norm, huStar_a₀] using (hr_bds_sub ha).2)
    rw [abs_lt] at hdist
    exact ⟨by linarith [(hw_bds x.val x.property).1], by linarith [(hw_bds x.val x.property).2]⟩
  have hE_red_an : AnalyticAt ℝ E_red a₀ := by
    have ha₀_b : a₀ ∈ Metric.ball a₀ r_bds := Metric.mem_ball_self hr_bds_pos
    have hu_in : ∀ x : Icc 0 L, uStar a₀ x ∈ Ioo (m - δ) (M + δ) := fun x ↦
      ⟨by linarith [(huStar_range a₀ ha₀_b x).1], by linarith [(huStar_range a₀ ha₀_b x).2]⟩
    have hu_an : AnalyticAt ℝ uStar a₀ :=
      ((iotaV L N).analyticAt a₀).add ((incW.analyticAt _).comp (hψ_an a₀ ha₀_mem))
    have hq_an : AnalyticAt ℝ qMap a₀ :=
      (ContinuousMap.analyticAt_nemytskii fun x ↦ hh_anal _ (hIoo_sub (hu_in x))).comp hu_an
    have hp_an : AnalyticAt ℝ pMap a₀ :=
      ((iotaV L N).analyticAt a₀).sub (((neumannResolventCLM L hL).analyticAt _).comp hq_an)
    have hu'_an : AnalyticAt ℝ uStarDeriv a₀ :=
      (((neumannResolventDerivCLM L hL).analyticAt _).comp hq_an).add
        (((neumannCosProjDerivCLM L hL N).analyticAt _).comp hp_an)
    exact ((intCLM L hL).analyticAt _).comp
      (((analyticAt_const (v := d₁ / 2)).smul (hu'_an.mul hu'_an)).sub
        ((ContinuousMap.analyticAt_nemytskii fun x ↦ hF_anal _ (hu_in x)).comp hu_an))
  have hE_red_a₀ : E_red a₀ =
      ∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin w (Icc 0 L) x ^ 2 - F (w x)) := by
    obtain ⟨ua₀, hua₀_eq, -, -, hEa₀, -⟩ :=
      reduced_point_ode_and_grad hL hd₁ hδ hIoo_sub hf_anal hF_anal hF_deriv N
        hUV_open hψ_an ha₀_mem hψ_eq (huStar_range a₀ (Metric.mem_ball_self hr_bds_pos))
    exact hEa₀.trans (int_congr_Ioo hL fun x hx ↦ by
      have hEq_Icc : ∀ y ∈ Icc 0 L, ua₀.val y = w y := fun y hy ↦ by
        have h1 : ua₀.val y = uStar a₀ ⟨y, hy⟩ := (hua₀_eq y hy).1
        rwa [huStar_a₀] at h1
      have hdw : derivWithin w (Icc 0 L) x = ua₀.d1 x :=
        ((ua₀.hd x hx).hasDerivWithinAt.congr (fun y hy ↦ (hEq_Icc y hy).symm)
          (hEq_Icc x (Ioo_subset_Icc_self hx)).symm).derivWithin
          (uniqueDiffOn_Icc hL x (Ioo_subset_Icc_self hx))
      rw [hEq_Icc x (Ioo_subset_Icc_self hx), hdw])
  have hIcc_sub_Ioo : Icc (m - δ / 2) (M + δ / 2) ⊆ Ioo (m - δ) (M + δ) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let lam : ℝ := L / ((N + 1 : ℝ) * π)
  let Ca : ℝ := (2 / d₁) * lam
  let Cb : ℝ := lam * Ca
  let Ce : ℝ := (d₁ / 2) * Ca ^ 2 + (Lf / 2) * Cb ^ 2
  let Cg : ℝ := 1 + Lf * Cb
  refine ⟨N, a₀, E_red, Ce, Cg, by positivity, by positivity, hE_red_an, hE_red_a₀,
    fun r hr ↦ ?_⟩
  let r_min : ℝ := min r_bds r
  have hr_min_pos : 0 < r_min := lt_min hr_bds_pos hr
  let σ : ℝ := min (δ / 2) (r_min / (‖piV L hL N‖ + 1))
  have hσ_pos : 0 < σ := lt_min (half_pos hδ) (div_pos hr_min_pos (by positivity))
  refine ⟨σ, hσ_pos, fun v hv_reg hv_bc0 hv_bcL hv_c0 ↦ ?_⟩
  let vc := c2NeumannOfContDiff hL hv_reg hv_bc0 hv_bcL
  let vC : C(Icc 0 L, ℝ) :=
    ⟨fun x ↦ v x.val, vc.cont.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  let a : EuclideanSpace ℝ (Fin (N + 1)) := piV L hL N vC
  have hv_mem : ∀ x ∈ Icc 0 L, v x ∈ Icc (m - δ / 2) (M + δ / 2) := fun x hx ↦ by
    have h1 := abs_lt.1 ((hv_c0 x hx).trans_le (min_le_left _ _))
    exact ⟨by linarith [(hw_bds x hx).1], by linarith [(hw_bds x hx).2]⟩
  have ha_ball : a ∈ Metric.ball a₀ r_min := by
    rw [Metric.mem_ball, dist_eq_norm, show a - a₀ = piV L hL N (vC - wC) by rw [map_sub]]
    have hvw : ‖vC - wC‖ ≤ σ :=
      (ContinuousMap.norm_le _ hσ_pos.le).2 fun x ↦ (hv_c0 x.val x.property).le
    calc ‖piV L hL N (vC - wC)‖
        ≤ ‖piV L hL N‖ * (r_min / (‖piV L hL N‖ + 1)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hvw.trans (min_le_right _ _)) (norm_nonneg _))
      _ < (‖piV L hL N‖ + 1) * (r_min / (‖piV L hL N‖ + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hr_min_pos (by positivity))
      _ = r_min := mul_div_cancel₀ _ (by positivity)
  have ha_bds : a ∈ Metric.ball a₀ r_bds := Metric.ball_subset_ball (min_le_left _ _) ha_ball
  obtain ⟨ua, hua_eq, hua_ode, hrStar_mem, hEa, hgrad_a⟩ :=
    reduced_point_ode_and_grad hL hd₁ hδ hIoo_sub hf_anal hF_anal hF_deriv N
      hUV_open hψ_an (hr_bds_sub ha_bds).1 hψ_eq (huStar_range a ha_bds)
  have hortho : ∀ j ≤ N, ∫ x in (0 : ℝ)..L, (vc.val x - ua.val x) * Real.cos (j * π * x / L) = 0 :=
    fun j hj ↦ by
      have hdiff_ker : neumannCosProj L hL N (vC - uStar a) = 0 := by
        have hp_u : piV L hL N (uStar a) = a := by
          dsimp [uStar]; rw [map_add]
          have h1 := DFunLike.congr_fun (piV_comp_iotaV L hL N) a
          have h3 := DFunLike.congr_fun (piV_comp_iotaV L hL N) (piV L hL N (incW (ψ a)))
          have h4 := DFunLike.congr_fun (iotaV_comp_piV L hL N) (incW (ψ a))
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h3 h4
          have hker : neumannCosProj L hL N (incW (ψ a)) = 0 := (ψ a).property
          rw [h1, ← h3, h4, hker, map_zero, add_zero]
        have h1 := DFunLike.congr_fun (iotaV_comp_piV L hL N) (vC - uStar a)
        simp only [ContinuousLinearMap.comp_apply] at h1
        rw [← h1, map_sub, hp_u, sub_self, map_zero]
      refine Eq.trans ?_ (intCLM_mul_eq_zero_of_ker L hL N
        (by rw [neumannCosSubspace_def]; exact Submodule.subset_span ⟨j, hj, rfl⟩) hdiff_ker)
      change ∫ x in (0 : ℝ)..L, (vc.val x - ua.val x) * Real.cos (j * π * x / L) =
        ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (neumannCosMode L j * (vC - uStar a)) x
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hx
      rw [Set.IccExtend_of_mem hL.le (neumannCosMode L j * (vC - uStar a)) hx,
        mul_apply, sub_apply, neumannCosMode_apply, (hua_eq x hx).1]
      change (v x - uStar a ⟨x, hx⟩) * Real.cos (j * π * x / L) =
        Real.cos (j * π * x / L) * (v x - uStar a ⟨x, hx⟩)
      ring
  have hlift := lift_estimate_of_reduced_point hL hd₁ hLf_nn N hN_poinc
    (hf_anal.continuousOn.mono (hIcc_sub_Ioo.trans hIoo_sub)) hf_lip
    (fun s hs ↦ hF_deriv s (hIcc_sub_Ioo hs)) vc ua hv_mem
    (fun x hx ↦ by rw [(hua_eq x hx).1]; exact Ioo_subset_Icc_self (huStar_range a ha_bds ⟨x, hx⟩))
    hrStar_mem hua_ode hortho
  have hrv_eq : ∫ x in (0 : ℝ)..L, (d₁ * vc.d2 x + f (v x)) ^ 2 =
      ∫ x in (0 : ℝ)..L, (d₁ * deriv (deriv v) x + f (v x)) ^ 2 :=
    int_congr_Ioo hL fun x hx ↦ by rw [c2NeumannOfContDiff_d2_eq hL hv_reg hv_bc0 hv_bcL hx]
  refine ⟨a, Metric.ball_subset_ball (min_le_right _ _) ha_ball, ?_, ?_⟩
  · have hEa' : E_red a = ∫ x in (0 : ℝ)..L, (d₁ / 2 * ua.d1 x ^ 2 - F (ua.val x)) := hEa
    rw [hEa', ← hrv_eq]; exact hlift.2
  · have hgrad_a' : ‖gradient E_red a‖ = _ := hgrad_a
    rw [hgrad_a', ← hrv_eq]; exact hlift.1

end PaperLib.PDE

end
