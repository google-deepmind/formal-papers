module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticPDE.NeumannRegularity.LocalChart
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
import TauCeti.Analysis.PDE.Regularity.Interior.Families
import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.Localization
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# Global `H²` Regularity and Elliptic Solvability for the Homogeneous Neumann Problem

This module establishes global `W^{2,2}` regularity, unique solvability, Green's first and second
identities, and the global a priori `H²` elliptic estimate for the shifted homogeneous Neumann
problem `(α I - β Δ) u = f` (`α > 0`, `β > 0`) on any bounded `C^{1,1}` domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`, `IsC11Domain hn (Ω : Set _)`), completely in Lean with
standard axioms.

## Main declarations

* `TauCeti.PDE.IsNeumannH2`: predicate characterizing `u ∈ W^{2,2}(Ω)` satisfying the homogeneous
  Neumann integration-by-parts identity `∫_Ω (-Δ_w u) φ = ∫_Ω ⟨∇u, ∇φ⟩` for all `φ ∈ W^{1,2}(Ω)`,
  together with `_def`, `_iff`, subspace closure (`zero`, `add`, `sub`, `neg`, `smul`), closedness
  `isClosed_isNeumannH2`, and Green's identities (`IsNeumannH2.green_identity`,
  `IsNeumannH2.green_symm`).
* `TauCeti.PDE.isNeumannH2_iff_firstOrder_eq_neumannResolventW1p` and
  `TauCeti.PDE.isNeumannH2_iff_firstOrder_eq_neumannResolventW1p_of_pos`: characterization of
  `IsNeumannH2 u` via the weak `W^{1,2}` Neumann resolvent.
* `TauCeti.PDE.IsC11Domain.exists_w22_neumannResolventW1p`: global `H²` regularity of
  `neumannResolventW1p Ω hlam f` on every bounded `C^{1,1}` domain (`d ≥ 1`), proved by gluing
  local boundary-chart solutions (`exists_w22_chart_neumannResolventW1p`) with interior `H²`
  regularity (`UniformlyEllipticOn.exists_lowerOrder_eq_restrictL`).
* `TauCeti.PDE.IsC11Domain.neumannResolventW22`: the bounded linear `L²(Ω) →L[ℝ] W^{2,2}(Ω)`
  Neumann resolvent, upgraded to a continuous linear map via the Closed Graph Theorem
  (`ContinuousLinearMap.ofSeqClosedGraph`).
* `TauCeti.PDE.IsC11Domain.exists_w22_norm_le_laplacian_add_value_of_isNeumannH2`: global a priori
  `H²` estimate `‖u‖_{W^{2,2}(Ω)} ≤ C (‖Δ_w u‖_{L²(Ω)} + ‖u‖_{L²(Ω)})` for all `u ∈ W^{2,2}(Ω)`
  with `IsNeumannH2 u`.
* `TauCeti.PDE.IsC11Domain.existsUnique_neumann_shiftedLaplacian` and
  `TauCeti.PDE.isNeumannH2_and_shiftedLaplacian_eq_iff`: unique `W^{2,2}` solvability of
  `(α I - β Δ) u = f` (`α > 0`, `β > 0`) with homogeneous Neumann boundary condition, equivalent
  to the weak variational formulation.
* `TauCeti.PDE.exists_isNeumannH2_const_one_ball` and
  `TauCeti.PDE.exists_not_isNeumannH2_coord_ball`: nontrivial positive and negative witnesses on the
  unit ball `B_1(0) ⊆ ℝᵈ` (`d ≥ 1`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### The homogeneous Neumann `H²` predicate and basic API -/

section IsNeumannH2API

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- A Sobolev function `u ∈ W^{2,2}(Ω)` satisfies the homogeneous Neumann boundary condition in
the weak `H²` sense if Green's first identity
`∫_Ω (-Δ_w u) φ = ∫_Ω ⟪∇u, ∇φ⟫` holds for every test function `φ ∈ W^{1,2}(Ω)`. -/
def IsNeumannH2 (u : Wkp volume Ω 2 2) : Prop :=
  ∀ φ : W1p volume Ω 2,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-wkpWeakLaplacian u x) * W1p.value φ x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ

/-- Definitional unfolding of `IsNeumannH2`. -/
theorem isNeumannH2_def (u : Wkp volume Ω 2 2) :
    IsNeumannH2 u =
      (∀ φ : W1p volume Ω 2,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-wkpWeakLaplacian u x) * W1p.value φ x =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ) := by
  rfl

/-- Logical equivalence unfolding `IsNeumannH2`. -/
theorem isNeumannH2_iff (u : Wkp volume Ω 2 2) :
    IsNeumannH2 u ↔
      ∀ φ : W1p volume Ω 2,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-wkpWeakLaplacian u x) * W1p.value φ x =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ := by
  rfl

/-- Equivalent `L²` inner-product characterization of `IsNeumannH2`. -/
theorem isNeumannH2_iff_inner (u : Wkp volume Ω 2 2) :
    IsNeumannH2 u ↔
      ∀ φ : W1p volume Ω 2,
        ⟪-wkpWeakLaplacian u, W1p.value φ⟫_ℝ =
          ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient φ⟫_ℝ := by
  rw [isNeumannH2_iff]
  refine forall_congr' fun φ ↦ ?_
  have hL : ⟪-wkpWeakLaplacian u, W1p.value φ⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-wkpWeakLaplacian u x) * W1p.value φ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (wkpWeakLaplacian u)] with x hx
    rw [hx, Pi.neg_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hR : ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient φ⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ :=
    L2.inner_def _ _
  rw [hL, hR]

/-- Green's first identity for `u ∈ W^{2,2}(Ω)` satisfying `IsNeumannH2 u`. -/
theorem IsNeumannH2.green_identity {u : Wkp volume Ω 2 2} (hu : IsNeumannH2 u)
    (φ : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-wkpWeakLaplacian u x) * W1p.value φ x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ :=
  hu φ

/-- Green's second identity (symmetry of the weak Laplacian) for functions satisfying
`IsNeumannH2`. -/
theorem IsNeumannH2.green_symm {u v : Wkp volume Ω 2 2} (hu : IsNeumannH2 u) (hv : IsNeumannH2 v) :
    ⟪wkpWeakLaplacian u, Wkp.value 2 v⟫_ℝ = ⟪Wkp.value 2 u, wkpWeakLaplacian v⟫_ℝ := by
  have hu' := (isNeumannH2_iff_inner u).1 hu (Wkp.firstOrder 1 v)
  have hv' := (isNeumannH2_iff_inner v).1 hv (Wkp.firstOrder 1 u)
  rw [Wkp.value_firstOrder 1 v, inner_neg_left] at hu'
  rw [Wkp.value_firstOrder 1 u, inner_neg_left] at hv'
  have hcomm_val : ⟪wkpWeakLaplacian v, Wkp.value 2 u⟫_ℝ = ⟪Wkp.value 2 u, wkpWeakLaplacian v⟫_ℝ :=
    real_inner_comm _ _
  have hcomm_grad :
      ⟪W1p.gradient (Wkp.firstOrder 1 v), W1p.gradient (Wkp.firstOrder 1 u)⟫_ℝ =
        ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient (Wkp.firstOrder 1 v)⟫_ℝ :=
    real_inner_comm _ _
  change -⟪wkpWeakLaplacian u, Wkp.value 2 v⟫_ℝ = _ at hu'
  change -⟪wkpWeakLaplacian v, Wkp.value 2 u⟫_ℝ = _ at hv'
  linarith

/-- The zero function satisfies `IsNeumannH2`. -/
@[simp]
theorem isNeumannH2_zero : IsNeumannH2 (0 : Wkp volume Ω 2 2) := by
  rw [isNeumannH2_iff_inner]
  intro φ
  rw [← Wkp.firstOrderL_apply 1 (0 : Wkp volume Ω 2 2), map_zero, map_zero,
    wkpWeakLaplacian_zero, neg_zero, inner_zero_left, inner_zero_left]

/-- `IsNeumannH2` is closed under addition. -/
theorem IsNeumannH2.add {u v : Wkp volume Ω 2 2} (hu : IsNeumannH2 u) (hv : IsNeumannH2 v) :
    IsNeumannH2 (u + v) := by
  rw [isNeumannH2_iff_inner] at hu hv ⊢
  intro φ
  rw [wkpWeakLaplacian_add, neg_add, inner_add_left,
    ← Wkp.firstOrderL_apply 1 (u + v), map_add, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
    map_add, inner_add_left, hu φ, hv φ]

/-- `IsNeumannH2` is closed under negation. -/
theorem IsNeumannH2.neg {u : Wkp volume Ω 2 2} (hu : IsNeumannH2 u) :
    IsNeumannH2 (-u) := by
  rw [isNeumannH2_iff_inner] at hu ⊢
  intro φ
  have hφ := hu φ
  rw [inner_neg_left] at hφ
  rw [wkpWeakLaplacian_neg, neg_neg,
    ← Wkp.firstOrderL_apply 1 (-u), map_neg, Wkp.firstOrderL_apply,
    map_neg, inner_neg_left]
  linarith

/-- `IsNeumannH2` is closed under subtraction. -/
theorem IsNeumannH2.sub {u v : Wkp volume Ω 2 2} (hu : IsNeumannH2 u) (hv : IsNeumannH2 v) :
    IsNeumannH2 (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- `IsNeumannH2` is closed under scalar multiplication. -/
theorem IsNeumannH2.smul (c : ℝ) {u : Wkp volume Ω 2 2} (hu : IsNeumannH2 u) :
    IsNeumannH2 (c • u) := by
  rw [isNeumannH2_iff_inner] at hu ⊢
  intro φ
  rw [wkpWeakLaplacian_smul, ← smul_neg, inner_smul_left,
    ← Wkp.firstOrderL_apply 1 (c • u), map_smul, Wkp.firstOrderL_apply,
    map_smul, inner_smul_left, hu φ]

/-- `{u ∈ W^{2,2}(Ω) | IsNeumannH2 u}` is closed in the `W^{2,2}(Ω)` norm topology. -/
theorem isClosed_isNeumannH2 : IsClosed {u : Wkp volume Ω 2 2 | IsNeumannH2 u} := by
  have heq : {u : Wkp volume Ω 2 2 | IsNeumannH2 u} =
      ⋂ φ : W1p volume Ω 2,
        {u : Wkp volume Ω 2 2 |
          ⟪-wkpWeakLaplacianL Ω 2 u, W1p.value φ⟫_ℝ =
            ⟪W1p.gradient (Wkp.firstOrderL 1 u), W1p.gradient φ⟫_ℝ} := by
    ext u
    rw [mem_ofPred_eq, mem_iInter, isNeumannH2_iff_inner]
    refine forall_congr' fun φ ↦ ?_
    rw [mem_ofPred_eq, wkpWeakLaplacianL_apply, Wkp.firstOrderL_apply]
  rw [heq]
  refine isClosed_iInter fun φ ↦ isClosed_eq ?_ ?_
  · exact ((wkpWeakLaplacianL Ω 2).continuous.neg).inner continuous_const
  · exact ((W1p.gradient.comp (Wkp.firstOrderL 1)).continuous).inner continuous_const

/-- Characterization of `IsNeumannH2 u` via the shifted weak Neumann resolvent for any `λ > 0`. -/
theorem isNeumannH2_iff_firstOrder_eq_neumannResolventW1p_of_pos {lam : ℝ} (hlam : 0 < lam)
    (u : Wkp volume Ω 2 2) :
    IsNeumannH2 u ↔
      Wkp.firstOrder 1 u =
        neumannResolventW1p Ω hlam (lam • Wkp.value 2 u - wkpWeakLaplacian u) := by
  rw [isNeumannH2_iff_inner]
  constructor
  · intro hu
    refine eq_neumannResolventW1p Ω hlam fun φ ↦ ?_
    rw [neumannForm_apply, Wkp.value_firstOrder 1 u, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, ← hu φ, inner_neg_left]
    ring
  · intro h φ
    have hform := neumannForm_neumannResolventW1p Ω hlam
      (lam • Wkp.value 2 u - wkpWeakLaplacian u) φ
    rw [← h, neumannForm_apply, Wkp.value_firstOrder 1 u, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real] at hform
    rw [inner_neg_left]
    linarith

/-- Characterization of `IsNeumannH2 u` via the unit-shift weak Neumann resolvent (`λ = 1`). -/
theorem isNeumannH2_iff_firstOrder_eq_neumannResolventW1p (u : Wkp volume Ω 2 2) :
    IsNeumannH2 u ↔
      Wkp.firstOrder 1 u =
        neumannResolventW1p Ω one_pos (Wkp.value 2 u - wkpWeakLaplacian u) := by
  simpa only [one_smul] using
    isNeumannH2_iff_firstOrder_eq_neumannResolventW1p_of_pos one_pos u

/-- Equivalence between strong `H²` Neumann solutions of `(α I - β Δ) u = f` and the weak
variational formulation for `α > 0`, `β > 0`. -/
theorem isNeumannH2_and_shiftedLaplacian_eq_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : Wkp volume Ω 2 2) :
    (IsNeumannH2 u ∧ α • Wkp.value 2 u - β • wkpWeakLaplacian u = f) ↔
      ∀ φ : W1p volume Ω 2,
        α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 u x * W1p.value φ x) +
          β * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * W1p.value φ x := by
  have hint_inner : ∀ (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (φ : W1p volume Ω 2),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * W1p.value φ x =
        ⟪g, W1p.value φ⟫_ℝ := fun g φ ↦ by
    rw [L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  have hvar : (∀ φ : W1p volume Ω 2,
        α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 u x * W1p.value φ x) +
          β * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * W1p.value φ x) ↔
      Wkp.firstOrder 1 u = neumannResolventW1p Ω (div_pos hα hβ) (β⁻¹ • f) := by
    constructor
    · intro h
      refine eq_neumannResolventW1p Ω (div_pos hα hβ) fun φ ↦ ?_
      have hφ := h φ
      rw [hint_inner (Wkp.value 2 u) φ, hint_inner f φ, ← L2.inner_def (𝕜 := ℝ)] at hφ
      rw [neumannForm_apply, Wkp.value_firstOrder 1 u, inner_smul_left, RCLike.conj_to_real]
      have hβne : β ≠ 0 := hβ.ne'
      change _ + α / β * ⟪Wkp.value 2 u, W1p.value φ⟫_ℝ = _
      field_simp [hβne]
      linarith
    · intro h φ
      have hform := neumannForm_neumannResolventW1p Ω (div_pos hα hβ) (β⁻¹ • f) φ
      rw [← h, neumannForm_apply, Wkp.value_firstOrder 1 u, inner_smul_left,
        RCLike.conj_to_real] at hform
      rw [hint_inner (Wkp.value 2 u) φ, hint_inner f φ, ← L2.inner_def (𝕜 := ℝ)]
      have hβne : β ≠ 0 := hβ.ne'
      change _ + α / β * ⟪Wkp.value 2 u, W1p.value φ⟫_ℝ = _ at hform
      have hmul := congrArg (β * ·) hform
      field_simp [hβne] at hmul
      linarith
  rw [hvar]
  constructor
  · rintro ⟨hu, hEq⟩
    have hres := (isNeumannH2_iff_firstOrder_eq_neumannResolventW1p_of_pos (div_pos hα hβ) u).1 hu
    have hf_eq : (α / β) • Wkp.value 2 u - wkpWeakLaplacian u = β⁻¹ • f := by
      rw [← hEq, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, div_eq_inv_mul]
    rw [hres, hf_eq]
  · intro h
    -- Test the weak equation against smooth compactly supported functions to identify `Δ_w u`.
    have hlap : α • Wkp.value 2 u - β • wkpWeakLaplacian u = f := by
      have htest : ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
            (α • Wkp.value 2 u - β • wkpWeakLaplacian u - f) x = 0 := by
        intro φ
        have hφ_eq := hvar.2 h (W1p.ofTestFunctionₗ volume Ω 2 φ)
        have hibp : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ⟪W1p.gradient (Wkp.firstOrder 1 u) x,
                W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ =
            -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * wkpWeakLaplacian u x := by
          have hdiv := HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace
            (Wkp.hasWeakFDerivOn_iteratedGradient 0 u) φ
          have hL : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                ⟪W1p.gradient (Wkp.firstOrder 1 u) x,
                  W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ =
              ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x,
                Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ := by
            rw [← integral_indicator Ω.isOpen.measurableSet]
            have hgrad_tf := (ae_restrict_iff' Ω.isOpen.measurableSet).1
              (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
            refine integral_congr_ae (hgrad_tf.mono fun x hx ↦ ?_)
            dsimp only
            by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
            · rw [indicator_of_mem hxΩ, W1p.gradient_ofTestFunctionₗ, hx hxΩ, real_inner_comm,
                Wkp.gradient_firstOrder_one]
            · rw [indicator_of_notMem hxΩ,
                gradient_of_notMem_tsupport (fun h ↦ hxΩ (φ.tsupport_subset h)), inner_zero_left]
          have hR : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
                LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Wkp.iteratedGradient 1 u x) =
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * wkpWeakLaplacian u x := by
            rw [← integral_indicator Ω.isOpen.measurableSet]
            have htr := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (wkpWeakLaplacian_apply_ae u)
            refine integral_congr_ae (htr.mono fun x hx ↦ ?_)
            dsimp only
            by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
            · rw [indicator_of_mem hxΩ, hx hxΩ, smul_eq_mul]
            · rw [indicator_of_notMem hxΩ,
                image_eq_zero_of_notMem_tsupport (fun h ↦ hxΩ (φ.tsupport_subset h)), zero_smul]
          rw [hL, hdiv, hR]
        have hval_tf : ∀ (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              g x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x := fun g ↦ by
          refine integral_congr_ae ?_
          filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
          rw [W1p.value_ofTestFunctionₗ, hx, mul_comm]
        rw [hval_tf (Wkp.value 2 u), hval_tf f, hibp] at hφ_eq
        have hint : ∀ (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
            Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun g ↦
          (Lp.memLp (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ))).integrable_mul (Lp.memLp g)
            |>.congr (by
              filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
              rw [Pi.mul_apply, W1p.value_ofTestFunctionₗ, hx])
        have hset : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
              (α • Wkp.value 2 u - β • wkpWeakLaplacian u - f) x =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
                (α * Wkp.value 2 u x - β * wkpWeakLaplacian u x - f x) := by
          rw [← integral_indicator Ω.isOpen.measurableSet]
          have hsub := (ae_restrict_iff' Ω.isOpen.measurableSet).1
            ((Lp.coeFn_sub (α • Wkp.value 2 u - β • wkpWeakLaplacian u) f).trans
              (((Lp.coeFn_sub (α • Wkp.value 2 u) (β • wkpWeakLaplacian u)).trans
                ((Lp.coeFn_smul α (Wkp.value 2 u)).sub (Lp.coeFn_smul β (wkpWeakLaplacian u)))).sub
                  EventuallyEq.rfl))
          refine integral_congr_ae (hsub.mono fun x hx ↦ ?_)
          dsimp only
          by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
          · rw [indicator_of_mem hxΩ, hx hxΩ]; simp [smul_eq_mul]
          · rw [indicator_of_notMem hxΩ,
              image_eq_zero_of_notMem_tsupport (fun h ↦ hxΩ (φ.tsupport_subset h)), zero_smul]
        rw [hset]
        have hlin : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
                (α * Wkp.value 2 u x - β * wkpWeakLaplacian u x - f x) =
            α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * Wkp.value 2 u x) -
              β * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * wkpWeakLaplacian u x) -
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := by
          have h1 : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
                (α * Wkp.value 2 u x - β * wkpWeakLaplacian u x - f x)) =
              fun x ↦ (α * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * Wkp.value 2 u x) -
                β * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * wkpWeakLaplacian u x)) -
                (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := funext fun _ ↦ by ring
          have hsub : Integrable
              (fun x ↦ α * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * Wkp.value 2 u x) -
                β * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * wkpWeakLaplacian u x))
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
            ((hint (Wkp.value 2 u)).const_mul α).sub ((hint (wkpWeakLaplacian u)).const_mul β)
          rw [h1, integral_sub hsub (hint f),
            integral_sub ((hint (Wkp.value 2 u)).const_mul α)
              ((hint (wkpWeakLaplacian u)).const_mul β),
            integral_const_mul, integral_const_mul]
        rw [hlin]; linarith
      have hloc : LocallyIntegrableOn
          (fun x ↦ (α • Wkp.value 2 u - β • wkpWeakLaplacian u - f : Lp ℝ 2 _) x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
        intro x hx
        obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
        have : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x r).measure_lt_top⟩
        exact ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
          ((Lp.memLp (α • Wkp.value 2 u - β • wkpWeakLaplacian u - f)).mono_measure
            (Measure.restrict_mono hsub le_rfl)).integrable one_le_two⟩
      have hae := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        fun g hg hgc hgs ↦ htest ⟨g, hg, hgc, hgs⟩
      have hzero : α • Wkp.value 2 u - β • wkpWeakLaplacian u - f = 0 := by
        refine Lp.ext ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
        filter_upwards [hae, (ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.coeFn_zero ℝ 2 _)]
          with x hx h0 hxΩ
        rw [h0 hxΩ]; exact hx hxΩ
      exact sub_eq_zero.1 hzero
    refine ⟨?_, hlap⟩
    rw [isNeumannH2_iff_firstOrder_eq_neumannResolventW1p_of_pos (div_pos hα hβ)]
    have hf_eq : (α / β) • Wkp.value 2 u - wkpWeakLaplacian u = β⁻¹ • f := by
      rw [← hlap, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, div_eq_inv_mul]
    rw [hf_eq]
    exact h

end IsNeumannH2API

/-! ### Interior and global `H²` regularity on bounded `C^{1,1}` domains -/

section GlobalRegularity

/-- Helper identifying `energyFormH1 1 0 lam` with `neumannForm Ω lam`. -/
private lemma energyFormH1_one_zero_const_eq_neumannForm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 (fun _ ↦ lam) u v =
      neumannForm Ω lam u v := by
  rw [energyFormH1_def, neumannForm_eq_setIntegral]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Pi.zero_apply, jetField_apply, jetField_apply, energyIntegrand_apply,
    matrixBilinearForm_apply, driftForm_apply, massForm_apply, Matrix.one_mulVec,
    inner_zero_left, zero_mul, add_zero]
  dsimp only
  have hdot : dotProduct (WithLp.ofLp (W1p.gradient v x)) (WithLp.ofLp (W1p.gradient u x)) =
      ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot]
  ring

/-- Interior `H²` regularity for `neumannResolventW1p Ω hlam f` on any precompact open subset
`V ⋐ Ω`. -/
private lemma exists_w22_interior_neumannResolventW1p {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V : Opens (EuclideanSpace ℝ (Fin d))}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _)) :
    ∃ w : Wkp volume V 2 2,
      Wkp.firstOrder 1 w =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (neumannResolventW1p Ω hlam f) := by
  have h1 : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ) ξ) :=
    fun ξ ↦ by
      rw [one_mul, Matrix.one_mulVec,
        show dotProduct (WithLp.ofLp ξ) (WithLp.ofLp ξ) = ⟪ξ, ξ⟫_ℝ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
        real_inner_self_eq_norm_sq]
  have hweak : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 (fun _ ↦ lam)
        (neumannResolventW1p Ω hlam f) (v : W1p volume Ω 2) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        f x * W1p.value (v : W1p volume Ω 2) x := fun v ↦ by
    rw [energyFormH1_one_zero_const_eq_neumannForm,
      neumannForm_neumannResolventW1p Ω hlam f (v : W1p volume Ω 2), L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  obtain ⟨U, hU⟩ := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL one_pos h1
    (memLp_top_const (0 : EuclideanSpace ℝ (Fin d))) (memLp_top_const lam) hweak hV hVΩ
  exact ⟨U, by rw [Wkp.firstOrder_one, hU]⟩

/-- **Global `H²` regularity for the homogeneous Neumann problem on `C^{1,1}` domains.**
For every bounded `C^{1,1}` domain `Ω ⊆ ℝᵈ` (`d ≥ 1`), `λ > 0`, and `f ∈ L²(Ω)`, the weak
Neumann resolvent `neumannResolventW1p Ω hlam f` lies in `W^{2,2}(Ω)`, satisfies `IsNeumannH2`,
and solves `(λ I - Δ_w) u = f` strongly in `L²(Ω)`. -/
theorem IsC11Domain.exists_w22_neumannResolventW1p {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ u : Wkp volume Ω 2 2,
      Wkp.firstOrder 1 u = neumannResolventW1p Ω hlam f ∧
      IsNeumannH2 u ∧
      lam • Wkp.value 2 u - wkpWeakLaplacian u = f := by
  classical
  let u₁ := neumannResolventW1p Ω hlam f
  -- For each `x ∈ closure Ω`, obtain an open neighborhood `W x` and a `W^{2,2}` lift on `Ω ∩ W x`.
  have hloc : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ (W : Opens (EuclideanSpace ℝ (Fin d))) (w : Wkp volume (Ω ⊓ W) 2 2),
        x ∈ (W : Set (EuclideanSpace ℝ (Fin d))) ∧
        Wkp.firstOrder 1 w = W1p.restrictL inf_le_left u₁ := by
    intro x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.mp Ω.isOpen x hxΩ
      let W : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x (ρ / 2), isOpen_ball⟩
      have hcl : closure (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _) :=
        (closure_ball_subset_closedBall.trans
          (closedBall_subset_ball (by linarith))).trans hB
      have hWΩ : W ≤ Ω := subset_closure.trans hcl
      have heq_inf : Ω ⊓ W = W := inf_eq_right.mpr hWΩ
      obtain ⟨w, hw⟩ := exists_w22_interior_neumannResolventW1p Ω hlam f
        ((isCompact_closedBall x (ρ / 2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall) hcl
      refine ⟨W, heq_inf.symm ▸ w, mem_ball_self (by positivity), ?_⟩
      refine W1p.ext_value (Lp.ext ?_)
      have hval_cast : ∀ (U V : Opens (EuclideanSpace ℝ (Fin d))) (hUV : U = V)
          (hUΩ : U ≤ Ω) (hVΩ : V ≤ Ω) (wV : Wkp volume V 2 2),
          Wkp.firstOrder 1 wV = W1p.restrictL hVΩ u₁ →
          (W1p.value (Wkp.firstOrder 1 (hUV.symm ▸ wV)) : _ → ℝ) =ᵐ[volume.restrict (U : Set _)]
            W1p.value (W1p.restrictL hUΩ u₁) := by
        rintro U _ rfl hUΩ _ wV hwV
        rw [hwV]
      exact hval_cast (Ω ⊓ W) W heq_inf inf_le_left hWΩ w hw
    · have hxfr : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [frontier, Ω.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
      exact exists_w22_chart_neumannResolventW1p hn hΩ hlam f hxfr
  choose W w hmem hw using fun x : closure (Ω : Set (EuclideanSpace ℝ
      (Fin d))) ↦ hloc x.val x.property
  have hcov : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), (W x : Set _) :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hΩ.isCompact_closure.elim_finite_subcover
    (fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ↦ (W x : Set _))
    (fun x ↦ (W x).isOpen) hcov
  -- Glue the finitely many local `W^{2,2}` pieces over `Ω` via `Wkp.exists_glue`.
  let V : s → Opens (EuclideanSpace ℝ (Fin d)) := fun i ↦ Ω ⊓ W i.val
  have hle : ∀ i : s, V i ≤ Ω := fun _ ↦ inf_le_left
  have hVcov : Ω ≤ ⨆ i : s, V i := by
    intro x hx
    have hx_cl : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := subset_closure hx
    obtain ⟨i, hi_s, hxWi⟩ := mem_iUnion₂.1 (hs hx_cl)
    exact Opens.mem_iSup.2 ⟨⟨i, hi_s⟩, ⟨hx, hxWi⟩⟩
  have hw_ae : ∀ i : s,
      (Wkp.value 2 (w i.val) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (V i : Set _)]
        W1p.value u₁ := fun i ↦ by
    rw [← Wkp.value_firstOrder 1 (w i.val), hw i.val]
    exact W1p.value_restrictL_ae inf_le_left u₁
  obtain ⟨u, hu_val, -, -⟩ := Wkp.exists_glue hle hVcov 2 (fun i : s ↦ w i.val) hw_ae
  have hu_fo : Wkp.firstOrder 1 u = u₁ := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [Wkp.value_firstOrder 1 u]
    exact hu_val
  have hstrong := (isNeumannH2_and_shiftedLaplacian_eq_iff hlam one_pos f u).2 fun φ ↦ by
    have hform := neumannForm_neumannResolventW1p Ω hlam f φ
    rw [neumannForm_eq_setIntegral, L2.inner_def] at hform
    rw [hu_fo, one_mul]
    have hI1 : Integrable (fun x ↦ ⟪W1p.gradient u₁ x, W1p.gradient φ x⟫_ℝ)
        (volume.restrict (Ω : Set _)) := L2.integrable_inner (𝕜 := ℝ) _ _
    have hI2 : Integrable (fun x ↦ lam * (W1p.value u₁ x * W1p.value φ x))
        (volume.restrict (Ω : Set _)) :=
      ((Lp.memLp (W1p.value u₁)).integrable_mul (Lp.memLp (W1p.value φ))).const_mul lam
    rw [integral_add hI1 hI2, integral_const_mul] at hform
    have hval : ∫ x in (Ω : Set _), Wkp.value 2 u x * W1p.value φ x =
        ∫ x in (Ω : Set _), W1p.value u₁ x * W1p.value φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hu_val] with x hx; rw [hx]
    have hR : ∫ x in (Ω : Set _), ⟪f x, W1p.value φ x⟫_ℝ =
        ∫ x in (Ω : Set _), f x * W1p.value φ x :=
      integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
    rw [hval, ← hR]
    linarith
  exact ⟨u, hu_fo, hstrong.1, by simpa only [one_smul] using hstrong.2⟩

/-- Bundled continuous linear Neumann resolvent `L²(Ω) →L[ℝ] W^{2,2}(Ω)` on a bounded `C^{1,1}`
domain (`d ≥ 1`), obtained from `exists_w22_neumannResolventW1p` and the Closed Graph Theorem. -/
def IsC11Domain.neumannResolventW22 {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] Wkp volume Ω 2 2 := by
  let toFun : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → Wkp volume Ω 2 2 :=
    fun f ↦ Classical.choose (hΩ.exists_w22_neumannResolventW1p hlam f)
  have hfo : ∀ f, Wkp.firstOrder 1 (toFun f) = neumannResolventW1p Ω hlam f :=
    fun f ↦ (Classical.choose_spec (hΩ.exists_w22_neumannResolventW1p hlam f)).1
  have hinj : Function.Injective (Wkp.firstOrder (mu := volume) (Omega := Ω) (p := 2) 1) :=
    fun u v h ↦ Wkp.ext 2 (by rw [← Wkp.value_firstOrder 1 u, ← Wkp.value_firstOrder 1 v, h])
  let Tlin : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ]
      Wkp volume Ω 2 2 :=
    { toFun := toFun
      map_add' := fun f g ↦ hinj <| by
        rw [← Wkp.firstOrderL_apply 1 (toFun f + toFun g), map_add, Wkp.firstOrderL_apply,
          Wkp.firstOrderL_apply, hfo, hfo, hfo, map_add]
      map_smul' := fun c f ↦ hinj <| by
        rw [RingHom.id_apply, ← Wkp.firstOrderL_apply 1 (c • toFun f), map_smul,
          Wkp.firstOrderL_apply, hfo, hfo, map_smul] }
  exact ContinuousLinearMap.ofSeqClosedGraph (g := Tlin) fun u x y hx hy ↦ by
    have h1 : Tendsto (fun n ↦ Wkp.firstOrder 1 (Tlin (u n))) atTop
        (𝓝 (Wkp.firstOrder 1 y)) := by
      have ht :=
        ((Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1).continuous.tendsto y).comp hy
      rw [Wkp.firstOrderL_apply] at ht
      exact ht.congr fun n ↦ Wkp.firstOrderL_apply 1 (Tlin (u n))
    have h2 : Tendsto (fun n ↦ neumannResolventW1p Ω hlam (u n)) atTop
        (𝓝 (neumannResolventW1p Ω hlam x)) :=
      ((neumannResolventW1p Ω hlam).continuous.tendsto x).comp hx
    have h1' : (fun n ↦ Wkp.firstOrder 1 (Tlin (u n))) =
        fun n ↦ neumannResolventW1p Ω hlam (u n) := funext fun n ↦ hfo (u n)
    rw [h1'] at h1
    exact hinj ((tendsto_nhds_unique h1 h2).trans (hfo x).symm)

/-- The first-order part of `neumannResolventW22` equals `neumannResolventW1p`. -/
theorem IsC11Domain.firstOrder_neumannResolventW22 {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Wkp.firstOrder 1 (hΩ.neumannResolventW22 hlam f) = neumannResolventW1p Ω hlam f :=
  (Classical.choose_spec (hΩ.exists_w22_neumannResolventW1p hlam f)).1

/-- Every image of `neumannResolventW22` satisfies `IsNeumannH2`. -/
theorem IsC11Domain.isNeumannH2_neumannResolventW22 {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsNeumannH2 (hΩ.neumannResolventW22 hlam f) :=
  (Classical.choose_spec (hΩ.exists_w22_neumannResolventW1p hlam f)).2.1

/-- `neumannResolventW22` solves `(λ I - Δ_w) u = f` strongly in `L²(Ω)`. -/
theorem IsC11Domain.smul_value_sub_wkpWeakLaplacian_neumannResolventW22 {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lam • Wkp.value 2 (hΩ.neumannResolventW22 hlam f) -
      wkpWeakLaplacian (hΩ.neumannResolventW22 hlam f) = f :=
  (Classical.choose_spec (hΩ.exists_w22_neumannResolventW1p hlam f)).2.2

/-- Uniqueness: any `u ∈ W^{2,2}(Ω)` with `IsNeumannH2 u` equals
`neumannResolventW22 hlam (lam • u - Δ_w u)`. -/
theorem IsC11Domain.eq_neumannResolventW22 {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam) {u : Wkp volume Ω 2 2} (hu : IsNeumannH2 u) :
    u = hΩ.neumannResolventW22 hlam (lam • Wkp.value 2 u - wkpWeakLaplacian u) := by
  have h1 := (isNeumannH2_iff_firstOrder_eq_neumannResolventW1p_of_pos hlam u).1 hu
  have h2 := hΩ.firstOrder_neumannResolventW22 hlam (lam • Wkp.value 2 u - wkpWeakLaplacian u)
  have hfo : Wkp.firstOrder 1 u =
      Wkp.firstOrder 1 (hΩ.neumannResolventW22 hlam (lam • Wkp.value 2 u - wkpWeakLaplacian u)) :=
    h1.trans h2.symm
  refine Wkp.ext 2 ?_
  calc Wkp.value 2 u = W1p.value (Wkp.firstOrder 1 u) := (Wkp.value_firstOrder 1 u).symm
    _ = W1p.value (Wkp.firstOrder 1
          (hΩ.neumannResolventW22 hlam (lam • Wkp.value 2 u - wkpWeakLaplacian u))) :=
        congrArg W1p.value hfo
    _ = Wkp.value 2 (hΩ.neumannResolventW22 hlam (lam • Wkp.value 2 u - wkpWeakLaplacian u)) :=
        Wkp.value_firstOrder 1 _

/-- **Global a priori `H²` elliptic estimate for homogeneous Neumann functions on `C^{1,1}`
domains.** There exists a constant `C > 0` depending only on `Ω` such that
`‖u‖_{W^{2,2}(Ω)} ≤ C (‖Δ_w u‖_{L²(Ω)} + ‖u‖_{L²(Ω)})` for every `u ∈ W^{2,2}(Ω)` satisfying
`IsNeumannH2 u`. -/
theorem IsC11Domain.exists_w22_norm_le_laplacian_add_value_of_isNeumannH2 {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : Wkp volume Ω 2 2, IsNeumannH2 u →
      ‖u‖ ≤ C * (‖wkpWeakLaplacian u‖ + ‖Wkp.value 2 u‖) := by
  let T := hΩ.neumannResolventW22 one_pos
  refine ⟨‖T‖ + 1, by positivity, fun u hu ↦ ?_⟩
  have hu_eq : u = T (Wkp.value 2 u - wkpWeakLaplacian u) := by
    simpa only [one_smul] using hΩ.eq_neumannResolventW22 one_pos hu
  calc ‖u‖ = ‖T (Wkp.value 2 u - wkpWeakLaplacian u)‖ := congrArg norm hu_eq
    _ ≤ ‖T‖ * ‖Wkp.value 2 u - wkpWeakLaplacian u‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * (‖Wkp.value 2 u‖ + ‖wkpWeakLaplacian u‖) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_sub_le _ _) (norm_nonneg _)
          (by positivity)
    _ = (‖T‖ + 1) * (‖wkpWeakLaplacian u‖ + ‖Wkp.value 2 u‖) := by ring

/-- **Unique `H²` solvability of the shifted homogeneous Neumann problem `(α I - β Δ) u = f`.**
For every bounded `C^{1,1}` domain `Ω ⊆ ℝᵈ` (`d ≥ 1`), `α > 0`, `β > 0`, and `f ∈ L²(Ω)`, there
exists a unique `u ∈ W^{2,2}(Ω)` satisfying `IsNeumannH2 u` and
`α • u - β • Δ_w u = f`. -/
theorem IsC11Domain.existsUnique_neumann_shiftedLaplacian {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : Wkp volume Ω 2 2,
      IsNeumannH2 u ∧ α • Wkp.value 2 u - β • wkpWeakLaplacian u = f := by
  let u := hΩ.neumannResolventW22 (div_pos hα hβ) (β⁻¹ • f)
  have hu_eq : α • Wkp.value 2 u - β • wkpWeakLaplacian u = f := by
    have h1 := hΩ.smul_value_sub_wkpWeakLaplacian_neumannResolventW22 (div_pos hα hβ) (β⁻¹ • f)
    have h2 := congrArg (β • ·) h1
    rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hβ.ne', mul_inv_cancel₀ hβ.ne',
      one_smul] at h2
    exact h2
  refine ⟨u, ⟨hΩ.isNeumannH2_neumannResolventW22 (div_pos hα hβ) (β⁻¹ • f), hu_eq⟩, ?_⟩
  rintro v ⟨hvN, hvEq⟩
  have hv_res := hΩ.eq_neumannResolventW22 (div_pos hα hβ) hvN
  have hf_eq : (α / β) • Wkp.value 2 v - wkpWeakLaplacian v = β⁻¹ • f := by
    rw [← hvEq, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, div_eq_inv_mul]
  rw [hv_res, hf_eq]

end GlobalRegularity

/-! ### Nontrivial positive and negative witnesses on the unit ball -/

section Witnesses

/-- Positive witness: on the open unit ball `B_1(0) ⊆ ℝᵈ`, the constant function `1`
lies in `W^{2,2}(B_1(0))` and satisfies `IsNeumannH2`. -/
theorem exists_isNeumannH2_const_one_ball (d : ℕ) :
    let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ u : Wkp volume B 2 2,
      (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (B : Set _)]
        (fun _ ↦ (1 : ℝ)) ∧
      IsNeumannH2 u := by
  intro B
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := B)
    (p := 2) 2 (f := fun _ ↦ (1 : ℝ)) (U := univ) (K := closedBall 0 1) isOpen_univ
    contDiffOn_const (isCompact_closedBall 0 1) ball_subset_closedBall (subset_univ _)
  refine ⟨u, hu, ?_⟩
  have hgrad : (W1p.gradient (Wkp.firstOrder 1 u) : _ → _) =ᵐ[volume.restrict (B : Set _)]
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    rw [Wkp.gradient_firstOrder_one]
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u)
        (contDiffOn_const (c := (1 : ℝ)) (s := (B : Set (EuclideanSpace ℝ (Fin d)))))
        (by simpa only [Wkp.value_succ] using hu)] with x hx
    rw [hx, iteratedGradientChain_zero, gradient_fun_const]; rfl
  have hlap : (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [wkpWeakLaplacian_ae_eq_of_contDiffOn u contDiffOn_const hu] with x hx
    rw [hx, TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero,
      show ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =
          Function.const (EuclideanSpace ℝ (Fin d)) (0 : EuclideanSpace ℝ (Fin d)) from
        funext fun y ↦ gradient_fun_const y 1,
      fderiv_const, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero]
    rfl
  intro φ
  have hL : ∫ x in (B : Set _), (-wkpWeakLaplacian u x) * W1p.value φ x = 0 := by
    rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
    refine integral_congr_ae (hlap.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.zero_apply, neg_zero, zero_mul]
  have hR : ∫ x in (B : Set _), ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ = 0 := by
    rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
    refine integral_congr_ae (hgrad.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.zero_apply, inner_zero_left]
  rw [hL, hR]

/-- Negative witness: on the open unit ball `B_1(0) ⊆ ℝᵈ` (`d ≥ 1`), the coordinate function
`x ↦ x 0` lies in `W^{2,2}(B_1(0))` and does NOT satisfy `IsNeumannH2` (its normal derivative
`∂_ν u = x₀` on `∂B_1(0)` does not vanish). -/
theorem exists_not_isNeumannH2_coord_ball {d : ℕ} (hn : 0 < d) :
    let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ u : Wkp volume B 2 2,
      (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (B : Set _)]
        (fun x ↦ x ⟨0, hn⟩) ∧
      ¬ IsNeumannH2 u := by
  intro B
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hL_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ L x) univ := L.contDiff.contDiffOn
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := B)
    (p := 2) 2 (f := fun x ↦ L x) (U := univ) (K := closedBall 0 1) isOpen_univ hL_cd
    (isCompact_closedBall 0 1) ball_subset_closedBall (subset_univ _)
  refine ⟨u, hu, fun hN ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hn⟩
  have hgradL : ∀ x : EuclideanSpace ℝ (Fin d), ∇ (fun y ↦ L y) x = e₀ := fun x ↦ by
    apply ext_inner_right ℝ; intro z
    rw [inner_gradient_left, L.fderiv]
    change z ⟨0, hn⟩ = ⟪e₀, z⟫_ℝ
    rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  have hgrad : (W1p.gradient (Wkp.firstOrder 1 u) : _ → _) =ᵐ[volume.restrict (B : Set _)]
      (fun _ ↦ e₀) := by
    rw [Wkp.gradient_firstOrder_one]
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u)
        (L.contDiff.contDiffOn : ContDiffOn ℝ ((0 : ℕ) + 1) (fun x ↦ L x) (B : Set _))
        (by simpa only [Wkp.value_succ] using hu)] with x hx
    rw [hx, iteratedGradientChain_zero, hgradL x]
  have hlap : (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [wkpWeakLaplacian_ae_eq_of_contDiffOn u (L.contDiff.contDiffOn) hu] with x hx
    rw [hx, TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero,
      show ∇ (fun y ↦ L y) = Function.const (EuclideanSpace ℝ (Fin d)) e₀ from funext hgradL,
      fderiv_const, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero]
    rfl
  have hself := hN (Wkp.firstOrder 1 u)
  have hL_zero : ∫ x in (B : Set _),
      (-wkpWeakLaplacian u x) * W1p.value (Wkp.firstOrder 1 u) x = 0 := by
    rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
    refine integral_congr_ae (hlap.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.zero_apply, neg_zero, zero_mul]
  have hR_pos : ∫ x in (B : Set _),
      ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient (Wkp.firstOrder 1 u) x⟫_ℝ =
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    have he1 : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one, one_pow]
    have hcongr : ∫ x in (B : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient (Wkp.firstOrder 1 u) x⟫_ℝ =
        ∫ _ in (B : Set (EuclideanSpace ℝ (Fin d))), (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with x hx
      rw [hx, he1]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rfl
  have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
      (isBounded_ball.measure_lt_top).ne
  rw [hL_zero, hR_pos] at hself
  linarith

end Witnesses

end TauCeti.PDE
