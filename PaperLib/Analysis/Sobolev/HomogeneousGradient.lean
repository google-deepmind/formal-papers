/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Homogeneous Gradient Spaces, Annulus Poincaré–Wirtinger, and the Distributional Poincaré Lemma

For a finite-dimensional real inner product space `E` equipped with an additive Haar measure `μ`,
this module develops the distributional curl-free characterization of gradients on the whole space,
the Poincaré–Wirtinger inequality on annuli when `dim E ≥ 2`, the distributional Poincaré lemma
for locally integrable curl-free vector fields on `E`, and the density of test-function gradients
`∇ C_c^∞(E)` in `{∇u ∈ Lᵖ(E; E) : u ∈ L¹_loc(E)}` for `1 ≤ p < ∞` and `dim E ≥ 2`.

## Main declarations

* `MeasureTheory.IsDistributionalCurlFree`: distributional curl-free condition for locally
  integrable vector fields on `E`.
* `MeasureTheory.HasWeakFDerivOn.isDistributionalCurlFree`: every whole-space weak gradient is
  distributionally curl-free.
* `MeasureTheory.eLpNorm_sub_setAverage_le_of_isCompact_isConnected`: Poincaré–Wirtinger inequality
  on a compact connected set inside an open set.
* `MeasureTheory.eLpNorm_sub_setAverage_le_of_annulus`: scale-covariant Poincaré–Wirtinger
  inequality on dilated annuli for `2 ≤ Module.finrank ℝ E`.
* `MeasureTheory.exists_hasWeakFDerivOn_of_isDistributionalCurlFree`: the distributional Poincaré
  lemma on `E` (every curl-free `L¹_loc` vector field is the weak gradient of an `L¹_loc` scalar
  function).
* `MeasureTheory.mem_d1p0Submodule_of_hasWeakFDerivOn`: for `2 ≤ Module.finrank ℝ E` and
  `1 ≤ p < ∞`, every `Lᵖ` weak gradient belongs to `TauCeti.d1p0Submodule μ ⊤ p`.
* `MeasureTheory.isDistributionalCurlFree_of_mem_d1p0Submodule`: every field in
  `TauCeti.d1p0Submodule μ ⊤ p` is distributionally curl-free.
* `MeasureTheory.mem_d1p0Submodule_iff_isDistributionalCurlFree`: equivalence of `d1p0Submodule`
  and `IsDistributionalCurlFree` in `Lᵖ(E; E)` for `2 ≤ Module.finrank ℝ E` and `1 ≤ p < ∞`.
* `MeasureTheory.exists_tendsto_eLpNorm_gradient_of_hasWeakFDerivOn`: approximation of `Lᵖ` weak
  gradients by gradients of smooth compactly supported test functions.

## References

* Bartosz Bieganowski, Jarosław Mederski, *Explicit counterexamples to Frank-Loss optimizer
  conjectures for critical Dirac and vector Sobolev inequalities*, arXiv:2610.15787 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Distributional curl-free vector fields on `E` -/

section CurlFree

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector field `g : E → E` is **distributionally curl-free** on `E` (with respect to `μ`) if it
is locally integrable and satisfies `∫ ⟪g x, v⟫ ∂_w φ = ∫ ⟪g x, w⟫ ∂_v φ` for all directions
`v, w : E` and all test functions `φ ∈ C_c^∞(E)`. -/
def IsDistributionalCurlFree (μ : Measure E) (g : E → E) : Prop :=
  LocallyIntegrable g μ ∧
    ∀ (v w : E) (φ : 𝓓((⊤ : Opens E), ℝ)),
      ∫ x, ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ =
        ∫ x, ⟪g x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ

/-- Definitional unfolding lemma for `MeasureTheory.IsDistributionalCurlFree`. -/
theorem isDistributionalCurlFree_def (μ : Measure E) (g : E → E) :
    IsDistributionalCurlFree μ g =
      (LocallyIntegrable g μ ∧
        ∀ (v w : E) (φ : 𝓓((⊤ : Opens E), ℝ)),
          ∫ x, ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ =
            ∫ x, ⟪g x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ) := by
  rw [IsDistributionalCurlFree]

/-- Constructor-and-eliminator equivalence for `MeasureTheory.IsDistributionalCurlFree`. -/
theorem isDistributionalCurlFree_iff (μ : Measure E) (g : E → E) :
    IsDistributionalCurlFree μ g ↔
      LocallyIntegrable g μ ∧
        ∀ (v w : E) (φ : 𝓓((⊤ : Opens E), ℝ)),
          ∫ x, ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ =
            ∫ x, ⟪g x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ := by
  rw [IsDistributionalCurlFree]

/-- Extract local integrability from `MeasureTheory.IsDistributionalCurlFree`. -/
theorem IsDistributionalCurlFree.locallyIntegrable {μ : Measure E} {g : E → E}
    (h : IsDistributionalCurlFree μ g) : LocallyIntegrable g μ :=
  (isDistributionalCurlFree_iff μ g).1 h |>.1

/-- Extract the weak curl-free pairing identity from `MeasureTheory.IsDistributionalCurlFree`. -/
theorem IsDistributionalCurlFree.integral_inner_lineDeriv_eq {μ : Measure E} {g : E → E}
    (h : IsDistributionalCurlFree μ g) (v w : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ =
      ∫ x, ⟪g x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ :=
  ((isDistributionalCurlFree_iff μ g).1 h).2 v w φ

/-- Unbundled smooth compactly supported characterization of `IsDistributionalCurlFree`. -/
theorem isDistributionalCurlFree_iff_contDiff (μ : Measure E) (g : E → E) :
    IsDistributionalCurlFree μ g ↔
      LocallyIntegrable g μ ∧
        ∀ (v w : E) (φ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          ∫ x, ⟪g x, v⟫_ℝ * lineDeriv ℝ φ x w ∂μ =
            ∫ x, ⟪g x, w⟫_ℝ * lineDeriv ℝ φ x v ∂μ := by
  rw [isDistributionalCurlFree_iff]
  constructor
  · rintro ⟨hg, hcf⟩
    refine ⟨hg, fun v w φ hφ hc ↦ hcf v w ⟨φ, hφ, hc, fun _ _ ↦ Opens.mem_top _⟩⟩
  · rintro ⟨hg, hcf⟩
    exact ⟨hg, fun v w φ ↦ hcf v w φ φ.contDiff φ.hasCompactSupport⟩

/-- The zero field is distributionally curl-free. -/
theorem isDistributionalCurlFree_zero (μ : Measure E) : IsDistributionalCurlFree μ 0 :=
  (isDistributionalCurlFree_iff μ 0).2 ⟨locallyIntegrable_zero, fun _ _ _ ↦ by simp⟩

/-- Almost-everywhere congruence for `MeasureTheory.IsDistributionalCurlFree`. -/
theorem IsDistributionalCurlFree.congr_ae {μ : Measure E} {g₁ g₂ : E → E}
    (h : IsDistributionalCurlFree μ g₁) (hae : g₁ =ᵐ[μ] g₂) :
    IsDistributionalCurlFree μ g₂ := by
  refine (isDistributionalCurlFree_iff μ g₂).2 ⟨h.locallyIntegrable.congr hae, fun v w φ ↦ ?_⟩
  have hL : ∫ x, ⟪g₁ x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ =
      ∫ x, ⟪g₂ x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hR : ∫ x, ⟪g₁ x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ =
      ∫ x, ⟪g₂ x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← hL, ← hR]
  exact h.integral_inner_lineDeriv_eq v w φ

private lemma integrable_inner_lineDeriv [OpensMeasurableSpace E] {μ : Measure E} {g : E → E}
    (hg : LocallyIntegrable g μ) (v w : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w) μ := by
  let ψ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ w φ
  have hψ : (ψ : E → ℝ) = fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w :=
    funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  have hg_on : LocallyIntegrableOn (fun x ↦ ⟪g x, v⟫_ℝ) (⊤ : Opens E) μ :=
    (hg.inner_const v).locallyIntegrableOn _
  simpa only [smul_eq_mul, hψ, mul_comm] using ψ.integrable_smul hg_on

/-- Linear combination closure: sum of distributionally curl-free fields is curl-free. -/
theorem IsDistributionalCurlFree.add [OpensMeasurableSpace E] {μ : Measure E} {g₁ g₂ : E → E}
    (h₁ : IsDistributionalCurlFree μ g₁) (h₂ : IsDistributionalCurlFree μ g₂) :
    IsDistributionalCurlFree μ (g₁ + g₂) := by
  refine (isDistributionalCurlFree_iff μ (g₁ + g₂)).2
    ⟨h₁.locallyIntegrable.add h₂.locallyIntegrable, fun v w φ ↦ ?_⟩
  simp only [Pi.add_apply, inner_add_left, add_mul]
  rw [integral_add (integrable_inner_lineDeriv h₁.locallyIntegrable v w φ)
      (integrable_inner_lineDeriv h₂.locallyIntegrable v w φ),
    integral_add (integrable_inner_lineDeriv h₁.locallyIntegrable w v φ)
      (integrable_inner_lineDeriv h₂.locallyIntegrable w v φ),
    h₁.integral_inner_lineDeriv_eq v w φ, h₂.integral_inner_lineDeriv_eq v w φ]

/-- Scalar multiplication closure for `MeasureTheory.IsDistributionalCurlFree`. -/
theorem IsDistributionalCurlFree.smul {μ : Measure E} {g : E → E} (c : ℝ)
    (h : IsDistributionalCurlFree μ g) : IsDistributionalCurlFree μ (c • g) := by
  refine (isDistributionalCurlFree_iff μ (c • g)).2 ⟨h.locallyIntegrable.smul c, fun v w φ ↦ ?_⟩
  simp only [Pi.smul_apply, real_inner_smul_left, mul_assoc, integral_const_mul]
  rw [h.integral_inner_lineDeriv_eq v w φ]

/-- Negation closure for `MeasureTheory.IsDistributionalCurlFree`. -/
theorem IsDistributionalCurlFree.neg {μ : Measure E} {g : E → E}
    (h : IsDistributionalCurlFree μ g) : IsDistributionalCurlFree μ (-g) := by
  simpa using h.smul (-1)

/-- Subtraction closure for `MeasureTheory.IsDistributionalCurlFree`. -/
theorem IsDistributionalCurlFree.sub [OpensMeasurableSpace E] {μ : Measure E} {g₁ g₂ : E → E}
    (h₁ : IsDistributionalCurlFree μ g₁) (h₂ : IsDistributionalCurlFree μ g₂) :
    IsDistributionalCurlFree μ (g₁ - g₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Detecting `IsDistributionalCurlFree` on an orthonormal basis. -/
theorem isDistributionalCurlFree_of_orthonormalBasis [OpensMeasurableSpace E] {μ : Measure E}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {g : E → E}
    (hg : LocallyIntegrable g μ)
    (h : ∀ i j : ι, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪g x, b i⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x (b j) ∂μ =
        ∫ x, ⟪g x, b j⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x (b i) ∂μ) :
    IsDistributionalCurlFree μ g := by
  refine (isDistributionalCurlFree_iff μ g).2 ⟨hg, fun v w φ ↦ ?_⟩
  have hv : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hw : w = ∑ j, ⟪b j, w⟫_ℝ • b j := (b.sum_repr' w).symm
  have hd : Differentiable ℝ (φ : E → ℝ) :=
    (φ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).differentiable one_ne_zero
  have hfd : ∀ x z, lineDeriv ℝ (φ : E → ℝ) x z = fderiv ℝ (φ : E → ℝ) x z := fun x z ↦
    ((hd x).hasFDerivAt.hasLineDerivAt z).lineDeriv
  have hint (i j : ι) : Integrable (fun x ↦
      ⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ * (⟪g x, b i⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x (b j))) μ :=
    (integrable_inner_lineDeriv hg (b i) (b j) φ).const_mul _
  have hint' (i j : ι) : Integrable (fun x ↦
      ⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ * (⟪g x, b j⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x (b i))) μ :=
    (integrable_inner_lineDeriv hg (b j) (b i) φ).const_mul _
  have hL : (fun x ↦ ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w) = fun x ↦
      ∑ i, ∑ j, ⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ *
        (⟪g x, b i⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x (b j)) := by
    funext x
    conv_lhs => rw [hv, hw, inner_sum, hfd x (∑ j, _), map_sum]
    simp_rw [real_inner_smul_right, map_smul, smul_eq_mul, ← hfd, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : (fun x ↦ ⟪g x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v) = fun x ↦
      ∑ i, ∑ j, ⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ *
        (⟪g x, b j⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x (b i)) := by
    funext x
    conv_lhs => rw [hw, hv, inner_sum, hfd x (∑ i, _), map_sum]
    simp_rw [real_inner_smul_right, map_smul, smul_eq_mul, ← hfd, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL, hR, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint' i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j, integral_finsetSum _ fun j _ ↦ hint' i j]
  simp_rw [integral_const_mul, h]

/-- Every whole-space weak gradient is distributionally curl-free. -/
theorem HasWeakFDerivOn.isDistributionalCurlFree [FiniteDimensional ℝ E] {μ : Measure E}
    {u : E → ℝ} {g : E → E} (hu : HasWeakFDerivOn μ ⊤ u fun x ↦ innerSL ℝ (g x)) :
    IsDistributionalCurlFree μ g := by
  have hg : LocallyIntegrable g μ := by
    have hloc := hu.locallyIntegrableOn_gradient
    rwa [Opens.coe_top, locallyIntegrableOn_univ] at hloc
  refine (isDistributionalCurlFree_iff μ g).2 ⟨hg, fun v w φ ↦ ?_⟩
  let φw : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ w φ
  let φv : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ v φ
  have hφw : (φw : E → ℝ) = fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w :=
    funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  have hφv : (φv : E → ℝ) = fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v :=
    funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  have hv := (hu.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul φw
  have hw := (hu.hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul φv
  simp only [innerSL_apply_apply, smul_eq_mul, hφw, hφv] at hv hw
  have h2 : ContDiff ℝ (2 : WithTop ℕ∞) (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hd1 : Differentiable ℝ (φ : E → ℝ) := h2.differentiable (by decide)
  have hf1 : Differentiable ℝ (fderiv ℝ (φ : E → ℝ)) :=
    (h2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have hsymm (x : E) : lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y w) x v =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y v) x w := by
    have hld2 (u₁ u₂ : E) : lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y u₁) x u₂ =
        fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x u₂ u₁ := by
      have hfd_fun : (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y u₁) =
          fun y ↦ ContinuousLinearMap.apply ℝ ℝ u₁ (fderiv ℝ (φ : E → ℝ) y) :=
        funext fun y ↦ ((hd1 y).hasFDerivAt.hasLineDerivAt u₁).lineDeriv
      rw [hfd_fun]
      exact (((ContinuousLinearMap.apply ℝ ℝ u₁).hasFDerivAt.comp x
        (hf1 x).hasFDerivAt).hasLineDerivAt u₂).lineDeriv
    rw [hld2 w v, hld2 v w]
    exact (h2.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have hv_swap : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w * ⟪g x, v⟫_ℝ) =
      fun x ↦ ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w := funext fun x ↦ mul_comm _ _
  have hw_swap : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * ⟪g x, w⟫_ℝ) =
      fun x ↦ ⟪g x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v := funext fun x ↦ mul_comm _ _
  rw [hv_swap] at hv
  rw [hw_swap] at hw
  have hL : ∫ x, ⟪g x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ =
      -∫ x, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y w) x v * u x ∂μ := by linarith
  have hR : ∫ x, ⟪g x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ =
      -∫ x, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y v) x w * u x ∂μ := by linarith
  rw [hL, hR]
  congr 2; ext x; rw [hsymm x]

end CurlFree

/-! ### 2. Connected compact-in-open and annulus Poincaré–Wirtinger inequalities -/

section AnnulusPoincare

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma setAverage_diff_enorm_le_of_ball {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {x₀ : E} {r : ℝ} (_ : 0 < r) {S : Set E} (hS : IsOpen S) (hSne : S.Nonempty)
    (hSsub : S ⊆ ball x₀ r) {u : E → F} (hu : ContDiffOn ℝ 1 u (ball x₀ r)) :
    eLpNorm (fun x ↦ u x - ⨍ y in S, u y ∂μ) p (μ.restrict (ball x₀ r)) ≤
      ENNReal.ofReal (μ.real (ball 0 1) * diam (ball x₀ r) ^ (finrank ℝ E + 1) / μ.real S) *
        eLpNorm (fderiv ℝ u) p (μ.restrict (ball x₀ r)) :=
  eLpNorm_sub_setAverage_le_of_convex (convex_ball x₀ r) isBounded_ball hu hSsub
    (hS.measure_ne_zero μ hSne) hp hp'

private lemma enorm_setAverage_sub_le_of_inter_nonempty {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {x₁ x₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hinter : (ball x₁ r₁ ∩ ball x₂ r₂).Nonempty)
    {U : Set E} (hU₁ : ball x₁ r₁ ⊆ U) (hU₂ : ball x₂ r₂ ⊆ U) :
    ∃ C ≥ 0, ∀ {u : E → F}, ContDiffOn ℝ 1 u U →
      ‖⨍ y in ball x₁ r₁, u y ∂μ - ⨍ y in ball x₂ r₂, u y ∂μ‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
  let S := ball x₁ r₁ ∩ ball x₂ r₂
  have hS_open : IsOpen S := isOpen_ball.inter isOpen_ball
  have hS_pos : 0 < μ S := hS_open.measure_pos μ hinter
  have hS_fin : μ S ≠ ⊤ := (isBounded_ball.subset inter_subset_left).measure_lt_top.ne
  let c₁ := μ.real (ball 0 1) * diam (ball x₁ r₁) ^ (finrank ℝ E + 1) / μ.real S
  let c₂ := μ.real (ball 0 1) * diam (ball x₂ r₂) ^ (finrank ℝ E + 1) / μ.real S
  let c₁' := μ.real (ball 0 1) * diam (ball x₁ r₁) ^ (finrank ℝ E + 1) / μ.real (ball x₁ r₁)
  let c₂' := μ.real (ball 0 1) * diam (ball x₂ r₂) ^ (finrank ℝ E + 1) / μ.real (ball x₂ r₂)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  let M : ℝ≥0∞ := (μ S) ^ (1 / p.toReal)
  have hM_pos : 0 < M := ENNReal.rpow_pos hS_pos hS_fin
  have hM_ne_top : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hS_fin
  refine ⟨M⁻¹.toReal * (c₁ + c₁' + c₂ + c₂'), by positivity, fun {u} hu ↦ ?_⟩
  let mS := ⨍ y in S, u y ∂μ
  let m₁ := ⨍ y in ball x₁ r₁, u y ∂μ
  let m₂ := ⨍ y in ball x₂ r₂, u y ∂μ
  have hm (B : Set E) (hSB : S ⊆ B) (hBU : B ⊆ U) (c c' : ℝ) (hc : 0 ≤ c) (hc' : 0 ≤ c')
      (hS_est : eLpNorm (fun x ↦ u x - mS) p (μ.restrict B) ≤
        ENNReal.ofReal c * eLpNorm (fderiv ℝ u) p (μ.restrict B))
      (hB_est : eLpNorm (fun x ↦ u x - ⨍ y in B, u y ∂μ) p (μ.restrict B) ≤
        ENNReal.ofReal c' * eLpNorm (fderiv ℝ u) p (μ.restrict B)) :
      ‖(⨍ y in B, u y ∂μ) - mS‖ₑ * M ≤
        ENNReal.ofReal (c + c') * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
    have hfun : (fun _ : E ↦ (⨍ y in B, u y ∂μ) - mS) =
        (fun x ↦ u x - mS) - (fun x ↦ u x - ⨍ y in B, u y ∂μ) := by ext x; simp
    calc
      ‖(⨍ y in B, u y ∂μ) - mS‖ₑ * M
          = eLpNorm (fun _ : E ↦ (⨍ y in B, u y ∂μ) - mS) p (μ.restrict S) := by
            rw [eLpNorm_const' _ hp0 hp', Measure.restrict_apply_univ]
      _ ≤ eLpNorm (fun x ↦ u x - mS) p (μ.restrict S) +
          eLpNorm (fun x ↦ u x - ⨍ y in B, u y ∂μ) p (μ.restrict S) := by
            rw [hfun]; exact eLpNorm_sub_le hp
      _ ≤ eLpNorm (fun x ↦ u x - mS) p (μ.restrict B) +
          eLpNorm (fun x ↦ u x - ⨍ y in B, u y ∂μ) p (μ.restrict B) := by gcongr
      _ ≤ ENNReal.ofReal c * eLpNorm (fderiv ℝ u) p (μ.restrict U) +
          ENNReal.ofReal c' * eLpNorm (fderiv ℝ u) p (μ.restrict U) :=
            add_le_add (hS_est.trans (by gcongr)) (hB_est.trans (by gcongr))
      _ = ENNReal.ofReal (c + c') * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
            rw [ENNReal.ofReal_add hc hc', add_mul]
  have hm₁ := hm (ball x₁ r₁) inter_subset_left hU₁ c₁ c₁' (by positivity) (by positivity)
    (setAverage_diff_enorm_le_of_ball (μ := μ) hp hp' hr₁ hS_open hinter inter_subset_left
      (hu.mono hU₁))
    (setAverage_diff_enorm_le_of_ball (μ := μ) hp hp' hr₁ isOpen_ball ⟨x₁, mem_ball_self hr₁⟩
      Subset.rfl (hu.mono hU₁))
  have hm₂ := hm (ball x₂ r₂) inter_subset_right hU₂ c₂ c₂' (by positivity) (by positivity)
    (setAverage_diff_enorm_le_of_ball (μ := μ) hp hp' hr₂ hS_open hinter inter_subset_right
      (hu.mono hU₂))
    (setAverage_diff_enorm_le_of_ball (μ := μ) hp hp' hr₂ isOpen_ball ⟨x₂, mem_ball_self hr₂⟩
      Subset.rfl (hu.mono hU₂))
  have hmul : ‖m₁ - m₂‖ₑ * M ≤
      ENNReal.ofReal (c₁ + c₁' + c₂ + c₂') * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
    have htri : ‖m₁ - m₂‖ₑ ≤ ‖m₁ - mS‖ₑ + ‖m₂ - mS‖ₑ := by
      rw [← sub_sub_sub_cancel_right m₁ m₂ mS]; exact eNorm_sub_le
    calc
      ‖m₁ - m₂‖ₑ * M ≤ (‖m₁ - mS‖ₑ + ‖m₂ - mS‖ₑ) * M := by gcongr
      _ = ‖m₁ - mS‖ₑ * M + ‖m₂ - mS‖ₑ * M := add_mul _ _ _
      _ ≤ ENNReal.ofReal (c₁ + c₁') * eLpNorm (fderiv ℝ u) p (μ.restrict U) +
          ENNReal.ofReal (c₂ + c₂') * eLpNorm (fderiv ℝ u) p (μ.restrict U) := add_le_add hm₁ hm₂
      _ = ENNReal.ofReal (c₁ + c₁' + c₂ + c₂') * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  calc
    ‖m₁ - m₂‖ₑ = (‖m₁ - m₂‖ₑ * M) * M⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hM_pos.ne' hM_ne_top, mul_one]
    _ ≤ (ENNReal.ofReal (c₁ + c₁' + c₂ + c₂') * eLpNorm (fderiv ℝ u) p (μ.restrict U)) * M⁻¹ := by
      gcongr
    _ = ENNReal.ofReal (M⁻¹.toReal * (c₁ + c₁' + c₂ + c₂')) *
        eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hM_pos.ne')]; ring

/-- **Poincaré–Wirtinger inequality on compact connected subsets**: if `K ⊆ U` is compact and
connected inside an open set `U`, and `1 ≤ p < ∞`, then there exist a nonempty open subset `S ⊆ U`
and `C ≥ 0` bounding `‖u - ⨍_S u‖_{L^p(K)}` by `C * ‖Du‖_{L^p(U)}` for all `u ∈ C^1(U; F)`. -/
theorem eLpNorm_sub_setAverage_le_of_isCompact_isConnected {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {K U : Set E} (hK_cpt : IsCompact K) (hK_conn : IsConnected K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ S ⊆ U, IsOpen S ∧ S.Nonempty ∧ ∃ C ≥ 0, ∀ {u : E → F}, ContDiffOn ℝ 1 u U →
      eLpNorm (fun x ↦ u x - ⨍ y in S, u y ∂μ) p (μ.restrict K) ≤
        ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
  classical
  have hr_ex : ∀ x : E, ∃ r : ℝ, 0 < r ∧ (x ∈ K → ball x r ⊆ U) := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x (hKU hx); exact ⟨r, hr, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_sub using hr_ex
  obtain ⟨tset, ht_K, ht_fin, hK_sub⟩ := hK_cpt.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball) (fun x hx ↦ mem_biUnion hx (mem_ball_self (hr_pos x)))
  let t : Finset E := ht_fin.toFinset
  have ht_sub_K : ∀ x ∈ t, x ∈ K := fun x hx ↦ ht_K ((ht_fin.mem_toFinset).1 hx)
  have hK_sub' : K ⊆ ⋃ x ∈ t, ball x (r x) := fun y hy ↦ by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hK_sub hy)
    exact mem_biUnion ((ht_fin.mem_toFinset).2 hxt) hyx
  obtain ⟨y₀, hy₀⟩ := hK_conn.nonempty
  obtain ⟨x₀, hx₀, hy₀_ball⟩ := mem_iUnion₂.1 (hK_sub' hy₀)
  let S := ball x₀ (r x₀)
  let P : E → Prop := fun x ↦ x ∈ t ∧ ∃ C ≥ 0, ∀ {u : E → F}, ContDiffOn ℝ 1 u U →
    ‖⨍ y in ball x (r x), u y ∂μ - ⨍ y in S, u y ∂μ‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (μ.restrict U)
  let R : Finset E := t.filter P
  have hx₀R : x₀ ∈ R := Finset.mem_filter.2 ⟨hx₀, hx₀, 0, le_rfl, fun _ ↦ by simp [S]⟩
  let U_R : Set E := ⋃ x ∈ R, ball x (r x)
  let U_NR : Set E := ⋃ x ∈ t \ R, ball x (r x)
  have hK_union : K ⊆ U_R ∪ U_NR := fun y hy ↦ by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hK_sub' hy)
    by_cases hxR : x ∈ R
    · exact Or.inl (mem_biUnion hxR hyx)
    · exact Or.inr (mem_biUnion (Finset.mem_sdiff.2 ⟨hxt, hxR⟩) hyx)
  have hK_disj : K ∩ (U_R ∩ U_NR) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hyR hyNR
    obtain ⟨x₁, hx₁R, hy₁⟩ := by simpa [U_R] using hyR
    obtain ⟨x₂, hx₂NR, hy₂⟩ := by simpa [U_NR] using hyNR
    have ⟨hx₂t, hx₂not⟩ := hx₂NR
    have hx₁P := (Finset.mem_filter.1 hx₁R).2
    obtain ⟨C₁, hC₁, havg₁⟩ := hx₁P.2
    obtain ⟨C₁₂, hC₁₂, havg₁₂⟩ := enorm_setAverage_sub_le_of_inter_nonempty (μ := μ) (F := F) hp hp'
      (hr_pos x₂) (hr_pos x₁) ⟨y, hy₂, hy₁⟩ (hr_sub x₂ (ht_sub_K x₂ hx₂t))
      (hr_sub x₁ (ht_sub_K x₁ hx₁P.1))
    apply hx₂not
    refine Finset.mem_filter.2 ⟨hx₂t, hx₂t, C₁₂ + C₁, by positivity, fun {u} hu ↦ ?_⟩
    have htri : ‖⨍ z in ball x₂ (r x₂), u z ∂μ - ⨍ z in S, u z ∂μ‖ₑ ≤
        ‖⨍ z in ball x₂ (r x₂), u z ∂μ - ⨍ z in ball x₁ (r x₁), u z ∂μ‖ₑ +
          ‖⨍ z in ball x₁ (r x₁), u z ∂μ - ⨍ z in S, u z ∂μ‖ₑ := by
      rw [← sub_add_sub_cancel (⨍ z in ball x₂ (r x₂), u z ∂μ)
        (⨍ z in ball x₁ (r x₁), u z ∂μ) (⨍ z in S, u z ∂μ)]; exact eNorm_add_le _ _
    calc
      ‖⨍ z in ball x₂ (r x₂), u z ∂μ - ⨍ z in S, u z ∂μ‖ₑ
          ≤ ENNReal.ofReal C₁₂ * eLpNorm (fderiv ℝ u) p (μ.restrict U) +
              ENNReal.ofReal C₁ * eLpNorm (fderiv ℝ u) p (μ.restrict U) :=
            htri.trans (add_le_add (havg₁₂ hu) (havg₁ hu))
      _ = ENNReal.ofReal (C₁₂ + C₁) * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
            rw [ENNReal.ofReal_add hC₁₂ hC₁, add_mul]
  have hK_UR : K ⊆ U_R := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hK_conn.isPreconnected U_R U_NR
        (isOpen_biUnion fun _ _ ↦ isOpen_ball) (isOpen_biUnion fun _ _ ↦ isOpen_ball)
        hK_union hK_disj with h | h
    · exact h
    · exfalso
      have hmem : y₀ ∈ K ∩ (U_R ∩ U_NR) := ⟨hy₀, mem_biUnion hx₀R hy₀_ball, h hy₀⟩
      rw [hK_disj] at hmem; exact hmem
  have hball_bound : ∀ x ∈ R, ∃ C ≥ 0, ∀ {u : E → F}, ContDiffOn ℝ 1 u U →
      eLpNorm (fun z ↦ u z - ⨍ y in S, u y ∂μ) p (μ.restrict (ball x (r x))) ≤
        ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (μ.restrict U) := fun x hxR ↦ by
    have hxP := (Finset.mem_filter.1 hxR).2
    obtain ⟨C_avg, hC_avg, havg⟩ := hxP.2
    let C_pw := μ.real (ball 0 1) * diam (ball x (r x)) ^ (finrank ℝ E + 1) / μ.real (ball x (r x))
    let M_x : ℝ≥0∞ := (μ (ball x (r x))) ^ (1 / p.toReal)
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hM_fin : M_x ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
      isBounded_ball.measure_lt_top.ne
    refine ⟨C_pw + M_x.toReal * C_avg, by positivity, fun {u} hu ↦ ?_⟩
    have hpw : eLpNorm (fun z ↦ u z - ⨍ y in ball x (r x), u y ∂μ) p
        (μ.restrict (ball x (r x))) ≤
          ENNReal.ofReal C_pw * eLpNorm (fderiv ℝ u) p (μ.restrict U) :=
      (setAverage_diff_enorm_le_of_ball (μ := μ) hp hp' (hr_pos x) isOpen_ball
        ⟨x, mem_ball_self (hr_pos x)⟩ Subset.rfl
        (hu.mono (hr_sub x (ht_sub_K x hxP.1)))).trans (by
          gcongr; exact hr_sub x (ht_sub_K x hxP.1))
    have hconst : eLpNorm (fun _ : E ↦ ⨍ y in ball x (r x), u y ∂μ - ⨍ y in S, u y ∂μ) p
        (μ.restrict (ball x (r x))) ≤ ENNReal.ofReal (M_x.toReal * C_avg) *
          eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
      rw [eLpNorm_const' _ hp0 hp', Measure.restrict_apply_univ,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM_fin]
      calc
        ‖⨍ y in ball x (r x), u y ∂μ - ⨍ y in S, u y ∂μ‖ₑ * M_x
            ≤ (ENNReal.ofReal C_avg * eLpNorm (fderiv ℝ u) p (μ.restrict U)) * M_x := by
              gcongr; exact havg hu
        _ = M_x * ENNReal.ofReal C_avg * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by ring
    have hfun : (fun z ↦ u z - ⨍ y in S, u y ∂μ) =
        (fun z ↦ u z - ⨍ y in ball x (r x), u y ∂μ) +
          (fun _ ↦ ⨍ y in ball x (r x), u y ∂μ - ⨍ y in S, u y ∂μ) := by ext z; simp
    calc
      eLpNorm (fun z ↦ u z - ⨍ y in S, u y ∂μ) p (μ.restrict (ball x (r x)))
          ≤ eLpNorm (fun z ↦ u z - ⨍ y in ball x (r x), u y ∂μ) p (μ.restrict (ball x (r x))) +
            eLpNorm (fun _ ↦ ⨍ y in ball x (r x), u y ∂μ - ⨍ y in S, u y ∂μ) p
              (μ.restrict (ball x (r x))) := by rw [hfun]; exact eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal C_pw * eLpNorm (fderiv ℝ u) p (μ.restrict U) +
            ENNReal.ofReal (M_x.toReal * C_avg) * eLpNorm (fderiv ℝ u) p (μ.restrict U) :=
          add_le_add hpw hconst
      _ = ENNReal.ofReal (C_pw + M_x.toReal * C_avg) * eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  choose C_ball hC_ball hball_est using hball_bound
  refine ⟨S, hr_sub x₀ (ht_sub_K x₀ hx₀), isOpen_ball, ⟨x₀, mem_ball_self (hr_pos x₀)⟩,
    ∑ x ∈ R, (if hx : x ∈ R then C_ball x hx else 0),
    Finset.sum_nonneg fun x hx ↦ by simp [hx, hC_ball x hx], fun {u} hu ↦ ?_⟩
  calc
    eLpNorm (fun z ↦ u z - ⨍ y in S, u y ∂μ) p (μ.restrict K)
        ≤ eLpNorm (fun z ↦ u z - ⨍ y in S, u y ∂μ) p (μ.restrict U_R) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hK_UR)
    _ ≤ ∑ x ∈ R, eLpNorm (fun z ↦ u z - ⨍ y in S, u y ∂μ) p (μ.restrict (ball x (r x))) :=
          eLpNorm_restrict_biUnion_finset_le _ hp R fun x ↦ ball x (r x)
    _ ≤ ∑ x ∈ R, ENNReal.ofReal (if hx : x ∈ R then C_ball x hx else 0) *
          eLpNorm (fderiv ℝ u) p (μ.restrict U) :=
          Finset.sum_le_sum fun x hx ↦ by simpa [hx] using hball_est x hx hu
    _ = ENNReal.ofReal (∑ x ∈ R, (if hx : x ∈ R then C_ball x hx else 0)) *
          eLpNorm (fderiv ℝ u) p (μ.restrict U) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun x hx ↦ by simp [hx, hC_ball x hx]]

private lemma eLpNorm_restrict_smulSet_of_pos {G : Type*} [NormedAddCommGroup G]
    (g : E → G) {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R) {s : Set E} (hs : MeasurableSet s) :
    eLpNorm (fun x ↦ g (R • x)) p (μ.restrict s) =
      ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal) *
        eLpNorm g p (μ.restrict ((R • ·) '' s)) := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 R hR.ne')).toMeasurableEquiv
  have hRs : MeasurableSet ((R • ·) '' s) := e.measurableEmbedding.measurableSet_image.2 hs
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hRs.nullMeasurableSet]
  have hind : s.indicator (fun x ↦ g (R • x)) = fun x ↦ ((R • ·) '' s).indicator g (e x) := by
    ext x; change s.indicator (fun x ↦ g (R • x)) x = ((R • ·) '' s).indicator g (R • x)
    by_cases hx : x ∈ s
    · simp [hx, Set.mem_image_of_mem _ hx]
    · have hx' : R • x ∉ (R • ·) '' s := by
        rintro ⟨y, hy, hyx⟩
        exact hx ((by simpa [hR.ne', smul_smul] using congrArg (R⁻¹ • ·) hyx : y = x) ▸ hy)
      simp [hx, hx']
  have h1 : eLpNorm (fun x ↦ ((R • ·) '' s).indicator g (e x)) p μ =
      eLpNorm (((R • ·) '' s).indicator g) p (Measure.map e μ) := by
    simpa only [Function.comp_def] using
      (e.measurableEmbedding.eLpNorm_map_measure (p := p) (μ := μ)
        (g := ((R • ·) '' s).indicator g)).symm
  have hpos : 0 < (R ^ finrank ℝ E)⁻¹ := inv_pos.2 (pow_pos hR _)
  have hmap : Measure.map e μ = ENNReal.ofReal (R ^ finrank ℝ E)⁻¹ • μ := by
    change Measure.map (fun x : E ↦ R • x) μ = _
    rw [Measure.map_addHaar_smul μ hR.ne', abs_of_pos hpos]
  rw [hind, h1, hmap, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 hpos).ne', smul_eq_mul,
    ← ENNReal.ofReal_rpow_of_pos hpos]

/-- **Scale-covariant annulus Poincaré–Wirtinger inequality**: for `2 ≤ finrank ℝ E`,
`0 < r₀ < r₁ ≤ r₂ < r₃`, and `1 ≤ p < ∞`, there exist a nonempty open set `S₀ ⊆ U₁` and `C ≥ 0`
such that on every dilated annulus `R • K₁ ⊆ R • U₁` (`R > 0`),
`‖u - ⨍_{R•S₀} u‖_{L^p(R•K₁)} ≤ C R ‖Du‖_{L^p(R•U₁)}`. -/
theorem eLpNorm_sub_setAverage_le_of_annulus (hdim : 2 ≤ finrank ℝ E)
    {r₀ r₁ r₂ r₃ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ < r₃)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    ∃ S₀ ⊆ {x : E | r₀ < ‖x‖ ∧ ‖x‖ < r₃}, IsOpen S₀ ∧ S₀.Nonempty ∧
      ∃ C ≥ 0, ∀ {R : ℝ} (_ : 0 < R) {u : E → F},
        ContDiffOn ℝ 1 u ((R • ·) '' {x : E | r₀ < ‖x‖ ∧ ‖x‖ < r₃}) →
        eLpNorm (fun x ↦ u x - ⨍ y in (R • ·) '' S₀, u y ∂μ) p
            (μ.restrict ((R • ·) '' {x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂})) ≤
          ENNReal.ofReal (C * R) *
            eLpNorm (fderiv ℝ u) p (μ.restrict ((R • ·) '' {x : E | r₀ < ‖x‖ ∧ ‖x‖ < r₃})) := by
  let K₁ : Set E := {x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  let U₁ : Set E := {x : E | r₀ < ‖x‖ ∧ ‖x‖ < r₃}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hK₁_closed : IsClosed K₁ :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK₁_cpt : IsCompact K₁ :=
    (isCompact_closedBall (0 : E) r₂).of_isClosed_subset hK₁_closed fun x hx ↦ by
      simpa only [mem_closedBall_zero_iff] using hx.2
  have hK₁_eq : K₁ = (fun q : ℝ × E ↦ q.1 • q.2) '' (Icc r₁ r₂ ×ˢ sphere (0 : E) 1) := by
    ext x; constructor
    · intro hx
      have hx0 : ‖x‖ ≠ 0 := (hr₀.trans_le (hr₀₁.le.trans hx.1)).ne'
      exact ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, by simp [norm_smul, hx0]⟩, by simp [smul_smul, hx0]⟩
    · rintro ⟨⟨t, ω⟩, ⟨ht, hω⟩, rfl⟩
      have ht0 : 0 ≤ t := (hr₀.trans_le (hr₀₁.le.trans ht.1)).le
      simpa [K₁, norm_smul, abs_of_nonneg ht0, show ‖ω‖ = 1 by simpa using hω] using ht
  have hsphere : IsConnected (sphere (0 : E) 1) :=
    isConnected_sphere (by rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ E))
      0 zero_le_one
  have hK₁_conn : IsConnected K₁ :=
    hK₁_eq ▸ ((isConnected_Icc hr₁₂).prod hsphere).image _
      (continuous_fst.smul continuous_snd).continuousOn
  obtain ⟨S₀, hS₀_sub, hS₀_open, hS₀_ne, C, hC, hpw⟩ :=
    eLpNorm_sub_setAverage_le_of_isCompact_isConnected (μ := μ) (F := F) hp hp' hK₁_cpt hK₁_conn
      hU₁_open fun x hx ↦ ⟨hr₀₁.trans_le hx.1, hx.2.trans_lt hr₂₃⟩
  refine ⟨S₀, hS₀_sub, hS₀_open, hS₀_ne, C, hC, fun {R} hR {u} hu ↦ ?_⟩
  let v : E → F := fun y ↦ u (R • y)
  have hv_cd : ContDiffOn ℝ 1 v U₁ :=
    hu.comp (contDiff_const.smul contDiff_id).contDiffOn fun y hy ↦ ⟨y, hy, rfl⟩
  have havg : ⨍ y in (R • ·) '' S₀, u y ∂μ = ⨍ y in S₀, v y ∂μ := by
    rw [setAverage_eq, setAverage_eq, Set.image_smul,
      Measure.setIntegral_comp_smul_of_pos μ u S₀ hR, measureReal_def, measureReal_def,
      Measure.addHaar_smul μ R S₀, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hR _)]
    simp only [smul_smul, mul_inv]; rw [mul_comm (R ^ finrank ℝ E)⁻¹]
  have hfd_v : EqOn (fderiv ℝ v) (fun y ↦ R • fderiv ℝ u (R • y)) U₁ := fun y hy ↦ by
    have hRu_open : IsOpen ((R • ·) '' U₁) :=
      (Homeomorph.smul (Units.mk0 R hR.ne')).isOpen_image.2 hU₁_open
    have hdu : DifferentiableAt ℝ u (R • y) :=
      (hu.differentiableOn one_ne_zero).differentiableAt (hRu_open.mem_nhds ⟨y, hy, rfl⟩)
    have hv_fd : HasFDerivAt v ((fderiv ℝ u (R • y)).comp (R • ContinuousLinearMap.id ℝ E)) y :=
      hdu.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul R)
    rw [hv_fd.fderiv]; ext w; simp
  have hR_pos_pow : 0 < (R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal := by positivity
  have hR_ne0 : ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hR_pos_pow).ne'
  have hL_scale :
      eLpNorm (fun x ↦ u x - ⨍ y in (R • ·) '' S₀, u y ∂μ) p (μ.restrict ((R • ·) '' K₁)) =
      (ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal))⁻¹ *
        eLpNorm (fun y ↦ v y - ⨍ z in S₀, v z ∂μ) p (μ.restrict K₁) := by
    have hsm := eLpNorm_restrict_smulSet_of_pos (μ := μ)
      (fun x ↦ u x - ⨍ y in (R • ·) '' S₀, u y ∂μ) (p := p) hR hK₁_closed.measurableSet
    simp only [havg] at hsm ⊢
    rw [hsm, ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 ENNReal.ofReal_ne_top, one_mul]
  have hR_scale : eLpNorm (fderiv ℝ v) p (μ.restrict U₁) =
      ENNReal.ofReal R * ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal) *
        eLpNorm (fderiv ℝ u) p (μ.restrict ((R • ·) '' U₁)) := by
    have hcongr : eLpNorm (fderiv ℝ v) p (μ.restrict U₁) =
        eLpNorm (R • fun y ↦ fderiv ℝ u (R • y)) p (μ.restrict U₁) :=
      eLpNorm_congr_ae <| by
        filter_upwards [ae_restrict_mem hU₁_open.measurableSet] with y hy; exact hfd_v hy
    rw [hcongr, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hR,
      eLpNorm_restrict_smulSet_of_pos (μ := μ) (fderiv ℝ u) hR hU₁_open.measurableSet, mul_assoc]
  rw [hL_scale]
  calc
    (ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal))⁻¹ *
        eLpNorm (fun y ↦ v y - ⨍ z in S₀, v z ∂μ) p (μ.restrict K₁)
        ≤ (ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal))⁻¹ *
            (ENNReal.ofReal C * eLpNorm (fderiv ℝ v) p (μ.restrict U₁)) := by
              gcongr; exact hpw hv_cd
    _ = ENNReal.ofReal (C * R) * eLpNorm (fderiv ℝ u) p (μ.restrict ((R • ·) '' U₁)) := by
          rw [hR_scale, ENNReal.ofReal_mul hC]
          have hcancel : (ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal))⁻¹ *
              (ENNReal.ofReal C * (ENNReal.ofReal R *
                ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal) *
                  eLpNorm (fderiv ℝ u) p (μ.restrict ((R • ·) '' U₁)))) =
              ((ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal))⁻¹ *
                ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹ ^ (1 / p).toReal)) *
                  (ENNReal.ofReal C * ENNReal.ofReal R *
                    eLpNorm (fderiv ℝ u) p (μ.restrict ((R • ·) '' U₁))) := by ring
          rw [hcancel, ENNReal.inv_mul_cancel hR_ne0 ENNReal.ofReal_ne_top, one_mul]

end AnnulusPoincare

/-! ### 3. The distributional Poincaré lemma on `E` -/

section DistributionalPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma isNegInvariant_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.IsNegInvariant :=
  ⟨by
    have hfun : (Neg.neg : E → E) = fun x : E ↦ (-1 : ℝ) • x :=
      funext fun x ↦ (neg_one_smul ℝ x).symm
    change Measure.map (Neg.neg : E → E) μ = μ
    rw [hfun, Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp⟩

private lemma isSymm_fderiv_inner_mollify (ψ : E → ℝ) (hψ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hψ_cpt : HasCompactSupport ψ) {g : E → E} (hg : IsDistributionalCurlFree μ g) (x v w : E) :
    fderiv ℝ (fun y ↦ innerSL ℝ ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) y)) x v w =
      fderiv ℝ (fun y ↦ innerSL ℝ ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) y)) x w v := by
  have : μ.IsNegInvariant := isNegInvariant_of_isAddHaarMeasure μ
  have hg_loc : LocallyIntegrable g μ := hg.locallyIntegrable
  let G : E → E := ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  let L : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).precompL E
  have hψ_cd1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  have hG_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) G :=
    hψ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hψ_cd hg_loc
  have hfd_g : HasFDerivAt G ((fderiv ℝ ψ ⋆[L, μ] g) x) x :=
    hψ_cpt.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hψ_cd1 hg_loc x
  have hfd_form : HasFDerivAt (fun y ↦ innerSL ℝ (G y))
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (fderiv ℝ G x)) x :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hG_cd.differentiable (by simp) x).hasFDerivAt)
  have hinner_eval (u₁ u₂ : E) :
      fderiv ℝ (fun y ↦ innerSL ℝ (G y)) x u₁ u₂ = ⟪fderiv ℝ G x u₁, u₂⟫_ℝ := by
    rw [hfd_form.fderiv]; rfl
  have hcov_apply (u₁ u₂ : E) :
      ⟪fderiv ℝ G x u₁, u₂⟫_ℝ =
        -∫ y, ⟪g y, u₂⟫_ℝ * lineDeriv ℝ (fun z ↦ ψ (x - z)) y u₁ ∂μ := by
    have hint_f : Integrable (fun t ↦ L (fderiv ℝ ψ t) (g (x - t))) μ :=
      ((hψ_cpt.fderiv ℝ).convolutionExists_left L
        (hψ_cd1.continuous_fderiv one_ne_zero) hg_loc x).integrable
    have hint_u₁ : Integrable (fun t ↦ fderiv ℝ ψ t u₁ • g (x - t)) μ :=
      (ContinuousLinearMap.apply ℝ E u₁).integrable_comp hint_f
    rw [hfd_g.fderiv]
    have heval : (fderiv ℝ ψ ⋆[L, μ] g) x u₁ = ∫ t, fderiv ℝ ψ t u₁ • g (x - t) ∂μ := by
      rw [convolution_def, ContinuousLinearMap.integral_apply hint_f]; rfl
    rw [heval, real_inner_comm u₂, ← integral_inner hint_u₁ u₂]
    simp_rw [real_inner_smul_right, ← real_inner_comm u₂]
    have hsub : ∫ y, fderiv ℝ ψ (x - y) u₁ * ⟪g y, u₂⟫_ℝ ∂μ =
        ∫ t, fderiv ℝ ψ t u₁ * ⟪g (x - t), u₂⟫_ℝ ∂μ := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun y ↦ fderiv ℝ ψ (x - y) u₁ * ⟪g y, u₂⟫_ℝ) μ x).symm
    rw [← hsub, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hdψ : HasFDerivAt ψ (fderiv ℝ ψ (x - y)) (x - y) :=
      (hψ_cd1.differentiable one_ne_zero (x - y)).hasFDerivAt
    have hld : lineDeriv ℝ (fun z ↦ ψ (x - z)) y u₁ = -fderiv ℝ ψ (x - y) u₁ := by
      simpa [Function.comp_def] using
        ((hdψ.comp y ((hasFDerivAt_id y).const_sub x)).hasLineDerivAt u₁).lineDeriv
    dsimp only; rw [hld]; ring
  let φ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun z ↦ ψ (x - z), hψ_cd.comp (contDiff_const.sub contDiff_id),
      hψ_cpt.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ Opens.mem_top _⟩
  rw [hinner_eval v w, hinner_eval w v, hcov_apply v w, hcov_apply w v]
  congr 1
  exact hg.integral_inner_lineDeriv_eq w v φ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma abs_integral_mul_le_lintegral {s : Set E} {a d : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha_bd : ∀ x, |a x| ≤ C) (ha_supp : ∀ x ∉ s, a x = 0)
    (hfin : ∫⁻ x in s, ‖d x‖ₑ ∂μ ≠ ⊤) :
    |∫ x, a x * d x ∂μ| ≤ C * (∫⁻ x in s, ‖d x‖ₑ ∂μ).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [ha_supp x hx, zero_mul]]
  have hmul : ∫⁻ x in s, ENNReal.ofReal C * ‖d x‖ₑ ∂μ = ENNReal.ofReal C * ∫⁻ x in s, ‖d x‖ₑ ∂μ :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h1 : |∫ x in s, a x * d x ∂μ| ≤ (∫⁻ x in s, ‖a x * d x‖ₑ ∂μ).toReal := by
    rw [← Real.norm_eq_abs]
    simpa only [ofReal_norm] using
      norm_integral_le_lintegral_norm (μ := μ.restrict s) (fun x ↦ a x * d x)
  have h2 : ∫⁻ x in s, ‖a x * d x‖ₑ ∂μ ≤ ∫⁻ x in s, ENNReal.ofReal C * ‖d x‖ₑ ∂μ :=
    lintegral_mono fun x ↦ by
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (ha_bd x)) bot_le
  calc
    |∫ x in s, a x * d x ∂μ| ≤ (∫⁻ x in s, ‖a x * d x‖ₑ ∂μ).toReal := h1
    _ ≤ (∫⁻ x in s, ENNReal.ofReal C * ‖d x‖ₑ ∂μ).toReal :=
        ENNReal.toReal_mono (hmul ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h2
    _ = C * (∫⁻ x in s, ‖d x‖ₑ ∂μ).toReal := by
        rw [hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma lintegral_inner_le_norm (s : Set E) (f : E → E) (v : E) :
    ∫⁻ x in s, ‖⟪f x, v⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal ‖v‖ * ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm] using abs_real_inner_le_norm (f x) v)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma tendsto_integral_mul_of_lintegral {s : Set E} {a d : E → ℝ} {d_k : ℕ → E → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (ha_bd : ∀ x, |a x| ≤ C) (ha_supp : ∀ x ∉ s, a x = 0)
    (hint : Integrable (fun x ↦ a x * d x) μ) (hint_k : ∀ k, Integrable (fun x ↦ a x * d_k k x) μ)
    (hfin : ∀ k, ∫⁻ x in s, ‖d_k k x - d x‖ₑ ∂μ ≠ ⊤)
    (htend : Tendsto (fun k ↦ ∫⁻ x in s, ‖d_k k x - d x‖ₑ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, a x * d_k k x ∂μ) atTop (𝓝 (∫ x, a x * d x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun k ↦ C * (∫⁻ x in s, ‖d_k k x - d x‖ₑ ∂μ).toReal) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
  rw [Real.norm_eq_abs, ← integral_sub (hint_k k) hint,
    show (fun x ↦ a x * d_k k x - a x * d x) = fun x ↦ a x * (d_k k x - d x) from
      funext fun _ ↦ (mul_sub _ _ _).symm]
  exact abs_integral_mul_le_lintegral hC ha_bd ha_supp (hfin k)

private lemma mollify_ball_cauchySeq {g : E → E} (hg_loc : LocallyIntegrable g μ)
    {g_k : ℕ → E → E} (hg_cd : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (g_k k))
    {v_k : ℕ → E → ℝ} (hv_k : ∀ k x, HasFDerivAt (v_k k) (innerSL ℝ (g_k k x)) x)
    (hvk_cd : ∀ k, ContDiff ℝ 1 (v_k k))
    (hgk_tendsto : ∀ m : ℕ,
      Tendsto (fun k ↦ ∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k k x - g x‖ₑ ∂μ) atTop (𝓝 0))
    {u_k : ℕ → E → ℝ}
    (hu_eq : ∀ k x, u_k k x = v_k k x - ⨍ y in ball (0 : E) 1, v_k k y ∂μ)
    (huk_mem : ∀ m k : ℕ, MemLp (u_k k) 1 (μ.restrict (ball (0 : E) (m + 1)))) (m : ℕ) :
    CauchySeq (fun k ↦ (huk_mem m k).toLp (u_k k)) := by
  let B_m : Set E := ball (0 : E) (m + 1)
  let C_m : ℝ := μ.real (ball 0 1) * diam B_m ^ (finrank ℝ E + 1) / μ.real (ball 0 1)
  have hC_m : 0 ≤ C_m := by positivity
  have hbound (j k : ℕ) :
      dist ((huk_mem m j).toLp (u_k j)) ((huk_mem m k).toLp (u_k k)) ≤
        C_m * ((∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k j x - g x‖ₑ ∂μ).toReal +
          (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k k x - g x‖ₑ ∂μ).toReal) := by
    have hint_int (i : ℕ) : IntegrableOn (v_k i) (ball (0 : E) 1) μ :=
      ((hvk_cd i).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hdiff_fun : (fun x ↦ u_k j x - u_k k x) =
        fun x ↦ (v_k j x - v_k k x) - ⨍ y in ball (0 : E) 1, (v_k j y - v_k k y) ∂μ := by
      ext x; rw [hu_eq, hu_eq, show (fun y ↦ v_k j y - v_k k y) = v_k j - v_k k from rfl,
        setAverage_sub (hint_int j) (hint_int k)]; ring
    have hpw := TauCeti.eLpNorm_sub_setAverage_le_of_convex (μ := μ)
      (convex_ball (0 : E) (m + 1)) isBounded_ball ((hvk_cd j).sub (hvk_cd k)).contDiffOn
      (ball_subset_ball (by linarith : (1 : ℝ) ≤ m + 1))
      (isOpen_ball.measure_ne_zero μ ⟨0, mem_ball_self one_pos⟩)
      (p := 1) le_rfl (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    have hfd_diff : fderiv ℝ (fun x ↦ v_k j x - v_k k x) =
        fun x ↦ innerSL ℝ (g_k j x - g_k k x) := by
      ext1 x; change fderiv ℝ (v_k j - v_k k) x = _
      rw [((hv_k j x).sub (hv_k k x)).fderiv]; ext w; simp [map_sub]
    have hnorm_fd : eLpNorm (fderiv ℝ (fun x ↦ v_k j x - v_k k x)) 1 (μ.restrict B_m) =
        ∫⁻ x in B_m, ‖g_k j x - g_k k x‖ₑ ∂μ := by
      have hmeas : AEStronglyMeasurable
          (fderiv ℝ (fun x ↦ v_k j x - v_k k x)) (μ.restrict B_m) := by
        rw [hfd_diff]
        exact ((InnerProductSpace.toDual ℝ E).continuous.comp
          ((hg_cd j).continuous.sub (hg_cd k).continuous)).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas, hfd_diff]
      refine lintegral_congr fun x ↦ ?_
      dsimp only; rw [← ofReal_norm, ← ofReal_norm]
      exact congrArg ENNReal.ofReal
        (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E) (g_k j x - g_k k x))
    have hdist_eq : dist ((huk_mem m j).toLp (u_k j)) ((huk_mem m k).toLp (u_k k)) =
        (eLpNorm (fun x ↦ u_k j x - u_k k x) 1 (μ.restrict B_m)).toReal := by
      rw [Lp.dist_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [(huk_mem m j).coeFn_toLp, (huk_mem m k).coeFn_toLp] with x hx1 hx2
      change (huk_mem m j).toLp (u_k j) x - (huk_mem m k).toLp (u_k k) x = u_k j x - u_k k x
      rw [hx1, hx2]
    have hlint_tri : ∫⁻ x in B_m, ‖g_k j x - g_k k x‖ₑ ∂μ ≤
        (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k j x - g x‖ₑ ∂μ) +
          (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k k x - g x‖ₑ ∂μ) :=
      calc
        ∫⁻ x in B_m, ‖g_k j x - g_k k x‖ₑ ∂μ
            ≤ ∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k j x - g_k k x‖ₑ ∂μ :=
              lintegral_mono_set ball_subset_closedBall
        _ ≤ ∫⁻ x in closedBall (0 : E) (m + 1), (‖g_k j x - g x‖ₑ + ‖g_k k x - g x‖ₑ) ∂μ :=
              lintegral_mono fun x ↦ by
                rw [← sub_sub_sub_cancel_right (g_k j x) (g_k k x) (g x)]; exact eNorm_sub_le
        _ = (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k j x - g x‖ₑ ∂μ) +
              (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k k x - g x‖ₑ ∂μ) :=
              lintegral_add_left' ((((hg_cd j).continuous.aestronglyMeasurable.sub
                hg_loc.aestronglyMeasurable).mono_measure Measure.restrict_le_self).eNorm) _
    have hfin (i : ℕ) : ∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k i x - g x‖ₑ ∂μ ≠ ⊤ :=
      ((((hg_cd i).continuous.locallyIntegrable).sub hg_loc).integrableOn_isCompact
        (isCompact_closedBall 0 (m + 1))).2.ne
    have hfin_sum := ENNReal.add_ne_top.2 ⟨hfin j, hfin k⟩
    rw [hdist_eq, hdiff_fun]
    calc
      (eLpNorm (fun x ↦ (v_k j x - v_k k x) - ⨍ y in ball (0 : E) 1, (v_k j y - v_k k y) ∂μ) 1
          (μ.restrict B_m)).toReal
          ≤ (ENNReal.ofReal C_m *
              eLpNorm (fderiv ℝ (fun x ↦ v_k j x - v_k k x)) 1 (μ.restrict B_m)).toReal :=
            ENNReal.toReal_mono (hnorm_fd.symm ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ne_top_of_le_ne_top hfin_sum hlint_tri)) hpw
      _ = C_m * (∫⁻ x in B_m, ‖g_k j x - g_k k x‖ₑ ∂μ).toReal := by
            rw [hnorm_fd, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_m]
      _ ≤ C_m * ((∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k j x - g x‖ₑ ∂μ).toReal +
            (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k k x - g x‖ₑ ∂μ).toReal) := by
            gcongr; rw [← ENNReal.toReal_add (hfin j) (hfin k)]
            exact ENNReal.toReal_mono hfin_sum hlint_tri
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htoReal : Tendsto
      (fun k ↦ (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k k x - g x‖ₑ ∂μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp (hgk_tendsto m)
  rw [Metric.tendsto_atTop] at htoReal
  let δ : ℝ := ε / (2 * (C_m + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := htoReal δ hδ
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hlt (i : ℕ) (hi : N ≤ i) :
      (∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k i x - g x‖ₑ ∂μ).toReal < δ := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN i hi
  exact (hbound j k).trans_lt <| (by nlinarith [hlt j hj, hlt k hk, hC_m, hδ] :
    C_m * (_ + _) < (C_m + 1) * (δ + δ)).trans_eq (by dsimp only [δ]; field_simp; ring)

/-- **Distributional Poincaré lemma on `E`**: every locally integrable, distributionally curl-free
vector field `g` on `E` is the global weak gradient of a locally integrable scalar function `u`. -/
theorem exists_hasWeakFDerivOn_of_isDistributionalCurlFree {g : E → E}
    (hg : IsDistributionalCurlFree μ g) :
    ∃ u : E → ℝ, LocallyIntegrable u μ ∧ HasWeakFDerivOn μ ⊤ u fun x ↦ innerSL ℝ (g x) := by
  have : μ.IsNegInvariant := isNegInvariant_of_isAddHaarMeasure μ
  have hg_loc : LocallyIntegrable g μ := hg.locallyIntegrable
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
  let g_k : ℕ → E → E := fun k ↦ ((ρ k).normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hgk_cd : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (g_k k) := fun k ↦
    ((ρ k).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed (n := ⊤)) hg_loc
  have hprim : ∀ k, ∃ v : E → ℝ, ∀ x, HasFDerivAt v (innerSL ℝ (g_k k x)) x := fun k ↦ by
    obtain ⟨v, hv⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
      (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).differentiable.comp
        ((hgk_cd k).differentiable (by simp))).differentiableOn)
      fun x _ v w ↦ isSymm_fderiv_inner_mollify ((ρ k).normed μ) ((ρ k).contDiff_normed (n := ⊤))
        ((ρ k).hasCompactSupport_normed (μ := μ)) hg x v w
    exact ⟨v, fun x ↦ hv x trivial⟩
  choose v_k hv_k using hprim
  let u_k : ℕ → E → ℝ := fun k x ↦ v_k k x - ⨍ y in ball (0 : E) 1, v_k k y ∂μ
  have huk_fderiv : ∀ k x, HasFDerivAt (u_k k) (innerSL ℝ (g_k k x)) x := fun k x ↦
    (hv_k k x).sub_const _
  have hvk_cd : ∀ k, ContDiff ℝ 1 (v_k k) := fun k ↦ by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hv_k k x).differentiableAt, ?_⟩
    rw [show fderiv ℝ (v_k k) = fun x ↦ innerSL ℝ (g_k k x) from
      funext fun x ↦ (hv_k k x).fderiv]
    exact (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp (hgk_cd k).continuous
  have huk_cd : ∀ k, ContDiff ℝ 1 (u_k k) := fun k ↦ (hvk_cd k).sub contDiff_const
  have huk_mem (m k : ℕ) : MemLp (u_k k) 1 (μ.restrict (ball (0 : E) (m + 1))) :=
    (huk_cd k).continuous.continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedBall 0 (m + 1)) isOpen_ball.measurableSet ball_subset_closedBall _
  have hgk_tendsto (m : ℕ) :
      Tendsto (fun k ↦ ∫⁻ x in closedBall (0 : E) (m + 1), ‖g_k k x - g x‖ₑ ∂μ) atTop (𝓝 0) :=
    TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub (E := E) (F := E)
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hg_loc (isCompact_closedBall 0 (m + 1))
  have hlim_ex : ∀ m : ℕ, ∃ F_m : Lp ℝ 1 (μ.restrict (ball (0 : E) (m + 1))),
      Tendsto (fun k ↦ (huk_mem m k).toLp (u_k k)) atTop (𝓝 F_m) := fun m ↦
    cauchySeq_tendsto_of_complete
      (mollify_ball_cauchySeq hg_loc hgk_cd hv_k hvk_cd hgk_tendsto (fun _ _ ↦ rfl) huk_mem m)
  choose F hF using hlim_ex
  have hF_tendsto (m : ℕ) :
      Tendsto (fun k ↦ eLpNorm (u_k k - (F m : E → ℝ)) 1 (μ.restrict (ball (0 : E) (m + 1))))
        atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ENNReal.ofReal ‖(huk_mem m k).toLp (u_k k) - F m‖) atTop
        (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa [sub_self, norm_zero] using ((hF m).sub_const (F m)).norm)
    refine hnorm.congr' (Eventually.of_forall fun k ↦ ?_)
    have hmem := (huk_mem m k).sub (Lp.memLp (F m))
    have hcoe : (⇑((huk_mem m k).toLp (u_k k) - F m) : E → ℝ) =ᵐ[μ.restrict (ball (0 : E) (m + 1))]
        u_k k - (F m : E → ℝ) := by
      filter_upwards [Lp.coeFn_sub ((huk_mem m k).toLp (u_k k)) (F m),
        (huk_mem m k).coeFn_toLp] with x hsub hx
      rw [hsub]; simp only [Pi.sub_apply] at hx ⊢; rw [hx]
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  have hF_compat : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      ∀ᵐ x ∂μ.restrict (ball (0 : E) (m₁ + 1)), (F m₁ : E → ℝ) x = (F m₂ : E → ℝ) x := by
    intro m₁ m₂ hm
    have hsub : ball (0 : E) (m₁ + 1) ⊆ ball (0 : E) (m₂ + 1) :=
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hle : eLpNorm ((F m₁ : E → ℝ) - (F m₂ : E → ℝ)) 1
        (μ.restrict (ball (0 : E) (m₁ + 1))) ≤ 0 := by
      refine ge_of_tendsto (by simpa using (hF_tendsto m₁).add (hF_tendsto m₂))
        (Eventually.of_forall fun k ↦ ?_)
      have htri : (F m₁ : E → ℝ) - (F m₂ : E → ℝ) =
          (u_k k - (F m₂ : E → ℝ)) - (u_k k - (F m₁ : E → ℝ)) := by
        ext x; simp only [Pi.sub_apply]; ring
      calc
        eLpNorm ((F m₁ : E → ℝ) - (F m₂ : E → ℝ)) 1 (μ.restrict (ball (0 : E) (m₁ + 1)))
            ≤ eLpNorm (u_k k - (F m₂ : E → ℝ)) 1 (μ.restrict (ball (0 : E) (m₁ + 1))) +
                eLpNorm (u_k k - (F m₁ : E → ℝ)) 1 (μ.restrict (ball (0 : E) (m₁ + 1))) := by
                  rw [htri]; exact eLpNorm_sub_le le_rfl
        _ ≤ _ := by rw [add_comm]; gcongr
    filter_upwards [(eLpNorm_eq_zero_iff (p := 1) one_ne_zero).1 (le_antisymm hle bot_le)]
      with x hx using sub_eq_zero.1 hx
  let u : E → ℝ := fun x ↦ (F (Nat.floor ‖x‖) : E → ℝ) x
  have hu_ae (M : ℕ) : ∀ᵐ x ∂μ.restrict (ball (0 : E) (M + 1)), u x = (F M : E → ℝ) x := by
    have hall : ∀ᵐ x ∂μ, ∀ m : Fin (M + 1),
        x ∈ ball (0 : E) ((m : ℕ) + 1) → (F m : E → ℝ) x = (F M : E → ℝ) x :=
      ae_all_iff.2 fun m ↦
        (ae_restrict_iff' isOpen_ball.measurableSet).1 (hF_compat (Nat.le_of_lt_succ m.isLt))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, ae_restrict_of_ae hall]
      with x hxM hxall
    exact hxall ⟨Nat.floor ‖x‖, by rw [Nat.floor_lt (norm_nonneg x)]; simpa using hxM⟩
      (by simpa using Nat.lt_floor_add_one ‖x‖)
  have hu_loc : LocallyIntegrable u μ := fun x₀ ↦ by
    let M := Nat.floor ‖x₀‖
    have hx₀ : x₀ ∈ ball (0 : E) (M + 1) := by simpa [M] using Nat.lt_floor_add_one ‖x₀‖
    have hint_FM : IntegrableOn (F M : E → ℝ) (ball (0 : E) (M + 1)) μ := by
      simpa only [IntegrableOn, ← memLp_one_iff_integrable] using Lp.memLp (F M)
    exact ⟨ball 0 (M + 1), isOpen_ball.mem_nhds hx₀,
      hint_FM.congr_fun_ae ((hu_ae M).mono fun _ h ↦ h.symm)⟩
  refine ⟨u, hu_loc, ?_⟩
  rw [hasWeakFDerivOn_iff]
  intro v
  change HasWeakLineDerivOn μ ⊤ u (fun x ↦ ⟪g x, v⟫_ℝ) v
  rw [hasWeakLineDerivOn_iff (hu_loc.locallyIntegrableOn _)
    ((hg_loc.inner_const v).locallyIntegrableOn _)]
  intro φ hφ hφ_cpt _
  obtain ⟨R₀, hR₀⟩ := hφ_cpt.isCompact.isBounded.subset_ball 0
  obtain ⟨M, _⟩ := exists_nat_gt (max R₀ 0)
  have hsupp : tsupport φ ⊆ ball (0 : E) (M + 1) :=
    hR₀.trans (ball_subset_ball (by linarith [le_max_left R₀ 0]))
  let φ' : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hφ_cpt, fun _ _ ↦ Opens.mem_top _⟩
  have hφ'_coe : (φ' : E → ℝ) = φ := rfl
  have hibp (k : ℕ) : ∫ x, lineDeriv ℝ φ x v * u_k k x ∂μ = -∫ x, φ x * ⟪g_k k x, v⟫_ℝ ∂μ := by
    have hweak : HasWeakFDerivOn μ ⊤ (u_k k) fun x ↦ innerSL ℝ (g_k k x) :=
      (funext fun x ↦ (huk_fderiv k x).fderiv : fderiv ℝ (u_k k) = _) ▸
        TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := μ) (Ω := (⊤ : Opens E))
          (((huk_cd k).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          (fun x _ ↦ (huk_fderiv k x).differentiableAt)
    simpa [hφ'_coe, innerSL_apply_apply, real_inner_comm, smul_eq_mul] using
      (hweak.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul φ'
  obtain ⟨C₁, hC₁⟩ := hφ_cpt.isCompact.exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  have hld_bound (x : E) : |lineDeriv ℝ φ x v| ≤ max C₁ 0 * ‖v‖ ∧
      (x ∉ ball (0 : E) (M + 1) → lineDeriv ℝ φ x v = 0) := by
    have hfd := ((hφ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).lineDeriv
    constructor
    · rw [hfd, (Real.norm_eq_abs _).symm]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      by_cases hxts : x ∈ tsupport φ
      · exact (hC₁ x hxts).trans (le_max_left C₁ 0)
      · rw [fderiv_of_notMem_tsupport ℝ hxts, norm_zero]; exact le_max_right _ _
    · intro hx; rw [hfd, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsupp h), zero_apply]
  obtain ⟨C_φ, hC_φ⟩ := hφ_cpt.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hφ_bound (x : E) : |φ x| ≤ max C_φ 0 ∧ (x ∉ closedBall (0 : E) (M + 1) → φ x = 0) :=
    ⟨by by_cases hxts : x ∈ tsupport φ
        · exact (hC_φ x hxts).trans (le_max_left C_φ 0)
        · rw [image_eq_zero_of_notMem_tsupport hxts, abs_zero]; exact le_max_right _ _,
     fun hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (ball_subset_closedBall (hsupp h))⟩
  have hint_ld {f : E → ℝ} (hf : LocallyIntegrable f μ) :
      Integrable (fun x ↦ lineDeriv ℝ φ x v * f x) μ := by
    simpa [hφ'_coe, smul_eq_mul] using
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        (hf.locallyIntegrableOn (⊤ : Opens E)) φ' v
  have hlp_eq (k : ℕ) : ∫⁻ x in ball (0 : E) (M + 1), ‖u_k k x - u x‖ₑ ∂μ =
      eLpNorm (u_k k - (F M : E → ℝ)) 1 (μ.restrict (ball (0 : E) (M + 1))) := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((huk_mem M k).sub (Lp.memLp (F M))).aestronglyMeasurable]
    exact lintegral_congr_ae ((hu_ae M).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
  have htend_L : Tendsto (fun k ↦ ∫ x, lineDeriv ℝ φ x v * u_k k x ∂μ) atTop
      (𝓝 (∫ x, lineDeriv ℝ φ x v * u x ∂μ)) :=
    tendsto_integral_mul_of_lintegral (by positivity) (fun x ↦ (hld_bound x).1)
      (fun x ↦ (hld_bound x).2) (hint_ld hu_loc)
      (fun k ↦ hint_ld ((huk_cd k).continuous.locallyIntegrable (μ := μ)))
      (fun k ↦ (hlp_eq k).symm ▸ ((huk_mem M k).sub (Lp.memLp (F M))).eLpNorm_ne_top)
      ((hF_tendsto M).congr fun k ↦ (hlp_eq k).symm)
  have hint_in {f : E → E} (hf : LocallyIntegrable f μ) :
      Integrable (fun x ↦ φ x * ⟪f x, v⟫_ℝ) μ := by
    have h := φ'.integrable_smul (((hf.inner_const v).congr
      (ae_of_all _ fun _ ↦ real_inner_comm _ _)).locallyIntegrableOn _)
    simpa [hφ'_coe, smul_eq_mul, real_inner_comm] using h
  have hle_gk (k : ℕ) : ∫⁻ x in closedBall (0 : E) (M + 1),
      ‖⟪g_k k x, v⟫_ℝ - ⟪g x, v⟫_ℝ‖ₑ ∂μ ≤
        ENNReal.ofReal ‖v‖ * ∫⁻ x in closedBall (0 : E) (M + 1), ‖g_k k x - g x‖ₑ ∂μ := by
    simpa only [inner_sub_left] using
      lintegral_inner_le_norm (μ := μ) (closedBall 0 (M + 1)) (fun x ↦ g_k k x - g x) v
  have hmul_tend : Tendsto (fun k ↦ ENNReal.ofReal ‖v‖ *
      ∫⁻ x in closedBall (0 : E) (M + 1), ‖g_k k x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hgk_tendsto M)
      (Or.inr ENNReal.ofReal_ne_top)
  have htend_R : Tendsto (fun k ↦ -∫ x, φ x * ⟪g_k k x, v⟫_ℝ ∂μ) atTop
      (𝓝 (-∫ x, φ x * ⟪g x, v⟫_ℝ ∂μ)) :=
    (tendsto_integral_mul_of_lintegral (le_max_right _ _) (fun x ↦ (hφ_bound x).1)
      (fun x ↦ (hφ_bound x).2) (hint_in hg_loc)
      (fun k ↦ hint_in ((hgk_cd k).continuous.locallyIntegrable (μ := μ)))
      (fun k ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((((hgk_cd k).continuous.locallyIntegrable).sub hg_loc).integrableOn_isCompact
          (isCompact_closedBall 0 (M + 1))).2.ne) (hle_gk k))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_tend
        (fun _ ↦ bot_le) hle_gk)).neg
  rw [show (fun k ↦ ∫ x, lineDeriv ℝ φ x v * u_k k x ∂μ) =
    fun k ↦ -∫ x, φ x * ⟪g_k k x, v⟫_ℝ ∂μ from funext hibp] at htend_L
  simpa only [smul_eq_mul] using tendsto_nhds_unique htend_L htend_R

end DistributionalPoincare

/-! ### 4. Density of test-function gradients and `d1p0Submodule` equivalence -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma tendsto_eLpNorm_indicator_tail {G : Type*} [NormedAddCommGroup G]
    {p : ℝ≥0∞} (hp' : p ≠ ⊤) {f : E → G} (hf : MemLp f p μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm ({x : E | (n : ℝ) + 1 ≤ ‖x‖}.indicator f) p μ) atTop (𝓝 0) := by
  simpa [sub_zero] using TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (l := atTop) (C := 1)
    hp' (f := fun n : ℕ ↦ {x : E | (n : ℝ) + 1 ≤ ‖x‖}.indicator f) (g := 0)
    (Eventually.of_forall fun n ↦ hf.aestronglyMeasurable.indicator
      (isClosed_le continuous_const continuous_norm).measurableSet) hf
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦ by
      simpa using eNorm_indicator_le_eNorm_self f x)
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)).mono fun n hn ↦ by
        have hnot : x ∉ {x : E | (n : ℝ) + 1 ≤ ‖x‖} := fun h ↦ by
          simp only [Set.mem_ofPred_eq] at h; linarith
        simp [Set.indicator_of_notMem hnot])

private lemma exists_eLpNorm_gradient_sub_lt (hdim : 2 ≤ finrank ℝ E) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp' : p ≠ ⊤) {u : E → ℝ} {g : E → E}
    (hu : HasWeakFDerivOn μ ⊤ u fun x ↦ innerSL ℝ (g x)) (hg : MemLp g p μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens E), ℝ), eLpNorm (fun x ↦ ∇ (φ : E → ℝ) x - g x) p μ < ENNReal.ofReal ε := by
  have : μ.IsNegInvariant := isNegInvariant_of_isAddHaarMeasure μ
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hu_loc : LocallyIntegrable u μ := by
    have h := hu.locallyIntegrableOn; rwa [Opens.coe_top, locallyIntegrableOn_univ] at h
  have hg_loc : LocallyIntegrable g μ := by
    have h := hu.locallyIntegrableOn_gradient; rwa [Opens.coe_top, locallyIntegrableOn_univ] at h
  have hU_loc : LocallyIntegrable (fun x ↦ innerSL ℝ (g x)) μ := by
    have h := hu.locallyIntegrableOn_deriv; rwa [Opens.coe_top, locallyIntegrableOn_univ] at h
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
  let g_k : ℕ → E → E := fun k ↦ ((ρ k).normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hgk_tendsto := TauCeti.tendsto_eLpNorm_normed_convolution_sub (E := E) (F := E) hp'
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hg
  have hε3 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨k, hk⟩ := (hgk_tendsto.eventually (gt_mem_nhds hε3)).exists
  let ρk : ContDiffBump (0 : E) := ρ k
  let v : E → ℝ := (ρk.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have hv_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) v :=
    (ρk.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρk.contDiff_normed (n := ⊤)) hu_loc
  have hv_grad : ∇ v = g_k k := by
    funext x
    have hfd := hu.fderiv_convolution_right hu_loc hU_loc (ρk.normed μ)
      (ρk.contDiff_normed (n := ⊤)) (ρk.hasCompactSupport_normed (μ := μ)) x
      (fun _ _ ↦ Opens.mem_top _)
    have hU_int : Integrable (fun t ↦ (ρk.normed μ) t • g (x - t)) μ :=
      ((ρk.hasCompactSupport_normed (μ := μ)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ρk.continuous_normed hg_loc x).integrable
    have hfd_inner : fderiv ℝ v x = innerSL ℝ (g_k k x) := by
      ext w
      have hflip : v = u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] (ρk.normed μ) :=
        (MeasureTheory.convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)).symm
      rw [hflip, hfd, MeasureTheory.convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)]
      have hint_clm : Integrable (fun t ↦
          ContinuousLinearMap.lsmul ℝ ℝ (ρk.normed μ t) (innerSL ℝ (g (x - t)))) μ :=
        ((ρk.hasCompactSupport_normed (μ := μ)).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) ρk.continuous_normed hU_loc x).integrable
      change (∫ t, ContinuousLinearMap.lsmul ℝ ℝ (ρk.normed μ t)
        (innerSL ℝ (g (x - t))) ∂μ) w = ⟪g_k k x, w⟫_ℝ
      rw [ContinuousLinearMap.integral_apply hint_clm w]
      simp only [ContinuousLinearMap.lsmul_apply, smul_apply, innerSL_apply_apply]
      conv_rhs =>
        rw [real_inner_comm, show g_k k x = ∫ t, ρk.normed μ t • g (x - t) ∂μ from rfl,
          ← integral_inner hU_int w]
      simp_rw [smul_eq_mul, real_inner_smul_right, real_inner_comm w]
    simp only [gradient, hfd_inner]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.2 rfl
  have hgk_mem : MemLp (g_k k) p μ := (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp1)).2 <|
    (TauCeti.eLpNorm_normed_convolution_le (E := E) (F := E) hp' ρk hg).trans_lt hg.eLpNorm_lt_top
  obtain ⟨S₀, _, _, _, C_pw, _, hpw⟩ :=
    eLpNorm_sub_setAverage_le_of_annulus (μ := μ) (F := ℝ) hdim
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5 / 4)
      (by norm_num : (5 / 4 : ℝ) ≤ 7 / 4) (by norm_num : (7 / 4 : ℝ) < 2) hp1 hp'
  obtain ⟨c_cut, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  obtain ⟨χ₁, hχ₁_cd, hχ₁_range, hχ₁_one, hχ₁_supp, hχ₁_grad, _⟩ :=
    hcut (0 : E) (by norm_num : (0 : ℝ) ≤ 5 / 4) (by norm_num : (5 / 4 : ℝ) < 3 / 2)
  let M_χ : ℝ := c_cut / (3 / 2 - 5 / 4)
  have hM_χ : 0 ≤ M_χ := by dsimp [M_χ]; positivity
  let K₁ : Set E := {x : E | 5 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 4}
  let U₁ : Set E := {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2}
  let φ_n : ℕ → E → ℝ := fun n x ↦
    χ₁ (((n : ℝ) + 1)⁻¹ • x) * (v x - ⨍ y in (((n : ℝ) + 1) • ·) '' S₀, v y ∂μ)
  have hφ_cd (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (φ_n n) :=
    (hχ₁_cd.comp (contDiff_const.smul contDiff_id)).mul (hv_cd.sub contDiff_const)
  have hφ_cpt (n : ℕ) : HasCompactSupport (φ_n n) := by
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    refine HasCompactSupport.mul_right (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (R * (3 / 2))) fun x hx ↦ ?_)
    have hbd := hχ₁_supp (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)] at hbd
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = R * (R⁻¹ * ‖x‖) := by field_simp
      _ ≤ R * (3 / 2) := by gcongr
  have hgrad_n (n : ℕ) (x : E) :
      ∇ (φ_n n) x - ∇ v x = (χ₁ (((n : ℝ) + 1)⁻¹ • x) - 1) • ∇ v x +
        (v x - ⨍ y in (((n : ℝ) + 1) • ·) '' S₀, v y ∂μ) •
          (((n : ℝ) + 1)⁻¹ • ∇ χ₁ (((n : ℝ) + 1)⁻¹ • x)) := by
    let R : ℝ := (n : ℝ) + 1
    let c_R : ℝ := ⨍ y in (R • ·) '' S₀, v y ∂μ
    have hdχ₁ : HasFDerivAt χ₁ (innerSL ℝ (∇ χ₁ (R⁻¹ • x))) (R⁻¹ • x) :=
      (((hχ₁_cd.differentiable (by simp)) (R⁻¹ • x)).hasFDerivAt).congr_fderiv
        toDual_gradient.symm
    have hdχR : HasFDerivAt (fun y ↦ χ₁ (R⁻¹ • y)) (innerSL ℝ (R⁻¹ • ∇ χ₁ (R⁻¹ • x))) x := by
      refine (hdχ₁.comp x ((hasFDerivAt_id x).const_smul R⁻¹)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [innerSL_apply_apply]
    have hdv : HasFDerivAt (fun y ↦ v y - c_R) (innerSL ℝ (∇ v x)) x :=
      (((hv_cd.differentiable (by simp) x).hasFDerivAt).sub_const c_R).congr_fderiv
        toDual_gradient.symm
    have hgrad_φ : ∇ (φ_n n) x =
        χ₁ (R⁻¹ • x) • ∇ v x + (v x - c_R) • (R⁻¹ • ∇ χ₁ (R⁻¹ • x)) := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient]
      refine (hdχR.mul hdv).fderiv.trans ?_
      ext w; simp [innerSL_apply_apply, smul_eq_mul]
    rw [hgrad_φ]; module
  have hgrad_χ_zero (n : ℕ) (x : E) (hx : x ∉ (((n : ℝ) + 1) • ·) '' K₁) :
      ∇ χ₁ (((n : ℝ) + 1)⁻¹ • x) = 0 := by
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hxK : R⁻¹ • x ∉ K₁ := fun h ↦ hx ⟨R⁻¹ • x, h, by simp [R, hR.ne']⟩
    simp only [K₁, Set.mem_ofPred_eq, not_and_or, not_le] at hxK
    rcases hxK with hlt | hgt
    · have hconst : EqOn χ₁ (fun _ ↦ 1) (ball (R⁻¹ • x) (5 / 4 - ‖R⁻¹ • x‖)) := fun y hy ↦ by
        apply hχ₁_one; rw [mem_closedBall_zero_iff]
        have hy' : ‖y - R⁻¹ • x‖ < 5 / 4 - ‖R⁻¹ • x‖ := by simpa [dist_eq_norm] using hy
        linarith [show ‖y‖ ≤ ‖R⁻¹ • x‖ + ‖y - R⁻¹ • x‖ by
          simpa using norm_add_le (R⁻¹ • x) (y - R⁻¹ • x)]
      have hfd : fderiv ℝ χ₁ (R⁻¹ • x) = 0 := by
        rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.2 hlt)))
          hconst).fderiv_eq]; simp
      dsimp only [R] at hfd; simp [gradient, hfd]
    · have hfd : fderiv ℝ χ₁ (R⁻¹ • x) = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ by
        have := hχ₁_supp h; rw [mem_closedBall_zero_iff] at this; linarith
      dsimp only [R] at hfd; simp [gradient, hfd]
  have hgrad_mem : MemLp (∇ v) p μ := hv_grad ▸ hgk_mem
  have hfd_mem : MemLp (fderiv ℝ v) p μ :=
    hgrad_mem.of_le (hv_cd.continuous_fderiv (by simp)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [show fderiv ℝ v x = InnerProductSpace.toDual ℝ E (∇ v x) from toDual_gradient.symm,
          LinearIsometryEquiv.norm_map])
  have h1_ev : ∀ᶠ n : ℕ in atTop,
      eLpNorm ({x : E | (n : ℝ) + 1 ≤ ‖x‖}.indicator (∇ v)) p μ < ENNReal.ofReal (ε / 3) :=
    (tendsto_eLpNorm_indicator_tail (μ := μ) hp' hgrad_mem).eventually (gt_mem_nhds hε3)
  have h2_ev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (M_χ * C_pw) *
        eLpNorm ({x : E | (n : ℝ) + 1 ≤ ‖x‖}.indicator (fderiv ℝ v)) p μ <
          ENNReal.ofReal (ε / 3) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M_χ * C_pw))
      (tendsto_eLpNorm_indicator_tail (μ := μ) hp' hfd_mem) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds hε3)
  obtain ⟨n, hn1, hn2⟩ := (h1_ev.and h2_ev).exists
  let Φ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ_n n, hφ_cd n, hφ_cpt n, fun _ _ ↦ Opens.mem_top _⟩
  refine ⟨Φ, ?_⟩
  let R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by positivity
  have hgrad_v_cont : Continuous (∇ v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv_cd.continuous_fderiv (by simp))
  have hterm1 : eLpNorm (fun x ↦ (χ₁ (R⁻¹ • x) - 1) • ∇ v x) p μ ≤
      eLpNorm ({x : E | R ≤ ‖x‖}.indicator (∇ v)) p μ := by
    refine eLpNorm_mono_eNorm
      (((hχ₁_cd.continuous.comp (continuous_const_smul R⁻¹)).sub
        continuous_const).smul hgrad_v_cont).aestronglyMeasurable fun x ↦ ?_
    by_cases hxR : R ≤ ‖x‖
    · rw [Set.indicator_of_mem hxR, eNorm_smul, Real.eNorm_eq_ofReal_abs]
      have hrange := hχ₁_range ⟨R⁻¹ • x, rfl⟩
      exact mul_le_of_le_one_left bot_le <| ENNReal.ofReal_le_one.2
        (abs_sub_le_iff.2 ⟨by linarith [hrange.2], by linarith [hrange.1]⟩)
    · have hlt : ‖R⁻¹ • x‖ ≤ 5 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
        linarith [show R⁻¹ * ‖x‖ < 1 by rw [inv_mul_lt_iff₀ hR]; linarith [lt_of_not_ge hxR]]
      simp [hχ₁_one (mem_closedBall_zero_iff.2 hlt)]
  have hterm2 : eLpNorm (fun x ↦ (v x - ⨍ y in (R • ·) '' S₀, v y ∂μ) •
      (R⁻¹ • ∇ χ₁ (R⁻¹ • x))) p μ ≤
      ENNReal.ofReal (M_χ * C_pw) * eLpNorm ({x : E | R ≤ ‖x‖}.indicator (fderiv ℝ v)) p μ := by
    let KR : Set E := (R • ·) '' K₁
    let UR : Set E := (R • ·) '' U₁
    have hKR_meas : MeasurableSet KR :=
      (Homeomorph.smul (Units.mk0 R hR.ne')).measurableEmbedding.measurableSet_image.2
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)).measurableSet
    have hUR_sub : UR ⊆ {x : E | R ≤ ‖x‖} := by
      rintro y ⟨x, hx, rfl⟩
      rw [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * ‖x‖ := by gcongr; exact hx.1.le
    have hgrad_χ_cont : Continuous (∇ χ₁) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ₁_cd.continuous_fderiv (by simp))
    have hstep1 : eLpNorm (fun x ↦ (v x - ⨍ y in (R • ·) '' S₀, v y ∂μ) •
          (R⁻¹ • ∇ χ₁ (R⁻¹ • x))) p μ ≤
        ENNReal.ofReal (M_χ * R⁻¹) *
          eLpNorm (fun x ↦ v x - ⨍ y in (R • ·) '' S₀, v y ∂μ) p (μ.restrict KR) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hKR_meas.nullMeasurableSet,
        ← Real.eNorm_of_nonneg (by positivity : 0 ≤ M_χ * R⁻¹), ← eLpNorm_const_smul]
      refine eLpNorm_mono_eNorm
        ((hv_cd.continuous.sub continuous_const).smul
          (continuous_const_smul R⁻¹ |>.comp
            (hgrad_χ_cont.comp (continuous_const_smul R⁻¹)))).aestronglyMeasurable
        fun x ↦ ?_
      by_cases hx : x ∈ KR
      · rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hx, eNorm_smul, eNorm_smul,
          eNorm_mul, Real.eNorm_of_nonneg (inv_pos.2 hR).le,
          Real.eNorm_of_nonneg (by positivity : 0 ≤ M_χ * R⁻¹), ENNReal.ofReal_mul hM_χ]
        calc
          ‖v x - ⨍ y in (R • ·) '' S₀, v y ∂μ‖ₑ * (ENNReal.ofReal R⁻¹ * ‖∇ χ₁ (R⁻¹ • x)‖ₑ)
              ≤ ‖v x - ⨍ y in (R • ·) '' S₀, v y ∂μ‖ₑ *
                  (ENNReal.ofReal R⁻¹ * ENNReal.ofReal M_χ) := by
                gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hχ₁_grad _)
          _ = ENNReal.ofReal M_χ * ENNReal.ofReal R⁻¹ *
                ‖v x - ⨍ y in (R • ·) '' S₀, v y ∂μ‖ₑ := by ring
      · rw [hgrad_χ_zero n x hx, smul_zero, smul_zero, eNorm_zero]; exact bot_le
    calc
      eLpNorm (fun x ↦ (v x - ⨍ y in (R • ·) '' S₀, v y ∂μ) • (R⁻¹ • ∇ χ₁ (R⁻¹ • x))) p μ
          ≤ ENNReal.ofReal (M_χ * R⁻¹) *
              eLpNorm (fun x ↦ v x - ⨍ y in (R • ·) '' S₀, v y ∂μ) p (μ.restrict KR) := hstep1
      _ ≤ ENNReal.ofReal (M_χ * R⁻¹) *
            (ENNReal.ofReal (C_pw * R) * eLpNorm (fderiv ℝ v) p (μ.restrict UR)) := by
              gcongr; exact hpw hR (hv_cd.contDiffOn.of_le (by simp))
      _ = ENNReal.ofReal (M_χ * C_pw) * eLpNorm (fderiv ℝ v) p (μ.restrict UR) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
      _ ≤ ENNReal.ofReal (M_χ * C_pw) *
            eLpNorm ({x : E | R ≤ ‖x‖}.indicator (fderiv ℝ v)) p μ := by
              gcongr
              exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hUR_sub)).trans
                (eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_le continuous_const
                  continuous_norm).measurableSet.nullMeasurableSet).symm.le
  have hfun : (fun x ↦ ∇ (Φ : E → ℝ) x - g x) =
      ((fun x ↦ (χ₁ (R⁻¹ • x) - 1) • ∇ v x) +
        (fun x ↦ (v x - ⨍ y in (R • ·) '' S₀, v y ∂μ) • (R⁻¹ • ∇ χ₁ (R⁻¹ • x)))) +
        (fun x ↦ g_k k x - g x) := by
    ext x; dsimp only [Φ, R, Pi.add_apply]
    calc ∇ (φ_n n) x - g x = (∇ (φ_n n) x - ∇ v x) + (∇ v x - g x) := by module
      _ = _ := by rw [hgrad_n n x, hv_grad]
  calc
    eLpNorm (fun x ↦ ∇ (Φ : E → ℝ) x - g x) p μ
        ≤ (eLpNorm (fun x ↦ (χ₁ (R⁻¹ • x) - 1) • ∇ v x) p μ +
            eLpNorm (fun x ↦ (v x - ⨍ y in (R • ·) '' S₀, v y ∂μ) •
              (R⁻¹ • ∇ χ₁ (R⁻¹ • x))) p μ) + eLpNorm (g_k k - g) p μ := by
              rw [hfun]; exact (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_add_le hp1) le_rfl)
    _ ≤ (eLpNorm ({x : E | R ≤ ‖x‖}.indicator (∇ v)) p μ + ENNReal.ofReal (M_χ * C_pw) *
          eLpNorm ({x : E | R ≤ ‖x‖}.indicator (fderiv ℝ v)) p μ) + eLpNorm (g_k k - g) p μ :=
          add_le_add (add_le_add hterm1 hterm2) le_rfl
    _ < (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) + ENNReal.ofReal (ε / 3) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hn1 hn2) hk
    _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Every `Lᵖ` weak gradient on `E` belongs to `TauCeti.d1p0Submodule μ ⊤ p` when `dim E ≥ 2` and
`1 ≤ p < ∞`. -/
theorem mem_d1p0Submodule_of_hasWeakFDerivOn (hdim : 2 ≤ finrank ℝ E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {G : Lp E p (μ.restrict (⊤ : Opens E))}
    {u : E → ℝ} (hu : HasWeakFDerivOn μ ⊤ u fun x ↦ innerSL ℝ ((G : E → E) x)) :
    G ∈ d1p0Submodule μ ⊤ p := by
  change (G : Lp E p (μ.restrict (⊤ : Opens E))) ∈ (d1p0Submodule μ ⊤ p : Set _)
  rw [coe_d1p0Submodule, Metric.mem_closure_iff]
  intro ε hε
  have hμ : μ.restrict (⊤ : Opens E) = μ := by rw [Opens.coe_top, Measure.restrict_univ]
  have hg_mem : MemLp (G : E → E) p μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp G
  obtain ⟨φ, hφ⟩ := exists_eLpNorm_gradient_sub_lt (μ := μ) hdim Fact.out hp' hu hg_mem hε
  refine ⟨gradientTestFunctionLp (mu := μ) (Omega := (⊤ : Opens E)) p φ,
    Set.mem_range_self φ, ?_⟩
  rw [Lp.dist_def]
  have he_eLp {m₁ m₂ : Measure E} (hm : m₁ = m₂) (f : E → E) :
      eLpNorm f p m₁ = eLpNorm f p m₂ := hm ▸ rfl
  have hae : (fun x ↦ (G : E → E) x -
      (gradientTestFunctionLp (mu := μ) (Omega := (⊤ : Opens E)) p φ : E → E) x)
      =ᵐ[μ.restrict (⊤ : Opens E)] fun x ↦ -(∇ (φ : E → ℝ) x - G x) :=
    (gradientTestFunctionLp_apply_ae (mu := μ) (Omega := (⊤ : Opens E)) p φ).mono
      fun x hx ↦ by dsimp only; rw [hx, neg_sub]
  have hcongr : eLpNorm ((G : E → E) -
      (gradientTestFunctionLp (mu := μ) (Omega := (⊤ : Opens E)) p φ : E → E)) p
      (μ.restrict (⊤ : Opens E)) = eLpNorm (fun x ↦ ∇ (φ : E → ℝ) x - G x) p μ :=
    (eLpNorm_congr_ae hae).trans ((eLpNorm_neg _ _ _).trans (he_eLp hμ _))
  rw [hcongr]
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hφ).trans_eq
    (ENNReal.toReal_ofReal hε.le)

/-- Every field in `TauCeti.d1p0Submodule μ ⊤ p` (`1 ≤ p`) is distributionally curl-free. -/
theorem isDistributionalCurlFree_of_mem_d1p0Submodule {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {G : Lp E p (μ.restrict (⊤ : Opens E))} (hG : G ∈ d1p0Submodule μ ⊤ p) :
    IsDistributionalCurlFree μ (G : E → E) := by
  have hμ : μ.restrict (⊤ : Opens E) = μ := by rw [Opens.coe_top, Measure.restrict_univ]
  have he_eLp {m₁ m₂ : Measure E} (hm : m₁ = m₂) (f : E → E) :
      eLpNorm f p m₁ = eLpNorm f p m₂ := hm ▸ rfl
  have he_ae {m₁ m₂ : Measure E} (hm : m₁ = m₂) {f g : E → E} (h : f =ᵐ[m₁] g) : f =ᵐ[m₂] g :=
    hm ▸ h
  have he_meas {m₁ m₂ : Measure E} (hm : m₁ = m₂) {f : E → E}
      (h : AEStronglyMeasurable f m₁) : AEStronglyMeasurable f m₂ := hm ▸ h
  have hG_mem : MemLp (G : E → E) p μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp G
  refine (isDistributionalCurlFree_iff μ (G : E → E)).2
    ⟨hG_mem.locallyIntegrable Fact.out, fun v w φ ↦ ?_⟩
  let K : Set E := tsupport (φ : E → ℝ)
  have hK_fin : μ K ≠ ⊤ := φ.hasCompactSupport.isCompact.measure_lt_top.ne
  have hpair_cont (z₁ z₂ : E) : Continuous (fun H : Lp E p (μ.restrict (⊤ : Opens E)) ↦
      ∫ x, ⟪H x, z₁⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x z₂ ∂μ) := by
    let ψ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ z₂ φ
    have hψ_eq (x : E) : (ψ : E → ℝ) x = lineDeriv ℝ (φ : E → ℝ) x z₂ :=
      TestFunction.lineDerivCLM_apply_of_le (k := 1) le_top
    obtain ⟨Cψ, hCψ⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      ψ.continuous.continuousOn
    let L : ℝ := max Cψ 0 * ‖z₁‖ * (μ K ^ (1 - 1 / p.toReal)).toReal
    have hL : 0 ≤ L := by positivity
    rw [Metric.continuous_iff]
    intro H ε hε
    refine ⟨ε / (L + 1), by positivity, fun {H'} hH' ↦ ?_⟩
    have hloc (X : Lp E p (μ.restrict (⊤ : Opens E))) : LocallyIntegrable (X : E → E) μ :=
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp X :
        MemLp (X : E → E) p μ).locallyIntegrable Fact.out
    rw [Real.dist_eq, ← integral_sub (integrable_inner_lineDeriv (hloc H') z₁ z₂ φ)
      (integrable_inner_lineDeriv (hloc H) z₁ z₂ φ),
      show (fun x ↦ ⟪H' x, z₁⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x z₂ -
          ⟪H x, z₁⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x z₂) =
        fun x ↦ lineDeriv ℝ (φ : E → ℝ) x z₂ * ⟪H' x - H x, z₁⟫_ℝ from
          funext fun x ↦ by rw [inner_sub_left]; ring]
    have hsupp_ld : ∀ x ∉ K, lineDeriv ℝ (φ : E → ℝ) x z₂ = 0 := fun x hx ↦ by
      have hfd := ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt z₂).lineDeriv
      rw [hfd, fderiv_of_notMem_tsupport ℝ hx, zero_apply]
    have hsub_ae : (⇑(H' - H) : E → E) =ᵐ[μ] fun x ↦ H' x - H x := he_ae hμ (Lp.coeFn_sub H' H)
    have hmeas_K : AEStronglyMeasurable (fun x ↦ H' x - H x) (μ.restrict K) :=
      (he_meas hμ ((Lp.aestronglyMeasurable H').sub (Lp.aestronglyMeasurable H))).mono_measure
        Measure.restrict_le_self
    have hcomp_exp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := μ.restrict K) (f := fun x ↦ H' x - H x) (p := 1) (q := p)
      (Fact.out : 1 ≤ p) zero_lt_one
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
      eLpNorm_one_eq_lintegral_eNorm hmeas_K] at hcomp_exp
    have hle_lp : eLpNorm (fun x ↦ H' x - H x) p (μ.restrict K) ≤ eLpNorm (⇑(H' - H) : E → E) p μ :=
      (eLpNorm_mono_measure (p := p) _ Measure.restrict_le_self).trans
        (eLpNorm_congr_ae (p := p) hsub_ae.symm).le
    have hlp_ne_top : eLpNorm (⇑(H' - H) : E → E) p μ ≠ ⊤ :=
      (he_eLp hμ (⇑(H' - H) : E → E)).symm ▸ (Lp.memLp (H' - H)).eLpNorm_ne_top
    have hfin_rhs : eLpNorm (fun x ↦ H' x - H x) p (μ.restrict K) *
        μ K ^ (1 - 1 / p.toReal) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ne_top_of_le_ne_top hlp_ne_top hle_lp)
        (ENNReal.rpow_ne_top_of_nonneg ?_ hK_fin)
      by_cases hp_top : p = ⊤
      · simp [hp_top]
      · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
        linarith [div_le_one_of_le₀ hp1 (by positivity)]
    have hdist_lp : (eLpNorm (fun x ↦ H' x - H x) p (μ.restrict K)).toReal ≤ dist H' H := by
      rw [dist_eq_norm, Lp.norm_def, he_eLp hμ]; exact ENNReal.toReal_mono hlp_ne_top hle_lp
    have hld_bd (x : E) : |lineDeriv ℝ (φ : E → ℝ) x z₂| ≤ max Cψ 0 := by
      rw [← hψ_eq x, ← Real.norm_eq_abs]
      by_cases hxK : x ∈ K
      · exact (hCψ x hxK).trans (le_max_left Cψ 0)
      · rw [hψ_eq, hsupp_ld x hxK, norm_zero]; exact le_max_right _ _
    have hint_le : |∫ x, lineDeriv ℝ (φ : E → ℝ) x z₂ * ⟪H' x - H x, z₁⟫_ℝ ∂μ| ≤ L * dist H' H := by
      have hmul := lintegral_inner_le_norm (μ := μ) K (fun x ↦ H' x - H x) z₁
      have hfin_lhs : ENNReal.ofReal ‖z₁‖ * ∫⁻ x in K, ‖H' x - H x‖ₑ ∂μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hfin_rhs hcomp_exp)
      have hle2 : (∫⁻ x in K, ‖⟪H' x - H x, z₁⟫_ℝ‖ₑ ∂μ).toReal ≤
          ‖z₁‖ * (∫⁻ x in K, ‖H' x - H x‖ₑ ∂μ).toReal := by
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg z₁)] using
          ENNReal.toReal_mono hfin_lhs hmul
      have hle1 := abs_integral_mul_le_lintegral (le_max_right _ _) hld_bd hsupp_ld
        (ne_top_of_le_ne_top hfin_lhs hmul)
      calc
        |∫ x, lineDeriv ℝ (φ : E → ℝ) x z₂ * ⟪H' x - H x, z₁⟫_ℝ ∂μ|
            ≤ max Cψ 0 * (‖z₁‖ * (∫⁻ x in K, ‖H' x - H x‖ₑ ∂μ).toReal) :=
              hle1.trans (mul_le_mul_of_nonneg_left hle2 (le_max_right _ _))
        _ ≤ max Cψ 0 * (‖z₁‖ * ((eLpNorm (fun x ↦ H' x - H x) p (μ.restrict K)).toReal *
              (μ K ^ (1 - 1 / p.toReal)).toReal)) := by
              gcongr; rw [← ENNReal.toReal_mul]; exact ENNReal.toReal_mono hfin_rhs hcomp_exp
        _ = L * (eLpNorm (fun x ↦ H' x - H x) p (μ.restrict K)).toReal := by dsimp only [L]; ring
        _ ≤ L * dist H' H := mul_le_mul_of_nonneg_left hdist_lp hL
    calc
      |∫ x, lineDeriv ℝ (φ : E → ℝ) x z₂ * ⟪H' x - H x, z₁⟫_ℝ ∂μ| ≤ L * dist H' H := hint_le
      _ < (L + 1) * (ε / (L + 1)) := by
          by_cases hdist0 : dist H' H = 0
          · rw [hdist0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) hH' dist_nonneg (by positivity)
      _ = ε := by field_simp
  let F : Lp E p (μ.restrict (⊤ : Opens E)) → ℝ := fun H ↦
    ∫ x, ⟪H x, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x w ∂μ -
      ∫ x, ⟪H x, w⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x v ∂μ
  have hF_range : ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
      F (gradientTestFunctionLp (mu := μ) (Omega := (⊤ : Opens E)) p ψ) = 0 := fun ψ ↦ by
    have hcurl_lp : IsDistributionalCurlFree μ
        (gradientTestFunctionLp (mu := μ) (Omega := (⊤ : Opens E)) p ψ : E → E) :=
      (HasWeakFDerivOn.isDistributionalCurlFree
        (hasWeakFDerivOn_testFunction (μ := μ) (Ω := (⊤ : Opens E)) ψ)).congr_ae
        ((he_ae hμ (gradientTestFunctionLp_apply_ae (mu := μ) (Omega := (⊤ : Opens E)) p ψ)).mono
          fun _ h ↦ h.symm)
    exact sub_eq_zero.2 (hcurl_lp.integral_inner_lineDeriv_eq v w φ)
  have hG_cl : (G : Lp E p (μ.restrict (⊤ : Opens E))) ∈
      closure (Set.range (gradientTestFunctionLp (mu := μ) (Omega := (⊤ : Opens E)) p)) := by
    change G ∈ (d1p0Submodule μ ⊤ p : Set _) at hG; rwa [coe_d1p0Submodule] at hG
  exact sub_eq_zero.1 <|
    ((image_closure_subset_closure_image ((hpair_cont v w).sub (hpair_cont w v))).trans
      (closure_minimal (by rintro y ⟨H, ⟨ψ, rfl⟩, rfl⟩; exact hF_range ψ) isClosed_singleton))
      ⟨G, hG_cl, rfl⟩

/-- Equivalence between `d1p0Submodule μ ⊤ p` and distributional curl-freeness in `Lᵖ(E; E)` for
`dim E ≥ 2` and `1 ≤ p < ∞`. -/
theorem mem_d1p0Submodule_iff_isDistributionalCurlFree (hdim : 2 ≤ finrank ℝ E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (G : Lp E p (μ.restrict (⊤ : Opens E))) :
    G ∈ d1p0Submodule μ ⊤ p ↔ IsDistributionalCurlFree μ (G : E → E) :=
  ⟨isDistributionalCurlFree_of_mem_d1p0Submodule, fun hcurl ↦
    let ⟨_, _, hu⟩ := exists_hasWeakFDerivOn_of_isDistributionalCurlFree (μ := μ) hcurl
    mem_d1p0Submodule_of_hasWeakFDerivOn hdim hp' hu⟩

/-- Unbundled sequential approximation of an `Lᵖ` weak gradient by gradients of test functions. -/
theorem exists_tendsto_eLpNorm_gradient_of_hasWeakFDerivOn (hdim : 2 ≤ finrank ℝ E) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {u : E → ℝ} {g : E → E}
    (hu : HasWeakFDerivOn μ ⊤ u fun x ↦ innerSL ℝ (g x)) (hg : MemLp g p μ) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), ℝ),
      Tendsto (fun n ↦ eLpNorm (fun x ↦ ∇ (φ n : E → ℝ) x - g x) p μ) atTop (𝓝 0) := by
  choose φ hφ using fun n : ℕ ↦
    exists_eLpNorm_gradient_sub_lt (μ := μ) hdim Fact.out hp' hu hg (by positivity :
      (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
  refine ⟨φ, ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_⟩
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨0, fun _ _ ↦ le_top⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hε_top)
    refine ⟨N, fun n hn ↦ (hφ n).le.trans ?_⟩
    have hn' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (ENNReal.ofReal_le_ofReal ((inv_anti₀ (by positivity) hn').trans_lt
      (by simpa [one_div] using hN)).le).trans_eq (ENNReal.ofReal_toReal hε_top)

end Density

end MeasureTheory
