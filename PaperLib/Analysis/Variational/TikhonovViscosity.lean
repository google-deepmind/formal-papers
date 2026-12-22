/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Strong
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Tikhonov Regularization, Viscosity Selection, and Viscosity-Curve Calculus

This module develops Hilbert-space Tikhonov regularization and viscosity-curve calculus for proper
continuous convex functions `f : H → ℝ` on arbitrary complete real inner product spaces `H` (with
no finite-dimensionality assumption) under standard Lean axioms:

* **Tikhonov objective and viscosity curve (`VariationalAnalysis.tikhonovObjective`,
  `VariationalAnalysis.viscosityPoint`, `VariationalAnalysis.minNormMinimizer`)**: the
  quadratically regularized objective `f x + (ε / 2) * ‖x‖ ^ 2`, the viscosity curve
  `x_ε = prox_{ε⁻¹ f}(0)`, and the canonical minimum-norm minimizer selector.
* **Strong convexity, optimality, and subdifferential calculus**: `ε`-strong convexity of
  `tikhonovObjective f ε`, Fréchet gradient formula `∇ f x + ε • x`, identification of the Moreau
  envelope at `τ = ε⁻¹` with the Tikhonov minimum value, strong quadratic minimality, uniqueness
  of the Tikhonov minimizer, and the optimality inclusion `-(ε • x_ε) ∈ ∂f(x_ε)` (and
  `∇ f (x_ε) + ε • x_ε = 0` when differentiable).
* **Browder–Tikhonov minimum-norm selection (`VariationalAnalysis.existsUnique_minNorm_isMinOn`,
  `VariationalAnalysis.norm_viscosityPoint_le_of_isMinOn`,
  `VariationalAnalysis.tendsto_viscosityPoint_nhdsGT`)**:
  existence and uniqueness of the minimum-norm minimizer `x^*`, the uniform norm bound
  `‖x_ε‖ ≤ ‖y‖` against every minimizer `y`, and strong norm convergence `x_ε → x^*` as
  `ε → 0⁺` via weak sequential compactness, Mazur weak lower semicontinuity, and the Hilbert
  polarization upgrade.
* **Regularity and differential inequalities along viscosity curves**: monotonicity of
  `ε ↦ ‖x_ε‖` and `ε ↦ f (x_ε)`, the sharp subdifferential Lipschitz estimate
  `‖x_{ε₁} - x_{ε₂}‖ ≤ (|ε₁ - ε₂| / ε₁) * ‖x_{ε₂}‖` without differentiability of `f`, local
  Lipschitz continuity on `(0, ∞)`, differentiation of `t ↦ f_{ε(t)}(x_{ε(t)})` via the
  variational envelope sandwich, and the viscosity-curve differential inequality
  `‖v‖ ^ 2 ≤ -(ε' / ε t) * ⟪v, x_{ε(t)}⟫`.
* **Concrete witnesses**: planar Euclidean witness on `EuclideanSpace ℝ (Fin 2)`,
  infinite-dimensional `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` witness with non-singleton minimizer set,
  and non-coercive divergence witnesses (`id` and `fun x ↦ Real.exp (-x)` on `ℝ`).

## Main declarations

* `VariationalAnalysis.tikhonovObjective`, `VariationalAnalysis.tikhonovObjective_def`,
  `VariationalAnalysis.tikhonovObjective_zero`, `VariationalAnalysis.viscosityPoint`,
  `VariationalAnalysis.viscosityPoint_def`, `VariationalAnalysis.viscosityPoint_const`,
  `VariationalAnalysis.minNormMinimizer`, `VariationalAnalysis.minNormMinimizer_def`,
  `VariationalAnalysis.minNormMinimizer_const`.
* `VariationalAnalysis.strongConvexOn_tikhonovObjective_iff`,
  `VariationalAnalysis.strongConvexOn_tikhonovObjective`,
  `VariationalAnalysis.strictConvexOn_tikhonovObjective`,
  `VariationalAnalysis.hasGradientAt_tikhonovObjective`,
  `VariationalAnalysis.moreauEnvelope_inv_eq_tikhonovObjective`,
  `VariationalAnalysis.viscosityPoint_add_sq_le`,
  `VariationalAnalysis.isMinOn_tikhonovObjective_viscosityPoint`,
  `VariationalAnalysis.eq_viscosityPoint_of_isMinOn`,
  `VariationalAnalysis.neg_smul_viscosityPoint_mem_subdifferential`,
  `VariationalAnalysis.gradient_viscosityPoint_add_smul_eq_zero`.
* `VariationalAnalysis.existsUnique_minNorm_isMinOn`,
  `VariationalAnalysis.norm_viscosityPoint_le_of_isMinOn`,
  `VariationalAnalysis.tendsto_viscosityPoint_nhdsGT`,
  `VariationalAnalysis.tendsto_viscosityPoint_nhdsGT_minNormMinimizer`.
* `VariationalAnalysis.norm_viscosityPoint_antitoneOn`,
  `VariationalAnalysis.apply_viscosityPoint_monotoneOn`,
  `VariationalAnalysis.norm_viscosityPoint_sub_le`,
  `VariationalAnalysis.lipschitzOnWith_viscosityPoint_Icc`,
  `VariationalAnalysis.locallyLipschitzOn_viscosityPoint_Ioi`,
  `VariationalAnalysis.continuousOn_viscosityPoint_Ioi`,
  `VariationalAnalysis.hasDerivAt_tikhonovObjective_viscosityPoint`,
  `VariationalAnalysis.hasDerivWithinAt_tikhonovObjective_viscosityPoint`,
  `VariationalAnalysis.norm_sq_le_of_hasDerivWithinAt_viscosityPoint_comp`,
  `VariationalAnalysis.norm_sq_le_of_hasDerivAt_viscosityPoint_comp`,
  `VariationalAnalysis.norm_le_neg_div_mul_norm_of_hasDerivAt_viscosityPoint_comp`.
* `VariationalAnalysis.planar_tikhonov_viscosity_witness`,
  `VariationalAnalysis.lp_two_tikhonov_viscosity_witness`,
  `VariationalAnalysis.linear_noncoercive_viscosity_divergence_witness`,
  `VariationalAnalysis.exp_neg_noncoercive_viscosity_divergence_witness`.

## References

* Hedy Attouch, Aicha Balhag, Zaki Chbani, Hassan Riahi, *Accelerated gradient methods combining
  Tikhonov regularization with geometric damping driven by the Hessian*, arXiv:2203.05457 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set TauCeti Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace VariationalAnalysis

/-! ### Core definitions and elementary API -/

section CoreDefs

/-- The **Tikhonov-regularized objective** `f x + (ε / 2) * ‖x‖ ^ 2` of `f : H → ℝ` with
regularization parameter `ε : ℝ`. -/
def tikhonovObjective {H : Type*} [Norm H] (f : H → ℝ) (ε : ℝ) (x : H) : ℝ :=
  f x + (ε / 2) * ‖x‖ ^ 2

/-- Definitional formula for `VariationalAnalysis.tikhonovObjective`. -/
theorem tikhonovObjective_def {H : Type*} [Norm H] (f : H → ℝ) (ε : ℝ) (x : H) :
    tikhonovObjective f ε x = f x + (ε / 2) * ‖x‖ ^ 2 :=
  rfl

/-- At `ε = 0`, `VariationalAnalysis.tikhonovObjective` reduces to the original objective `f`. -/
@[simp, grind =]
theorem tikhonovObjective_zero {H : Type*} [Norm H] (f : H → ℝ) (x : H) :
    tikhonovObjective f 0 x = f x := by
  simp [tikhonovObjective_def]

/-- Evaluation of `VariationalAnalysis.tikhonovObjective` at `0` agrees with `f 0`. -/
@[simp, grind =]
theorem tikhonovObjective_at_zero {H : Type*} [SeminormedAddCommGroup H] (f : H → ℝ) (ε : ℝ) :
    tikhonovObjective f ε 0 = f 0 := by
  simp [tikhonovObjective_def]

/-- Adding a constant to `f` shifts `VariationalAnalysis.tikhonovObjective` by the same constant. -/
theorem tikhonovObjective_add_const {H : Type*} [Norm H] (f : H → ℝ) (c ε : ℝ) (x : H) :
    tikhonovObjective (fun y ↦ f y + c) ε x = tikhonovObjective f ε x + c := by
  simp only [tikhonovObjective_def]
  ring

/-- `VariationalAnalysis.tikhonovObjective` is monotone in the regularization parameter `ε`. -/
theorem tikhonovObjective_le_of_le {H : Type*} [Norm H] (f : H → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (x : H) : tikhonovObjective f ε₁ x ≤ tikhonovObjective f ε₂ x := by
  simp only [tikhonovObjective_def]
  gcongr

/-- The **Tikhonov viscosity point** `x_ε = prox_{ε⁻¹ f}(0)` associated to `f : H → ℝ` and
regularization parameter `ε : ℝ`. For `0 < ε` and convex continuous `f`, this is the unique global
minimizer of `tikhonovObjective f ε`. -/
def viscosityPoint {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ) : H :=
  TauCeti.proximalMap (fun x ↦ (f x : EReal)) (ε⁻¹).toNNReal 0

/-- Definitional formula for `VariationalAnalysis.viscosityPoint`. -/
theorem viscosityPoint_def {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ) :
    viscosityPoint f ε = TauCeti.proximalMap (fun x ↦ (f x : EReal)) (ε⁻¹).toNNReal 0 :=
  rfl

/-- For nonpositive `ε ≤ 0`, `(ε⁻¹).toNNReal = 0` so
`VariationalAnalysis.viscosityPoint f ε = 0`. -/
theorem viscosityPoint_nonpos {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) {ε : ℝ}
    (hε : ε ≤ 0) : viscosityPoint f ε = 0 := by
  have hinv : (ε⁻¹).toNNReal = 0 := Real.toNNReal_of_nonpos (inv_nonpos.mpr hε)
  rw [viscosityPoint_def, hinv]
  have hmem : (0 : H) ∈ moreauYosidaResolvent (fun x ↦ (f x : EReal)) 0 0 := by
    rw [mem_moreauYosidaResolvent_iff]
    refine ⟨by simp, fun z _ ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hed : edist (0 : H) z ≠ 0 := by simpa [eq_comm] using hz
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed),
        EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hp := proximalMap_mem_of_nonempty ⟨0, hmem⟩
  rw [mem_moreauYosidaResolvent_iff] at hp
  have hle := hp.2 0 (edist_ne_top _ _)
  by_contra hne
  have hed : edist (0 : H) (proximalMap (fun x ↦ (f x : EReal)) 0 0) ≠ 0 :=
    mt (fun h ↦ (edist_eq_zero.mp h).symm) hne
  rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed), EReal.coe_ennreal_top,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
  simp at hle

/-- The viscosity point of any constant function vanishes for every `ε : ℝ`. -/
@[simp]
theorem viscosityPoint_const {H : Type*} [NormedAddCommGroup H] (c ε : ℝ) :
    viscosityPoint (fun _ : H ↦ c) ε = 0 := by
  by_cases hε : ε ≤ 0
  · exact viscosityPoint_nonpos _ hε
  · push Not at hε
    have hτ : 0 < (ε⁻¹).toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
    have hmem : (0 : H) ∈ moreauYosidaResolvent (fun _ : H ↦ (c : EReal)) (ε⁻¹).toNNReal 0 := by
      rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
      intro z
      simp_rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero, le_add_iff_nonneg_right]
      positivity
    have hp := proximalMap_mem_of_nonempty ⟨0, hmem⟩
    rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hp
    have hle := hp 0
    simp_rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at hle
    have hτ' : (0 : ℝ) < (ε⁻¹).toNNReal := NNReal.coe_pos.mpr hτ
    have hnorm : ‖proximalMap (fun _ : H ↦ (c : EReal)) (ε⁻¹).toNNReal 0‖ ^ 2 ≤ 0 := by
      have hnonpos : ‖proximalMap (fun _ : H ↦ (c : EReal)) (ε⁻¹).toNNReal 0‖ ^ 2 /
          (2 * ((ε⁻¹).toNNReal : ℝ)) ≤ 0 := by linarith
      rwa [div_le_iff₀ (by positivity), zero_mul] at hnonpos
    rw [viscosityPoint_def]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))

/-- Shifting `f` by an additive constant does not change `VariationalAnalysis.viscosityPoint`. -/
theorem viscosityPoint_add_const {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (c ε : ℝ) :
    viscosityPoint (fun x ↦ f x + c) ε = viscosityPoint f ε := by
  by_cases hε : ε ≤ 0
  · rw [viscosityPoint_nonpos _ hε, viscosityPoint_nonpos _ hε]
  · push Not at hε
    have hτ : 0 < (ε⁻¹).toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
    classical
    have hres : moreauYosidaResolvent (fun x ↦ ((f x + c : ℝ) : EReal)) (ε⁻¹).toNNReal 0 =
        moreauYosidaResolvent (fun x ↦ (f x : EReal)) (ε⁻¹).toNNReal 0 := by
      ext p
      simp_rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
        coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      refine forall_congr' fun z ↦ ?_
      constructor <;> intro h <;> linarith
    simp only [viscosityPoint_def, proximalMap_def, hres]

/-- Canonical minimum-norm global minimizer selector `minNormMinimizer f`, returning a global
minimizer of `f` with smallest norm when one exists, and `0` otherwise. -/
def minNormMinimizer {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) : H := by
  classical
  exact if h : ∃ x : H, IsMinOn f univ x ∧ ∀ y, IsMinOn f univ y → ‖x‖ ≤ ‖y‖ then h.choose else 0

/-- Definitional formula for `VariationalAnalysis.minNormMinimizer`. -/
theorem minNormMinimizer_def {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) :
    minNormMinimizer f = @dite H (∃ x : H, IsMinOn f univ x ∧ ∀ y, IsMinOn f univ y → ‖x‖ ≤ ‖y‖)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- Whenever `f` admits a minimum-norm global minimizer,
`VariationalAnalysis.minNormMinimizer f` is one. -/
theorem minNormMinimizer_spec {H : Type*} [NormedAddCommGroup H] {f : H → ℝ}
    (h : ∃ x : H, IsMinOn f univ x ∧ ∀ y, IsMinOn f univ y → ‖x‖ ≤ ‖y‖) :
    IsMinOn f univ (minNormMinimizer f) ∧ ∀ y, IsMinOn f univ y → ‖minNormMinimizer f‖ ≤ ‖y‖ := by
  rw [minNormMinimizer_def]
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- The minimum-norm minimizer of any constant function is `0`. -/
@[simp]
theorem minNormMinimizer_const {H : Type*} [NormedAddCommGroup H] (c : ℝ) :
    minNormMinimizer (fun _ : H ↦ c) = 0 := by
  have hex : ∃ x : H, IsMinOn (fun _ : H ↦ c) univ x ∧
      ∀ y, IsMinOn (fun _ : H ↦ c) univ y → ‖x‖ ≤ ‖y‖ :=
    ⟨0, fun _ _ ↦ le_rfl, fun y _ ↦ by simp⟩
  have hspec := minNormMinimizer_spec hex
  have hle : ‖minNormMinimizer (fun _ : H ↦ c)‖ ≤ ‖(0 : H)‖ :=
    hspec.2 0 (fun _ _ ↦ le_rfl)
  rw [norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

end CoreDefs

/-! ### Convexity, gradient, and unique minimization -/

section ConvexAndOptimality

private lemma convex_epigraph_coe {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  calc f (a • p₁.1 + b • p₂.1)
      ≤ a • f p₁.1 + b • f p₂.1 := hf.2 (mem_univ _) (mem_univ _) ha hb hab
    _ = a * f p₁.1 + b * f p₂.1 := by simp [smul_eq_mul]
    _ ≤ a * p₁.2 + b * p₂.2 := add_le_add (mul_le_mul_of_nonneg_left hp₁ ha)
        (mul_le_mul_of_nonneg_left hp₂ hb)

private lemma lsc_coe {H : Type*} [TopologicalSpace H] {f : H → ℝ} (hf : Continuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `tikhonovObjective f ε` is `ε`-strongly convex on `Set.univ` if and only if `f` is convex on
`Set.univ`. -/
theorem strongConvexOn_tikhonovObjective_iff {f : H → ℝ} (ε : ℝ) :
    StrongConvexOn univ ε (tikhonovObjective f ε) ↔ ConvexOn ℝ univ f := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun x ↦ tikhonovObjective f ε x - ε / (2 : ℝ) * ‖x‖ ^ 2) = f := by
    ext x; simp [tikhonovObjective_def]
  rw [hsub]

/-- If `f : H → ℝ` is convex on `Set.univ`, then `tikhonovObjective f ε` is `ε`-strongly convex on
`Set.univ` for every `ε : ℝ`. -/
theorem strongConvexOn_tikhonovObjective {f : H → ℝ} (hf : ConvexOn ℝ univ f) (ε : ℝ) :
    StrongConvexOn univ ε (tikhonovObjective f ε) :=
  (strongConvexOn_tikhonovObjective_iff ε).mpr hf

/-- If `f : H → ℝ` is convex on `Set.univ` and `0 < ε`, then `tikhonovObjective f ε` is strictly
convex on `Set.univ`. -/
theorem strictConvexOn_tikhonovObjective {f : H → ℝ} (hf : ConvexOn ℝ univ f) {ε : ℝ}
    (hε : 0 < ε) : StrictConvexOn ℝ univ (tikhonovObjective f ε) :=
  (strongConvexOn_tikhonovObjective hf ε).strictConvexOn hε

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gradient rule for `VariationalAnalysis.tikhonovObjective`: if `HasGradientAt f g x`, then
`HasGradientAt (tikhonovObjective f ε) (g + ε • x) x`. -/
theorem hasGradientAt_tikhonovObjective {f : H → ℝ} {g x : H} (ε : ℝ)
    (hf : HasGradientAt f g x) :
    HasGradientAt (tikhonovObjective f ε) (g + ε • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hf ⊢
  have hquad : HasFDerivAt (fun z : H ↦ (ε / 2) * ‖z‖ ^ 2) (innerSL ℝ (ε • x)) x := by
    have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (ε / 2)
    have hlin : (ε / 2) • (2 • innerSL ℝ x) = innerSL ℝ (ε • x) := by
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
      ring
    rwa [hlin] at hns
  have hsum : HasFDerivAt (fun z : H ↦ f z + (ε / 2) * ‖z‖ ^ 2)
      (innerSL ℝ g + innerSL ℝ (ε • x)) x := hf.add hquad
  rwa [← map_add (innerSL ℝ) g (ε • x)] at hsum

/-- Exact identification of the Moreau envelope `moreauEnvelope (fun x ↦ (f x : EReal)) ε⁻¹ 0`
with the Tikhonov objective value at `viscosityPoint f ε` for `0 < ε`. -/
theorem moreauEnvelope_inv_eq_tikhonovObjective {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    moreauEnvelope (fun x ↦ (f x : EReal)) (ε⁻¹).toNNReal 0 =
      tikhonovObjective f ε (viscosityPoint f ε) := by
  have hτ : 0 < (ε⁻¹).toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  rw [moreauEnvelope_eq_toReal_add_div (isProper_coe f) (convex_epigraph_coe hf)
    (lsc_coe hf_cont) hτ 0, EReal.toReal_coe, zero_sub, norm_neg,
    Real.coe_toNNReal _ (inv_pos.mpr hε).le, viscosityPoint_def, tikhonovObjective_def]
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp

/-- Strong quadratic minimality inequality at `viscosityPoint f ε`:
`tikhonovObjective f ε (viscosityPoint f ε) + (ε / 2) * ‖z - viscosityPoint f ε‖ ^ 2 ≤
  tikhonovObjective f ε z` for every `z : H`. -/
theorem viscosityPoint_add_sq_le {f : H → ℝ} (hf : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (z : H) :
    tikhonovObjective f ε (viscosityPoint f ε) + (ε / 2) * ‖z - viscosityPoint f ε‖ ^ 2 ≤
      tikhonovObjective f ε z := by
  have hτ : 0 < (ε⁻¹).toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  have hmoreau := moreauEnvelope_add_div_le_toReal_add_div (isProper_coe f)
    (convex_epigraph_coe hf) (lsc_coe hf_cont) hτ 0 (EReal.coe_ne_top (f z))
  rw [moreauEnvelope_inv_eq_tikhonovObjective hf hf_cont hε, EReal.toReal_coe, zero_sub, norm_neg,
    Real.coe_toNNReal _ (inv_pos.mpr hε).le, ← viscosityPoint_def] at hmoreau
  have hid₁ : ‖z - viscosityPoint f ε‖ ^ 2 / (2 * ε⁻¹) =
      (ε / 2) * ‖z - viscosityPoint f ε‖ ^ 2 := by
    have hε0 : ε ≠ 0 := hε.ne'; field_simp
  have hid₂ : f z + ‖z‖ ^ 2 / (2 * ε⁻¹) = tikhonovObjective f ε z := by
    have hε0 : ε ≠ 0 := hε.ne'; rw [tikhonovObjective_def]; field_simp
  linarith

/-- For convex continuous `f` and `0 < ε`, `viscosityPoint f ε` globally minimizes
`tikhonovObjective f ε` on `H`. -/
theorem isMinOn_tikhonovObjective_viscosityPoint {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (tikhonovObjective f ε) univ (viscosityPoint f ε) := by
  rw [isMinOn_univ_iff]
  intro z
  have hnn : 0 ≤ (ε / 2) * ‖z - viscosityPoint f ε‖ ^ 2 := by positivity
  linarith [viscosityPoint_add_sq_le hf hf_cont hε z]

/-- Uniqueness of the Tikhonov minimizer: any global minimizer of `tikhonovObjective f ε`
coincides with `viscosityPoint f ε`. -/
theorem eq_viscosityPoint_of_isMinOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) {x : H}
    (hx : IsMinOn (tikhonovObjective f ε) univ x) :
    x = viscosityPoint f ε := by
  have h1 := viscosityPoint_add_sq_le hf hf_cont hε x
  have h2 : tikhonovObjective f ε x ≤ tikhonovObjective f ε (viscosityPoint f ε) :=
    isMinOn_univ_iff.mp hx _
  have hsq : (ε / 2) * ‖x - viscosityPoint f ε‖ ^ 2 ≤ 0 := by linarith
  have hnorm : ‖x - viscosityPoint f ε‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq (half_pos hε)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))

/-- Characterization of global minimizers of `tikhonovObjective f ε` (`0 < ε`). -/
theorem isMinOn_tikhonovObjective_iff_eq_viscosityPoint {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) {x : H} :
    IsMinOn (tikhonovObjective f ε) univ x ↔ x = viscosityPoint f ε :=
  ⟨eq_viscosityPoint_of_isMinOn hf hf_cont hε,
    fun h ↦ h ▸ isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε⟩

/-- Existence and uniqueness of the global minimizer of `tikhonovObjective f ε` for `0 < ε`. -/
theorem existsUnique_isMinOn_tikhonovObjective {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃! x : H, IsMinOn (tikhonovObjective f ε) univ x :=
  ⟨viscosityPoint f ε, isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε,
    fun _ hy ↦ eq_viscosityPoint_of_isMinOn hf hf_cont hε hy⟩

/-- **Subdifferential Euler–Lagrange inclusion for Tikhonov viscosity points**:
`-(ε • viscosityPoint f ε) ∈ ∂f(viscosityPoint f ε)`. -/
theorem neg_smul_viscosityPoint_mem_subdifferential {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    -(ε • viscosityPoint f ε) ∈
      subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) (viscosityPoint f ε) := by
  have hτ : 0 < (ε⁻¹).toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  have hsub := smul_sub_proximalMap_mem_subdifferential (isProper_coe f)
    (convex_epigraph_coe hf) (lsc_coe hf_cont) hτ 0
  rw [zero_sub, Real.coe_toNNReal _ (inv_pos.mpr hε).le, inv_inv, smul_neg,
    ← viscosityPoint_def] at hsub
  exact hsub

/-- **First-order optimality equation at a gradient point**: if
`HasGradientAt f g (viscosityPoint f ε)`, then `g + ε • viscosityPoint f ε = 0`. -/
theorem add_smul_viscosityPoint_eq_zero_of_hasGradientAt {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) {g : H}
    (hg : HasGradientAt f g (viscosityPoint f ε)) :
    g + ε • viscosityPoint f ε = 0 := by
  have hgrad := hasGradientAt_tikhonovObjective ε hg
  have hmin : IsLocalMin (tikhonovObjective f ε) (viscosityPoint f ε) :=
    Eventually.of_forall fun z ↦
      isMinOn_univ_iff.mp (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε) z
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hmin hgrad.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ H).injective (hf0.trans (map_zero _).symm)

/-- **Gradient Euler–Lagrange equation**: if `f` is differentiable at `viscosityPoint f ε`, then
`∇ f (viscosityPoint f ε) + ε • viscosityPoint f ε = 0`. -/
theorem gradient_viscosityPoint_add_smul_eq_zero {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (hd : DifferentiableAt ℝ f (viscosityPoint f ε)) :
    ∇ f (viscosityPoint f ε) + ε • viscosityPoint f ε = 0 :=
  add_smul_viscosityPoint_eq_zero_of_hasGradientAt hf hf_cont hε hd.hasGradientAt

/-- **Converse first-order identification**: if `HasGradientAt f g x` and `g + ε • x = 0`, then
`x = viscosityPoint f ε`. -/
theorem eq_viscosityPoint_of_hasGradientAt_add_smul_eq_zero {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) {g x : H}
    (hg : HasGradientAt f g x) (hzero : g + ε • x = 0) :
    x = viscosityPoint f ε := by
  have hsc : StrongConvexOn univ ε (tikhonovObjective f ε) := strongConvexOn_tikhonovObjective hf ε
  have hgrad := hasGradientAt_tikhonovObjective ε hg
  rw [hzero] at hgrad
  refine eq_viscosityPoint_of_isMinOn hf hf_cont hε (isMinOn_univ_iff.mpr fun y ↦ ?_)
  have hineq := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    hgrad.hasFDerivAt.hasFDerivWithinAt
  have h0 : (InnerProductSpace.toDual ℝ H) (0 : H) (y - x) = 0 := by simp
  have hnn : 0 ≤ ε / 2 * ‖y - x‖ ^ 2 := by positivity
  rw [h0] at hineq
  linarith

end Hilbert

end ConvexAndOptimality

/-! ### Minimum-norm minimizer, norm bound, and Browder–Tikhonov convergence -/

section BrowderTikhonov

private lemma setOf_isMinOn_real_eq {H : Type*} {f : H → ℝ} :
    {x : H | IsMinOn f univ x} =
      {x ∈ (univ : Set H) | IsMinOn (fun z ↦ (f z : EReal)) univ x} := by
  ext x
  simp only [mem_ofPred_eq, mem_univ, true_and, isMinOn_univ_iff, EReal.coe_le_coe_iff]

/-- If `x` globally minimizes `tikhonovObjective f ε` (`0 < ε`) and `y` globally minimizes `f`,
then `‖x‖ ≤ ‖y‖`. -/
theorem norm_le_of_isMinOn_tikhonovObjective {H : Type*} [SeminormedAddCommGroup H]
    {f : H → ℝ} {ε : ℝ} (hε : 0 < ε) {x y : H}
    (hx : IsMinOn (tikhonovObjective f ε) univ x) (hy : IsMinOn f univ y) :
    ‖x‖ ≤ ‖y‖ := by
  have h1 : f x + (ε / 2) * ‖x‖ ^ 2 ≤ f y + (ε / 2) * ‖y‖ ^ 2 := isMinOn_univ_iff.mp hx y
  have h2 : f y ≤ f x := isMinOn_univ_iff.mp hy x
  have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith) (half_pos hε)
  exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp hsq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The set of global minimizers `{x : H | IsMinOn f univ x}` is norm-closed when `f` is
continuous. -/
theorem isClosed_setOf_isMinOn_real {f : H → ℝ} (hf_cont : Continuous f) :
    IsClosed {x : H | IsMinOn f univ x} := by
  rw [setOf_isMinOn_real_eq]
  exact isClosed_setOf_isMinOn isClosed_univ
    ((continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous.lowerSemicontinuousOn univ)

omit [CompleteSpace H] in
/-- The set of global minimizers `{x : H | IsMinOn f univ x}` is convex when `f` is convex on
`Set.univ`. -/
theorem convex_setOf_isMinOn_real {f : H → ℝ} (hf : ConvexOn ℝ univ f) :
    Convex ℝ {x : H | IsMinOn f univ x} := by
  rw [setOf_isMinOn_real_eq]
  exact convex_setOf_isMinOn convex_univ (convex_epigraph_coe hf)

/-- **Existence and uniqueness of the minimum-norm minimizer**: if `f : H → ℝ` is convex,
continuous, and admits at least one global minimizer, then there exists a unique global minimizer
`x^*` of minimal norm. -/
theorem existsUnique_minNorm_isMinOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) (hne : {x : H | IsMinOn f univ x}.Nonempty) :
    ∃! xstar : H, IsMinOn f univ xstar ∧ ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖ := by
  set S : Set H := {x : H | IsMinOn f univ x}
  have hS_closed : IsClosed S := isClosed_setOf_isMinOn_real hf_cont
  have hS_conv : Convex ℝ S := convex_setOf_isMinOn_real hf
  obtain ⟨xstar, hxstar, hmin_dist⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hS_closed.isComplete hS_conv (0 : H)
  have hmin_norm : ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖ := fun y hy ↦ by
    have hci : ⨅ w : S, ‖(0 : H) - w‖ ≤ ‖(0 : H) - y‖ :=
      ciInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _⟩ (⟨y, hy⟩ : S)
    rw [← hmin_dist] at hci
    simpa [zero_sub, norm_neg] using hci
  refine ⟨xstar, ⟨hxstar, hmin_norm⟩, fun y ⟨hy, hy_min⟩ ↦ ?_⟩
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hS_conv hxstar).mp hmin_dist y hy
  simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hinner
  have hle_inner : ‖xstar‖ ^ 2 ≤ ⟪xstar, y⟫ := by linarith
  have hy_le : ‖y‖ ^ 2 ≤ ‖xstar‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg y) (norm_nonneg xstar)).mpr (hy_min xstar hxstar)
  have hsq : ‖y - xstar‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_comm]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- When `{x : H | IsMinOn f univ x}.Nonempty`, `minNormMinimizer f` globally minimizes `f`. -/
theorem minNormMinimizer_isMinOn {f : H → ℝ} (hf : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    (hne : {x : H | IsMinOn f univ x}.Nonempty) :
    IsMinOn f univ (minNormMinimizer f) :=
  (minNormMinimizer_spec (existsUnique_minNorm_isMinOn hf hf_cont hne).exists).1

/-- When `{x : H | IsMinOn f univ x}.Nonempty`, `minNormMinimizer f` has norm at most every global
minimizer `y` of `f`. -/
theorem norm_minNormMinimizer_le {f : H → ℝ} (hf : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    (hne : {x : H | IsMinOn f univ x}.Nonempty) {y : H} (hy : IsMinOn f univ y) :
    ‖minNormMinimizer f‖ ≤ ‖y‖ :=
  (minNormMinimizer_spec (existsUnique_minNorm_isMinOn hf hf_cont hne).exists).2 y hy

/-- Any minimum-norm minimizer of convex continuous `f` equals `minNormMinimizer f`. -/
theorem eq_minNormMinimizer_of_isMinOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {xstar : H} (hmin : IsMinOn f univ xstar)
    (hnorm : ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖) :
    xstar = minNormMinimizer f :=
  (existsUnique_minNorm_isMinOn hf hf_cont ⟨xstar, hmin⟩).unique ⟨hmin, hnorm⟩
    (minNormMinimizer_spec ⟨xstar, hmin, hnorm⟩)

/-- **Uniform norm bound for viscosity points**: if `y` globally minimizes `f`, then for every
`0 < ε`, `‖viscosityPoint f ε‖ ≤ ‖y‖`. -/
theorem norm_viscosityPoint_le_of_isMinOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ} (hε : 0 < ε) {y : H} (hy : IsMinOn f univ y) :
    ‖viscosityPoint f ε‖ ≤ ‖y‖ :=
  norm_le_of_isMinOn_tikhonovObjective hε
    (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε) hy

/-- **Browder–Tikhonov strong convergence theorem**: for convex continuous `f : H → ℝ` on a real
Hilbert space `H` with minimum-norm minimizer `x^*`, `viscosityPoint f ε` converges in norm to
`x^*` as `ε → 0⁺`. -/
theorem tendsto_viscosityPoint_nhdsGT {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {xstar : H} (hmin : IsMinOn f univ xstar)
    (hnorm : ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖) :
    Tendsto (viscosityPoint f) (𝓝[>] 0) (𝓝 xstar) := by
  refine tendsto_of_subseq_tendsto fun ε hε ↦ ?_
  have hε_pos : ∀ᶠ n in atTop, 0 < ε n :=
    (tendsto_nhdsWithin_iff.mp hε).2
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp hε).1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hε_pos
  let u : ℕ → H := fun k ↦ viscosityPoint f (ε (k + K₀))
  have hu_pos (k : ℕ) : 0 < ε (k + K₀) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hu_bdd (k : ℕ) : ‖u k‖ ≤ ‖xstar‖ :=
    norm_viscosityPoint_le_of_isMinOn hf hf_cont (hu_pos k) hmin
  obtain ⟨z, hz_norm, φ, hφ, hz_weak⟩ :=
    exists_subseq_tendsto_toWeakSpace_of_bounded hu_bdd
  have hz_min : IsMinOn f univ z := by
    rw [isMinOn_univ_iff]
    intro y
    have hε_sub : Tendsto (fun j ↦ ε (φ j + K₀)) atTop (𝓝 0) :=
      hε_zero.comp (tendsto_add_atTop_nat K₀ |>.comp hφ.tendsto_atTop)
    have hrhs_lim : Tendsto (fun j ↦ f y + (ε (φ j + K₀) / 2) * ‖y‖ ^ 2) atTop (𝓝 (f y)) := by
      simpa using tendsto_const_nhds.add ((hε_sub.div_const 2).mul_const (‖y‖ ^ 2))
    have hpt_le : ∀ j : ℕ, f (u (φ j)) ≤ f y + (ε (φ j + K₀) / 2) * ‖y‖ ^ 2 := fun j ↦ by
      have hmin_j := isMinOn_univ_iff.mp
        (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont (hu_pos (φ j))) y
      simp only [tikhonovObjective_def] at hmin_j
      have hnn : 0 ≤ (ε (φ j + K₀) / 2) * ‖viscosityPoint f (ε (φ j + K₀))‖ ^ 2 := by
        have hpos := (hu_pos (φ j)).le; positivity
      linarith
    have hcobdd : IsCoboundedUnder (· ≥ ·) (atTop : Filter ℕ) (fun j ↦ f (u (φ j))) :=
      IsCoboundedUnder.of_frequently_le (a := f y + 1)
        ((hrhs_lim.eventually (Iic_mem_nhds (lt_add_one (f y)))).mono
          fun j hj ↦ (hpt_le j).trans hj).frequently
    have hliminf_le : f z ≤ liminf (fun j ↦ f (u (φ j))) atTop :=
      hf.le_liminf_of_tendsto_toWeakSpace
        (hf_cont.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ z)
        (fun j ↦ mem_univ (u (φ j))) hz_weak hcobdd
    have hbdd_below : IsBoundedUnder (· ≥ ·) (atTop : Filter ℕ) (fun j ↦ f (u (φ j))) :=
      ⟨f xstar, eventually_map.mpr (Eventually.of_forall fun j ↦
        isMinOn_univ_iff.mp hmin (u (φ j)))⟩
    have hle_rhs : liminf (fun j ↦ f (u (φ j))) atTop ≤ f y := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hev : ∀ᶠ j in atTop, f (u (φ j)) ≤ f y + δ :=
        (hrhs_lim.eventually (Iic_mem_nhds (lt_add_of_pos_right (f y) hδ))).mono
          fun j hj ↦ (hpt_le j).trans hj
      exact liminf_le_of_frequently_le hev.frequently hbdd_below
    exact hliminf_le.trans hle_rhs
  have hzx : z = xstar :=
    (existsUnique_minNorm_isMinOn hf hf_cont ⟨xstar, hmin⟩).unique
      ⟨hz_min, fun y hy ↦ hz_norm.trans (hnorm y hy)⟩ ⟨hmin, hnorm⟩
  rw [hzx] at hz_weak
  have hinner_lim : Tendsto (fun j ↦ ⟪u (φ j), xstar⟫) atTop (𝓝 (‖xstar‖ ^ 2)) := by
    have heval := (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak) (innerSL ℝ xstar)
    simpa [innerSL_apply_apply, real_inner_comm xstar, real_inner_self_eq_norm_sq] using heval
  have hdiff_lim : Tendsto (fun j ↦ 2 * ‖xstar‖ ^ 2 - 2 * ⟪u (φ j), xstar⟫) atTop (𝓝 0) := by
    have h : Tendsto (fun j ↦ 2 * ‖xstar‖ ^ 2 - 2 * ⟪u (φ j), xstar⟫) atTop
        (𝓝 (2 * ‖xstar‖ ^ 2 - 2 * ‖xstar‖ ^ 2)) :=
      tendsto_const_nhds.sub (hinner_lim.const_mul 2)
    simpa using h
  have hsq_lim : Tendsto (fun j ↦ ‖u (φ j) - xstar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hdiff_lim
    rw [norm_sub_sq_real]
    have hnorm_sq : ‖u (φ j)‖ ^ 2 ≤ ‖xstar‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hu_bdd (φ j))
    linarith
  have hnorm_lim : Tendsto (fun j ↦ ‖u (φ j) - xstar‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  exact ⟨fun j ↦ φ j + K₀, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim⟩

/-- **Browder–Tikhonov convergence to `minNormMinimizer f`**. -/
theorem tendsto_viscosityPoint_nhdsGT_minNormMinimizer {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) (hne : {x : H | IsMinOn f univ x}.Nonempty) :
    Tendsto (viscosityPoint f) (𝓝[>] 0) (𝓝 (minNormMinimizer f)) :=
  tendsto_viscosityPoint_nhdsGT hf hf_cont (minNormMinimizer_isMinOn hf hf_cont hne)
    (fun _ hy ↦ norm_minNormMinimizer_le hf hf_cont hne hy)

end BrowderTikhonov

/-! ### Monotonicity, Lipschitz regularity, and viscosity-curve differential inequalities -/

section ViscosityCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The norm `ε ↦ ‖viscosityPoint f ε‖` is antitone on `(0, ∞)`. -/
theorem norm_viscosityPoint_antitoneOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) : AntitoneOn (fun ε ↦ ‖viscosityPoint f ε‖) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  set x₁ := viscosityPoint f ε₁
  set x₂ := viscosityPoint f ε₂
  have h1 := isMinOn_univ_iff.mp
    (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε₁) x₂
  have h2 := isMinOn_univ_iff.mp
    (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε₂) x₁
  simp only [tikhonovObjective_def] at h1 h2
  have hdiff : ((ε₂ - ε₁) / 2) * ‖x₂‖ ^ 2 ≤ ((ε₂ - ε₁) / 2) * ‖x₁‖ ^ 2 := by linarith
  have hsq : ‖x₂‖ ^ 2 ≤ ‖x₁‖ ^ 2 :=
    le_of_mul_le_mul_left hdiff (div_pos (sub_pos.mpr hlt) two_pos)
  exact (sq_le_sq₀ (norm_nonneg x₂) (norm_nonneg x₁)).mp hsq

/-- The objective value `ε ↦ f (viscosityPoint f ε)` is monotone on `(0, ∞)`. -/
theorem apply_viscosityPoint_monotoneOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) : MonotoneOn (fun ε ↦ f (viscosityPoint f ε)) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  have hnorm := norm_viscosityPoint_antitoneOn hf hf_cont hε₁ hε₂ hle
  have h1 := isMinOn_univ_iff.mp
    (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε₁) (viscosityPoint f ε₂)
  simp only [tikhonovObjective_def] at h1
  have hsq : (ε₁ / 2) * ‖viscosityPoint f ε₂‖ ^ 2 ≤ (ε₁ / 2) * ‖viscosityPoint f ε₁‖ ^ 2 :=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm)
      (half_pos hε₁).le
  linarith

/-- The Tikhonov minimum value `ε ↦ tikhonovObjective f ε (viscosityPoint f ε)` is monotone on
`(0, ∞)`. -/
theorem tikhonovObjective_viscosityPoint_monotoneOn {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) :
    MonotoneOn (fun ε ↦ tikhonovObjective f ε (viscosityPoint f ε)) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  have h1 := isMinOn_univ_iff.mp
    (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hε₁) (viscosityPoint f ε₂)
  exact h1.trans (tikhonovObjective_le_of_le f hle _)

/-- **Fundamental subdifferential monotonicity inequality along the viscosity curve**:
for `0 < ε₁`, `0 < ε₂`, `ε₁ * ‖x₁ - x₂‖ ^ 2 ≤ (ε₂ - ε₁) * ⟪x₁ - x₂, x₂⟫` where
`x_i = viscosityPoint f ε_i`. -/
theorem mul_norm_viscosityPoint_sub_sq_le {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ε₁ * ‖viscosityPoint f ε₁ - viscosityPoint f ε₂‖ ^ 2 ≤
      (ε₂ - ε₁) * ⟪viscosityPoint f ε₁ - viscosityPoint f ε₂, viscosityPoint f ε₂⟫ := by
  set x₁ := viscosityPoint f ε₁
  set x₂ := viscosityPoint f ε₂
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H)
    (neg_smul_viscosityPoint_mem_subdifferential hf hf_cont hε₁)
    (neg_smul_viscosityPoint_mem_subdifferential hf hf_cont hε₂)
  simp only [innerₗ_apply_apply, inner_neg_right, real_inner_smul_right,
    neg_le_neg_iff] at hmono
  have hrew : x₂ - x₁ = -(x₁ - x₂) := by abel
  rw [hrew, inner_neg_left, inner_neg_left, mul_neg, mul_neg, neg_le_neg_iff] at hmono
  have hid : ε₂ * ⟪x₁ - x₂, x₂⟫ - ε₁ * ⟪x₁ - x₂, x₁⟫ =
      (ε₂ - ε₁) * ⟪x₁ - x₂, x₂⟫ - ε₁ * ‖x₁ - x₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right]
    ring
  linarith

/-- **Subdifferential Lipschitz bound along the viscosity curve (Lemma 1(i))**:
for convex continuous `f` and `0 < ε₁`, `0 < ε₂`,
`‖viscosityPoint f ε₁ - viscosityPoint f ε₂‖ ≤ (|ε₁ - ε₂| / ε₁) * ‖viscosityPoint f ε₂‖`. -/
theorem norm_viscosityPoint_sub_le {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ‖viscosityPoint f ε₁ - viscosityPoint f ε₂‖ ≤
      (|ε₁ - ε₂| / ε₁) * ‖viscosityPoint f ε₂‖ := by
  set x₁ := viscosityPoint f ε₁
  set x₂ := viscosityPoint f ε₂
  have hineq := mul_norm_viscosityPoint_sub_sq_le hf hf_cont hε₁ hε₂
  have hcs : (ε₂ - ε₁) * ⟪x₁ - x₂, x₂⟫ ≤ |ε₁ - ε₂| * ‖x₂‖ * ‖x₁ - x₂‖ := by
    calc (ε₂ - ε₁) * ⟪x₁ - x₂, x₂⟫
        ≤ |(ε₂ - ε₁) * ⟪x₁ - x₂, x₂⟫| := le_abs_self _
      _ = |ε₁ - ε₂| * |⟪x₁ - x₂, x₂⟫| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |ε₁ - ε₂| * (‖x₁ - x₂‖ * ‖x₂‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = |ε₁ - ε₂| * ‖x₂‖ * ‖x₁ - x₂‖ := by ring
  have hsq : ε₁ * ‖x₁ - x₂‖ ^ 2 ≤ (|ε₁ - ε₂| * ‖x₂‖) * ‖x₁ - x₂‖ := hineq.trans hcs
  by_cases h0 : ‖x₁ - x₂‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : ε₁ * ‖x₁ - x₂‖ ≤ |ε₁ - ε₂| * ‖x₂‖ :=
      le_of_mul_le_mul_right (by linarith [sq ‖x₁ - x₂‖]) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hε₁]
    linarith

/-- Sharp Lipschitz constant `(a⁻¹ * ‖viscosityPoint f a‖).toNNReal` of `viscosityPoint f` on
`Set.Icc a b` for `0 < a`. -/
theorem lipschitzOnWith_viscosityPoint_Icc_sharp {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {a b : ℝ} (ha : 0 < a) :
    LipschitzOnWith (a⁻¹ * ‖viscosityPoint f a‖).toNNReal (viscosityPoint f) (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have hx0 : 0 < x := ha.trans_le hx.1
  have hy0 : 0 < y := ha.trans_le hy.1
  have hsub := norm_viscosityPoint_sub_le hf hf_cont hx0 hy0
  have hnorm_y : ‖viscosityPoint f y‖ ≤ ‖viscosityPoint f a‖ :=
    norm_viscosityPoint_antitoneOn hf hf_cont ha hy0 hy.1
  have hdiv : |x - y| / x ≤ a⁻¹ * |x - y| := by
    rw [div_eq_mul_inv, mul_comm |x - y|]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hx.1) (abs_nonneg _)
  calc ‖viscosityPoint f x - viscosityPoint f y‖
      ≤ (|x - y| / x) * ‖viscosityPoint f y‖ := hsub
    _ ≤ (a⁻¹ * |x - y|) * ‖viscosityPoint f a‖ :=
        mul_le_mul hdiv hnorm_y (norm_nonneg _) (by positivity)
    _ = a⁻¹ * ‖viscosityPoint f a‖ * |x - y| := by ring

/-- On every compact interval `[a, b]` with `0 < a ≤ b`, `viscosityPoint f` is Lipschitz with
constant `((b / a ^ 2) * ‖viscosityPoint f a‖).toNNReal`. -/
theorem lipschitzOnWith_viscosityPoint_Icc {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    LipschitzOnWith ((b / a ^ 2) * ‖viscosityPoint f a‖).toNNReal
      (viscosityPoint f) (Icc a b) := by
  refine (lipschitzOnWith_viscosityPoint_Icc_sharp hf hf_cont ha).weaken ?_
  refine Real.toNNReal_mono ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  rw [le_div_iff₀ ha2, sq, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  exact hab

/-- `viscosityPoint f` is locally Lipschitz continuous on `(0, ∞)`. -/
theorem locallyLipschitzOn_viscosityPoint_Ioi {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) : LocallyLipschitzOn (Ioi 0) (viscosityPoint f) := fun ε hε ↦ by
  have hε' : 0 < ε := hε
  refine ⟨((2 * ε / (ε / 2) ^ 2) * ‖viscosityPoint f (ε / 2)‖).toNNReal,
    Icc (ε / 2) (2 * ε), nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)),
    lipschitzOnWith_viscosityPoint_Icc hf hf_cont (half_pos hε') (by linarith)⟩

/-- `viscosityPoint f` is continuous on `(0, ∞)`. -/
theorem continuousOn_viscosityPoint_Ioi {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) : ContinuousOn (viscosityPoint f) (Ioi 0) :=
  (locallyLipschitzOn_viscosityPoint_Ioi hf hf_cont).continuousOn

/-- **Envelope theorem along the raw viscosity curve**: for convex continuous `f` and `0 < r`,
`u ↦ tikhonovObjective f u (viscosityPoint f u)` is differentiable at `r` with derivative
`(1 / 2) * ‖viscosityPoint f r‖ ^ 2`. -/
theorem hasDerivAt_tikhonovObjective_viscosityPoint_id {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u ↦ tikhonovObjective f u (viscosityPoint f u))
      ((1 / 2) * ‖viscosityPoint f r‖ ^ 2) r := by
  let g : ℝ → ℝ := fun u ↦ tikhonovObjective f u (viscosityPoint f u)
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : ContinuousAt (viscosityPoint f) r :=
    (continuousOn_viscosityPoint_Ioi hf hf_cont).continuousAt (Ioi_mem_nhds hr)
  have hlim : Tendsto (fun u ↦ ‖(1 / 2 : ℝ) * ‖viscosityPoint f u‖ ^ 2 -
      (1 / 2) * ‖viscosityPoint f r‖ ^ 2‖) (𝓝[≠] r) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp
      ((hcont.norm.pow 2).const_mul (1 / 2 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr), self_mem_nhdsWithin] with
    u (hu : 0 < u) (hne : u ≠ r)
  have hupper : g u - g r ≤ ((u - r) / 2) * ‖viscosityPoint f r‖ ^ 2 := by
    have h1 := isMinOn_univ_iff.mp
      (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hu) (viscosityPoint f r)
    simp only [g, tikhonovObjective_def] at h1 ⊢
    linarith
  have hlower : ((u - r) / 2) * ‖viscosityPoint f u‖ ^ 2 ≤ g u - g r := by
    have h2 := isMinOn_univ_iff.mp
      (isMinOn_tikhonovObjective_viscosityPoint hf hf_cont hr) (viscosityPoint f u)
    simp only [g, tikhonovObjective_def] at h2 ⊢
    linarith
  rw [slope_def_field, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub_neg : u - r < 0 := sub_neg.mpr hlt
    have h1 : (1 / 2 : ℝ) * ‖viscosityPoint f r‖ ^ 2 ≤ (g u - g r) / (u - r) := by
      rw [le_div_iff_of_neg hsub_neg]; linarith
    have h2 : (g u - g r) / (u - r) ≤ (1 / 2 : ℝ) * ‖viscosityPoint f u‖ ^ 2 := by
      rw [div_le_iff_of_neg hsub_neg]; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith
  · have hsub_pos : 0 < u - r := sub_pos.mpr hgt
    have h1 : (1 / 2 : ℝ) * ‖viscosityPoint f u‖ ^ 2 ≤ (g u - g r) / (u - r) := by
      rw [le_div_iff₀ hsub_pos]; linarith
    have h2 : (g u - g r) / (u - r) ≤ (1 / 2 : ℝ) * ‖viscosityPoint f r‖ ^ 2 := by
      rw [div_le_iff₀ hsub_pos]; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    linarith

/-- **Two-sided envelope theorem along a reparametrized viscosity curve**: if `0 < ε t` and
`HasDerivAt ε ε' t`, then
`HasDerivAt (fun u ↦ tikhonovObjective f (ε u) (viscosityPoint f (ε u)))
  ((1 / 2) * ε' * ‖viscosityPoint f (ε t)‖ ^ 2) t`. -/
theorem hasDerivAt_tikhonovObjective_viscosityPoint {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ → ℝ} {ε' t : ℝ} (hεpos : 0 < ε t)
    (hε : HasDerivAt ε ε' t) :
    HasDerivAt (fun u ↦ tikhonovObjective f (ε u) (viscosityPoint f (ε u)))
      ((1 / 2) * ε' * ‖viscosityPoint f (ε t)‖ ^ 2) t := by
  have hid := hasDerivAt_tikhonovObjective_viscosityPoint_id hf hf_cont hεpos
  simpa [Function.comp_def, mul_assoc, mul_comm ε'] using hid.comp t hε

/-- **Within-set envelope theorem along a reparametrized viscosity curve**: if `0 < ε t` and
`HasDerivWithinAt ε ε' s t`, then
`HasDerivWithinAt (fun u ↦ tikhonovObjective f (ε u) (viscosityPoint f (ε u)))
  ((1 / 2) * ε' * ‖viscosityPoint f (ε t)‖ ^ 2) s t`. -/
theorem hasDerivWithinAt_tikhonovObjective_viscosityPoint {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ → ℝ} {ε' t : ℝ} {s : Set ℝ} (hεpos : 0 < ε t)
    (hε : HasDerivWithinAt ε ε' s t) :
    HasDerivWithinAt (fun u ↦ tikhonovObjective f (ε u) (viscosityPoint f (ε u)))
      ((1 / 2) * ε' * ‖viscosityPoint f (ε t)‖ ^ 2) s t := by
  have hid := hasDerivAt_tikhonovObjective_viscosityPoint_id hf hf_cont hεpos
  simpa [Function.comp_def, mul_assoc, mul_comm ε'] using hid.comp_hasDerivWithinAt t hε

/-- **Viscosity-curve differential inequality (within-set right-neighborhood form)**: if
`s ∈ 𝓝[>] t` (for example `s = Ici t₀` with `t₀ ≤ t`), `0 < ε t`, `HasDerivWithinAt ε ε' s t`,
and `HasDerivWithinAt (fun u ↦ viscosityPoint f (ε u)) v s t`, then
`‖v‖ ^ 2 ≤ -(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫`. -/
theorem norm_sq_le_of_hasDerivWithinAt_viscosityPoint_comp {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ → ℝ} {ε' t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝[>] t)
    (hεpos : 0 < ε t) (hε : HasDerivWithinAt ε ε' s t) {v : H}
    (hx : HasDerivWithinAt (fun u ↦ viscosityPoint f (ε u)) v s t) :
    ‖v‖ ^ 2 ≤ -(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫ := by
  have hadd : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hadd.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun h hh ↦ by simpa using hh⟩
  have hle_s : 𝓝[>] t ≤ 𝓝[s] t := nhdsWithin_le_of_mem hs
  have hnot : ({t}ᶜ : Set ℝ) ∈ 𝓝[>] t :=
    mem_of_superset self_mem_nhdsWithin fun _ (hz : t < _) ↦
      mem_compl_singleton_iff.mpr (ne_of_gt hz)
  have hle_sdiff : 𝓝[>] t ≤ 𝓝[s \ {t}] t := by
    rw [sdiff_eq]
    exact nhdsWithin_le_of_mem (inter_mem hs hnot)
  have hε_cont : Tendsto (fun h : ℝ ↦ ε (t + h)) (𝓝[>] 0) (𝓝 (ε t)) :=
    (hε.continuousWithinAt.tendsto.mono_left hle_s).comp hshift
  have hε_pos_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < ε (t + h) :=
    hε_cont.eventually (Ioi_mem_nhds hεpos)
  have hε_slope : Tendsto (fun h : ℝ ↦ (ε (t + h) - ε t) / h) (𝓝[>] 0) (𝓝 ε') := by
    have h0 := ((hasDerivWithinAt_iff_tendsto_slope.mp hε).mono_left hle_sdiff).comp hshift
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp [slope_def_field, add_sub_cancel_left]
  have hx_slope : Tendsto (fun h : ℝ ↦ h⁻¹ • (viscosityPoint f (ε (t + h)) -
      viscosityPoint f (ε t))) (𝓝[>] 0) (𝓝 v) := by
    have h0 := ((hasDerivWithinAt_iff_tendsto_slope.mp hx).mono_left hle_sdiff).comp hshift
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope_def_module, add_sub_cancel_left]
  have hx_cont : Tendsto (fun h : ℝ ↦ viscosityPoint f (ε (t + h))) (𝓝[>] 0)
      (𝓝 (viscosityPoint f (ε t))) :=
    ((continuousOn_viscosityPoint_Ioi hf hf_cont).continuousAt (Ioi_mem_nhds hεpos)).tendsto.comp
      hε_cont
  have hlhs_lim : Tendsto (fun h : ℝ ↦ ε t * ‖h⁻¹ • (viscosityPoint f (ε (t + h)) -
      viscosityPoint f (ε t))‖ ^ 2) (𝓝[>] 0) (𝓝 (ε t * ‖v‖ ^ 2)) :=
    tendsto_const_nhds.mul (hx_slope.norm.pow 2)
  have hrhs_lim : Tendsto (fun h : ℝ ↦ -((ε (t + h) - ε t) / h) *
      ⟪h⁻¹ • (viscosityPoint f (ε (t + h)) - viscosityPoint f (ε t)),
        viscosityPoint f (ε (t + h))⟫) (𝓝[>] 0)
      (𝓝 (-ε' * ⟪v, viscosityPoint f (ε t)⟫)) :=
    hε_slope.neg.mul (hx_slope.inner hx_cont)
  have hev_ineq : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ε t * ‖h⁻¹ • (viscosityPoint f (ε (t + h)) - viscosityPoint f (ε t))‖ ^ 2 ≤
        -((ε (t + h) - ε t) / h) *
          ⟪h⁻¹ • (viscosityPoint f (ε (t + h)) - viscosityPoint f (ε t)),
            viscosityPoint f (ε (t + h))⟫ := by
    filter_upwards [self_mem_nhdsWithin, hε_pos_ev] with h (hh : 0 < h) hεh
    have hineq := mul_norm_viscosityPoint_sub_sq_le hf hf_cont hεpos hεh
    set x₁ := viscosityPoint f (ε t)
    set x₂ := viscosityPoint f (ε (t + h))
    have hneg : x₁ - x₂ = -(x₂ - x₁) := by abel
    rw [hneg, norm_neg, inner_neg_left] at hineq
    have hdiv := div_le_div_of_nonneg_right hineq (sq_nonneg h)
    have hL : (ε t * ‖x₂ - x₁‖ ^ 2) / h ^ 2 = ε t * ‖h⁻¹ • (x₂ - x₁)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), mul_pow]
      field_simp
    have hR : ((ε (t + h) - ε t) * -⟪x₂ - x₁, x₂⟫) / h ^ 2 =
        -((ε (t + h) - ε t) / h) * ⟪h⁻¹ • (x₂ - x₁), x₂⟫ := by
      rw [real_inner_smul_left]
      field_simp
    linarith
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_ineq
  have hdiv := div_le_div_of_nonneg_right hlim_ineq hεpos.le
  have hε0 : ε t ≠ 0 := hεpos.ne'
  calc ‖v‖ ^ 2 = (ε t * ‖v‖ ^ 2) / ε t := by field_simp
    _ ≤ (-ε' * ⟪v, viscosityPoint f (ε t)⟫) / ε t := hdiv
    _ = -(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫ := by ring

/-- **Viscosity-curve differential inequality (two-sided `HasDerivAt` form, Lemma 1(ii))**: if
`0 < ε t`, `HasDerivAt ε ε' t`, and `HasDerivAt (fun s ↦ viscosityPoint f (ε s)) v t`, then
`‖v‖ ^ 2 ≤ -(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫`. -/
theorem norm_sq_le_of_hasDerivAt_viscosityPoint_comp {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ → ℝ} {ε' t : ℝ} (hεpos : 0 < ε t) (hε : HasDerivAt ε ε' t)
    {v : H} (hx : HasDerivAt (fun s ↦ viscosityPoint f (ε s)) v t) :
    ‖v‖ ^ 2 ≤ -(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫ :=
  norm_sq_le_of_hasDerivWithinAt_viscosityPoint_comp hf hf_cont univ_mem hεpos
    hε.hasDerivWithinAt hx.hasDerivWithinAt

/-- General Cauchy–Schwarz derivative norm bound along a viscosity curve:
`‖v‖ ≤ (|ε'| / ε t) * ‖viscosityPoint f (ε t)‖`. -/
theorem norm_le_abs_div_mul_norm_of_hasDerivAt_viscosityPoint_comp {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) (hf_cont : Continuous f) {ε : ℝ → ℝ} {ε' t : ℝ} (hεpos : 0 < ε t)
    (hε : HasDerivAt ε ε' t) {v : H} (hx : HasDerivAt (fun s ↦ viscosityPoint f (ε s)) v t) :
    ‖v‖ ≤ (|ε'| / ε t) * ‖viscosityPoint f (ε t)‖ := by
  have hineq := norm_sq_le_of_hasDerivAt_viscosityPoint_comp hf hf_cont hεpos hε hx
  have hcs : -(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫ ≤
      (|ε'| / ε t) * ‖viscosityPoint f (ε t)‖ * ‖v‖ := by
    calc -(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫
        ≤ |-(ε' / ε t) * ⟪v, viscosityPoint f (ε t)⟫| := le_abs_self _
      _ = (|ε'| / ε t) * |⟪v, viscosityPoint f (ε t)⟫| := by
          rw [abs_mul, abs_neg, abs_div, abs_of_pos hεpos]
      _ ≤ (|ε'| / ε t) * (‖v‖ * ‖viscosityPoint f (ε t)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = (|ε'| / ε t) * ‖viscosityPoint f (ε t)‖ * ‖v‖ := by ring
  have hsq : ‖v‖ ^ 2 ≤ (|ε'| / ε t) * ‖viscosityPoint f (ε t)‖ * ‖v‖ := hineq.trans hcs
  by_cases h0 : ‖v‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by linarith [sq ‖v‖]) hpos

/-- Nonincreasing-schedule derivative norm bound (`ε' ≤ 0`):
`‖v‖ ≤ (-ε' / ε t) * ‖viscosityPoint f (ε t)‖`. -/
theorem norm_le_neg_div_mul_norm_of_hasDerivAt_viscosityPoint_comp {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) (hf_cont : Continuous f) {ε : ℝ → ℝ} {ε' t : ℝ} (hεpos : 0 < ε t)
    (hε' : ε' ≤ 0) (hε : HasDerivAt ε ε' t) {v : H}
    (hx : HasDerivAt (fun s ↦ viscosityPoint f (ε s)) v t) :
    ‖v‖ ≤ (-ε' / ε t) * ‖viscosityPoint f (ε t)‖ := by
  have h := norm_le_abs_div_mul_norm_of_hasDerivAt_viscosityPoint_comp hf hf_cont hεpos hε hx
  rwa [abs_of_nonpos hε'] at h

/-- **Energy dissipation identity along differentiable viscosity curves**: if `0 < ε t`,
`HasDerivAt ε ε' t`, and `HasDerivAt (fun s ↦ viscosityPoint f (ε s)) v t`, then
`HasDerivAt (fun s ↦ f (viscosityPoint f (ε s))) (-ε t * ⟪v, viscosityPoint f (ε t)⟫) t`. -/
theorem hasDerivAt_apply_viscosityPoint_comp {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {ε : ℝ → ℝ} {ε' t : ℝ} (hεpos : 0 < ε t)
    (hε : HasDerivAt ε ε' t) {v : H}
    (hx : HasDerivAt (fun s ↦ viscosityPoint f (ε s)) v t) :
    HasDerivAt (fun s ↦ f (viscosityPoint f (ε s)))
      (-ε t * ⟪v, viscosityPoint f (ε t)⟫) t := by
  have hobj := hasDerivAt_tikhonovObjective_viscosityPoint hf hf_cont hεpos hε
  have hpen : HasDerivAt (fun s ↦ (ε s / 2) * ‖viscosityPoint f (ε s)‖ ^ 2)
      ((ε' / 2) * ‖viscosityPoint f (ε t)‖ ^ 2 +
        (ε t / 2) * (2 * ⟪viscosityPoint f (ε t), v⟫)) t :=
    (hε.div_const 2).mul hx.norm_sq
  have hsub : HasDerivAt (fun s ↦ f (viscosityPoint f (ε s)))
      ((1 / 2) * ε' * ‖viscosityPoint f (ε t)‖ ^ 2 -
        ((ε' / 2) * ‖viscosityPoint f (ε t)‖ ^ 2 +
          (ε t / 2) * (2 * ⟪viscosityPoint f (ε t), v⟫))) t :=
    (hobj.sub hpen).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [Pi.sub_apply, tikhonovObjective_def])
  convert hsub using 1
  rw [real_inner_comm (viscosityPoint f (ε t)) v]
  ring

end ViscosityCalculus

/-! ### Concrete witnesses and sharpness counterexamples -/

section Witnesses

private lemma convexOn_half_inner_sub_one_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : H) :
    ConvexOn ℝ univ (fun x : H ↦ (⟪v, x⟫ - 1) ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  dsimp only
  have hlin : ⟪v, s • x + t • y⟫ - 1 = s * (⟪v, x⟫ - 1) + t * (⟪v, y⟫ - 1) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc s * ⟪v, x⟫ + t * ⟪v, y⟫ - 1
        = s * ⟪v, x⟫ + t * ⟪v, y⟫ - (s + t) := by rw [hst]
      _ = s * (⟪v, x⟫ - 1) + t * (⟪v, y⟫ - 1) := by ring
  rw [hlin]
  set a : ℝ := ⟪v, x⟫ - 1
  set b : ℝ := ⟪v, y⟫ - 1
  have hid : (s + t) * (s * a ^ 2 + t * b ^ 2) - (s * a + t * b) ^ 2 = s * t * (a - b) ^ 2 := by
    ring
  rw [hst, one_mul] at hid
  have hnn : 0 ≤ s * t * (a - b) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

private lemma hasGradientAt_half_inner_sub_one_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v x : H) :
    HasGradientAt (fun z : H ↦ (⟪v, z⟫ - 1) ^ 2 / 2) ((⟪v, x⟫ - 1) • v) x := by
  have hlin : HasFDerivAt (fun z : H ↦ ⟪v, z⟫ - 1) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt.sub_const 1
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (⟪v, x⟫ - 1) (⟪v, x⟫ - 1) := by
    have h := (hasDerivAt_pow 2 (⟪v, x⟫ - 1)).div_const 2
    convert h using 1
    ring
  have hcomp := hsq.comp_hasFDerivAt x hlin
  change HasFDerivAt (fun z : H ↦ (⟪v, z⟫ - 1) ^ 2 / 2) ((⟪v, x⟫ - 1) • innerSL ℝ v) x at hcomp
  have hsmul : (⟪v, x⟫ - 1) • innerSL ℝ v = innerSL ℝ ((⟪v, x⟫ - 1) • v) :=
    (map_smul (innerSL ℝ) (⟪v, x⟫ - 1) v).symm
  rw [hsmul] at hcomp
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hcomp

/-- **Planar convex witness on `EuclideanSpace ℝ (Fin 2)`**: for
`f x = (x 0 + x 1 - 1) ^ 2 / 2`, the minimizer set is the affine line `x 0 + x 1 = 1`, the unique
minimum-norm minimizer is `x^* = (1 / 2, 1 / 2)`, every viscosity point has closed form
`viscosityPoint f ε = (2 + ε)⁻¹ • (1, 1)`, and `viscosityPoint f ε → x^*` as `ε → 0⁺`. -/
theorem planar_tikhonov_viscosity_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let f : H → ℝ := fun x ↦ (x 0 + x 1 - 1) ^ 2 / 2
    let a : H := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let xstar : H := (1 / 2 : ℝ) • a
    ConvexOn ℝ univ f ∧ Continuous f ∧
      (IsMinOn f univ xstar ∧ ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖) ∧
      (∀ ε : ℝ, 0 < ε → viscosityPoint f ε = (2 + ε)⁻¹ • a) ∧
      Tendsto (viscosityPoint f) (𝓝[>] 0) (𝓝 xstar) := by
  dsimp only
  let H := EuclideanSpace ℝ (Fin 2)
  let f : H → ℝ := fun x ↦ (x 0 + x 1 - 1) ^ 2 / 2
  let a : H := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let xstar : H := (1 / 2 : ℝ) • a
  have ha_inner (x : H) : ⟪a, x⟫ = x 0 + x 1 := by
    change ⟪WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), x⟫ = x 0 + x 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hf_eq : f = fun x : H ↦ (⟪a, x⟫ - 1) ^ 2 / 2 :=
    funext fun x ↦ by simp only [f, ha_inner]
  have ha_norm_sq : ‖a‖ ^ 2 = 2 := by
    change ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 = 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num
  have hf_conv : ConvexOn ℝ univ f := by
    rw [hf_eq]
    exact convexOn_half_inner_sub_one_sq a
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact (((innerSL ℝ a).continuous.sub continuous_const).pow 2).div_const 2
  have hxstar_val : f xstar = 0 := by
    rw [hf_eq]
    dsimp only
    have hax : ⟪a, xstar⟫ = 1 := by
      rw [show xstar = (1 / 2 : ℝ) • a from rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ha_norm_sq]
      norm_num
    rw [hax]
    norm_num
  have hxstar_min : IsMinOn f univ xstar := by
    rw [isMinOn_univ_iff]
    intro y
    rw [hxstar_val]
    dsimp only [f]
    positivity
  have hxstar_norm : ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖ := fun y hy ↦ by
    have hy0 : f y ≤ f xstar := isMinOn_univ_iff.mp hy xstar
    rw [hxstar_val] at hy0
    have hsum : y 0 + y 1 = 1 := by
      have hle : (y 0 + y 1 - 1) ^ 2 ≤ 0 := by dsimp only [f] at hy0; linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hynorm : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hxnorm : ‖xstar‖ ^ 2 = 1 / 2 := by
      rw [show xstar = (1 / 2 : ℝ) • a from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, ha_norm_sq]
      norm_num
    have hsq : ‖xstar‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (y 0 - y 1)]
    exact (sq_le_sq₀ (norm_nonneg xstar) (norm_nonneg y)).mp hsq
  have hvisc : ∀ ε : ℝ, 0 < ε → viscosityPoint f ε = (2 + ε)⁻¹ • a := fun ε hε ↦ by
    set p : H := (2 + ε)⁻¹ • a
    have hf_grad : HasGradientAt f ((⟪a, p⟫ - 1) • a) p := by
      rw [hf_eq]
      exact hasGradientAt_half_inner_sub_one_sq a p
    have hzero : (⟪a, p⟫ - 1) • a + ε • p = 0 := by
      have hap : ⟪a, p⟫ = (2 + ε)⁻¹ * 2 := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ha_norm_sq]
      rw [hap, show p = (2 + ε)⁻¹ • a from rfl, smul_smul, ← add_smul]
      have hcoef : (2 + ε)⁻¹ * 2 - 1 + ε * (2 + ε)⁻¹ = 0 := by
        have hpos : 2 + ε ≠ 0 := by linarith
        field_simp; ring
      rw [hcoef, zero_smul]
    exact (eq_viscosityPoint_of_hasGradientAt_add_smul_eq_zero hf_conv hf_cont hε
      hf_grad hzero).symm
  exact ⟨hf_conv, hf_cont, ⟨hxstar_min, hxstar_norm⟩, hvisc,
    tendsto_viscosityPoint_nhdsGT hf_conv hf_cont hxstar_min hxstar_norm⟩

/-- **Infinite-dimensional `ℓ²(ℕ)` witness**: on `H = lp (fun _ : ℕ ↦ ℝ) 2`, which is not
finite-dimensional, the degenerate convex functional `f x = (x 0 - 1) ^ 2 / 2` has an
infinite-dimensional hyperplane of minimizers `{x | x 0 = 1}` with unique minimum-norm minimizer
`x^* = lp.single 2 0 1`, explicit viscosity points `viscosityPoint f ε = (1 + ε)⁻¹ • x^*`
satisfying `‖viscosityPoint f ε‖ ≤ ‖x^*‖`, and `Tendsto (viscosityPoint f) (𝓝[>] 0) (𝓝 x^*)`. -/
theorem lp_two_tikhonov_viscosity_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let f : H → ℝ := fun x ↦ (x 0 - 1) ^ 2 / 2
    let xstar : H := lp.single 2 0 (1 : ℝ)
    ¬ FiniteDimensional ℝ H ∧
      ConvexOn ℝ univ f ∧ Continuous f ∧
      (IsMinOn f univ xstar ∧ ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖) ∧
      (∀ ε : ℝ, 0 < ε →
        viscosityPoint f ε = (1 + ε)⁻¹ • xstar ∧ ‖viscosityPoint f ε‖ ≤ ‖xstar‖) ∧
      Tendsto (viscosityPoint f) (𝓝[>] 0) (𝓝 xstar) := by
  dsimp only
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let f : H → ℝ := fun x ↦ (x 0 - 1) ^ 2 / 2
  let xstar : H := lp.single 2 0 (1 : ℝ)
  have hnot_fd : ¬ FiniteDimensional ℝ H := by
    intro hfd
    have hli : LinearIndependent ℝ (fun i : ℕ ↦ (lp.single 2 i (1 : ℝ) : H)) := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have h0 : ((∑ j ∈ s, g j • (lp.single 2 j (1 : ℝ) : H) : H) : ℕ → ℝ) i = 0 := by
        rw [hg]; rfl
      rw [FunLike.coe_sum, Finset.sum_apply] at h0
      have hsum : (∑ j ∈ s, ((g j • (lp.single 2 j (1 : ℝ) : H) : H) : ℕ → ℝ) i) = g i := by
        rw [Finset.sum_eq_single i]
        · simp [lp.single_apply]
        · intro j _ hji
          simp [lp.single_apply, hji.symm]
        · intro hi_not
          exact absurd hi hi_not
      linarith
    exact Infinite.not_finite hli.finite
  have hxstar_inner (x : H) : ⟪xstar, x⟫ = x 0 := by
    simpa [xstar] using lp.inner_single_left (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) 0 (1 : ℝ) x
  have hf_eq : f = fun x : H ↦ (⟪xstar, x⟫ - 1) ^ 2 / 2 :=
    funext fun x ↦ by simp only [f, hxstar_inner]
  have hxstar_norm : ‖xstar‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have hf_conv : ConvexOn ℝ univ f := by
    rw [hf_eq]
    exact convexOn_half_inner_sub_one_sq xstar
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact (((innerSL ℝ xstar).continuous.sub continuous_const).pow 2).div_const 2
  have hxstar_val : f xstar = 0 := by
    have hx0 : xstar 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    simp [f, hx0]
  have hxstar_min : IsMinOn f univ xstar := by
    rw [isMinOn_univ_iff]
    intro y
    rw [hxstar_val]
    dsimp only [f]
    positivity
  have hxstar_minnorm : ∀ y, IsMinOn f univ y → ‖xstar‖ ≤ ‖y‖ := fun y hy ↦ by
    have hy0 : f y ≤ 0 := hxstar_val ▸ isMinOn_univ_iff.mp hy xstar
    have hy_coord : y 0 = 1 := by
      have hle : (y 0 - 1) ^ 2 ≤ 0 := by dsimp only [f] at hy0; linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    calc ‖xstar‖ = 1 := hxstar_norm
      _ = ⟪xstar, y⟫ := by rw [hxstar_inner, hy_coord]
      _ ≤ ‖xstar‖ * ‖y‖ := real_inner_le_norm xstar y
      _ = ‖y‖ := by rw [hxstar_norm, one_mul]
  have hvisc : ∀ ε : ℝ, 0 < ε →
      viscosityPoint f ε = (1 + ε)⁻¹ • xstar ∧ ‖viscosityPoint f ε‖ ≤ ‖xstar‖ := fun ε hε ↦ by
    set p : H := (1 + ε)⁻¹ • xstar
    have hf_grad : HasGradientAt f ((⟪xstar, p⟫ - 1) • xstar) p := by
      rw [hf_eq]
      exact hasGradientAt_half_inner_sub_one_sq xstar p
    have hzero : (⟪xstar, p⟫ - 1) • xstar + ε • p = 0 := by
      have hxp : ⟪xstar, p⟫ = (1 + ε)⁻¹ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hxstar_norm]; ring
      rw [hxp, show p = (1 + ε)⁻¹ • xstar from rfl, smul_smul, ← add_smul]
      have hcoef : (1 + ε)⁻¹ - 1 + ε * (1 + ε)⁻¹ = 0 := by
        have hpos : 1 + ε ≠ 0 := by linarith
        field_simp; ring
      rw [hcoef, zero_smul]
    have hp := (eq_viscosityPoint_of_hasGradientAt_add_smul_eq_zero hf_conv hf_cont hε
      hf_grad hzero).symm
    exact ⟨hp, norm_viscosityPoint_le_of_isMinOn hf_conv hf_cont hε hxstar_min⟩
  exact ⟨hnot_fd, hf_conv, hf_cont, ⟨hxstar_min, hxstar_minnorm⟩, hvisc,
    tendsto_viscosityPoint_nhdsGT hf_conv hf_cont hxstar_min hxstar_minnorm⟩

/-- **Non-coercive linear divergence witness**: for `id : ℝ → ℝ`, the minimizer set is empty,
`viscosityPoint id ε = -ε⁻¹` for every `0 < ε`, and `‖viscosityPoint id ε‖ → ∞` as `ε → 0⁺`. -/
theorem linear_noncoercive_viscosity_divergence_witness :
    ConvexOn ℝ univ (id : ℝ → ℝ) ∧ Continuous (id : ℝ → ℝ) ∧
      {x : ℝ | IsMinOn id univ x} = ∅ ∧
      (∀ ε : ℝ, 0 < ε → viscosityPoint id ε = -ε⁻¹) ∧
      Tendsto (fun ε : ℝ ↦ ‖viscosityPoint id ε‖) (𝓝[>] 0) atTop := by
  have hconv : ConvexOn ℝ univ (id : ℝ → ℝ) := convexOn_id convex_univ
  have hempty : {x : ℝ | IsMinOn id univ x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, isMinOn_univ_iff, id_eq, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨x - 1, by linarith⟩
  have hvisc : ∀ ε : ℝ, 0 < ε → viscosityPoint id ε = -ε⁻¹ := fun ε hε ↦ by
    have hgrad : HasGradientAt (id : ℝ → ℝ) 1 (-ε⁻¹) := (hasDerivAt_id (-ε⁻¹)).hasGradientAt'
    have hzero : (1 : ℝ) + ε • (-ε⁻¹) = 0 := by
      simp only [smul_eq_mul, mul_neg, mul_inv_cancel₀ hε.ne', add_neg_cancel]
    exact (eq_viscosityPoint_of_hasGradientAt_add_smul_eq_zero hconv continuous_id hε
      hgrad hzero).symm
  have hdiv : Tendsto (fun ε : ℝ ↦ ‖viscosityPoint id ε‖) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hvisc ε hε, norm_neg, Real.norm_of_nonneg (inv_pos.mpr hε).le]
  exact ⟨hconv, continuous_id, hempty, hvisc, hdiv⟩

/-- **Bounded-below non-coercive divergence witness**: `f x = Real.exp (-x)` on `ℝ` is convex,
continuous, and bounded below (`0 ≤ f x`), yet has empty global minimizer set and satisfies
`‖viscosityPoint f ε‖ → ∞` as `ε → 0⁺`. -/
theorem exp_neg_noncoercive_viscosity_divergence_witness :
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
    ConvexOn ℝ univ f ∧ Continuous f ∧ (∀ x : ℝ, 0 ≤ f x) ∧
      {x : ℝ | IsMinOn f univ x} = ∅ ∧
      Tendsto (fun ε : ℝ ↦ ‖viscosityPoint f ε‖) (𝓝[>] 0) atTop := by
  dsimp only
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hf_conv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcomb : -(a • x + b • y) = a • (-x) + b • (-y) := by simp only [smul_eq_mul]; ring
    dsimp only [f]
    rw [hcomb]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hf_cont : Continuous f := Real.continuous_exp.comp continuous_neg
  have hempty : {x : ℝ | IsMinOn f univ x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, isMinOn_univ_iff, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨x + 1, Real.exp_lt_exp.mpr (by linarith)⟩
  have hdiv : Tendsto (fun ε : ℝ ↦ ‖viscosityPoint f ε‖) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro b
    set R : ℝ := max b 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB : 0 < R * Real.exp R := mul_pos hR (Real.exp_pos R)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hB))] with
        ε (hε : 0 < ε) (hε_lt : ε < (R * Real.exp R)⁻¹)
    set x := viscosityPoint f ε
    have hderiv : HasDerivAt f (-Real.exp (-x)) x := by
      change HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-x)) x
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      simpa [Function.comp_def] using h
    have hgrad := add_smul_viscosityPoint_eq_zero_of_hasGradientAt hf_conv hf_cont hε
      hderiv.hasGradientAt'
    simp only [smul_eq_mul] at hgrad
    have hx_eq : ε * x = Real.exp (-x) := by linarith
    have hx_pos : 0 < x := by
      have hprod : 0 < ε * x := hx_eq ▸ Real.exp_pos (-x)
      exact pos_of_mul_pos_right hprod hε.le
    have hmul_eq : x * Real.exp x = ε⁻¹ := by
      have h1 : ε * (x * Real.exp x) = Real.exp (-x) * Real.exp x := by
        calc ε * (x * Real.exp x) = (ε * x) * Real.exp x := by ring
          _ = Real.exp (-x) * Real.exp x := by rw [hx_eq]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      have h2 := congrArg (fun z : ℝ ↦ ε⁻¹ * z) h1
      simpa [← mul_assoc, inv_mul_cancel₀ hε.ne'] using h2
    have hx_ge : R ≤ x := by
      by_contra hlt
      push Not at hlt
      have hle1 : x * Real.exp x ≤ R * Real.exp R :=
        mul_le_mul hlt.le (Real.exp_le_exp.mpr hlt.le) (Real.exp_pos x).le hR.le
      have hlt2 : R * Real.exp R < ε⁻¹ := by
        simpa [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hB) hε).mpr hε_lt
      linarith
    calc b ≤ R := le_max_left _ _
      _ ≤ x := hx_ge
      _ ≤ |x| := le_abs_self x
      _ = ‖x‖ := (Real.norm_eq_abs x).symm
  exact ⟨hf_conv, hf_cont, fun x ↦ (Real.exp_pos (-x)).le, hempty, hdiv⟩

end Witnesses

end VariationalAnalysis

end
