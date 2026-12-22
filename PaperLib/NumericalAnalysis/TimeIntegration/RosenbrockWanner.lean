/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Normed

/-!
# Linearly Implicit Rosenbrock–Wanner Methods for Differential–Algebraic Equations

Banach-space and finite-dimensional matrix theory for embedded $s$-stage linearly implicit
Rosenbrock–Wanner time integrators applied to differential–algebraic equations (DAEs)
$M y'(t) = F(y(t), t)$:

1. **Embedded $s$-stage Rosenbrock–Wanner tableaux (`RosenbrockWannerTableau`)**: strict
   lower-triangular evaluation coefficients $\alpha$, constant-diagonal lower-triangular
   linearization coefficients $\gamma$, primary and embedded quadrature updates, and linear-map
   equivariance over arbitrary real modules.
2. **Banach-space stage equations and linear invariant preservation**: stage evaluation states
   `stageState`, stage evaluation times `stageTime`, general continuous-linear-operator stage
   equations `IsStageSol`, derivative annihilation under strong-dual orthogonality on open subsets
   of $E \times \mathbb{R}$, and exact preservation of linear invariants $\varphi(M y)$ across all
   stages, the primary update, and the embedded update.
3. **Finite-dimensional matrix DAE specialization and unique stage solvability**: coordinate matrix
   stage equations `IsMatrixStageSol`, equivalence with `IsStageSol`, dot-product linear-invariant
   preservation, recursive matrix stage solver `matrixStages`, and unique solvability
   `existsUnique_isMatrixStageSol` under nonsingularity of the common stage matrix
   $M - \gamma_0 \Delta t \, J_y$.
4. **Neumann-series and index-one block-DAE Schur-complement solvability**: consistent matrix-norm
   Neumann-series invertibility (`isUnit_one_sub_of_norm_lt_one_matrix`,
   `isUnit_one_sub_smul_of_norm_lt_one`, `exists_pos_forall_isUnit_one_sub_smul`), the block
   Rosenbrock stage matrix `indexOneDAERosenbrockMatrix` for semi-explicit index-one DAEs, exact
   Schur-complement invertibility equivalence `isUnit_indexOneDAERosenbrockMatrix_iff`, and explicit
   and asymptotic step-size solvability thresholds.
5. **Non-vacuity and sharpness witnesses**: the $1$-stage Rosenbrock–Euler tableau
   `rosenbrockEulerTableau`, non-triviality separation against `zeroTableau`, concrete linear
   invariant preservation on $\mathbb{R}^2$, and a sharpness counterexample showing failure of
   quadratic invariant conservation on the planar harmonic oscillator.

## Main declarations

- `NumericalAnalysis.RosenbrockWannerTableau`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsStrictlyLowerAlpha`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsLowerGammaWithDiag`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsLinearlyImplicit`,
  `NumericalAnalysis.RosenbrockWannerTableau.update`,
  `NumericalAnalysis.RosenbrockWannerTableau.embeddedUpdate`.
- `NumericalAnalysis.RosenbrockWannerTableau.stageState`,
  `NumericalAnalysis.RosenbrockWannerTableau.stageTime`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsStageSol`,
  `NumericalAnalysis.strongDual_comp_fderiv_eq_zero`, `NumericalAnalysis.strongDual_deriv_eq_zero`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsStageSol.invariant_stage_of_orthog`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsStageSol.invariant_stage`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsStageSol.invariant_update`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsStageSol.invariant_embeddedUpdate`.
- `NumericalAnalysis.RosenbrockWannerTableau.IsMatrixStageSol`,
  `NumericalAnalysis.RosenbrockWannerTableau.isMatrixStageSol_iff_isStageSol`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsMatrixStageSol.dotProduct_mulVec_stage`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsMatrixStageSol.dotProduct_mulVec_update`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsMatrixStageSol.dotProduct_mulVec_embeddedUpdate`,
  `NumericalAnalysis.RosenbrockWannerTableau.matrixStages`,
  `NumericalAnalysis.RosenbrockWannerTableau.existsUnique_isMatrixStageSol`.
- `NumericalAnalysis.isUnit_one_sub_of_norm_lt_one_matrix`,
  `NumericalAnalysis.isUnit_one_sub_smul_of_norm_lt_one`,
  `NumericalAnalysis.exists_pos_forall_isUnit_one_sub_smul`,
  `NumericalAnalysis.indexOneDAERosenbrockMatrix`,
  `NumericalAnalysis.isUnit_indexOneDAERosenbrockMatrix_iff`,
  `NumericalAnalysis.isUnit_indexOneDAERosenbrockMatrix_of_norm_lt_one`,
  `NumericalAnalysis.exists_pos_forall_isUnit_indexOneDAERosenbrockMatrix`.
- `NumericalAnalysis.RosenbrockWannerTableau.rosenbrockEulerTableau`,
  `NumericalAnalysis.RosenbrockWannerTableau.zeroTableau`,
  `NumericalAnalysis.exists_linearInvariant_preserved_fin_two`,
  `NumericalAnalysis.harmonicOscillator_quadratic_invariant_not_preserved`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace NumericalAnalysis

/-! ### 1. Embedded $s$-Stage Rosenbrock–Wanner Tableaux -/

/-- Embedded `s`-stage Rosenbrock–Wanner tableau consisting of stage-evaluation coefficients
`alpha`, stage-linearization coefficients `gamma`, primary quadrature weights `b`, and embedded
quadrature weights `bHat`. -/
@[ext]
structure RosenbrockWannerTableau (s : ℕ) where
  /-- Stage-evaluation coefficient matrix `α ∈ ℝ^{s × s}`. -/
  alpha : Matrix (Fin s) (Fin s) ℝ
  /-- Stage-linearization coefficient matrix `γ ∈ ℝ^{s × s}`. -/
  gamma : Matrix (Fin s) (Fin s) ℝ
  /-- Primary step quadrature weights `b ∈ ℝ^s`. -/
  b : Fin s → ℝ
  /-- Embedded companion quadrature weights `b̂ ∈ ℝ^s` for step-size control. -/
  bHat : Fin s → ℝ

namespace RosenbrockWannerTableau

section StructurePredicates
variable {s : ℕ}

/-- `T.IsStrictlyLowerAlpha` asserts that `T.alpha` is strictly lower triangular
(`T.alpha i j = 0` whenever `i ≤ j`), so each stage state depends only on earlier stages. -/
def IsStrictlyLowerAlpha (T : RosenbrockWannerTableau s) : Prop :=
  ∀ i j : Fin s, i ≤ j → T.alpha i j = 0

/-- Definitional unfolding of `IsStrictlyLowerAlpha`. -/
lemma isStrictlyLowerAlpha_def (T : RosenbrockWannerTableau s) :
    T.IsStrictlyLowerAlpha = ∀ i j : Fin s, i ≤ j → T.alpha i j = 0 := rfl

@[simp, grind =] lemma isStrictlyLowerAlpha_iff {T : RosenbrockWannerTableau s} :
    T.IsStrictlyLowerAlpha ↔ ∀ i j : Fin s, i ≤ j → T.alpha i j = 0 := Iff.rfl

/-- `T.IsLowerGammaWithDiag γ₀` asserts that `T.gamma` is lower triangular (`T.gamma i j = 0`
for `i < j`) with constant diagonal entry `γ₀` (`T.gamma i i = γ₀` for all `i`), allowing all
stages to share a single matrix factorization of `M - (γ₀ * dt) • J_y`. -/
def IsLowerGammaWithDiag (T : RosenbrockWannerTableau s) (γ₀ : ℝ) : Prop :=
  (∀ i j : Fin s, i < j → T.gamma i j = 0) ∧ ∀ i : Fin s, T.gamma i i = γ₀

/-- Definitional unfolding of `IsLowerGammaWithDiag`. -/
lemma isLowerGammaWithDiag_def (T : RosenbrockWannerTableau s) (γ₀ : ℝ) :
    T.IsLowerGammaWithDiag γ₀ =
      ((∀ i j : Fin s, i < j → T.gamma i j = 0) ∧ ∀ i : Fin s, T.gamma i i = γ₀) := rfl

@[simp, grind =] lemma isLowerGammaWithDiag_iff {T : RosenbrockWannerTableau s} {γ₀ : ℝ} :
    T.IsLowerGammaWithDiag γ₀ ↔
      (∀ i j : Fin s, i < j → T.gamma i j = 0) ∧ ∀ i : Fin s, T.gamma i i = γ₀ := Iff.rfl

/-- `T.IsLinearlyImplicit γ₀` asserts that `T` has strictly lower-triangular `alpha` and
lower-triangular `gamma` with nonzero constant diagonal `γ₀ ≠ 0`. -/
def IsLinearlyImplicit (T : RosenbrockWannerTableau s) (γ₀ : ℝ) : Prop :=
  T.IsStrictlyLowerAlpha ∧ T.IsLowerGammaWithDiag γ₀ ∧ γ₀ ≠ 0

/-- Definitional unfolding of `IsLinearlyImplicit`. -/
lemma isLinearlyImplicit_def (T : RosenbrockWannerTableau s) (γ₀ : ℝ) :
    T.IsLinearlyImplicit γ₀ =
      (T.IsStrictlyLowerAlpha ∧ T.IsLowerGammaWithDiag γ₀ ∧ γ₀ ≠ 0) := rfl

@[simp, grind =] lemma isLinearlyImplicit_iff {T : RosenbrockWannerTableau s} {γ₀ : ℝ} :
    T.IsLinearlyImplicit γ₀ ↔
      T.IsStrictlyLowerAlpha ∧ T.IsLowerGammaWithDiag γ₀ ∧ γ₀ ≠ 0 := Iff.rfl

end StructurePredicates

section Updates
variable {s : ℕ} {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Primary Rosenbrock–Wanner step update `y + ∑ i, T.b i • k i` over any real module `E`. -/
def update (T : RosenbrockWannerTableau s) (y : E) (k : Fin s → E) : E :=
  y + ∑ i : Fin s, T.b i • k i

/-- Definitional unfolding of `RosenbrockWannerTableau.update`. -/
lemma update_def (T : RosenbrockWannerTableau s) (y : E) (k : Fin s → E) :
    T.update y k = y + ∑ i : Fin s, T.b i • k i := rfl

@[simp, grind =] lemma update_zero_stages (T : RosenbrockWannerTableau 0) (y : E)
    (k : Fin 0 → E) : T.update y k = y := by simp [update]

@[simp, grind =] lemma update_zero_right (T : RosenbrockWannerTableau s) (y : E) :
    T.update y 0 = y := by simp [update]

/-- Linear-map equivariance of the primary Rosenbrock–Wanner update. -/
theorem map_update (T : RosenbrockWannerTableau s) (L : E →ₗ[ℝ] F) (y : E) (k : Fin s → E) :
    L (T.update y k) = T.update (L y) (fun i ↦ L (k i)) := by simp [update, map_sum]

/-- Embedded companion Rosenbrock–Wanner step update `y + ∑ i, T.bHat i • k i` over any real
module `E`. -/
def embeddedUpdate (T : RosenbrockWannerTableau s) (y : E) (k : Fin s → E) : E :=
  y + ∑ i : Fin s, T.bHat i • k i

/-- Definitional unfolding of `RosenbrockWannerTableau.embeddedUpdate`. -/
lemma embeddedUpdate_def (T : RosenbrockWannerTableau s) (y : E) (k : Fin s → E) :
    T.embeddedUpdate y k = y + ∑ i : Fin s, T.bHat i • k i := rfl

@[simp, grind =] lemma embeddedUpdate_zero_stages (T : RosenbrockWannerTableau 0) (y : E)
    (k : Fin 0 → E) : T.embeddedUpdate y k = y := by simp [embeddedUpdate]

@[simp, grind =] lemma embeddedUpdate_zero_right (T : RosenbrockWannerTableau s) (y : E) :
    T.embeddedUpdate y 0 = y := by simp [embeddedUpdate]

/-- Linear-map equivariance of the embedded Rosenbrock–Wanner update. -/
theorem map_embeddedUpdate (T : RosenbrockWannerTableau s) (L : E →ₗ[ℝ] F) (y : E)
    (k : Fin s → E) :
    L (T.embeddedUpdate y k) = T.embeddedUpdate (L y) (fun i ↦ L (k i)) := by
  simp [embeddedUpdate, map_sum]

/-- Stage evaluation state `y + ∑ j < i, T.alpha i j • k j` at stage `i`. -/
def stageState (T : RosenbrockWannerTableau s) (y : E) (k : Fin s → E) (i : Fin s) : E :=
  y + ∑ j ∈ Finset.univ.filter (· < i), T.alpha i j • k j

/-- Definitional unfolding of `RosenbrockWannerTableau.stageState`. -/
lemma stageState_def (T : RosenbrockWannerTableau s) (y : E) (k : Fin s → E) (i : Fin s) :
    T.stageState y k i = y + ∑ j ∈ Finset.univ.filter (· < i), T.alpha i j • k j := rfl

@[simp, grind =] lemma stageState_zero [NeZero s] (T : RosenbrockWannerTableau s) (y : E)
    (k : Fin s → E) : T.stageState y k 0 = y := by simp [stageState]

/-- Stage evaluation time `t + dt * ∑ j < i, T.alpha i j` at stage `i`. -/
def stageTime (T : RosenbrockWannerTableau s) (t dt : ℝ) (i : Fin s) : ℝ :=
  t + dt * ∑ j ∈ Finset.univ.filter (· < i), T.alpha i j

/-- Definitional unfolding of `RosenbrockWannerTableau.stageTime`. -/
lemma stageTime_def (T : RosenbrockWannerTableau s) (t dt : ℝ) (i : Fin s) :
    T.stageTime t dt i = t + dt * ∑ j ∈ Finset.univ.filter (· < i), T.alpha i j := rfl

@[simp, grind =] lemma stageTime_zero [NeZero s] (T : RosenbrockWannerTableau s) (t dt : ℝ) :
    T.stageTime t dt 0 = t := by simp [stageTime]

@[simp, grind =] lemma stageTime_zero_step (T : RosenbrockWannerTableau s) (t : ℝ) (i : Fin s) :
    T.stageTime t 0 i = t := by simp [stageTime]

end Updates

end RosenbrockWannerTableau

/-! ### 2. Banach-Space Stage Equations and Linear Invariant Preservation -/

section DerivativeAnnihilation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a continuous linear functional `φ : StrongDual ℝ E` annihilates `F` throughout an open
neighborhood `U ⊆ E × ℝ` of `(y, t)` and `z ↦ F z t` has Fréchet derivative `J_y` at `y`,
then `φ.comp J_y = 0`. -/
theorem strongDual_comp_fderiv_eq_zero {U : Set (E × ℝ)} (hU : IsOpen U) {y : E} {t : ℝ}
    (hyt : (y, t) ∈ U) (φ : StrongDual ℝ E) {F : E → ℝ → E}
    (hF : ∀ p ∈ U, φ (F p.1 p.2) = 0) {J_y : E →L[ℝ] E}
    (hJ_y : HasFDerivAt (fun z ↦ F z t) J_y y) :
    φ.comp J_y = 0 := by
  have hcomp : HasFDerivAt (fun z ↦ φ (F z t)) (φ.comp J_y) y := φ.hasFDerivAt.comp y hJ_y
  have hev : (fun z ↦ φ (F z t)) =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
    have hpre : IsOpen ((fun z : E ↦ (z, t)) ⁻¹' U) :=
      hU.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hpre.mem_nhds hyt] with z hz
    exact hF (z, t) hz
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0 : ℝ) y)

/-- If a continuous linear functional `φ : StrongDual ℝ E` annihilates `F` throughout an open
neighborhood `U ⊆ E × ℝ` of `(y, t)` and `τ ↦ F y τ` has time derivative `J_t` at `t`, then
`φ J_t = 0`. -/
theorem strongDual_deriv_eq_zero {U : Set (E × ℝ)} (hU : IsOpen U) {y : E} {t : ℝ}
    (hyt : (y, t) ∈ U) (φ : StrongDual ℝ E) {F : E → ℝ → E}
    (hF : ∀ p ∈ U, φ (F p.1 p.2) = 0) {J_t : E}
    (hJ_t : HasDerivAt (fun τ ↦ F y τ) J_t t) :
    φ J_t = 0 := by
  have hcomp : HasDerivAt (fun τ ↦ φ (F y τ)) (φ J_t) t :=
    φ.hasFDerivAt.comp_hasDerivAt t hJ_t
  have hev : (fun τ ↦ φ (F y τ)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    have hpre : IsOpen ((fun τ : ℝ ↦ (y, τ)) ⁻¹' U) :=
      hU.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hpre.mem_nhds hyt] with τ hτ
    exact hF (y, τ) hτ
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t (0 : ℝ))

end DerivativeAnnihilation

namespace RosenbrockWannerTableau

section BanachStages
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `T.IsStageSol M F J_y J_t y t dt k` asserts that the stage tuple `k : Fin s → E` satisfies the
linearly implicit Rosenbrock–Wanner stage equations for the DAE `M y'(t) = F(y(t), t)` on a normed
space `E` with operator `M : E →L[ℝ] E`, spatial linearization `J_y : E →L[ℝ] E`, and time
linearization `J_t : E`. -/
def IsStageSol (T : RosenbrockWannerTableau s) (M : E →L[ℝ] E) (F : E → ℝ → E)
    (J_y : E →L[ℝ] E) (J_t : E) (y : E) (t dt : ℝ) (k : Fin s → E) : Prop :=
  ∀ i : Fin s,
    M (k i) - (T.gamma i i * dt) • J_y (k i) =
      dt • F (T.stageState y k i) (T.stageTime t dt i) +
        dt • J_y (∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • k j) +
        (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t

/-- Definitional unfolding of `RosenbrockWannerTableau.IsStageSol`. -/
lemma isStageSol_def (T : RosenbrockWannerTableau s) (M : E →L[ℝ] E) (F : E → ℝ → E)
    (J_y : E →L[ℝ] E) (J_t : E) (y : E) (t dt : ℝ) (k : Fin s → E) :
    T.IsStageSol M F J_y J_t y t dt k =
      ∀ i : Fin s,
        M (k i) - (T.gamma i i * dt) • J_y (k i) =
          dt • F (T.stageState y k i) (T.stageTime t dt i) +
            dt • J_y (∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • k j) +
            (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t := rfl

@[simp, grind =] lemma isStageSol_iff {T : RosenbrockWannerTableau s} {M : E →L[ℝ] E}
    {F : E → ℝ → E} {J_y : E →L[ℝ] E} {J_t : E} {y : E} {t dt : ℝ} {k : Fin s → E} :
    T.IsStageSol M F J_y J_t y t dt k ↔
      ∀ i : Fin s,
        M (k i) - (T.gamma i i * dt) • J_y (k i) =
          dt • F (T.stageState y k i) (T.stageTime t dt i) +
            dt • J_y (∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • k j) +
            (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t := Iff.rfl

/-- **Algebraic stage linear-invariant preservation**: if a linear functional `φ` annihilates all
stage vector-field evaluations `F (T.stageState y k i) (T.stageTime t dt i)`, the spatial
linearization `J_y`, and the temporal linearization `J_t` (including W-methods with inexact
Jacobians contained in `ker φ`), then `φ (M (k i)) = 0` for every stage `i`. -/
theorem IsStageSol.invariant_stage_of_orthog {T : RosenbrockWannerTableau s} {M : E →L[ℝ] E}
    {F : E → ℝ → E} {J_y : E →L[ℝ] E} {J_t : E} {y : E} {t dt : ℝ} {k : Fin s → E}
    (hk : T.IsStageSol M F J_y J_t y t dt k) (φ : E →ₗ[ℝ] ℝ)
    (hF : ∀ i : Fin s, φ (F (T.stageState y k i) (T.stageTime t dt i)) = 0)
    (hJ_y : ∀ v : E, φ (J_y v) = 0) (hJ_t : φ J_t = 0) (i : Fin s) :
    φ (M (k i)) = 0 := by
  have hi := congrArg φ (hk i)
  simpa [map_sub, map_add, map_smul, hF i, hJ_y, hJ_t] using hi

/-- **Algebraic primary-update linear-invariant preservation**: under the orthogonality hypotheses
of `IsStageSol.invariant_stage_of_orthog`, the primary update preserves `φ ∘ M`, i.e.,
`φ (M (T.update y k)) = φ (M y)`. -/
theorem IsStageSol.invariant_update_of_orthog {T : RosenbrockWannerTableau s} {M : E →L[ℝ] E}
    {F : E → ℝ → E} {J_y : E →L[ℝ] E} {J_t : E} {y : E} {t dt : ℝ} {k : Fin s → E}
    (hk : T.IsStageSol M F J_y J_t y t dt k) (φ : E →ₗ[ℝ] ℝ)
    (hF : ∀ i : Fin s, φ (F (T.stageState y k i) (T.stageTime t dt i)) = 0)
    (hJ_y : ∀ v : E, φ (J_y v) = 0) (hJ_t : φ J_t = 0) :
    φ (M (T.update y k)) = φ (M y) := by
  rw [update_def, map_add, map_add, map_sum, map_sum]
  simp [hk.invariant_stage_of_orthog φ hF hJ_y hJ_t]

/-- **Algebraic embedded-update linear-invariant preservation**: under the orthogonality hypotheses
of `IsStageSol.invariant_stage_of_orthog`, the embedded update preserves `φ ∘ M`, i.e.,
`φ (M (T.embeddedUpdate y k)) = φ (M y)`. -/
theorem IsStageSol.invariant_embeddedUpdate_of_orthog {T : RosenbrockWannerTableau s}
    {M : E →L[ℝ] E} {F : E → ℝ → E} {J_y : E →L[ℝ] E} {J_t : E} {y : E} {t dt : ℝ}
    {k : Fin s → E} (hk : T.IsStageSol M F J_y J_t y t dt k) (φ : E →ₗ[ℝ] ℝ)
    (hF : ∀ i : Fin s, φ (F (T.stageState y k i) (T.stageTime t dt i)) = 0)
    (hJ_y : ∀ v : E, φ (J_y v) = 0) (hJ_t : φ J_t = 0) :
    φ (M (T.embeddedUpdate y k)) = φ (M y) := by
  rw [embeddedUpdate_def, map_add, map_add, map_sum, map_sum]
  simp [hk.invariant_stage_of_orthog φ hF hJ_y hJ_t]

/-- **Open-domain stage linear-invariant preservation**: if `φ : StrongDual ℝ E` annihilates `F`
on an open set `U ⊆ E × ℝ` containing `(y, t)` and all stage evaluation points, and `J_y`,
`J_t` are the exact partial derivatives of `F` at `(y, t)`, then `φ (M (k i)) = 0` for every
stage `i`. -/
theorem IsStageSol.invariant_stage {T : RosenbrockWannerTableau s} {M : E →L[ℝ] E}
    {F : E → ℝ → E} {J_y : E →L[ℝ] E} {J_t : E} {y : E} {t dt : ℝ} {k : Fin s → E}
    (hk : T.IsStageSol M F J_y J_t y t dt k) {U : Set (E × ℝ)} (hU : IsOpen U)
    (hyt : (y, t) ∈ U) (φ : StrongDual ℝ E) (hF : ∀ p ∈ U, φ (F p.1 p.2) = 0)
    (hJ_y : HasFDerivAt (fun z ↦ F z t) J_y y) (hJ_t : HasDerivAt (fun τ ↦ F y τ) J_t t)
    (hstage : ∀ i : Fin s, (T.stageState y k i, T.stageTime t dt i) ∈ U) (i : Fin s) :
    φ (M (k i)) = 0 := by
  have hcomp := strongDual_comp_fderiv_eq_zero hU hyt φ hF hJ_y
  exact hk.invariant_stage_of_orthog φ.toLinearMap (fun j ↦ hF _ (hstage j))
    (fun v ↦ DFunLike.congr_fun hcomp v) (strongDual_deriv_eq_zero hU hyt φ hF hJ_t) i

/-- **Open-domain primary-update linear-invariant preservation**: under the hypotheses of
`IsStageSol.invariant_stage`, the primary Rosenbrock–Wanner update satisfies
`φ (M (T.update y k)) = φ (M y)`. -/
theorem IsStageSol.invariant_update {T : RosenbrockWannerTableau s} {M : E →L[ℝ] E}
    {F : E → ℝ → E} {J_y : E →L[ℝ] E} {J_t : E} {y : E} {t dt : ℝ} {k : Fin s → E}
    (hk : T.IsStageSol M F J_y J_t y t dt k) {U : Set (E × ℝ)} (hU : IsOpen U)
    (hyt : (y, t) ∈ U) (φ : StrongDual ℝ E) (hF : ∀ p ∈ U, φ (F p.1 p.2) = 0)
    (hJ_y : HasFDerivAt (fun z ↦ F z t) J_y y) (hJ_t : HasDerivAt (fun τ ↦ F y τ) J_t t)
    (hstage : ∀ i : Fin s, (T.stageState y k i, T.stageTime t dt i) ∈ U) :
    φ (M (T.update y k)) = φ (M y) := by
  have hcomp := strongDual_comp_fderiv_eq_zero hU hyt φ hF hJ_y
  exact hk.invariant_update_of_orthog φ.toLinearMap (fun j ↦ hF _ (hstage j))
    (fun v ↦ DFunLike.congr_fun hcomp v) (strongDual_deriv_eq_zero hU hyt φ hF hJ_t)

/-- **Open-domain embedded-update linear-invariant preservation**: under the hypotheses of
`IsStageSol.invariant_stage`, the embedded Rosenbrock–Wanner update satisfies
`φ (M (T.embeddedUpdate y k)) = φ (M y)`. -/
theorem IsStageSol.invariant_embeddedUpdate {T : RosenbrockWannerTableau s} {M : E →L[ℝ] E}
    {F : E → ℝ → E} {J_y : E →L[ℝ] E} {J_t : E} {y : E} {t dt : ℝ} {k : Fin s → E}
    (hk : T.IsStageSol M F J_y J_t y t dt k) {U : Set (E × ℝ)} (hU : IsOpen U)
    (hyt : (y, t) ∈ U) (φ : StrongDual ℝ E) (hF : ∀ p ∈ U, φ (F p.1 p.2) = 0)
    (hJ_y : HasFDerivAt (fun z ↦ F z t) J_y y) (hJ_t : HasDerivAt (fun τ ↦ F y τ) J_t t)
    (hstage : ∀ i : Fin s, (T.stageState y k i, T.stageTime t dt i) ∈ U) :
    φ (M (T.embeddedUpdate y k)) = φ (M y) := by
  have hcomp := strongDual_comp_fderiv_eq_zero hU hyt φ hF hJ_y
  exact hk.invariant_embeddedUpdate_of_orthog φ.toLinearMap (fun j ↦ hF _ (hstage j))
    (fun v ↦ DFunLike.congr_fun hcomp v) (strongDual_deriv_eq_zero hU hyt φ hF hJ_t)

end BanachStages

/-! ### 3. Finite-Dimensional Matrix DAE Specialization and Unique Stage Solvability -/

section StagePrevHelpers
variable {s : ℕ} {n : Type*}

private lemma stageState_prev_eq (T : RosenbrockWannerTableau s) (y : n → ℝ)
    (k : Fin s → (n → ℝ)) (i : Fin s) :
    T.stageState y (fun j : Fin s ↦ if j.val < i.val then k j else 0) i = T.stageState y k i := by
  rw [stageState_def, stageState_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j.val < i.val := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
  simp [hji]

private lemma sum_gamma_prev_eq (T : RosenbrockWannerTableau s) (k : Fin s → (n → ℝ))
    (i : Fin s) :
    (∑ j ∈ Finset.univ.filter (· < i),
        T.gamma i j • (if j.val < i.val then k j else 0)) =
      ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • k j := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j.val < i.val := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
  simp [hji]

end StagePrevHelpers

section MatrixStages
variable {s : ℕ} {n : Type*} [Fintype n]

/-- Finite-dimensional coordinate matrix stage equation `T.IsMatrixStageSol M F J_y J_t y t dt k`
for the DAE `M *ᵥ y'(t) = F (y t) t` on `n → ℝ`. -/
def IsMatrixStageSol (T : RosenbrockWannerTableau s) (M : Matrix n n ℝ)
    (F : (n → ℝ) → ℝ → n → ℝ) (J_y : Matrix n n ℝ) (J_t y : n → ℝ) (t dt : ℝ)
    (k : Fin s → n → ℝ) : Prop :=
  ∀ i : Fin s,
    (M - (T.gamma i i * dt) • J_y) *ᵥ k i =
      dt • F (T.stageState y k i) (T.stageTime t dt i) +
        dt • (J_y *ᵥ ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • k j) +
        (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t

/-- Definitional unfolding of `RosenbrockWannerTableau.IsMatrixStageSol`. -/
lemma isMatrixStageSol_def (T : RosenbrockWannerTableau s) (M : Matrix n n ℝ)
    (F : (n → ℝ) → ℝ → n → ℝ) (J_y : Matrix n n ℝ) (J_t y : n → ℝ) (t dt : ℝ)
    (k : Fin s → n → ℝ) :
    T.IsMatrixStageSol M F J_y J_t y t dt k =
      ∀ i : Fin s,
        (M - (T.gamma i i * dt) • J_y) *ᵥ k i =
          dt • F (T.stageState y k i) (T.stageTime t dt i) +
            dt • (J_y *ᵥ ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • k j) +
            (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t := rfl

@[simp, grind =] lemma isMatrixStageSol_iff {T : RosenbrockWannerTableau s} {M : Matrix n n ℝ}
    {F : (n → ℝ) → ℝ → n → ℝ} {J_y : Matrix n n ℝ} {J_t y : n → ℝ} {t dt : ℝ}
    {k : Fin s → n → ℝ} :
    T.IsMatrixStageSol M F J_y J_t y t dt k ↔
      ∀ i : Fin s,
        (M - (T.gamma i i * dt) • J_y) *ᵥ k i =
          dt • F (T.stageState y k i) (T.stageTime t dt i) +
            dt • (J_y *ᵥ ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • k j) +
            (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t := Iff.rfl

/-- Equivalence between the matrix stage equations `IsMatrixStageSol` and the Banach-space stage
equations `IsStageSol` associated with `M.mulVecLin.toContinuousLinearMap` and
`J_y.mulVecLin.toContinuousLinearMap`. -/
theorem isMatrixStageSol_iff_isStageSol (T : RosenbrockWannerTableau s) (M : Matrix n n ℝ)
    (F : (n → ℝ) → ℝ → n → ℝ) (J_y : Matrix n n ℝ) (J_t y : n → ℝ) (t dt : ℝ)
    (k : Fin s → n → ℝ) :
    T.IsMatrixStageSol M F J_y J_t y t dt k ↔
      T.IsStageSol M.mulVecLin.toContinuousLinearMap F
        J_y.mulVecLin.toContinuousLinearMap J_t y t dt k := by
  refine forall_congr' fun i ↦ ?_
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rfl

private noncomputable def dotProductStrongDual (c : n → ℝ) : StrongDual ℝ (n → ℝ) :=
  (dotProductBilin ℝ ℝ c).toContinuousLinearMap

/-- Algebraic matrix stage linear-invariant preservation: if `c ⬝ᵥ F(...) = 0` at every stage,
`∀ v, c ⬝ᵥ (J_y *ᵥ v) = 0`, and `c ⬝ᵥ J_t = 0`, then `c ⬝ᵥ (M *ᵥ k i) = 0`. -/
theorem IsMatrixStageSol.dotProduct_mulVec_stage_of_orthog {T : RosenbrockWannerTableau s}
    {M J_y : Matrix n n ℝ} {F : (n → ℝ) → ℝ → n → ℝ} {J_t y : n → ℝ} {t dt : ℝ}
    {k : Fin s → n → ℝ} (hk : T.IsMatrixStageSol M F J_y J_t y t dt k) (c : n → ℝ)
    (hF : ∀ i : Fin s, c ⬝ᵥ F (T.stageState y k i) (T.stageTime t dt i) = 0)
    (hJ_y : ∀ v : n → ℝ, c ⬝ᵥ (J_y *ᵥ v) = 0) (hJ_t : c ⬝ᵥ J_t = 0) (i : Fin s) :
    c ⬝ᵥ (M *ᵥ k i) = 0 :=
  ((T.isMatrixStageSol_iff_isStageSol M F J_y J_t y t dt k).mp hk).invariant_stage_of_orthog
    (dotProductStrongDual c).toLinearMap hF hJ_y hJ_t i

/-- Algebraic matrix primary-update linear-invariant preservation:
`c ⬝ᵥ (M *ᵥ T.update y k) = c ⬝ᵥ (M *ᵥ y)`. -/
theorem IsMatrixStageSol.dotProduct_mulVec_update_of_orthog {T : RosenbrockWannerTableau s}
    {M J_y : Matrix n n ℝ} {F : (n → ℝ) → ℝ → n → ℝ} {J_t y : n → ℝ} {t dt : ℝ}
    {k : Fin s → n → ℝ} (hk : T.IsMatrixStageSol M F J_y J_t y t dt k) (c : n → ℝ)
    (hF : ∀ i : Fin s, c ⬝ᵥ F (T.stageState y k i) (T.stageTime t dt i) = 0)
    (hJ_y : ∀ v : n → ℝ, c ⬝ᵥ (J_y *ᵥ v) = 0) (hJ_t : c ⬝ᵥ J_t = 0) :
    c ⬝ᵥ (M *ᵥ T.update y k) = c ⬝ᵥ (M *ᵥ y) :=
  ((T.isMatrixStageSol_iff_isStageSol M F J_y J_t y t dt k).mp hk).invariant_update_of_orthog
    (dotProductStrongDual c).toLinearMap hF hJ_y hJ_t

/-- Algebraic matrix embedded-update linear-invariant preservation:
`c ⬝ᵥ (M *ᵥ T.embeddedUpdate y k) = c ⬝ᵥ (M *ᵥ y)`. -/
theorem IsMatrixStageSol.dotProduct_mulVec_embeddedUpdate_of_orthog {T : RosenbrockWannerTableau s}
    {M J_y : Matrix n n ℝ} {F : (n → ℝ) → ℝ → n → ℝ} {J_t y : n → ℝ} {t dt : ℝ}
    {k : Fin s → n → ℝ} (hk : T.IsMatrixStageSol M F J_y J_t y t dt k) (c : n → ℝ)
    (hF : ∀ i : Fin s, c ⬝ᵥ F (T.stageState y k i) (T.stageTime t dt i) = 0)
    (hJ_y : ∀ v : n → ℝ, c ⬝ᵥ (J_y *ᵥ v) = 0) (hJ_t : c ⬝ᵥ J_t = 0) :
    c ⬝ᵥ (M *ᵥ T.embeddedUpdate y k) = c ⬝ᵥ (M *ᵥ y) :=
  ((T.isMatrixStageSol_iff_isStageSol M F J_y J_t y t dt k).mp
    hk).invariant_embeddedUpdate_of_orthog (dotProductStrongDual c).toLinearMap hF hJ_y hJ_t

/-- Open-domain matrix stage linear-invariant preservation: if `c ⬝ᵥ F p.1 p.2 = 0` for all
`p ∈ U`, `(y, t) ∈ U`, all stage evaluation points lie in `U`, and `J_y`, `J_t` are the exact
partial derivatives of `F` at `(y, t)`, then `c ⬝ᵥ (M *ᵥ k i) = 0`. -/
theorem IsMatrixStageSol.dotProduct_mulVec_stage {T : RosenbrockWannerTableau s}
    {M J_y : Matrix n n ℝ} {F : (n → ℝ) → ℝ → n → ℝ} {J_t y : n → ℝ} {t dt : ℝ}
    {k : Fin s → n → ℝ} (hk : T.IsMatrixStageSol M F J_y J_t y t dt k)
    {U : Set ((n → ℝ) × ℝ)} (hU : IsOpen U) (hyt : (y, t) ∈ U) (c : n → ℝ)
    (hF : ∀ p ∈ U, c ⬝ᵥ F p.1 p.2 = 0)
    (hJ_y : HasFDerivAt (fun z ↦ F z t) J_y.mulVecLin.toContinuousLinearMap y)
    (hJ_t : HasDerivAt (fun τ ↦ F y τ) J_t t)
    (hstage : ∀ i : Fin s, (T.stageState y k i, T.stageTime t dt i) ∈ U) (i : Fin s) :
    c ⬝ᵥ (M *ᵥ k i) = 0 :=
  ((T.isMatrixStageSol_iff_isStageSol M F J_y J_t y t dt k).mp hk).invariant_stage hU hyt
    (dotProductStrongDual c) hF hJ_y hJ_t hstage i

/-- Open-domain matrix primary-update linear-invariant preservation:
`c ⬝ᵥ (M *ᵥ T.update y k) = c ⬝ᵥ (M *ᵥ y)`. -/
theorem IsMatrixStageSol.dotProduct_mulVec_update {T : RosenbrockWannerTableau s}
    {M J_y : Matrix n n ℝ} {F : (n → ℝ) → ℝ → n → ℝ} {J_t y : n → ℝ} {t dt : ℝ}
    {k : Fin s → n → ℝ} (hk : T.IsMatrixStageSol M F J_y J_t y t dt k)
    {U : Set ((n → ℝ) × ℝ)} (hU : IsOpen U) (hyt : (y, t) ∈ U) (c : n → ℝ)
    (hF : ∀ p ∈ U, c ⬝ᵥ F p.1 p.2 = 0)
    (hJ_y : HasFDerivAt (fun z ↦ F z t) J_y.mulVecLin.toContinuousLinearMap y)
    (hJ_t : HasDerivAt (fun τ ↦ F y τ) J_t t)
    (hstage : ∀ i : Fin s, (T.stageState y k i, T.stageTime t dt i) ∈ U) :
    c ⬝ᵥ (M *ᵥ T.update y k) = c ⬝ᵥ (M *ᵥ y) :=
  ((T.isMatrixStageSol_iff_isStageSol M F J_y J_t y t dt k).mp hk).invariant_update hU hyt
    (dotProductStrongDual c) hF hJ_y hJ_t hstage

/-- Open-domain matrix embedded-update linear-invariant preservation:
`c ⬝ᵥ (M *ᵥ T.embeddedUpdate y k) = c ⬝ᵥ (M *ᵥ y)`. -/
theorem IsMatrixStageSol.dotProduct_mulVec_embeddedUpdate {T : RosenbrockWannerTableau s}
    {M J_y : Matrix n n ℝ} {F : (n → ℝ) → ℝ → n → ℝ} {J_t y : n → ℝ} {t dt : ℝ}
    {k : Fin s → n → ℝ} (hk : T.IsMatrixStageSol M F J_y J_t y t dt k)
    {U : Set ((n → ℝ) × ℝ)} (hU : IsOpen U) (hyt : (y, t) ∈ U) (c : n → ℝ)
    (hF : ∀ p ∈ U, c ⬝ᵥ F p.1 p.2 = 0)
    (hJ_y : HasFDerivAt (fun z ↦ F z t) J_y.mulVecLin.toContinuousLinearMap y)
    (hJ_t : HasDerivAt (fun τ ↦ F y τ) J_t t)
    (hstage : ∀ i : Fin s, (T.stageState y k i, T.stageTime t dt i) ∈ U) :
    c ⬝ᵥ (M *ᵥ T.embeddedUpdate y k) = c ⬝ᵥ (M *ᵥ y) :=
  ((T.isMatrixStageSol_iff_isStageSol M F J_y J_t y t dt k).mp hk).invariant_embeddedUpdate hU hyt
    (dotProductStrongDual c) hF hJ_y hJ_t hstage

section UniqueSolvability
variable [DecidableEq n]

/-- Explicit forward-substitution stage solver `T.matrixStages γ₀ M F J_y J_t y t dt` for a
Rosenbrock–Wanner tableau using `(M - (γ₀ * dt) • J_y)⁻¹`. -/
noncomputable def matrixStages (T : RosenbrockWannerTableau s) (γ₀ : ℝ) (M : Matrix n n ℝ)
    (F : (n → ℝ) → ℝ → n → ℝ) (J_y : Matrix n n ℝ) (J_t y : n → ℝ) (t dt : ℝ) : Fin s → n → ℝ
  | i =>
    let prev : Fin s → n → ℝ := fun j ↦
      if _ : j.val < i.val then T.matrixStages γ₀ M F J_y J_t y t dt j else 0
    (M - (γ₀ * dt) • J_y)⁻¹ *ᵥ
      (dt • F (T.stageState y prev i) (T.stageTime t dt i) +
        dt • (J_y *ᵥ ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • prev j) +
        (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t)
termination_by i => i.val

/-- Definitional unfolding of `RosenbrockWannerTableau.matrixStages`. -/
lemma matrixStages_def (T : RosenbrockWannerTableau s) (γ₀ : ℝ) (M : Matrix n n ℝ)
    (F : (n → ℝ) → ℝ → n → ℝ) (J_y : Matrix n n ℝ) (J_t y : n → ℝ) (t dt : ℝ) :
    T.matrixStages γ₀ M F J_y J_t y t dt = fun i ↦
      let prev : Fin s → n → ℝ := fun j ↦
        if j.val < i.val then T.matrixStages γ₀ M F J_y J_t y t dt j else 0
      (M - (γ₀ * dt) • J_y)⁻¹ *ᵥ
        (dt • F (T.stageState y prev i) (T.stageTime t dt i) +
          dt • (J_y *ᵥ ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • prev j) +
          (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t) := by
  ext i; conv_lhs => rw [matrixStages]
  rfl

/-- Componentwise recursive formula for `RosenbrockWannerTableau.matrixStages`. -/
@[grind =] lemma matrixStages_apply (T : RosenbrockWannerTableau s) (γ₀ : ℝ)
    (M : Matrix n n ℝ) (F : (n → ℝ) → ℝ → n → ℝ) (J_y : Matrix n n ℝ) (J_t y : n → ℝ)
    (t dt : ℝ) (i : Fin s) :
    T.matrixStages γ₀ M F J_y J_t y t dt i =
      (M - (γ₀ * dt) • J_y)⁻¹ *ᵥ
        (dt • F (T.stageState y (T.matrixStages γ₀ M F J_y J_t y t dt) i)
            (T.stageTime t dt i) +
          dt • (J_y *ᵥ ∑ j ∈ Finset.univ.filter (· < i),
            T.gamma i j • T.matrixStages γ₀ M F J_y J_t y t dt j) +
          (dt ^ 2 * ∑ j ∈ Finset.univ.filter (· ≤ i), T.gamma i j) • J_t) := by
  have h := congrFun (T.matrixStages_def γ₀ M F J_y J_t y t dt) i
  dsimp only at h
  rw [h, stageState_prev_eq, sum_gamma_prev_eq]

/-- When `T.IsLowerGammaWithDiag γ₀` and `IsUnit (M - (γ₀ * dt) • J_y)`, the explicit
forward substitution `T.matrixStages γ₀ M F J_y J_t y t dt` satisfies `IsMatrixStageSol`. -/
theorem isMatrixStageSol_matrixStages {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) {M : Matrix n n ℝ}
    (F : (n → ℝ) → ℝ → n → ℝ) {J_y : Matrix n n ℝ} (J_t y : n → ℝ) (t dt : ℝ)
    (hW : IsUnit (M - (γ₀ * dt) • J_y)) :
    T.IsMatrixStageSol M F J_y J_t y t dt (T.matrixStages γ₀ M F J_y J_t y t dt) := by
  intro i
  rw [hγ.2 i]
  conv_lhs => rw [matrixStages_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hW),
    Matrix.one_mulVec]

/-- Uniqueness of solutions to `IsMatrixStageSol` when `T.IsLowerGammaWithDiag γ₀` and
`IsUnit (M - (γ₀ * dt) • J_y)`: every stage solution coincides with `matrixStages`. -/
theorem eq_matrixStages_of_isMatrixStageSol {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) {M J_y : Matrix n n ℝ} {F : (n → ℝ) → ℝ → n → ℝ}
    {J_t y : n → ℝ} {t dt : ℝ} {k : Fin s → n → ℝ} (hW : IsUnit (M - (γ₀ * dt) • J_y))
    (hk : T.IsMatrixStageSol M F J_y J_t y t dt k) :
    k = T.matrixStages γ₀ M F J_y J_t y t dt := by
  ext i j_coord
  suffices hrec : ∀ m : ℕ, ∀ r : Fin s, r.val = m →
      k r = T.matrixStages γ₀ M F J_y J_t y t dt r from congrFun (hrec i.val i rfl) j_coord
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hr
    have hr_eq := hk r
    rw [hγ.2 r] at hr_eq
    have hk_solve : k r = (M - (γ₀ * dt) • J_y)⁻¹ *ᵥ ((M - (γ₀ * dt) • J_y) *ᵥ k r) := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hW), Matrix.one_mulVec]
    rw [hk_solve, hr_eq, matrixStages_apply]
    have hstate : T.stageState y k r =
        T.stageState y (T.matrixStages γ₀ M F J_y J_t y t dt) r := by
      rw [stageState_def, stageState_def]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j.val (hr ▸ Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j rfl]
    have hsum : (∑ j ∈ Finset.univ.filter (· < r), T.gamma r j • k j) =
        ∑ j ∈ Finset.univ.filter (· < r),
          T.gamma r j • T.matrixStages γ₀ M F J_y J_t y t dt j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j.val (hr ▸ Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j rfl]
    rw [hstate, hsum]

/-- **Unique stage solvability of Rosenbrock–Wanner matrix DAE equations**: if `T` has lower
triangular `gamma` with constant diagonal `γ₀` and the common stage matrix
`M - (γ₀ * dt) • J_y` is invertible (`IsUnit`), then there exists a unique stage tuple
`k : Fin s → (n → ℝ)` solving `T.IsMatrixStageSol M F J_y J_t y t dt k`. -/
theorem existsUnique_isMatrixStageSol {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) {M : Matrix n n ℝ}
    (F : (n → ℝ) → ℝ → n → ℝ) {J_y : Matrix n n ℝ} (J_t y : n → ℝ) (t dt : ℝ)
    (hW : IsUnit (M - (γ₀ * dt) • J_y)) :
    ∃! k : Fin s → n → ℝ, T.IsMatrixStageSol M F J_y J_t y t dt k :=
  ⟨T.matrixStages γ₀ M F J_y J_t y t dt,
    T.isMatrixStageSol_matrixStages hγ F J_t y t dt hW,
    fun _ hk ↦ T.eq_matrixStages_of_isMatrixStageSol hγ hW hk⟩

end UniqueSolvability

end MatrixStages

end RosenbrockWannerTableau

/-! ### 4. Neumann-Series and Index-One Block-DAE Schur-Complement Solvability -/

section NeumannAndSchur

section IndexOneMatrixDefs
variable {n : Type*} [DecidableEq n]

/-- Block Rosenbrock stage matrix `[1, -(γ₀ * dt) • J_R; -(γ₀ * dt) • 1, (γ₀ * dt) • C]`
for a semi-explicit index-one DAE `u' = R(u, w, t)` with nonsingular algebraic Jacobian `C`. -/
def indexOneDAERosenbrockMatrix (γ₀ dt : ℝ) (C J_R : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 1 (-(γ₀ * dt) • J_R) (-(γ₀ * dt) • 1) ((γ₀ * dt) • C)

/-- Definitional unfolding of `indexOneDAERosenbrockMatrix`. -/
lemma indexOneDAERosenbrockMatrix_def (γ₀ dt : ℝ) (C J_R : Matrix n n ℝ) :
    indexOneDAERosenbrockMatrix γ₀ dt C J_R =
      Matrix.fromBlocks 1 (-(γ₀ * dt) • J_R) (-(γ₀ * dt) • 1) ((γ₀ * dt) • C) := rfl

/-- Representation of `indexOneDAERosenbrockMatrix γ₀ dt C J_R` as the Rosenbrock stage pencil
`M_DAE - (γ₀ * dt) • J_DAE` with singular mass matrix `fromBlocks 1 0 0 0` and block Jacobian
`fromBlocks 0 J_R 1 (-C)`. -/
theorem indexOneDAERosenbrockMatrix_eq_sub (γ₀ dt : ℝ) (C J_R : Matrix n n ℝ) :
    indexOneDAERosenbrockMatrix γ₀ dt C J_R =
      Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 0 -
        (γ₀ * dt) • Matrix.fromBlocks 0 J_R (1 : Matrix n n ℝ) (-C) := by
  ext (i | i) (j | j) <;> simp [indexOneDAERosenbrockMatrix, sub_eq_add_neg]

end IndexOneMatrixDefs

section Solvability
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Neumann-series matrix invertibility**: for any submultiplicative matrix norm
`[inst : NormedRing (Matrix n n ℝ)]` compatible with `Matrix.instRing` (discharged automatically
by `rfl` for `Matrix.linftyOpNormedRing`, `Matrix.frobeniusNormedRing`, and `L2Operator`), if
`‖A‖ < 1` then `1 - A` is invertible (`IsUnit (1 - A)`). -/
theorem isUnit_one_sub_of_norm_lt_one_matrix [inst : NormedRing (Matrix n n ℝ)]
    {A : Matrix n n ℝ} (hA : ‖A‖ < 1)
    (hRing : inst.toRing = Matrix.instRing := by rfl) :
    IsUnit (1 - A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra huv_ne
  set w : n → ℝ := u - v
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv_ne
  have hAw : A *ᵥ w = w := by
    have hsub : (1 - A) *ᵥ w = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  let B : Matrix n n ℝ := Matrix.of fun i _ ↦ w i
  have hB_ne : B ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
    exact fun hB0 ↦ hi (by simpa [B] using congrArg (fun M : Matrix n n ℝ ↦ M i i) hB0)
  have hB_ne' : @Ne (Matrix n n ℝ) B
      (@Zero.zero (Matrix n n ℝ)
        inst.toRing.toAddCommGroup.toAddGroup.toSubNegMonoid.toZero) := by rwa [hRing]
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne'
  have hAB : A * B = B := by
    ext i j; simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hAw i
  have hmul_eq : @HMul.hMul _ _ _ (@instHMul _ inst.toRing.toDistrib.toMul) A B = A * B := by
    rw [hRing]
  have hle : ‖B‖ ≤ ‖A‖ * ‖B‖ := by
    have hmul_le := inst.norm_mul_le A B; rwa [hmul_eq, hAB] at hmul_le
  exact (show ‖A‖ * ‖B‖ < ‖B‖ by simpa [one_mul] using mul_lt_mul_of_pos_right hA hB_pos).not_ge
    hle

/-- **ODE Rosenbrock stage-matrix invertibility**: for any consistent real matrix norm, if
`|γ₀| * |dt| * ‖J‖ < 1` then `1 - (γ₀ * dt) • J` is invertible. -/
theorem isUnit_one_sub_smul_of_norm_lt_one [inst : NormedRing (Matrix n n ℝ)]
    [NormSMulClass ℝ (Matrix n n ℝ)] {γ₀ dt : ℝ} {J : Matrix n n ℝ}
    (h : |γ₀| * |dt| * ‖J‖ < 1)
    (hRing : inst.toRing = Matrix.instRing := by rfl) :
    IsUnit (1 - (γ₀ * dt) • J) :=
  isUnit_one_sub_of_norm_lt_one_matrix
    (by simpa [norm_smul, Real.norm_eq_abs, abs_mul] using h) hRing

/-- **Asymptotic ODE Rosenbrock stage-matrix invertibility**: for every `γ₀ : ℝ` and
`J : Matrix n n ℝ`, there exists `dt₀ > 0` such that `IsUnit (1 - (γ₀ * dt) • J)` for all
`dt` with `|dt| < dt₀`. -/
theorem exists_pos_forall_isUnit_one_sub_smul (γ₀ : ℝ) (J : Matrix n n ℝ) :
    ∃ dt₀ > 0, ∀ dt : ℝ, |dt| < dt₀ → IsUnit (1 - (γ₀ * dt) • J) := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormSMulClass ℝ (Matrix n n ℝ) := Matrix.linftyOpNormSMulClass
  set den : ℝ := |γ₀| * ‖J‖ + 1
  have hden : 0 < den := by positivity
  refine ⟨den⁻¹, inv_pos.mpr hden, fun dt hdt ↦ isUnit_one_sub_smul_of_norm_lt_one ?_⟩
  have hmul : |dt| * den < 1 :=
    (mul_lt_mul_of_pos_right hdt hden).trans_eq (inv_mul_cancel₀ hden.ne')
  dsimp [den] at hmul
  nlinarith [abs_nonneg dt]

/-- **Schur-complement invertibility equivalence for semi-explicit index-one DAEs**: for
`γ₀ ≠ 0` and `dt ≠ 0`, `indexOneDAERosenbrockMatrix γ₀ dt C J_R` is invertible iff
`C - (γ₀ * dt) • J_R` is invertible. -/
theorem isUnit_indexOneDAERosenbrockMatrix_iff {γ₀ dt : ℝ} (hγ₀ : γ₀ ≠ 0) (hdt : dt ≠ 0)
    (C J_R : Matrix n n ℝ) :
    IsUnit (indexOneDAERosenbrockMatrix γ₀ dt C J_R) ↔ IsUnit (C - (γ₀ * dt) • J_R) := by
  let _ : Invertible (1 : Matrix n n ℝ) := invertibleOne
  let oneMat : Matrix n n ℝ := 1
  rw [indexOneDAERosenbrockMatrix_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  have hschur :
      (γ₀ * dt) • C - (-(γ₀ * dt) • oneMat) * ⅟oneMat * (-(γ₀ * dt) • J_R) =
        (γ₀ * dt) • (C - (γ₀ * dt) • J_R) := by
    dsimp [oneMat]
    rw [invOf_one, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      smul_sub, smul_smul]
    congr 2
    ring
  rw [hschur]
  have hscalar : IsUnit (γ₀ * dt) := Ne.isUnit (mul_ne_zero hγ₀ hdt)
  calc
    IsUnit ((γ₀ * dt) • (C - (γ₀ * dt) • J_R))
        ↔ IsUnit (algebraMap ℝ (Matrix n n ℝ) (γ₀ * dt) * (C - (γ₀ * dt) • J_R)) := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    _ ↔ IsUnit (C - (γ₀ * dt) • J_R) :=
          (hscalar.map (algebraMap ℝ (Matrix n n ℝ))).mul_left_iff

/-- **Explicit step-size solvability criterion for index-one Rosenbrock stage matrices**: for any
consistent real matrix norm `[NormedRing (Matrix n n ℝ)] [NormSMulClass ℝ (Matrix n n ℝ)]`, if
`γ₀ ≠ 0`, `dt ≠ 0`, `IsUnit C`, and `|γ₀| * |dt| * ‖C⁻¹ * J_R‖ < 1`, then
`indexOneDAERosenbrockMatrix γ₀ dt C J_R` is invertible. -/
theorem isUnit_indexOneDAERosenbrockMatrix_of_norm_lt_one [inst : NormedRing (Matrix n n ℝ)]
    [NormSMulClass ℝ (Matrix n n ℝ)] {γ₀ dt : ℝ} (hγ₀ : γ₀ ≠ 0) (hdt : dt ≠ 0)
    {C J_R : Matrix n n ℝ} (hC : IsUnit C) (hnorm : |γ₀| * |dt| * ‖C⁻¹ * J_R‖ < 1)
    (hRing : inst.toRing = Matrix.instRing := by rfl) :
    IsUnit (indexOneDAERosenbrockMatrix γ₀ dt C J_R) := by
  rw [isUnit_indexOneDAERosenbrockMatrix_iff hγ₀ hdt]
  have hfact : C - (γ₀ * dt) • J_R = C * (1 - (γ₀ * dt) • (C⁻¹ * J_R)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hC), Matrix.one_mul]
  rw [hfact]
  exact hC.mul (isUnit_one_sub_smul_of_norm_lt_one hnorm hRing)

/-- **Asymptotic step-size solvability for index-one Rosenbrock stage matrices**: if `γ₀ ≠ 0`
and `IsUnit C`, there exists `dt₀ > 0` such that `indexOneDAERosenbrockMatrix γ₀ dt C J_R` is
invertible for every nonzero step size `dt` satisfying `0 < |dt| ∧ |dt| < dt₀`. -/
theorem exists_pos_forall_isUnit_indexOneDAERosenbrockMatrix {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0)
    {C : Matrix n n ℝ} (hC : IsUnit C) (J_R : Matrix n n ℝ) :
    ∃ dt₀ > 0, ∀ dt : ℝ, 0 < |dt| ∧ |dt| < dt₀ →
      IsUnit (indexOneDAERosenbrockMatrix γ₀ dt C J_R) := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormSMulClass ℝ (Matrix n n ℝ) := Matrix.linftyOpNormSMulClass
  set den : ℝ := |γ₀| * ‖C⁻¹ * J_R‖ + 1
  have hden : 0 < den := by positivity
  refine ⟨den⁻¹, inv_pos.mpr hden, fun dt ⟨hdt_pos, hdt_lt⟩ ↦
    isUnit_indexOneDAERosenbrockMatrix_of_norm_lt_one hγ₀ (abs_pos.mp hdt_pos) hC ?_⟩
  have hmul : |dt| * den < 1 :=
    (mul_lt_mul_of_pos_right hdt_lt hden).trans_eq (inv_mul_cancel₀ hden.ne')
  dsimp [den] at hmul
  nlinarith

end Solvability

end NeumannAndSchur

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace RosenbrockWannerTableau

/-- The $1$-stage Rosenbrock–Euler tableau (`s = 1`, `α = 0`, `γ = 1`, `b = 1`, `bHat = 1`). -/
def rosenbrockEulerTableau : RosenbrockWannerTableau 1 where
  alpha := 0
  gamma := 1
  b := fun _ ↦ 1
  bHat := fun _ ↦ 1

/-- Definitional unfolding of `rosenbrockEulerTableau`. -/
lemma rosenbrockEulerTableau_def :
    rosenbrockEulerTableau =
      { alpha := 0, gamma := 1, b := fun _ ↦ 1, bHat := fun _ ↦ 1 } := rfl

@[simp, grind =] lemma rosenbrockEulerTableau_alpha (i j : Fin 1) :
    rosenbrockEulerTableau.alpha i j = 0 := rfl

@[simp, grind =] lemma rosenbrockEulerTableau_gamma (i j : Fin 1) :
    rosenbrockEulerTableau.gamma i j = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := rfl

@[simp, grind =] lemma rosenbrockEulerTableau_b (i : Fin 1) :
    rosenbrockEulerTableau.b i = 1 := rfl

@[simp, grind =] lemma rosenbrockEulerTableau_bHat (i : Fin 1) :
    rosenbrockEulerTableau.bHat i = 1 := rfl

/-- Positive witness: `rosenbrockEulerTableau` is linearly implicit with diagonal parameter
`γ₀ = 1`. -/
theorem rosenbrockEulerTableau_isLinearlyImplicit :
    rosenbrockEulerTableau.IsLinearlyImplicit 1 := by
  refine ⟨fun _ _ _ ↦ rfl, ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, one_ne_zero⟩
  · fin_cases i
    fin_cases j
    exact (lt_irrefl _ hij).elim
  · fin_cases i
    rfl

/-- The identically zero `s`-stage Rosenbrock–Wanner tableau (`α = 0`, `γ = 0`, `b = 0`,
`bHat = 0`). -/
def zeroTableau (s : ℕ) : RosenbrockWannerTableau s where
  alpha := 0
  gamma := 0
  b := 0
  bHat := 0

/-- Definitional unfolding of `zeroTableau`. -/
lemma zeroTableau_def (s : ℕ) :
    zeroTableau s = { alpha := 0, gamma := 0, b := 0, bHat := 0 } := rfl

@[simp, grind =] lemma zeroTableau_alpha (s : ℕ) (i j : Fin s) : (zeroTableau s).alpha i j = 0 :=
  rfl

@[simp, grind =] lemma zeroTableau_gamma (s : ℕ) (i j : Fin s) : (zeroTableau s).gamma i j = 0 :=
  rfl

@[simp, grind =] lemma zeroTableau_b (s : ℕ) (i : Fin s) : (zeroTableau s).b i = 0 := rfl

@[simp, grind =] lemma zeroTableau_bHat (s : ℕ) (i : Fin s) : (zeroTableau s).bHat i = 0 := rfl

/-- Negative witness: for `s ≥ 1`, `zeroTableau s` fails `IsLinearlyImplicit γ₀` for every
`γ₀ : ℝ` because its diagonal entry vanishes (`0 = γ₀` contradicts `γ₀ ≠ 0`). -/
theorem not_zeroTableau_isLinearlyImplicit {s : ℕ} [NeZero s] (γ₀ : ℝ) :
    ¬ (zeroTableau s).IsLinearlyImplicit γ₀ := by
  rintro ⟨_, ⟨_, hdiag⟩, hne⟩
  exact hne (hdiag 0).symm

end RosenbrockWannerTableau

section ConcreteWitnesses

/-- Positive linear-invariant witness on `Fin 2 → ℝ`: for the mass-conserving linear system
`F(y, t) = (-y 1, y 1)` with invariant vector `c = (1, 1)` and `M = 1`, `rosenbrockEulerTableau`
admits a unique stage solution for `dt = 1 / 2` and preserves `c ⬝ᵥ y` exactly. -/
theorem exists_linearInvariant_preserved_fin_two :
    let F : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun y _ ↦ ![-y 1, y 1]
    let J_y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![0, 1]]
    let c : Fin 2 → ℝ := ![1, 1]
    let y₀ : Fin 2 → ℝ := ![2, 3]
    (∃! k : Fin 1 → Fin 2 → ℝ,
      RosenbrockWannerTableau.rosenbrockEulerTableau.IsMatrixStageSol
        1 F J_y 0 y₀ 0 (1 / 2) k) ∧
    ∀ k : Fin 1 → Fin 2 → ℝ,
      RosenbrockWannerTableau.rosenbrockEulerTableau.IsMatrixStageSol
        1 F J_y 0 y₀ 0 (1 / 2) k →
        c ⬝ᵥ RosenbrockWannerTableau.rosenbrockEulerTableau.update y₀ k = c ⬝ᵥ y₀ := by
  intro F J_y c y₀
  have hW : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - ((1 : ℝ) * (1 / 2)) • J_y) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [J_y]
  refine ⟨RosenbrockWannerTableau.rosenbrockEulerTableau.existsUnique_isMatrixStageSol
    RosenbrockWannerTableau.rosenbrockEulerTableau_isLinearlyImplicit.2.1 F 0 y₀ 0 (1 / 2) hW,
    fun k hk ↦ ?_⟩
  simpa [Matrix.one_mulVec] using
    hk.dotProduct_mulVec_update_of_orthog c
      (fun _ ↦ by simp [F, c])
      (fun v ↦ by simp [J_y, c, Matrix.mulVec, dotProduct])
      (by simp [c])

/-- **Sharpness counterexample (failure of quadratic invariant conservation)**: for the planar
harmonic oscillator `F(y, t) = (-y 1, y 0)` on `Fin 2 → ℝ`, whose exact continuous flow
conserves `y 0 ^ 2 + y 1 ^ 2` (`y ⬝ᵥ F(y, t) = 0`), the `1`-stage `rosenbrockEulerTableau` step
from `y₀ = (1, 0)` at `dt = 1` admits a unique stage solution `k` whose update `y₁` violates
`y₁ 0 ^ 2 + y₁ 1 ^ 2 = y₀ 0 ^ 2 + y₀ 1 ^ 2`. -/
theorem harmonicOscillator_quadratic_invariant_not_preserved :
    let F : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun y _ ↦ ![-y 1, y 0]
    let J_y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let y₀ : Fin 2 → ℝ := ![1, 0]
    (∀ y : Fin 2 → ℝ, ∀ t : ℝ, y ⬝ᵥ F y t = 0) ∧
    (∃! k : Fin 1 → Fin 2 → ℝ,
      RosenbrockWannerTableau.rosenbrockEulerTableau.IsMatrixStageSol 1 F J_y 0 y₀ 0 1 k) ∧
    ∀ k : Fin 1 → Fin 2 → ℝ,
      RosenbrockWannerTableau.rosenbrockEulerTableau.IsMatrixStageSol 1 F J_y 0 y₀ 0 1 k →
        let y₁ := RosenbrockWannerTableau.rosenbrockEulerTableau.update y₀ k
        y₁ 0 ^ 2 + y₁ 1 ^ 2 ≠ y₀ 0 ^ 2 + y₀ 1 ^ 2 := by
  intro F J_y y₀
  have horth : ∀ y : Fin 2 → ℝ, ∀ t : ℝ, y ⬝ᵥ F y t = 0 := fun y _ ↦ by
    simp [F, dotProduct, Fin.sum_univ_two]
    ring
  have hW : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - ((1 : ℝ) * 1) • J_y) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [J_y]
  let kWit : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-1 / 2, 1 / 2]
  have hkWit :
      RosenbrockWannerTableau.rosenbrockEulerTableau.IsMatrixStageSol 1 F J_y 0 y₀ 0 1 kWit := by
    intro i
    fin_cases i
    ext r
    fin_cases r <;>
      simp [RosenbrockWannerTableau.stageState, kWit, F, J_y, y₀, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;>
      norm_num
  refine ⟨horth,
    RosenbrockWannerTableau.rosenbrockEulerTableau.existsUnique_isMatrixStageSol
      RosenbrockWannerTableau.rosenbrockEulerTableau_isLinearlyImplicit.2.1 F 0 y₀ 0 1 hW,
    fun k hk ↦ ?_⟩
  have hk_eq : k = kWit :=
    (RosenbrockWannerTableau.rosenbrockEulerTableau.eq_matrixStages_of_isMatrixStageSol
      RosenbrockWannerTableau.rosenbrockEulerTableau_isLinearlyImplicit.2.1 hW hk).trans
    (RosenbrockWannerTableau.rosenbrockEulerTableau.eq_matrixStages_of_isMatrixStageSol
      RosenbrockWannerTableau.rosenbrockEulerTableau_isLinearlyImplicit.2.1 hW hkWit).symm
  subst hk_eq
  dsimp only
  rw [RosenbrockWannerTableau.update_def, Fin.sum_univ_one]
  norm_num [kWit, y₀]

end ConcreteWitnesses

end NumericalAnalysis
