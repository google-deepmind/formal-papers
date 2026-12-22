module

public import PaperLib.Analysis.ODE.AutonomousJet
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Choose.Basic

/-!
# Extended Butcher Tableaux and Multiderivative Runge–Kutta Methods

Banach-space theory of `s`-stage `r`-derivative Runge–Kutta time integrators parameterized by
extended Butcher tableaux `(A^{(1)}, ..., A^{(r)}; b^{(1)}, ..., b^{(r)}; c)`, following
Kastlunger and Wanner (1972), Hairer and Wanner (1973), and Hairer, Nørsett, and Wanner (1993):
1. **Extended Butcher tableaux and classical `r = 1` equivalence** (`ExtendedButcherTableau`,
   `equivButcherTableau`, `IsExplicit`, `IsDiagonallyImplicit`, `HasExplicitFirstStage`).
2. **Parametric and exact autonomous stage/readout operators** (`stageMap`, `stageOut`,
   `IsStageSolution`, `exactJets`, `exactStageMap`, `exactStageOut`, `IsExactStageSolution`,
   and stage-by-stage decoupling `IsDiagonallyImplicit.isStageSolution_iff`).
3. **Local closed-ball contraction solvability and two-jet perturbation stability**
   (`localStepThreshold`, `existsUnique_isStageSolution_closedBall`,
   `norm_stage_sub_of_two_jets_le`, `norm_stageOut_sub_of_two_jets_le`).
4. **Hermite–Birkhoff quadrature/stage order, Kastlunger–Wanner consistency, and Taylor tableaux**
   (`HasQuadratureOrder`, `HasStageOrder`, `HasConsistencyOrderOn`,
   `hasConsistencyOrderOn_of_hasStageOrder`, `explicitTaylorTableau`, `implicitTaylorTableau`).

## Main declarations
- `NumericalAnalysis.ExtendedButcherTableau`, `NumericalAnalysis.equivButcherTableau`,
  `NumericalAnalysis.ExtendedButcherTableau.IsExplicit`,
  `NumericalAnalysis.ExtendedButcherTableau.IsDiagonallyImplicit`,
  `NumericalAnalysis.ExtendedButcherTableau.HasExplicitFirstStage`.
- `NumericalAnalysis.ExtendedButcherTableau.stageMap`,
  `NumericalAnalysis.ExtendedButcherTableau.stageOut`,
  `NumericalAnalysis.ExtendedButcherTableau.IsStageSolution`,
  `NumericalAnalysis.exactJets`, `NumericalAnalysis.ExtendedButcherTableau.exactStageMap`,
  `NumericalAnalysis.ExtendedButcherTableau.exactStageOut`,
  `NumericalAnalysis.ExtendedButcherTableau.IsExactStageSolution`,
  `NumericalAnalysis.ExtendedButcherTableau.IsDiagonallyImplicit.isStageSolution_iff`.
- `NumericalAnalysis.ExtendedButcherTableau.totalMatrixNorm`,
  `NumericalAnalysis.ExtendedButcherTableau.localStepThreshold`,
  `NumericalAnalysis.ExtendedButcherTableau.norm_sub_le_of_isStageSolution_closedBall`,
  `NumericalAnalysis.ExtendedButcherTableau.existsUnique_isStageSolution_closedBall_of_le`,
  `NumericalAnalysis.ExtendedButcherTableau.existsUnique_isStageSolution_closedBall`,
  `NumericalAnalysis.ExtendedButcherTableau.norm_stage_sub_of_two_jets_le`,
  `NumericalAnalysis.ExtendedButcherTableau.norm_stageOut_sub_of_two_jets_le`.
- `NumericalAnalysis.ExtendedButcherTableau.HasQuadratureOrder`,
  `NumericalAnalysis.ExtendedButcherTableau.HasStageOrder`,
  `NumericalAnalysis.ExtendedButcherTableau.HasConsistencyOrderOn`,
  `NumericalAnalysis.ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder_pred`,
  `NumericalAnalysis.ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder`.
- `NumericalAnalysis.explicitTaylorTableau`,
  `NumericalAnalysis.explicitTaylorTableau_exactStageOut_eq_autonomousTaylorStep`,
  `NumericalAnalysis.explicitTaylorTableau_hasConsistencyOrderOn`,
  `NumericalAnalysis.implicitTaylorTableau`,
  `NumericalAnalysis.implicitTaylorTableau_hasQuadratureOrder`,
  `NumericalAnalysis.implicitTaylorTableau_hasStageOrder`,
  `NumericalAnalysis.implicitTaylorTableau_hasConsistencyOrderOn`.

## Source correspondence

- References: K. H. Kastlunger and G. Wanner, Computing 9 (1972), 9–24; E. Hairer and G. Wanner,
  Computing 11 (1973), 287–303; E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary
  Differential Equations I*, 2nd ed., Springer (1993), §II.13.

## References

* Jeremy Chouchoulis, Jochen Schütz, *Jacobian-free implicit MDRK methods for stiff systems of
  ODEs*, arXiv:2302.02882 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Nat Topology

namespace NumericalAnalysis

/-! ### 1. Extended Butcher Tableaux and Classical `r = 1` Equivalence -/

/-- An `s`-stage `r`-derivative extended Butcher tableau `(A^{(1)}, ..., A^{(r)};
b^{(1)}, ..., b^{(r)}; c)` for multiderivative Runge–Kutta time integration. -/
@[ext]
structure ExtendedButcherTableau (r s : ℕ) where
  /-- Derivative-indexed `s × s` stage coupling matrices `A^{(k+1)} = (a^{(k+1)}_{l,ν})`. -/
  matrix : Fin r → Matrix (Fin s) (Fin s) ℝ
  /-- Derivative-indexed `s`-component quadrature weight vectors `b^{(k+1)} = (b^{(k+1)}_l)`. -/
  weights : Fin r → Fin s → ℝ
  /-- The `s`-component stage abscissa (node) vector `c = (c_l)`. -/
  nodes : Fin s → ℝ

/-- Canonical equivalence between `1`-derivative extended Butcher tableaux and classical
Runge–Kutta `ButcherTableau`s. -/
def equivButcherTableau (s : ℕ) : ExtendedButcherTableau 1 s ≃ ButcherTableau s where
  toFun T := ⟨T.matrix 0, T.weights 0, T.nodes⟩
  invFun B := ⟨fun _ ↦ B.matrix, fun _ ↦ B.weights, B.nodes⟩
  left_inv T := by
    ext k i j
    · rw [Subsingleton.elim k 0]
    · rw [Subsingleton.elim k 0]
    · rfl
  right_inv B := by ext <;> rfl

/-- Evaluation of `equivButcherTableau` on a `1`-derivative extended Butcher tableau. -/
@[simp, grind =] lemma equivButcherTableau_apply (s : ℕ) (T : ExtendedButcherTableau 1 s) :
    equivButcherTableau s T = ⟨T.matrix 0, T.weights 0, T.nodes⟩ := rfl

/-- Evaluation of `(equivButcherTableau s).symm` on a classical `ButcherTableau`. -/
@[simp, grind =] lemma equivButcherTableau_symm_apply (s : ℕ) (B : ButcherTableau s) :
    (equivButcherTableau s).symm B = ⟨fun _ ↦ B.matrix, fun _ ↦ B.weights, B.nodes⟩ := rfl

section ExactJets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The exact autonomous Lie-derivative jet family `D_k = J_{k+1}(Φ)` (`k : Fin r`) associated
with an autonomous vector field `Φ : E → E`. -/
noncomputable def exactJets (Φ : E → E) (r : ℕ) : Fin r → E → E :=
  fun k ↦ ODE.autonomousJet Φ (k.val + 1)

/-- Definitional unfolding of `exactJets`. -/
lemma exactJets_def (Φ : E → E) (r : ℕ) :
    exactJets Φ r = fun k ↦ ODE.autonomousJet Φ (k.val + 1) := rfl

/-- Pointwise evaluation of `exactJets`. -/
@[simp, grind =] lemma exactJets_apply (Φ : E → E) {r : ℕ} (k : Fin r) (u : E) :
    exactJets Φ r k u = ODE.autonomousJet Φ (k.val + 1) u := rfl
end ExactJets

namespace ExtendedButcherTableau

section StructureAndNorms
variable {r s : ℕ}
/-- An extended Butcher tableau is explicit if `a^{(k+1)}_{l,ν} = 0` whenever `l ≤ ν`. -/
def IsExplicit (T : ExtendedButcherTableau r s) : Prop :=
  ∀ k : Fin r, ∀ l ν : Fin s, l ≤ ν → T.matrix k l ν = 0

/-- Definitional unfolding of `IsExplicit`. -/
lemma isExplicit_def (T : ExtendedButcherTableau r s) :
    T.IsExplicit = ∀ k : Fin r, ∀ l ν : Fin s, l ≤ ν → T.matrix k l ν = 0 := rfl

/-- Characterization of `IsExplicit` via strict lower-triangularity of all coupling matrices. -/
@[simp, grind =] lemma isExplicit_iff {T : ExtendedButcherTableau r s} :
    T.IsExplicit ↔ ∀ k : Fin r, ∀ l ν : Fin s, l ≤ ν → T.matrix k l ν = 0 := Iff.rfl

/-- An extended Butcher tableau is diagonally implicit if `a^{(k+1)}_{l,ν} = 0` whenever `l < ν`. -/
def IsDiagonallyImplicit (T : ExtendedButcherTableau r s) : Prop :=
  ∀ k : Fin r, ∀ l ν : Fin s, l < ν → T.matrix k l ν = 0

/-- Definitional unfolding of `IsDiagonallyImplicit`. -/
lemma isDiagonallyImplicit_def (T : ExtendedButcherTableau r s) :
    T.IsDiagonallyImplicit = ∀ k : Fin r, ∀ l ν : Fin s, l < ν → T.matrix k l ν = 0 := rfl

/-- Characterization of `IsDiagonallyImplicit` via lower-triangularity of all coupling matrices. -/
@[simp, grind =] lemma isDiagonallyImplicit_iff {T : ExtendedButcherTableau r s} :
    T.IsDiagonallyImplicit ↔ ∀ k : Fin r, ∀ l ν : Fin s, l < ν → T.matrix k l ν = 0 := Iff.rfl

/-- Every explicit extended Butcher tableau is diagonally implicit. -/
theorem IsExplicit.isDiagonallyImplicit {T : ExtendedButcherTableau r s} (h : T.IsExplicit) :
    T.IsDiagonallyImplicit := fun k l ν hlν ↦ h k l ν hlν.le

/-- An extended Butcher tableau has an explicit first stage at `c_0 = 0` if whenever stage index
`l` has value `0`, its node vanishes and row `l` of every coupling matrix vanishes. -/
def HasExplicitFirstStage (T : ExtendedButcherTableau r s) : Prop :=
  ∀ l : Fin s, l.val = 0 → T.nodes l = 0 ∧ ∀ k : Fin r, ∀ ν : Fin s, T.matrix k l ν = 0

/-- Definitional unfolding of `HasExplicitFirstStage`. -/
lemma hasExplicitFirstStage_def (T : ExtendedButcherTableau r s) :
    T.HasExplicitFirstStage =
      ∀ l : Fin s, l.val = 0 → T.nodes l = 0 ∧ ∀ k : Fin r, ∀ ν : Fin s, T.matrix k l ν = 0 := rfl

/-- Characterization of `HasExplicitFirstStage`. -/
@[simp, grind =] lemma hasExplicitFirstStage_iff {T : ExtendedButcherTableau r s} :
    T.HasExplicitFirstStage ↔
      ∀ l : Fin s, l.val = 0 → T.nodes l = 0 ∧ ∀ k : Fin r, ∀ ν : Fin s, T.matrix k l ν = 0 :=
  Iff.rfl

/-- At `r = 1`, `IsExplicit` agrees with `ButcherTableau.IsExplicit` under `equivButcherTableau`. -/
theorem isExplicit_one_iff_butcherTableau (T : ExtendedButcherTableau 1 s) :
    (equivButcherTableau s T).IsExplicit ↔ T.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff, isExplicit_iff]
  exact ⟨fun h k ↦ by rw [Subsingleton.elim k 0]; exact h, fun h ↦ h 0⟩

/-- At `r = 1`, `IsDiagonallyImplicit` agrees with `ButcherTableau.IsDiagonallyImplicit`. -/
theorem isDiagonallyImplicit_one_iff_butcherTableau (T : ExtendedButcherTableau 1 s) :
    (equivButcherTableau s T).IsDiagonallyImplicit ↔ T.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff, isDiagonallyImplicit_iff]
  exact ⟨fun h k ↦ by rw [Subsingleton.elim k 0]; exact h, fun h ↦ h 0⟩

/-- Total absolute matrix entry sum `∑_{k,l,ν} |a^{(k+1)}_{l,ν}|` bounding every stage row sum. -/
def totalMatrixNorm (T : ExtendedButcherTableau r s) : ℝ :=
  ∑ k : Fin r, ∑ l : Fin s, ∑ ν : Fin s, |T.matrix k l ν|

/-- Definitional unfolding of `totalMatrixNorm`. -/
lemma totalMatrixNorm_def (T : ExtendedButcherTableau r s) :
    T.totalMatrixNorm = ∑ k : Fin r, ∑ l : Fin s, ∑ ν : Fin s, |T.matrix k l ν| := rfl

/-- Non-negativity of `totalMatrixNorm`. -/
theorem totalMatrixNorm_nonneg (T : ExtendedButcherTableau r s) : 0 ≤ T.totalMatrixNorm :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For every stage `l : Fin s`, the sum of row norms across `k : Fin r` is bounded by
`T.totalMatrixNorm`. -/
theorem sum_abs_matrix_le_totalMatrixNorm (T : ExtendedButcherTableau r s) (l : Fin s) :
    (∑ k : Fin r, ∑ ν : Fin s, |T.matrix k l ν|) ≤ T.totalMatrixNorm := by
  rw [totalMatrixNorm_def]
  exact Finset.sum_le_sum fun k _ ↦
    Finset.single_le_sum (f := fun m : Fin s ↦ ∑ ν : Fin s, |T.matrix k m ν|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
end StructureAndNorms

/-! ### 2. Parametric and Exact Autonomous Stage and Step Operators -/

section StageOperators
variable {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Parametric multiderivative Runge–Kutta stage fixed-point map associated with jet operators
`D : Fin r → E → E`, step size `h : ℝ`, and initial state `y₀ : E`. -/
def stageMap (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) (l : Fin s) : E :=
  y₀ + ∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, T.matrix k l ν • D k (Y ν)

/-- Definitional unfolding of `stageMap`. -/
lemma stageMap_def (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.stageMap D h y₀ Y = fun l ↦
      y₀ + ∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, T.matrix k l ν • D k (Y ν) := rfl

/-- Componentwise evaluation of `stageMap` at stage `l : Fin s`. -/
@[simp, grind =] lemma stageMap_apply (T : ExtendedButcherTableau r s) (D : Fin r → E → E)
    (h : ℝ) (y₀ : E) (Y : Fin s → E) (l : Fin s) :
    T.stageMap D h y₀ Y l =
      y₀ + ∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, T.matrix k l ν • D k (Y ν) := rfl

/-- At zero step size `h = 0`, `stageMap` collapses identically to the constant tuple `y₀`. -/
@[simp, grind =] lemma stageMap_zero_step (T : ExtendedButcherTableau r s) (D : Fin r → E → E)
    (y₀ : E) (Y : Fin s → E) : T.stageMap D 0 y₀ Y = fun _ ↦ y₀ := by ext l; simp [stageMap_apply]

/-- Parametric multiderivative Runge–Kutta stage readout map advancing `y₀` via stage tuple `Y`. -/
def stageOut (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : E :=
  y₀ + ∑ k : Fin r, h ^ (k.val + 1) • ∑ l : Fin s, T.weights k l • D k (Y l)

/-- Definitional unfolding of `stageOut`. -/
lemma stageOut_def (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (h : ℝ) :
    T.stageOut D h = fun y₀ Y ↦
      y₀ + ∑ k : Fin r, h ^ (k.val + 1) • ∑ l : Fin s, T.weights k l • D k (Y l) := rfl

/-- Evaluation formula for `stageOut`. -/
@[simp, grind =] lemma stageOut_apply (T : ExtendedButcherTableau r s) (D : Fin r → E → E)
    (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.stageOut D h y₀ Y =
      y₀ + ∑ k : Fin r, h ^ (k.val + 1) • ∑ l : Fin s, T.weights k l • D k (Y l) := rfl

/-- At zero step size `h = 0`, `stageOut` returns the initial state `y₀`. -/
@[grind =] theorem stageOut_zero_step (T : ExtendedButcherTableau r s) (D : Fin r → E → E)
    (y₀ : E) (Y : Fin s → E) : T.stageOut D 0 y₀ Y = y₀ := by simp [stageOut_apply]

/-- A stage tuple `Y : Fin s → E` is a stage solution for `(T, D, h, y₀)` if it is a fixed point
of `T.stageMap D h y₀`. -/
def IsStageSolution (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : Prop :=
  T.stageMap D h y₀ Y = Y

/-- Definitional unfolding of `IsStageSolution`. -/
lemma isStageSolution_def (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : T.IsStageSolution D h y₀ Y = (T.stageMap D h y₀ Y = Y) := rfl

/-- Fixed-point characterization of `IsStageSolution`. -/
@[simp, grind =] lemma isStageSolution_iff {T : ExtendedButcherTableau r s} {D : Fin r → E → E}
    {h : ℝ} {y₀ : E} {Y : Fin s → E} : T.IsStageSolution D h y₀ Y ↔ T.stageMap D h y₀ Y = Y :=
  Iff.rfl

/-- Componentwise characterization of `IsStageSolution`. -/
theorem isStageSolution_iff_forall {T : ExtendedButcherTableau r s} {D : Fin r → E → E} {h : ℝ}
    {y₀ : E} {Y : Fin s → E} :
    T.IsStageSolution D h y₀ Y ↔ ∀ l : Fin s,
      y₀ + ∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, T.matrix k l ν • D k (Y ν) = Y l :=
  funext_iff

/-- At step size `h = 0`, `Y` solves the stage equations if and only if `Y = fun _ ↦ y₀`. -/
theorem isStageSolution_zero_step {T : ExtendedButcherTableau r s} {D : Fin r → E → E} {y₀ : E}
    {Y : Fin s → E} : T.IsStageSolution D 0 y₀ Y ↔ Y = fun _ ↦ y₀ := by
  rw [isStageSolution_iff, stageMap_zero_step, eq_comm]

/-- At `r = 1`, `stageMap` coincides with `ButcherTableau.stageMap` under `equivButcherTableau`. -/
theorem stageMap_one_eq_butcherTableau (T : ExtendedButcherTableau 1 s) (D : Fin 1 → E → E)
    (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    (equivButcherTableau s T).stageMap (D 0) h y₀ Y = T.stageMap D h y₀ Y := by
  ext l; simp [ButcherTableau.stageMap_apply, stageMap_apply]

/-- At `r = 1`, `stageOut` coincides with `ButcherTableau.stageOut` under `equivButcherTableau`. -/
theorem stageOut_one_eq_butcherTableau (T : ExtendedButcherTableau 1 s) (D : Fin 1 → E → E)
    (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    (equivButcherTableau s T).stageOut (D 0) h y₀ Y = T.stageOut D h y₀ Y := by
  simp [ButcherTableau.stageOut_apply, stageOut_apply]

/-- At `r = 1`, `IsStageSolution` coincides with `ButcherTableau.IsStageSolution`. -/
theorem isStageSolution_one_iff_butcherTableau (T : ExtendedButcherTableau 1 s)
    (D : Fin 1 → E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    (equivButcherTableau s T).IsStageSolution (D 0) h y₀ Y ↔ T.IsStageSolution D h y₀ Y := by
  rw [ButcherTableau.isStageSolution_iff, isStageSolution_iff, stageMap_one_eq_butcherTableau]

/-- If `T` has an explicit first stage, the `0`-th stage component equals `y₀` unconditionally. -/
theorem HasExplicitFirstStage.stageMap_apply_of_val_zero {T : ExtendedButcherTableau r s}
    (hT : T.HasExplicitFirstStage) (D : Fin r → E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E)
    {l : Fin s} (hl : l.val = 0) : T.stageMap D h y₀ Y l = y₀ := by
  simp [stageMap_apply, (hT l hl).2]

/-- Stage-by-stage triangular decoupling of `IsStageSolution` for diagonally implicit tableaux:
each stage `Y l` depends only on strictly prior stages `ν < l` and `Y l` itself. -/
theorem IsDiagonallyImplicit.isStageSolution_iff {T : ExtendedButcherTableau r s}
    (hT : T.IsDiagonallyImplicit) {D : Fin r → E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsStageSolution D h y₀ Y ↔
      ∀ l : Fin s, Y l = y₀ + ∑ k : Fin r,
        (h ^ (k.val + 1) • ∑ ν ∈ Finset.univ.filter (· < l), T.matrix k l ν • D k (Y ν) +
          (h ^ (k.val + 1) * T.matrix k l l) • D k (Y l)) := by
  rw [isStageSolution_iff_forall]
  refine forall_congr' fun l ↦ ?_
  have hrow : ∀ k : Fin r,
      h ^ (k.val + 1) • ∑ ν : Fin s, T.matrix k l ν • D k (Y ν) =
        h ^ (k.val + 1) • ∑ ν ∈ Finset.univ.filter (· < l), T.matrix k l ν • D k (Y ν) +
          (h ^ (k.val + 1) * T.matrix k l l) • D k (Y l) := fun k ↦ by
    have hsplit : (∑ ν : Fin s, T.matrix k l ν • D k (Y ν)) =
        (∑ ν ∈ Finset.univ.filter (· < l), T.matrix k l ν • D k (Y ν)) +
          T.matrix k l l • D k (Y l) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < l)]
      congr 1
      refine Finset.sum_eq_single l (fun ν hν hνl ↦ ?_) (fun hl ↦ ?_)
      · rw [Finset.mem_filter] at hν
        rw [hT k l ν (lt_of_le_of_ne (not_lt.mp hν.2) hνl.symm), zero_smul]
      · rw [Finset.mem_filter] at hl; exact (hl ⟨Finset.mem_univ l, lt_irrefl l⟩).elim
    rw [hsplit, smul_add, smul_smul]
  simp_rw [hrow, eq_comm]

/-- Stage-by-stage strictly lower-triangular characterization of `IsStageSolution` for explicit
extended Butcher tableaux. -/
theorem IsExplicit.isStageSolution_iff {T : ExtendedButcherTableau r s} (hT : T.IsExplicit)
    {D : Fin r → E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsStageSolution D h y₀ Y ↔ ∀ l : Fin s, Y l = y₀ + ∑ k : Fin r,
      h ^ (k.val + 1) • ∑ ν ∈ Finset.univ.filter (· < l), T.matrix k l ν • D k (Y ν) := by
  rw [hT.isDiagonallyImplicit.isStageSolution_iff]
  exact forall_congr' fun l ↦ by simp [hT _ l l le_rfl]
end StageOperators

section ExactAutonomousOperators
variable {r s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Exact autonomous multiderivative stage map using `exactJets Φ r`. -/
noncomputable def exactStageMap (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : Fin s → E := T.stageMap (exactJets Φ r) h y₀ Y

/-- Definitional unfolding of `exactStageMap`. -/
lemma exactStageMap_def (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : T.exactStageMap Φ h y₀ Y = T.stageMap (exactJets Φ r) h y₀ Y := rfl

/-- Componentwise evaluation of `exactStageMap`. -/
@[simp, grind =] lemma exactStageMap_apply (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ)
    (y₀ : E) (Y : Fin s → E) (l : Fin s) :
    T.exactStageMap Φ h y₀ Y l = y₀ + ∑ k : Fin r,
      h ^ (k.val + 1) • ∑ ν : Fin s, T.matrix k l ν • ODE.autonomousJet Φ (k.val + 1) (Y ν) := rfl

/-- Exact autonomous multiderivative stage readout map using `exactJets Φ r`. -/
noncomputable def exactStageOut (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : E := T.stageOut (exactJets Φ r) h y₀ Y

/-- Definitional unfolding of `exactStageOut`. -/
lemma exactStageOut_def (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : T.exactStageOut Φ h y₀ Y = T.stageOut (exactJets Φ r) h y₀ Y := rfl

/-- Evaluation formula for `exactStageOut`. -/
@[simp, grind =] lemma exactStageOut_apply (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ)
    (y₀ : E) (Y : Fin s → E) :
    T.exactStageOut Φ h y₀ Y = y₀ + ∑ k : Fin r,
      h ^ (k.val + 1) • ∑ l : Fin s, T.weights k l • ODE.autonomousJet Φ (k.val + 1) (Y l) := rfl

/-- Exact autonomous stage-solution predicate `T.IsStageSolution (exactJets Φ r) h y₀ Y`. -/
def IsExactStageSolution (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : Prop := T.IsStageSolution (exactJets Φ r) h y₀ Y

/-- Definitional unfolding of `IsExactStageSolution`. -/
lemma isExactStageSolution_def (T : ExtendedButcherTableau r s) (Φ : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : T.IsExactStageSolution Φ h y₀ Y = T.IsStageSolution (exactJets Φ r) h y₀ Y :=
  rfl

/-- Fixed-point characterization of `IsExactStageSolution` in terms of `exactStageMap`. -/
@[simp, grind =] lemma isExactStageSolution_iff {T : ExtendedButcherTableau r s} {Φ : E → E}
    {h : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsExactStageSolution Φ h y₀ Y ↔ T.exactStageMap Φ h y₀ Y = Y := Iff.rfl

/-- Equivalence between `IsExactStageSolution` and `IsStageSolution (exactJets Φ r)`. -/
theorem isExactStageSolution_iff_isStageSolution {T : ExtendedButcherTableau r s} {Φ : E → E}
    {h : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsExactStageSolution Φ h y₀ Y ↔ T.IsStageSolution (exactJets Φ r) h y₀ Y := Iff.rfl
end ExactAutonomousOperators

/-! ### 3. Local Closed-Ball Contraction Solvability and Two-Jet Perturbation Stability -/

section LocalContractionAndPerturbation
variable {r s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma jet_lincomb_sub (w : Fin r → Fin s → ℝ) (F G : Fin r → Fin s → E) (h : ℝ) :
    (∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, w k ν • F k ν) -
      (∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, w k ν • G k ν) =
      ∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, w k ν • (F k ν - G k ν) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  exact congrArg (h ^ (k.val + 1) • ·) (Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm)

private lemma norm_jet_lincomb_le {w : Fin r → Fin s → ℝ} {F : Fin r → Fin s → E} {C : ℝ}
    (h : ℝ) (hF : ∀ k ν, ‖F k ν‖ ≤ C) :
    ‖∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s, w k ν • F k ν‖ ≤
      ∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |w k ν|) * C := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_))
    (pow_nonneg (abs_nonneg h) _)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hF k ν) (abs_nonneg _)

/-- Forward invariance of `Metric.closedBall y₀ R` under `T.stageMap D h y₀` when each jet `D k`
is bounded by `M` on the closed ball and the row-weighted step sum is at most `R`. -/
theorem stageMap_mem_closedBall (T : ExtendedButcherTableau r s) {D : Fin r → E → E}
    {h R M : ℝ} {y₀ : E} {Y : Fin s → E} (hY : ∀ ν : Fin s, Y ν ∈ Metric.closedBall y₀ R)
    (hM : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ‖D k u‖ ≤ M)
    (hR : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * max M 0) ≤ R)
    (l : Fin s) : T.stageMap D h y₀ Y l ∈ Metric.closedBall y₀ R := by
  rw [Metric.mem_closedBall, dist_eq_norm, stageMap_apply, add_sub_cancel_left]
  exact (norm_jet_lincomb_le h fun k ν ↦ (hM k (Y ν) (hY ν)).trans (le_max_left M 0)).trans (hR l)

/-- Componentwise Lipschitz contraction estimate for `stageMap` on `Metric.closedBall y₀ R`. -/
theorem norm_stageMap_sub_le_on_closedBall (T : ExtendedButcherTableau r s) {D : Fin r → E → E}
    {h R L θ : ℝ} {y₀ : E} {Y Z : Fin s → E}
    (hY : ∀ ν : Fin s, Y ν ∈ Metric.closedBall y₀ R)
    (hZ : ∀ ν : Fin s, Z ν ∈ Metric.closedBall y₀ R)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ L * ‖u - v‖)
    (hθ : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * L) ≤ θ)
    (l : Fin s) : ‖T.stageMap D h y₀ Y l - T.stageMap D h y₀ Z l‖ ≤ max θ 0 * ‖Y - Z‖ := by
  by_cases hYZ : Y = Z
  · subst hYZ; simp
  rw [stageMap_apply, stageMap_apply, add_sub_add_left_eq_sub,
    jet_lincomb_sub (fun k ν ↦ T.matrix k l ν)]
  cases r with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]; positivity
  | succ r' =>
    have hex : ∃ ν : Fin s, Y ν ≠ Z ν := by
      by_contra hall; push Not at hall; exact hYZ (funext hall)
    obtain ⟨ν₀, hν₀⟩ := hex
    have hL_nn : 0 ≤ L := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hLip 0 (Y ν₀) (hY ν₀) (Z ν₀) (hZ ν₀)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hν₀))
    refine (norm_jet_lincomb_le h fun k ν ↦ (hLip k (Y ν) (hY ν) (Z ν) (hZ ν)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) ν) hL_nn)).trans ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((hθ l).trans (le_max_left θ 0)) (norm_nonneg _)

/-- **Local Stage Defect Stability**: if `Y` solves `T.IsStageSolution D h y₀ Y` in
`Metric.closedBall y₀ R` under contraction bound `θ < 1`, then for any tuple `Z` in the same ball,
`‖Y - Z‖ ≤ (1 - θ)⁻¹ * ‖T.stageMap D h y₀ Z - Z‖`. -/
theorem norm_sub_le_of_isStageSolution_closedBall (T : ExtendedButcherTableau r s)
    {D : Fin r → E → E} {h R L θ : ℝ} {y₀ : E} {Y Z : Fin s → E}
    (hY_sol : T.IsStageSolution D h y₀ Y)
    (hY : ∀ ν : Fin s, Y ν ∈ Metric.closedBall y₀ R)
    (hZ : ∀ ν : Fin s, Z ν ∈ Metric.closedBall y₀ R)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ L * ‖u - v‖)
    (hθ_lt : θ < 1)
    (hθ : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * L) ≤ θ) :
    ‖Y - Z‖ ≤ (1 - θ)⁻¹ * ‖T.stageMap D h y₀ Z - Z‖ := by
  by_cases hYZ : Y = Z
  · subst hYZ
    rw [sub_self, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hθ_lt).le) (norm_nonneg _)
  have hex : ∃ ν : Fin s, Y ν ≠ Z ν := by
    by_contra hall; push Not at hall; exact hYZ (funext hall)
  obtain ⟨ν₀, hν₀⟩ := hex
  have hθ_nn : 0 ≤ θ := by
    cases r with
    | zero => simpa using hθ ν₀
    | succ r' =>
      have hL_nn : 0 ≤ L := nonneg_of_mul_nonneg_left
        ((norm_nonneg _).trans (hLip 0 (Y ν₀) (hY ν₀) (Z ν₀) (hZ ν₀)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hν₀))
      exact (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (mul_nonneg (pow_nonneg (abs_nonneg h) _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        hL_nn).trans (hθ ν₀)
  have hcomp : ∀ l : Fin s, ‖(Y - Z) l‖ ≤ θ * ‖Y - Z‖ + ‖T.stageMap D h y₀ Z - Z‖ := fun l ↦ by
    have hsplit : Y l - Z l =
        (T.stageMap D h y₀ Y l - T.stageMap D h y₀ Z l) + (T.stageMap D h y₀ Z l - Z l) := by
      rw [congrFun hY_sol l, sub_add_sub_cancel]
    change ‖Y l - Z l‖ ≤ _
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_le_pi_norm (T.stageMap D h y₀ Z - Z) l))
    simpa [max_eq_left hθ_nn] using T.norm_stageMap_sub_le_on_closedBall hY hZ hLip hθ l
  have hsup := (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hθ_lt)]; linarith

/-- Uniqueness of stage solutions in `Metric.closedBall y₀ R` under the local contraction bound. -/
theorem eq_of_isStageSolution_closedBall (T : ExtendedButcherTableau r s)
    {D : Fin r → E → E} {h R L θ : ℝ} {y₀ : E} {Y₁ Y₂ : Fin s → E}
    (hY₁_sol : T.IsStageSolution D h y₀ Y₁) (hY₂_sol : T.IsStageSolution D h y₀ Y₂)
    (hY₁ : ∀ ν : Fin s, Y₁ ν ∈ Metric.closedBall y₀ R)
    (hY₂ : ∀ ν : Fin s, Y₂ ν ∈ Metric.closedBall y₀ R)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ L * ‖u - v‖)
    (hθ_lt : θ < 1)
    (hθ : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * L) ≤ θ) : Y₁ = Y₂ := by
  have hbd := T.norm_sub_le_of_isStageSolution_closedBall hY₁_sol hY₁ hY₂ hLip hθ_lt hθ
  rwa [hY₂_sol, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hbd

/-- **Two-Jet Stage Perturbation Stability**: sensitivity bound between stage solutions `Y₁, Y₂` in
`Metric.closedBall y₀ R` corresponding to two jet families `D₁, D₂` when `D₁` is `L`-Lipschitz on
the ball and satisfies contraction factor `θ < 1`. -/
theorem norm_stage_sub_of_two_jets_le (T : ExtendedButcherTableau r s)
    {D₁ D₂ : Fin r → E → E} {h R L θ : ℝ} {y₀ : E} {Y₁ Y₂ : Fin s → E}
    (hY₁_sol : T.IsStageSolution D₁ h y₀ Y₁) (hY₂_sol : T.IsStageSolution D₂ h y₀ Y₂)
    (hY₁ : ∀ l : Fin s, Y₁ l ∈ Metric.closedBall y₀ R)
    (hY₂ : ∀ l : Fin s, Y₂ l ∈ Metric.closedBall y₀ R)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D₁ k u - D₁ k v‖ ≤ L * ‖u - v‖)
    (hθ_lt : θ < 1)
    (hθ : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * L) ≤ θ) :
    ‖Y₁ - Y₂‖ ≤ (1 - θ)⁻¹ * ‖fun l ↦ ∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s,
      T.matrix k l ν • (D₁ k (Y₂ ν) - D₂ k (Y₂ ν))‖ := by
  refine (T.norm_sub_le_of_isStageSolution_closedBall hY₁_sol hY₁ hY₂ hLip hθ_lt hθ).trans_eq ?_
  congr 2; ext l
  rw [Pi.sub_apply, ← congrFun hY₂_sol l, stageMap_apply, stageMap_apply, add_sub_add_left_eq_sub,
    jet_lincomb_sub (fun k ν ↦ T.matrix k l ν)]

/-- **Two-Jet Readout Perturbation Stability**: sensitivity bound on
`‖T.stageOut D₁ h y₀ Y₁ - T.stageOut D₂ h y₀ Y₂‖` induced by two jet families `D₁, D₂`. -/
theorem norm_stageOut_sub_of_two_jets_le (T : ExtendedButcherTableau r s)
    {D₁ D₂ : Fin r → E → E} {h R L θ : ℝ} {y₀ : E} {Y₁ Y₂ : Fin s → E}
    (hY₁_sol : T.IsStageSolution D₁ h y₀ Y₁) (hY₂_sol : T.IsStageSolution D₂ h y₀ Y₂)
    (hY₁ : ∀ l : Fin s, Y₁ l ∈ Metric.closedBall y₀ R)
    (hY₂ : ∀ l : Fin s, Y₂ l ∈ Metric.closedBall y₀ R)
    (hL : 0 ≤ L)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D₁ k u - D₁ k v‖ ≤ L * ‖u - v‖)
    (hθ_lt : θ < 1)
    (hθ : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * L) ≤ θ) :
    ‖T.stageOut D₁ h y₀ Y₁ - T.stageOut D₂ h y₀ Y₂‖ ≤
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ l : Fin s, |T.weights k l|) * L) *
        ((1 - θ)⁻¹ * ‖fun l ↦ ∑ k : Fin r, h ^ (k.val + 1) • ∑ ν : Fin s,
          T.matrix k l ν • (D₁ k (Y₂ ν) - D₂ k (Y₂ ν))‖) +
      ‖∑ k : Fin r, h ^ (k.val +
          1) • ∑ l : Fin s, T.weights k l • (D₁ k (Y₂ l) - D₂ k (Y₂ l))‖ := by
  have hsplit : T.stageOut D₁ h y₀ Y₁ - T.stageOut D₂ h y₀ Y₂ =
      (∑ k : Fin r, h ^ (k.val + 1) • ∑ l : Fin s, T.weights k l • (D₁ k (Y₁ l) - D₁ k (Y₂ l))) +
      (∑ k : Fin r, h ^ (k.val +
          1) • ∑ l : Fin s, T.weights k l • (D₁ k (Y₂ l) - D₂ k (Y₂ l))) := by
    rw [← jet_lincomb_sub T.weights, ← jet_lincomb_sub T.weights, stageOut_apply, stageOut_apply]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have hw_nn : 0 ≤ ∑ k : Fin r, |h| ^ (k.val + 1) * (∑ l : Fin s, |T.weights k l|) * L :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (mul_nonneg (pow_nonneg (abs_nonneg h) _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hL
  refine (norm_jet_lincomb_le h fun k l ↦ (hLip k (Y₁ l) (hY₁ l) (Y₂ l) (hY₂ l)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y₁ - Y₂) l) hL)).trans ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (T.norm_stage_sub_of_two_jets_le hY₁_sol hY₂_sol hY₁ hY₂ hLip hθ_lt hθ) hw_nn

/-- Explicit positive local step-size threshold guaranteeing that `T.stageMap D h y₀` maps
`Metric.closedBall y₀ R` into itself and is a `(1 / 2)`-contraction whenever `|h|` is at most
`T.localStepThreshold R M L`. -/
noncomputable def localStepThreshold (T : ExtendedButcherTableau r s) (R M L : ℝ) : ℝ :=
  min 1 (min (R / (T.totalMatrixNorm * max M 0 + 1))
    ((1 / 2) / (T.totalMatrixNorm * max L 0 + 1)))

/-- Definitional unfolding of `localStepThreshold`. -/
lemma localStepThreshold_def (T : ExtendedButcherTableau r s) (R M L : ℝ) :
    T.localStepThreshold R M L = min 1 (min (R / (T.totalMatrixNorm * max M 0 + 1))
      ((1 / 2) / (T.totalMatrixNorm * max L 0 + 1))) := rfl

/-- Strict positivity of `T.localStepThreshold R M L` whenever `0 < R`. -/
theorem localStepThreshold_pos (T : ExtendedButcherTableau r s) {R : ℝ} (hR : 0 < R) (M L : ℝ) :
    0 < T.localStepThreshold R M L := by
  rw [localStepThreshold_def]
  have hM_den : 0 < T.totalMatrixNorm * max M 0 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg T.totalMatrixNorm_nonneg (le_max_right M 0)) zero_lt_one
  have hL_den : 0 < T.totalMatrixNorm * max L 0 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg T.totalMatrixNorm_nonneg (le_max_right L 0)) zero_lt_one
  exact lt_min zero_lt_one (lt_min (div_pos hR hM_den) (div_pos (by norm_num) hL_den))

/-- `T.localStepThreshold R M L` never exceeds `1`. -/
theorem localStepThreshold_le_one (T : ExtendedButcherTableau r s) (R M L : ℝ) :
    T.localStepThreshold R M L ≤ 1 := min_le_left _ _

private lemma row_sum_le_of_abs_le_localStepThreshold (T : ExtendedButcherTableau r s)
    {R M L h : ℝ} (hh : |h| ≤ T.localStepThreshold R M L) (l : Fin s) :
    (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * max M 0) ≤ R ∧
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * max L 0) ≤ 1 / 2 := by
  have hh1 : |h| ≤ 1 := hh.trans (T.localStepThreshold_le_one R M L)
  have hhR : |h| ≤ R / (T.totalMatrixNorm * max M 0 + 1) :=
    hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhL : |h| ≤ (1 / 2) / (T.totalMatrixNorm * max L 0 + 1) :=
    hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbound : ∀ (C : ℝ), 0 ≤ C →
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * C) ≤
        |h| * (T.totalMatrixNorm * C + 1) := fun C hC ↦ by
    calc
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * C)
          ≤ ∑ k : Fin r, |h| * (∑ ν : Fin s, |T.matrix k l ν|) * C :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_of_le_one (abs_nonneg h) hh1 (Nat.succ_ne_zero k.val))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hC
      _ = |h| * ((∑ k : Fin r, ∑ ν : Fin s, |T.matrix k l ν|) * C) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ |h| * (T.totalMatrixNorm * C + 1) := mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_totalMatrixNorm l) hC])
        (abs_nonneg h)
  have hM_den : 0 < T.totalMatrixNorm * max M 0 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg T.totalMatrixNorm_nonneg (le_max_right M 0)) zero_lt_one
  have hL_den : 0 < T.totalMatrixNorm * max L 0 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg T.totalMatrixNorm_nonneg (le_max_right L 0)) zero_lt_one
  exact ⟨(hbound (max M 0) (le_max_right M 0)).trans ((le_div_iff₀ hM_den).mp hhR),
    (hbound (max L 0) (le_max_right L 0)).trans ((le_div_iff₀ hL_den).mp hhL)⟩

/-- Uniqueness of stage solutions in `Metric.closedBall y₀ R` whenever
`|h| ≤ T.localStepThreshold R M L` (valid without completeness of `E`). -/
theorem eq_of_isStageSolution_closedBall_of_abs_le (T : ExtendedButcherTableau r s)
    {D : Fin r → E → E} {h R M L : ℝ} {y₀ : E} {Y₁ Y₂ : Fin s → E}
    (hY₁_sol : T.IsStageSolution D h y₀ Y₁) (hY₂_sol : T.IsStageSolution D h y₀ Y₂)
    (hY₁ : ∀ l : Fin s, Y₁ l ∈ Metric.closedBall y₀ R)
    (hY₂ : ∀ l : Fin s, Y₂ l ∈ Metric.closedBall y₀ R)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ L * ‖u - v‖)
    (hh : |h| ≤ T.localStepThreshold R M L) : Y₁ = Y₂ :=
  T.eq_of_isStageSolution_closedBall hY₁_sol hY₂_sol hY₁ hY₂
    (fun k u hu v hv ↦
      (hLip k u hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
    (by norm_num : (1 / 2 : ℝ) < 1) fun l ↦ (T.row_sum_le_of_abs_le_localStepThreshold hh l).2

section CompleteSpace
variable [CompleteSpace E]

/-- **Quantitative Local Closed-Ball Contraction Existence and Uniqueness**: on a Banach space `E`,
if `0 ≤ R`, `θ ∈ [0, 1)`, and `T.stageMap D h y₀` satisfies the closed-ball invariance and
`θ`-contraction bounds on `Metric.closedBall y₀ R`, then there exists a unique stage tuple in the
closed ball solving `T.IsStageSolution D h y₀ Y`. -/
theorem existsUnique_isStageSolution_closedBall_of_le (T : ExtendedButcherTableau r s)
    {D : Fin r → E → E} {h R M L θ : ℝ} (y₀ : E) (hR₀ : 0 ≤ R) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hM : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ‖D k u‖ ≤ M)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ L * ‖u - v‖)
    (hR_bd : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * max M 0) ≤ R)
    (hθ_bd : ∀ l : Fin s,
      (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * max L 0) ≤ θ) :
    ∃! Y : Fin s → E, (∀ l : Fin s, Y l ∈ Metric.closedBall y₀ R) ∧
      T.IsStageSolution D h y₀ Y := by
  let S : Set (Fin s → E) := {Y | ∀ l : Fin s, Y l ∈ Metric.closedBall y₀ R}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ l : Fin s, (fun Y : Fin s → E ↦ Y l) ⁻¹' Metric.closedBall y₀ R := by
      ext Y; simp [S]
    rw [hS_eq]
    exact isClosed_iInter fun l ↦ Metric.isClosed_closedBall.preimage (continuous_apply l)
  have hmaps : MapsTo (T.stageMap D h y₀) S S :=
    fun Y hY l ↦ T.stageMap_mem_closedBall hY hM hR_bd l
  have hLip' : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ max L 0 * ‖u - v‖ := fun k u hu v hv ↦
    (hLip k u hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hcontr : ContractingWith ⟨θ, hθ.1⟩ (hmaps.restrict (T.stageMap D h y₀) S S) := by
    refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun Y Z ↦ ?_⟩
    change dist (T.stageMap D h y₀ Y.val) (T.stageMap D h y₀ Z.val) ≤ θ * dist Y.val Z.val
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hθ.1 (norm_nonneg _))).2 fun l ↦ ?_
    simpa [max_eq_left hθ.1] using T.norm_stageMap_sub_le_on_closedBall Y.property Z.property
        hLip' hθ_bd l
  have hy₀_mem : (fun _ : Fin s ↦ y₀) ∈ S := fun _ ↦ Metric.mem_closedBall_self hR₀
  obtain ⟨Y, hY_mem, hY_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' hS_closed.isComplete hmaps hy₀_mem (edist_ne_top _ _)
  exact ⟨Y, ⟨hY_mem, hY_fix⟩, fun Y' ⟨hY'_mem, hY'_sol⟩ ↦
    T.eq_of_isStageSolution_closedBall hY'_sol hY_fix hY'_mem hY_mem hLip' hθ.2 hθ_bd⟩

/-- **Local Ball Contraction Solvability Theorem**: on a Banach space `E`, if each jet `D k` is
bounded by `M` and `L`-Lipschitz on `Metric.closedBall y₀ R` (`R > 0`), then for every step size
`h` with `|h| ≤ T.localStepThreshold R M L` (where `T.localStepThreshold R M L > 0`), there exists
a unique stage solution in `Metric.closedBall y₀ R`. -/
theorem existsUnique_isStageSolution_closedBall (T : ExtendedButcherTableau r s)
    {D : Fin r → E → E} {h R M L : ℝ} (y₀ : E) (hR : 0 < R)
    (hM : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ‖D k u‖ ≤ M)
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ L * ‖u - v‖)
    (hh : |h| ≤ T.localStepThreshold R M L) :
    ∃! Y : Fin s → E, (∀ l : Fin s, Y l ∈ Metric.closedBall y₀ R) ∧
      T.IsStageSolution D h y₀ Y :=
  T.existsUnique_isStageSolution_closedBall_of_le y₀ hR.le ⟨by norm_num, by norm_num⟩ hM hLip
    (fun l ↦ (T.row_sum_le_of_abs_le_localStepThreshold hh l).1)
    (fun l ↦ (T.row_sum_le_of_abs_le_localStepThreshold hh l).2)
end CompleteSpace
end LocalContractionAndPerturbation

/-! ### 4. Quadrature Order, Stage Order, and Kastlunger–Wanner Consistency -/

section OrderAndConsistency
variable {r s : ℕ}

/-- Hermite–Birkhoff quadrature order `B(q)` for an extended Butcher tableau: exact integration of
polynomials of degree `< q` via nodal jet evaluations up to order `r`. -/
def HasQuadratureOrder (T : ExtendedButcherTableau r s) (q : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 q,
    (∑ k : Fin r, if k.val + 1 ≤ m then
      ∑ l : Fin s, T.weights k l * T.nodes l ^ (m - (k.val + 1)) / ((m - (k.val + 1)).factorial : ℝ)
    else 0) = 1 / (m.factorial : ℝ)

/-- Definitional unfolding of `HasQuadratureOrder`. -/
lemma hasQuadratureOrder_def (T : ExtendedButcherTableau r s) (q : ℕ) :
    T.HasQuadratureOrder q = ∀ m ∈ Finset.Icc 1 q,
      (∑ k : Fin r, if k.val + 1 ≤ m then
        ∑ l : Fin s, T.weights k l * T.nodes l ^ (m - (k.val + 1)) / ((m - (k.val +
            1)).factorial : ℝ)
      else 0) = 1 / (m.factorial : ℝ) := rfl

/-- Characterization of `HasQuadratureOrder`. -/
@[simp, grind =] lemma hasQuadratureOrder_iff {T : ExtendedButcherTableau r s} {q : ℕ} :
    T.HasQuadratureOrder q ↔ ∀ m ∈ Finset.Icc 1 q,
      (∑ k : Fin r, if k.val + 1 ≤ m then
        ∑ l : Fin s, T.weights k l * T.nodes l ^ (m - (k.val + 1)) / ((m - (k.val +
            1)).factorial : ℝ)
      else 0) = 1 / (m.factorial : ℝ) := Iff.rfl

/-- Every extended Butcher tableau vacuously has quadrature order `0`. -/
theorem hasQuadratureOrder_zero (T : ExtendedButcherTableau r s) : T.HasQuadratureOrder 0 := by
  simp [hasQuadratureOrder_iff]

/-- Downward monotonicity of `HasQuadratureOrder`. -/
theorem HasQuadratureOrder.mono {T : ExtendedButcherTableau r s} {q₁ q₂ : ℕ}
    (hq : T.HasQuadratureOrder q₂) (hle : q₁ ≤ q₂) : T.HasQuadratureOrder q₁ :=
  fun m hm ↦ hq m (Finset.Icc_subset_Icc_right hle hm)

/-- Hermite–Birkhoff stage order `C(q)` for an extended Butcher tableau: exact reproduction of
degree-`q` polynomials at every stage abscissa `c_l`. -/
def HasStageOrder (T : ExtendedButcherTableau r s) (q : ℕ) : Prop :=
  ∀ l : Fin s, ∀ m ∈ Finset.Icc 1 q,
    (∑ k : Fin r, if k.val + 1 ≤ m then
      ∑ ν : Fin s, T.matrix k l ν * T.nodes ν ^ (m - (k.val + 1)) / ((m - (k.val +
          1)).factorial : ℝ)
    else 0) = T.nodes l ^ m / (m.factorial : ℝ)

/-- Definitional unfolding of `HasStageOrder`. -/
lemma hasStageOrder_def (T : ExtendedButcherTableau r s) (q : ℕ) :
    T.HasStageOrder q = ∀ l : Fin s, ∀ m ∈ Finset.Icc 1 q,
      (∑ k : Fin r, if k.val + 1 ≤ m then
        ∑ ν : Fin s, T.matrix k l ν * T.nodes ν ^ (m - (k.val + 1)) / ((m - (k.val +
            1)).factorial : ℝ)
      else 0) = T.nodes l ^ m / (m.factorial : ℝ) := rfl

/-- Characterization of `HasStageOrder`. -/
@[simp, grind =] lemma hasStageOrder_iff {T : ExtendedButcherTableau r s} {q : ℕ} :
    T.HasStageOrder q ↔ ∀ l : Fin s, ∀ m ∈ Finset.Icc 1 q,
      (∑ k : Fin r, if k.val + 1 ≤ m then
        ∑ ν : Fin s, T.matrix k l ν * T.nodes ν ^ (m - (k.val + 1)) / ((m - (k.val +
            1)).factorial : ℝ)
      else 0) = T.nodes l ^ m / (m.factorial : ℝ) := Iff.rfl

/-- Every extended Butcher tableau vacuously has stage order `0`. -/
theorem hasStageOrder_zero (T : ExtendedButcherTableau r s) : T.HasStageOrder 0 := by
  simp [hasStageOrder_iff]

/-- Downward monotonicity of `HasStageOrder`. -/
theorem HasStageOrder.mono {T : ExtendedButcherTableau r s} {q₁ q₂ : ℕ}
    (hq : T.HasStageOrder q₂) (hle : q₁ ≤ q₂) : T.HasStageOrder q₁ :=
  fun l m hm ↦ hq l m (Finset.Icc_subset_Icc_right hle hm)

/-- At `r = 1`, `HasQuadratureOrder 1` coincides with `ButcherTableau.IsOrderOne`. -/
theorem hasQuadratureOrder_one_iff_butcherTableau_isOrderOne (T : ExtendedButcherTableau 1 s) :
    T.HasQuadratureOrder 1 ↔ (equivButcherTableau s T).IsOrderOne := by
  simp [hasQuadratureOrder_iff, ButcherTableau.isOrderOne_iff]

/-- At `r = 1`, `HasStageOrder 1` coincides with `ButcherTableau.IsNodeConsistent`. -/
theorem hasStageOrder_one_iff_butcherTableau_isNodeConsistent (T : ExtendedButcherTableau 1 s) :
    T.HasStageOrder 1 ↔ (equivButcherTableau s T).IsNodeConsistent := by
  simp [hasStageOrder_iff, ButcherTableau.isNodeConsistent_iff, eq_comm]

section ConsistencyOnNormedSpace
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Local truncation consistency of order `q` on a normed space `E`: along every autonomous
trajectory `y'(t) = Φ(y(t))` of a `C^{q+r}` vector field `Φ : E → E`, at every initial time `t₀`
there exist a ball radius `R > 0` and an exact stage-solution family `Y(h)` near `h = 0` whose
readout defect satisfies `T.exactStageOut Φ h (y t₀) (Y h) - y (t₀ + h) = O(h^{q+1})` as `h → 0`. -/
def HasConsistencyOrderOn (T : ExtendedButcherTableau r s) (q : ℕ) : Prop :=
  ∀ (Φ : E → E), ContDiff ℝ (q + r : ℕ) Φ →
    ∀ (y : ℝ → E), (∀ t : ℝ, HasDerivAt y (Φ (y t)) t) →
      ∀ t₀ : ℝ, ∃ R > 0, ∃ Y : ℝ → Fin s → E,
        (∀ᶠ h in 𝓝 0, (∀ l : Fin s, Y h l ∈ Metric.closedBall (y t₀) R) ∧
          T.IsExactStageSolution Φ h (y t₀) (Y h)) ∧
        (fun h ↦ T.exactStageOut Φ h (y t₀) (Y h) - y (t₀ + h)) =O[𝓝 0] fun h ↦ h ^ (q + 1)

/-- Definitional unfolding of `HasConsistencyOrderOn`. -/
lemma hasConsistencyOrderOn_def (T : ExtendedButcherTableau r s) (q : ℕ) :
    T.HasConsistencyOrderOn E q = (∀ (Φ : E → E), ContDiff ℝ (q + r : ℕ) Φ →
      ∀ (y : ℝ → E), (∀ t : ℝ, HasDerivAt y (Φ (y t)) t) →
        ∀ t₀ : ℝ, ∃ R > 0, ∃ Y : ℝ → Fin s → E,
          (∀ᶠ h in 𝓝 0, (∀ l : Fin s, Y h l ∈ Metric.closedBall (y t₀) R) ∧
            T.IsExactStageSolution Φ h (y t₀) (Y h)) ∧
          (fun h ↦ T.exactStageOut Φ h (y t₀) (Y h) - y (t₀ + h)) =O[𝓝 0] fun h ↦ h ^ (q + 1)) :=
  rfl

/-- Characterization of `HasConsistencyOrderOn`. -/
@[simp, grind =] lemma hasConsistencyOrderOn_iff {T : ExtendedButcherTableau r s} {q : ℕ} :
    T.HasConsistencyOrderOn E q ↔ ∀ (Φ : E → E), ContDiff ℝ (q + r : ℕ) Φ →
      ∀ (y : ℝ → E), (∀ t : ℝ, HasDerivAt y (Φ (y t)) t) →
        ∀ t₀ : ℝ, ∃ R > 0, ∃ Y : ℝ → Fin s → E,
          (∀ᶠ h in 𝓝 0, (∀ l : Fin s, Y h l ∈ Metric.closedBall (y t₀) R) ∧
            T.IsExactStageSolution Φ h (y t₀) (Y h)) ∧
          (fun h ↦ T.exactStageOut Φ h (y t₀) (Y h) - y (t₀ + h)) =O[𝓝 0] fun h ↦ h ^ (q + 1) :=
  Iff.rfl
end ConsistencyOnNormedSpace

section ConsistencyProofs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Specialization of `HasConsistencyOrderOn` to `C^∞` vector fields `ContDiff ℝ ∞ Φ`. -/
theorem HasConsistencyOrderOn.of_contDiff_infty {T : ExtendedButcherTableau r s} {q : ℕ}
    (hT : T.HasConsistencyOrderOn E q) {Φ : E → E} (hΦ : ContDiff ℝ ∞ Φ) {y : ℝ → E}
    (hy : ∀ t : ℝ, HasDerivAt y (Φ (y t)) t) (t₀ : ℝ) :
    ∃ R > 0, ∃ Y : ℝ → Fin s → E,
      (∀ᶠ h in 𝓝 0, (∀ l : Fin s, Y h l ∈ Metric.closedBall (y t₀) R) ∧
        T.IsExactStageSolution Φ h (y t₀) (Y h)) ∧
      (fun h ↦ T.exactStageOut Φ h (y t₀) (Y h) - y (t₀ + h)) =O[𝓝 0] fun h ↦ h ^ (q + 1) :=
  hT Φ (hΦ.of_le (by simp)) y hy t₀

/-- Any two stage-solution families `Y₁, Y₂` in `Metric.closedBall y₀ R` on which each jet `D k` is
`L`-Lipschitz coincide eventually for `h ∈ 𝓝 0`. -/
theorem eventually_eq_of_isStageSolution_closedBall (T : ExtendedButcherTableau r s)
    {D : Fin r → E → E} {R L : ℝ} {y₀ : E} {Y₁ Y₂ : ℝ → Fin s → E}
    (hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖D k u - D k v‖ ≤ L * ‖u - v‖)
    (hY₁ : ∀ᶠ h in 𝓝 0, (∀ l : Fin s, Y₁ h l ∈ Metric.closedBall y₀ R) ∧
      T.IsStageSolution D h y₀ (Y₁ h))
    (hY₂ : ∀ᶠ h in 𝓝 0, (∀ l : Fin s, Y₂ h l ∈ Metric.closedBall y₀ R) ∧
      T.IsStageSolution D h y₀ (Y₂ h)) : Y₁ =ᶠ[𝓝 0] Y₂ := by
  have hpos := T.localStepThreshold_pos zero_lt_one 0 L
  filter_upwards [hY₁, hY₂, Metric.closedBall_mem_nhds (0 : ℝ) hpos]
    with h ⟨hY₁_b, hY₁_s⟩ ⟨hY₂_b, hY₂_s⟩ hh
  have hh' : |h| ≤ T.localStepThreshold 1 0 L := by simpa [Real.dist_eq] using hh
  exact T.eq_of_isStageSolution_closedBall hY₁_s hY₂_s hY₁_b hY₂_b
    (fun k u hu v hv ↦
      (hLip k u hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
    (by norm_num) fun l ↦ (T.row_sum_le_of_abs_le_localStepThreshold hh' l).2

private lemma exists_closedBall_jet_bounds {Φ : E → E} (hΦ : ContDiff ℝ (r : ℕ) Φ) (y₀ : E) :
    ∃ R > 0, ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ‖exactJets Φ r k u‖ ≤ M) ∧
      (∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
        ‖exactJets Φ r k u - exactJets Φ r k v‖ ≤ L * ‖u - v‖) := by
  have hc1 : ∀ k : Fin r, ContDiff ℝ 1 (exactJets Φ r k) := fun k ↦ by
    rw [exactJets_def]
    exact ODE.contDiff_autonomousJet hΦ (by exact_mod_cast (by omega : 1 + (k.val + 1) ≤ r + 1))
  have hinter : (⋂ k : Fin r,
      {u : E | ‖fderiv ℝ (exactJets Φ r k) u‖ ≤ ‖fderiv ℝ (exactJets Φ r k) y₀‖ + 1}) ∈ 𝓝 y₀ :=
    Filter.iInter_mem.mpr fun k ↦
      (((hc1 k).continuous_fderiv one_ne_zero).norm.continuousAt).eventually
        (ge_mem_nhds (by linarith))
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hinter
  let L : ℝ := ∑ k : Fin r, (‖fderiv ℝ (exactJets Φ r k) y₀‖ + 1)
  let M : ℝ := (∑ k : Fin r, ‖exactJets Φ r k y₀‖) + L * R
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) zero_le_one
  have hM_nn : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg hL_nn hR.le)
  have hLip : ∀ k : Fin r, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖exactJets Φ r k u - exactJets Φ r k v‖ ≤ L * ‖u - v‖ := fun k u hu v hv ↦ by
    refine (convex_closedBall y₀ R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ ((hc1 k).differentiable one_ne_zero) w) (fun w hw ↦ ?_) hv hu
    exact ((Set.mem_iInter.mp (hsub hw)) k).trans
      (Finset.single_le_sum (f := fun j : Fin r ↦ ‖fderiv ℝ (exactJets Φ r j) y₀‖ + 1)
        (fun _ _ ↦ add_nonneg (norm_nonneg _) zero_le_one) (Finset.mem_univ k))
  refine ⟨R, hR, M, hM_nn, L, hL_nn, fun k u hu ↦ ?_, hLip⟩
  have huR : ‖u - y₀‖ ≤ R := by simpa [dist_eq_norm] using hu
  have hk0 : ‖exactJets Φ r k y₀‖ ≤ ∑ j : Fin r, ‖exactJets Φ r j y₀‖ :=
    Finset.single_le_sum (f := fun j : Fin r ↦ ‖exactJets Φ r j y₀‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
  exact (norm_le_insert' _ _).trans (add_le_add hk0
    ((hLip k u hu y₀ (Metric.mem_closedBall_self hR.le)).trans
      (mul_le_mul_of_nonneg_left huR hL_nn)))

/-- Any two exact stage-solution families `Y₁, Y₂` converging componentwise to `y₀` as `h → 0`
for a `C^r` autonomous vector field `Φ` coincide eventually on `𝓝 0`. -/
theorem eventually_eq_of_isExactStageSolution_tendsto (T : ExtendedButcherTableau r s)
    {Φ : E → E} (hΦ : ContDiff ℝ (r : ℕ) Φ) {y₀ : E} {Y₁ Y₂ : ℝ → Fin s → E}
    (hY₁_lim : ∀ l : Fin s, Tendsto (fun h ↦ Y₁ h l) (𝓝 0) (𝓝 y₀))
    (hY₂_lim : ∀ l : Fin s, Tendsto (fun h ↦ Y₂ h l) (𝓝 0) (𝓝 y₀))
    (hY₁_sol : ∀ᶠ h in 𝓝 0, T.IsExactStageSolution Φ h y₀ (Y₁ h))
    (hY₂_sol : ∀ᶠ h in 𝓝 0, T.IsExactStageSolution Φ h y₀ (Y₂ h)) : Y₁ =ᶠ[𝓝 0] Y₂ := by
  obtain ⟨R, hR, -, -, L, -, -, hLip⟩ := exists_closedBall_jet_bounds (r := r) hΦ y₀
  have hball₁ := Filter.eventually_all.mpr fun l ↦
    (hY₁_lim l).eventually (Metric.closedBall_mem_nhds y₀ hR)
  have hball₂ := Filter.eventually_all.mpr fun l ↦
    (hY₂_lim l).eventually (Metric.closedBall_mem_nhds y₀ hR)
  exact T.eventually_eq_of_isStageSolution_closedBall hLip (hball₁.and hY₁_sol) (hball₂.and hY₂_sol)

private lemma contDiff_iteratedDeriv_add {g : ℝ → E} {d k : ℕ}
    (hg : ContDiff ℝ ((d + k : ℕ) : ℕ∞ω) g) : ContDiff ℝ (d : ℕ) (iteratedDeriv k g) := by
  have hg' : ContDiff ℝ (d + k : ℕ) g := hg
  rw [contDiff_nat_iff_iteratedDeriv] at hg' ⊢
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩ <;>
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
  · exact hg'.1 (m + k) (by omega)
  · exact hg'.2 (m + k) (by omega)

private lemma taylor_comp_linear_isBigO {g : ℝ → E} {d : ℕ}
    (hg : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) g) (t₀ c : ℝ) :
    (fun h : ℝ ↦ g (t₀ + c * h) -
      ∑ m ∈ Finset.range (d + 1), ((c * h) ^ m / (m.factorial : ℝ)) • iteratedDeriv m g t₀)
        =O[𝓝 0] fun h ↦ h ^ (d + 1) := by
  have ho := (taylor_isLittleO_univ (x₀ := t₀) (n := d + 1) hg).isBigO
  have htop : (fun x : ℝ ↦
      ((x - t₀) ^ (d + 1) / ((d + 1).factorial : ℝ)) • iteratedDeriv (d + 1) g t₀)
        =O[𝓝 t₀] fun x ↦ (x - t₀) ^ (d + 1) := by
    refine Asymptotics.IsBigO.of_bound (‖iteratedDeriv (d + 1) g t₀‖ / ((d + 1).factorial : ℝ)) ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, Real.norm_eq_abs]
    exact le_of_eq (by ring)
  have hsum : (fun x ↦ g x -
      ∑ m ∈ Finset.range (d + 1), ((x - t₀) ^ m / (m.factorial : ℝ)) • iteratedDeriv m g t₀)
        =O[𝓝 t₀] fun x ↦ (x - t₀) ^ (d + 1) := by
    refine (ho.add htop).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [taylor_within_apply, Finset.sum_range_succ]
    simp only [iteratedDerivWithin_univ, inv_mul_eq_div]; abel
  have htend : Tendsto (fun h : ℝ ↦ t₀ + c * h) (𝓝 0) (𝓝 t₀) :=
    Continuous.tendsto' (by fun_prop) 0 t₀ (by ring)
  have hpow : (fun h : ℝ ↦ ((t₀ + c * h) - t₀) ^ (d + 1)) =O[𝓝 0] fun h ↦ h ^ (d + 1) := by
    refine Asymptotics.IsBigO.of_bound (|c| ^ (d + 1)) (Eventually.of_forall fun h ↦ ?_)
    simp [add_sub_cancel_left, mul_pow]
  refine ((hsum.comp_tendsto htend).trans hpow).congr' (Eventually.of_forall fun h ↦ ?_)
    EventuallyEq.rfl
  simp [add_sub_cancel_left]

private lemma hermite_birkhoff_defect_isBigO {y : ℝ → E} {q : ℕ} (hr : 1 ≤ r)
    (hy : ContDiff ℝ ((q + r + 1 : ℕ) : ℕ∞ω) y) (w : Fin r → Fin s → ℝ) (c : Fin s → ℝ)
    (ξ t₀ : ℝ)
    (hord : ∀ m ∈ Finset.Icc 1 q,
      (∑ k : Fin r, if k.val + 1 ≤ m then
        ∑ ν : Fin s, w k ν * c ν ^ (m - (k.val + 1)) / ((m - (k.val + 1)).factorial : ℝ)
      else 0) = ξ ^ m / (m.factorial : ℝ)) :
    (fun h : ℝ ↦ (y t₀ + ∑ k : Fin r, h ^ (k.val + 1) •
      ∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y (t₀ + c ν * h)) - y (t₀ + ξ * h))
        =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
  let P_rhs : ℝ → E := fun h ↦
    ∑ m ∈ Finset.range (q + 1), ((ξ * h) ^ m / (m.factorial : ℝ)) • iteratedDeriv m y t₀
  have hy_q1 : ContDiff ℝ ((q + 1 : ℕ) : ℕ∞ω) y :=
    hy.of_le (by exact_mod_cast (by omega : q + 1 ≤ q + r + 1))
  have hR_rhs := taylor_comp_linear_isBigO hy_q1 t₀ ξ
  let P_k : Fin r → ℝ → E := fun k h ↦
    ∑ m ∈ Finset.Icc 1 q, ((if k.val + 1 ≤ m then
      ∑ ν : Fin s, w k ν * c ν ^ (m - (k.val + 1)) / ((m - (k.val + 1)).factorial : ℝ)
    else 0) * h ^ m) • iteratedDeriv m y t₀
  have hR_k : ∀ k : Fin r, (fun h : ℝ ↦
      h ^ (k.val + 1) • (∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y (t₀ + c ν * h)) - P_k k h)
        =O[𝓝 0] fun h ↦ h ^ (q + 1) := fun k ↦ by
    by_cases hk : k.val + 1 ≤ q
    · set d := q - (k.val + 1)
      have hdk : (d + 1) + (k.val + 1) = q + 1 := by omega
      have hgk_cd : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) (iteratedDeriv (k.val + 1) y) :=
        contDiff_iteratedDeriv_add (hy_q1.of_le (by exact_mod_cast hdk.le))
      have hν_bigO : ∀ ν : Fin s, (fun h : ℝ ↦ h ^ (k.val + 1) • (w k ν •
          (iteratedDeriv (k.val + 1) y (t₀ + c ν * h) - ∑ j ∈ Finset.range (d + 1),
            ((c ν * h) ^ j / (j.factorial : ℝ)) •
              iteratedDeriv j (iteratedDeriv (k.val + 1) y) t₀))) =O[𝓝 0] fun h ↦ h ^ (q + 1) :=
        fun ν ↦ by
          obtain ⟨C, hC⟩ := ((taylor_comp_linear_isBigO hgk_cd t₀ (c ν)).const_smul_left
            (w k ν)).bound
          refine Asymptotics.IsBigO.of_bound (max C 0) ?_
          filter_upwards [hC] with h hh
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          refine (mul_le_mul_of_nonneg_left
            (hh.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
            (pow_nonneg (abs_nonneg h) _)).trans_eq ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, ← hdk, pow_add]; ring
      refine (Asymptotics.IsBigO.sum fun ν (_ : ν ∈ Finset.univ) ↦ hν_bigO ν).congr'
        (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
      rw [Finset.sum_apply]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]
      congr 1
      have hiter_eq : ∀ j : ℕ,
          iteratedDeriv j (iteratedDeriv (k.val + 1) y) t₀ = iteratedDeriv (j + (k.val + 1)) y t₀ :=
        fun j ↦ by rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
          ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
      simp_rw [hiter_eq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hbij : (∑ j ∈ Finset.range (d + 1), ∑ ν : Fin s,
          (h ^ (k.val + 1) * (w k ν * ((c ν * h) ^ j / (j.factorial : ℝ)))) •
            iteratedDeriv (j + (k.val + 1)) y t₀) =
          ∑ m ∈ Finset.Icc (k.val + 1) q,
            ((∑ ν : Fin s, w k ν * c ν ^ (m - (k.val + 1)) / ((m - (k.val + 1)).factorial : ℝ)) *
              h ^ m) • iteratedDeriv m y t₀ := by
        refine Finset.sum_bij (fun j _ ↦ j + (k.val + 1))
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ _ _ heq ↦ by omega)
          (fun m hm ↦ ⟨m - (k.val + 1),
            Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
            by rw [Finset.mem_Icc] at hm; omega⟩)
          fun j _ ↦ ?_
        rw [Nat.add_sub_cancel, Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        congr 1; rw [mul_pow, pow_add]; ring
      rw [hbij]
      dsimp only [P_k]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ k.val + 1))]
      · exact Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_Icc.mp hm).1]
      · intro m hm hnot
        have hkm : ¬ (k.val + 1 ≤ m) := fun hle ↦
          hnot (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hm).2⟩)
        simp [hkm]
    · have hPk0 : ∀ h : ℝ, P_k k h = 0 := fun h ↦ Finset.sum_eq_zero fun m hm ↦ by
        have hkm : ¬ (k.val + 1 ≤ m) := fun hle ↦ hk (hle.trans (Finset.mem_Icc.mp hm).2)
        simp [hkm]
      simp_rw [hPk0, sub_zero]
      have hgk_cont : Continuous (iteratedDeriv (k.val + 1) y) :=
        hy.continuous_iteratedDeriv (k.val + 1) (by exact_mod_cast (by omega : k.val + 1 ≤
            q + r + 1))
      have hinner_cont : Continuous fun h : ℝ ↦
          ∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y (t₀ + c ν * h) := by fun_prop
      have hc0 : Tendsto (fun h : ℝ ↦
          ‖∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y (t₀ + c ν * h)‖) (𝓝 0)
            (𝓝 ‖∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y t₀‖) :=
        hinner_cont.norm.tendsto' 0 _ (by simp)
      refine Asymptotics.IsBigO.of_bound
        (‖∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y t₀‖ + 1) ?_
      filter_upwards [hc0.eventually
        (ge_mem_nhds (lt_add_one ‖∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y t₀‖)),
        Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh hh1
      have habs1 : |h| ≤ 1 := by simpa [Real.dist_eq] using hh1
      have hpow : |h| ^ (k.val + 1) ≤ |h| ^ (q + 1) :=
        pow_le_pow_of_le_one (abs_nonneg h) habs1 (by omega)
      rw [norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow]
      exact (mul_le_mul hpow hh (norm_nonneg _) (pow_nonneg (abs_nonneg h) _)).trans_eq
        (mul_comm _ _)
  have hP_eq : ∀ h : ℝ, y t₀ + (∑ k : Fin r, P_k k h) = P_rhs h := fun h ↦ by
    have hsum_P : (∑ k : Fin r, P_k k h) =
        ∑ m ∈ Finset.Icc 1 q, (ξ ^ m / (m.factorial : ℝ) * h ^ m) • iteratedDeriv m y t₀ := by
      dsimp only [P_k]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, hord m hm]
    rw [hsum_P]; dsimp only [P_rhs]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos q)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, iteratedDeriv_zero]
    congr 1
    have hIco : Finset.Ico 1 (q + 1) = Finset.Icc 1 q := by ext m; simp
    rw [hIco]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, mul_div_right_comm]
  refine ((Asymptotics.IsBigO.sum fun k (_ : k ∈ Finset.univ) ↦ hR_k k).sub hR_rhs).congr'
    (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  change (∑ k : Fin r, (fun u ↦
      u ^ (k.val + 1) • (∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y (t₀ +
          c ν * u)) - P_k k u)) h
      - (y (t₀ + ξ * h) - P_rhs h) =
      (y t₀ + ∑ k : Fin r,
        h ^ (k.val + 1) • ∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y (t₀ + c ν * h))
      - y (t₀ + ξ * h)
  rw [Finset.sum_apply, Finset.sum_sub_distrib, ← hP_eq h]
  generalize (∑ k : Fin r,
    h ^ (k.val + 1) • ∑ ν : Fin s, w k ν • iteratedDeriv (k.val + 1) y (t₀ + c ν * h)) = S
  abel

section CompleteSpace
variable [CompleteSpace E]

/-- **Kastlunger–Wanner Superconvergent Consistency Theorem (`B(q)` + `C(q - 1)`)**: on any real
Banach space `E`, if `1 ≤ r`, `T.HasQuadratureOrder q`, and `T.HasStageOrder (q - 1)`, then
`T.HasConsistencyOrderOn E q`. -/
theorem hasConsistencyOrderOn_of_hasStageOrder_pred {T : ExtendedButcherTableau r s} {q : ℕ}
    (hr : 1 ≤ r) (hquad : T.HasQuadratureOrder q) (hstage : T.HasStageOrder (q - 1)) :
    T.HasConsistencyOrderOn E q := by
  intro Φ hΦ y hy t₀
  have hΦ_r : ContDiff ℝ (r : ℕ) Φ := hΦ.of_le (by exact_mod_cast Nat.le_add_left r q)
  obtain ⟨R, hR, M, -, L, hL, hM_bd, hLip⟩ := exists_closedBall_jet_bounds (r := r) hΦ_r (y t₀)
  let h₀ := T.localStepThreshold R M L
  have hh₀_pos : 0 < h₀ := T.localStepThreshold_pos hR M L
  have hex : ∀ h : ℝ, |h| ≤ h₀ →
      ∃! Y : Fin s → E, (∀ l : Fin s, Y l ∈ Metric.closedBall (y t₀) R) ∧
        T.IsExactStageSolution Φ h (y t₀) Y := fun h hh ↦ by
    simpa [isExactStageSolution_iff, exactStageMap_def] using
      T.existsUnique_isStageSolution_closedBall (y t₀) hR hM_bd hLip hh
  classical
  let Y : ℝ → Fin s → E := fun h ↦
    if hh : |h| ≤ h₀ then (hex h hh).exists.choose else fun _ ↦ y t₀
  have hY_ev : ∀ᶠ h in 𝓝 0,
      (∀ l : Fin s, Y h l ∈ Metric.closedBall (y t₀) R) ∧
        T.IsExactStageSolution Φ h (y t₀) (Y h) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hh₀_pos] with h hh
    have hh' : |h| ≤ h₀ := by simpa [Real.dist_eq] using hh
    dsimp only [Y]; split_ifs; exact (hex h hh').exists.choose_spec
  refine ⟨R, hR, Y, hY_ev, ?_⟩
  have hy_cd : ContDiff ℝ ((q + r + 1 : ℕ) : ℕ∞ω) y := by
    rw [← contDiffOn_univ]
    exact ODE.contDiffOn_of_hasDerivAt_autonomous isOpen_univ (fun t _ ↦ hy t) hΦ
  have hjet_eq : ∀ (k : Fin r) (t : ℝ),
      exactJets Φ r k (y t) = iteratedDeriv (k.val + 1) y t := fun k t ↦ by
    rw [exactJets_apply, ODE.iteratedDeriv_eq_autonomousJet hy hΦ
      (by exact_mod_cast (by omega : k.val + 1 - 1 ≤ q + r)) t]
  let Y_ex : ℝ → Fin s → E := fun h l ↦ y (t₀ + T.nodes l * h)
  have hY_ex_ball : ∀ᶠ h in 𝓝 0, ∀ l : Fin s, Y_ex h l ∈ Metric.closedBall (y t₀) R := by
    refine Filter.eventually_all.mpr fun l ↦ ?_
    have hcont : Tendsto (fun h : ℝ ↦ y (t₀ + T.nodes l * h)) (𝓝 0) (𝓝 (y t₀)) :=
      (hy_cd.continuous.comp (by fun_prop)).tendsto' 0 (y t₀) (by simp)
    exact hcont.eventually (Metric.closedBall_mem_nhds (y t₀) hR)
  have hquad_ex : (fun h ↦ T.exactStageOut Φ h (y t₀) (Y_ex h) - y (t₀ + h)) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    refine (hermite_birkhoff_defect_isBigO (E := E) hr hy_cd T.weights T.nodes 1 t₀
      fun m hm ↦ by simpa using hquad m hm).congr' (Eventually.of_forall fun h ↦ ?_)
      EventuallyEq.rfl
    simp [exactStageOut_apply, ← exactJets_apply, Y_ex, hjet_eq]
  have hout_diff : (fun h ↦ T.exactStageOut Φ h (y t₀) (Y h) -
      T.exactStageOut Φ h (y t₀) (Y_ex h)) =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
    let W : ℝ := ∑ k : Fin r, ∑ l : Fin s, |T.weights k l|
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hout_lip : ∀ᶠ h in 𝓝 0,
        ‖T.exactStageOut Φ h (y t₀) (Y h) - T.exactStageOut Φ h (y t₀) (Y_ex h)‖ ≤
          (W * L) * (|h| * ‖Y h - Y_ex h‖) := by
      filter_upwards [hY_ev, hY_ex_ball, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one]
        with h ⟨hYb, _⟩ hYexb hh1
      have habs1 : |h| ≤ 1 := by simpa [Real.dist_eq] using hh1
      rw [exactStageOut_def, exactStageOut_def, stageOut_apply, stageOut_apply,
        add_sub_add_left_eq_sub, jet_lincomb_sub T.weights]
      refine (norm_jet_lincomb_le h fun k l ↦ (hLip k (Y h l) (hYb l) (Y_ex h l) (hYexb l)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y h - Y_ex h) l) hL)).trans ?_
      calc
        (∑ k : Fin r, |h| ^ (k.val + 1) * (∑ l : Fin s, |T.weights k l|) * (L * ‖Y h - Y_ex h‖))
            ≤ ∑ k : Fin r, |h| * (∑ l : Fin s, |T.weights k l|) * (L * ‖Y h - Y_ex h‖) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_of_le_one (abs_nonneg h) habs1 (Nat.succ_ne_zero k.val))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            (mul_nonneg hL (norm_nonneg _))
        _ = (W * L) * (|h| * ‖Y h - Y_ex h‖) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    cases q with
    | zero =>
      refine Asymptotics.IsBigO.of_bound ((W * L) * (2 * R)) ?_
      filter_upwards [hout_lip, hY_ev, hY_ex_ball] with h hlip ⟨hYb, _⟩ hYexb
      have h2R : ‖Y h - Y_ex h‖ ≤ 2 * R := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
        have h1 : ‖Y h l - y t₀‖ ≤ R := by simpa [dist_eq_norm] using hYb l
        have h2 : ‖Y_ex h l - y t₀‖ ≤ R := by simpa [dist_eq_norm] using hYexb l
        calc
          ‖Y h l - Y_ex h l‖ = ‖(Y h l - y t₀) - (Y_ex h l - y t₀)‖ := by abel_nf
          _ ≤ ‖Y h l - y t₀‖ + ‖Y_ex h l - y t₀‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith
      calc
        ‖T.exactStageOut Φ h (y t₀) (Y h) - T.exactStageOut Φ h (y t₀) (Y_ex h)‖
            ≤ (W * L) * (|h| * (2 * R)) := hlip.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2R (abs_nonneg h)) (mul_nonneg hW_nn hL))
        _ = ((W * L) * (2 * R)) * ‖h ^ 1‖ := by simp [Real.norm_eq_abs]; ring
    | succ q' =>
      have hy_cd' : ContDiff ℝ ((q' + r + 1 : ℕ) : ℕ∞ω) y :=
        hy_cd.of_le (by exact_mod_cast (by omega : q' + r + 1 ≤ q' + 1 + r + 1))
      have hstage_def : (fun h ↦ T.exactStageMap Φ h (y t₀) (Y_ex h) - Y_ex h) =O[𝓝 0]
          fun h ↦ h ^ (q' + 1) := by
        rw [Asymptotics.isBigO_pi]; intro l
        refine (hermite_birkhoff_defect_isBigO (E := E) hr hy_cd'
          (fun k ν ↦ T.matrix k l ν) T.nodes (T.nodes l) t₀ (hstage l)).congr'
          (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
        simp [exactStageMap_apply, ← exactJets_apply, Y_ex, hjet_eq]
      obtain ⟨C_s, hC_s⟩ := hstage_def.bound
      refine Asymptotics.IsBigO.of_bound ((W * L) * (2 * max C_s 0)) ?_
      filter_upwards [hout_lip, hY_ev, hY_ex_ball, Metric.closedBall_mem_nhds (0 : ℝ) hh₀_pos,
        hC_s] with h hlip ⟨hYb, hYsol⟩ hYexb hh_h₀ hdef_bd
      have hh' : |h| ≤ h₀ := by simpa [Real.dist_eq] using hh_h₀
      have hY_sub : ‖Y h - Y_ex h‖ ≤ 2 * ‖T.exactStageMap Φ h (y t₀) (Y_ex h) - Y_ex h‖ := by
        have hst := T.norm_sub_le_of_isStageSolution_closedBall hYsol hYb hYexb
          (fun k u hu v hv ↦ (hLip k u hu v hv).trans
            (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
          (by norm_num : (1 / 2 : ℝ) < 1)
          fun l ↦ (T.row_sum_le_of_abs_le_localStepThreshold hh' l).2
        simpa [exactStageMap_def] using hst.trans_eq (by ring)
      have hdef_max : ‖T.exactStageMap Φ h (y t₀) (Y_ex h) - Y_ex h‖ ≤
          max C_s 0 * ‖h ^ (q' + 1)‖ :=
        hdef_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C_s 0) (norm_nonneg _))
      calc
        ‖T.exactStageOut Φ h (y t₀) (Y h) - T.exactStageOut Φ h (y t₀) (Y_ex h)‖
            ≤ (W * L) * (|h| * (2 * (max C_s 0 * ‖h ^ (q' + 1)‖))) :=
          hlip.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hY_sub.trans (mul_le_mul_of_nonneg_left hdef_max (by norm_num))) (abs_nonneg h))
            (mul_nonneg hW_nn hL))
        _ = ((W * L) * (2 * max C_s 0)) * ‖h ^ (q' + 2)‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]; ring
  refine (hout_diff.add hquad_ex).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  abel_nf

/-- **Kastlunger–Wanner Stage-Order Consistency Theorem**: on any real Banach space `E`, if
`1 ≤ r`, `T.HasQuadratureOrder q`, and `T.HasStageOrder q`, then `T.HasConsistencyOrderOn E q`. -/
theorem hasConsistencyOrderOn_of_hasStageOrder {T : ExtendedButcherTableau r s} {q : ℕ}
    (hr : 1 ≤ r) (hquad : T.HasQuadratureOrder q) (hstage : T.HasStageOrder q) :
    T.HasConsistencyOrderOn E q :=
  hasConsistencyOrderOn_of_hasStageOrder_pred hr hquad (hstage.mono (Nat.sub_le q 1))
end CompleteSpace
end ConsistencyProofs
end OrderAndConsistency
end ExtendedButcherTableau

/-! ### 5. Explicit and Implicit `r`-th Order Taylor Tableaux -/

section TaylorTableaux

/-- The `1`-stage `r`-derivative explicit Taylor tableau (`c = (0)`, `A^{(k+1)} = (0)`,
`b^{(k+1)}_0 = 1 / (k + 1)!`). -/
noncomputable def explicitTaylorTableau (r : ℕ) : ExtendedButcherTableau r 1 where
  matrix _ := Matrix.of fun _ _ ↦ 0
  weights k _ := 1 / ((k.val + 1).factorial : ℝ)
  nodes _ := 0

/-- Definitional unfolding of `explicitTaylorTableau`. -/
lemma explicitTaylorTableau_def (r : ℕ) :
    explicitTaylorTableau r =
      ⟨fun _ ↦ Matrix.of fun _ _ ↦ 0, fun k _ ↦ 1 / ((k.val + 1).factorial : ℝ), fun _ ↦ 0⟩ := rfl

/-- Coupling matrix entries of `explicitTaylorTableau r` vanish identically. -/
@[simp, grind =] lemma explicitTaylorTableau_matrix_apply (r : ℕ) (k : Fin r) (l ν : Fin 1) :
    (explicitTaylorTableau r).matrix k l ν = 0 := rfl

/-- Quadrature weights of `explicitTaylorTableau r` equal `1 / (k + 1)!`. -/
@[simp, grind =] lemma explicitTaylorTableau_weights_apply (r : ℕ) (k : Fin r) (l : Fin 1) :
    (explicitTaylorTableau r).weights k l = 1 / ((k.val + 1).factorial : ℝ) := rfl

/-- Stage node of `explicitTaylorTableau r` equals `0`. -/
@[simp, grind =] lemma explicitTaylorTableau_nodes_apply (r : ℕ) (l : Fin 1) :
    (explicitTaylorTableau r).nodes l = 0 := rfl

/-- At `r = 1`, `explicitTaylorTableau 1` corresponds to `forwardEulerTableau`. -/
theorem equivButcherTableau_explicitTaylorTableau :
    equivButcherTableau 1 (explicitTaylorTableau 1) = forwardEulerTableau := by ext <;> simp

/-- `explicitTaylorTableau r` is explicit for every `r : ℕ`. -/
theorem explicitTaylorTableau_isExplicit (r : ℕ) : (explicitTaylorTableau r).IsExplicit :=
  fun _ _ _ _ ↦ rfl

/-- `explicitTaylorTableau r` has an explicit first stage at `c_0 = 0`. -/
theorem explicitTaylorTableau_hasExplicitFirstStage (r : ℕ) :
    (explicitTaylorTableau r).HasExplicitFirstStage := fun _ _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩

/-- Exact readout of `explicitTaylorTableau r` at the trivial stage `(y₀)` coincides with
`ODE.autonomousTaylorStep Φ r y₀ h`. -/
theorem explicitTaylorTableau_exactStageOut_eq_autonomousTaylorStep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → E) (r : ℕ) (h : ℝ) (y₀ : E) :
    (explicitTaylorTableau r).exactStageOut Φ h y₀ (fun _ ↦ y₀) =
      ODE.autonomousTaylorStep Φ r y₀ h := by
  rw [ExtendedButcherTableau.exactStageOut_apply, ODE.autonomousTaylorStep_def,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, ODE.autonomousJet_zero,
    Fin.sum_univ_one, explicitTaylorTableau_weights_apply]
  congr 1
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ h ^ (i + 1) • (1 / ((i + 1).factorial : ℝ)) • ODE.autonomousJet Φ (i + 1) y₀)]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.succ_pos i, Nat.succ_lt_succ (Finset.mem_range.mp hi)⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega),
      by rw [Finset.mem_Ico] at hm; omega⟩)
    fun i _ ↦ ?_
  simp [smul_smul, div_eq_mul_inv]

/-- `explicitTaylorTableau r` satisfies `HasStageOrder q` for every `q : ℕ`. -/
theorem explicitTaylorTableau_hasStageOrder (r q : ℕ) :
    (explicitTaylorTableau r).HasStageOrder q := fun _ m hm ↦ by
  have hm1 : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
  simp [zero_pow hm1]

/-- `explicitTaylorTableau r` satisfies `HasQuadratureOrder r`. -/
theorem explicitTaylorTableau_hasQuadratureOrder (r : ℕ) :
    (explicitTaylorTableau r).HasQuadratureOrder r := by
  intro m hm; rw [Finset.mem_Icc] at hm
  let k₀ : Fin r := ⟨m - 1, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · have hk₀ : k₀.val + 1 = m := by dsimp [k₀]; omega
    simp [hk₀]
  · intro k _ hne
    by_cases hkm : k.val + 1 ≤ m
    · have hlt : k.val + 1 < m := lt_of_le_of_ne hkm fun heq ↦ hne (Fin.ext (by dsimp [k₀]; omega))
      have hsub : m - (k.val + 1) ≠ 0 := by omega
      simp only [hkm, ↓reduceIte, Fin.sum_univ_one, explicitTaylorTableau_nodes_apply,
        zero_pow hsub, mul_zero, zero_div]
    · simp [hkm]
  · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim

/-- Sharpness of quadrature order for `explicitTaylorTableau r`: it violates
`HasQuadratureOrder (r + 1)`. -/
theorem not_explicitTaylorTableau_hasQuadratureOrder_succ (r : ℕ) :
    ¬ (explicitTaylorTableau r).HasQuadratureOrder (r + 1) := by
  intro hq
  have hm := hq (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hzero : (∑ k : Fin r, if k.val + 1 ≤ r + 1 then
      ∑ l : Fin 1, (explicitTaylorTableau r).weights k l *
        (explicitTaylorTableau r).nodes l ^ (r + 1 - (k.val + 1)) /
        ((r + 1 - (k.val + 1)).factorial : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hle : k.val + 1 ≤ r + 1 := by omega
    have hsub : r + 1 - (k.val + 1) ≠ 0 := by omega
    simp only [hle, ↓reduceIte, Fin.sum_univ_one, explicitTaylorTableau_nodes_apply,
      zero_pow hsub, mul_zero, zero_div]
  rw [hzero] at hm
  linarith [show (0 : ℝ) < 1 / ((r + 1).factorial : ℝ) by positivity]

/-- On any real Banach space `E` and for any `1 ≤ r`, `explicitTaylorTableau r` has consistency
order `r`. -/
theorem explicitTaylorTableau_hasConsistencyOrderOn
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {r : ℕ} (hr : 1 ≤ r) :
    (explicitTaylorTableau r).HasConsistencyOrderOn E r :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder hr
    (explicitTaylorTableau_hasQuadratureOrder r) (explicitTaylorTableau_hasStageOrder r r)

/-- The `1`-stage `r`-derivative implicit right-endpoint Taylor tableau (`c = (1)`,
`a^{(k+1)}_{0,0} = b^{(k+1)}_0 = (-1)^{k+2} / (k + 1)!`). -/
noncomputable def implicitTaylorTableau (r : ℕ) : ExtendedButcherTableau r 1 where
  matrix k := Matrix.of fun _ _ ↦ (-1 : ℝ) ^ (k.val + 2) / ((k.val + 1).factorial : ℝ)
  weights k _ := (-1 : ℝ) ^ (k.val + 2) / ((k.val + 1).factorial : ℝ)
  nodes _ := 1

/-- Definitional unfolding of `implicitTaylorTableau`. -/
lemma implicitTaylorTableau_def (r : ℕ) :
    implicitTaylorTableau r =
      ⟨fun k ↦ Matrix.of fun _ _ ↦ (-1 : ℝ) ^ (k.val + 2) / ((k.val + 1).factorial : ℝ),
        fun k _ ↦ (-1 : ℝ) ^ (k.val + 2) / ((k.val + 1).factorial : ℝ), fun _ ↦ 1⟩ := rfl

/-- Coupling matrix entry formula for `implicitTaylorTableau r`. -/
@[simp, grind =] lemma implicitTaylorTableau_matrix_apply (r : ℕ) (k : Fin r) (l ν : Fin 1) :
    (implicitTaylorTableau r).matrix k l ν =
      (-1 : ℝ) ^ (k.val + 2) / ((k.val + 1).factorial : ℝ) := rfl

/-- Quadrature weight formula for `implicitTaylorTableau r`. -/
@[simp, grind =] lemma implicitTaylorTableau_weights_apply (r : ℕ) (k : Fin r) (l : Fin 1) :
    (implicitTaylorTableau r).weights k l =
      (-1 : ℝ) ^ (k.val + 2) / ((k.val + 1).factorial : ℝ) := rfl

/-- Stage node of `implicitTaylorTableau r` equals `1`. -/
@[simp, grind =] lemma implicitTaylorTableau_nodes_apply (r : ℕ) (l : Fin 1) :
    (implicitTaylorTableau r).nodes l = 1 := rfl

/-- At `r = 1`, `implicitTaylorTableau 1` corresponds to `backwardEulerTableau`. -/
theorem equivButcherTableau_implicitTaylorTableau :
    equivButcherTableau 1 (implicitTaylorTableau 1) = backwardEulerTableau := by ext <;> simp

/-- `implicitTaylorTableau r` is diagonally implicit for every `r : ℕ`. -/
theorem implicitTaylorTableau_isDiagonallyImplicit (r : ℕ) :
    (implicitTaylorTableau r).IsDiagonallyImplicit := fun _ l ν hlν ↦ by
  rw [Subsingleton.elim l ν] at hlν; exact (lt_irrefl ν hlν).elim

/-- For `1 ≤ r`, `implicitTaylorTableau r` is not explicit. -/
theorem not_implicitTaylorTableau_isExplicit {r : ℕ} (hr : 1 ≤ r) :
    ¬ (implicitTaylorTableau r).IsExplicit := fun hexp ↦ by
  have h0 := hexp ⟨0, hr⟩ 0 0 le_rfl; norm_num at h0

private lemma alternating_binomial_taylor_sum {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range m,
      ((-1 : ℝ) ^ (i + 2) / ((i + 1).factorial : ℝ)) / ((m - (i + 1)).factorial : ℝ)) =
        1 / (m.factorial : ℝ) := by
  have hpow0 : ((-1 : ℝ) + 1) ^ m = 0 := by simp [zero_pow (by omega : m ≠ 0)]
  rw [add_pow, Finset.sum_range_succ'] at hpow0
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hpow0
  have halt : (∑ i ∈ Finset.range m, (-1 : ℝ) ^ (i + 2) * (m.choose (i + 1) : ℝ)) = 1 := by
    have hneg : (∑ i ∈ Finset.range m, (-1 : ℝ) ^ (i + 2) * (m.choose (i + 1) : ℝ)) =
        -(∑ i ∈ Finset.range m, (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ (-1 : ℝ) (i + 1)]; ring
    linarith
  have hterm : ∀ i ∈ Finset.range m,
      ((-1 : ℝ) ^ (i + 2) / ((i + 1).factorial : ℝ)) / ((m - (i + 1)).factorial : ℝ) =
        ((-1 : ℝ) ^ (i + 2) * (m.choose (i + 1) : ℝ)) / (m.factorial : ℝ) := fun i hi ↦ by
    have hle : i + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hchoose : (m.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) *
        ((m - (i + 1)).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hf1 : ((i + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((m - (i + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [div_div, div_eq_div_iff (mul_ne_zero hf1 hf2) hfm, ← hchoose]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, halt]

private lemma implicitTaylorTableau_order_sum {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    (∑ k : Fin r, if k.val + 1 ≤ m then
      ((-1 : ℝ) ^ (k.val + 2) / ((k.val + 1).factorial : ℝ)) / ((m - (k.val + 1)).factorial : ℝ)
    else 0) = 1 / (m.factorial : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i + 1 ≤ m then
    ((-1 : ℝ) ^ (i + 2) / ((i + 1).factorial : ℝ)) / ((m - (i + 1)).factorial : ℝ) else 0),
    ← Finset.sum_filter]
  have hflt : (Finset.range r).filter (fun i ↦ i + 1 ≤ m) = Finset.range m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt, alternating_binomial_taylor_sum hm1]

/-- `implicitTaylorTableau r` satisfies `HasQuadratureOrder r`. -/
theorem implicitTaylorTableau_hasQuadratureOrder (r : ℕ) :
    (implicitTaylorTableau r).HasQuadratureOrder r := fun m hm ↦ by
  rw [Finset.mem_Icc] at hm; simpa using implicitTaylorTableau_order_sum hm.1 hm.2

/-- `implicitTaylorTableau r` satisfies `HasStageOrder r`. -/
theorem implicitTaylorTableau_hasStageOrder (r : ℕ) :
    (implicitTaylorTableau r).HasStageOrder r := fun _ m hm ↦ by
  rw [Finset.mem_Icc] at hm; simpa using implicitTaylorTableau_order_sum hm.1 hm.2

/-- Sharpness of quadrature order for `implicitTaylorTableau r`: it violates
`HasQuadratureOrder (r + 1)` for every `r : ℕ`. -/
theorem not_implicitTaylorTableau_hasQuadratureOrder_succ (r : ℕ) :
    ¬ (implicitTaylorTableau r).HasQuadratureOrder (r + 1) := by
  intro hq
  have hm := hq (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  simp only [Fin.sum_univ_one, implicitTaylorTableau_weights_apply,
    implicitTaylorTableau_nodes_apply, one_pow, mul_one] at hm
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i + 1 ≤ r + 1 then
    ((-1 : ℝ) ^ (i + 2) / ((i + 1).factorial : ℝ)) / ((r + 1 - (i + 1)).factorial : ℝ) else 0)]
    at hm
  have hsplit := alternating_binomial_taylor_sum (m := r + 1) (by omega)
  rw [Finset.sum_range_succ] at hsplit
  have hprefix : (∑ i ∈ Finset.range r, if i + 1 ≤ r + 1 then
      ((-1 : ℝ) ^ (i + 2) / ((i + 1).factorial : ℝ)) / ((r + 1 - (i + 1)).factorial : ℝ) else 0) =
      ∑ i ∈ Finset.range r,
        ((-1 : ℝ) ^ (i + 2) / ((i + 1).factorial : ℝ)) / ((r + 1 - (i + 1)).factorial : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hle : i + 1 ≤ r + 1 := by rw [Finset.mem_range] at hi; omega
      simp [hle]
  rw [← hprefix, hm, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
  have hzero : (-1 : ℝ) ^ (r + 2) / ((r + 1).factorial : ℝ) = 0 := by linarith
  have hfac : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
  exact pow_ne_zero (r + 2) (by norm_num : (-1 : ℝ) ≠ 0)
    ((div_eq_zero_iff.mp hzero).resolve_right hfac)

/-- On any real Banach space `E` and for any `1 ≤ r`, `implicitTaylorTableau r` has consistency
order `r`. -/
theorem implicitTaylorTableau_hasConsistencyOrderOn
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {r : ℕ} (hr : 1 ≤ r) :
    (implicitTaylorTableau r).HasConsistencyOrderOn E r :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder hr
    (implicitTaylorTableau_hasQuadratureOrder r) (implicitTaylorTableau_hasStageOrder r)

end TaylorTableaux
end NumericalAnalysis
