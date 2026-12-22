module

public import PaperLib.Analysis.ODE.FilippovSignum

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Settling-Time Functionals, Filippov Predefined-Time Stability, and Discrete Comparison

This module develops trajectory and system settling-time functionals, the autonomous Filippov
stability hierarchy on real normed vector spaces, monotone discrete-time comparison, and explicit
separating and sharpness witnesses, building on `PaperLib.Analysis.ODE.FilippovSignum`:

1. **Trajectory settling-time functional** (`ODE.SettlesBy`, `ODE.trajSettlingTime`): nonnegativity,
   infimum upper bounds, attainment on Hausdorff spaces under continuity on `[0, ∞)`
   (`ODE.settlesBy_trajSettlingTime`), exact evaluation when a curve stays nonzero before `τ₀`
   (`ODE.trajSettlingTime_eq_of_ne_zero_before`), and zero-settling characterization
   (`ODE.trajSettlingTime_eq_zero_iff`).
2. **Autonomous Filippov well-posedness and stability hierarchy** (`ODE.IsAutFilippovSol`,
   `ODE.IsForwardWellPosedFilippov`, `ODE.sysSettlingTime`, `ODE.IsLyapunovStableOrigin`,
   `ODE.IsFiniteTimeStableOrigin`, `ODE.IsFixedTimeStableOrigin`,
   `ODE.IsPredefinedTimeStableOn`, `ODE.IsPredefinedTimeStableOrigin`): agreement of system and
   trajectory settling times under forward well-posedness, attainment at `sysSettlingTime`,
   asymptotic convergence to the origin, boundedness and supremum characterizations, and stability
   implications across predefined-time, fixed-time, finite-time, and Lyapunov stability.
3. **Monotone discrete-time comparison** (`ODE.discrete_comparison_le`): inductive comparison
   between exact iterates `u (k + 1) = f (u k)` and subsolutions `v (k + 1) ≤ f (v k)` of a
   monotone scalar map `f`.
4. **Separating and sharpness witnesses** (`ODE.scalarLinearSetField`, `ODE.scalarSqrtSetField`,
   `ODE.exists_discrete_comparison_nonmonotone_counterexample`):
   - `ODE.scalarLinearSetField`: forward well-posed, Lyapunov stable, and globally exponentially
     convergent, yet not globally finite-time stable;
   - `ODE.scalarSqrtSetField`: globally finite-time stable with exact unbounded settling time
     `2 * √|x₀|`, hence not globally fixed-time stable;
   - `ODE.exists_discrete_comparison_nonmonotone_counterexample`: failure of discrete comparison
     when monotonicity of `f` is omitted.

## Main declarations

- `ODE.SettlesBy`, `ODE.trajSettlingTime`, `ODE.settlesBy_trajSettlingTime`,
  `ODE.trajSettlingTime_eq_of_ne_zero_before`, `ODE.trajSettlingTime_eq_zero_iff`: trajectory
  settling-time functional and attainment API.
- `ODE.IsAutFilippovSol`, `ODE.IsForwardWellPosedFilippov`, `ODE.sysSettlingTime`,
  `ODE.IsForwardWellPosedFilippov.sysSettlingTime_eq_trajSettlingTime`,
  `ODE.IsForwardWellPosedFilippov.sysSettlingTime_eq_of_unique_sol`: autonomous forward Filippov
  solutions, forward well-posedness, and system settling time.
- `ODE.IsLyapunovStableOrigin`, `ODE.isLyapunovStableOrigin_of_norm_le_init`,
  `ODE.IsFiniteTimeStableOrigin`,
  `ODE.IsFiniteTimeStableOrigin.apply_eq_zero_of_ge_sysSettlingTime`,
  `ODE.IsFiniteTimeStableOrigin.tendsto_zero`, `ODE.IsFiniteTimeStableOrigin.sysSettlingTime_zero`,
  `ODE.IsFixedTimeStableOrigin`, `ODE.isFixedTimeStableOrigin_iff_exists_bound`,
  `ODE.IsPredefinedTimeStableOn`, `ODE.IsPredefinedTimeStableOrigin`,
  `ODE.bddAbove_and_sSup_range_sysSettlingTime_le_iff`: autonomous Filippov stability hierarchy.
- `ODE.discrete_comparison_le`: monotone discrete-time comparison principle.
- `ODE.scalarLinearSetField`, `ODE.isForwardWellPosedFilippov_scalarLinearSetField`,
  `ODE.isLyapunovStableOrigin_scalarLinearSetField`,
  `ODE.eq_mul_exp_neg_of_isAutFilippovSol_scalarLinearSetField`,
  `ODE.tendsto_zero_of_isAutFilippovSol_scalarLinearSetField`,
  `ODE.not_isFiniteTimeStableOrigin_scalarLinearSetField`: linear exponential-decay witness
  separating Lyapunov/exponential stability from finite-time stability.
- `ODE.scalarSqrtSetField`, `ODE.isFiniteTimeStableOrigin_scalarSqrtSetField`,
  `ODE.sysSettlingTime_scalarSqrtSetField`, `ODE.not_isFixedTimeStableOrigin_scalarSqrtSetField`:
  non-Lipschitz square-root witness separating finite-time stability from fixed-time stability.
- `ODE.exists_discrete_comparison_nonmonotone_counterexample`: non-monotone counterexample showing
  monotonicity in `ODE.discrete_comparison_le` is sharp.

## References

* Esteban Jiménez-Rodríguez, Rodrigo Aldana-López, Juan D. Sánchez-Torres, David
  Gómez-Gutiérrez, Alexander G. Loukianov, *Consistent Discretization of a Class of
  Predefined-Time Stable Systems*, arXiv:2001.08318 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped Topology InnerProductSpace Pointwise

namespace ODE

/-! ## 1. Trajectory Settling-Time Functional -/

section TrajectorySettlingZero

variable {E : Type*} [Zero E]

/-- Predicate asserting that a trajectory `γ : ℝ → E` settles to `0` by time `τ`: `0 ≤ τ` and
`γ t = 0` for all `t ≥ τ`. -/
def SettlesBy (γ : ℝ → E) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∀ t ≥ τ, γ t = 0

/-- Definitional unfolding of `ODE.SettlesBy`. -/
theorem settlesBy_def (γ : ℝ → E) (τ : ℝ) :
    SettlesBy γ τ = (0 ≤ τ ∧ ∀ t ≥ τ, γ t = 0) := rfl

/-- Characterization of `ODE.SettlesBy`. -/
@[simp, grind =]
theorem settlesBy_iff {γ : ℝ → E} {τ : ℝ} :
    SettlesBy γ τ ↔ 0 ≤ τ ∧ ∀ t ≥ τ, γ t = 0 := Iff.rfl

/-- Every settling-time bound `τ` for `γ` is nonnegative. -/
theorem SettlesBy.nonneg {γ : ℝ → E} {τ : ℝ} (h : SettlesBy γ τ) : 0 ≤ τ := h.1

/-- If `γ` settles by `τ`, then `γ t = 0` for every `t ≥ τ`. -/
theorem SettlesBy.apply_eq_zero {γ : ℝ → E} {τ t : ℝ} (h : SettlesBy γ τ) (ht : τ ≤ t) :
    γ t = 0 := h.2 t ht

/-- Monotonicity of `ODE.SettlesBy` in the time threshold: if `γ` settles by `τ₁` and `τ₁ ≤ τ₂`,
then `γ` settles by `τ₂`. -/
theorem SettlesBy.mono {γ : ℝ → E} {τ₁ τ₂ : ℝ} (h : SettlesBy γ τ₁) (hle : τ₁ ≤ τ₂) :
    SettlesBy γ τ₂ :=
  ⟨h.1.trans hle, fun t ht ↦ h.2 t (hle.trans ht)⟩

/-- Settling to `0` by time `0` is equivalent to vanishing on `[0, ∞)`. -/
@[simp high]
theorem settlesBy_zero_iff {γ : ℝ → E} :
    SettlesBy γ 0 ↔ ∀ t ≥ 0, γ t = 0 := by
  simp

/-- Minimum trajectory settling time `T_traj(γ) = sInf {τ : ℝ | SettlesBy γ τ}`. -/
noncomputable def trajSettlingTime (γ : ℝ → E) : ℝ :=
  sInf {τ : ℝ | SettlesBy γ τ}

/-- Definitional unfolding of `ODE.trajSettlingTime`. -/
theorem trajSettlingTime_def (γ : ℝ → E) :
    trajSettlingTime γ = sInf {τ : ℝ | SettlesBy γ τ} := rfl

/-- The trajectory settling time `ODE.trajSettlingTime γ` is nonnegative for every `γ`. -/
theorem trajSettlingTime_nonneg (γ : ℝ → E) : 0 ≤ trajSettlingTime γ :=
  Real.sInf_nonneg fun _ hτ ↦ hτ.1

/-- Any settling-time bound `τ` for `γ` upper-bounds `ODE.trajSettlingTime γ`. -/
theorem trajSettlingTime_le_of_settlesBy {γ : ℝ → E} {τ : ℝ} (h : SettlesBy γ τ) :
    trajSettlingTime γ ≤ τ :=
  csInf_le ⟨0, fun _ hσ ↦ hσ.1⟩ h

/-- Exact characterization of `ODE.trajSettlingTime`: if `γ` stays nonzero on `[0, τ₀)` and settles
by `τ₀`, then `ODE.trajSettlingTime γ = τ₀`. -/
theorem trajSettlingTime_eq_of_ne_zero_before {γ : ℝ → E} {τ₀ : ℝ}
    (hne : ∀ t ∈ Set.Ico 0 τ₀, γ t ≠ 0) (hsettle : SettlesBy γ τ₀) :
    trajSettlingTime γ = τ₀ := by
  refine le_antisymm (trajSettlingTime_le_of_settlesBy hsettle) ?_
  refine le_csInf ⟨τ₀, hsettle⟩ fun σ hσ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hne σ ⟨hσ.1, hlt⟩ (hσ.2 σ le_rfl)

end TrajectorySettlingZero

section TrajectorySettlingTopological

variable {E : Type*} [Zero E] [TopologicalSpace E] [T2Space E]

/-- **Attainment of trajectory settling time.** If `γ : ℝ → E` into a Hausdorff space is continuous
on `[0, ∞)` and settles to `0` by some finite time, then `γ` settles to `0` by
`ODE.trajSettlingTime γ`. -/
theorem settlesBy_trajSettlingTime {γ : ℝ → E} (hcont : ContinuousOn γ (Set.Ici 0))
    (hex : ∃ τ, SettlesBy γ τ) : SettlesBy γ (trajSettlingTime γ) := by
  obtain ⟨τ₀, hτ₀⟩ := hex
  set T := trajSettlingTime γ
  have hnonneg : 0 ≤ T := trajSettlingTime_nonneg γ
  have hgt : Set.EqOn γ (fun _ ↦ 0) (Set.Ioi T) := fun s (hs : T < s) ↦ by
    obtain ⟨σ, hσ, hσs⟩ := exists_lt_of_csInf_lt ⟨τ₀, hτ₀⟩ hs
    exact hσ.2 s hσs.le
  have hge : Set.EqOn γ (fun _ ↦ 0) (Set.Ici T) :=
    hgt.of_subset_closure (hcont.mono (Set.Ici_subset_Ici.mpr hnonneg)) continuousOn_const
      Set.Ioi_subset_Ici_self (by rw [closure_Ioi])
  exact ⟨hnonneg, fun t ht ↦ hge ht⟩

/-- For a curve `γ` into a Hausdorff space that is continuous on `[0, ∞)` and settles to `0`, the
trajectory settling time vanishes if and only if `γ` vanishes identically on `[0, ∞)`. -/
theorem trajSettlingTime_eq_zero_iff {γ : ℝ → E} (hcont : ContinuousOn γ (Set.Ici 0))
    (hex : ∃ τ, SettlesBy γ τ) :
    trajSettlingTime γ = 0 ↔ ∀ t ≥ 0, γ t = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hall ↦ le_antisymm
    (trajSettlingTime_le_of_settlesBy ⟨le_rfl, hall⟩) (trajSettlingTime_nonneg γ)⟩
  have hsettle := settlesBy_trajSettlingTime hcont hex
  rwa [h0, settlesBy_zero_iff] at hsettle

end TrajectorySettlingTopological

/-! ## 2. Autonomous Filippov Well-Posedness and Stability Hierarchy -/

section AutonomousFilippovStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global forward Filippov solution of the autonomous differential inclusion `ẋ ∈ F(x)` starting
from `x₀` at `t = 0`. -/
def IsAutFilippovSol (F : E → Set E) (x₀ : E) (γ : ℝ → E) : Prop :=
  γ 0 = x₀ ∧ IsNonautDiffInclusionSolFrom (fun _ x ↦ F x) 0 γ

/-- Definitional unfolding of `ODE.IsAutFilippovSol`. -/
theorem isAutFilippovSol_def (F : E → Set E) (x₀ : E) (γ : ℝ → E) :
    IsAutFilippovSol F x₀ γ = (γ 0 = x₀ ∧ IsNonautDiffInclusionSolFrom (fun _ x ↦ F x) 0 γ) := rfl

/-- Characterization of `ODE.IsAutFilippovSol`. -/
@[simp, grind =]
theorem isAutFilippovSol_iff {F : E → Set E} {x₀ : E} {γ : ℝ → E} :
    IsAutFilippovSol F x₀ γ ↔ γ 0 = x₀ ∧ IsNonautDiffInclusionSolFrom (fun _ x ↦ F x) 0 γ :=
  Iff.rfl

/-- Initial-condition projection `γ 0 = x₀` for `ODE.IsAutFilippovSol`. -/
theorem IsAutFilippovSol.init {F : E → Set E} {x₀ : E} {γ : ℝ → E}
    (hγ : IsAutFilippovSol F x₀ γ) : γ 0 = x₀ := hγ.1

/-- Underlying `ODE.IsNonautDiffInclusionSolFrom` projection for `ODE.IsAutFilippovSol`. -/
theorem IsAutFilippovSol.solFrom {F : E → Set E} {x₀ : E} {γ : ℝ → E}
    (hγ : IsAutFilippovSol F x₀ γ) : IsNonautDiffInclusionSolFrom (fun _ x ↦ F x) 0 γ := hγ.2

/-- Every global forward Filippov solution is continuous on `[0, ∞)`. -/
theorem IsAutFilippovSol.continuousOn {F : E → Set E} {x₀ : E} {γ : ℝ → E}
    (hγ : IsAutFilippovSol F x₀ γ) : ContinuousOn γ (Set.Ici 0) :=
  (isNonautDiffInclusionSolFrom_iff.mp hγ.2).1

/-- Equivalence between `ODE.IsAutFilippovSol F x₀ γ` and `ODE.IsDiffInclusionSol` for the negated
autonomous field `x ↦ -F x` with initial state `γ 0 = x₀`. -/
theorem isAutFilippovSol_iff_isDiffInclusionSol {F : E → Set E} {x₀ : E} {γ : ℝ → E} :
    IsAutFilippovSol F x₀ γ ↔ γ 0 = x₀ ∧ IsDiffInclusionSol (fun x ↦ -F x) γ := by
  rw [isAutFilippovSol_iff, isDiffInclusionSol_iff_isNonautDiffInclusionSolFrom]
  simp only [neg_neg]

/-- Whenever `0 ∈ F 0`, the constant zero curve `fun _ ↦ 0` is a global forward Filippov solution
of `F` from `0`. -/
theorem isAutFilippovSol_zero_const_of_zero_mem {F : E → Set E} (h0 : (0 : E) ∈ F 0) :
    IsAutFilippovSol F 0 (fun _ ↦ 0) := by
  rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨rfl, continuousOn_const, fun T _ ↦ isNonautDiffInclusionSolOn_iff.mpr ?_⟩
  exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp,
    Eventually.of_forall fun _ ↦ h0⟩

/-- Forward well-posedness of the autonomous Filippov inclusion `ẋ ∈ F(x)` on `[0, ∞)`: existence
of a global forward Filippov solution from every `x₀ : E` and uniqueness on `[0, ∞)`. -/
def IsForwardWellPosedFilippov (F : E → Set E) : Prop :=
  (∀ x₀ : E, ∃ γ, IsAutFilippovSol F x₀ γ) ∧
    ∀ x₀ γ₁ γ₂, IsAutFilippovSol F x₀ γ₁ → IsAutFilippovSol F x₀ γ₂ → ∀ t ≥ 0, γ₁ t = γ₂ t

/-- Definitional unfolding of `ODE.IsForwardWellPosedFilippov`. -/
theorem isForwardWellPosedFilippov_def (F : E → Set E) :
    IsForwardWellPosedFilippov F =
      ((∀ x₀ : E, ∃ γ, IsAutFilippovSol F x₀ γ) ∧
        ∀ x₀ γ₁ γ₂, IsAutFilippovSol F x₀ γ₁ → IsAutFilippovSol F x₀ γ₂ →
          ∀ t ≥ 0, γ₁ t = γ₂ t) := rfl

/-- Characterization of `ODE.IsForwardWellPosedFilippov`. -/
@[simp, grind =]
theorem isForwardWellPosedFilippov_iff {F : E → Set E} :
    IsForwardWellPosedFilippov F ↔
      (∀ x₀ : E, ∃ γ, IsAutFilippovSol F x₀ γ) ∧
        ∀ x₀ γ₁ γ₂, IsAutFilippovSol F x₀ γ₁ → IsAutFilippovSol F x₀ γ₂ →
          ∀ t ≥ 0, γ₁ t = γ₂ t := Iff.rfl

/-- Global forward existence from `x₀` for a forward well-posed autonomous Filippov field `F`. -/
theorem IsForwardWellPosedFilippov.exists_sol {F : E → Set E}
    (hF : IsForwardWellPosedFilippov F) (x₀ : E) : ∃ γ, IsAutFilippovSol F x₀ γ :=
  hF.1 x₀

/-- Forward uniqueness on `[0, ∞)` for any two global forward Filippov solutions of `F` starting
from the same `x₀`. -/
theorem IsForwardWellPosedFilippov.unique_on_Ici {F : E → Set E}
    (hF : IsForwardWellPosedFilippov F) {x₀ : E} {γ₁ γ₂ : ℝ → E}
    (h₁ : IsAutFilippovSol F x₀ γ₁) (h₂ : IsAutFilippovSol F x₀ γ₂) {t : ℝ} (ht : 0 ≤ t) :
    γ₁ t = γ₂ t :=
  hF.2 x₀ γ₁ γ₂ h₁ h₂ t ht

/-- System settling-time functional `T_F(x₀)` of an autonomous set-valued vector field `F` at
initial state `x₀`. -/
noncomputable def sysSettlingTime (F : E → Set E) (x₀ : E) : ℝ :=
  sInf {τ : ℝ | 0 ≤ τ ∧ ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ τ, γ t = 0}

/-- Definitional unfolding of `ODE.sysSettlingTime`. -/
theorem sysSettlingTime_def (F : E → Set E) (x₀ : E) :
    sysSettlingTime F x₀ =
      sInf {τ : ℝ | 0 ≤ τ ∧ ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ τ, γ t = 0} := rfl

/-- The system settling time `ODE.sysSettlingTime F x₀` is nonnegative for every `x₀`. -/
theorem sysSettlingTime_nonneg (F : E → Set E) (x₀ : E) : 0 ≤ sysSettlingTime F x₀ :=
  Real.sInf_nonneg fun _ hτ ↦ hτ.1

/-- Any `τ ≥ 0` by which all global forward Filippov solutions from `x₀` vanish upper-bounds
`ODE.sysSettlingTime F x₀`. -/
theorem sysSettlingTime_le {F : E → Set E} {x₀ : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (hzero : ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ τ, γ t = 0) :
    sysSettlingTime F x₀ ≤ τ :=
  csInf_le ⟨0, fun _ hσ ↦ hσ.1⟩ ⟨hτ, hzero⟩

/-- Under forward well-posedness, the system settling time `ODE.sysSettlingTime F x₀` coincides
with the trajectory settling time `ODE.trajSettlingTime γ` of any global forward Filippov solution
`γ` from `x₀`. -/
theorem IsForwardWellPosedFilippov.sysSettlingTime_eq_trajSettlingTime {F : E → Set E}
    (hF : IsForwardWellPosedFilippov F) {x₀ : E} {γ : ℝ → E}
    (hγ : IsAutFilippovSol F x₀ γ) :
    sysSettlingTime F x₀ = trajSettlingTime γ := by
  rw [sysSettlingTime_def, trajSettlingTime_def]
  congr 1; ext τ
  simp only [Set.mem_ofPred_eq, settlesBy_iff]
  exact ⟨fun ⟨hτ, hall⟩ ↦ ⟨hτ, hall γ hγ⟩, fun ⟨hτ, hγ0⟩ ↦
    ⟨hτ, fun γ' hγ' t ht ↦ by rw [hF.unique_on_Ici hγ' hγ (hτ.trans ht)]; exact hγ0 t ht⟩⟩

/-- Exact evaluation of `ODE.sysSettlingTime F x₀` for a forward well-posed field `F` from a global
forward Filippov solution `γ` that stays nonzero on `[0, τ₀)` and vanishes on `[τ₀, ∞)`. -/
theorem IsForwardWellPosedFilippov.sysSettlingTime_eq_of_unique_sol {F : E → Set E}
    (hF : IsForwardWellPosedFilippov F) {x₀ : E} {γ : ℝ → E} {τ₀ : ℝ}
    (hγ : IsAutFilippovSol F x₀ γ) (hτ₀ : 0 ≤ τ₀)
    (hne : ∀ t ∈ Set.Ico 0 τ₀, γ t ≠ 0) (hzero : ∀ t ≥ τ₀, γ t = 0) :
    sysSettlingTime F x₀ = τ₀ := by
  rw [hF.sysSettlingTime_eq_trajSettlingTime hγ]
  exact trajSettlingTime_eq_of_ne_zero_before hne ⟨hτ₀, hzero⟩

/-- Lyapunov stability of the origin for the autonomous Filippov inclusion `ẋ ∈ F(x)`. -/
def IsLyapunovStableOrigin (F : E → Set E) : Prop :=
  (0 : E) ∈ F 0 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀‖ < δ → ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ 0, ‖γ t‖ < ε

/-- Definitional unfolding of `ODE.IsLyapunovStableOrigin`. -/
theorem isLyapunovStableOrigin_def (F : E → Set E) :
    IsLyapunovStableOrigin F =
      ((0 : E) ∈ F 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀‖ < δ →
        ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ 0, ‖γ t‖ < ε) := rfl

/-- Characterization of `ODE.IsLyapunovStableOrigin`. -/
@[simp, grind =]
theorem isLyapunovStableOrigin_iff {F : E → Set E} :
    IsLyapunovStableOrigin F ↔
      (0 : E) ∈ F 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀‖ < δ →
        ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ 0, ‖γ t‖ < ε := Iff.rfl

/-- Equilibrium membership `0 ∈ F 0` for a Lyapunov-stable origin. -/
theorem IsLyapunovStableOrigin.zero_mem {F : E → Set E} (hF : IsLyapunovStableOrigin F) :
    (0 : E) ∈ F 0 := hF.1

/-- Sufficient criterion for Lyapunov stability: if `0 ∈ F 0` and every global forward Filippov
solution satisfies `‖γ t‖ ≤ ‖x₀‖` for `t ≥ 0`, then the origin is Lyapunov stable. -/
theorem isLyapunovStableOrigin_of_norm_le_init {F : E → Set E} (h0 : (0 : E) ∈ F 0)
    (hle : ∀ x₀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ 0, ‖γ t‖ ≤ ‖x₀‖) :
    IsLyapunovStableOrigin F :=
  ⟨h0, fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ γ hγ t ht ↦ (hle x₀ γ hγ t ht).trans_lt hx₀⟩⟩

/-- Global finite-time stability of the origin for the autonomous Filippov inclusion `ẋ ∈ F(x)`. -/
def IsFiniteTimeStableOrigin (F : E → Set E) : Prop :=
  IsForwardWellPosedFilippov F ∧ IsLyapunovStableOrigin F ∧
    ∀ x₀ : E, ∃ τ ≥ 0, ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ τ, γ t = 0

/-- Definitional unfolding of `ODE.IsFiniteTimeStableOrigin`. -/
theorem isFiniteTimeStableOrigin_def (F : E → Set E) :
    IsFiniteTimeStableOrigin F =
      (IsForwardWellPosedFilippov F ∧ IsLyapunovStableOrigin F ∧
        ∀ x₀ : E, ∃ τ ≥ 0, ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ τ, γ t = 0) := rfl

/-- Characterization of `ODE.IsFiniteTimeStableOrigin`. -/
@[simp, grind =]
theorem isFiniteTimeStableOrigin_iff {F : E → Set E} :
    IsFiniteTimeStableOrigin F ↔
      IsForwardWellPosedFilippov F ∧ IsLyapunovStableOrigin F ∧
        ∀ x₀ : E, ∃ τ ≥ 0, ∀ γ, IsAutFilippovSol F x₀ γ → ∀ t ≥ τ, γ t = 0 := Iff.rfl

/-- Forward well-posedness projection from `ODE.IsFiniteTimeStableOrigin`. -/
theorem IsFiniteTimeStableOrigin.wellPosed {F : E → Set E}
    (hF : IsFiniteTimeStableOrigin F) : IsForwardWellPosedFilippov F := hF.1

/-- Lyapunov stability projection from `ODE.IsFiniteTimeStableOrigin`. -/
theorem IsFiniteTimeStableOrigin.lyapunovStable {F : E → Set E}
    (hF : IsFiniteTimeStableOrigin F) : IsLyapunovStableOrigin F := hF.2.1

/-- Along any global forward Filippov solution `γ` from `x₀` of a globally finite-time stable
inclusion, `γ t = 0` for all `t ≥ sysSettlingTime F x₀`. -/
theorem IsFiniteTimeStableOrigin.apply_eq_zero_of_ge_sysSettlingTime {F : E → Set E}
    (hF : IsFiniteTimeStableOrigin F) {x₀ : E} {γ : ℝ → E} (hγ : IsAutFilippovSol F x₀ γ)
    {t : ℝ} (ht : sysSettlingTime F x₀ ≤ t) :
    γ t = 0 := by
  obtain ⟨τ, hτ, hzero⟩ := hF.2.2 x₀
  rw [hF.wellPosed.sysSettlingTime_eq_trajSettlingTime hγ] at ht
  exact (settlesBy_trajSettlingTime hγ.continuousOn ⟨τ, hτ, hzero γ hγ⟩).apply_eq_zero ht

/-- Every global forward Filippov solution of a globally finite-time stable inclusion converges to
`0` as `t → +∞`. -/
theorem IsFiniteTimeStableOrigin.tendsto_zero {F : E → Set E}
    (hF : IsFiniteTimeStableOrigin F) {x₀ : E} {γ : ℝ → E} (hγ : IsAutFilippovSol F x₀ γ) :
    Tendsto γ atTop (𝓝 0) := by
  obtain ⟨τ, _, hzero⟩ := hF.2.2 x₀
  exact tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨τ, fun t ht ↦ (hzero γ hγ t ht).symm⟩)

/-- For a globally finite-time stable inclusion, the system settling time from `0` is `0`. -/
theorem IsFiniteTimeStableOrigin.sysSettlingTime_zero {F : E → Set E}
    (hF : IsFiniteTimeStableOrigin F) : sysSettlingTime F 0 = 0 := by
  refine le_antisymm (sysSettlingTime_le le_rfl fun γ hγ t ht ↦ ?_) (sysSettlingTime_nonneg F 0)
  exact hF.wellPosed.unique_on_Ici hγ
    (isAutFilippovSol_zero_const_of_zero_mem hF.lyapunovStable.zero_mem) ht

/-- Global fixed-time stability of the origin for the autonomous Filippov inclusion `ẋ ∈ F(x)`. -/
def IsFixedTimeStableOrigin (F : E → Set E) : Prop :=
  IsFiniteTimeStableOrigin F ∧ BddAbove (Set.range (sysSettlingTime F))

/-- Definitional unfolding of `ODE.IsFixedTimeStableOrigin`. -/
theorem isFixedTimeStableOrigin_def (F : E → Set E) :
    IsFixedTimeStableOrigin F =
      (IsFiniteTimeStableOrigin F ∧ BddAbove (Set.range (sysSettlingTime F))) := rfl

/-- Characterization of `ODE.IsFixedTimeStableOrigin`. -/
@[simp, grind =]
theorem isFixedTimeStableOrigin_iff {F : E → Set E} :
    IsFixedTimeStableOrigin F ↔
      IsFiniteTimeStableOrigin F ∧ BddAbove (Set.range (sysSettlingTime F)) := Iff.rfl

/-- Global fixed-time stability implies global finite-time stability. -/
theorem IsFixedTimeStableOrigin.isFiniteTimeStableOrigin {F : E → Set E}
    (hF : IsFixedTimeStableOrigin F) : IsFiniteTimeStableOrigin F := hF.1

/-- Upper-boundedness of `Set.range (sysSettlingTime F)` for a globally fixed-time stable field. -/
theorem IsFixedTimeStableOrigin.bddAbove_sysSettlingTime {F : E → Set E}
    (hF : IsFixedTimeStableOrigin F) : BddAbove (Set.range (sysSettlingTime F)) := hF.2

/-- Global fixed-time stability holds if and only if the origin is globally finite-time stable and
there exists a uniform settling-time bound `Tmax ≥ 0` across all initial states `x₀ : E`. -/
theorem isFixedTimeStableOrigin_iff_exists_bound {F : E → Set E} :
    IsFixedTimeStableOrigin F ↔
      IsFiniteTimeStableOrigin F ∧ ∃ Tmax ≥ 0, ∀ x₀ : E, sysSettlingTime F x₀ ≤ Tmax := by
  rw [isFixedTimeStableOrigin_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, (sysSettlingTime_nonneg F 0).trans (hM ⟨0, rfl⟩), fun x₀ ↦ hM ⟨x₀, rfl⟩⟩
  · rintro ⟨Tmax, _, hTmax⟩
    exact ⟨Tmax, by rintro _ ⟨x₀, rfl⟩; exact hTmax x₀⟩

/-- **Supremum settling-time criterion.** The range `Set.range (sysSettlingTime F)` is bounded
above with `sSup (Set.range (sysSettlingTime F)) ≤ Tc` if and only if `sysSettlingTime F x₀ ≤ Tc`
for all `x₀ : E`. -/
theorem bddAbove_and_sSup_range_sysSettlingTime_le_iff {F : E → Set E} {Tc : ℝ} :
    BddAbove (Set.range (sysSettlingTime F)) ∧ sSup (Set.range (sysSettlingTime F)) ≤ Tc ↔
      ∀ x₀ : E, sysSettlingTime F x₀ ≤ Tc := by
  refine ⟨fun ⟨hbdd, hle⟩ x₀ ↦ (le_csSup hbdd ⟨x₀, rfl⟩).trans hle, fun hall ↦ ?_⟩
  refine ⟨⟨Tc, by rintro _ ⟨x₀, rfl⟩; exact hall x₀⟩,
    csSup_le ⟨sysSettlingTime F 0, 0, rfl⟩ ?_⟩
  rintro _ ⟨x₀, rfl⟩
  exact hall x₀

end AutonomousFilippovStability

section PredefinedTimeStability

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predefined-time stability of a parameterized family of autonomous Filippov inclusions
`ẋ ∈ F ρ x` over an admissible parameter set `Ω : Set P`. -/
def IsPredefinedTimeStableOn (F : P → E → Set E) (Ω : Set P) : Prop :=
  (∀ ρ ∈ Ω, IsFixedTimeStableOrigin (F ρ)) ∧
    ∀ Tc > 0, ∃ ρ ∈ Ω,
      BddAbove (Set.range (sysSettlingTime (F ρ))) ∧
        sSup (Set.range (sysSettlingTime (F ρ))) ≤ Tc

/-- Definitional unfolding of `ODE.IsPredefinedTimeStableOn`. -/
theorem isPredefinedTimeStableOn_def (F : P → E → Set E) (Ω : Set P) :
    IsPredefinedTimeStableOn F Ω =
      ((∀ ρ ∈ Ω, IsFixedTimeStableOrigin (F ρ)) ∧
        ∀ Tc > 0, ∃ ρ ∈ Ω,
          BddAbove (Set.range (sysSettlingTime (F ρ))) ∧
            sSup (Set.range (sysSettlingTime (F ρ))) ≤ Tc) := rfl

/-- Characterization of `ODE.IsPredefinedTimeStableOn`. -/
@[simp, grind =]
theorem isPredefinedTimeStableOn_iff {F : P → E → Set E} {Ω : Set P} :
    IsPredefinedTimeStableOn F Ω ↔
      (∀ ρ ∈ Ω, IsFixedTimeStableOrigin (F ρ)) ∧
        ∀ Tc > 0, ∃ ρ ∈ Ω,
          BddAbove (Set.range (sysSettlingTime (F ρ))) ∧
            sSup (Set.range (sysSettlingTime (F ρ))) ≤ Tc := Iff.rfl

/-- Every admissible parameter `ρ ∈ Ω` of a predefined-time stable family renders the origin
globally fixed-time stable. -/
theorem IsPredefinedTimeStableOn.isFixedTimeStableOrigin {F : P → E → Set E} {Ω : Set P}
    (hF : IsPredefinedTimeStableOn F Ω) {ρ : P} (hρ : ρ ∈ Ω) :
    IsFixedTimeStableOrigin (F ρ) :=
  hF.1 ρ hρ

/-- Pointwise characterization of `ODE.IsPredefinedTimeStableOn` eliminating the `sSup` bound via
`ODE.bddAbove_and_sSup_range_sysSettlingTime_le_iff`. -/
theorem isPredefinedTimeStableOn_iff_forall_le {F : P → E → Set E} {Ω : Set P} :
    IsPredefinedTimeStableOn F Ω ↔
      (∀ ρ ∈ Ω, IsFixedTimeStableOrigin (F ρ)) ∧
        ∀ Tc > 0, ∃ ρ ∈ Ω, ∀ x₀ : E, sysSettlingTime (F ρ) x₀ ≤ Tc := by
  simp only [isPredefinedTimeStableOn_iff, bddAbove_and_sSup_range_sysSettlingTime_le_iff]

/-- Predefined-time stability of a parameterized family of autonomous Filippov inclusions
`ẋ ∈ F ρ x` over the entire parameter space `P`. -/
def IsPredefinedTimeStableOrigin (F : P → E → Set E) : Prop :=
  IsPredefinedTimeStableOn F Set.univ

/-- Definitional unfolding of `ODE.IsPredefinedTimeStableOrigin`. -/
theorem isPredefinedTimeStableOrigin_def (F : P → E → Set E) :
    IsPredefinedTimeStableOrigin F = IsPredefinedTimeStableOn F Set.univ := rfl

/-- Characterization of `ODE.IsPredefinedTimeStableOrigin`. -/
@[simp, grind =]
theorem isPredefinedTimeStableOrigin_iff {F : P → E → Set E} :
    IsPredefinedTimeStableOrigin F ↔ IsPredefinedTimeStableOn F Set.univ := Iff.rfl

end PredefinedTimeStability

/-! ## 3. Monotone Discrete-Time Comparison -/

section DiscreteComparison

/-- **Monotone discrete-time comparison principle.** If `f : ℝ → ℝ` is nondecreasing,
`u (k + 1) = f (u k)` and `v (k + 1) ≤ f (v k)` for all `k : ℕ`, and `v 0 ≤ u 0`, then `v k ≤ u k`
for all `k : ℕ`. -/
theorem discrete_comparison_le {f : ℝ → ℝ} (hf : Monotone f) {u v : ℕ → ℝ}
    (hu : ∀ k, u (k + 1) = f (u k)) (hv : ∀ k, v (k + 1) ≤ f (v k)) (h0 : v 0 ≤ u 0) (k : ℕ) :
    v k ≤ u k := by
  induction k with
  | zero => exact h0
  | succ k ih => exact (hv k).trans ((hf ih).trans_eq (hu k).symm)

end DiscreteComparison

/-! ## 4. Separating and Sharpness Witnesses -/

section LinearDecayWitness

/-- Scalar linear decay set-valued vector field `F_lin(x) = {-x}` on `ℝ`. -/
def scalarLinearSetField (x : ℝ) : Set ℝ := {-x}

/-- Definitional unfolding of `ODE.scalarLinearSetField`. -/
theorem scalarLinearSetField_def (x : ℝ) : scalarLinearSetField x = {-x} := rfl

/-- Membership characterization for `ODE.scalarLinearSetField`. -/
@[simp, grind =]
theorem mem_scalarLinearSetField_iff {x v : ℝ} :
    v ∈ scalarLinearSetField x ↔ v = -x := Set.mem_singleton_iff

/-- For every `x₀ : ℝ`, `t ↦ x₀ * Real.exp (-t)` is a global forward Filippov solution of
`ODE.scalarLinearSetField` from `x₀`. -/
theorem isAutFilippovSol_scalarLinearSetField (x₀ : ℝ) :
    IsAutFilippovSol scalarLinearSetField x₀ (fun t ↦ x₀ * Real.exp (-t)) := by
  rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨by simp, ?_, fun T _ ↦ isNonautDiffInclusionSolOn_iff.mpr ?_⟩
  · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  · refine ⟨fun s ↦ -(x₀ * Real.exp (-s)), ?_, fun t _ ↦ ?_,
      Eventually.of_forall fun s ↦ by simp⟩
    · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).neg.intervalIntegrable
        0 T
    · have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun u ↦ x₀ * Real.exp (-u)) (-(x₀ * Real.exp (-s))) s := fun s _ ↦
        (((hasDerivAt_neg s).exp).const_mul x₀).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun s ↦ -(x₀ * Real.exp (-s))) volume 0 t :=
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).neg.intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [neg_zero, Real.exp_zero, mul_one] at hftc ⊢
      linarith

/-- Every global forward Filippov solution `γ` of `ODE.scalarLinearSetField` from `x₀` equals
`x₀ * Real.exp (-t)` for all `t ≥ 0`. -/
theorem eq_mul_exp_neg_of_isAutFilippovSol_scalarLinearSetField {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol scalarLinearSetField x₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t = x₀ * Real.exp (-t) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simpa using hγ.init
  · have hac : IsAbsolutelyContinuousOn γ 0 t := hγ.solFrom.isAbsolutelyContinuousOn ht
    have hae := hγ.solFrom.ae_hasDerivAt_mem ht
    have hupper : γ t ≤ γ 0 * Real.exp (-1 * (t - 0)) := by
      refine le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht hac ?_
      filter_upwards [hae] with s ⟨_, hmem⟩
      rw [mem_scalarLinearSetField_iff] at hmem
      linarith
    have hac_neg : IsAbsolutelyContinuousOn (fun s ↦ -γ s) 0 t := by
      obtain ⟨v, hv, hrep⟩ := isAbsolutelyContinuousOn_iff.mp hac
      exact isAbsolutelyContinuousOn_iff.mpr ⟨fun s ↦ -v s, hv.neg, fun s hs ↦ by
        rw [hrep s hs, neg_add, intervalIntegral.integral_neg]⟩
    have hlower : -γ t ≤ -γ 0 * Real.exp (-1 * (t - 0)) := by
      refine le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht hac_neg ?_
      filter_upwards [hae] with s ⟨hdt, hmem⟩
      rw [mem_scalarLinearSetField_iff] at hmem
      have hdt_neg : HasDerivAt (fun u ↦ -γ u) (-deriv γ s) s := hdt.neg
      rw [hdt_neg.deriv, hmem]
      linarith
    rw [hγ.init, sub_zero, neg_one_mul] at hupper hlower
    linarith

/-- The linear field `ODE.scalarLinearSetField` is forward well-posed on `[0, ∞)`. -/
theorem isForwardWellPosedFilippov_scalarLinearSetField :
    IsForwardWellPosedFilippov scalarLinearSetField :=
  ⟨fun x₀ ↦ ⟨_, isAutFilippovSol_scalarLinearSetField x₀⟩, fun _ _ _ h₁ h₂ _ ht ↦ by
    rw [eq_mul_exp_neg_of_isAutFilippovSol_scalarLinearSetField h₁ ht,
      eq_mul_exp_neg_of_isAutFilippovSol_scalarLinearSetField h₂ ht]⟩

/-- The origin of `ODE.scalarLinearSetField` is Lyapunov stable. -/
theorem isLyapunovStableOrigin_scalarLinearSetField :
    IsLyapunovStableOrigin scalarLinearSetField := by
  refine isLyapunovStableOrigin_of_norm_le_init (by simp) fun x₀ γ hγ t ht ↦ ?_
  rw [eq_mul_exp_neg_of_isAutFilippovSol_scalarLinearSetField hγ ht, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
  exact mul_le_of_le_one_right (abs_nonneg x₀) (Real.exp_le_one_iff.mpr (by linarith))

/-- Every global forward Filippov solution of `ODE.scalarLinearSetField` converges exponentially to
`0` as `t → +∞`. -/
theorem tendsto_zero_of_isAutFilippovSol_scalarLinearSetField {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol scalarLinearSetField x₀ γ) :
    Tendsto γ atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ x₀ * Real.exp (-t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [mul_zero] using (tendsto_const_nhds (x := x₀)).mul hexp
  refine hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  exact (eq_mul_exp_neg_of_isAutFilippovSol_scalarLinearSetField hγ ht).symm

/-- The origin of `ODE.scalarLinearSetField` is not globally finite-time stable, separating
Lyapunov and global exponential stability from finite-time stability. -/
theorem not_isFiniteTimeStableOrigin_scalarLinearSetField :
    ¬ IsFiniteTimeStableOrigin scalarLinearSetField := by
  intro hfts
  obtain ⟨τ, hτ, hzero⟩ := hfts.2.2 1
  have hval := hzero (fun t ↦ 1 * Real.exp (-t)) (isAutFilippovSol_scalarLinearSetField 1) τ le_rfl
  simp only [one_mul] at hval
  exact Real.exp_ne_zero (-τ) hval

end LinearDecayWitness

section SqrtDecayWitness

/-- Scalar non-Lipschitz square-root decay set-valued vector field
`F_root(x) = {-√|x| * scalarSgn x}` on `ℝ`. -/
noncomputable def scalarSqrtSetField (x : ℝ) : Set ℝ :=
  {-Real.sqrt |x| * scalarSgn x}

/-- Definitional unfolding of `ODE.scalarSqrtSetField`. -/
theorem scalarSqrtSetField_def (x : ℝ) :
    scalarSqrtSetField x = {-Real.sqrt |x| * scalarSgn x} := rfl

/-- Membership characterization for `ODE.scalarSqrtSetField`. -/
@[simp, grind =]
theorem mem_scalarSqrtSetField_iff {x v : ℝ} :
    v ∈ scalarSqrtSetField x ↔ v = -Real.sqrt |x| * scalarSgn x := Set.mem_singleton_iff

/-- Explicit finite-time settling trajectory for `ODE.scalarSqrtSetField` starting from `x₀`. -/
private noncomputable def sqrtDecayTraj (x₀ t : ℝ) : ℝ :=
  max (Real.sqrt |x₀| - t / 2) 0 ^ 2 * scalarSgn x₀

/-- Helper derivative rule: `u ↦ (max u 0) ^ 2` has derivative `2 * max u 0` at every `u : ℝ`. -/
private lemma hasDerivAt_max_zero_sq (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ max w 0 ^ 2) (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_right hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hu) fun w hw ↦ by
        show max w 0 ^ 2 = 0
        rw [max_eq_right (mem_Iio.mp hw).le]; norm_num)
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont_fn : Continuous (fun h : ℝ ↦ max h 0) := continuous_id.max continuous_const
    have hcont : Tendsto (fun h : ℝ ↦ max h 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [max_self] using (hcont_fn.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hcont.congr fun h ↦ ?_
    simp only [zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul]
    by_cases hh : 0 < h
    · rw [max_eq_left hh.le, sq, inv_mul_cancel_left₀ hh.ne']
    · rw [max_eq_right (not_lt.mp hh)]; norm_num
  · rw [max_eq_left hu.le]
    have hd : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun w hw ↦ by
        show max w 0 ^ 2 = w ^ 2
        rw [max_eq_left (mem_Ioi.mp hw).le])

/-- Algebraic identity evaluating `-√|sqrtDecayTraj x₀ t| * scalarSgn (sqrtDecayTraj x₀ t)`. -/
private lemma sqrtDecayTraj_rhs_eq (x₀ t : ℝ) :
    -Real.sqrt |sqrtDecayTraj x₀ t| * scalarSgn (sqrtDecayTraj x₀ t) =
      -max (Real.sqrt |x₀| - t / 2) 0 * scalarSgn x₀ := by
  set m : ℝ := max (Real.sqrt |x₀| - t / 2) 0
  have hm0 : 0 ≤ m := le_max_right _ _
  change -Real.sqrt |m ^ 2 * scalarSgn x₀| * scalarSgn (m ^ 2 * scalarSgn x₀) =
    -m * scalarSgn x₀
  rcases hm0.eq_or_lt with hm_eq | hm_pos
  · simp [← hm_eq]
  · rcases lt_trichotomy x₀ 0 with hx | rfl | hx
    · have hneg : m ^ 2 * scalarSgn x₀ < 0 := by
        rw [scalarSgn_of_neg hx]; nlinarith
      rw [scalarSgn_of_neg hneg, scalarSgn_of_neg hx, abs_mul,
        abs_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, mul_one,
        abs_of_pos (sq_pos_of_pos hm_pos), Real.sqrt_sq hm0]
    · simp
    · have hpos : 0 < m ^ 2 * scalarSgn x₀ := by
        rw [scalarSgn_of_pos hx]; positivity
      rw [abs_of_pos hpos, scalarSgn_of_pos hpos, scalarSgn_of_pos hx]
      simp [Real.sqrt_sq hm0]

/-- Pointwise differential equation satisfied by `sqrtDecayTraj x₀` on `ℝ`. -/
private lemma hasDerivAt_sqrtDecayTraj (x₀ t : ℝ) :
    HasDerivAt (sqrtDecayTraj x₀)
      (-Real.sqrt |sqrtDecayTraj x₀ t| * scalarSgn (sqrtDecayTraj x₀ t)) t := by
  rw [sqrtDecayTraj_rhs_eq]
  have hu : HasDerivAt (fun s : ℝ ↦ Real.sqrt |x₀| - s / 2) (-(1 / 2 : ℝ)) t :=
    ((hasDerivAt_id t).div_const 2).const_sub (Real.sqrt |x₀|)
  have hm := (hasDerivAt_max_zero_sq (Real.sqrt |x₀| - t / 2)).comp t hu
  exact (hm.mul_const (scalarSgn x₀)).congr_deriv (by ring)

/-- `sqrtDecayTraj x₀` is a global forward Filippov solution of `ODE.scalarSqrtSetField` from `x₀`.
-/
private lemma isAutFilippovSol_sqrtDecayTraj (x₀ : ℝ) :
    IsAutFilippovSol scalarSqrtSetField x₀ (sqrtDecayTraj x₀) := by
  have hinit : sqrtDecayTraj x₀ 0 = x₀ := by
    simp only [sqrtDecayTraj, zero_div, sub_zero, max_eq_left (Real.sqrt_nonneg |x₀|),
      Real.sq_sqrt (abs_nonneg x₀)]
    rcases lt_trichotomy x₀ 0 with hx | rfl | hx
    · rw [scalarSgn_of_neg hx, abs_of_neg hx]; ring
    · simp
    · rw [scalarSgn_of_pos hx, abs_of_pos hx, mul_one]
  have hcont_traj : Continuous (sqrtDecayTraj x₀) :=
    (((continuous_const.sub (continuous_id.div_const 2)).max continuous_const).pow 2).mul
      continuous_const
  let v : ℝ → ℝ := fun s ↦ -Real.sqrt |sqrtDecayTraj x₀ s| * scalarSgn (sqrtDecayTraj x₀ s)
  have hv_cont : Continuous v := by
    have hv_eq : v = fun s ↦ -max (Real.sqrt |x₀| - s / 2) 0 * scalarSgn x₀ :=
      funext (sqrtDecayTraj_rhs_eq x₀)
    rw [hv_eq]
    exact ((continuous_const.sub (continuous_id.div_const 2)).max continuous_const).neg.mul
      continuous_const
  rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨hinit, hcont_traj.continuousOn, fun T _ ↦ isNonautDiffInclusionSolOn_iff.mpr ?_⟩
  refine ⟨v, hv_cont.intervalIntegrable 0 T, fun t _ ↦ ?_,
    Eventually.of_forall fun s ↦ by simp [v]⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_sqrtDecayTraj x₀ s) (hv_cont.intervalIntegrable 0 t)
  linarith

/-- Monotonicity of `|γ|` along any global forward Filippov solution `γ` of
`ODE.scalarSqrtSetField` on `[0, ∞)`. -/
private lemma abs_antitone_of_isAutFilippovSol_scalarSqrtSetField {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol scalarSqrtSetField x₀ γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |γ b| ≤ |γ a| := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hsol_b := (isNonautDiffInclusionSolFrom_iff.mp hγ.solFrom).2 b (ha.trans_lt hlt)
    have hsol_ab := hsol_b.mono ha hab le_rfl
    obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp hsol_ab
    have hsq := (norm_sq_sub_eq_intervalIntegral hab hv hrep).2
    have hinner_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), inner ℝ (γ s) (v s) ≤ 0 := by
      filter_upwards [hae] with s hs
      rw [mem_scalarSqrtSetField_iff] at hs
      have hmul : γ s * v s = -(Real.sqrt |γ s| * |γ s|) := by
        rw [hs, show γ s * (-Real.sqrt |γ s| * scalarSgn (γ s)) =
          -(Real.sqrt |γ s| * (γ s * scalarSgn (γ s))) by ring, mul_scalarSgn_eq_abs]
      have hnn : 0 ≤ Real.sqrt |γ s| * |γ s| := by positivity
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm (v s) (γ s), hmul] using
        neg_nonpos.mpr hnn
    have hint_int : IntervalIntegrable (fun s ↦ inner ℝ (γ s) (v s)) volume a b := by
      have hcont_γ : ContinuousOn γ (Set.Icc a b) :=
        hγ.continuousOn.mono fun t (ht : t ∈ Set.Icc a b) ↦ ha.trans ht.1
      have hint_on : IntegrableOn (fun s ↦ γ s * v s) (Set.Icc a b) volume := by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont_γ
        have hv_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hv
        refine (hv_int.norm.const_mul C).mono'
          ((hcont_γ.aestronglyMeasurable measurableSet_Icc).mul hv_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _)
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint_on).congr
        fun s _ ↦ by simp [mul_comm]
    have hint_le : ∫ s in a..b, inner ℝ (γ s) (v s) ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      exact intervalIntegral.integral_mono_ae_restrict hab hint_int intervalIntegrable_const
        hinner_nonpos
    have hnorm_sq : ‖γ b‖ ^ 2 ≤ ‖γ a‖ ^ 2 := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq] at hnorm_sq
    simpa only [abs_abs] using hnorm_sq

/-- Oddness symmetry: negating a solution of `ODE.scalarSqrtSetField` from `x₀` yields a solution
from `-x₀`. -/
private lemma neg_isAutFilippovSol_scalarSqrtSetField {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol scalarSqrtSetField x₀ γ) :
    IsAutFilippovSol scalarSqrtSetField (-x₀) (fun t ↦ -γ t) := by
  rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨by simp [hγ.init], hγ.continuousOn.neg, fun T hT ↦ isNonautDiffInclusionSolOn_iff.mpr ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ :=
    isNonautDiffInclusionSolOn_iff.mp ((isNonautDiffInclusionSolFrom_iff.mp hγ.solFrom).2 T hT)
  refine ⟨fun s ↦ -v s, hv.neg, fun t ht ↦ by
    rw [hrep t ht, neg_add, intervalIntegral.integral_neg], ?_⟩
  filter_upwards [hae] with s hs
  rw [mem_scalarSqrtSetField_iff] at hs ⊢
  rw [hs, abs_neg, scalarSgn_neg]
  ring

/-- Along any solution `γ` of `ODE.scalarSqrtSetField` from `x₀` that remains strictly positive on
`[0, t₁]` (`0 ≤ t₁`), `√(γ t₁) = √x₀ - t₁ / 2`. -/
private lemma sqrt_eq_of_pos_on_Icc {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol scalarSqrtSetField x₀ γ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hpos : ∀ s ∈ Set.Icc 0 t₁, 0 < γ s) :
    Real.sqrt (γ t₁) = Real.sqrt x₀ - t₁ / 2 := by
  rcases ht₁.eq_or_lt with rfl | hlt
  · simp [hγ.init]
  · obtain ⟨v, hv, hrep, hae⟩ :=
      isNonautDiffInclusionSolOn_iff.mp ((isNonautDiffInclusionSolFrom_iff.mp hγ.solFrom).2 t₁ hlt)
    have hγ_ac := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht₁
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mp hv)).mpr hrep
    have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (γ s)) 0 t₁ :=
      hγ_ac.1.comp_of_contDiffAt (φ := Real.sqrt) fun y ⟨s, hs, hys⟩ ↦ by
        rw [uIcc_of_le ht₁] at hs
        exact Real.contDiffAt_sqrt (hys ▸ (hpos s hs).ne')
    have hderiv_ae : ∀ᵐ s ∂volume,
        s ∈ Set.uIoc 0 t₁ → deriv (fun u ↦ Real.sqrt (γ u)) s = -(1 / 2 : ℝ) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hγ_ac.2,
        (ae_restrict_iff' measurableSet_Icc).mp hae] with s hdt hv_mem hsmem
      have hsIcc : s ∈ Set.Icc 0 t₁ := Ioc_subset_Icc_self (uIoc_of_le ht₁ ▸ hsmem)
      have hs_pos : 0 < γ s := hpos s hsIcc
      have hv_eq : v s = -Real.sqrt (γ s) := by
        have hm := mem_scalarSqrtSetField_iff.mp (hv_mem hsIcc)
        rwa [abs_of_pos hs_pos, scalarSgn_of_pos hs_pos, mul_one] at hm
      have hsqrt_ne : Real.sqrt (γ s) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      have hd_sqrt := (hdt hsIcc).sqrt hs_pos.ne'
      rw [hd_sqrt.deriv, hv_eq]
      field_simp [hsqrt_ne]
    have hftc := hψ_ac.integral_deriv_eq_sub
    have hint_eq : ∫ s in (0 : ℝ)..t₁, deriv (fun u ↦ Real.sqrt (γ u)) s = -(t₁ / 2) := by
      rw [intervalIntegral.integral_congr_ae hderiv_ae, intervalIntegral.integral_const]
      simp [smul_eq_mul]; ring
    rw [hγ.init] at hftc
    linarith

/-- Uniqueness for `ODE.scalarSqrtSetField` when `0 < x₀`. -/
private lemma eq_sqrtDecayTraj_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol scalarSqrtSetField x₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t = sqrtDecayTraj x₀ t := by
  set τ₀ : ℝ := 2 * Real.sqrt x₀
  have hτ₀_pos : 0 < τ₀ := by positivity
  have hpos_Ico : ∀ s ∈ Set.Ico 0 τ₀, 0 < γ s := by
    intro s ⟨hs0, hsτ⟩
    by_contra hnp
    push Not at hnp
    let S₀ : Set ℝ := {u ∈ Set.Icc 0 s | γ u ≤ 0}
    have hS₀_ne : S₀.Nonempty := ⟨s, ⟨hs0, le_rfl⟩, hnp⟩
    have hS₀_bdd : BddBelow S₀ := ⟨0, fun u hu ↦ hu.1.1⟩
    have hS₀_closed : IsClosed S₀ := by
      have hcont_s : ContinuousOn γ (Set.Icc 0 s) := hγ.continuousOn.mono Set.Icc_subset_Ici_self
      exact hcont_s.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set u₀ : ℝ := sInf S₀
    have hu₀_mem : u₀ ∈ S₀ := hS₀_closed.csInf_mem hS₀_ne hS₀_bdd
    have hu₀_pos : 0 < u₀ := hu₀_mem.1.1.lt_of_ne' fun h0 ↦ by
      have hγ0 : γ 0 ≤ 0 := h0 ▸ hu₀_mem.2
      linarith [hγ.init]
    have hpos_before : ∀ u ∈ Set.Ico 0 u₀, 0 < γ u := fun u ⟨hu0, hu_lt⟩ ↦ by
      by_contra hle
      push Not at hle
      exact not_le_of_gt hu_lt (csInf_le hS₀_bdd ⟨⟨hu0, hu_lt.le.trans hu₀_mem.1.2⟩, hle⟩)
    have hformula_before : Set.EqOn γ (fun u ↦ (Real.sqrt x₀ - u / 2) ^ 2) (Set.Ico 0 u₀) := by
      intro u hu
      have hsq := sqrt_eq_of_pos_on_Icc hγ hu.1 fun w hw ↦
        hpos_before w ⟨hw.1, hw.2.trans_lt hu.2⟩
      rw [← Real.sq_sqrt (hpos_before u hu).le, hsq]
    have hcont_rhs : Continuous (fun u : ℝ ↦ (Real.sqrt x₀ - u / 2) ^ 2) :=
      (continuous_const.sub (continuous_id.div_const 2)).pow 2
    have hγ_u₀_eq : γ u₀ = (Real.sqrt x₀ - u₀ / 2) ^ 2 :=
      hformula_before.of_subset_closure
        (hγ.continuousOn.mono (Set.Icc_subset_Ici_self : Set.Icc 0 u₀ ⊆ Set.Ici 0))
        hcont_rhs.continuousOn Set.Ico_subset_Icc_self (by rw [closure_Ico hu₀_pos.ne])
        ⟨hu₀_pos.le, le_rfl⟩
    have hu₀_lt_τ : u₀ < τ₀ := hu₀_mem.1.2.trans_lt hsτ
    have hpos_rhs : 0 < (Real.sqrt x₀ - u₀ / 2) ^ 2 := by
      have hsub_pos : 0 < Real.sqrt x₀ - u₀ / 2 := by linarith
      positivity
    linarith [hu₀_mem.2]
  have hformula_Ico : Set.EqOn γ (sqrtDecayTraj x₀) (Set.Ico 0 τ₀) := by
    intro s hs
    have hsq := sqrt_eq_of_pos_on_Icc hγ hs.1 fun w hw ↦
      hpos_Ico w ⟨hw.1, hw.2.trans_lt hs.2⟩
    have hsub_nn : 0 ≤ Real.sqrt |x₀| - s / 2 := by rw [abs_of_pos hx₀]; linarith [hs.2]
    rw [sqrtDecayTraj, scalarSgn_of_pos hx₀, mul_one, max_eq_left hsub_nn, abs_of_pos hx₀,
      ← hsq, Real.sq_sqrt (hpos_Ico s hs).le]
  have hcont_traj : Continuous (sqrtDecayTraj x₀) :=
    (((continuous_const.sub (continuous_id.div_const 2)).max continuous_const).pow 2).mul
      continuous_const
  have hγ_τ₀ : γ τ₀ = 0 := by
    have heq := hformula_Ico.of_subset_closure
      (hγ.continuousOn.mono (Set.Icc_subset_Ici_self : Set.Icc 0 τ₀ ⊆ Set.Ici 0))
      hcont_traj.continuousOn Set.Ico_subset_Icc_self (by rw [closure_Ico hτ₀_pos.ne])
      ⟨hτ₀_pos.le, le_rfl⟩
    simpa [sqrtDecayTraj, τ₀, abs_of_pos hx₀] using heq
  rcases lt_or_ge t τ₀ with ht_lt | ht_ge
  · exact hformula_Ico ⟨ht, ht_lt⟩
  · have habs_le := abs_antitone_of_isAutFilippovSol_scalarSqrtSetField hγ hτ₀_pos.le ht_ge
    rw [hγ_τ₀, abs_zero, abs_nonpos_iff] at habs_le
    have hsub_np : Real.sqrt |x₀| - t / 2 ≤ 0 := by rw [abs_of_pos hx₀]; linarith
    rw [habs_le, sqrtDecayTraj, max_eq_right hsub_np]; norm_num

/-- Every global forward Filippov solution `γ` of `ODE.scalarSqrtSetField` from `x₀` equals
`sqrtDecayTraj x₀ t` for all `t ≥ 0`. -/
private lemma eq_sqrtDecayTraj_of_isAutFilippovSol_scalarSqrtSetField {x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol scalarSqrtSetField x₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t = sqrtDecayTraj x₀ t := by
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · have hneg_eq := eq_sqrtDecayTraj_of_pos (neg_pos.mpr hx₀)
      (neg_isAutFilippovSol_scalarSqrtSetField hγ) ht
    have htraj_neg : sqrtDecayTraj (-x₀) t = -sqrtDecayTraj x₀ t := by
      simp only [sqrtDecayTraj, abs_neg, scalarSgn_neg, mul_neg]
    linarith
  · have habs := abs_antitone_of_isAutFilippovSol_scalarSqrtSetField hγ le_rfl ht
    rw [hγ.init, abs_zero, abs_nonpos_iff] at habs
    simp [habs, sqrtDecayTraj]
  · exact eq_sqrtDecayTraj_of_pos hx₀ hγ ht

/-- The non-Lipschitz field `ODE.scalarSqrtSetField` is forward well-posed on `[0, ∞)`. -/
theorem isForwardWellPosedFilippov_scalarSqrtSetField :
    IsForwardWellPosedFilippov scalarSqrtSetField :=
  ⟨fun x₀ ↦ ⟨_, isAutFilippovSol_sqrtDecayTraj x₀⟩, fun _ _ _ h₁ h₂ _ ht ↦ by
    rw [eq_sqrtDecayTraj_of_isAutFilippovSol_scalarSqrtSetField h₁ ht,
      eq_sqrtDecayTraj_of_isAutFilippovSol_scalarSqrtSetField h₂ ht]⟩

/-- The origin of `ODE.scalarSqrtSetField` is Lyapunov stable. -/
theorem isLyapunovStableOrigin_scalarSqrtSetField :
    IsLyapunovStableOrigin scalarSqrtSetField := by
  refine isLyapunovStableOrigin_of_norm_le_init (by simp) fun x₀ γ hγ t ht ↦ ?_
  simpa only [Real.norm_eq_abs, hγ.init] using
    abs_antitone_of_isAutFilippovSol_scalarSqrtSetField hγ le_rfl ht

/-- The origin of `ODE.scalarSqrtSetField` is globally finite-time stable. -/
theorem isFiniteTimeStableOrigin_scalarSqrtSetField :
    IsFiniteTimeStableOrigin scalarSqrtSetField := by
  refine ⟨isForwardWellPosedFilippov_scalarSqrtSetField, isLyapunovStableOrigin_scalarSqrtSetField,
    fun x₀ ↦ ⟨2 * Real.sqrt |x₀|, by positivity, fun γ hγ t ht ↦ ?_⟩⟩
  rw [eq_sqrtDecayTraj_of_isAutFilippovSol_scalarSqrtSetField hγ
    ((by positivity : 0 ≤ 2 * Real.sqrt |x₀|).trans ht), sqrtDecayTraj,
    max_eq_right (by linarith : Real.sqrt |x₀| - t / 2 ≤ 0)]
  norm_num

/-- Exact system settling time `sysSettlingTime scalarSqrtSetField x₀ = 2 * √|x₀|` for all
`x₀ : ℝ`. -/
theorem sysSettlingTime_scalarSqrtSetField (x₀ : ℝ) :
    sysSettlingTime scalarSqrtSetField x₀ = 2 * Real.sqrt |x₀| := by
  refine isForwardWellPosedFilippov_scalarSqrtSetField.sysSettlingTime_eq_of_unique_sol
    (isAutFilippovSol_sqrtDecayTraj x₀) (by positivity) (fun t ⟨ht0, ht_lt⟩ ↦ ?_) fun t ht ↦ ?_
  · have hsqrt_pos : 0 < Real.sqrt |x₀| := by linarith
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hsqrt_pos
    have hsub_pos : 0 < Real.sqrt |x₀| - t / 2 := by linarith
    have hsgn_ne : scalarSgn x₀ ≠ 0 := by
      rcases lt_or_gt_of_ne hx₀_ne with hx | hx
      · rw [scalarSgn_of_neg hx]; norm_num
      · rw [scalarSgn_of_pos hx]; norm_num
    rw [sqrtDecayTraj, max_eq_left hsub_pos.le]
    exact mul_ne_zero (pow_ne_zero 2 hsub_pos.ne') hsgn_ne
  · rw [sqrtDecayTraj, max_eq_right (by linarith : Real.sqrt |x₀| - t / 2 ≤ 0)]
    norm_num

/-- The origin of `ODE.scalarSqrtSetField` is not globally fixed-time stable because its settling
time `2 * √|x₀|` grows without bound as `|x₀| → ∞`. -/
theorem not_isFixedTimeStableOrigin_scalarSqrtSetField :
    ¬ IsFixedTimeStableOrigin scalarSqrtSetField := by
  intro hfix
  obtain ⟨_, Tmax, hTmax0, hbound⟩ := isFixedTimeStableOrigin_iff_exists_bound.mp hfix
  have hval := hbound ((Tmax + 1) ^ 2)
  have hpos : 0 ≤ Tmax + 1 := by linarith
  rw [sysSettlingTime_scalarSqrtSetField, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hpos] at hval
  linarith

end SqrtDecayWitness

section DiscreteComparisonSharpness

/-- Sharpness of monotonicity in `ODE.discrete_comparison_le`: without monotonicity of `f`,
`u (k + 1) = f (u k)`, `v (k + 1) ≤ f (v k)`, and `v 0 ≤ u 0` need not imply `v k ≤ u k` for all
`k : ℕ`. -/
theorem exists_discrete_comparison_nonmonotone_counterexample :
    ∃ (f : ℝ → ℝ) (u v : ℕ → ℝ),
      (∀ k, u (k + 1) = f (u k)) ∧ (∀ k, v (k + 1) ≤ f (v k)) ∧
        v 0 ≤ u 0 ∧ ¬ ∀ k, v k ≤ u k := by
  refine ⟨fun x ↦ -x, fun k ↦ (-1 : ℝ) ^ k, fun _ ↦ 0, fun k ↦ ?_, fun _ ↦ by norm_num,
    by norm_num, fun h ↦ ?_⟩
  · dsimp only; rw [pow_succ]; ring
  · have h1 := h 1; norm_num at h1

end DiscreteComparisonSharpness

end ODE
