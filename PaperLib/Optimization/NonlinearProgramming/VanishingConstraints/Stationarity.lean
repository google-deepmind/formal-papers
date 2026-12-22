module

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.NonlinearProgramming.VanishingConstraints.Basic
public import Mathlib.Analysis.Convex.Function

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# MPVC Strong Stationarity, Hoheisel–Kanzow Optimality, and Convex-Branch Sufficiency

Strong stationarity theory for `PaperLib.Optimization.VanishingConstraintProgram` in real Hilbert
spaces, anchored to Hoheisel–Kanzow (2008): MPVC Lagrangian calculus and multiplier sign
conditions (`mpvcLagrangian`, `HasStrongStationarySigns`, `IsStronglyStationaryOn`,
`IsStronglyStationary`, `HasMPVCGCQ`), Hoheisel–Kanzow necessity under `HasMPVCGCQ`,
`PaperLib.Optimization.NonlinearProgram.HasGCQ`, normal cone decomposition, and
`BoxProjection.extendedBox`, convex-branch local and global sufficiency, and planar
`EuclideanSpace ℝ (Fin 2)` separation witnesses.

## Main declarations

- Under `PaperLib.Optimization.VanishingConstraintProgram`: `mpvcLagrangian`, `mpvcLagrangian_def`,
  `mpvcLagrangian_apply`, `hasFDerivAt_mpvcLagrangian`, `fderiv_mpvcLagrangian`,
  `hasGradientAt_mpvcLagrangian`, `gradient_mpvcLagrangian`,
  `mpvcLagrangian_eq_obj_of_feasible_multipliers`, `HasStrongStationarySigns`,
  `hasStrongStationarySigns_def`, `hasStrongStationarySigns_iff`, `IsStronglyStationaryOn`,
  `isStronglyStationaryOn_def`, `isStronglyStationaryOn_iff`, `IsStronglyStationary`,
  `isStronglyStationary_def`, `isStronglyStationary_iff`, `isStronglyStationaryOn_univ_iff`,
  `HasMPVCGCQ`, `hasMPVCGCQ_def`, `hasMPVCGCQ_iff`, `HasMPVCGCQ.feasible`,
  `HasMPVCGCQ.polarCone_eq`, `hasMPVCGCQ_iff_toNonlinearProgram_hasGCQ`.
- `VanishingConstraintProgram.exists_isStronglyStationary_of_isLocalMinOn_hasMPVCGCQ`,
  `VanishingConstraintProgram.exists_isStronglyStationary_of_isLocalMinOn_hasGCQ`,
  `VanishingConstraintProgram.exists_isStronglyStationaryOn_of_mem_add_polarCone`,
  `VanishingConstraintProgram.mem_tangentConeAt_extendedBox_iff`,
  `VanishingConstraintProgram.polarCone_inter_mpvcLinearizedCone_extendedBox_subset`,
  `VanishingConstraintProgram.exists_isStronglyStationaryOn_extendedBox_of_isLocalMinOn_hasGCQ`,
  `VanishingConstraintProgram.isLocalMinOn_of_isStronglyStationaryOn_convexOn`,
  `VanishingConstraintProgram.isMinOn_of_isStronglyStationaryOn_convexOn`.
- `PaperLib.Optimization.exists_biactive_globalMin_isStronglyStationary_fin2`,
  `PaperLib.Optimization.exists_biactive_feasible_not_isStronglyStationary_fin2`,
  `PaperLib.Optimization.exists_indexSet0Pos_feasible_not_isStronglyStationary_fin2`.

## References

* Christoph Hansknecht, Julian Niederer, Andreas Potschka, *A Flow-based Method for Problems
  with Vanishing Constraints*, arXiv:2602.23830 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Gradient InnerProductSpace NNReal Pointwise
namespace PaperLib.Optimization
namespace VanishingConstraintProgram
private lemma toDual_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : E → ℝ) (x : E) :
    InnerProductSpace.toDual ℝ E (∇ φ x) = fderiv ℝ φ x := by ext p; simp [gradient]

private lemma neg_gradient_mem_polarCone_tangentConeAt_of_isLocalMinOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {S : Set E}
    {x : E} (hx : x ∈ S) (hmin : IsLocalMinOn f S x) (hf : DifferentiableAt ℝ f x) :
    -∇ f x ∈ polarCone (tangentConeAt ℝ≥0 S x) := by
  have hnorm := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    hx hmin hf.hasFDerivAt
  rw [mem_polarCone_iff]; intro w hw
  have hw_le := VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    hnorm hw
  have hid : ⟪-(∇ f x), w⟫_ℝ = (-(fderiv ℝ f x)) w := by
    rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]; simp
  rwa [hid]

/-! ### 1. MPVC Lagrangian, Multiplier Signs, Strong Stationarity, and MPVC-GCQ -/
section Lagrangian
variable {E ιEq ιIneq ιVC : Type*} [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC]
/-- The MPVC Lagrangian:
`P.obj x + ∑ y_i g_i(x) - ∑ μ_j h_j(x) + ∑ (ηH)_k H_k(x) + ∑ (ηG)_k G_k(x)`. -/
@[expose] def mpvcLagrangian (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E)
    (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) : ℝ :=
  P.obj x + (∑ i, y i * P.eqCon i x) - (∑ j, μ j * P.ineqCon j x) +
    (∑ k, ηH k * P.controlCon k x) + (∑ k, ηG k * P.vanishCon k x)

/-- Definitional unfolding of `VanishingConstraintProgram.mpvcLagrangian`. -/
theorem mpvcLagrangian_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) :
    P.mpvcLagrangian = fun x y μ ηH ηG ↦ P.obj x + (∑ i, y i * P.eqCon i x) -
      (∑ j, μ j * P.ineqCon j x) + (∑ k, ηH k * P.controlCon k x) +
      (∑ k, ηG k * P.vanishCon k x) := rfl

/-- Evaluation formula for `VanishingConstraintProgram.mpvcLagrangian`. -/
@[simp, grind =] theorem mpvcLagrangian_apply (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    (x : E) (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) :
    P.mpvcLagrangian x y μ ηH ηG = P.obj x + (∑ i, y i * P.eqCon i x) -
      (∑ j, μ j * P.ineqCon j x) + (∑ k, ηH k * P.controlCon k x) +
      (∑ k, ηG k * P.vanishCon k x) := rfl

section Calculus
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Fréchet derivative rule (`HasFDerivAt`) for `mpvcLagrangian` with respect to `x`. -/
theorem hasFDerivAt_mpvcLagrangian (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E}
    {y : ιEq → ℝ} {μ : ιIneq → ℝ} {ηH ηG : ιVC → ℝ} {f' : StrongDual ℝ E}
    {g' : ιEq → StrongDual ℝ E} {h' : ιIneq → StrongDual ℝ E} {H' G' : ιVC → StrongDual ℝ E}
    (hf : HasFDerivAt P.obj f' x) (hEq : ∀ i, HasFDerivAt (P.eqCon i) (g' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (h' j) x)
    (hH : ∀ k, HasFDerivAt (P.controlCon k) (H' k) x)
    (hG : ∀ k, HasFDerivAt (P.vanishCon k) (G' k) x) :
    HasFDerivAt (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) (f' + (∑ i, y i • g' i) -
      (∑ j, μ j • h' j) + (∑ k, ηH k • H' k) + (∑ k, ηG k • G' k)) x :=
  (((hf.fun_add (HasFDerivAt.fun_sum fun i _ ↦ (hEq i).const_mul (y i))).fun_sub
    (HasFDerivAt.fun_sum fun j _ ↦ (hIneq j).const_mul (μ j))).fun_add
      (HasFDerivAt.fun_sum fun k _ ↦ (hH k).const_mul (ηH k))).fun_add
        (HasFDerivAt.fun_sum fun k _ ↦ (hG k).const_mul (ηG k))

/-- Formula for `fderiv ℝ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x`. -/
theorem fderiv_mpvcLagrangian (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E}
    (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x) (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x) :
    fderiv ℝ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x = fderiv ℝ P.obj x +
      (∑ i, y i • fderiv ℝ (P.eqCon i) x) - (∑ j, μ j • fderiv ℝ (P.ineqCon j) x) +
      (∑ k, ηH k • fderiv ℝ (P.controlCon k) x) + (∑ k, ηG k • fderiv ℝ (P.vanishCon k) x) :=
  (P.hasFDerivAt_mpvcLagrangian hf.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt) (fun k ↦ (hH k).hasFDerivAt)
    (fun k ↦ (hG k).hasFDerivAt)).fderiv
end Calculus

section Gradient
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Gradient rule (`HasGradientAt`) for `mpvcLagrangian` on a complete inner product space. -/
theorem hasGradientAt_mpvcLagrangian (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E}
    {y : ιEq → ℝ} {μ : ιIneq → ℝ} {ηH ηG : ιVC → ℝ} {f' : E} {g' : ιEq → E} {h' : ιIneq → E}
    {H' G' : ιVC → E} (hf : HasGradientAt P.obj f' x)
    (hEq : ∀ i, HasGradientAt (P.eqCon i) (g' i) x)
    (hIneq : ∀ j, HasGradientAt (P.ineqCon j) (h' j) x)
    (hH : ∀ k, HasGradientAt (P.controlCon k) (H' k) x)
    (hG : ∀ k, HasGradientAt (P.vanishCon k) (G' k) x) :
    HasGradientAt (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) (f' + (∑ i, y i • g' i) -
      (∑ j, μ j • h' j) + (∑ k, ηH k • H' k) + (∑ k, ηG k • G' k)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_sub, map_add,
    map_sum, map_sum, map_sum, map_sum]
  simpa only [map_smul] using P.hasFDerivAt_mpvcLagrangian (hasGradientAt_iff_hasFDerivAt.1 hf)
    (fun i ↦ hasGradientAt_iff_hasFDerivAt.1 (hEq i))
    (fun j ↦ hasGradientAt_iff_hasFDerivAt.1 (hIneq j))
    (fun k ↦ hasGradientAt_iff_hasFDerivAt.1 (hH k))
    (fun k ↦ hasGradientAt_iff_hasFDerivAt.1 (hG k))

/-- Formula for `gradient (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x`. -/
theorem gradient_mpvcLagrangian (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E}
    (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x) (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x) :
    ∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x = ∇ P.obj x + (∑ i, y i • ∇ (P.eqCon i) x) -
      (∑ j, μ j • ∇ (P.ineqCon j) x) + (∑ k, ηH k • ∇ (P.controlCon k) x) +
      (∑ k, ηG k • ∇ (P.vanishCon k) x) :=
  (P.hasGradientAt_mpvcLagrangian hf.hasGradientAt (fun i ↦ (hEq i).hasGradientAt)
    (fun j ↦ (hIneq j).hasGradientAt) (fun k ↦ (hH k).hasGradientAt)
    (fun k ↦ (hG k).hasGradientAt)).gradient
end Gradient
end Lagrangian

section StrongStationarityDefs
variable {E ιEq ιIneq ιVC : Type*}
/-- Strong-stationarity multiplier sign and complementarity conditions for `(μ, ηH, ηG)` at `x`:
`0 ≤ μ`, `μ j * ineqCon j x = 0`, `ηH = 0` on `indexSetPos x`,
`ηH ≤ 0` on `indexSet00 x ∪ indexSet0Pos x`, `ηG = 0` on `indexSet0 x ∪ indexSetPosPos x`, and
`ηG ≤ 0` on `indexSetPos0 x`. -/
@[expose] def HasStrongStationarySigns (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E)
    (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) : Prop :=
  (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.ineqCon j x = 0) ∧
    (∀ k ∈ P.indexSetPos x, ηH k = 0) ∧ (∀ k ∈ P.indexSet00 x ∪ P.indexSet0Pos x, ηH k ≤ 0) ∧
    (∀ k ∈ P.indexSet0 x ∪ P.indexSetPosPos x, ηG k = 0) ∧ (∀ k ∈ P.indexSetPos0 x, ηG k ≤ 0)

/-- Definitional unfolding of `VanishingConstraintProgram.HasStrongStationarySigns`. -/
theorem hasStrongStationarySigns_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E)
    (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) : P.HasStrongStationarySigns x μ ηH ηG =
      ((∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.ineqCon j x = 0) ∧ (∀ k ∈ P.indexSetPos x, ηH k = 0) ∧
        (∀ k ∈ P.indexSet00 x ∪ P.indexSet0Pos x, ηH k ≤ 0) ∧
        (∀ k ∈ P.indexSet0 x ∪ P.indexSetPosPos x, ηG k = 0) ∧
        (∀ k ∈ P.indexSetPos0 x, ηG k ≤ 0)) := rfl

/-- Logical characterization of `VanishingConstraintProgram.HasStrongStationarySigns`. -/
@[grind =] theorem hasStrongStationarySigns_iff
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) :
    P.HasStrongStationarySigns x μ ηH ηG ↔ (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.ineqCon j x = 0) ∧
      (∀ k ∈ P.indexSetPos x, ηH k = 0) ∧ (∀ k ∈ P.indexSet00 x ∪ P.indexSet0Pos x, ηH k ≤ 0) ∧
      (∀ k ∈ P.indexSet0 x ∪ P.indexSetPosPos x, ηG k = 0) ∧
      (∀ k ∈ P.indexSetPos0 x, ηG k ≤ 0) := Iff.rfl

/-- At a feasible point `x`, strong-stationary multiplier signs make `mpvcLagrangian` equal
`P.obj x`. -/
theorem mpvcLagrangian_eq_obj_of_feasible_multipliers [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} (hx : P.IsFeasible x)
    (y : ιEq → ℝ) {μ : ιIneq → ℝ} {ηH ηG : ιVC → ℝ}
    (hs : P.HasStrongStationarySigns x μ ηH ηG) : P.mpvcLagrangian x y μ ηH ηG = P.obj x := by
  rw [mpvcLagrangian_apply, Finset.sum_eq_zero fun i _ ↦ by rw [hx.1 i, mul_zero],
    Finset.sum_eq_zero fun j _ ↦ hs.2.1 j, Finset.sum_eq_zero fun k _ ↦ by
      rcases eq_or_lt_of_le (hx.2.2.1 k) with h0 | hpos
      · rw [← h0, mul_zero]
      · rw [hs.2.2.1 k hpos, zero_mul],
    Finset.sum_eq_zero fun k _ ↦ by
      rcases eq_or_lt_of_le (hx.2.2.1 k) with h0 | hpos
      · rw [hs.2.2.2.2.1 k (Or.inl h0.symm), zero_mul]
      · rcases (P.mem_indexSetPos_iff_of_isFeasible hx).1 hpos with hPos0 | hPosPos
        · rw [hPos0.2, mul_zero]
        · rw [hs.2.2.2.2.1 k (Or.inr hPosPos), zero_mul]]
  ring
end StrongStationarityDefs

section StrongStationarityHilbert
variable {E ιEq ιIneq ιVC : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC]

/-- **Strong stationarity relative to a set `C`**: `x ∈ C`, `P.IsFeasible x`,
`P.HasStrongStationarySigns x μ ηH ηG`, and `-∇_x mpvcLagrangian ∈ (tangentConeAt ℝ≥0 C x)°`. -/
@[expose] def IsStronglyStationaryOn (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (C : Set E)
    (x : E)
    (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) : Prop :=
  x ∈ C ∧ P.IsFeasible x ∧ P.HasStrongStationarySigns x μ ηH ηG ∧
    -∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x ∈ polarCone (tangentConeAt ℝ≥0 C x)

/-- Definitional unfolding of `VanishingConstraintProgram.IsStronglyStationaryOn`. -/
theorem isStronglyStationaryOn_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (C : Set E)
    (x : E) (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) :
    P.IsStronglyStationaryOn C x y μ ηH ηG = (x ∈ C ∧ P.IsFeasible x ∧
      P.HasStrongStationarySigns x μ ηH ηG ∧ -∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x ∈
        polarCone (tangentConeAt ℝ≥0 C x)) := rfl

/-- Logical characterization of `VanishingConstraintProgram.IsStronglyStationaryOn`. -/
@[grind =] theorem isStronglyStationaryOn_iff
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (C : Set E) (x : E) (y : ιEq → ℝ)
    (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) : P.IsStronglyStationaryOn C x y μ ηH ηG ↔
      x ∈ C ∧ P.IsFeasible x ∧ P.HasStrongStationarySigns x μ ηH ηG ∧
        -∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x ∈
          polarCone (tangentConeAt ℝ≥0 C x) := Iff.rfl

/-- **Strong stationarity** (unconstrained domain `C = Set.univ`): `P.IsFeasible x`,
`P.HasStrongStationarySigns x μ ηH ηG`, and `∇_x mpvcLagrangian = 0`. -/
@[expose] def IsStronglyStationary (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E)
    (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) : Prop :=
  P.IsFeasible x ∧ P.HasStrongStationarySigns x μ ηH ηG ∧
    ∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x = 0

/-- Definitional unfolding of `VanishingConstraintProgram.IsStronglyStationary`. -/
theorem isStronglyStationary_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E)
    (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) : P.IsStronglyStationary x y μ ηH ηG =
      (P.IsFeasible x ∧ P.HasStrongStationarySigns x μ ηH ηG ∧
        ∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x = 0) := rfl

/-- Logical characterization of `VanishingConstraintProgram.IsStronglyStationary`. -/
@[grind =] theorem isStronglyStationary_iff
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) (y : ιEq → ℝ) (μ : ιIneq → ℝ)
    (ηH ηG : ιVC → ℝ) : P.IsStronglyStationary x y μ ηH ηG ↔
      P.IsFeasible x ∧ P.HasStrongStationarySigns x μ ηH ηG ∧
        ∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x = 0 := Iff.rfl

/-- Equivalence between `IsStronglyStationaryOn Set.univ` and `IsStronglyStationary`. -/
theorem isStronglyStationaryOn_univ_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E)
    (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ) :
    P.IsStronglyStationaryOn Set.univ x y μ ηH ηG ↔ P.IsStronglyStationary x y μ ηH ηG := by
  rw [isStronglyStationaryOn_iff, isStronglyStationary_iff, tangentConeAt_univ]
  have hpol : ∀ v : E, v ∈ polarCone (Set.univ : Set E) ↔ v = 0 := fun v ↦ by
    rw [mem_polarCone_iff]
    exact ⟨fun hv ↦ real_inner_self_nonpos.1 (hv v (Set.mem_univ v)),
      fun hv w _ ↦ by rw [hv, inner_zero_left]⟩
  simp only [Set.mem_univ, true_and, hpol, neg_eq_zero]
end StrongStationarityHilbert

section MPVCGCQ
variable {E ιEq ιIneq ιVC : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **MPVC Guignard constraint qualification (`HasMPVCGCQ`)** at `x`: `P.IsFeasible x` and the
polar cones of `tangentConeAt ℝ≥0 P.feasibleSet x` and `P.mpvcLinearizedCone x` coincide. -/
@[expose] def HasMPVCGCQ (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Prop :=
  P.IsFeasible x ∧ polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
    polarCone (P.mpvcLinearizedCone x)

/-- Definitional unfolding of `VanishingConstraintProgram.HasMPVCGCQ`. -/
theorem hasMPVCGCQ_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : P.HasMPVCGCQ x =
    (P.IsFeasible x ∧ polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
      polarCone (P.mpvcLinearizedCone x)) := rfl

/-- Logical characterization of `VanishingConstraintProgram.HasMPVCGCQ`. -/
@[simp, grind =] theorem hasMPVCGCQ_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.HasMPVCGCQ x ↔ P.IsFeasible x ∧ polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
      polarCone (P.mpvcLinearizedCone x) := Iff.rfl

/-- Any point satisfying `HasMPVCGCQ` is feasible. -/
theorem HasMPVCGCQ.feasible {P : VanishingConstraintProgram E ιEq ιIneq ιVC} {x : E}
    (h : P.HasMPVCGCQ x) : P.IsFeasible x := h.1

/-- Polar-cone equality at a point satisfying `HasMPVCGCQ`. -/
theorem HasMPVCGCQ.polarCone_eq {P : VanishingConstraintProgram E ιEq ιIneq ιVC} {x : E}
    (h : P.HasMPVCGCQ x) : polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
      polarCone (P.mpvcLinearizedCone x) := h.2

/-- When `controlCon` and `vanishCon` are Fréchet differentiable at `x`, `P.HasMPVCGCQ x` is
equivalent to `NonlinearProgram.HasGCQ P.toNonlinearProgram x`. -/
theorem hasMPVCGCQ_iff_toNonlinearProgram_hasGCQ
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E}
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x) :
    P.HasMPVCGCQ x ↔ NonlinearProgram.HasGCQ P.toNonlinearProgram x := by
  rw [hasMPVCGCQ_iff, NonlinearProgram.hasGCQ_iff, toNonlinearProgram_isFeasible_iff,
    toNonlinearProgram_feasibleSet]
  exact ⟨fun ⟨hx, hpol⟩ ↦ ⟨hx, by
      rwa [P.toNonlinearProgram_linearizedFeasibleCone_eq_mpvcLinearizedCone hx hH hG]⟩,
    fun ⟨hx, hpol⟩ ↦ ⟨hx, by
      rwa [P.toNonlinearProgram_linearizedFeasibleCone_eq_mpvcLinearizedCone hx hH hG] at hpol⟩⟩
end MPVCGCQ

/-! ### 2. Hoheisel–Kanzow Strong Stationarity Necessity and Convex-Branch Sufficiency -/
section FarkasHelpers
private abbrev MPVCActiveIdx (ιEq ιIneq ιVC : Type*) :=
  (ιEq ⊕ ιEq) ⊕ ιIneq ⊕ ιVC ⊕ (ιVC ⊕ ιVC) ⊕ ιVC

private noncomputable def mpvcActiveDuals {E ιEq ιIneq ιVC : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E)
    [DecidablePred fun j : ιIneq ↦ P.ineqCon j x = 0]
    [DecidablePred (· ∈ P.indexSet00 x ∪ P.indexSet0Pos x)]
    [DecidablePred (· ∈ P.indexSet0Neg x)] [DecidablePred (· ∈ P.indexSetPos0 x)] :
    MPVCActiveIdx ιEq ιIneq ιVC → StrongDual ℝ E
  | Sum.inl (Sum.inl i) => fderiv ℝ (P.eqCon i) x
  | Sum.inl (Sum.inr i) => -fderiv ℝ (P.eqCon i) x
  | Sum.inr (Sum.inl j) => if P.ineqCon j x = 0 then fderiv ℝ (P.ineqCon j) x else 0
  | Sum.inr (Sum.inr (Sum.inl k)) =>
      if k ∈ P.indexSet00 x ∪ P.indexSet0Pos x then fderiv ℝ (P.controlCon k) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl k)))) =>
      if k ∈ P.indexSet0Neg x then fderiv ℝ (P.controlCon k) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))) =>
      if k ∈ P.indexSet0Neg x then -fderiv ℝ (P.controlCon k) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) =>
      if k ∈ P.indexSetPos0 x then fderiv ℝ (P.vanishCon k) x else 0

private lemma forall_mpvcActiveDuals_nonneg_iff {E ιEq ιIneq ιVC : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    (x d : E) [DecidablePred fun j : ιIneq ↦ P.ineqCon j x = 0]
    [DecidablePred (· ∈ P.indexSet00 x ∪ P.indexSet0Pos x)]
    [DecidablePred (· ∈ P.indexSet0Neg x)] [DecidablePred (· ∈ P.indexSetPos0 x)] :
    (∀ a : MPVCActiveIdx ιEq ιIneq ιVC, 0 ≤ mpvcActiveDuals P x a d) ↔
      d ∈ P.mpvcLinearizedCone x := by
  rw [P.mem_mpvcLinearizedCone_iff]; constructor
  · intro ha; refine ⟨fun i ↦ ?_, fun j hj ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h1 := ha (Sum.inl (Sum.inl i)); have h2 := ha (Sum.inl (Sum.inr i))
      dsimp only [mpvcActiveDuals] at h1 h2; change 0 ≤ -(fderiv ℝ (P.eqCon i) x d) at h2; linarith
    · simpa [mpvcActiveDuals, hj] using ha (Sum.inr (Sum.inl j))
    · simpa [mpvcActiveDuals, hk] using ha (Sum.inr (Sum.inr (Sum.inl k)))
    · have h1 := ha (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl k)))))
      have h2 := ha (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))))
      simp only [mpvcActiveDuals, hk, ↓reduceIte, neg_apply] at h1 h2; linarith
    · simpa [mpvcActiveDuals, hk] using ha (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))
  · rintro ⟨hEq, hIneq, h00p, h0n, hp0⟩ a
    rcases a with (i | i) | j | k | (k | k) | k <;> dsimp only [mpvcActiveDuals]
    · rw [hEq i]
    · change 0 ≤ -(fderiv ℝ (P.eqCon i) x d); rw [hEq i, neg_zero]
    · split_ifs with h <;> [exact hIneq j h; rfl]
    · split_ifs with h <;> [exact h00p k h; rfl]
    · split_ifs with h <;> [rw [h0n k h]; rfl]
    · split_ifs with h
      · change 0 ≤ -(fderiv ℝ (P.controlCon k) x d); rw [h0n k h, neg_zero]
      · rfl
    · split_ifs with h <;> [exact hp0 k h; rfl]

private lemma exists_strongStationarySigns_sum_eq_of_forall_nonneg {E ιEq ιIneq ιVC : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) (ψ : StrongDual ℝ E)
    (hψ : ∀ d ∈ P.mpvcLinearizedCone x, 0 ≤ ψ d) :
    ∃ (y : ιEq → ℝ) (μ : ιIneq → ℝ) (ηH ηG : ιVC → ℝ),
      P.HasStrongStationarySigns x μ ηH ηG ∧ ψ = (∑ i, (-y i) • fderiv ℝ (P.eqCon i) x) +
        (∑ j, μ j • fderiv ℝ (P.ineqCon j) x) + (∑ k, (-ηH k) • fderiv ℝ (P.controlCon k) x) +
        (∑ k, (-ηG k) • fderiv ℝ (P.vanishCon k) x) := by
  classical
  obtain ⟨c, hc, _, hcsum_lin⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun a : MPVCActiveIdx ιEq ιIneq ιVC ↦ -(mpvcActiveDuals P x a).toLinearMap)
      (Fin.elim0 : Fin 0 → Module.Dual ℝ E) (-ψ.toLinearMap)).1 fun d hd _ ↦
      neg_nonpos.2 <| hψ d ((forall_mpvcActiveDuals_nonneg_iff P x d).1 fun a ↦
        neg_nonpos.1 (hd a))
  have hcsum : ∑ a, c a • mpvcActiveDuals P x a = ψ := by
    ext d
    have hd := congr_arg (fun L : Module.Dual ℝ E ↦ L d) hcsum_lin
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
      mul_neg, Finset.sum_neg_distrib] at hd
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  let y : ιEq → ℝ := fun i ↦ c (Sum.inl (Sum.inr i)) - c (Sum.inl (Sum.inl i))
  let μ : ιIneq → ℝ := fun j ↦ if P.ineqCon j x = 0 then c (Sum.inr (Sum.inl j)) else 0
  let ηH : ιVC → ℝ := fun k ↦
    if k ∈ P.indexSet00 x ∪ P.indexSet0Pos x then -c (Sum.inr (Sum.inr (Sum.inl k)))
    else if k ∈ P.indexSet0Neg x then c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))) -
      c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl k))))) else 0
  let ηG : ιVC → ℝ := fun k ↦
    if k ∈ P.indexSetPos0 x then -c (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) else 0
  refine ⟨y, μ, ηH, ηG, ?_, ?_⟩
  · rw [P.hasStrongStationarySigns_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only [μ]; split_ifs <;> [exact hc _; exact le_rfl]
    · dsimp only [μ]; split_ifs with h <;> simp [h]
    · have h1 : k ∉ P.indexSet00 x ∪ P.indexSet0Pos x := by
        rintro (h | h) <;> exact (ne_of_gt hk) h.1
      have h2 : k ∉ P.indexSet0Neg x := fun h ↦ (ne_of_gt hk) h.1
      simp only [ηH, h1, ↓reduceIte, h2]
    · simp only [ηH, hk, ↓reduceIte, neg_nonpos]; exact hc _
    · have hnot : k ∉ P.indexSetPos0 x := by
        rintro ⟨hHpos, hG0⟩; rcases hk with h0 | hpp <;>
          [exact (ne_of_gt hHpos) h0; exact (ne_of_gt hpp.2) hG0]
      simp only [ηG, hnot, ↓reduceIte]
    · simp only [ηG, hk, ↓reduceIte, neg_nonpos]; exact hc _
  · have hEq : (∑ i : ιEq, (-y i) • fderiv ℝ (P.eqCon i) x) =
        ∑ i : ιEq, (c (Sum.inl (Sum.inl i)) • mpvcActiveDuals P x (Sum.inl (Sum.inl i)) +
          c (Sum.inl (Sum.inr i)) • mpvcActiveDuals P x (Sum.inl (Sum.inr i))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [y, mpvcActiveDuals]; rw [neg_sub, sub_smul, smul_neg, sub_eq_add_neg]
    have hIneq : (∑ j : ιIneq, μ j • fderiv ℝ (P.ineqCon j) x) =
        ∑ j : ιIneq, c (Sum.inr (Sum.inl j)) • mpvcActiveDuals P x (Sum.inr (Sum.inl j)) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [μ, mpvcActiveDuals]; split_ifs <;> simp
    have hH : (∑ k : ιVC, (-ηH k) • fderiv ℝ (P.controlCon k) x) =
        ∑ k : ιVC, (c (Sum.inr (Sum.inr (Sum.inl k))) •
          mpvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inl k))) +
        (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl k))))) •
          mpvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl k))))) +
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))) •
          mpvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [ηH, mpvcActiveDuals]
        by_cases h1 : k ∈ P.indexSet00 x ∪ P.indexSet0Pos x
        · have h2 : k ∉ P.indexSet0Neg x := by
            rintro ⟨_, hneg⟩; rcases h1 with ⟨_, h0⟩ | ⟨_, hpos⟩ <;> linarith
          simp [h1, h2]
        · by_cases h2 : k ∈ P.indexSet0Neg x <;> [simp [h1, h2, sub_smul]; simp [h1, h2]]
          abel
    have hG : (∑ k : ιVC, (-ηG k) • fderiv ℝ (P.vanishCon k) x) =
        ∑ k : ιVC, c (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) •
          mpvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [ηG, mpvcActiveDuals]; split_ifs <;> simp
    rw [← hcsum, hEq, hIneq, hH, hG]; simp only [Finset.sum_add_distrib, Fintype.sum_sum_type]; abel
end FarkasHelpers

section HoheiselKanzowNecessity
variable {E ιEq ιIneq ιVC : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC]

/-- **Hoheisel–Kanzow Strong Stationarity Necessity under MPVC-GCQ**: at a local minimizer `x`
of `P.obj` on `P.feasibleSet` with Fréchet differentiable objective and constraints and
`P.HasMPVCGCQ x`, there exist multipliers `(y, μ, ηH, ηG)` satisfying
`P.IsStronglyStationary x y μ ηH ηG`. -/
theorem exists_isStronglyStationary_of_isLocalMinOn_hasMPVCGCQ
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} (hgcq : P.HasMPVCGCQ x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x) (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x) :
    ∃ y μ ηH ηG, P.IsStronglyStationary x y μ ηH ηG := by
  obtain ⟨y, μ, ηH, ηG, hsigns, hsum⟩ :=
    exists_strongStationarySigns_sum_eq_of_forall_nonneg P x (fderiv ℝ P.obj x) fun d hd ↦ by
      have hv_le := (mem_polarCone_iff.1 (by rw [← hgcq.polarCone_eq]; exact
        neg_gradient_mem_polarCone_tangentConeAt_of_isLocalMinOn hgcq.feasible hmin hObj)) d hd
      rw [show ⟪-(∇ P.obj x), d⟫_ℝ = -(fderiv ℝ P.obj x d) by
        rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]; simp] at hv_le
      linarith
  refine ⟨y, μ, ηH, ηG, hgcq.feasible, hsigns, ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_zero, toDual_gradient_eq_fderiv,
    P.fderiv_mpvcLagrangian y μ ηH ηG hObj hEq hIneq hH hG, hsum]
  simp only [neg_smul, Finset.sum_neg_distrib]; abel

/-- **Hoheisel–Kanzow Strong Stationarity Necessity under Standard NLP-GCQ** (Hoheisel and
Kanzow 2008, Theorem 2.5): at a local minimizer `x` of `P.obj` on `P.feasibleSet` with
Fréchet differentiable objective and constraints and
`NonlinearProgram.HasGCQ P.toNonlinearProgram x`, there exist multipliers `(y, μ, ηH, ηG)`
satisfying `P.IsStronglyStationary x y μ ηH ηG`. -/
theorem exists_isStronglyStationary_of_isLocalMinOn_hasGCQ
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E}
    (hgcq : NonlinearProgram.HasGCQ P.toNonlinearProgram x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x) (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x) :
    ∃ y μ ηH ηG, P.IsStronglyStationary x y μ ηH ηG :=
  P.exists_isStronglyStationary_of_isLocalMinOn_hasMPVCGCQ
    ((P.hasMPVCGCQ_iff_toNonlinearProgram_hasGCQ hH hG).2 hgcq) hmin hObj hEq hIneq hH hG

/-- **Relative-to-`C` Normal-Cone Decomposition Strong Stationarity**: if `x ∈ C`,
`P.IsFeasible x`, objective and constraints are differentiable at `x`, and
`-∇ P.obj x ∈ (tangentConeAt ℝ≥0 C x)° + (P.mpvcLinearizedCone x)°`, then `x` is strongly
stationary relative to `C`. -/
theorem exists_isStronglyStationaryOn_of_mem_add_polarCone
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {C : Set E} {x : E} (hxC : x ∈ C)
    (hx : P.IsFeasible x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x) (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x)
    (hmem : -∇ P.obj x ∈ polarCone (tangentConeAt ℝ≥0 C x) +
      polarCone (P.mpvcLinearizedCone x)) :
    ∃ y μ ηH ηG, P.IsStronglyStationaryOn C x y μ ηH ηG := by
  rcases Set.mem_add.1 hmem with ⟨u, hu, w, hw, huw⟩
  let ψ : StrongDual ℝ E := -(InnerProductSpace.toDual ℝ E w)
  obtain ⟨y, μ, ηH, ηG, hsigns, hsum⟩ :=
    exists_strongStationarySigns_sum_eq_of_forall_nonneg P x ψ fun d hd ↦ by
      have hwd : ⟪w, d⟫_ℝ ≤ 0 := (mem_polarCone_iff.1 hw) d hd
      change 0 ≤ -(InnerProductSpace.toDual ℝ E w d)
      rw [InnerProductSpace.toDual_apply_apply]; linarith
  refine ⟨y, μ, ηH, ηG, hxC, hx, hsigns, ?_⟩
  have hgrad_eq : -∇ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x = u := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_neg, toDual_gradient_eq_fderiv,
      P.fderiv_mpvcLagrangian y μ ηH ηG hObj hEq hIneq hH hG, show fderiv ℝ P.obj x =
        -(InnerProductSpace.toDual ℝ E u) + ψ by
        have h1 : InnerProductSpace.toDual ℝ E (∇ P.obj x) =
            -(InnerProductSpace.toDual ℝ E (u + w)) := by rw [huw, map_neg, neg_neg]
        rw [toDual_gradient_eq_fderiv] at h1; rw [h1, map_add, neg_add], hsum]
    simp only [neg_smul, Finset.sum_neg_distrib]; abel
  rwa [hgrad_eq]
end HoheiselKanzowNecessity

section ExtendedBoxSpecialization
private lemma exists_pos_forall_le_add_mul {c₀ t₀ d₀ : ℝ} (hc₀ : c₀ ≤ t₀) (hEq : t₀ = c₀ → 0 ≤ d₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → c₀ ≤ t₀ + t * d₀ := by
  rcases eq_or_lt_of_le hc₀ with rfl | hlt
  · exact ⟨1, one_pos, fun t ht _ ↦ le_add_of_nonneg_right (mul_nonneg ht.le (hEq rfl))⟩
  · refine ⟨(t₀ - c₀) / (|d₀| + 1), div_pos (sub_pos.2 hlt) (by positivity), fun t ht htd ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left
      ((neg_le_abs d₀).trans (le_add_of_nonneg_right zero_le_one)) ht.le
    have h2 := (le_div_iff₀ (by positivity : 0 < |d₀| + 1)).1 htd.le
    linarith

private lemma exists_pos_forall_mem_extendedScalarInterval {a b : EReal} {t₀ d₀ : ℝ}
    (ht₀ : t₀ ∈ BoxProjection.extendedScalarInterval a b)
    (hL : (t₀ : EReal) = a → 0 ≤ d₀) (hU : (t₀ : EReal) = b → 0 ≤ -d₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      t₀ + t * d₀ ∈ BoxProjection.extendedScalarInterval a b := by
  rw [BoxProjection.mem_extendedScalarInterval_iff] at ht₀
  have hlow : ∃ δ₁, 0 < δ₁ ∧ ∀ t, 0 < t → t < δ₁ → a ≤ ((t₀ + t * d₀ : ℝ) : EReal) := by
    cases a with
    | top => exact absurd (top_le_iff.1 ht₀.1) (EReal.coe_ne_top t₀)
    | bot => exact ⟨1, one_pos, fun _ _ _ ↦ bot_le⟩
    | coe l =>
      obtain ⟨δ₁, hδ₁, h⟩ := exists_pos_forall_le_add_mul (EReal.coe_le_coe_iff.1 ht₀.1)
        fun heq ↦ hL (by rw [heq])
      exact ⟨δ₁, hδ₁, fun t ht hlt ↦ EReal.coe_le_coe_iff.2 (h t ht hlt)⟩
  have hupp : ∃ δ₂, 0 < δ₂ ∧ ∀ t, 0 < t → t < δ₂ → ((t₀ + t * d₀ : ℝ) : EReal) ≤ b := by
    cases b with
    | bot => exact absurd (le_bot_iff.1 ht₀.2) (EReal.coe_ne_bot t₀)
    | top => exact ⟨1, one_pos, fun _ _ _ ↦ le_top⟩
    | coe u =>
      obtain ⟨δ₂, hδ₂, h⟩ := exists_pos_forall_le_add_mul
        (neg_le_neg (EReal.coe_le_coe_iff.1 ht₀.2)) fun heq ↦
          hU (congrArg (fun r : ℝ ↦ (r : EReal)) (neg_inj.1 heq))
      exact ⟨δ₂, hδ₂, fun t ht hlt ↦ EReal.coe_le_coe_iff.2 (by linarith [h t ht hlt])⟩
  obtain ⟨δ₁, hδ₁, hL'⟩ := hlow; obtain ⟨δ₂, hδ₂, hU'⟩ := hupp
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hlt ↦ BoxProjection.mem_extendedScalarInterval_iff.2
    ⟨hL' t ht (hlt.trans_le (min_le_left _ _)), hU' t ht (hlt.trans_le (min_le_right _ _))⟩⟩

/-- Exact characterization of the Bouligand tangent cone `tangentConeAt ℝ≥0 (extendedBox xL xU) x`
on `EuclideanSpace ℝ (Fin n)`: a vector `d` is tangent iff `0 ≤ d k` at active lower bounds and
`0 ≤ -d k` at active upper bounds. -/
theorem mem_tangentConeAt_extendedBox_iff {n : ℕ} (xL xU : Fin n → EReal)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ BoxProjection.extendedBox xL xU)
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ tangentConeAt ℝ≥0 (BoxProjection.extendedBox xL xU) x ↔
      ∀ k : Fin n, ((x k : EReal) = xL k → 0 ≤ d k) ∧ ((x k : EReal) = xU k → 0 ≤ -d k) := by
  constructor
  · intro hd k
    rcases exists_fun_of_mem_tangentConeAt hd with ⟨α, l, hl, c, u, _, hus, hcu⟩
    have : l.NeBot := hl
    have hlim : Tendsto (fun a ↦ (c a : ℝ) * u a k) l (𝓝 (d k)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.tendsto.comp hcu).congr fun _ ↦ rfl
    refine ⟨fun hLk ↦ le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hus.mono fun a ha ↦ ?_),
      fun hUk ↦ neg_nonneg.2 (le_of_tendsto_of_tendsto hlim tendsto_const_nhds
        (hus.mono fun a ha ↦ ?_))⟩
    · have hmem := (BoxProjection.mem_extendedScalarInterval_iff.1
        (BoxProjection.mem_extendedBox_iff.1 ha k)).1
      rw [← hLk, EReal.coe_le_coe_iff, PiLp.add_apply] at hmem
      exact mul_nonneg (c a).coe_nonneg (by linarith)
    · have hmem := (BoxProjection.mem_extendedScalarInterval_iff.1
        (BoxProjection.mem_extendedBox_iff.1 ha k)).2
      rw [← hUk, EReal.coe_le_coe_iff, PiLp.add_apply] at hmem
      exact mul_nonpos_of_nonneg_of_nonpos (c a).coe_nonneg (by linarith)
  · intro hd
    choose δ hδpos hδ using fun k : Fin n ↦
      exists_pos_forall_mem_extendedScalarInterval (BoxProjection.mem_extendedBox_iff.1 hx k)
        (hd k).1 (hd k).2
    let T : ℝ := 1 / (1 + ∑ k : Fin n, 1 / δ k)
    have hsum_nonneg : 0 ≤ ∑ k : Fin n, 1 / δ k :=
      Finset.sum_nonneg fun k _ ↦ (one_div_pos.2 (hδpos k)).le
    have hTpos : 0 < T := one_div_pos.2 (by linarith)
    have hT_lt : ∀ k : Fin n, T < δ k := fun k ↦ by
      have hk_le : 1 / δ k ≤ ∑ j : Fin n, 1 / δ j :=
        Finset.single_le_sum (fun j _ ↦ (one_div_pos.2 (hδpos j)).le) (Finset.mem_univ k)
      have hk_lt : 1 / δ k < 1 + ∑ j : Fin n, 1 / δ j := by linarith
      simpa [T, one_div_div] using one_div_lt_one_div_of_lt (one_div_pos.2 (hδpos k)) hk_lt
    let c : ℕ → ℝ≥0 := fun m ↦ ⟨((m : ℝ) + 2) / T, by positivity⟩
    let u : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (T / ((m : ℝ) + 2)) • d
    refine mem_tangentConeAt_of_seq atTop c u
      (by simpa [u] using ((tendsto_const_nhds (x := T)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul_const d)
      (Eventually.of_forall fun m ↦ BoxProjection.mem_extendedBox_iff.2 fun k ↦
        hδ k _ (div_pos hTpos (by positivity))
          ((div_le_self hTpos.le (by linarith)).trans_lt (hT_lt k)))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ by
        symm; change (((m : ℝ) + 2) / T) • ((T / ((m : ℝ) + 2)) • d) = d
        have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
        have hT0 : T ≠ 0 := hTpos.ne'
        rw [smul_smul, show (((m : ℝ) + 2) / T) * (T / ((m : ℝ) + 2)) = 1 by field_simp, one_smul]))

private noncomputable def boxActiveDuals {n : ℕ} (xL xU : Fin n → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    Fin n ⊕ Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin n))
  | Sum.inl k => if (x k : EReal) = xL k then EuclideanSpace.proj (𝕜 := ℝ) k else 0
  | Sum.inr k => if (x k : EReal) = xU k then -(EuclideanSpace.proj (𝕜 := ℝ) k) else 0

private lemma symm_neg_sum_mem_polarCone {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {S : Set E}
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {φ : ι → StrongDual ℝ E}
    (hφ : ∀ d ∈ S, ∀ i, 0 ≤ φ i d) :
    (InnerProductSpace.toDual ℝ E).symm (-(∑ i, c i • φ i)) ∈ polarCone S := by
  rw [mem_polarCone_iff]; intro d hd
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply, neg_apply,
    FunLike.coe_sum, Finset.sum_apply, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hφ d hd i)

/-- Exact polar-cone sum decomposition for the intersection of an extended box tangent cone and
`mpvcLinearizedCone` on `EuclideanSpace ℝ (Fin n)`. -/
theorem polarCone_inter_mpvcLinearizedCone_extendedBox_subset {n : ℕ} {ιEq ιIneq ιVC : Type*}
    [Finite ιEq] [Finite ιIneq] [Finite ιVC]
    (P : VanishingConstraintProgram (EuclideanSpace ℝ (Fin n)) ιEq ιIneq ιVC)
    (xL xU : Fin n → EReal) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ BoxProjection.extendedBox xL xU) :
    polarCone
      (tangentConeAt ℝ≥0 (BoxProjection.extendedBox xL xU) x ∩ P.mpvcLinearizedCone x) ⊆
      polarCone (tangentConeAt ℝ≥0 (BoxProjection.extendedBox xL xU) x) +
        polarCone (P.mpvcLinearizedCone x) := by
  classical
  have := Fintype.ofFinite ιEq; have := Fintype.ofFinite ιIneq; have := Fintype.ofFinite ιVC
  intro v hv
  let duals := Sum.elim (boxActiveDuals xL xU x) (mpvcActiveDuals P x)
  have hnonneg : ∀ d : EuclideanSpace ℝ (Fin n),
      (∀ s, 0 ≤ duals s d) → 0 ≤ (-(InnerProductSpace.toDual ℝ _ v)) d := fun d hd ↦ by
    have hd_box : d ∈ tangentConeAt ℝ≥0 (BoxProjection.extendedBox xL xU) x := by
      rw [mem_tangentConeAt_extendedBox_iff xL xU hx]
      exact fun k ↦ ⟨fun hL ↦ by simpa [duals, boxActiveDuals, hL] using hd (Sum.inl (Sum.inl k)),
        fun hU ↦ by simpa [duals, boxActiveDuals, hU] using hd (Sum.inl (Sum.inr k))⟩
    have hvd := (mem_polarCone_iff.1 hv) d
      ⟨hd_box, (forall_mpvcActiveDuals_nonneg_iff P x d).1 fun a ↦ hd (Sum.inr a)⟩
    change 0 ≤ -(InnerProductSpace.toDual ℝ _ v d)
    rw [InnerProductSpace.toDual_apply_apply]; linarith
  obtain ⟨c, hc, _, hcsum_lin⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun s ↦ -(duals s).toLinearMap)
      (Fin.elim0 : Fin 0 → Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).toLinearMap).1 fun d hd _ ↦
      neg_nonneg.1 (hnonneg d fun s ↦ neg_nonpos.1 (hd s))
  have hcsum :
      ∑ s, c s • duals s = -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) := by
    ext d
    have hd := congr_arg (fun L : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d) hcsum_lin
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
      mul_neg, Finset.sum_neg_distrib] at hd
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      neg_apply]
    linarith
  let boxSum := ∑ b : Fin n ⊕ Fin n, c (Sum.inl b) • boxActiveDuals xL xU x b
  let mpvcSum := ∑ a : MPVCActiveIdx ιEq ιIneq ιVC, c (Sum.inr a) • mpvcActiveDuals P x a
  refine Set.mem_add.2 ⟨(InnerProductSpace.toDual ℝ _).symm (-boxSum),
    symm_neg_sum_mem_polarCone (fun b ↦ hc (Sum.inl b)) ?_,
    (InnerProductSpace.toDual ℝ _).symm (-mpvcSum),
    symm_neg_sum_mem_polarCone (fun a ↦ hc (Sum.inr a)) ?_, ?_⟩
  · intro d hd b
    have hdb := (mem_tangentConeAt_extendedBox_iff xL xU hx).1 hd
    rcases b with k | k <;> dsimp only [boxActiveDuals] <;> split_ifs with h <;>
      first | rfl | exact (hdb k).1 h | exact (hdb k).2 h
  · exact fun d hd ↦ (forall_mpvcActiveDuals_nonneg_iff P x d).2 hd
  · apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      ← neg_add, show boxSum + mpvcSum =
        -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) by
        simpa only [boxSum, mpvcSum, duals, Sum.elim_inl, Sum.elim_inr] using
          (Fintype.sum_sum_type fun s ↦ c s • duals s).symm.trans hcsum, neg_neg]

/-- **Extended-Box Strong Stationarity Necessity under GCQ** (Hoheisel and Kanzow 2008):
on `EuclideanSpace ℝ (Fin n)` with `C = BoxProjection.extendedBox xL xU`, at a local minimizer
`x ∈ C ∩ P.feasibleSet` with differentiable objective and constraints and polar-cone equality
`(tangentConeAt ℝ≥0 (C ∩ P.feasibleSet) x)° = (tangentConeAt ℝ≥0 C x ∩ P.mpvcLinearizedCone x)°`,
there exist `(y, μ, ηH, ηG)` satisfying `P.IsStronglyStationaryOn C x y μ ηH ηG`. -/
theorem exists_isStronglyStationaryOn_extendedBox_of_isLocalMinOn_hasGCQ
    {n : ℕ} {ιEq ιIneq ιVC : Type*} [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC]
    (P : VanishingConstraintProgram (EuclideanSpace ℝ (Fin n)) ιEq ιIneq ιVC)
    (xL xU : Fin n → EReal) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ BoxProjection.extendedBox xL xU ∩ P.feasibleSet)
    (hmin : IsLocalMinOn P.obj (BoxProjection.extendedBox xL xU ∩ P.feasibleSet) x)
    (hObj : DifferentiableAt ℝ P.obj x) (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x)
    (hgcq : polarCone
      (tangentConeAt ℝ≥0 (BoxProjection.extendedBox xL xU ∩ P.feasibleSet) x) =
      polarCone
        (tangentConeAt ℝ≥0 (BoxProjection.extendedBox xL xU) x ∩ P.mpvcLinearizedCone x)) :
    ∃ y μ ηH ηG, P.IsStronglyStationaryOn (BoxProjection.extendedBox xL xU) x y μ ηH ηG := by
  have hpol_tan := neg_gradient_mem_polarCone_tangentConeAt_of_isLocalMinOn hx hmin hObj
  rw [hgcq] at hpol_tan
  exact P.exists_isStronglyStationaryOn_of_mem_add_polarCone hx.1 hx.2 hObj hEq hIneq hH hG
    (P.polarCone_inter_mpvcLinearizedCone_extendedBox_subset xL xU hx.1 hpol_tan)
end ExtendedBoxSpecialization

section ConvexBranchSufficiency
private lemma le_add_fderiv_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {φ : E → ℝ} (hconv : ConvexOn ℝ S φ) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hφ : DifferentiableAt ℝ φ x) : φ x + fderiv ℝ φ x (y - x) ≤ φ y := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := fun t ↦ φ (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • x + t • y := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]; exact hconv.1 hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ :=
    ⟨convex_Icc (0 : ℝ) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
      have hlin : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
        dsimp only [γ, smul_eq_mul]
        calc x + (a * t₁ + b * t₂) • (y - x)
            = (a + b) • x + (a * t₁ + b * t₂) • (y - x) := by rw [hab, one_smul]
          _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
              rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
      dsimp only [ψ]; rw [hlin]; exact hconv.2 (hγ_mem t₁ ht₁) (hγ_mem t₂ ht₂) ha hb hab⟩
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hslope := hψ_conv.le_slope_of_hasDerivAt (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) zero_lt_one
    (hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp [γ]))
  rw [slope_def_field, show ψ 1 = φ y by simp [ψ, γ], show ψ 0 = φ x by simp [ψ, γ],
    sub_zero, div_one] at hslope; linarith

private lemma mpvcLagrangian_le_obj_of_signs {E ιEq ιIneq ιVC : Type*}
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC] (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    {x z : E} (hx : P.IsFeasible x) (hz : P.IsFeasible z) (y : ιEq → ℝ) {μ : ιIneq → ℝ}
    {ηH ηG : ιVC → ℝ} (hs : P.HasStrongStationarySigns x μ ηH ηG)
    (h0Neg : ∀ k ∈ P.indexSet0Neg x, P.vanishCon k z < 0)
    (hPos0 : ∀ k ∈ P.indexSetPos0 x, 0 < P.controlCon k z) :
    P.mpvcLagrangian z y μ ηH ηG ≤ P.obj z := by
  have hIneq_nonneg : 0 ≤ ∑ j, μ j * P.ineqCon j z :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs.1 j) (hz.2.1 j)
  have hVC_nonpos : ∑ k, (ηH k * P.controlCon k z + ηG k * P.vanishCon k z) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have hk_univ : k ∈ P.indexSet00 x ∪ P.indexSet0Pos x ∪ P.indexSet0Neg x ∪
        P.indexSetPos0 x ∪ P.indexSetPosPos x := by
      rw [P.indexSet_union_eq_univ_of_isFeasible hx]; exact Set.mem_univ k
    rcases hk_univ with (((hk | hk) | hk) | hk) | hk
    · rw [hs.2.2.2.2.1 k (Or.inl hk.1), zero_mul, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hs.2.2.2.1 k (Or.inl hk)) (hz.2.2.1 k)
    · rw [hs.2.2.2.2.1 k (Or.inl hk.1), zero_mul, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hs.2.2.2.1 k (Or.inr hk)) (hz.2.2.1 k)
    · have hHz : P.controlCon k z = 0 := by
        by_contra hne; linarith [P.vanishCon_nonneg_of_controlCon_pos hz
          (lt_of_le_of_ne (hz.2.2.1 k) (Ne.symm hne)), h0Neg k hk]
      rw [hHz, mul_zero, hs.2.2.2.2.1 k (Or.inl hk.1), zero_mul, add_zero]
    · rw [hs.2.2.1 k hk.1, zero_mul, zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg (hs.2.2.2.2.2 k hk)
        (P.vanishCon_nonneg_of_controlCon_pos hz (hPos0 k hk))
    · rw [hs.2.2.1 k hk.1, hs.2.2.2.2.1 k (Or.inr hk), zero_mul, zero_mul, add_zero]
  simp only [Finset.sum_add_distrib] at hVC_nonpos
  rw [mpvcLagrangian_apply, Finset.sum_eq_zero fun i _ ↦ by rw [hz.1 i, mul_zero]]; linarith

private lemma obj_le_of_isStronglyStationaryOn_convex {E ιEq ιIneq ιVC : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC] (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    {C S : Set E} {x z : E} {y : ιEq → ℝ} {μ : ιIneq → ℝ} {ηH ηG : ιVC → ℝ}
    (hstat : P.IsStronglyStationaryOn C x y μ ηH ηG) (hS_sub : S ⊆ C) (hxS : x ∈ S) (hzS : z ∈ S)
    (hzFeas : P.IsFeasible z) (hLconv : ConvexOn ℝ S (fun w ↦ P.mpvcLagrangian w y μ ηH ηG))
    (hLdiff : DifferentiableAt ℝ (fun w ↦ P.mpvcLagrangian w y μ ηH ηG) x)
    (h0Neg : ∀ k ∈ P.indexSet0Neg x, P.vanishCon k z < 0)
    (hPos0 : ∀ k ∈ P.indexSetPos0 x, 0 < P.controlCon k z) : P.obj x ≤ P.obj z := by
  let L : E → ℝ := fun w ↦ P.mpvcLagrangian w y μ ηH ηG
  have htan : z - x ∈ tangentConeAt ℝ≥0 C x := by
    let c : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
    let u : ℕ → E := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • (z - x)
    refine mem_tangentConeAt_of_seq atTop c u
      (by simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (z - x))
      (Eventually.of_forall fun n ↦ hS_sub (by
        have hcomb : x + ((1 : ℝ) / ((n : ℝ) + 1)) • (z - x) =
            (1 - 1 / ((n : ℝ) + 1)) • x + (1 / ((n : ℝ) + 1)) • z := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hcomb]; exact hLconv.1 hxS hzS (sub_nonneg.2 (div_le_self zero_le_one (by linarith)))
          (by positivity) (by ring)))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        symm; change ((n : ℝ) + 1) • (((1 : ℝ) / ((n : ℝ) + 1)) • (z - x)) = z - x
        rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]))
  have hpol := (mem_polarCone_iff.1 hstat.2.2.2) (z - x) htan
  have hderiv_nonneg : 0 ≤ fderiv ℝ L x (z - x) := by
    have hid : ⟪-∇ L x, z - x⟫_ℝ = -(fderiv ℝ L x (z - x)) := by
      rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]; simp
    rw [hid] at hpol; linarith
  linarith [le_add_fderiv_of_convexOn hLconv hxS hzS hLdiff,
    P.mpvcLagrangian_eq_obj_of_feasible_multipliers hstat.2.1 y hstat.2.2.1,
    mpvcLagrangian_le_obj_of_signs P hstat.2.1 hzFeas y hstat.2.2.1 h0Neg hPos0]

section SufficiencyTheorems
variable {E ιEq ιIneq ιVC : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq] [Fintype ιVC]

/-- **Convex-branch local sufficiency**: if `x` is strongly stationary relative to `C`,
`z ↦ P.mpvcLagrangian z y μ ηH ηG` is convex on `C ∩ U` (`U ∈ 𝓝 x`) and differentiable at `x`,
`controlCon k` is continuous at `x` for `k ∈ indexSetPos0 x`, and `vanishCon k` is continuous at
`x` for `k ∈ indexSet0Neg x`, then `x` is a local minimizer of `P.obj` on `C ∩ P.feasibleSet`. -/
theorem isLocalMinOn_of_isStronglyStationaryOn_convexOn
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {C U : Set E} {x : E}
    {y : ιEq → ℝ} {μ : ιIneq → ℝ} {ηH ηG : ιVC → ℝ}
    (hstat : P.IsStronglyStationaryOn C x y μ ηH ηG) (hU : U ∈ 𝓝 x)
    (hLconv : ConvexOn ℝ (C ∩ U) (fun z ↦ P.mpvcLagrangian z y μ ηH ηG))
    (hLdiff : DifferentiableAt ℝ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x)
    (hHcont : ∀ k ∈ P.indexSetPos0 x, ContinuousAt (P.controlCon k) x)
    (hGcont : ∀ k ∈ P.indexSet0Neg x, ContinuousAt (P.vanishCon k) x) :
    IsLocalMinOn P.obj (C ∩ P.feasibleSet) x := by
  classical
  have hev_neg : ∀ᶠ z in 𝓝 x, ∀ k ∈ P.indexSet0Neg x, P.vanishCon k z < 0 :=
    eventually_all.2 fun k ↦ if hk : k ∈ P.indexSet0Neg x then
      ((hGcont k hk).eventually (Iio_mem_nhds hk.2)).mono fun _ hz _ ↦ hz
    else Eventually.of_forall fun _ hm ↦ absurd hm hk
  have hev_pos : ∀ᶠ z in 𝓝 x, ∀ k ∈ P.indexSetPos0 x, 0 < P.controlCon k z :=
    eventually_all.2 fun k ↦ if hk : k ∈ P.indexSetPos0 x then
      ((hHcont k hk).eventually (Ioi_mem_nhds hk.1)).mono fun _ hz _ ↦ hz
    else Eventually.of_forall fun _ hm ↦ absurd hm hk
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hU, hev_neg, hev_pos] with z hzU hzNeg hzPos hz_feas
  exact obj_le_of_isStronglyStationaryOn_convex P hstat Set.inter_subset_left
    ⟨hstat.1, mem_of_mem_nhds hU⟩ ⟨hz_feas.1, hzU⟩ hz_feas.2 hLconv hLdiff hzNeg hzPos

/-- **Convex-branch global sufficiency**: if `x` is strongly stationary relative to `C`,
`z ↦ P.mpvcLagrangian z y μ ηH ηG` is convex on `C` and differentiable at `x`, and
`P.indexSet0Neg x = ∅`, `P.indexSetPos0 x = ∅`, then `x` is a global minimizer of `P.obj` on
`C ∩ P.feasibleSet`. -/
theorem isMinOn_of_isStronglyStationaryOn_convexOn
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {C : Set E} {x : E} {y : ιEq → ℝ}
    {μ : ιIneq → ℝ} {ηH ηG : ιVC → ℝ} (hstat : P.IsStronglyStationaryOn C x y μ ηH ηG)
    (hLconv : ConvexOn ℝ C (fun z ↦ P.mpvcLagrangian z y μ ηH ηG))
    (hLdiff : DifferentiableAt ℝ (fun z ↦ P.mpvcLagrangian z y μ ηH ηG) x)
    (h0Neg : P.indexSet0Neg x = ∅) (hPos0 : P.indexSetPos0 x = ∅) :
    IsMinOn P.obj (C ∩ P.feasibleSet) x := fun z hz_feas ↦
  obj_le_of_isStronglyStationaryOn_convex P hstat Subset.rfl hstat.1 hz_feas.1 hz_feas.2
    hLconv hLdiff (fun k hk ↦ by simp [h0Neg] at hk) (fun k hk ↦ by simp [hPos0] at hk)
end SufficiencyTheorems
end ConvexBranchSufficiency
end VanishingConstraintProgram
/-! ### 3. Planar Bi-Active Strong Stationarity and Non-Minimizer Witnesses -/
section Witnesses
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![(1 : ℝ), 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![(0 : ℝ), 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma hasFDerivAt_coord (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ y i) (proj2 i) x := (proj2 i).hasFDerivAt

private lemma hasFDerivAt_sq_coord1 (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2) ((2 * x 1) • proj2 1) x := by
  simpa [pow_one, mul_comm] using (hasFDerivAt_coord 1 x).pow 2

private lemma inner_r2 (u v : R2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma mem_tangentConeAt_of_ray {S : Set R2} {x v : R2}
    (hray : ∀ t : ℝ, 0 < t → x + t • v ∈ S) : v ∈ tangentConeAt ℝ≥0 S x := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
  let u : ℕ → R2 := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • v
  refine mem_tangentConeAt_of_seq atTop c u
    (by simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v)
    (Eventually.of_forall fun n ↦ hray _ (by positivity))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
      symm; change ((n : ℝ) + 1) • (((1 : ℝ) / ((n : ℝ) + 1)) • v) = v
      rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]))

private noncomputable def witnessMPVC (s : ℝ) :
    VanishingConstraintProgram R2 (Fin 0) (Fin 0) (Fin 1) :=
  ⟨fun z ↦ s * z 0 + (z 1) ^ 2, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
    fun _ z ↦ z 0, fun _ z ↦ z 1⟩

private lemma witnessMPVC_isFeasible_iff (s : ℝ) (z : R2) :
    (witnessMPVC s).IsFeasible z ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 * z 0 := by
  simp [witnessMPVC, VanishingConstraintProgram.isFeasible_iff]

private lemma witnessMPVC_fderiv_eval {s : ℝ} {x : R2} (v : R2) {y μ : Fin 0 → ℝ}
    {ηH ηG : Fin 1 → ℝ} (hgrad : ∇ (fun z ↦ (witnessMPVC s).mpvcLagrangian z y μ ηH ηG) x = 0) :
    s * proj2 0 v + (2 * x 1) * proj2 1 v + ηH 0 * proj2 0 v + ηG 0 * proj2 1 v = 0 := by
  have hL := ((witnessMPVC s).hasFDerivAt_mpvcLagrangian (y := y) (μ := μ) (ηH := ηH) (ηG := ηG)
    (g' := Fin.elim0) (h' := Fin.elim0)
    (((hasFDerivAt_coord 0 x).const_mul s).fun_add (hasFDerivAt_sq_coord1 x))
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) (fun _ ↦ hasFDerivAt_coord 0 x)
    (fun _ ↦ hasFDerivAt_coord 1 x)).fderiv
  have hdual : fderiv ℝ (fun z ↦ (witnessMPVC s).mpvcLagrangian z y μ ηH ηG) x = 0 := by
    have h0 : InnerProductSpace.toDual ℝ R2 (∇ (fun z ↦
        (witnessMPVC s).mpvcLagrangian z y μ ηH ηG) x) = 0 := by rw [hgrad, map_zero]
    ext p; simpa [gradient] using congr_arg (fun L : StrongDual ℝ R2 ↦ L p) h0
  rw [hdual] at hL
  simpa [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_one, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, add_zero, sub_zero] using (congr_arg (fun L : StrongDual ℝ R2 ↦ L v) hL).symm

private lemma norm_basis_r2 (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) :
    ‖WithLp.toLp 2 b‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, hb]

/-- **Planar bi-active global minimizer with GCQ and strong stationarity**:
`min { y 0 + (y 1)^2 | y 0 ≥ 0, y 1 * y 0 ≥ 0 }` at `x = (0, 0)` is feasible and bi-active,
attains its global minimum, violates `HasMFCQ` and `HasLICQ` on `toNonlinearProgram`, satisfies
`HasGCQ`, and is strongly stationary with `ηH = -1 ≤ 0`, `ηG = 0`. -/
theorem exists_biactive_globalMin_isStronglyStationary_fin2 :
    ∃ (P : VanishingConstraintProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 0) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (y μ : Fin 0 → ℝ) (ηH ηG : Fin 1 → ℝ),
      P.IsFeasible x ∧ (0 : Fin 1) ∈ P.indexSet00 x ∧ IsMinOn P.obj P.feasibleSet x ∧
        ¬ P.toNonlinearProgram.HasMFCQ x ∧ ¬ P.toNonlinearProgram.HasLICQ x ∧
        NonlinearProgram.HasGCQ P.toNonlinearProgram x ∧ P.IsStronglyStationary x y μ ηH ηG := by
  let P := witnessMPVC 1
  have hfeas : P.IsFeasible 0 := (witnessMPVC_isFeasible_iff 1 0).2 ⟨le_rfl, by simp⟩
  have h00 : (0 : Fin 1) ∈ P.indexSet00 0 := by simp [P, witnessMPVC]
  have hmin : IsMinOn P.obj P.feasibleSet 0 := fun z hz ↦ by
    change 1 * (0 : R2) 0 + ((0 : R2) 1) ^ 2 ≤ 1 * z 0 + (z 1) ^ 2
    simp only [PiLp.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, one_mul]; exact add_nonneg (hz.2.2.1 0) (sq_nonneg _)
  have hH_diff : ∀ k : Fin 1, DifferentiableAt ℝ (P.controlCon k) 0 :=
    fun _ ↦ (proj2 0).differentiableAt
  have hG_diff : ∀ k : Fin 1, DifferentiableAt ℝ (P.vanishCon k) 0 :=
    fun _ ↦ (proj2 1).differentiableAt
  have htan : ∀ v : R2, 0 ≤ v 0 → v 0 * v 1 = 0 →
      v ∈ tangentConeAt ℝ≥0 P.toNonlinearProgram.feasibleSet 0 := fun v hv0 hprod ↦ by
    rw [P.toNonlinearProgram_feasibleSet]
    exact mem_tangentConeAt_of_ray fun t ht ↦ (witnessMPVC_isFeasible_iff 1 _).2
      ⟨by rw [zero_add]; exact mul_nonneg ht.le hv0,
       by rw [zero_add]; change (t • v) 1 * (t • v) 0 ≥ 0; simp only [PiLp.smul_apply, smul_eq_mul]
          nlinarith [mul_nonneg ht.le ht.le]⟩
  have hgcq : NonlinearProgram.HasGCQ P.toNonlinearProgram 0 := by
    have hfeas_nlp := P.toNonlinearProgram_isFeasible_iff.2 hfeas
    rw [NonlinearProgram.hasGCQ_iff]
    refine ⟨hfeas_nlp, Set.Subset.antisymm ?_ (polarCone_antitone
      (P.toNonlinearProgram.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone hfeas_nlp
        (fun i ↦ Fin.elim0 i) fun s ↦ by
          rcases s with j | k | k
          · exact Fin.elim0 j
          · exact hH_diff k
          · exact (hG_diff k).mul (hH_diff k)))⟩
    intro v hv; rw [mem_polarCone_iff] at hv ⊢
    have hv0 : v 0 ≤ 0 := by simpa [inner_r2, e0] using hv e0 (htan e0 (by simp) (by simp))
    have hv1 : v 1 = 0 := le_antisymm
      (by simpa [inner_r2, e1] using hv e1 (htan e1 (by simp) (by simp)))
      (by simpa [inner_r2, e1] using hv (-e1) (htan (-e1) (by simp) (by simp)))
    intro d hd
    rw [P.toNonlinearProgram_linearizedFeasibleCone_eq_mpvcLinearizedCone hfeas hH_diff hG_diff,
      P.mem_mpvcLinearizedCone_iff] at hd
    have hd0 : 0 ≤ d 0 := by
      have h := hd.2.2.1 0 (Or.inl h00)
      have hderiv : fderiv ℝ (P.controlCon 0) 0 = proj2 0 := (proj2 0).hasFDerivAt.fderiv
      rwa [hderiv] at h
    simp only [inner_r2, hv1, zero_mul, add_zero]; exact mul_nonpos_of_nonpos_of_nonneg hv0 hd0
  have hstat : P.IsStronglyStationary 0 Fin.elim0 Fin.elim0 (fun _ ↦ -1) (fun _ ↦ 0) := by
    rw [P.isStronglyStationary_iff]
    refine ⟨hfeas, ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun _ hk ↦ absurd h00.1 (ne_of_gt hk), fun _ _ ↦ by norm_num,
      fun _ _ ↦ rfl, fun _ hk ↦ absurd h00.1 (ne_of_gt hk.1)⟩, ?_⟩
    apply (InnerProductSpace.toDual ℝ R2).injective
    rw [map_zero, VanishingConstraintProgram.toDual_gradient_eq_fderiv,
      (P.hasFDerivAt_mpvcLagrangian (y := Fin.elim0) (μ := Fin.elim0) (ηH := fun _ ↦ -1)
        (ηG := fun _ ↦ 0) (g' := Fin.elim0) (h' := Fin.elim0)
        (((hasFDerivAt_coord 0 0).const_mul 1).fun_add (hasFDerivAt_sq_coord1 0))
        (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) (fun _ ↦ hasFDerivAt_coord 0 0)
        (fun _ ↦ hasFDerivAt_coord 1 0)).fderiv]
    ext v; simp
  exact ⟨P, 0, Fin.elim0, Fin.elim0, fun _ ↦ -1, fun _ ↦ 0, hfeas, h00, hmin,
    P.not_hasMFCQ_toNonlinearProgram_of_mem_indexSet00 h00 (hH_diff 0) (hG_diff 0),
    P.not_hasLICQ_toNonlinearProgram_of_mem_indexSet00 h00 (hH_diff 0) (hG_diff 0), hgcq, hstat⟩

/-- **Bi-active feasible non-minimizer failing strong stationarity**:
for `min { -(y 0) + (y 1)^2 | y 0 ≥ 0, y 1 * y 0 ≥ 0 }`, `x = (0, 0)` is feasible with
`0 ∈ P.indexSet00 0`, admits no strong-stationary multipliers (forcing `ηH 0 = 1 > 0`), and is not
a local minimizer along `(t, 0)` (`t > 0`). -/
theorem exists_biactive_feasible_not_isStronglyStationary_fin2 :
    ∃ (P : VanishingConstraintProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 0) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)), P.IsFeasible x ∧ (0 : Fin 1) ∈ P.indexSet00 x ∧
        (¬ ∃ y μ ηH ηG, P.IsStronglyStationary x y μ ηH ηG) ∧
        ¬ IsLocalMinOn P.obj P.feasibleSet x := by
  let P := witnessMPVC (-1)
  have hfeas : P.IsFeasible 0 := (witnessMPVC_isFeasible_iff (-1) 0).2 ⟨le_rfl, by simp⟩
  have h00 : (0 : Fin 1) ∈ P.indexSet00 0 := by simp [P, witnessMPVC]
  refine ⟨P, 0, hfeas, h00, ?_, ?_⟩
  · rintro ⟨_, _, ηH, ηG, _, hs, hgrad⟩
    have hev := witnessMPVC_fderiv_eval (s := -1) (x := 0) e0 hgrad
    rw [show proj2 0 e0 = 1 by simp [e0], show proj2 1 e0 = 0 by simp [e0],
      show (0 : R2) 1 = 0 from rfl] at hev
    linarith [hs.2.2.2.1 0 (Or.inl h00)]
  · intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨r, hr, hball⟩ := hmin; let z : R2 := (r / 2) • e0
    have he0 : ‖e0‖ = 1 := norm_basis_r2 ![(1 : ℝ), 0] (by norm_num)
    have hle := hball (by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), he0, mul_one]
      exact half_lt_self hr) ((witnessMPVC_isFeasible_iff (-1) z).2
        ⟨by simp [z, e0, (half_pos hr).le], by simp [z, e0]⟩)
    rw [show P.obj 0 = 0 by simp [P, witnessMPVC],
      show P.obj z = -(r / 2) by change -1 * z 0 + (z 1) ^ 2 = -(r / 2); simp [z, e0]] at hle
    linarith [half_pos hr]

/-- **Active-control positive-vanishing feasible non-minimizer failing strong stationarity**:
for `min { y 0 + (y 1)^2 | y 0 ≥ 0, y 1 * y 0 ≥ 0 }`, `x = (0, 1)` is feasible with
`0 ∈ P.indexSet0Pos x`, admits no strong-stationary multipliers (forcing `ηG 0 = -2 ≠ 0`),
and is not a local minimizer along `(0, 1 - t)` (`t > 0`). -/
theorem exists_indexSet0Pos_feasible_not_isStronglyStationary_fin2 :
    ∃ (P : VanishingConstraintProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 0) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)), P.IsFeasible x ∧ (0 : Fin 1) ∈ P.indexSet0Pos x ∧
        (¬ ∃ y μ ηH ηG, P.IsStronglyStationary x y μ ηH ηG) ∧
        ¬ IsLocalMinOn P.obj P.feasibleSet x := by
  let P := witnessMPVC 1; let x : R2 := e1
  have hfeas : P.IsFeasible x := (witnessMPVC_isFeasible_iff 1 x).2 ⟨by simp [x], by simp [x]⟩
  have h0pos : (0 : Fin 1) ∈ P.indexSet0Pos x := by simp [P, witnessMPVC, x, e1]
  refine ⟨P, x, hfeas, h0pos, ?_, ?_⟩
  · rintro ⟨_, _, ηH, ηG, _, hs, hgrad⟩
    have hev := witnessMPVC_fderiv_eval (s := 1) (x := x) e1 hgrad
    rw [show proj2 0 e1 = 0 by simp [e1], show proj2 1 e1 = 1 by simp [e1],
      show x 1 = 1 by simp [x]] at hev
    linarith [hs.2.2.2.2.1 0 (Or.inl h0pos.1)]
  · intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨r, hr, hball⟩ := hmin; let t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let z : R2 := (1 - t) • e1
    have hdist : dist z x = t := by
      have hsub : z - x = (-t) • e1 := by
        dsimp only [z, x]; rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (neg_neg_of_pos ht_pos),
        neg_neg, norm_basis_r2 ![(0 : ℝ), 1] (by norm_num), mul_one]
    have hle := hball (by rw [hdist]; exact (min_le_left _ _).trans_lt (half_lt_self hr))
      ((witnessMPVC_isFeasible_iff 1 z).2 ⟨by simp [z, e1], by simp [z, e1]⟩)
    rw [show P.obj x = 1 by change 1 * x 0 + (x 1) ^ 2 = 1; simp [x],
      show P.obj z = (1 - t) ^ 2 by change 1 * z 0 + (z 1) ^ 2 = (1 - t) ^ 2; simp [z, e1]] at hle
    nlinarith
end Witnesses
end PaperLib.Optimization
