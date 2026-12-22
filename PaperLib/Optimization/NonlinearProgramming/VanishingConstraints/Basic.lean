module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Guignard Constraint Qualification and Mathematical Programs with Vanishing Constraints

Foundational theory for the Guignard constraint qualification (`NonlinearProgram.HasGCQ`) on
inner product spaces and mathematical programs with vanishing constraints
(`VanishingConstraintProgram`), following Guignard (1969) and Achtziger–Kanzow (2008):

1. **Guignard constraint qualification (`NonlinearProgram.HasGCQ`)**: definition via polar
   equality `(tangentConeAt ℝ≥0 P.feasibleSet x)° = (P.linearizedFeasibleCone x)°`,
   implication hierarchy `HasLICQ` → `HasMFCQ` → Abadie CQ → `HasGCQ`, and Guignard KKT
   first-order necessity via Fréchet normal cone inclusion, contingent polarity, and Farkas's
   lemma on `StrongDual`.
2. **Programs with vanishing constraints (`VanishingConstraintProgram`)**: feasibility,
   standard nonlinear programming reformulation `toNonlinearProgram`, and the seven active
   index sets `indexSet00`, `indexSet0Pos`, `indexSet0Neg`, `indexSet0`, `indexSetPos0`,
   `indexSetPosPos`, `indexSetPos` forming a pairwise-disjoint five-way partition at feasible
   points.
3. **Bi-active degeneracy, MPEC slack equivalence, and MPVC linearized cone**: vanishing of
   `fderiv (vanishCon k * controlCon k)` on `indexSet00` (forcing failure of `HasMFCQ` and
   `HasLICQ` for `toNonlinearProgram`), Achtziger–Kanzow complementarity slack reformulation,
   exact equality `P.toNonlinearProgram.linearizedFeasibleCone x = P.mpvcLinearizedCone x`,
   and Bouligand tangent cone inclusion
   `tangentConeAt ℝ≥0 P.feasibleSet x ⊆ P.mpvcLinearizedCone x`.
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: strict separation of `HasGCQ` from
   `HasMFCQ` and Abadie CQ (`exists_hasGCQ_not_hasMFCQ_fin2`), and a bi-active MPVC global
   minimizer failing `HasMFCQ`/`HasLICQ` yet satisfying `HasGCQ`
   (`exists_biactive_mpvc_not_hasMFCQ_hasGCQ_fin2`).

## Main declarations

- `PaperLib.Optimization.NonlinearProgram.HasGCQ`,
  `PaperLib.Optimization.NonlinearProgram.hasGCQ_def`,
  `PaperLib.Optimization.NonlinearProgram.hasGCQ_iff`,
  `PaperLib.Optimization.NonlinearProgram.HasGCQ.feasible`,
  `PaperLib.Optimization.NonlinearProgram.HasGCQ.polarCone_eq`,
  `PaperLib.Optimization.NonlinearProgram.hasGCQ_of_tangentCone_eq`,
  `PaperLib.Optimization.NonlinearProgram.HasMFCQ.hasGCQ`,
  `PaperLib.Optimization.NonlinearProgram.HasLICQ.hasGCQ`,
  `PaperLib.Optimization.NonlinearProgram.fderiv_obj_nonneg_of_isLocalMinOn_hasGCQ`,
  `PaperLib.Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_hasGCQ`.
- `PaperLib.Optimization.VanishingConstraintProgram`,
  `PaperLib.Optimization.VanishingConstraintProgram.IsFeasible`,
  `PaperLib.Optimization.VanishingConstraintProgram.isFeasible_def`,
  `PaperLib.Optimization.VanishingConstraintProgram.isFeasible_iff`,
  `PaperLib.Optimization.VanishingConstraintProgram.feasibleSet`,
  `PaperLib.Optimization.VanishingConstraintProgram.feasibleSet_def`,
  `PaperLib.Optimization.VanishingConstraintProgram.mem_feasibleSet_iff`,
  `PaperLib.Optimization.VanishingConstraintProgram.toNonlinearProgram`,
  `PaperLib.Optimization.VanishingConstraintProgram.toNonlinearProgram_isFeasible_iff`,
  `PaperLib.Optimization.VanishingConstraintProgram.toNonlinearProgram_feasibleSet`.
- `PaperLib.Optimization.VanishingConstraintProgram.indexSet00`,
  `PaperLib.Optimization.VanishingConstraintProgram.indexSet0Pos`,
  `PaperLib.Optimization.VanishingConstraintProgram.indexSet0Neg`,
  `PaperLib.Optimization.VanishingConstraintProgram.indexSet0`,
  `PaperLib.Optimization.VanishingConstraintProgram.indexSetPos0`,
  `PaperLib.Optimization.VanishingConstraintProgram.indexSetPosPos`,
  `PaperLib.Optimization.VanishingConstraintProgram.indexSetPos`,
  `PaperLib.Optimization.VanishingConstraintProgram.vanishCon_nonneg_of_controlCon_pos`,
  `PaperLib.Optimization.VanishingConstraintProgram.mem_indexSetPos_iff_of_isFeasible`,
  `PaperLib.Optimization.VanishingConstraintProgram.indexSet_union_eq_univ_of_isFeasible`.
- Under `PaperLib.Optimization.VanishingConstraintProgram`:
  `fderiv_vanishMulControl_eq_zero_of_mem_indexSet00`,
  `not_hasMFCQ_toNonlinearProgram_of_mem_indexSet00`,
  `not_hasLICQ_toNonlinearProgram_of_mem_indexSet00`,
  `isFeasible_iff_exists_mpecSlack`, `mpvcLinearizedCone`,
  `toNonlinearProgram_linearizedFeasibleCone_eq_mpvcLinearizedCone`,
  `tangentConeAt_feasibleSet_subset_mpvcLinearizedCone`.
- `PaperLib.Optimization.nonneg_and_mul_nonneg_iff_exists_compl_slack`,
  `PaperLib.Optimization.exists_hasGCQ_not_hasMFCQ_fin2`,
  `PaperLib.Optimization.exists_biactive_mpvc_not_hasMFCQ_hasGCQ_fin2`.

## References

* Christoph Hansknecht, Julian Niederer, Andreas Potschka, *A Flow-based Method for Problems
  with Vanishing Constraints*, arXiv:2602.23830 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Guignard Constraint Qualification and First-Order KKT Necessity -/

namespace NonlinearProgram

section GuignardCQ

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Guignard Constraint Qualification (GCQ)** at `x : E`: `x` is feasible for `P` and the
polar cones of the Bouligand tangent cone and the linearized feasible cone coincide. -/
@[expose] def HasGCQ (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  P.IsFeasible x ∧
    polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
      polarCone (P.linearizedFeasibleCone x)

/-- Definitional unfolding of `NonlinearProgram.HasGCQ`. -/
theorem hasGCQ_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    HasGCQ P x = (P.IsFeasible x ∧
      polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
        polarCone (P.linearizedFeasibleCone x)) := rfl

/-- Logical characterization of `NonlinearProgram.HasGCQ`. -/
@[simp, grind =]
theorem hasGCQ_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    HasGCQ P x ↔ P.IsFeasible x ∧
      polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
        polarCone (P.linearizedFeasibleCone x) := Iff.rfl

/-- Any point satisfying Guignard CQ is feasible. -/
theorem HasGCQ.feasible {P : NonlinearProgram E ιEq ιIneq} {x : E} (h : HasGCQ P x) :
    P.IsFeasible x := h.1

/-- Polar-cone equality at a point satisfying Guignard CQ. -/
theorem HasGCQ.polarCone_eq {P : NonlinearProgram E ιEq ιIneq} {x : E} (h : HasGCQ P x) :
    polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
      polarCone (P.linearizedFeasibleCone x) := h.2

/-- **Abadie CQ implies GCQ**: tangent-cone equality at a feasible point yields `HasGCQ`. -/
theorem hasGCQ_of_tangentCone_eq (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x)
    (htan : tangentConeAt ℝ≥0 P.feasibleSet x = P.linearizedFeasibleCone x) :
    HasGCQ P x :=
  ⟨hx, by rw [htan]⟩

end GuignardCQ

section GuignardHierarchyAndNecessity
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **MFCQ implies GCQ** on a complete real inner product space with finitely many constraints,
strictly Fréchet differentiable equality constraints, and differentiable inequalities. -/
theorem HasMFCQ.hasGCQ [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hmfcq : P.HasMFCQ x) (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) : HasGCQ P x :=
  hasGCQ_of_tangentCone_eq P hx
    (P.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ hx hEq hIneq hmfcq)

/-- **LICQ implies GCQ** on a complete real inner product space with finitely many constraints,
strictly Fréchet differentiable equality constraints, and differentiable inequalities. -/
theorem HasLICQ.hasGCQ [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hlicq : P.HasLICQ x) (hx : P.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) : HasGCQ P x :=
  HasMFCQ.hasGCQ hlicq.hasMFCQ hx hEq hIneq

/-- First-order necessary condition on `P.linearizedFeasibleCone x` under Guignard CQ: at a
local minimizer `x` satisfying `HasGCQ P x` with differentiable objective, `0 ≤ fderiv ℝ P.obj x v`
for every `v ∈ P.linearizedFeasibleCone x`. -/
theorem fderiv_obj_nonneg_of_isLocalMinOn_hasGCQ (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hgcq : HasGCQ P x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x) {v : E} (hv : v ∈ P.linearizedFeasibleCone x) :
    0 ≤ fderiv ℝ P.obj x v := by
  have hnorm : -(fderiv ℝ P.obj x) ∈ VariationalAnalysis.frechetNormalCone P.feasibleSet x :=
    VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hgcq.feasible hmin hObj.hasFDerivAt
  have hpol_tan : -(∇ P.obj x) ∈ polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) := by
    rw [mem_polarCone_iff]
    intro w hw
    have hw_le : (-(fderiv ℝ P.obj x)) w ≤ 0 :=
      VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hnorm hw
    have hid : ⟪-(∇ P.obj x), w⟫_ℝ = (-(fderiv ℝ P.obj x)) w := by
      rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
      simp
    rwa [hid]
  have hpol_lin : -(∇ P.obj x) ∈ polarCone (P.linearizedFeasibleCone x) := by
    rwa [← hgcq.polarCone_eq]
  have hv_le : ⟪-(∇ P.obj x), v⟫_ℝ ≤ 0 := (mem_polarCone_iff.1 hpol_lin) v hv
  have hid_v : ⟪-(∇ P.obj x), v⟫_ℝ = -(fderiv ℝ P.obj x v) := by
    rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    simp
  rw [hid_v] at hv_le
  linarith

/-- **Guignard KKT First-Order Necessity Theorem**: on a complete real inner product space with
finitely many constraints, a local minimizer `x` satisfying `HasGCQ P x` with differentiable
objective admits KKT multipliers `(μ, lam)`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_hasGCQ [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hgcq : HasGCQ P x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  obtain ⟨lamA, hlamA_nn, μ, hsum⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun j : A ↦ -(fderiv ℝ (P.ineqCon j.val) x).toLinearMap)
      (fun i : ιEq ↦ -(fderiv ℝ (P.eqCon i) x).toLinearMap)
      (-(fderiv ℝ P.obj x).toLinearMap)).1 fun d hI hE ↦
      neg_nonpos.2 <| fderiv_obj_nonneg_of_isLocalMinOn_hasGCQ P hgcq hmin hObj
        ((P.mem_linearizedFeasibleCone_iff).2
          ⟨fun i ↦ neg_eq_zero.1 (hE i), fun j hj ↦ neg_nonpos.1 (hI ⟨j, hj⟩)⟩)
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then lamA ⟨j, h⟩ else 0
  have hsum_lam : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : A, lamA j • fderiv ℝ (P.ineqCon j.val) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0),
        lam j • fderiv ℝ (P.ineqCon j) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2]
    rw [hinact, add_zero]
    refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.1 hj).2⟩ : A))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.property⟩, rfl⟩)
      (fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2])
  have hsplit : (∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x) +
      (∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x) = fderiv ℝ P.obj x := by
    rw [hsum_lam]
    ext v
    have hv := congr_arg (fun L : Module.Dual ℝ E ↦ L v) hsum
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul, mul_neg, Finset.sum_neg_distrib] at hv
    simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  refine ⟨μ, lam, ?_⟩
  rw [P.isKKTPoint_iff]
  refine ⟨hgcq.feasible, fun j ↦ ?_, fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h],
    by rw [sub_sub, hsplit, sub_self]⟩
  dsimp only [lam]; split_ifs with h
  · exact hlamA_nn ⟨j, h⟩
  · exact le_rfl

end GuignardHierarchyAndNecessity

end NonlinearProgram

/-! ### 2. Mathematical Programs with Vanishing Constraints and Active Index Partitions -/

/-- A mathematical program with vanishing constraints (MPVC) over `E`: minimize `obj x`
subject to `eqCon i x = 0` (`i : ιEq`), `0 ≤ ineqCon j x` (`j : ιIneq`), `0 ≤ controlCon k x`
(`k : ιVC`), and `0 ≤ vanishCon k x * controlCon k x` (`k : ιVC`). -/
@[ext]
structure VanishingConstraintProgram (E ιEq ιIneq ιVC : Type*) where
  /-- Objective function to be minimized. -/
  obj : E → ℝ
  /-- Equality constraint functions (`eqCon i x = 0`). -/
  eqCon : ιEq → E → ℝ
  /-- Standard inequality constraint functions (`0 ≤ ineqCon j x`). -/
  ineqCon : ιIneq → E → ℝ
  /-- Control constraint functions (`0 ≤ controlCon k x`). -/
  controlCon : ιVC → E → ℝ
  /-- Vanishing constraint functions (`0 ≤ vanishCon k x * controlCon k x`). -/
  vanishCon : ιVC → E → ℝ

namespace VanishingConstraintProgram

section FeasibilityAndNLP
variable {E ιEq ιIneq ιVC : Type*}

/-- Feasibility predicate for a `VanishingConstraintProgram`: all equalities vanish, all standard
inequalities and control constraints are nonnegative, and each product
`vanishCon k x * controlCon k x` is nonnegative. -/
@[expose] def IsFeasible (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Prop :=
  (∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) ∧
    (∀ k, 0 ≤ P.controlCon k x) ∧ (∀ k, 0 ≤ P.vanishCon k x * P.controlCon k x)

/-- Definitional unfolding of `VanishingConstraintProgram.IsFeasible`. -/
theorem isFeasible_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.IsFeasible x = ((∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) ∧
      (∀ k, 0 ≤ P.controlCon k x) ∧ (∀ k, 0 ≤ P.vanishCon k x * P.controlCon k x)) := rfl

/-- Logical characterization of `VanishingConstraintProgram.IsFeasible`. -/
@[grind =]
theorem isFeasible_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.IsFeasible x ↔ (∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) ∧
      (∀ k, 0 ≤ P.controlCon k x) ∧ (∀ k, 0 ≤ P.vanishCon k x * P.controlCon k x) := Iff.rfl

/-- The feasible set `{x | P.IsFeasible x}` of an MPVC `P`. -/
@[expose] def feasibleSet (P : VanishingConstraintProgram E ιEq ιIneq ιVC) : Set E :=
  {x | P.IsFeasible x}

/-- Definitional unfolding of `VanishingConstraintProgram.feasibleSet`. -/
theorem feasibleSet_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

/-- Membership characterization for `VanishingConstraintProgram.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Standard nonlinear programming reformulation of an MPVC, treating `ineqCon`, `controlCon`,
and `vanishCon * controlCon` as inequality constraints indexed by `ιIneq ⊕ ιVC ⊕ ιVC`. -/
@[expose] def toNonlinearProgram (P : VanishingConstraintProgram E ιEq ιIneq ιVC) :
    NonlinearProgram E ιEq (ιIneq ⊕ ιVC ⊕ ιVC) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon := Sum.elim P.ineqCon
    (Sum.elim P.controlCon (fun k x ↦ P.vanishCon k x * P.controlCon k x))

/-- Definitional unfolding of `VanishingConstraintProgram.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) :
    P.toNonlinearProgram =
      { obj := P.obj
        eqCon := P.eqCon
        ineqCon := Sum.elim P.ineqCon
          (Sum.elim P.controlCon (fun k x ↦ P.vanishCon k x * P.controlCon k x)) } := rfl

@[simp, grind =]
theorem toNonlinearProgram_obj (P : VanishingConstraintProgram E ιEq ιIneq ιVC) :
    P.toNonlinearProgram.obj = P.obj := rfl

@[simp, grind =]
theorem toNonlinearProgram_eqCon (P : VanishingConstraintProgram E ιEq ιIneq ιVC) :
    P.toNonlinearProgram.eqCon = P.eqCon := rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inl (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    (j : ιIneq) : P.toNonlinearProgram.ineqCon (Sum.inl j) = P.ineqCon j := rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inr_inl (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    (k : ιVC) : P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl k)) = P.controlCon k := rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inr_inr (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    (k : ιVC) :
    P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr k)) =
      (fun x ↦ P.vanishCon k x * P.controlCon k x) := rfl

/-- Feasibility of `P.toNonlinearProgram` coincides with feasibility of `P`. -/
@[simp high]
theorem toNonlinearProgram_isFeasible_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC)
    {x : E} : P.toNonlinearProgram.IsFeasible x ↔ P.IsFeasible x := by
  rw [NonlinearProgram.isFeasible_iff, isFeasible_iff]
  simp [Sum.forall]

/-- The feasible set of `P.toNonlinearProgram` equals `P.feasibleSet`. -/
@[simp]
theorem toNonlinearProgram_feasibleSet (P : VanishingConstraintProgram E ιEq ιIneq ιVC) :
    P.toNonlinearProgram.feasibleSet = P.feasibleSet := by
  ext x
  rw [NonlinearProgram.mem_feasibleSet_iff, mem_feasibleSet_iff, toNonlinearProgram_isFeasible_iff]

end FeasibilityAndNLP

section ActiveIndexSets
variable {E ιEq ιIneq ιVC : Type*}

/-- Bi-active vanishing constraint indices `{k | P.controlCon k x = 0 ∧ P.vanishCon k x = 0}`. -/
@[expose] def indexSet00 (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set ιVC :=
  {k | P.controlCon k x = 0 ∧ P.vanishCon k x = 0}

/-- Definitional unfolding of `VanishingConstraintProgram.indexSet00`. -/
theorem indexSet00_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSet00 x = {k | P.controlCon k x = 0 ∧ P.vanishCon k x = 0} := rfl

@[simp, grind =]
theorem mem_indexSet00_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSet00 x ↔ P.controlCon k x = 0 ∧ P.vanishCon k x = 0 := Iff.rfl

/-- Active-control, positive-vanishing indices `{k | controlCon k x = 0 ∧ 0 < vanishCon k x}`. -/
@[expose] def indexSet0Pos (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set ιVC :=
  {k | P.controlCon k x = 0 ∧ 0 < P.vanishCon k x}

/-- Definitional unfolding of `VanishingConstraintProgram.indexSet0Pos`. -/
theorem indexSet0Pos_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSet0Pos x = {k | P.controlCon k x = 0 ∧ 0 < P.vanishCon k x} := rfl

@[simp, grind =]
theorem mem_indexSet0Pos_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSet0Pos x ↔ P.controlCon k x = 0 ∧ 0 < P.vanishCon k x := Iff.rfl

/-- Active-control, negative-vanishing indices `{k | controlCon k x = 0 ∧ vanishCon k x < 0}`. -/
@[expose] def indexSet0Neg (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set ιVC :=
  {k | P.controlCon k x = 0 ∧ P.vanishCon k x < 0}

/-- Definitional unfolding of `VanishingConstraintProgram.indexSet0Neg`. -/
theorem indexSet0Neg_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSet0Neg x = {k | P.controlCon k x = 0 ∧ P.vanishCon k x < 0} := rfl

@[simp, grind =]
theorem mem_indexSet0Neg_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSet0Neg x ↔ P.controlCon k x = 0 ∧ P.vanishCon k x < 0 := Iff.rfl

/-- Zero-control indices `{k | P.controlCon k x = 0}`. -/
@[expose] def indexSet0 (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set ιVC :=
  {k | P.controlCon k x = 0}

/-- Definitional unfolding of `VanishingConstraintProgram.indexSet0`. -/
theorem indexSet0_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSet0 x = {k | P.controlCon k x = 0} := rfl

@[simp, grind =]
theorem mem_indexSet0_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSet0 x ↔ P.controlCon k x = 0 := Iff.rfl

/-- Positive-control, zero-vanishing indices `{k | 0 < P.controlCon k x ∧ P.vanishCon k x = 0}`. -/
@[expose] def indexSetPos0 (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set ιVC :=
  {k | 0 < P.controlCon k x ∧ P.vanishCon k x = 0}

/-- Definitional unfolding of `VanishingConstraintProgram.indexSetPos0`. -/
theorem indexSetPos0_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSetPos0 x = {k | 0 < P.controlCon k x ∧ P.vanishCon k x = 0} := rfl

@[simp, grind =]
theorem mem_indexSetPos0_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSetPos0 x ↔ 0 < P.controlCon k x ∧ P.vanishCon k x = 0 := Iff.rfl

/-- Strictly interior vanishing-constraint indices
`{k | 0 < P.controlCon k x ∧ 0 < P.vanishCon k x}`. -/
@[expose] def indexSetPosPos (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set ιVC :=
  {k | 0 < P.controlCon k x ∧ 0 < P.vanishCon k x}

/-- Definitional unfolding of `VanishingConstraintProgram.indexSetPosPos`. -/
theorem indexSetPosPos_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSetPosPos x = {k | 0 < P.controlCon k x ∧ 0 < P.vanishCon k x} := rfl

@[simp, grind =]
theorem mem_indexSetPosPos_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSetPosPos x ↔ 0 < P.controlCon k x ∧ 0 < P.vanishCon k x := Iff.rfl

/-- Positive-control indices `{k | 0 < P.controlCon k x}`. -/
@[expose] def indexSetPos (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set ιVC :=
  {k | 0 < P.controlCon k x}

/-- Definitional unfolding of `VanishingConstraintProgram.indexSetPos`. -/
theorem indexSetPos_def (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSetPos x = {k | 0 < P.controlCon k x} := rfl

@[simp, grind =]
theorem mem_indexSetPos_iff (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSetPos x ↔ 0 < P.controlCon k x := Iff.rfl

/-- Trichotomy decomposition of `P.indexSet0 x`. -/
theorem mem_indexSet0_iff_or (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC} :
    k ∈ P.indexSet0 x ↔
      k ∈ P.indexSet00 x ∨ k ∈ P.indexSet0Pos x ∨ k ∈ P.indexSet0Neg x := by
  simp only [mem_indexSet0_iff, mem_indexSet00_iff, mem_indexSet0Pos_iff, mem_indexSet0Neg_iff]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rcases h with h0 | h0 | h0 <;> exact h0.1⟩
  rcases lt_trichotomy (P.vanishCon k x) 0 with hneg | hzero | hpos
  · exact Or.inr (Or.inr ⟨h0, hneg⟩)
  · exact Or.inl ⟨h0, hzero⟩
  · exact Or.inr (Or.inl ⟨h0, hpos⟩)

/-- Union identity `P.indexSet0 x = P.indexSet00 x ∪ P.indexSet0Pos x ∪ P.indexSet0Neg x`. -/
theorem indexSet0_eq_union (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.indexSet0 x = P.indexSet00 x ∪ P.indexSet0Pos x ∪ P.indexSet0Neg x := by
  ext k; simp only [Set.mem_union, P.mem_indexSet0_iff_or]; tauto

/-- At a feasible point `x`, every positive-control index has `0 ≤ P.vanishCon k x`. -/
theorem vanishCon_nonneg_of_controlCon_pos {P : VanishingConstraintProgram E ιEq ιIneq ιVC}
    {x : E} (hx : P.IsFeasible x) {k : ιVC} (hk : 0 < P.controlCon k x) :
    0 ≤ P.vanishCon k x :=
  nonneg_of_mul_nonneg_left (hx.2.2.2 k) hk

/-- At a feasible point `x`, `P.indexSetPos x` splits into `P.indexSetPos0 x` and
`P.indexSetPosPos x`. -/
theorem mem_indexSetPos_iff_of_isFeasible {P : VanishingConstraintProgram E ιEq ιIneq ιVC}
    {x : E} (hx : P.IsFeasible x) {k : ιVC} :
    k ∈ P.indexSetPos x ↔ k ∈ P.indexSetPos0 x ∨ k ∈ P.indexSetPosPos x := by
  simp only [mem_indexSetPos_iff, mem_indexSetPos0_iff, mem_indexSetPosPos_iff]
  refine ⟨fun hk ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  rcases eq_or_lt_of_le (vanishCon_nonneg_of_controlCon_pos hx hk) with h0 | hpos
  · exact Or.inl ⟨hk, h0.symm⟩
  · exact Or.inr ⟨hk, hpos⟩

/-- Union identity `P.indexSetPos x = P.indexSetPos0 x ∪ P.indexSetPosPos x` at feasible `x`. -/
theorem indexSetPos_eq_union_of_isFeasible {P : VanishingConstraintProgram E ιEq ιIneq ιVC}
    {x : E} (hx : P.IsFeasible x) :
    P.indexSetPos x = P.indexSetPos0 x ∪ P.indexSetPosPos x := by
  ext k; exact P.mem_indexSetPos_iff_of_isFeasible hx

/-- Disjointness of `indexSet0` and `indexSetPos`. -/
theorem disjoint_indexSet0_indexSetPos (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    Disjoint (P.indexSet0 x) (P.indexSetPos x) :=
  Set.disjoint_left.2 fun _ h0 hpos ↦ (ne_of_gt hpos) h0

/-- Pairwise disjointness of the five active MPVC index sets `(00, 0+, 0-, +0, ++)` at `x`. -/
theorem pairwise_disjoint_indexSets (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    Pairwise fun i j : Fin 5 ↦ Disjoint
      (match i with
      | 0 => P.indexSet00 x
      | 1 => P.indexSet0Pos x
      | 2 => P.indexSet0Neg x
      | 3 => P.indexSetPos0 x
      | 4 => P.indexSetPosPos x)
      (match j with
      | 0 => P.indexSet00 x
      | 1 => P.indexSet0Pos x
      | 2 => P.indexSet0Neg x
      | 3 => P.indexSetPos0 x
      | 4 => P.indexSetPosPos x) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro k hi hj
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false, mem_indexSet00_iff,
      mem_indexSet0Pos_iff, mem_indexSet0Neg_iff, mem_indexSetPos0_iff,
      mem_indexSetPosPos_iff] at hij hi hj ⊢ <;>
    linarith

/-- Exhaustive five-way union of the MPVC index sets at any feasible point `x`. -/
theorem indexSet_union_eq_univ_of_isFeasible {P : VanishingConstraintProgram E ιEq ιIneq ιVC}
    {x : E} (hx : P.IsFeasible x) :
    P.indexSet00 x ∪ P.indexSet0Pos x ∪ P.indexSet0Neg x ∪
      P.indexSetPos0 x ∪ P.indexSetPosPos x = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro k
  rcases eq_or_lt_of_le (hx.2.2.1 k) with hH0 | hHpos
  · have hk0 : k ∈ P.indexSet0 x := hH0.symm
    rcases (P.mem_indexSet0_iff_or).1 hk0 with hk | hk | hk
    · exact Or.inl (Or.inl (Or.inl (Or.inl hk)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hk)))
    · exact Or.inl (Or.inl (Or.inr hk))
  · rcases (P.mem_indexSetPos_iff_of_isFeasible hx).1 hHpos with hk | hk
    · exact Or.inl (Or.inr hk)
    · exact Or.inr hk

end ActiveIndexSets

/-! ### 3. Bi-Active Degeneracy, MPEC Slack Equivalence, and Linearized Cone -/

section BiActiveAndMPEC

variable {E ιEq ιIneq ιVC : Type*}

/-- At a bi-active index `k ∈ P.indexSet00 x`, if `P.controlCon k` and `P.vanishCon k` are
Fréchet differentiable at `x`, then `fderiv ℝ (fun y ↦ vanishCon k y * controlCon k y) x = 0`. -/
theorem fderiv_vanishMulControl_eq_zero_of_mem_indexSet00
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC}
    (hk : k ∈ P.indexSet00 x) (hH : DifferentiableAt ℝ (P.controlCon k) x)
    (hG : DifferentiableAt ℝ (P.vanishCon k) x) :
    fderiv ℝ (fun y ↦ P.vanishCon k y * P.controlCon k y) x = 0 := by
  have hf : fderiv ℝ (fun y ↦ P.vanishCon k y * P.controlCon k y) x =
      P.vanishCon k x • fderiv ℝ (P.controlCon k) x +
        P.controlCon k x • fderiv ℝ (P.vanishCon k) x :=
    (hG.hasFDerivAt.fun_mul hH.hasFDerivAt).fderiv
  rw [hf, hk.1, hk.2, zero_smul, zero_smul, add_zero]

/-- At any point `x` with a bi-active index `k ∈ P.indexSet00 x` (and differentiable `controlCon k`,
`vanishCon k`), the standard NLP reformulation `P.toNonlinearProgram` violates MFCQ. -/
theorem not_hasMFCQ_toNonlinearProgram_of_mem_indexSet00
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC}
    (hk : k ∈ P.indexSet00 x) (hH : DifferentiableAt ℝ (P.controlCon k) x)
    (hG : DifferentiableAt ℝ (P.vanishCon k) x) :
    ¬ P.toNonlinearProgram.HasMFCQ x := by
  rw [NonlinearProgram.hasMFCQ_iff]
  rintro ⟨_, d, _, hd⟩
  have hact : Sum.inr (Sum.inr k) ∈ P.toNonlinearProgram.activeSet x := by
    rw [NonlinearProgram.mem_activeSet_iff, toNonlinearProgram_ineqCon_inr_inr]
    simp [hk.1, hk.2]
  have hpos := hd (Sum.inr (Sum.inr k)) hact
  rw [toNonlinearProgram_ineqCon_inr_inr,
    P.fderiv_vanishMulControl_eq_zero_of_mem_indexSet00 hk hH hG] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- At any point `x` with a bi-active index `k ∈ P.indexSet00 x` (and differentiable `controlCon k`,
`vanishCon k`), the standard NLP reformulation `P.toNonlinearProgram` violates LICQ. -/
theorem not_hasLICQ_toNonlinearProgram_of_mem_indexSet00
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} {k : ιVC}
    (hk : k ∈ P.indexSet00 x) (hH : DifferentiableAt ℝ (P.controlCon k) x)
    (hG : DifferentiableAt ℝ (P.vanishCon k) x) :
    ¬ P.toNonlinearProgram.HasLICQ x := by
  rw [NonlinearProgram.hasLICQ_iff]
  intro hlicq
  have hact : Sum.inr (Sum.inr k) ∈ P.toNonlinearProgram.activeSet x := by
    rw [NonlinearProgram.mem_activeSet_iff, toNonlinearProgram_ineqCon_inr_inr]
    simp [hk.1, hk.2]
  have hne := hlicq.ne_zero (Sum.inr ⟨Sum.inr (Sum.inr k), hact⟩)
  simp only [Sum.elim_inr, toNonlinearProgram_ineqCon_inr_inr] at hne
  exact hne (P.fderiv_vanishMulControl_eq_zero_of_mem_indexSet00 hk hH hG)

end BiActiveAndMPEC

end VanishingConstraintProgram

/-- Scalar Achtziger–Kanzow Lemma 1 equivalence: `0 ≤ H ∧ 0 ≤ G * H` holds if and only if
`0 ≤ H` and there exists a nonnegative complementarity slack `θ ≥ 0` with `0 ≤ G + θ` and
`H * θ = 0`. -/
theorem nonneg_and_mul_nonneg_iff_exists_compl_slack (H G : ℝ) :
    (0 ≤ H ∧ 0 ≤ G * H) ↔ (0 ≤ H ∧ ∃ θ : ℝ, 0 ≤ θ ∧ 0 ≤ G + θ ∧ H * θ = 0) := by
  refine ⟨fun ⟨hH, hGH⟩ ↦ ⟨hH, max 0 (-G), le_max_left 0 (-G), ?_, ?_⟩, ?_⟩
  · linarith [le_max_right (0 : ℝ) (-G)]
  · rcases eq_or_lt_of_le hH with rfl | hHpos
    · simp
    · have hG : 0 ≤ G := nonneg_of_mul_nonneg_left hGH hHpos
      rw [max_eq_left (neg_nonpos.2 hG), mul_zero]
  · rintro ⟨hH, θ, _, hGθ, hcomp⟩
    refine ⟨hH, ?_⟩
    have hmul : 0 ≤ H * (G + θ) := mul_nonneg hH hGθ
    linarith [show H * (G + θ) = G * H + H * θ by ring]

namespace VanishingConstraintProgram

section BiActiveAndMPEC

variable {E ιEq ιIneq ιVC : Type*}

/-- **Achtziger–Kanzow MPEC Slack Equivalence (Lemma 1)**: `x` is feasible for `P` iff
`eqCon = 0`, `0 ≤ ineqCon`, `0 ≤ controlCon`, and there exists `θ : ιVC → ℝ` with `0 ≤ θ`,
`0 ≤ vanishCon + θ`, and `controlCon * θ = 0`. -/
theorem isFeasible_iff_exists_mpecSlack (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.IsFeasible x ↔
      (∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) ∧ (∀ k, 0 ≤ P.controlCon k x) ∧
        ∃ θ : ιVC → ℝ,
          (∀ k, 0 ≤ θ k) ∧ (∀ k, 0 ≤ P.vanishCon k x + θ k) ∧
            (∀ k, P.controlCon k x * θ k = 0) := by
  rw [isFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hH, hGH⟩
    refine ⟨hH, fun k ↦ max 0 (-P.vanishCon k x), fun _ ↦ le_max_left _ _,
      fun k ↦ by linarith [le_max_right (0 : ℝ) (-P.vanishCon k x)], fun k ↦ ?_⟩
    dsimp only
    rcases eq_or_lt_of_le (hH k) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hG : 0 ≤ P.vanishCon k x := nonneg_of_mul_nonneg_left (hGH k) hpos
      rw [max_eq_left (neg_nonpos.2 hG), mul_zero]
  · rintro ⟨hH, θ, hθ, hGθ, hcomp⟩
    exact ⟨hH, fun k ↦
      ((nonneg_and_mul_nonneg_iff_exists_compl_slack
        (P.controlCon k x) (P.vanishCon k x)).2 ⟨hH k, θ k, hθ k, hGθ k, hcomp k⟩).2⟩

/-- The MPVC linearized feasible cone at `x`: directions `d` satisfying `fderiv (eqCon i) x d = 0`,
`0 ≤ fderiv (ineqCon j) x d` for active `ineqCon j`, `0 ≤ fderiv (controlCon k) x d` for
`k ∈ indexSet00 x ∪ indexSet0Pos x`, `fderiv (controlCon k) x d = 0` for `k ∈ indexSet0Neg x`, and
`0 ≤ fderiv (vanishCon k) x d` for `k ∈ indexSetPos0 x`. -/
@[expose] def mpvcLinearizedCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) : Set E :=
  {d | (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
    (∀ j, P.ineqCon j x = 0 → 0 ≤ fderiv ℝ (P.ineqCon j) x d) ∧
    (∀ k ∈ P.indexSet00 x ∪ P.indexSet0Pos x, 0 ≤ fderiv ℝ (P.controlCon k) x d) ∧
    (∀ k ∈ P.indexSet0Neg x, fderiv ℝ (P.controlCon k) x d = 0) ∧
    (∀ k ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon k) x d)}

/-- Definitional unfolding of `VanishingConstraintProgram.mpvcLinearizedCone`. -/
theorem mpvcLinearizedCone_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) (x : E) :
    P.mpvcLinearizedCone x =
      {d | (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
        (∀ j, P.ineqCon j x = 0 → 0 ≤ fderiv ℝ (P.ineqCon j) x d) ∧
        (∀ k ∈ P.indexSet00 x ∪ P.indexSet0Pos x, 0 ≤ fderiv ℝ (P.controlCon k) x d) ∧
        (∀ k ∈ P.indexSet0Neg x, fderiv ℝ (P.controlCon k) x d = 0) ∧
        (∀ k ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon k) x d)} := rfl

/-- Membership characterization for `VanishingConstraintProgram.mpvcLinearizedCone`. -/
@[grind =]
theorem mem_mpvcLinearizedCone_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x d : E} :
    d ∈ P.mpvcLinearizedCone x ↔
      (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
        (∀ j, P.ineqCon j x = 0 → 0 ≤ fderiv ℝ (P.ineqCon j) x d) ∧
        (∀ k ∈ P.indexSet00 x ∪ P.indexSet0Pos x, 0 ≤ fderiv ℝ (P.controlCon k) x d) ∧
        (∀ k ∈ P.indexSet0Neg x, fderiv ℝ (P.controlCon k) x d = 0) ∧
        (∀ k ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon k) x d) := Iff.rfl

/-- Exact equality between the linearized feasible cone of `P.toNonlinearProgram` and
`P.mpvcLinearizedCone` at any feasible point `x` where `controlCon` and `vanishCon` are Fréchet
differentiable. -/
theorem toNonlinearProgram_linearizedFeasibleCone_eq_mpvcLinearizedCone
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} (hx : P.IsFeasible x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x) :
    P.toNonlinearProgram.linearizedFeasibleCone x = P.mpvcLinearizedCone x := by
  ext d
  rw [NonlinearProgram.mem_linearizedFeasibleCone_iff, mem_mpvcLinearizedCone_iff]
  have heq_con : (∀ i, fderiv ℝ (P.toNonlinearProgram.eqCon i) x d = 0) ↔
      (∀ i, fderiv ℝ (P.eqCon i) x d = 0) := Iff.rfl
  rw [heq_con]
  refine and_congr_right fun _ ↦ ?_
  have hprod : ∀ k : ιVC,
      fderiv ℝ (fun y ↦ P.vanishCon k y * P.controlCon k y) x d =
        P.vanishCon k x * fderiv ℝ (P.controlCon k) x d +
          P.controlCon k x * fderiv ℝ (P.vanishCon k) x d := fun k ↦ by
    have hf : fderiv ℝ (fun y ↦ P.vanishCon k y * P.controlCon k y) x =
        P.vanishCon k x • fderiv ℝ (P.controlCon k) x +
          P.controlCon k x • fderiv ℝ (P.vanishCon k) x :=
      ((hG k).hasFDerivAt.fun_mul (hH k).hasFDerivAt).fderiv
    rw [hf]; rfl
  constructor
  · intro hineq
    refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · exact hineq (Sum.inl j) (by rw [NonlinearProgram.mem_activeSet_iff]; exact hj)
    · have hk0 : P.controlCon k x = 0 := hk.elim And.left And.left
      exact hineq (Sum.inr (Sum.inl k)) (by rw [NonlinearProgram.mem_activeSet_iff]; exact hk0)
    · have h1 : 0 ≤ fderiv ℝ (P.controlCon k) x d :=
        hineq (Sum.inr (Sum.inl k)) (by rw [NonlinearProgram.mem_activeSet_iff]; exact hk.1)
      have h2 : 0 ≤ P.vanishCon k x * fderiv ℝ (P.controlCon k) x d := by
        have h2' := hineq (Sum.inr (Sum.inr k)) (by
          rw [NonlinearProgram.mem_activeSet_iff, toNonlinearProgram_ineqCon_inr_inr]
          simp [hk.1])
        rw [toNonlinearProgram_ineqCon_inr_inr, hprod k, hk.1, zero_mul, add_zero] at h2'
        exact h2'
      have hle : fderiv ℝ (P.controlCon k) x d ≤ 0 := by
        by_contra! hgt
        linarith [mul_neg_of_neg_of_pos hk.2 hgt]
      exact le_antisymm hle h1
    · have h2' := hineq (Sum.inr (Sum.inr k)) (by
        rw [NonlinearProgram.mem_activeSet_iff, toNonlinearProgram_ineqCon_inr_inr]; simp [hk.2])
      rw [toNonlinearProgram_ineqCon_inr_inr, hprod k, hk.2, zero_mul, zero_add] at h2'
      exact nonneg_of_mul_nonneg_right h2' hk.1
  · rintro ⟨hIneq, h00_0Pos, h0Neg, hPos0⟩ s hs
    rw [NonlinearProgram.mem_activeSet_iff] at hs
    rcases s with j | k | k
    · exact hIneq j hs
    · rcases (P.mem_indexSet0_iff_or).1 hs with hk | hk | hk
      · exact h00_0Pos k (Or.inl hk)
      · exact h00_0Pos k (Or.inr hk)
      · exact (h0Neg k hk).ge
    · rw [toNonlinearProgram_ineqCon_inr_inr] at hs ⊢
      rw [hprod k]
      rcases mul_eq_zero.1 hs with hGk | hHk
      · rcases eq_or_lt_of_le (hx.2.2.1 k) with hH0 | hHpos
        · rw [hGk, ← hH0, zero_mul, zero_mul, add_zero]
        · rw [hGk, zero_mul, zero_add]
          exact mul_nonneg hHpos.le (hPos0 k ⟨hHpos, hGk⟩)
      · rw [hHk, zero_mul, add_zero]
        rcases (P.mem_indexSet0_iff_or).1 hHk with hk | hk | hk
        · rw [hk.2, zero_mul]
        · exact mul_nonneg hk.2.le (h00_0Pos k (Or.inr hk))
        · rw [h0Neg k hk, mul_zero]

/-- Every Bouligand tangent vector to `P.feasibleSet` at a feasible point `x` belongs to
`P.mpvcLinearizedCone x` when all objective-unrelated constraint maps are Fréchet differentiable
at `x`. -/
theorem tangentConeAt_feasibleSet_subset_mpvcLinearizedCone
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VanishingConstraintProgram E ιEq ιIneq ιVC) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hH : ∀ k, DifferentiableAt ℝ (P.controlCon k) x)
    (hG : ∀ k, DifferentiableAt ℝ (P.vanishCon k) x) :
    tangentConeAt ℝ≥0 P.feasibleSet x ⊆ P.mpvcLinearizedCone x := by
  rw [← P.toNonlinearProgram_feasibleSet]
  have hsub := P.toNonlinearProgram.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone
    (P.toNonlinearProgram_isFeasible_iff.2 hx) hEq fun s ↦ by
      rcases s with j | k | k
      · exact hIneq j
      · exact hH k
      · exact (hG k).mul (hH k)
  rwa [P.toNonlinearProgram_linearizedFeasibleCone_eq_mpvcLinearizedCone hx hH hG] at hsub

end BiActiveAndMPEC

end VanishingConstraintProgram

/-! ### 4. Concrete Separation Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![(1 : ℝ), 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![(0 : ℝ), 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma inner_r2 (u v : R2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma mem_tangentConeAt_of_ray {S : Set R2} {x v : R2}
    (hray : ∀ t : ℝ, 0 < t → x + t • v ∈ S) : v ∈ tangentConeAt ℝ≥0 S x := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
  let u : ℕ → R2 := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • v
  refine mem_tangentConeAt_of_seq atTop c u ?_ ?_ ?_
  · simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  · exact Eventually.of_forall fun n ↦ hray _ (by positivity)
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    symm
    change ((n : ℝ) + 1) • (((1 : ℝ) / ((n : ℝ) + 1)) • v) = v
    rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]

private lemma not_mem_tangentConeAt_of_pos_coords {S : Set R2}
    (hnot : ∀ u : R2, 0 < u 0 → 0 < u 1 → u ∉ S) {v : R2} (hv0 : 0 < v 0) (hv1 : 0 < v 1) :
    v ∉ tangentConeAt ℝ≥0 S 0 := by
  intro hv
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨α, l, hl, c, d, _, hds, hcd⟩
  have : l.NeBot := hl
  have hlim0 : Tendsto (fun n ↦ (c n : ℝ) * d n 0) l (𝓝 (v 0)) :=
    ((proj2 0).continuous.continuousAt.tendsto.comp hcd).congr fun n ↦ rfl
  have hlim1 : Tendsto (fun n ↦ (c n : ℝ) * d n 1) l (𝓝 (v 1)) :=
    ((proj2 1).continuous.continuousAt.tendsto.comp hcd).congr fun n ↦ rfl
  obtain ⟨a, ha0, ha1, haS⟩ :=
    ((hlim0.eventually (Ioi_mem_nhds hv0)).and
      ((hlim1.eventually (Ioi_mem_nhds hv1)).and hds)).exists
  have hcn_pos : 0 < (c a : ℝ) := by
    by_contra hle; have h0 : (c a : ℝ) = 0 := le_antisymm (not_lt.1 hle) (c a).coe_nonneg
    rw [h0, zero_mul] at ha0; exact lt_irrefl 0 ha0
  exact hnot (d a) (pos_of_mul_pos_right ha0 hcn_pos.le) (pos_of_mul_pos_right ha1 hcn_pos.le)
    (by simpa using haS)

/-- **Strict separation of Guignard CQ from MFCQ and Abadie CQ on `EuclideanSpace ℝ (Fin 2)`**:
the inequality-constrained program `min { y 0 + y 1 | y 0 ≥ 0, y 1 ≥ 0, -(y 0 * y 1) ≥ 0 }` at
`x = (0, 0)` satisfies `HasGCQ` while violating both `HasMFCQ` and Abadie CQ. -/
theorem exists_hasGCQ_not_hasMFCQ_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 3))
      (x : EuclideanSpace ℝ (Fin 2)),
      NonlinearProgram.HasGCQ P x ∧ ¬ P.HasMFCQ x ∧
        tangentConeAt ℝ≥0 P.feasibleSet x ≠ P.linearizedFeasibleCone x := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 3) :=
    ⟨fun y ↦ y 0 + y 1, fun i ↦ Fin.elim0 i, fun j y ↦
      match j with
      | 0 => y 0
      | 1 => y 1
      | 2 => -(y 0 * y 1)⟩
  have hfeas : P.IsFeasible 0 :=
    ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P]⟩
  have hderiv0 : fderiv ℝ (P.ineqCon 0) 0 = proj2 0 := (proj2 0).hasFDerivAt.fderiv
  have hderiv1 : fderiv ℝ (P.ineqCon 1) 0 = proj2 1 := (proj2 1).hasFDerivAt.fderiv
  have hderiv2 : fderiv ℝ (P.ineqCon 2) 0 = 0 := by
    have hp0 : HasFDerivAt (fun y : R2 ↦ y 0) (proj2 0) 0 := (proj2 0).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : R2 ↦ y 1) (proj2 1) 0 := (proj2 1).hasFDerivAt
    have hmul : HasFDerivAt (fun y : R2 ↦ -(y 0 * y 1))
        (-((0 : R2) 0 • proj2 1 + (0 : R2) 1 • proj2 0)) (0 : R2) :=
      (hp0.fun_mul hp1).fun_neg
    have h := hmul.fderiv
    simp only [PiLp.zero_apply, zero_smul, add_zero, neg_zero] at h
    exact h
  have hnotmfcq : ¬ P.HasMFCQ 0 := by
    rw [P.hasMFCQ_iff]
    rintro ⟨_, d, _, hd⟩
    have h2 := hd 2 (by rw [P.mem_activeSet_iff]; simp [P])
    rw [hderiv2] at h2
    exact lt_irrefl 0 h2
  have he0_tan : e0 ∈ tangentConeAt ℝ≥0 P.feasibleSet 0 :=
    mem_tangentConeAt_of_ray fun t ht ↦ ⟨fun i ↦ Fin.elim0 i, fun j ↦ by
      fin_cases j <;> simp [P, e0, ht.le]⟩
  have he1_tan : e1 ∈ tangentConeAt ℝ≥0 P.feasibleSet 0 :=
    mem_tangentConeAt_of_ray fun t ht ↦ ⟨fun i ↦ Fin.elim0 i, fun j ↦ by
      fin_cases j <;> simp [P, e1, ht.le]⟩
  have hgcq : NonlinearProgram.HasGCQ P 0 := by
    rw [NonlinearProgram.hasGCQ_iff]
    refine ⟨hfeas, Set.Subset.antisymm ?_
      (polarCone_antitone
        (P.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone hfeas
          (fun i ↦ Fin.elim0 i) fun j ↦ by
            fin_cases j
            · exact (proj2 0).differentiableAt
            · exact (proj2 1).differentiableAt
            · exact ((proj2 0).differentiableAt.mul (proj2 1).differentiableAt).neg))⟩
    intro v hv
    rw [mem_polarCone_iff] at hv ⊢
    have hv0 : v 0 ≤ 0 := by simpa [inner_r2, e0] using hv e0 he0_tan
    have hv1 : v 1 ≤ 0 := by simpa [inner_r2, e1] using hv e1 he1_tan
    intro d hd
    rw [P.mem_linearizedFeasibleCone_iff] at hd
    have hd0 : 0 ≤ d 0 := by
      have h := hd.2 0 (by rw [P.mem_activeSet_iff]; simp [P])
      rwa [hderiv0, proj2_apply] at h
    have hd1 : 0 ≤ d 1 := by
      have h := hd.2 1 (by rw [P.mem_activeSet_iff]; simp [P])
      rwa [hderiv1, proj2_apply] at h
    rw [inner_r2]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hv0 hd0)
      (mul_nonpos_of_nonpos_of_nonneg hv1 hd1)
  have hne_tan : tangentConeAt ℝ≥0 P.feasibleSet 0 ≠ P.linearizedFeasibleCone 0 := by
    let w : R2 := WithLp.toLp 2 ![(1 : ℝ), 1]
    have hw_lin : w ∈ P.linearizedFeasibleCone 0 := by
      rw [P.mem_linearizedFeasibleCone_iff]
      refine ⟨fun i ↦ Fin.elim0 i, fun j _ ↦ ?_⟩
      fin_cases j
      · rw [hderiv0]; norm_num [proj2_apply, w]
      · rw [hderiv1]; norm_num [proj2_apply, w]
      · rw [hderiv2]; simp
    have hw_not_tan : w ∉ tangentConeAt ℝ≥0 P.feasibleSet 0 :=
      not_mem_tangentConeAt_of_pos_coords
        (fun u hu0 hu1 hmem ↦ by nlinarith [mul_pos hu0 hu1, hmem.2 2])
        (by norm_num [w] : 0 < w 0) (by norm_num [w] : 0 < w 1)
    intro heq
    exact hw_not_tan (heq ▸ hw_lin)
  exact ⟨P, 0, hgcq, hnotmfcq, hne_tan⟩

/-- **Bi-active MPVC witness on `EuclideanSpace ℝ (Fin 2)`**: the MPVC
`min { y 0 + (y 1)^2 | y 0 ≥ 0, y 1 * y 0 ≥ 0 }` at `x = (0, 0)` is bi-active (`0 ∈ indexSet00`),
attains its global minimum, violates `HasMFCQ` and `HasLICQ` on `toNonlinearProgram`, and yet
satisfies `HasGCQ`. -/
theorem exists_biactive_mpvc_not_hasMFCQ_hasGCQ_fin2 :
    ∃ (P : VanishingConstraintProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 0) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ (0 : Fin 1) ∈ P.indexSet00 x ∧ IsMinOn P.obj P.feasibleSet x ∧
        ¬ P.toNonlinearProgram.HasMFCQ x ∧ ¬ P.toNonlinearProgram.HasLICQ x ∧
        NonlinearProgram.HasGCQ P.toNonlinearProgram x := by
  let P : VanishingConstraintProgram R2 (Fin 0) (Fin 0) (Fin 1) :=
    ⟨fun y ↦ y 0 + (y 1) ^ 2, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
      fun _ y ↦ y 0, fun _ y ↦ y 1⟩
  have hfeas : P.IsFeasible 0 :=
    ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ by simp [P], fun _ ↦ by simp [P]⟩
  have h00 : (0 : Fin 1) ∈ P.indexSet00 0 := by simp [P]
  have hmin : IsMinOn P.obj P.feasibleSet 0 := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := hy.2.2.1 0
    change (0 : R2) 0 + ((0 : R2) 1) ^ 2 ≤ y 0 + (y 1) ^ 2
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact add_nonneg hy0 (sq_nonneg _)
  have hH_diff : ∀ k : Fin 1, DifferentiableAt ℝ (P.controlCon k) 0 :=
    fun _ ↦ (proj2 0).differentiableAt
  have hG_diff : ∀ k : Fin 1, DifferentiableAt ℝ (P.vanishCon k) 0 :=
    fun _ ↦ (proj2 1).differentiableAt
  have hnotmfcq : ¬ P.toNonlinearProgram.HasMFCQ 0 :=
    P.not_hasMFCQ_toNonlinearProgram_of_mem_indexSet00 h00 (hH_diff 0) (hG_diff 0)
  have hnotlicq : ¬ P.toNonlinearProgram.HasLICQ 0 :=
    P.not_hasLICQ_toNonlinearProgram_of_mem_indexSet00 h00 (hH_diff 0) (hG_diff 0)
  have he0_tan : e0 ∈ tangentConeAt ℝ≥0 P.toNonlinearProgram.feasibleSet 0 := by
    rw [P.toNonlinearProgram_feasibleSet]
    exact mem_tangentConeAt_of_ray fun t ht ↦
      ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ by simp [P, e0, ht.le],
        fun _ ↦ by simp [P, e0]⟩
  have he1_tan : e1 ∈ tangentConeAt ℝ≥0 P.toNonlinearProgram.feasibleSet 0 := by
    rw [P.toNonlinearProgram_feasibleSet]
    exact mem_tangentConeAt_of_ray fun t ht ↦
      ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ by simp [P, e1],
        fun _ ↦ by simp [P, e1]⟩
  have hne1_tan : (-e1) ∈ tangentConeAt ℝ≥0 P.toNonlinearProgram.feasibleSet 0 := by
    rw [P.toNonlinearProgram_feasibleSet]
    exact mem_tangentConeAt_of_ray fun t ht ↦
      ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ by simp [P, e1],
        fun _ ↦ by simp [P, e1]⟩
  have hgcq : NonlinearProgram.HasGCQ P.toNonlinearProgram 0 := by
    have hfeas_nlp : P.toNonlinearProgram.IsFeasible 0 :=
      P.toNonlinearProgram_isFeasible_iff.2 hfeas
    rw [NonlinearProgram.hasGCQ_iff]
    refine ⟨hfeas_nlp, Set.Subset.antisymm ?_
      (polarCone_antitone
        (P.toNonlinearProgram.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone hfeas_nlp
          (fun i ↦ Fin.elim0 i) fun s ↦ by
            rcases s with j | k | k
            · exact Fin.elim0 j
            · exact hH_diff k
            · exact (hG_diff k).mul (hH_diff k)))⟩
    intro v hv
    rw [mem_polarCone_iff] at hv ⊢
    have hv0 : v 0 ≤ 0 := by simpa [inner_r2, e0] using hv e0 he0_tan
    have hv1_le : v 1 ≤ 0 := by simpa [inner_r2, e1] using hv e1 he1_tan
    have hv1_ge : 0 ≤ v 1 := by simpa [inner_r2, e1] using hv (-e1) hne1_tan
    have hv1 : v 1 = 0 := le_antisymm hv1_le hv1_ge
    intro d hd
    rw [P.toNonlinearProgram_linearizedFeasibleCone_eq_mpvcLinearizedCone hfeas hH_diff hG_diff,
      P.mem_mpvcLinearizedCone_iff] at hd
    have hd0 : 0 ≤ d 0 := by
      have h := hd.2.2.1 0 (Or.inl h00)
      have hderiv : fderiv ℝ (P.controlCon 0) 0 = proj2 0 := (proj2 0).hasFDerivAt.fderiv
      rwa [hderiv, proj2_apply] at h
    simp only [inner_r2, hv1, zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hv0 hd0
  exact ⟨P, 0, hfeas, h00, hmin, hnotmfcq, hnotlicq, hgcq⟩

end Witnesses

end PaperLib.Optimization
