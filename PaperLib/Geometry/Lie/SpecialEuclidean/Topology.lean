module

public import PaperLib.Geometry.Lie.SpecialEuclidean.Basic
public import TauCeti.Analysis.Matrix.Normed

import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Connected
import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

/-!
# Topology, Connectedness, and Non-Compactness of `SO(n)` and `SE(n)`

This module establishes path-connectedness and connectedness of
`Matrix.specialOrthogonalGroup (Fin n) ℝ` for all dimensions `n : ℕ` (via subsingleton in
dimensions `≤ 1` and the Spin double-cover surjection `Spin(n) → SO(n)` in dimensions `≥ 2`),
deduces path-connectedness and connectedness of `Matrix.specialEuclideanSubgroup n` for both the
standard subspace topology and the operator-norm topology `Matrix.linftyOpTopologicalSpace`, and
proves non-compactness of `Matrix.specialEuclideanSubgroup n` for `1 ≤ n`.

## Main declarations

* `Matrix.pathConnectedSpace_specialOrthogonalGroup_fin`,
  `Matrix.connectedSpace_specialOrthogonalGroup_fin`.
* `Matrix.instPathConnectedSpaceSpecialEuclideanSubgroup`,
  `Matrix.connectedSpace_specialEuclideanSubgroup`.
* `Matrix.not_compactSpace_specialEuclideanSubgroup`.
* `Matrix.isClosed_specialEuclideanSubgroup_linftyOp`,
  `Matrix.specialEuclideanHomeomorphLinftyOp`,
  `Matrix.pathConnectedSpace_specialOrthogonalGroup_linftyOp`,
  `Matrix.connectedSpace_specialOrthogonalGroup_linftyOp`,
  `Matrix.pathConnectedSpace_specialEuclideanSubgroup_linftyOp`,
  `Matrix.connectedSpace_specialEuclideanSubgroup_linftyOp`.

## References

* A. Sanand Amita Dilip, Chirayu D. Athalye, *Structural Controllability of Bilinear Systems on
  $\mathbb{SE(n)}$*, arXiv:2310.00589 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section StandardTopology

private theorem subsingleton_specialOrthogonalGroup_zero :
    Subsingleton (Matrix.specialOrthogonalGroup (Fin 0) ℝ) := by
  refine ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i _ ↦ i.elim0)⟩

private theorem subsingleton_specialOrthogonalGroup_one :
    Subsingleton (Matrix.specialOrthogonalGroup (Fin 1) ℝ) := by
  refine ⟨fun A B ↦ ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  have hA : (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    rw [← Matrix.det_fin_one A.val]
    exact A.property.2
  have hB : (B : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    rw [← Matrix.det_fin_one B.val]
    exact B.property.2
  exact hA.trans hB.symm

/-- For every `n : ℕ`, the real special orthogonal group `SO(n)` is path-connected: for `n ≤ 1`
it is a singleton, and for `n ≥ 2` it is the continuous surjective image of the path-connected
Spin group `Spin(n)`. -/
theorem pathConnectedSpace_specialOrthogonalGroup_fin (n : ℕ) :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  rcases n with _ | _ | k
  · let _ : Subsingleton (Matrix.specialOrthogonalGroup (Fin 0) ℝ) :=
      subsingleton_specialOrthogonalGroup_zero
    exact inferInstance
  · let _ : Subsingleton (Matrix.specialOrthogonalGroup (Fin 1) ℝ) :=
      subsingleton_specialOrthogonalGroup_one
    exact inferInstance
  · let _ : PathConnectedSpace (CliffordAlgebra.realCliffordSpinGroupZero (k + 2)) :=
      CliffordAlgebra.pathConnectedSpace_realCliffordSpinGroupZero_add_two k
    have hsurj : Function.Surjective
        (CliffordAlgebra.spinToSpecialOrthogonal (TauCeti.realCliffordForm (k + 2) 0)) :=
      CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef _
        (TauCeti.posDef_realCliffordForm_zero (k + 2))
    have hcont : Continuous
        (CliffordAlgebra.spinToSpecialOrthogonal (TauCeti.realCliffordForm (k + 2) 0)) :=
      CliffordAlgebra.continuous_spinToSpecialOrthogonal_pi _
    have _ : PathConnectedSpace
        (TauCeti.QuadraticMap.specialOrthogonalGroup (TauCeti.realCliffordForm (k + 2) 0)) :=
      hsurj.pathConnectedSpace hcont
    let e :=
      (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (k + 2)).symm
    exact e.surjective.pathConnectedSpace e.continuous

/-- For every `n : ℕ`, the real special orthogonal group `SO(n)` is connected. -/
theorem connectedSpace_specialOrthogonalGroup_fin (n : ℕ) :
    ConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  let _ := pathConnectedSpace_specialOrthogonalGroup_fin n
  inferInstance

/-- For every `n : ℕ`, the real special Euclidean group `SE(n)` is path-connected in the standard
subspace topology. -/
instance instPathConnectedSpaceSpecialEuclideanSubgroup (n : ℕ) :
    PathConnectedSpace (specialEuclideanSubgroup n) :=
  let _ := pathConnectedSpace_specialOrthogonalGroup_fin n
  (specialEuclideanHomeomorph n).symm.surjective.pathConnectedSpace
    (specialEuclideanHomeomorph n).symm.continuous

/-- For every `n : ℕ`, the real special Euclidean group `SE(n)` is connected in the standard
subspace topology. -/
theorem connectedSpace_specialEuclideanSubgroup (n : ℕ) :
    ConnectedSpace (specialEuclideanSubgroup n) :=
  inferInstance

/-- For every `1 ≤ n`, `SE(n)` is non-compact because its first translation coordinate maps
continuously and surjectively onto `ℝ`. -/
theorem not_compactSpace_specialEuclideanSubgroup {n : ℕ} (hn : 1 ≤ n) :
    ¬ CompactSpace (specialEuclideanSubgroup n) := by
  intro hcomp
  let i₀ : Fin n := ⟨0, hn⟩
  let f : specialEuclideanSubgroup n → ℝ := fun g ↦ seTrans g i₀
  have hf_cont : Continuous f :=
    (continuous_apply i₀).comp (continuous_snd.comp (specialEuclideanHomeomorph n).continuous_toFun)
  have hf_surj : Function.Surjective f := fun t ↦
    ⟨seMk 1 (fun _ ↦ t), by simp [f]⟩
  have hreal : CompactSpace ℝ := ⟨hf_surj.range_eq ▸ isCompact_range hf_cont⟩
  exact not_compactSpace_iff.mpr inferInstance hreal

end StandardTopology

section LinftyOpTopology

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- `Matrix.specialEuclideanSubgroup n` is closed in `GL (Fin (n + 1)) ℝ` under the operator-norm
topology `Matrix.linftyOpTopologicalSpace`. -/
theorem isClosed_specialEuclideanSubgroup_linftyOp (n : ℕ) :
    IsClosed (specialEuclideanSubgroup n : Set (GL (Fin (n + 1)) ℝ)) :=
  (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ).symm ▸
    isClosed_specialEuclideanSubgroup n

/-- Canonical homeomorphism $\mathrm{SE}(n) \simeq_t \mathrm{SO}(n) \times \mathbb{R}^n$ under
`Matrix.linftyOpTopologicalSpace`. -/
def specialEuclideanHomeomorphLinftyOp (n : ℕ) :
    specialEuclideanSubgroup n ≃ₜ Matrix.specialOrthogonalGroup (Fin n) ℝ × (Fin n → ℝ) where
  toEquiv := (specialEuclideanHomeomorph n).toEquiv
  continuous_toFun :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ).symm ▸
      (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm ▸
        (specialEuclideanHomeomorph n).continuous_toFun
  continuous_invFun :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ).symm ▸
      (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm ▸
        (specialEuclideanHomeomorph n).continuous_invFun

@[simp]
theorem specialEuclideanHomeomorphLinftyOp_apply {n : ℕ} (g : specialEuclideanSubgroup n) :
    specialEuclideanHomeomorphLinftyOp n g = (seRot g, seTrans g) :=
  rfl

@[simp]
theorem specialEuclideanHomeomorphLinftyOp_symm_apply {n : ℕ}
    (p : Matrix.specialOrthogonalGroup (Fin n) ℝ × (Fin n → ℝ)) :
    (specialEuclideanHomeomorphLinftyOp n).symm p = seMk p.1 p.2 :=
  rfl

/-- Under `Matrix.linftyOpTopologicalSpace`, `Matrix.specialOrthogonalGroup (Fin n) ℝ` is
path-connected. -/
theorem pathConnectedSpace_specialOrthogonalGroup_linftyOp (n : ℕ) :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm ▸
    pathConnectedSpace_specialOrthogonalGroup_fin n

/-- Under `Matrix.linftyOpTopologicalSpace`, `Matrix.specialOrthogonalGroup (Fin n) ℝ` is
connected. -/
theorem connectedSpace_specialOrthogonalGroup_linftyOp (n : ℕ) :
    ConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm ▸
    connectedSpace_specialOrthogonalGroup_fin n

/-- Under `Matrix.linftyOpTopologicalSpace`, `Matrix.specialEuclideanSubgroup n` is
path-connected. -/
theorem pathConnectedSpace_specialEuclideanSubgroup_linftyOp (n : ℕ) :
    PathConnectedSpace (specialEuclideanSubgroup n) :=
  (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ).symm ▸
    instPathConnectedSpaceSpecialEuclideanSubgroup n

/-- Under `Matrix.linftyOpTopologicalSpace`, `Matrix.specialEuclideanSubgroup n` is connected. -/
theorem connectedSpace_specialEuclideanSubgroup_linftyOp (n : ℕ) :
    ConnectedSpace (specialEuclideanSubgroup n) :=
  (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ).symm ▸
    connectedSpace_specialEuclideanSubgroup n

end LinftyOpTopology

end Matrix
