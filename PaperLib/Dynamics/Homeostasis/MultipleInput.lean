module

public import PaperLib.Dynamics.Homeostasis.Basic
public import PaperLib.Dynamics.Homeostasis.CoreReduction

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Multiple-Input Networks, Augmented Equivalence, and MISO Gradient Formula

This module extends SISO infinitesimal homeostasis to multiple-input networks (`Digraph V`,
`ι : InIdx → V`):

1. **MISO networks and generalized homeostasis matrices**: `Dynamics.misoSpatialJacobian`,
   `Dynamics.misoInputSensitivity`, `Dynamics.IsAdmissibleMISO`,
   `Dynamics.generalizedHomeostasisMatrix`,
   `Dynamics.det_generalizedHomeostasisMatrix_eq_neg_det_updateCol`,
   `Dynamics.det_generalizedHomeostasisMatrix_eq_sum_partial`, `Dynamics.augmentedDigraph`,
   `Dynamics.augmentedJacobian`, `Dynamics.augState`, and `Dynamics.augmentedField`.
2. **Augmented SISO equivalence and input counterweight placement**:
   `Dynamics.augmentedField_eq_zero_iff`, `Dynamics.spatialJacobian_augmentedField`,
   `Dynamics.isAdmissibleSISO_augmentedField`, `Dynamics.hasEigenvalue_augmentedJacobian_iff`,
   `Dynamics.isLinearlyStableMatrix_augmentedJacobian_iff`, `Dynamics.optionSomeEquiv`,
   `Dynamics.det_sisoHomeostasisMatrix_augmentedJacobian`,
   `Dynamics.det_sisoHomeostasisRect_augmentedJacobian_eq_sign_mul`,
   `Dynamics.orderedAugColEquiv`,
   `Dynamics.det_sisoHomeostasisRect_augmentedJacobian_ordered_last`,
   `Dynamics.formalJacobianOver`,
   `Dynamics.det_sisoHomeostasisMatrix_formalJacobian_augmentedDigraph`,
   `Dynamics.augmentedDigraph_adj_none_iff`,
   `Dynamics.some_input_mem_coreVertexSet_augmentedDigraph`,
   `Dynamics.exists_isIOPath_augmentedDigraph_head_tail`, and
   `Dynamics.input_eq_or_between_of_isSuperSimpleNode_augmentedDigraph`.
3. **MISO gradient formula along the equilibrium manifold**:
   `Dynamics.fderiv_output_eq_gradient_miso`, `Dynamics.exists_implicitEq_and_gradient_miso`, and
   `Dynamics.fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix`.

## Main declarations

- `Dynamics.misoSpatialJacobian`, `Dynamics.misoInputSensitivity`, `Dynamics.IsAdmissibleMISO`,
  `Dynamics.generalizedHomeostasisMatrix`,
  `Dynamics.det_generalizedHomeostasisMatrix_eq_neg_det_updateCol`,
  `Dynamics.det_generalizedHomeostasisMatrix_eq_sum_partial`, `Dynamics.augmentedDigraph`,
  `Dynamics.augmentedJacobian`, `Dynamics.augState`, `Dynamics.augmentedField`
- `Dynamics.augmentedField_eq_zero_iff`, `Dynamics.spatialJacobian_augmentedField`,
  `Dynamics.isAdmissibleSISO_augmentedField`, `Dynamics.hasEigenvalue_augmentedJacobian_iff`,
  `Dynamics.isLinearlyStableMatrix_augmentedJacobian_iff`, `Dynamics.optionSomeEquiv`,
  `Dynamics.det_sisoHomeostasisMatrix_augmentedJacobian`,
  `Dynamics.det_sisoHomeostasisRect_augmentedJacobian_eq_sign_mul`, `Dynamics.orderedAugColEquiv`,
  `Dynamics.det_sisoHomeostasisRect_augmentedJacobian_ordered_last`,
  `Dynamics.formalJacobianOver`,
  `Dynamics.det_sisoHomeostasisMatrix_formalJacobian_augmentedDigraph`,
  `Dynamics.augmentedDigraph_adj_none_iff`,
  `Dynamics.some_input_mem_coreVertexSet_augmentedDigraph`,
  `Dynamics.exists_isIOPath_augmentedDigraph_head_tail`,
  `Dynamics.input_eq_or_between_of_isSuperSimpleNode_augmentedDigraph`
- `Dynamics.fderiv_output_eq_gradient_miso`, `Dynamics.exists_implicitEq_and_gradient_miso`,
  `Dynamics.fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix`

## References

* Xinni Lin, Fernando Antoneli, Yangyang Wang, *Automated Classification of Homeostasis
  Structure in Input-Output Networks*, arXiv:2603.08882 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset Function Matrix Relation
open scoped Topology

namespace Dynamics

/-! ### Section 1: MISO Networks, Generalized Homeostasis Matrices, and Augmentation -/

section MISODefinitions
variable {V InIdx ParamIdx : Type*}

/-- Spatial Jacobian `J i j = ∂F_i / ∂x_j (X₀, I₀)` of a MISO vector field at `(X₀, I₀)`. -/
noncomputable def misoSpatialJacobian [Fintype V]
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ (fun x ↦ F (x, I₀) i) X₀) (EuclideanSpace.basisFun V ℝ j)

/-- Definitional unfolding of `Dynamics.misoSpatialJacobian`. -/
lemma misoSpatialJacobian_def [Fintype V]
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) :
    misoSpatialJacobian F X₀ I₀ =
      Matrix.of fun i j ↦ (fderiv ℝ (fun x ↦ F (x, I₀) i) X₀) (EuclideanSpace.basisFun V ℝ j) := rfl

/-- Entry formula for `Dynamics.misoSpatialJacobian`. -/
@[simp, grind =] theorem misoSpatialJacobian_apply [Fintype V]
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) (i j : V) :
    misoSpatialJacobian F X₀ I₀ i j =
      (fderiv ℝ (fun x ↦ F (x, I₀) i) X₀) (EuclideanSpace.basisFun V ℝ j) := rfl

/-- The `M`-th input sensitivity vector `i ↦ ∂F_i / ∂I_M (X₀, I₀)` at `(X₀, I₀)`. -/
noncomputable def misoInputSensitivity [Fintype ParamIdx]
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) (M : ParamIdx) : V → ℝ :=
  fun i ↦ (fderiv ℝ (fun I ↦ F (X₀, I) i) I₀) (EuclideanSpace.basisFun ParamIdx ℝ M)

/-- Definitional unfolding of `Dynamics.misoInputSensitivity`. -/
lemma misoInputSensitivity_def [Fintype ParamIdx]
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) (M : ParamIdx) :
    misoInputSensitivity F X₀ I₀ M =
      fun i ↦ (fderiv ℝ (fun I ↦ F (X₀, I) i) I₀) (EuclideanSpace.basisFun ParamIdx ℝ M) := rfl

/-- Coordinate formula for `Dynamics.misoInputSensitivity`. -/
@[simp, grind =] theorem misoInputSensitivity_apply [Fintype ParamIdx]
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) (M : ParamIdx) (i : V) :
    misoInputSensitivity F X₀ I₀ M i =
      (fderiv ℝ (fun I ↦ F (X₀, I) i) I₀) (EuclideanSpace.basisFun ParamIdx ℝ M) := rfl

/-- Admissibility of a MISO vector field `F` at equilibrium `(X₀, I₀)` for `(G, ι)`. -/
def IsAdmissibleMISO [Fintype V] [Fintype ParamIdx] (G : Digraph V) (ι : InIdx → V)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) : Prop :=
  F (X₀, I₀) = 0 ∧
    (∃ F' : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V,
      HasStrictFDerivAt F F' (X₀, I₀)) ∧
    IsMatrixCompatible G (misoSpatialJacobian F X₀ I₀) ∧
    (∀ M : ParamIdx, ∀ j : V, j ∉ Set.range ι → misoInputSensitivity F X₀ I₀ M j = 0)

/-- Definitional unfolding of `Dynamics.IsAdmissibleMISO`. -/
lemma isAdmissibleMISO_def [Fintype V] [Fintype ParamIdx] (G : Digraph V) (ι : InIdx → V)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) :
    IsAdmissibleMISO G ι F X₀ I₀ = (F (X₀, I₀) = 0 ∧
      (∃ F' : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V,
        HasStrictFDerivAt F F' (X₀, I₀)) ∧
      IsMatrixCompatible G (misoSpatialJacobian F X₀ I₀) ∧
      (∀ M : ParamIdx, ∀ j : V, j ∉ Set.range ι → misoInputSensitivity F X₀ I₀ M j = 0)) := rfl

/-- Characterization of `Dynamics.IsAdmissibleMISO`. -/
@[simp, grind =] theorem isAdmissibleMISO_iff [Fintype V] [Fintype ParamIdx]
    (G : Digraph V) (ι : InIdx → V)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) :
    IsAdmissibleMISO G ι F X₀ I₀ ↔ F (X₀, I₀) = 0 ∧
      (∃ F' : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V,
        HasStrictFDerivAt F F' (X₀, I₀)) ∧
      IsMatrixCompatible G (misoSpatialJacobian F X₀ I₀) ∧
      (∀ M : ParamIdx, ∀ j : V, j ∉ Set.range ι → misoInputSensitivity F X₀ I₀ M j = 0) := .rfl

/-- Generalized homeostasis matrix `J.updateCol o (-b)` replacing column `o` of `J` with `-b`. -/
def generalizedHomeostasisMatrix {R : Type*} [DecidableEq V] [Neg R]
    (J : Matrix V V R) (b : V → R) (o : V) : Matrix V V R := J.updateCol o (-b)

/-- Definitional unfolding of `Dynamics.generalizedHomeostasisMatrix`. -/
lemma generalizedHomeostasisMatrix_def {R : Type*} [DecidableEq V] [Neg R]
    (J : Matrix V V R) (b : V → R) (o : V) :
    generalizedHomeostasisMatrix J b o = J.updateCol o (-b) := rfl

/-- Column-`o` entry of `Dynamics.generalizedHomeostasisMatrix`. -/
@[simp, grind =] theorem generalizedHomeostasisMatrix_apply_same {R : Type*} [DecidableEq V] [Neg R]
    (J : Matrix V V R) (b : V → R) (o i : V) :
    generalizedHomeostasisMatrix J b o i o = - b i := by simp [generalizedHomeostasisMatrix]

/-- Off-`o` column entry of `Dynamics.generalizedHomeostasisMatrix`. -/
@[simp, grind =] theorem generalizedHomeostasisMatrix_apply_ne {R : Type*} [DecidableEq V] [Neg R]
    (J : Matrix V V R) (b : V → R) {o j : V} (hj : j ≠ o) (i : V) :
    generalizedHomeostasisMatrix J b o i j = J i j := by simp [generalizedHomeostasisMatrix, hj]

/-- Relating `(generalizedHomeostasisMatrix J b o).det` and `(J.updateCol o b).det`. -/
theorem det_generalizedHomeostasisMatrix_eq_neg_det_updateCol {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] (J : Matrix V V R) (b : V → R) (o : V) :
    (generalizedHomeostasisMatrix J b o).det = - (J.updateCol o b).det := by
  rw [generalizedHomeostasisMatrix_def, show (-b : V → R) = (-1 : R) • b from by ext i; simp,
    Matrix.det_updateCol_smul, neg_one_mul]

/-- **Cofactor expansion of the generalized homeostasis determinant**: for injective `ι : InIdx → V`
and `b` supported on `Set.range ι`, `(generalizedHomeostasisMatrix J b o).det` expands as a sum
over `m : InIdx` of `- Equiv.Perm.sign (Equiv.swap (ι m) o) * b (ι m) * det(H_{ι m, o})`. -/
theorem det_generalizedHomeostasisMatrix_eq_sum_partial {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] [Fintype InIdx]
    (J : Matrix V V R) (ι : InIdx → V) (b : V → R) (o : V)
    (hι : Function.Injective ι) (hb : ∀ j : V, j ∉ Set.range ι → b j = 0) :
    (generalizedHomeostasisMatrix J b o).det =
      ∑ m : InIdx, - (Equiv.Perm.sign (Equiv.swap (ι m) o) : R) * b (ι m) *
        (sisoHomeostasisMatrix J (ι m) o).det := by
  rw [det_generalizedHomeostasisMatrix_eq_neg_det_updateCol]
  let bm : InIdx → V → R := fun m j ↦ if j = ι m then b (ι m) else 0
  have hb_sum : b = ∑ m : InIdx, bm m := by
    ext j; rw [Finset.sum_apply]
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨m₀, rfl⟩ := hj
      rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by simp [bm, hι.ne hm.symm]) (by simp)]
      simp [bm]
    · rw [hb j hj, Finset.sum_eq_zero]
      intro m _; have hne : j ≠ ι m := fun h ↦ hj ⟨m, h.symm⟩; simp [bm, hne]
  let updateDet : (V → R) →ₗ[R] R :=
    { toFun := fun v ↦ (J.updateCol o v).det
      map_add' := Matrix.det_updateCol_add J o, map_smul' := Matrix.det_updateCol_smul J o }
  have hdet_sum : (J.updateCol o b).det = ∑ m : InIdx, (J.updateCol o (bm m)).det := by
    change updateDet b = ∑ m : InIdx, updateDet (bm m); rw [hb_sum, map_sum]
  rw [hdet_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cramer_updateCol_eq_sign_mul_sisoHomeostasisMatrix J (ι m) o (bm m) (fun j hj ↦ by
    simp [bm, hj]), show bm m (ι m) = b (ι m) by simp [bm]]
  ring

/-- Augmented SISO digraph on `Option V` with auxiliary vertex `none` (`⋆`), self-loop
`(none, none)`, input arcs `(none, some (ι m))`, and original arcs `(some u, some v)`. -/
def augmentedDigraph (G : Digraph V) (ι : InIdx → V) : Digraph (Option V) where
  Adj
    | none, none => True | none, some v => v ∈ Set.range ι
    | some _, none => False | some u, some v => G.Adj u v

/-- Definitional unfolding of `Dynamics.augmentedDigraph`. -/
lemma augmentedDigraph_def (G : Digraph V) (ι : InIdx → V) :
    augmentedDigraph G ι = ⟨fun r c ↦ match r, c with
      | none, none => True | none, some v => v ∈ Set.range ι
      | some _, none => False | some u, some v => G.Adj u v⟩ := rfl

/-- Self-loop adjacency at `none` in `Dynamics.augmentedDigraph`. -/
@[simp, grind =] theorem augmentedDigraph_adj_none_none (G : Digraph V) (ι : InIdx → V) :
    (augmentedDigraph G ι).Adj none none ↔ True := .rfl

/-- Outgoing adjacency from `none` to `some v` in `Dynamics.augmentedDigraph`. -/
@[simp, grind =] theorem augmentedDigraph_adj_none_some (G : Digraph V) (ι : InIdx → V) (v : V) :
    (augmentedDigraph G ι).Adj none (some v) ↔ v ∈ Set.range ι := .rfl

/-- Absence of incoming arcs from `some u` to `none` in `Dynamics.augmentedDigraph`. -/
@[simp, grind =] theorem augmentedDigraph_adj_some_none (G : Digraph V) (ι : InIdx → V) (u : V) :
    (augmentedDigraph G ι).Adj (some u) none ↔ False := .rfl

/-- Adjacency between original vertices `some u` and `some v` in `Dynamics.augmentedDigraph`. -/
@[simp, grind =] theorem augmentedDigraph_adj_some_some (G : Digraph V) (ι : InIdx → V) (u v : V) :
    (augmentedDigraph G ι).Adj (some u) (some v) ↔ G.Adj u v := .rfl

/-- Augmented `(Option V) × (Option V)` Jacobian with top-left `a`, lower-left `b`, top-right `0`,
and lower-right `J`. -/
def augmentedJacobian {R : Type*} [Zero R]
    (J : Matrix V V R) (a : R) (b : V → R) : Matrix (Option V) (Option V) R :=
  Matrix.of fun r c ↦ match r, c with
    | none, none => a | none, some _ => 0 | some i, none => b i | some i, some j => J i j

/-- Definitional unfolding of `Dynamics.augmentedJacobian`. -/
lemma augmentedJacobian_def {R : Type*} [Zero R] (J : Matrix V V R) (a : R) (b : V → R) :
    augmentedJacobian J a b = Matrix.of fun r c ↦ match r, c with
      | none, none => a | none, some _ => 0 | some i, none => b i | some i, some j => J i j := rfl

/-- Entry `(none, none)` of `Dynamics.augmentedJacobian`. -/
@[simp, grind =] theorem augmentedJacobian_apply_none_none {R : Type*} [Zero R]
    (J : Matrix V V R) (a : R) (b : V → R) : augmentedJacobian J a b none none = a := rfl

/-- Entry `(none, some j)` of `Dynamics.augmentedJacobian`. -/
@[simp, grind =] theorem augmentedJacobian_apply_none_some {R : Type*} [Zero R]
    (J : Matrix V V R) (a : R) (b : V → R) (j : V) :
    augmentedJacobian J a b none (some j) = 0 := rfl

/-- Entry `(some i, none)` of `Dynamics.augmentedJacobian`. -/
@[simp, grind =] theorem augmentedJacobian_apply_some_none {R : Type*} [Zero R]
    (J : Matrix V V R) (a : R) (b : V → R) (i : V) :
    augmentedJacobian J a b (some i) none = b i := rfl

/-- Entry `(some i, some j)` of `Dynamics.augmentedJacobian`. -/
@[simp, grind =] theorem augmentedJacobian_apply_some_some {R : Type*} [Zero R]
    (J : Matrix V V R) (a : R) (b : V → R) (i j : V) :
    augmentedJacobian J a b (some i) (some j) = J i j := rfl

/-- Embed `xStar : ℝ` and `X : EuclideanSpace ℝ V` into `EuclideanSpace ℝ (Option V)`. -/
def augState (xStar : ℝ) (X : EuclideanSpace ℝ V) : EuclideanSpace ℝ (Option V) :=
  WithLp.toLp 2 (fun r : Option V ↦ match r with | none => xStar | some v => X v)

/-- Definitional unfolding of `Dynamics.augState`. -/
lemma augState_def (xStar : ℝ) (X : EuclideanSpace ℝ V) :
    augState xStar X =
      WithLp.toLp 2 (fun r : Option V ↦ match r with | none => xStar | some v => X v) := rfl

/-- Auxiliary coordinate `none` of `Dynamics.augState`. -/
@[simp, grind =] theorem augState_apply_none (xStar : ℝ) (X : EuclideanSpace ℝ V) :
    augState xStar X none = xStar := by simp [augState]

/-- Original coordinate `some v` of `Dynamics.augState`. -/
@[simp, grind =] theorem augState_apply_some (xStar : ℝ) (X : EuclideanSpace ℝ V) (v : V) :
    augState xStar X (some v) = X v := by simp [augState]

/-- Augmented SISO vector field on `EuclideanSpace ℝ (Option V) × ℝ` with `dx_⋆/dt = I - x_⋆` and
`dx_j/dt = F_j(X, x_⋆)`. -/
def augmentedField (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V) :
    EuclideanSpace ℝ (Option V) × ℝ → EuclideanSpace ℝ (Option V) :=
  fun p ↦ WithLp.toLp 2 (fun r : Option V ↦ match r with
    | none => p.2 - p.1 none
    | some j => F (WithLp.toLp 2 (fun v : V ↦ p.1 (some v)), p.1 none) j)

/-- Definitional unfolding of `Dynamics.augmentedField`. -/
lemma augmentedField_def (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V) :
    augmentedField F = fun p ↦ WithLp.toLp 2 (fun r : Option V ↦ match r with
      | none => p.2 - p.1 none
      | some j => F (WithLp.toLp 2 (fun v : V ↦ p.1 (some v)), p.1 none) j) := rfl

/-- Auxiliary component `none` of `Dynamics.augmentedField`. -/
@[simp, grind =] theorem augmentedField_apply_none
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V) (z : EuclideanSpace ℝ (Option V)) (I : ℝ) :
    augmentedField F (z, I) none = I - z none := by simp [augmentedField]

/-- Original component `some j` of `Dynamics.augmentedField`. -/
@[simp, grind =] theorem augmentedField_apply_some
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V) (z : EuclideanSpace ℝ (Option V)) (I : ℝ)
    (j : V) :
    augmentedField F (z, I) (some j) =
      F (WithLp.toLp 2 (fun v : V ↦ z (some v)), z none) j := by simp [augmentedField]

end MISODefinitions

/-! ### Section 2: Augmented SISO Equivalence and Input Counterweight Block -/

section AugmentedEquivalence
variable {V InIdx : Type*}

private noncomputable def coordProj (W : Type*) (w : W) :
    EuclideanSpace ℝ W →L[ℝ] ℝ := PiLp.proj 2 (fun _ : W ↦ ℝ) w

private lemma augState_tail_eq (xStar : ℝ) (X : EuclideanSpace ℝ V) :
    WithLp.toLp 2 (fun v : V ↦ augState xStar X (some v)) = X := by ext v; simp

/-- **Equilibrium equivalence for the augmented SISO system**: `(augState xStar X₀, I₀)` is an
equilibrium of `augmentedField F` if and only if `xStar = I₀` and `F (X₀, I₀) = 0`. -/
theorem augmentedField_eq_zero_iff (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (xStar : ℝ) (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) :
    augmentedField F (augState xStar X₀, I₀) = 0 ↔ xStar = I₀ ∧ F (X₀, I₀) = 0 := by
  constructor
  · intro h
    have hnone : augmentedField F (augState xStar X₀, I₀) none = 0 := by rw [h]; rfl
    rw [augmentedField_apply_none, augState_apply_none, sub_eq_zero] at hnone
    refine ⟨hnone.symm, ?_⟩; ext j
    have hj : augmentedField F (augState xStar X₀, I₀) (some j) = 0 := by rw [h]; rfl
    rw [augmentedField_apply_some, augState_tail_eq, augState_apply_none, ← hnone] at hj; exact hj
  · rintro ⟨rfl, hF⟩; ext r; rcases r with _ | j
    · simp
    · rw [augmentedField_apply_some, augState_tail_eq, augState_apply_none, hF]; rfl

private noncomputable def augProjStarCLE [Fintype V] : EuclideanSpace ℝ (Option V) →L[ℝ] ℝ :=
  ({ toFun := fun z ↦ z none, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Option V) →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def augProjVecCLE [Fintype V] :
    EuclideanSpace ℝ (Option V) →L[ℝ] EuclideanSpace ℝ V :=
  ({ toFun := fun z ↦ WithLp.toLp 2 (fun v : V ↦ z (some v))
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Option V) →ₗ[ℝ] EuclideanSpace ℝ V).toContinuousLinearMap

private noncomputable def augLiftCLE [Fintype V] :
    (ℝ × EuclideanSpace ℝ V) →L[ℝ] EuclideanSpace ℝ (Option V) :=
  ({ toFun := fun p ↦ augState p.1 p.2
     map_add' := fun p q ↦ by ext r; rcases r with _ | j <;> simp
     map_smul' := fun c p ↦ by ext r; rcases r with _ | j <;> simp } :
    (ℝ × EuclideanSpace ℝ V) →ₗ[ℝ] EuclideanSpace ℝ (Option V)).toContinuousLinearMap

private lemma augProjStarCLE_apply [Fintype V] (z : EuclideanSpace ℝ (Option V)) :
    augProjStarCLE z = z none := rfl

private lemma augProjVecCLE_apply [Fintype V] (z : EuclideanSpace ℝ (Option V)) :
    augProjVecCLE z = WithLp.toLp 2 (fun v : V ↦ z (some v)) := rfl

private lemma augLiftCLE_apply [Fintype V] (p : ℝ × EuclideanSpace ℝ V) :
    augLiftCLE p = augState p.1 p.2 := rfl

private lemma hasStrictFDerivAt_augmentedField [Fintype V]
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
    {F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V}
    (hF' : HasStrictFDerivAt F F' (X₀, I₀)) :
    HasStrictFDerivAt (augmentedField F)
      ((augLiftCLE (V := V)).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Option V)) ℝ -
            (augProjStarCLE (V := V)).comp
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Option V)) ℝ)).prod
          (F'.comp
            (((augProjVecCLE (V := V)).comp
                (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Option V)) ℝ)).prod
              ((augProjStarCLE (V := V)).comp
                (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Option V)) ℝ))))))
      (augState I₀ X₀, I₀) := by
  let p₀ : EuclideanSpace ℝ (Option V) × ℝ := (augState I₀ X₀, I₀)
  have h1 := ContinuousLinearMap.hasStrictFDerivAt
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Option V)) ℝ -
      (augProjStarCLE (V := V)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Option V)) ℝ)) (x := p₀)
  have harg := ContinuousLinearMap.hasStrictFDerivAt
    (((augProjVecCLE (V := V)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Option V)) ℝ)).prod
      ((augProjStarCLE (V := V)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Option V)) ℝ))) (x := p₀)
  have harg_pt : (WithLp.toLp 2 (fun v : V ↦ (augState I₀ X₀) (some v)),
      (augState I₀ X₀) none) = (X₀, I₀) :=
    Prod.ext (augState_tail_eq I₀ X₀) (augState_apply_none I₀ X₀)
  have hcomp := (augLiftCLE (V := V)).hasStrictFDerivAt.comp p₀
    (h1.prodMk ((harg_pt ▸ hF').comp p₀ harg))
  convert hcomp using 1
  ext p r
  rcases r with _ | j
  · simp [augmentedField, augLiftCLE_apply, augProjStarCLE_apply, augProjVecCLE_apply]
  · simp [augmentedField, augLiftCLE_apply, augProjStarCLE_apply, augProjVecCLE_apply]

/-- At `(augState I₀ X₀, I₀)`, the spatial Jacobian of `augmentedField F` is
`augmentedJacobian (spatialJacobian F X₀ I₀) (-1) (inputSensitivity F X₀ I₀)`. -/
theorem spatialJacobian_augmentedField [Fintype V]
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
    (hDiff : ∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V,
      HasStrictFDerivAt F F' (X₀, I₀)) :
    spatialJacobian (augmentedField F) (augState I₀ X₀) I₀ =
      augmentedJacobian (spatialJacobian F X₀ I₀) (-1) (inputSensitivity F X₀ I₀) := by
  classical
  obtain ⟨F', hF'⟩ := hDiff
  have hinl : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Option V) ↦ (z, I₀))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Option V))).prod
        (0 : EuclideanSpace ℝ (Option V) →L[ℝ] ℝ)) (augState I₀ X₀) :=
    (hasStrictFDerivAt_id _).prodMk (hasStrictFDerivAt_const _ _)
  have hinlV : HasStrictFDerivAt (fun x : EuclideanSpace ℝ V ↦ (x, I₀))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).prod
        (0 : EuclideanSpace ℝ V →L[ℝ] ℝ)) X₀ :=
    (hasStrictFDerivAt_id _).prodMk (hasStrictFDerivAt_const _ _)
  have hinrI : HasStrictFDerivAt (fun t : ℝ ↦ (X₀, t))
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ V).prod (ContinuousLinearMap.id ℝ ℝ)) I₀ :=
    (hasStrictFDerivAt_const _ _).prodMk (hasStrictFDerivAt_id _)
  have hAugX := (hasStrictFDerivAt_augmentedField hF').comp (augState I₀ X₀) hinl
  have hFX := hF'.comp X₀ hinlV
  have hFI := hF'.comp I₀ hinrI
  ext r c; rw [spatialJacobian_apply]
  have hf0 : (fun z : EuclideanSpace ℝ (Option V) ↦ (augmentedField F (z, I₀)).ofLp r) =
      (fun z ↦ coordProj (Option V) r (augmentedField F (z, I₀))) := rfl
  rw [hf0,
    ((coordProj (Option V) r).hasStrictFDerivAt.comp (augState I₀ X₀) hAugX).hasFDerivAt.fderiv]
  rcases r with _ | i <;> rcases c with _ | j
  · simp [coordProj, augLiftCLE_apply, augProjStarCLE_apply]
  · simp [coordProj, augLiftCLE_apply, augProjStarCLE_apply]
  · have hsens : inputSensitivity F X₀ I₀ i = (F' (0, 1)).ofLp i := by
      rw [inputSensitivity_apply]
      have hfI : (fun t : ℝ ↦ (F (X₀, t)).ofLp i) = (fun t ↦ coordProj V i (F (X₀, t))) := rfl
      rw [hfI]; exact ((coordProj V i).hasStrictFDerivAt.comp I₀ hFI).hasFDerivAt.hasDerivAt.deriv
    have hvec0 : augProjVecCLE (EuclideanSpace.basisFun (Option V) ℝ none) = 0 := by
      ext v; simp [augProjVecCLE_apply]
    have hstar0 : augProjStarCLE (EuclideanSpace.basisFun (Option V) ℝ none) = 1 := by
      simp [augProjStarCLE_apply]
    rw [augmentedJacobian_apply_some_none, hsens, ContinuousLinearMap.comp_apply]
    change (augLiftCLE
      (- augProjStarCLE (EuclideanSpace.basisFun (Option V) ℝ none),
        F' (augProjVecCLE (EuclideanSpace.basisFun (Option V) ℝ none),
          augProjStarCLE (EuclideanSpace.basisFun (Option V) ℝ none)))).ofLp (some i) =
      (F' (0, 1)).ofLp i
    rw [hvec0, hstar0]; rfl
  · have hjac : spatialJacobian F X₀ I₀ i j = (F' (EuclideanSpace.basisFun V ℝ j, 0)).ofLp i := by
      rw [spatialJacobian_apply]
      have hfV : (fun x : EuclideanSpace ℝ V ↦ (F (x, I₀)).ofLp i) =
          (fun x ↦ coordProj V i (F (x, I₀))) := rfl
      rw [hfV, ((coordProj V i).hasStrictFDerivAt.comp X₀ hFX).hasFDerivAt.fderiv]; rfl
    have hvecj : augProjVecCLE (EuclideanSpace.basisFun (Option V) ℝ (some j)) =
        EuclideanSpace.basisFun V ℝ j := by
      ext v; simp [augProjVecCLE_apply, EuclideanSpace.basisFun_apply]
    have hstarj : augProjStarCLE (EuclideanSpace.basisFun (Option V) ℝ (some j)) = 0 := by
      simp [augProjStarCLE_apply]
    rw [augmentedJacobian_apply_some_some, hjac, ContinuousLinearMap.comp_apply]
    change (augLiftCLE
      (- augProjStarCLE (EuclideanSpace.basisFun (Option V) ℝ (some j)),
        F' (augProjVecCLE (EuclideanSpace.basisFun (Option V) ℝ (some j)),
          augProjStarCLE (EuclideanSpace.basisFun (Option V) ℝ (some j))))).ofLp (some i) =
      (F' (EuclideanSpace.basisFun V ℝ j, 0)).ofLp i
    rw [hvecj, hstarj]; rfl

/-- **Admissibility of the augmented SISO vector field**: if `F` is admissible at `(X₀, I₀)` for
`(G, ι)`, then `augmentedField F` is SISO-admissible at `(augState I₀ X₀, I₀)` for
`(augmentedDigraph G ι, none)`. -/
theorem isAdmissibleSISO_augmentedField [Fintype V]
    {G : Digraph V} {ι : InIdx → V} {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
    (hEq : F (X₀, I₀) = 0)
    (hDiff : ∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V,
      HasStrictFDerivAt F F' (X₀, I₀))
    (hComp : IsMatrixCompatible G (spatialJacobian F X₀ I₀))
    (hSens : ∀ j : V, j ∉ Set.range ι → inputSensitivity F X₀ I₀ j = 0) :
    IsAdmissibleSISO (augmentedDigraph G ι) none (augmentedField F) (augState I₀ X₀) I₀ := by
  refine ⟨(augmentedField_eq_zero_iff F I₀ X₀ I₀).mpr ⟨rfl, hEq⟩, ?_, ?_, ?_⟩
  · obtain ⟨F', hF'⟩ := hDiff; exact ⟨_, hasStrictFDerivAt_augmentedField hF'⟩
  · rw [spatialJacobian_augmentedField hDiff]; intro r c hne hnadj
    rcases r with _ | i <;> rcases c with _ | j
    · exact absurd rfl hne
    · exact augmentedJacobian_apply_none_some _ _ _ j
    · exact hSens i (by simpa using hnadj)
    · exact hComp i j (fun h ↦ hne (congrArg some h)) (by simpa using hnadj)
  · intro w hw; rcases w with _ | j
    · exact absurd rfl hw
    · rw [inputSensitivity_apply]
      have hconst : (fun I : ℝ ↦ augmentedField F (augState I₀ X₀, I) (some j)) =
          fun _ : ℝ ↦ F (WithLp.toLp 2 (fun v : V ↦ augState I₀ X₀ (some v)),
            augState I₀ X₀ none) j := rfl
      rw [hconst, deriv_const]

private lemma hasEigenvalue_of_mulVec {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W ℂ) (ν : ℂ) (u : W → ℂ) (hu0 : u ≠ 0) (hmul : M *ᵥ u = ν • u) :
    Module.End.HasEigenvalue M.toLin' ν := by
  rw [Module.End.hasEigenvalue_iff]; intro hbot
  have hmem : u ∈ Module.End.eigenspace M.toLin' ν :=
    (Module.End.mem_eigenspace_iff).mpr (by simpa [Matrix.mulVecLin_apply] using hmul)
  rw [hbot] at hmem; exact hu0 hmem

/-- Spectrum characterization for `Dynamics.augmentedJacobian`: `μ` is an eigenvalue of
`augmentedJacobian J a b` over `ℂ` if and only if `μ = a` or `μ` is an eigenvalue of `J`. -/
theorem hasEigenvalue_augmentedJacobian_iff [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (a : ℝ) (b : V → ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        ((augmentedJacobian J a b).map (algebraMap ℝ ℂ)).toLin' μ ↔
      μ = (a : ℂ) ∨
        Module.End.HasEigenvalue (J.map (algebraMap ℝ ℂ)).toLin' μ := by
  let Ac : Matrix (Option V) (Option V) ℂ := (augmentedJacobian J a b).map (algebraMap ℝ ℂ)
  let Jc : Matrix V V ℂ := J.map (algebraMap ℝ ℂ)
  let bc : V → ℂ := fun i ↦ (b i : ℂ)
  have hAc : ∀ (v : Option V → ℂ),
      (Ac *ᵥ v) none = (a : ℂ) * v none ∧
      ∀ i : V, (Ac *ᵥ v) (some i) = bc i * v none + (Jc *ᵥ (fun j ↦ v (some j))) i := fun v ↦
    ⟨by rw [Matrix.mulVec, dotProduct, Fintype.sum_option]; simp [Ac],
     fun i ↦ by rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
                simp [Ac, Jc, bc, Matrix.mulVec, dotProduct]⟩
  have hLift : ∀ ν : ℂ, Module.End.HasEigenvalue Jc.toLin' ν →
      Module.End.HasEigenvalue Ac.toLin' ν := by
    intro ν hν; rw [Module.End.hasEigenvalue_iff] at hν
    obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
    rw [Module.End.mem_eigenspace_iff] at hw_mem
    have hJmul : Jc *ᵥ w = ν • w := by simpa [Jc, Matrix.mulVecLin_apply] using hw_mem
    let v : Option V → ℂ := fun r ↦ match r with | none => 0 | some j => w j
    refine hasEigenvalue_of_mulVec Ac ν v
      (fun h ↦ hw0 (funext fun j ↦ congrFun h (some j))) (funext fun r ↦ ?_)
    rcases r with _ | i
    · simp [(hAc v).1, v]
    · have hi := (hAc v).2 i
      have hwi : (Jc *ᵥ (fun j ↦ v (some j))) i = ν * w i := by simpa [v] using congrFun hJmul i
      simpa [v, hwi] using hi
  constructor
  · intro hμ; rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hmul : Ac *ᵥ v = μ • v := by simpa [Ac, Matrix.mulVecLin_apply] using hv_mem
    by_cases hμa : μ = (a : ℂ)
    · exact Or.inl hμa
    · right
      have hv_none : v none = 0 := by
        have h0 := (hAc v).1; rw [hmul, Pi.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp (by rw [sub_mul, h0, sub_self] :
          (μ - (a : ℂ)) * v none = 0)).resolve_left (sub_ne_zero.mpr hμa)
      let w : V → ℂ := fun j ↦ v (some j)
      have hw0 : w ≠ 0 := fun hw ↦ hv0 (funext fun r ↦ by
        rcases r with _ | j; exacts [hv_none, congrFun hw j])
      refine hasEigenvalue_of_mulVec Jc μ w hw0 (funext fun i ↦ ?_)
      have hi := (hAc v).2 i
      rw [hmul, Pi.smul_apply, smul_eq_mul, hv_none, mul_zero, zero_add] at hi; exact hi.symm
  · rintro (rfl | hμJ)
    · by_cases haJ : Module.End.HasEigenvalue Jc.toLin' (a : ℂ)
      · exact hLift (a : ℂ) haJ
      · let M : Matrix V V ℂ := Jc - (a : ℂ) • (1 : Matrix V V ℂ)
        have hMdet : M.det ≠ 0 := fun hdet ↦ by
          obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
          have hJmul : Jc *ᵥ w = (a : ℂ) • w := funext fun i ↦ by
            have hi := congrFun hw i
            simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
            exact hi
          exact haJ (hasEigenvalue_of_mulVec Jc (a : ℂ) w hw0 hJmul)
        let w : V → ℂ := - (M⁻¹ *ᵥ bc)
        have hMw : M *ᵥ w = - bc := by
          dsimp only [w]
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet), Matrix.one_mulVec]
        let v : Option V → ℂ := fun r ↦ match r with | none => 1 | some j => w j
        refine hasEigenvalue_of_mulVec Ac (a : ℂ) v
          (fun h ↦ one_ne_zero (congrFun h none)) (funext fun r ↦ ?_)
        rcases r with _ | i
        · simp [(hAc v).1, v]
        · have hi := (hAc v).2 i; have hMi := congrFun hMw i
          simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hMi
          have hJwi : (Jc *ᵥ (fun j ↦ v (some j))) i = (a : ℂ) * w i - bc i := by
            change (Jc *ᵥ w) i = (a : ℂ) * w i - bc i; linear_combination hMi
          rw [hi, hJwi]; simp [v]
    · exact hLift μ hμJ

/-- **Linear stability equivalence for the augmented Jacobian**: `augmentedJacobian J (-1) b` is
linearly stable if and only if `J` is linearly stable. -/
theorem isLinearlyStableMatrix_augmentedJacobian_iff [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (b : V → ℝ) :
    IsLinearlyStableMatrix (augmentedJacobian J (-1) b) ↔ IsLinearlyStableMatrix J := by
  simp only [isLinearlyStableMatrix_iff, hasEigenvalue_augmentedJacobian_iff]
  refine ⟨fun h μ hμ ↦ h μ (Or.inr hμ), fun h μ hμ ↦ ?_⟩
  rcases hμ with rfl | hμ; · norm_num
  · exact h μ hμ

/-- Canonical equivalence `V ≃ {w : Option V // w ≠ none}` sending `v` to `some v`. -/
def optionSomeEquiv : V ≃ {w : Option V // w ≠ none} where
  toFun v := ⟨some v, Option.some_ne_none v⟩
  invFun w := Option.get w.val (Option.ne_none_iff_isSome.mp w.property)
  left_inv _ := rfl
  right_inv w := by rcases w with ⟨_ | v, hw⟩; exacts [absurd rfl hw, rfl]

/-- Definitional unfolding of `Dynamics.optionSomeEquiv`. -/
lemma optionSomeEquiv_def :
    (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}) =
      { toFun := fun v ↦ ⟨some v, Option.some_ne_none v⟩
        invFun := fun w ↦ Option.get w.val (Option.ne_none_iff_isSome.mp w.property)
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ by rcases w with ⟨_ | v, hw⟩; exacts [absurd rfl hw, rfl] } := rfl

/-- Evaluation of `Dynamics.optionSomeEquiv`. -/
@[simp, grind =] theorem optionSomeEquiv_apply (v : V) :
    (optionSomeEquiv v : Option V) = some v := rfl

/-- Evaluation of `(Dynamics.optionSomeEquiv).symm` at `some v`. -/
@[simp, grind =] theorem optionSomeEquiv_symm_some (v : V) (h : some v ≠ (none : Option V)) :
    (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}).symm ⟨some v, h⟩ = v := rfl

/-- **Exact determinant identity for the augmented SISO homeostasis matrix**:
`(sisoHomeostasisMatrix (augmentedJacobian J a b) none (some o)).det =
- (generalizedHomeostasisMatrix J b o).det`. -/
theorem det_sisoHomeostasisMatrix_augmentedJacobian {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] (J : Matrix V V R) (a : R) (b : V → R) (o : V) :
    (sisoHomeostasisMatrix (augmentedJacobian J a b) none (some o)).det =
      - (generalizedHomeostasisMatrix J b o).det := by
  rw [det_generalizedHomeostasisMatrix_eq_neg_det_updateCol, neg_neg]
  have hsub :
      (sisoHomeostasisMatrix (augmentedJacobian J a b) none (some o)).submatrix
          (optionSomeEquiv : V ≃ {w : Option V // w ≠ none})
          (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}) =
        J.updateCol o b := by
    ext r c
    simp only [Matrix.submatrix_apply, sisoHomeostasisMatrix_apply, optionSomeEquiv_apply]
    by_cases hco : c = o
    · subst hco; simp
    · have hsw : Equiv.swap (none : Option V) (some o) (some c) = some c :=
        Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none c) ((Option.some_injective V).ne hco)
      simp [hsw, hco]
  rw [← hsub, Matrix.det_submatrix_equiv_self]

/-- Reindexing `sisoHomeostasisRect (augmentedJacobian J a b) none (some o)` by `optionSomeEquiv`
and `e : V ≃ {w : Option V // w ≠ some o}` yields
`- Equiv.Perm.sign ((e.trans (sisoColEquiv none (some o))).trans optionSomeEquiv.symm) *
det (generalizedHomeostasisMatrix J b o)`. -/
theorem det_sisoHomeostasisRect_augmentedJacobian_eq_sign_mul {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V]
    (J : Matrix V V R) (a : R) (b : V → R) (o : V) (e : V ≃ {w : Option V // w ≠ some o}) :
    ((sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix
        (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}) e).det =
      - (Equiv.Perm.sign
          ((e.trans (sisoColEquiv (none : Option V) (some o))).trans
            (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}).symm) : R) *
        (generalizedHomeostasisMatrix J b o).det := by
  let e' : {w : Option V // w ≠ none} ≃ {w : Option V // w ≠ some o} :=
    (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}).symm.trans e
  have hsub :
      (sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix
          (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}) e =
        ((sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix id e').submatrix
          (optionSomeEquiv : V ≃ {w : Option V // w ≠ none})
          (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}) := by ext r c; simp [e']
  rw [hsub, Matrix.det_submatrix_equiv_self,
    det_sisoHomeostasisRect_eq_sign_mul (augmentedJacobian J a b) none (some o) e',
    det_sisoHomeostasisMatrix_augmentedJacobian]
  let p₁ : Equiv.Perm {w : Option V // w ≠ none} :=
    e'.trans (sisoColEquiv (none : Option V) (some o))
  let p₂ : Equiv.Perm V :=
    (e.trans (sisoColEquiv (none : Option V) (some o))).trans
      (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}).symm
  have hp : p₁ = (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}).permCongr p₂ := by
    ext x; rcases x with ⟨_ | v, hv⟩
    · exact absurd rfl hv
    · simp [p₁, p₂, e']
  have hsign : Equiv.Perm.sign p₁ = Equiv.Perm.sign p₂ := by rw [hp, Equiv.Perm.sign_permCongr]
  rw [show e'.trans (sisoColEquiv (none : Option V) (some o)) = p₁ from rfl, hsign]; ring

/-- Sign-unit variant of `Dynamics.det_sisoHomeostasisRect_augmentedJacobian_eq_sign_mul`. -/
theorem det_sisoHomeostasisRect_augmentedJacobian_eq_pm_mul {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V]
    (J : Matrix V V R) (a : R) (b : V → R) (o : V) (e : V ≃ {w : Option V // w ≠ some o}) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix
          (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}) e).det =
        ε * (generalizedHomeostasisMatrix J b o).det := by
  let u := - Equiv.Perm.sign
    ((e.trans (sisoColEquiv (none : Option V) (some o))).trans
      (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}).symm)
  refine ⟨(u : ℤ), (Int.units_eq_one_or u).imp (congrArg Units.val) (congrArg Units.val), ?_⟩
  rw [det_sisoHomeostasisRect_augmentedJacobian_eq_sign_mul]; simp [u]

/-- Order-preserving column bijection `Fin (n + 1) ≃ {w : Option V // w ≠ some o}` placing
`none` at index `0` followed by `V \ {o}` in `π`-order when `π o = Fin.last n`. -/
def orderedAugColEquiv {n : ℕ} (π : V ≃ Fin (n + 1)) (o : V) (ho : π o = Fin.last n) :
    Fin (n + 1) ≃ {w : Option V // w ≠ some o} where
  toFun := Fin.cases (motive := fun _ ↦ {w : Option V // w ≠ some o})
    ⟨none, (Option.some_ne_none o).symm⟩ fun j ↦
      ⟨some (π.symm j.castSucc), fun h ↦ by
        have h1 : π (π.symm j.castSucc) = π o := congrArg π (Option.some.inj h)
        rw [π.apply_symm_apply, ho] at h1; exact (Fin.castSucc_lt_last j).ne h1⟩
  invFun w := match w with
    | ⟨none, _⟩ => 0
    | ⟨some v, hv⟩ =>
      have hne : π v ≠ Fin.last n := fun h ↦ hv (congrArg some (π.injective (h.trans ho.symm)))
      (Fin.castPred (π v) hne).succ
  left_inv k := by
    induction k using Fin.cases with
    | zero => rfl
    | succ j => dsimp only; rw [Fin.cases_succ]; exact Fin.ext (by simp)
  right_inv w := by
    rcases w with ⟨_ | v, hv⟩
    · rfl
    · dsimp only; rw [Fin.cases_succ]; exact Subtype.ext (by simp)

/-- Definitional unfolding of `Dynamics.orderedAugColEquiv`. -/
lemma orderedAugColEquiv_def {n : ℕ} (π : V ≃ Fin (n + 1)) (o : V) (ho : π o = Fin.last n) :
    orderedAugColEquiv π o ho =
      { toFun := Fin.cases (motive := fun _ ↦ {w : Option V // w ≠ some o})
          ⟨none, (Option.some_ne_none o).symm⟩ fun j ↦
            ⟨some (π.symm j.castSucc), fun h ↦ by
              have h1 : π (π.symm j.castSucc) = π o := congrArg π (Option.some.inj h)
              rw [π.apply_symm_apply, ho] at h1; exact (Fin.castSucc_lt_last j).ne h1⟩
        invFun := fun w ↦ match w with
          | ⟨none, _⟩ => 0
          | ⟨some v, hv⟩ =>
            have hne : π v ≠ Fin.last n :=
              fun h ↦ hv (congrArg some (π.injective (h.trans ho.symm)))
            (Fin.castPred (π v) hne).succ
        left_inv := fun k ↦ by
          induction k using Fin.cases with
          | zero => rfl
          | succ j => dsimp only; rw [Fin.cases_succ]; exact Fin.ext (by simp)
        right_inv := fun w ↦ by
          rcases w with ⟨_ | v, hv⟩
          · rfl
          · dsimp only; rw [Fin.cases_succ]; exact Subtype.ext (by simp) } := rfl

/-- Evaluation of `Dynamics.orderedAugColEquiv` at `0`. -/
@[simp, grind =] theorem orderedAugColEquiv_zero {n : ℕ}
    (π : V ≃ Fin (n + 1)) (o : V) (ho : π o = Fin.last n) :
    (orderedAugColEquiv π o ho 0 : Option V) = none := rfl

/-- Evaluation of `Dynamics.orderedAugColEquiv` at `j.succ`. -/
@[simp, grind =] theorem orderedAugColEquiv_succ {n : ℕ}
    (π : V ≃ Fin (n + 1)) (o : V) (ho : π o = Fin.last n) (j : Fin n) :
    (orderedAugColEquiv π o ho j.succ : Option V) = some (π.symm j.castSucc) := rfl

/-- **Exact `(-1) ^ Fintype.card V` determinant identity when `o` is ordered last**: ordering `V`
via `π : V ≃ Fin (n + 1)` with `π o = Fin.last n`, `det(H^⋄) = (-1) ^ Fintype.card V *
det(generalizedHomeostasisMatrix J b o)`. -/
theorem det_sisoHomeostasisRect_augmentedJacobian_ordered_last {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] {n : ℕ}
    (J : Matrix V V R) (a : R) (b : V → R) (o : V) (π : V ≃ Fin (n + 1)) (ho : π o = Fin.last n) :
    ((sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix
        (π.symm.trans (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}))
        (orderedAugColEquiv π o ho)).det =
      (-1 : R) ^ Fintype.card V * (generalizedHomeostasisMatrix J b o).det := by
  let e : V ≃ {w : Option V // w ≠ some o} := π.trans (orderedAugColEquiv π o ho)
  have hsub :
      (sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix
          (π.symm.trans (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}))
          (orderedAugColEquiv π o ho) =
        ((sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix
          (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}) e).submatrix π.symm π.symm := by
    ext i j; simp [e]
  rw [hsub, Matrix.det_submatrix_equiv_self,
    det_sisoHomeostasisRect_augmentedJacobian_eq_sign_mul J a b o e]
  let σV : Equiv.Perm V :=
    (e.trans (sisoColEquiv (none : Option V) (some o))).trans
      (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}).symm
  let σF : Equiv.Perm (Fin (n + 1)) := π.permCongr σV
  have hσF : σF = (finRotate (n + 1)).symm := by
    apply Equiv.ext; intro k
    induction k using Fin.cases with
    | zero =>
      have h0 : (sisoColEquiv (none : Option V) (some o)) (orderedAugColEquiv π o ho 0) =
          ⟨some o, Option.some_ne_none o⟩ := Subtype.ext (by simp)
      dsimp only [σF, σV, e, Equiv.permCongr_apply, Equiv.trans_apply]
      rw [π.apply_symm_apply, h0, optionSomeEquiv_symm_some, ho]; rfl
    | succ j =>
      have hne_o : π.symm j.castSucc ≠ o := fun h ↦ by
        have h1 : π (π.symm j.castSucc) = π o := congrArg π h
        rw [π.apply_symm_apply, ho] at h1; exact (Fin.castSucc_lt_last j).ne h1
      have hsw : Equiv.swap (none : Option V) (some o) (some (π.symm j.castSucc)) =
          some (π.symm j.castSucc) :=
        Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) ((Option.some_injective V).ne hne_o)
      have hj : (sisoColEquiv (none : Option V) (some o)) (orderedAugColEquiv π o ho j.succ) =
          ⟨some (π.symm j.castSucc), Option.some_ne_none _⟩ := Subtype.ext (by simp [hsw])
      dsimp only [σF, σV, e, Equiv.permCongr_apply, Equiv.trans_apply]
      have hrot : finRotate (n + 1) j.castSucc = j.succ := by
        simp
      rw [π.apply_symm_apply, hj, optionSomeEquiv_symm_some, π.apply_symm_apply,
        eq_comm, Equiv.symm_apply_eq, hrot]
  have hsignV : Equiv.Perm.sign σV = (-1) ^ n := by
    rw [← Equiv.Perm.sign_permCongr π σV]; change Equiv.Perm.sign σF = (-1) ^ n
    rw [hσF, Equiv.Perm.sign_symm, ← Fin.cycleRange_last, Fin.sign_cycleRange]; simp
  have hcard : Fintype.card V = n + 1 := by rw [Fintype.card_congr π, Fintype.card_fin]
  change - (Equiv.Perm.sign σV : R) * (generalizedHomeostasisMatrix J b o).det = _
  rw [hsignV, hcard]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]; ring

/-- Formal Jacobian matrix of `G` with coefficients in any commutative ring `R`. -/
noncomputable def formalJacobianOver (R : Type*) [CommRing R] [DecidableEq V]
    (G : Digraph V) : Matrix V V (MvPolynomial (FormalEntryVar G) R) := by
  classical
  exact Matrix.of fun i j ↦ if h : i = j ∨ G.Adj j i then MvPolynomial.X ⟨(i, j), h⟩ else 0

/-- Definitional unfolding of `Dynamics.formalJacobianOver`. -/
lemma formalJacobianOver_def (R : Type*) [CommRing R] [DecidableEq V] (G : Digraph V) :
    formalJacobianOver R G =
      Matrix.of fun i j ↦ by
        classical
        exact if h : i = j ∨ G.Adj j i then MvPolynomial.X ⟨(i, j), h⟩ else 0 := rfl

/-- Entry formula for `Dynamics.formalJacobianOver` when `i = j ∨ G.Adj j i`. -/
@[simp, grind =] theorem formalJacobianOver_apply_pos (R : Type*) [CommRing R] [DecidableEq V]
    (G : Digraph V) {i j : V} (h : i = j ∨ G.Adj j i) :
    formalJacobianOver R G i j = MvPolynomial.X ⟨(i, j), h⟩ := by
  classical
  simp [formalJacobianOver, h]

/-- Entry formula for `Dynamics.formalJacobianOver` when `¬ (i = j ∨ G.Adj j i)`. -/
@[simp, grind =] theorem formalJacobianOver_apply_neg (R : Type*) [CommRing R] [DecidableEq V]
    (G : Digraph V) {i j : V} (h : ¬ (i = j ∨ G.Adj j i)) :
    formalJacobianOver R G i j = 0 := by
  classical
  simp [formalJacobianOver, h]

/-- Over `ℤ`, `Dynamics.formalJacobianOver ℤ G` coincides with `Dynamics.formalJacobian G`. -/
theorem formalJacobianOver_int_eq [DecidableEq V] (G : Digraph V) :
    formalJacobianOver ℤ G = formalJacobian G := by
  classical
  ext i j
  by_cases h : i = j ∨ G.Adj j i
  · rw [formalJacobianOver_apply_pos _ _ h, formalJacobian_apply_pos _ h]
  · rw [formalJacobianOver_apply_neg _ _ h, formalJacobian_apply_neg _ h]

/-- **Formal polynomial counterpart of `Dynamics.det_sisoHomeostasisMatrix_augmentedJacobian`**:
over `MvPolynomial (FormalEntryVar (augmentedDigraph G ι)) R`, the SISO homeostasis determinant of
`formalJacobianOver R (augmentedDigraph G ι)` equals
`- det(generalizedHomeostasisMatrix J_aug b_aug o)`. -/
theorem det_sisoHomeostasisMatrix_formalJacobian_augmentedDigraph {R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V] (G : Digraph V) (ι : InIdx → V) (o : V) :
    let J_aug : Matrix V V (MvPolynomial (FormalEntryVar (augmentedDigraph G ι)) R) :=
      Matrix.of fun i j ↦ by
        classical
        exact if h : i = j ∨ G.Adj j i then
          MvPolynomial.X ⟨(some i, some j), by
            rcases h with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr ((augmentedDigraph_adj_some_some G ι j i).mpr hadj)⟩
        else 0
    let b_aug : V → MvPolynomial (FormalEntryVar (augmentedDigraph G ι)) R := fun i ↦ by
      classical
      exact if h : i ∈ Set.range ι then
        MvPolynomial.X ⟨(some i, none), Or.inr ((augmentedDigraph_adj_none_some G ι i).mpr h)⟩
      else 0
    (sisoHomeostasisMatrix (formalJacobianOver R (augmentedDigraph G ι)) none (some o)).det =
      - (generalizedHomeostasisMatrix J_aug b_aug o).det := by
  classical
  intro J_aug b_aug
  let a_aug : MvPolynomial (FormalEntryVar (augmentedDigraph G ι)) R :=
    MvPolynomial.X ⟨(none, none), Or.inl rfl⟩
  have hmat : formalJacobianOver R (augmentedDigraph G ι) =
      augmentedJacobian J_aug a_aug b_aug := by
    ext r c
    rcases r with _ | i <;> rcases c with _ | j
    · rw [formalJacobianOver_apply_pos R _ (Or.inl rfl), augmentedJacobian_apply_none_none]
    · have hn : ¬ ((none : Option V) = some j ∨ (augmentedDigraph G ι).Adj (some j) none) := by
        rintro (h | h)
        · exact (Option.some_ne_none j).symm h
        · exact (augmentedDigraph_adj_some_none G ι j).mp h
      rw [formalJacobianOver_apply_neg R _ hn, augmentedJacobian_apply_none_some]
    · dsimp only [b_aug, augmentedJacobian_apply_some_none]
      by_cases hi : i ∈ Set.range ι
      · have hi' : (some i : Option V) = none ∨ (augmentedDigraph G ι).Adj none (some i) :=
          Or.inr ((augmentedDigraph_adj_none_some G ι i).mpr hi)
        rw [formalJacobianOver_apply_pos R _ hi', dite_eq_left hi]
      · have hi' : ¬ ((some i : Option V) = none ∨ (augmentedDigraph G ι).Adj none (some i)) := by
          rintro (h | h); · exact Option.some_ne_none i h
          · exact hi ((augmentedDigraph_adj_none_some G ι i).mp h)
        rw [formalJacobianOver_apply_neg R _ hi', dite_eq_right hi]
    · dsimp only [J_aug, Matrix.of_apply, augmentedJacobian_apply_some_some]
      by_cases hij : i = j ∨ G.Adj j i
      · have hij' : (some i : Option V) = some j ∨
            (augmentedDigraph G ι).Adj (some j) (some i) := by
          rcases hij with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((augmentedDigraph_adj_some_some G ι j i).mpr hadj)
        rw [formalJacobianOver_apply_pos R _ hij', dite_eq_left hij]
      · have hij' : ¬ ((some i : Option V) = some j ∨
            (augmentedDigraph G ι).Adj (some j) (some i)) := by
          rintro (heq | hadj); · exact hij (Or.inl (Option.some.inj heq))
          · exact hij (Or.inr ((augmentedDigraph_adj_some_some G ι j i).mp hadj))
        rw [formalJacobianOver_apply_neg R _ hij', dite_eq_right hij]
  rw [hmat]
  exact det_sisoHomeostasisMatrix_augmentedJacobian J_aug a_aug b_aug o

/-- Every outgoing arc from `none` in `augmentedDigraph G ι` has head `none` or `some (ι m)`. -/
theorem augmentedDigraph_adj_none_iff (G : Digraph V) (ι : InIdx → V) (w : Option V) :
    (augmentedDigraph G ι).Adj none w ↔ w = none ∨ ∃ m : InIdx, w = some (ι m) := by
  rcases w with _ | v
  · simp
  · simp only [augmentedDigraph_adj_none_some, Set.mem_range, reduceCtorEq,
      Option.some.injEq, false_or]
    exact exists_congr fun m ↦ eq_comm

/-- If every input node `ι m` reaches `o` in `G`, then every `some (ι m)` belongs to
`coreVertexSet (augmentedDigraph G ι) none (some o)`. -/
theorem some_input_mem_coreVertexSet_augmentedDigraph
    (G : Digraph V) (ι : InIdx → V) (o : V)
    (hdown : ∀ m : InIdx, IsDownstream G (ι m) o) (m : InIdx) :
    some (ι m) ∈ coreVertexSet (augmentedDigraph G ι) none (some o) := by
  refine ⟨isDownstream_of_adj ((augmentedDigraph_adj_none_some G ι (ι m)).mpr ⟨m, rfl⟩), ?_⟩
  change IsDownstream (augmentedDigraph G ι) (some (ι m)) (some o)
  rw [isDownstream_iff]
  exact (hdown m).lift some fun _ _ h ↦ (augmentedDigraph_adj_some_some G ι _ _).mpr h

/-- If `IsDownstream G (ι m) o`, then there exists a `(none, some o)`-simple path in
`augmentedDigraph G ι` starting with `none :: some (ι m) :: rest`. -/
theorem exists_isIOPath_augmentedDigraph_head_tail
    (G : Digraph V) (ι : InIdx → V) (o : V) (m : InIdx) (hdown : IsDownstream G (ι m) o) :
    ∃ rest : List (Option V),
      IsIOPath (augmentedDigraph G ι) none (some o) (none :: some (ι m) :: rest) := by
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hdown
  obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
  let P := q.vertices
  have hne : P ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ (ι m) o q
  have hnd : P.Nodup := (TauCeti.ArrowWalk.isPath_def q).mp hq
  have hch : P.IsChain G.Adj := Digraph.isChain_vertices q
  have hhd : P.head? = some (ι m) := @Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ (ι m) o q
  have hlt : P.getLast? = some o := q.vertices_getLast?
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hhd
  refine ⟨t.map some, ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, ?_, ?_⟩, by simp⟩
  · have hmap_nd : (P.map some).Nodup := List.Nodup.map (Option.some_injective V) hnd
    have hnone_not : (none : Option V) ∉ P.map some := by simp
    simpa [ht] using List.nodup_cons.mpr ⟨hnone_not, hmap_nd⟩
  · have hmap_ch : (P.map some).IsChain (augmentedDigraph G ι).Adj := by
      rw [List.isChain_map]
      exact List.IsChain.imp (fun _ _ h ↦ (augmentedDigraph_adj_some_some G ι _ _).mpr h) hch
    rw [ht, List.map_cons] at hmap_ch
    exact List.isChain_cons_cons.mpr
      ⟨(augmentedDigraph_adj_none_some G ι (ι m)).mpr ⟨m, rfl⟩, hmap_ch⟩
  · rfl
  · have hmap_ne : P.map some ≠ [] := by simpa using hne
    have hlast_map : (P.map some).getLast? = some (some o) := by rw [List.getLast?_map, hlt]; rfl
    simpa [ht, List.getLast?_cons_of_ne_nil hmap_ne] using hlast_map

/-- **Input counterweight placement**: if `∀ m, IsDownstream G (ι m) o`, then for any super-simple
node `ρ₁ ≠ none` of `(augmentedDigraph G ι, none, some o)` and any `m : InIdx`, there is a
`(none, some o)`-simple path `S` starting with `none, some (ι m)` along which either
`some (ι m) = ρ₁` or `some (ι m)` lies strictly between `none` and `ρ₁`. -/
theorem input_eq_or_between_of_isSuperSimpleNode_augmentedDigraph [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (o : V) (hdown : ∀ m : InIdx, IsDownstream G (ι m) o)
    {ρ₁ : Option V} (hρ₁ : IsSuperSimpleNode (augmentedDigraph G ι) none (some o) ρ₁)
    (hne : ρ₁ ≠ none) (m : InIdx) :
    ∃ S : List (Option V),
      IsIOPath (augmentedDigraph G ι) none (some o) S ∧
      (∃ rest, S = none :: some (ι m) :: rest) ∧
      (some (ι m) = ρ₁ ∨
        ((∃ L R, S = none :: L ++ ρ₁ :: R ∧ some (ι m) ∈ L) ∧
          S.idxOf none < S.idxOf (some (ι m)) ∧
          S.idxOf (some (ι m)) < S.idxOf ρ₁)) := by
  obtain ⟨rest, hS⟩ := exists_isIOPath_augmentedDigraph_head_tail G ι o m (hdown m)
  refine ⟨none :: some (ι m) :: rest, hS, ⟨rest, rfl⟩, ?_⟩
  have hmem : ρ₁ ∈ none :: some (ι m) :: rest := hρ₁.2 _ hS
  rw [List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · exact absurd rfl hne
  · rw [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact Or.inl rfl
    · right
      obtain ⟨L', R, hsplit⟩ := List.mem_iff_append.mp hrest
      have hnd : (none :: some (ι m) :: rest).Nodup := hS.1.1.nodup
      have h0 : (none :: some (ι m) :: rest).idxOf (none : Option V) = 0 :=
        List.idxOf_cons_self
      have h1 : (none :: some (ι m) :: rest).idxOf (some (ι m)) = 1 := by
        have hne0 : (none : Option V) ≠ some (ι m) := (Option.some_ne_none (ι m)).symm
        simp [List.idxOf_cons_ne _ hne0]
      have hidx_lt : (none :: some (ι m) :: rest).idxOf ρ₁ <
          (none :: some (ι m) :: rest).length :=
        List.idxOf_lt_length_iff.mpr (hρ₁.2 _ hS)
      have hne0 : (none :: some (ι m) :: rest).idxOf ρ₁ ≠ 0 := fun h ↦ by
        have hget := List.getElem_idxOf hidx_lt
        simp only [h, List.getElem_cons_zero] at hget
        exact hne hget.symm
      have hne1 : (none :: some (ι m) :: rest).idxOf ρ₁ ≠ 1 := fun h ↦ by
        have hget := List.getElem_idxOf hidx_lt
        simp only [h, List.getElem_cons_succ, List.getElem_cons_zero] at hget
        rw [← hget] at hrest
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hrest
      have hidx_gt1 : 1 < (none :: some (ι m) :: rest).idxOf ρ₁ :=
        Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hne0, hne1⟩
      have hS_eq : none :: some (ι m) :: rest = none :: (some (ι m) :: L') ++ ρ₁ :: R := by
        rw [hsplit]; rfl
      refine ⟨⟨some (ι m) :: L', R, hS_eq, List.mem_cons_self⟩, ?_, ?_⟩
      · rw [h0, h1]; exact Nat.zero_lt_one
      · rw [h1]; exact hidx_gt1

end AugmentedEquivalence

/-! ### Section 3: MISO Gradient Formula, Core Cancellation, and Classification -/

section MISOZeroSet
variable {V InIdx ParamIdx : Type*}

private lemma misoSpatialJacobian_toLin_eq [Fintype V] [DecidableEq V] [Finite ParamIdx]
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    {F' : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V}
    (hF' : HasStrictFDerivAt F F' (X₀, I₀)) :
    (F' ∘L ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ ParamIdx)).toLinearMap =
      Matrix.toLin (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis (misoSpatialJacobian F X₀ I₀) := by
  let _ : Fintype ParamIdx := Fintype.ofFinite ParamIdx
  let b := (EuclideanSpace.basisFun V ℝ).toBasis
  have hinl : HasStrictFDerivAt (fun x : EuclideanSpace ℝ V ↦ (x, I₀))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).prod
        (0 : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ ParamIdx)) X₀ :=
    (hasStrictFDerivAt_id X₀).prodMk (hasStrictFDerivAt_const I₀ X₀)
  have hFX := hF'.comp X₀ hinl
  refine b.ext fun j ↦ PiLp.ext fun i ↦ ?_
  have hcomp : HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ V ↦ coordProj V i (F (x, I₀)))
      ((coordProj V i) ∘L
        (F' ∘L ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).prod
          (0 : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ ParamIdx)))) X₀ :=
    (coordProj V i).hasStrictFDerivAt.comp X₀ hFX
  have hL : (F' (b j, 0)).ofLp i = misoSpatialJacobian F X₀ I₀ i j := by
    rw [misoSpatialJacobian_apply]
    have hf : (fun x : EuclideanSpace ℝ V ↦ (F (x, I₀)).ofLp i) =
        (fun x ↦ coordProj V i (F (x, I₀))) := rfl
    rw [hf, hcomp.hasFDerivAt.fderiv]
    rfl
  have hR : ((Matrix.toLin b b (misoSpatialJacobian F X₀ I₀)) (b j)).ofLp i =
      misoSpatialJacobian F X₀ I₀ i j := by
    rw [Matrix.toLin_self]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp [Pi.single_apply]
  exact hL.trans hR.symm

/-- **MISO gradient formula along an equilibrium manifold**: at a linearly stable equilibrium
`(X₀, I₀)` of an admissible MISO vector field `F`, any locally differentiable equilibrium map `X`
satisfies `∂x_o / ∂I_M (I₀) = det(generalizedHomeostasisMatrix J (∂_{I_M} F) o) / det(J)`. -/
theorem fderiv_output_eq_gradient_miso [Fintype V] [DecidableEq V] [Fintype ParamIdx]
    {G : Digraph V} {ι : InIdx → V} (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    {X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    (hAdm : IsAdmissibleMISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀))
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0)
    (hDiff : DifferentiableAt ℝ X I₀) (M : ParamIdx) :
    (fderiv ℝ (fun I ↦ X I o) I₀) (EuclideanSpace.basisFun ParamIdx ℝ M) =
      (generalizedHomeostasisMatrix (misoSpatialJacobian F X₀ I₀)
        (misoInputSensitivity F X₀ I₀ M) o).det /
      (misoSpatialJacobian F X₀ I₀).det := by
  obtain ⟨_, ⟨F', hF'⟩, _, _⟩ := hAdm
  let J := misoSpatialJacobian F X₀ I₀
  have hJdet : J.det ≠ 0 := det_ne_zero_of_isLinearlyStableMatrix hStab
  have hcomp := HasFDerivAt.comp (𝕜 := ℝ) (f := fun I ↦ (X I, I)) I₀
    (hX₀ ▸ hF'.hasFDerivAt) (hDiff.hasFDerivAt.prodMk (hasFDerivAt_id I₀))
  have hzero : HasFDerivAt (fun I : EuclideanSpace ℝ ParamIdx ↦ F (X I, I))
      (0 : EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V) I₀ :=
    (hasFDerivAt_const (0 : EuclideanSpace ℝ V) I₀).congr_of_eventuallyEq (hFX.mono fun _ h ↦ h)
  have hfderiv0 := hcomp.unique hzero
  let eM := EuclideanSpace.basisFun ParamIdx ℝ M
  let v : EuclideanSpace ℝ V := fderiv ℝ X I₀ eM
  have hFv : F' (v, eM) = 0 := by simpa [v] using DFunLike.congr_fun hfderiv0 eM
  have hDxv : F' (v, 0) = - F' (0, eM) := by
    have hsp : (v, eM) = (v, (0 : EuclideanSpace ℝ ParamIdx)) +
        ((0 : EuclideanSpace ℝ V), eM) := Prod.ext (add_zero v).symm (zero_add eM).symm
    rw [hsp, map_add, add_eq_zero_iff_eq_neg] at hFv; exact hFv
  have hInput_deriv : ∀ i : V,
      misoInputSensitivity F X₀ I₀ M i = (F' (0, eM)).ofLp i := fun i ↦ by
    have hinr : HasStrictFDerivAt (fun I : EuclideanSpace ℝ ParamIdx ↦ (X₀, I))
        ((0 : EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ParamIdx))) I₀ :=
      (hasStrictFDerivAt_const _ _).prodMk (hasStrictFDerivAt_id _)
    have hcompI := (coordProj V i).hasStrictFDerivAt.comp I₀ (hF'.comp I₀ hinr)
    rw [misoInputSensitivity_apply]
    have hf : (fun I : EuclideanSpace ℝ ParamIdx ↦ (F (X₀, I)).ofLp i) =
        (fun I ↦ coordProj V i (F (X₀, I))) := rfl
    rw [hf, hcompI.hasFDerivAt.fderiv]; rfl
  have hmulVec : J *ᵥ (fun j ↦ v.ofLp j) = - misoInputSensitivity F X₀ I₀ M := by
    ext i
    have hlin := DFunLike.congr_fun (misoSpatialJacobian_toLin_eq hF') v
    have hi : (F' (v, 0)).ofLp i = (J *ᵥ (fun j ↦ v.ofLp j)) i := by
      have h1 : (F' (v, 0)).ofLp i =
          (Matrix.toLin (EuclideanSpace.basisFun V ℝ).toBasis
            (EuclideanSpace.basisFun V ℝ).toBasis J v).ofLp i :=
        congrArg (fun z ↦ z.ofLp i) hlin
      rw [h1, Matrix.toLin_apply]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hi, congrArg (fun z ↦ z.ofLp i) hDxv, PiLp.neg_apply, Pi.neg_apply, hInput_deriv i]
  have hcramer_vec : J.det • (fun j ↦ v.ofLp j) =
      J.cramer (- misoInputSensitivity F X₀ I₀ M) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hmulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hvo_det : J.det * v.ofLp o =
      (generalizedHomeostasisMatrix J (misoInputSensitivity F X₀ I₀ M) o).det := by
    simpa [Matrix.cramer_apply, generalizedHomeostasisMatrix_def] using congrFun hcramer_vec o
  have hfderiv_o : (fderiv ℝ (fun I ↦ X I o) I₀) eM = v.ofLp o := by
    have ho := (coordProj V o).hasFDerivAt.comp I₀ hDiff.hasFDerivAt
    change (fderiv ℝ (⇑(coordProj V o) ∘ X) I₀) eM = v.ofLp o
    rw [ho.fderiv]; rfl
  rw [hfderiv_o, eq_div_iff hJdet, mul_comm, hvo_det]

/-- **MISO Implicit Function Theorem and Gradient Formula**: at a linearly stable equilibrium
`(X₀, I₀)` of an admissible MISO vector field `F`, there exists a strictly Fréchet
differentiable equilibrium map `X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V` near `I₀`
with `X I₀ = X₀`, `F (X I, I) = 0` near `I₀`, and the generalized homeostasis gradient formula. -/
theorem exists_implicitEq_and_gradient_miso [Fintype V] [DecidableEq V] [Fintype ParamIdx]
    {G : Digraph V} {ι : InIdx → V} (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    (hAdm : IsAdmissibleMISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀)) :
    ∃ X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V,
      X I₀ = X₀ ∧
      (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) ∧
      (∃ X' : EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V,
        HasStrictFDerivAt X X' I₀) ∧
      ∀ M : ParamIdx,
        (fderiv ℝ (fun I ↦ X I o) I₀) (EuclideanSpace.basisFun ParamIdx ℝ M) =
          (generalizedHomeostasisMatrix (misoSpatialJacobian F X₀ I₀)
            (misoInputSensitivity F X₀ I₀ M) o).det /
          (misoSpatialJacobian F X₀ I₀).det := by
  have ⟨hEq, ⟨F', hF'⟩, _, _⟩ := hAdm
  let J := misoSpatialJacobian F X₀ I₀
  have hJdet : J.det ≠ 0 := det_ne_zero_of_isLinearlyStableMatrix hStab
  let b := (EuclideanSpace.basisFun V ℝ).toBasis
  let Dx : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    F' ∘L ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ ParamIdx)
  have hDx_eq : Dx.toLinearMap = Matrix.toLin b b J := misoSpatialJacobian_toLin_eq hF'
  let invLin : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toLin b b J⁻¹
  have hleft : ∀ x, invLin (Dx x) = x := fun x ↦ by
    change (invLin.comp Dx.toLinearMap) x = x
    rw [hDx_eq, ← Matrix.toLin_mul b b b J⁻¹ J,
      Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJdet), Matrix.toLin_one, LinearMap.id_apply]
  have hright : ∀ y, Dx (invLin y) = y := fun y ↦ by
    change (Dx.toLinearMap.comp invLin) y = y
    rw [hDx_eq, ← Matrix.toLin_mul b b b J J⁻¹,
      Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJdet), Matrix.toLin_one, LinearMap.id_apply]
  let e : EuclideanSpace ℝ V ≃L[ℝ] EuclideanSpace ℝ V :=
    ({ toFun := Dx, invFun := invLin, left_inv := hleft, right_inv := hright,
       map_add' := Dx.map_add, map_smul' := Dx.map_smul } :
      EuclideanSpace ℝ V ≃ₗ[ℝ] EuclideanSpace ℝ V).toContinuousLinearEquiv
  let swapCLE :
      (EuclideanSpace ℝ ParamIdx × EuclideanSpace ℝ V) ≃L[ℝ]
        (EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx) :=
    { toLinearEquiv := LinearEquiv.prodComm ℝ (EuclideanSpace ℝ ParamIdx) (EuclideanSpace ℝ V)
      continuous_toFun := continuous_snd.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst }
  have hg := hF'.comp (I₀, X₀) swapCLE.toContinuousLinearMap.hasStrictFDerivAt
  have hinv : ((F' ∘L swapCLE.toContinuousLinearMap) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ParamIdx) (EuclideanSpace ℝ V)).IsInvertible :=
    ⟨e, by ext x; rfl⟩
  let X := hg.implicitFunctionOfProdDomain hinv
  have hX₀ : X I₀ = X₀ := by
    change hg.implicitFunctionOfProdDomain hinv (I₀, X₀).1 = (I₀, X₀).2
    exact (hg.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hswap : ∀ u v, swapCLE (u, v) = (v, u) := fun _ _ ↦ rfl
  have hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0 := by
    filter_upwards [hg.eventually_apply_implicitFunctionOfProdDomain hinv] with I hI
    change F (swapCLE (I, X I)) = F (swapCLE (I₀, X₀)) at hI
    rw [hswap, hswap, hEq] at hI
    exact hI
  have hStrict := hg.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  exact ⟨X, hX₀, hFX, ⟨_, hStrict⟩,
    fderiv_output_eq_gradient_miso o hAdm hStab hX₀ hFX hStrict.differentiableAt⟩

/-- **MISO infinitesimal homeostasis total-derivative criterion**: `fderiv ℝ (fun I ↦ X I o) I₀ = 0`
iff `(generalizedHomeostasisMatrix (misoSpatialJacobian F X₀ I₀)
(misoInputSensitivity F X₀ I₀ M) o).det = 0` for all `M : ParamIdx`. -/
theorem fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix
    [Fintype V] [DecidableEq V] [Fintype ParamIdx]
    {G : Digraph V} {ι : InIdx → V} (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    {X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    (hAdm : IsAdmissibleMISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀))
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0)
    (hDiff : DifferentiableAt ℝ X I₀) :
    fderiv ℝ (fun I ↦ X I o) I₀ = 0 ↔
      ∀ M : ParamIdx,
        (generalizedHomeostasisMatrix (misoSpatialJacobian F X₀ I₀)
          (misoInputSensitivity F X₀ I₀ M) o).det = 0 := by
  have hJdet : (misoSpatialJacobian F X₀ I₀).det ≠ 0 :=
    det_ne_zero_of_isLinearlyStableMatrix hStab
  have hbasis : fderiv ℝ (fun I ↦ X I o) I₀ = 0 ↔
      ∀ M : ParamIdx,
        (fderiv ℝ (fun I ↦ X I o) I₀) (EuclideanSpace.basisFun ParamIdx ℝ M) = 0 := by
    refine ⟨fun h M ↦ by rw [h]; simp, fun h ↦ ?_⟩
    ext z; exact DFunLike.congr_fun ((EuclideanSpace.basisFun ParamIdx ℝ).toBasis.ext h) z
  rw [hbasis]
  refine forall_congr' fun M ↦ ?_
  rw [fderiv_output_eq_gradient_miso o hAdm hStab hX₀ hFX hDiff M, div_eq_zero_iff]
  simp [hJdet]

end MISOZeroSet

end Dynamics
