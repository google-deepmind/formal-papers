module

public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.Algebra

/-!
# Operator Space Subalgebras and Topological Closure Extensions

This module develops the induced operator space structure on unital subalgebras `A : Subalgebra 𝕜 E`
and canonical continuous extensions of bounded linear maps and continuous algebra homomorphisms to
their norm closures `A.topologicalClosure` (`[Paulsen02]`, Chapter 3):

1. **Subalgebra inclusions and induced operator space**: `Subalgebra.valCLM`,
   `Subalgebra.inclusionTopClosure`, `Subalgebra.inclusionTopClosureCLM`, density of `A` inside
   `A.topologicalClosure`, and the induced `Subalgebra.instOperatorSpace` making both inclusions
   complete linear isometries.
2. **Norm and cb-norm preserving extensions**: `ContinuousLinearMap.extendTopologicalClosure` and
   `AlgHom.extendTopologicalClosure`, showing that extension from `A` to `A.topologicalClosure`
   preserves the operator norm, every `(m, n)` amplification norm, `ecbNorm`, complete boundedness,
   and complete contractivity.

## Main declarations

* `Subalgebra.valCLM`, `Subalgebra.inclusionTopClosure`, `Subalgebra.inclusionTopClosureCLM`,
  `Subalgebra.denseRange_inclusionTopClosureCLM`.
* `Subalgebra.instOperatorSpace`, `Subalgebra.matrixNorm_apply`,
  `Subalgebra.isCompleteLinearIsometry_valCLM`,
  `Subalgebra.isCompleteLinearIsometry_inclusionTopClosureCLM`.
* `ContinuousLinearMap.extendTopologicalClosure`,
  `ContinuousLinearMap.extendTopologicalClosure_apply_coe`,
  `ContinuousLinearMap.norm_extendTopologicalClosure`,
  `ContinuousLinearMap.norm_opAmplify_extendTopologicalClosure_eq`,
  `ContinuousLinearMap.ecbNorm_extendTopologicalClosure_eq`.
* `AlgHom.extendTopologicalClosure`, `AlgHom.extendTopologicalClosure_apply_coe`,
  `AlgHom.continuous_extendTopologicalClosure`,
  `AlgHom.toContinuousLinearMap_extendTopologicalClosure`.

## References

* Michael Hartz, John E. McCarthy, *From Clouâtre-Ostermann-Ransford to Okubo-Ando*,
  arXiv:2606.02922 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal Matrix Topology

namespace Subalgebra

section SubalgebraBasic

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]

/-- Canonical continuous `𝕜`-linear inclusion `A →L[𝕜] E` of a subalgebra `A : Subalgebra 𝕜 E`. -/
@[expose] def valCLM (A : Subalgebra 𝕜 E) : A →L[𝕜] E where
  toLinearMap := A.val.toLinearMap
  cont := continuous_subtypeVal

/-- Definitional unfolding of `Subalgebra.valCLM`. -/
theorem valCLM_def (A : Subalgebra 𝕜 E) :
    A.valCLM = { toLinearMap := A.val.toLinearMap, cont := continuous_subtypeVal } := rfl

/-- Pointwise evaluation of `Subalgebra.valCLM` returns the underlying element of `E`. -/
@[simp, grind =] theorem valCLM_apply (A : Subalgebra 𝕜 E) (x : A) : A.valCLM x = x := rfl

/-- The inclusion `Subalgebra.valCLM` is an isometry. -/
theorem isometry_valCLM (A : Subalgebra 𝕜 E) : Isometry A.valCLM :=
  isometry_subtypeVal

/-- Canonical unital `𝕜`-algebra inclusion `A →ₐ[𝕜] A.topologicalClosure`. -/
@[expose] def inclusionTopClosure (A : Subalgebra 𝕜 E) : A →ₐ[𝕜] A.topologicalClosure :=
  Subalgebra.inclusion (Subalgebra.le_topologicalClosure A)

/-- Definitional unfolding of `Subalgebra.inclusionTopClosure`. -/
theorem inclusionTopClosure_def (A : Subalgebra 𝕜 E) :
    A.inclusionTopClosure = Subalgebra.inclusion (Subalgebra.le_topologicalClosure A) := rfl

/-- Pointwise evaluation of `Subalgebra.inclusionTopClosure` preserves the underlying element. -/
@[simp, grind =] theorem inclusionTopClosure_apply (A : Subalgebra 𝕜 E) (x : A) :
    A.inclusionTopClosure x = ⟨x.val, Subalgebra.le_topologicalClosure A x.property⟩ := rfl

/-- Canonical continuous `𝕜`-linear inclusion `A →L[𝕜] A.topologicalClosure`. -/
@[expose] def inclusionTopClosureCLM (A : Subalgebra 𝕜 E) : A →L[𝕜] A.topologicalClosure where
  toLinearMap := A.inclusionTopClosure.toLinearMap
  cont := continuous_subtypeVal.subtype_mk _

/-- Definitional unfolding of `Subalgebra.inclusionTopClosureCLM`. -/
theorem inclusionTopClosureCLM_def (A : Subalgebra 𝕜 E) :
    A.inclusionTopClosureCLM =
      { toLinearMap := A.inclusionTopClosure.toLinearMap,
        cont := continuous_subtypeVal.subtype_mk _ } := rfl

/-- Pointwise evaluation of `Subalgebra.inclusionTopClosureCLM`. -/
@[simp, grind =] theorem inclusionTopClosureCLM_apply (A : Subalgebra 𝕜 E) (x : A) :
    A.inclusionTopClosureCLM x = ⟨x.val, Subalgebra.le_topologicalClosure A x.property⟩ := rfl

/-- The inclusion `Subalgebra.inclusionTopClosureCLM` is an isometry. -/
theorem isometry_inclusionTopClosureCLM (A : Subalgebra 𝕜 E) :
    Isometry A.inclusionTopClosureCLM :=
  AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl

/-- The inclusion `Subalgebra.inclusionTopClosureCLM` has dense range in `A.topologicalClosure`. -/
theorem denseRange_inclusionTopClosureCLM (A : Subalgebra 𝕜 E) :
    DenseRange A.inclusionTopClosureCLM := by
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  rintro ⟨y, hy⟩
  change y ∈ (A.topologicalClosure : Set E) at hy
  rw [Subalgebra.topologicalClosure_coe] at hy
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change y ∈ closure (Subtype.val '' Set.range A.inclusionTopClosureCLM)
  have himg : Subtype.val '' Set.range A.inclusionTopClosureCLM = (A : Set E) := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨A.inclusionTopClosureCLM ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩⟩
    rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact x.property
  rwa [himg]

end SubalgebraBasic

section SubalgebraOperatorSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] [OperatorSpace 𝕜 E]

/-- Every unital subalgebra `A : Subalgebra 𝕜 E` of an operator space `E` inherits an operator
space structure via entrywise inclusion `A.val`. -/
noncomputable instance instOperatorSpace (A : Subalgebra 𝕜 E) : OperatorSpace 𝕜 A where
  matrixNorm m n x := OperatorSpace.matrixNorm 𝕜 m n (x.map A.val)
  matrixNorm_one_one v := by
    change OperatorSpace.matrixNorm 𝕜 1 1 (Matrix.of fun _ _ ↦ (v : E)) = ‖(v : E)‖
    exact OperatorSpace.matrixNorm_one_one (v : E)
  matrixNorm_add_le x y := by
    rw [Matrix.map_add _ (map_add _)]
    exact OperatorSpace.matrixNorm_add_le _ _
  matrixNorm_smul c x := by
    rw [Matrix.map_smul _ c (map_smul _ c), OperatorSpace.matrixNorm_smul]
  ruan_bimodule_le α x β := by
    rw [Matrix.map_opBimodule]
    exact OperatorSpace.ruan_bimodule_le α (x.map A.val) β
  ruan_blockDiag x y := by
    rw [Matrix.map_finBlockDiag, OperatorSpace.ruan_blockDiag]

/-- The `(m, n)` operator-space matrix norm on `A : Subalgebra 𝕜 E` is computed via entrywise
inclusion into `E`. -/
@[simp] theorem matrixNorm_apply (A : Subalgebra 𝕜 E) (m n : ℕ)
    (x : Matrix (Fin m) (Fin n) A) :
    OperatorSpace.matrixNorm 𝕜 m n x = OperatorSpace.matrixNorm 𝕜 m n (x.map ((↑) : A → E)) := rfl

/-- The inclusion `A.valCLM : A →L[𝕜] E` is a complete linear isometry. -/
theorem isCompleteLinearIsometry_valCLM (A : Subalgebra 𝕜 E) :
    A.valCLM.IsCompleteLinearIsometry 𝕜 := fun m n x ↦ by
  rw [A.matrixNorm_apply]; rfl

/-- The inclusion `A.inclusionTopClosureCLM : A →L[𝕜] A.topologicalClosure` is a complete linear
isometry. -/
theorem isCompleteLinearIsometry_inclusionTopClosureCLM (A : Subalgebra 𝕜 E) :
    A.inclusionTopClosureCLM.IsCompleteLinearIsometry 𝕜 := fun m n x ↦ by
  rw [A.matrixNorm_apply, A.topologicalClosure.matrixNorm_apply]; rfl

end SubalgebraOperatorSpace

end Subalgebra

namespace ContinuousLinearMap

section ExtendTopologicalClosure

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Continuous `𝕜`-linear extension of `φ : A →L[𝕜] F` from a subalgebra `A : Subalgebra 𝕜 E`
to its topological closure `A.topologicalClosure →L[𝕜] F`. -/
@[expose] def extendTopologicalClosure (A : Subalgebra 𝕜 E) (φ : A →L[𝕜] F) :
    A.topologicalClosure →L[𝕜] F :=
  φ.extend A.inclusionTopClosureCLM

/-- Definitional unfolding of `ContinuousLinearMap.extendTopologicalClosure`. -/
theorem extendTopologicalClosure_def (A : Subalgebra 𝕜 E) (φ : A →L[𝕜] F) :
    φ.extendTopologicalClosure A = φ.extend A.inclusionTopClosureCLM := rfl

/-- On elements of `A`, `φ.extendTopologicalClosure A` agrees with `φ`. -/
@[simp] theorem extendTopologicalClosure_apply_coe (A : Subalgebra 𝕜 E) (φ : A →L[𝕜] F)
    (x : A) :
    φ.extendTopologicalClosure A ⟨x.val, Subalgebra.le_topologicalClosure A x.property⟩ = φ x :=
  φ.extend_eq A.denseRange_inclusionTopClosureCLM
    A.isometry_inclusionTopClosureCLM.isUniformInducing x

/-- Extending `φ : A →L[𝕜] F` to `A.topologicalClosure` preserves the operator norm. -/
@[simp] theorem norm_extendTopologicalClosure (A : Subalgebra 𝕜 E) (φ : A →L[𝕜] F) :
    ‖φ.extendTopologicalClosure A‖ = ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · exact (φ.opNorm_extend_le (N := 1) A.denseRange_inclusionTopClosureCLM
      (fun x ↦ by rw [NNReal.coe_one, one_mul]; rfl)).trans_eq (one_mul _)
  · refine φ.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    have hx : (φ.extendTopologicalClosure A) (A.inclusionTopClosureCLM x) = φ x :=
      φ.extendTopologicalClosure_apply_coe A x
    rw [← hx]
    exact (φ.extendTopologicalClosure A).le_opNorm (A.inclusionTopClosureCLM x)

section OperatorSpace

variable [OperatorSpace 𝕜 E] [OperatorSpace 𝕜 F]

private lemma denseRange_opAmplify_inclusionTopClosure (A : Subalgebra 𝕜 E) (m n : ℕ) :
    DenseRange (A.inclusionTopClosureCLM.opAmplify m n) := by
  classical
  let f : Matrix (Fin m) (Fin n) A → Matrix (Fin m) (Fin n) A.topologicalClosure :=
    fun M ↦ M.map A.inclusionTopClosureCLM
  have hf_cont : Continuous f :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      A.inclusionTopClosureCLM.continuous.comp ((continuous_apply j).comp (continuous_apply i))
  have hf_dense : DenseRange f := by
    rw [DenseRange]
    have hset : Set.range f =
        Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin n ↦
          Set.range A.inclusionTopClosureCLM := by
      ext M
      constructor
      · rintro ⟨N, rfl⟩ i _ j _
        exact ⟨N i j, rfl⟩
      · intro h
        exact ⟨Matrix.of fun i j ↦ Classical.choose (h i (Set.mem_univ i) j (Set.mem_univ j)), by
          ext i j
          exact congrArg Subtype.val
            (Classical.choose_spec (h i (Set.mem_univ i) j (Set.mem_univ j)))⟩
    rw [hset]
    exact dense_pi Set.univ fun _ _ ↦ dense_pi Set.univ fun _ _ ↦
      A.denseRange_inclusionTopClosureCLM
  have hcomp : (A.inclusionTopClosureCLM.opAmplify m n : OpMatrix 𝕜 m n A →
      OpMatrix 𝕜 m n A.topologicalClosure) =
      (OpMatrix.ofMatrixL (𝕜 := 𝕜) (m := m) (n := n) (E := A.topologicalClosure)) ∘ f ∘
        (OpMatrix.ofMatrixL (𝕜 := 𝕜) (m := m) (n := n) (E := A)).symm := by
    ext y; rfl
  rw [hcomp]
  exact (OpMatrix.ofMatrixL (𝕜 := 𝕜)).surjective.denseRange.comp
    (hf_dense.comp (OpMatrix.ofMatrixL (𝕜 := 𝕜)).symm.surjective.denseRange hf_cont)
    (OpMatrix.ofMatrixL (𝕜 := 𝕜)).continuous

/-- Extending `φ : A →L[𝕜] F` to `A.topologicalClosure` preserves every `(m, n)` matrix
amplification norm. -/
theorem norm_opAmplify_extendTopologicalClosure_eq (A : Subalgebra 𝕜 E) (φ : A →L[𝕜] F)
    (m n : ℕ) :
    ‖(φ.extendTopologicalClosure A).opAmplify m n‖ = ‖φ.opAmplify m n‖ := by
  let ψ := φ.extendTopologicalClosure A
  let e := A.inclusionTopClosureCLM.opAmplify m n
  have hcomp : (ψ.opAmplify m n).comp e = φ.opAmplify m n := by
    ext y i j
    exact φ.extendTopologicalClosure_apply_coe A (y.toMatrix i j)
  have he_norm : ∀ y : OpMatrix 𝕜 m n A, ‖e y‖ = ‖y‖ := fun y ↦ by
    change OperatorSpace.matrixNorm 𝕜 m n (y.toMatrix.map A.inclusionTopClosureCLM) =
      OperatorSpace.matrixNorm 𝕜 m n y.toMatrix
    exact A.isCompleteLinearIsometry_inclusionTopClosureCLM m n y.toMatrix
  refine le_antisymm ?_ ?_
  · refine (ψ.opAmplify m n).opNorm_le_bound (norm_nonneg _) fun z ↦ ?_
    refine (denseRange_opAmplify_inclusionTopClosure A m n).induction_on z
      (isClosed_le (by fun_prop) (by fun_prop)) fun y ↦ ?_
    rw [← comp_apply (ψ.opAmplify m n) e y, hcomp, he_norm]
    exact (φ.opAmplify m n).le_opNorm y
  · refine (φ.opAmplify m n).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
    rw [← hcomp, comp_apply, ← he_norm y]
    exact (ψ.opAmplify m n).le_opNorm (e y)

/-- Extending `φ : A →L[𝕜] F` to `A.topologicalClosure` preserves the extended completely bounded
norm `ecbNorm`. -/
@[simp] theorem ecbNorm_extendTopologicalClosure_eq (A : Subalgebra 𝕜 E) (φ : A →L[𝕜] F) :
    (φ.extendTopologicalClosure A).ecbNorm = φ.ecbNorm := by
  simp only [ecbNorm_def]
  refine iSup_congr fun n ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_opAmplify_extendTopologicalClosure_eq,
    ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-- Extension to `A.topologicalClosure` preserves complete boundedness. -/
theorem isCompletelyBounded_extendTopologicalClosure_iff (A : Subalgebra 𝕜 E)
    (φ : A →L[𝕜] F) :
    (φ.extendTopologicalClosure A).IsCompletelyBounded 𝕜 ↔ φ.IsCompletelyBounded 𝕜 := by
  simp [isCompletelyBounded_iff_ecbNorm_lt_top]

/-- Extension to `A.topologicalClosure` preserves complete contractivity. -/
theorem isCompleteContraction_extendTopologicalClosure_iff (A : Subalgebra 𝕜 E)
    (φ : A →L[𝕜] F) :
    (φ.extendTopologicalClosure A).IsCompleteContraction 𝕜 ↔ φ.IsCompleteContraction 𝕜 := by
  simp [isCompleteContraction_iff]

end OperatorSpace

end ExtendTopologicalClosure

end ContinuousLinearMap

namespace AlgHom

section ExtendTopologicalClosure

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]
  [NormedRing F] [NormedAlgebra 𝕜 F] [CompleteSpace F]

/-- Unique continuous unital `𝕜`-algebra extension of a continuous algebra homomorphism
`θ : A →ₐ[𝕜] F` from `A : Subalgebra 𝕜 E` to `A.topologicalClosure →ₐ[𝕜] F`. -/
@[expose] def extendTopologicalClosure (A : Subalgebra 𝕜 E) (θ : A →ₐ[𝕜] F) (hθ : Continuous θ) :
    A.topologicalClosure →ₐ[𝕜] F where
  toFun := (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A
  map_zero' := ((ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A).map_zero
  map_add' := ((ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A).map_add
  map_one' := by
    change (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A
      ⟨(1 : A).val, Subalgebra.le_topologicalClosure A (1 : A).property⟩ = 1
    rw [(ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure_apply_coe A 1]
    exact θ.map_one
  map_mul' := fun x y ↦ by
    let ψ := (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A
    refine A.denseRange_inclusionTopClosureCLM.induction_on₂
      (isClosed_eq (ψ.continuous.comp continuous_mul)
        ((ψ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)))
      (fun a b ↦ ?_) x y
    change (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A
        ⟨(a * b).val, Subalgebra.le_topologicalClosure A (a * b).property⟩ =
      (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A
          ⟨a.val, Subalgebra.le_topologicalClosure A a.property⟩ *
        (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A
          ⟨b.val, Subalgebra.le_topologicalClosure A b.property⟩
    rw [(ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure_apply_coe A (a * b),
      (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure_apply_coe A a,
      (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure_apply_coe A b]
    exact θ.map_mul a b
  commutes' := fun c ↦ by
    change (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A
      ⟨(algebraMap 𝕜 A c).val, Subalgebra.le_topologicalClosure A (algebraMap 𝕜 A c).property⟩ =
        algebraMap 𝕜 F c
    rw [(ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure_apply_coe A
      (algebraMap 𝕜 A c)]
    exact θ.commutes c

/-- On elements of `A`, `θ.extendTopologicalClosure A hθ` agrees with `θ`. -/
@[simp] theorem extendTopologicalClosure_apply_coe (A : Subalgebra 𝕜 E) (θ : A →ₐ[𝕜] F)
    (hθ : Continuous θ) (x : A) :
    θ.extendTopologicalClosure A hθ ⟨x.val, Subalgebra.le_topologicalClosure A x.property⟩ = θ x :=
  (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure_apply_coe A x

/-- The extended algebra homomorphism `θ.extendTopologicalClosure A hθ` is continuous. -/
@[fun_prop] theorem continuous_extendTopologicalClosure (A : Subalgebra 𝕜 E) (θ : A →ₐ[𝕜] F)
    (hθ : Continuous θ) : Continuous (θ.extendTopologicalClosure A hθ) :=
  ((ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A).continuous

/-- The underlying continuous linear map of `θ.extendTopologicalClosure A hθ` coincides with
`ContinuousLinearMap.extendTopologicalClosure`. -/
theorem toContinuousLinearMap_extendTopologicalClosure (A : Subalgebra 𝕜 E) (θ : A →ₐ[𝕜] F)
    (hθ : Continuous θ) :
    ContinuousLinearMap.mk (θ.extendTopologicalClosure A hθ).toLinearMap
        (θ.continuous_extendTopologicalClosure A hθ) =
      (ContinuousLinearMap.mk θ.toLinearMap hθ).extendTopologicalClosure A := by
  ext x; rfl

end ExtendTopologicalClosure

end AlgHom

end
