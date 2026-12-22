module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Analysis.Matrix.Polar.Deformation
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType

import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.RegularValue.Level.CylindricalGraph
import TauCeti.Geometry.Manifold.RegularValue.Level.Graph
import TauCeti.Geometry.Manifold.RegularValue.Level.Open
import TauCeti.Topology.Algebra.Star.Unitary
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Finite CW Type for Unitary Groups and CW Type for General Linear Groups

For every `n : ℕ` and `𝕜 : Type*` with `[RCLike 𝕜]` (i.e. `ℝ` or `ℂ`), the orthogonal/unitary
group `Matrix.unitaryGroup (Fin n) 𝕜` is cut out of `Matrix (Fin n) (Fin n) 𝕜` as the regular
level `Aᴴ * A = 1` of the smooth Gram map into the real subspace of self-adjoint matrices. By
`TauCeti.isManifold_regularLevel` and compactness of `Matrix.unitaryGroup (Fin n) 𝕜`, it is a
compact boundaryless smooth real manifold and hence has finite CW type by Morse theory
(`TauCeti.FiniteCWType.of_isManifold`).

By polar decomposition (`Matrix.GeneralLinearGroup.polarHomotopy`), `GL (Fin n) 𝕜` deformation
retracts onto `Matrix.unitaryGroup (Fin n) 𝕜`, yielding a homotopy equivalence
`GL (Fin n) 𝕜 ≃ₕ Matrix.unitaryGroup (Fin n) 𝕜` and hence `TauCeti.CWType (GL (Fin n) 𝕜)`.

All results are proved under the standard Lean axioms.

## Main declarations

* `PaperLib.Matrix.unitaryGroup_finiteCWType`: `Matrix.unitaryGroup (Fin n) 𝕜` has
  `TauCeti.FiniteCWType`.
* `PaperLib.Matrix.unitaryGroup_cwType`: `Matrix.unitaryGroup (Fin n) 𝕜` has `TauCeti.CWType`.
* `PaperLib.Matrix.GeneralLinearGroup.homotopyEquivUnitaryGroup`: the homotopy equivalence
  `GL (Fin n) 𝕜 ≃ₕ Matrix.unitaryGroup (Fin n) 𝕜` via polar decomposition.
* `PaperLib.Matrix.GeneralLinearGroup.cwType`: `GL (Fin n) 𝕜` has `TauCeti.CWType`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies **51**, Princeton University Press,
  1963.
* R. S. Palais, *On the homotopy type of certain groups of operators*, Topology **3** (1965),
  271–279.
* K. D. Elworthy and A. J. Tromba, *Differential structures and Fredholm maps on Banach
  manifolds*, in *Global Analysis*, Proc. Sympos. Pure Math. **XV**, Amer. Math. Soc., 1970.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ContDiff Manifold MatrixOrder ComplexOrder ContinuousMap _root_.Matrix.Norms.L2Operator

open _root_.Matrix _root_.Matrix.GeneralLinearGroup

namespace PaperLib.Matrix

section RegularLevel

attribute [local instance] _root_.Matrix.l2OpNormedAlgebraReal

private def selfPartCLM (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) :=
  ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) 𝕜) +
      (starL' ℝ : Matrix (Fin n) (Fin n) 𝕜 ≃L[ℝ] _).toContinuousLinearMap)).codRestrict
    (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) fun X ↦ by
      change IsSelfAdjoint ((1 / 2 : ℝ) • (X + star X))
      rw [IsSelfAdjoint, star_smul, star_trivial, star_add, star_star, add_comm]

private theorem selfPartCLM_apply_of_mem {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix (Fin n) (Fin n) 𝕜} (hX : X ∈ selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    selfPartCLM n 𝕜 X = ⟨X, hX⟩ := by
  ext1
  change (1 / 2 : ℝ) • (X + star X) = X
  have hstar : star X = X := hX
  rw [hstar, ← two_smul ℝ, smul_smul]
  norm_num

private def gramMap (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) :=
  selfPartCLM n 𝕜 (star A * A)

private theorem gramMap_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (gramMap n 𝕜 A : Matrix (Fin n) (Fin n) 𝕜) = star A * A := by
  change (selfPartCLM n 𝕜 (star A * A) : Matrix (Fin n) (Fin n) 𝕜) = star A * A
  rw [selfPartCLM_apply_of_mem (IsSelfAdjoint.star_mul_self A)]

private theorem contDiff_gramMap (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    ContDiff ℝ ∞ (gramMap n 𝕜) :=
  (selfPartCLM n 𝕜).contDiff.comp ((starL' ℝ).contDiff.mul contDiff_id)

private theorem isRegularValue_gramMap_one (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TauCeti.IsRegularValue 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜)
      𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))
      (gramMap n 𝕜) ⟨1, IsSelfAdjoint.one _⟩ := by
  rw [TauCeti.isRegularValue_iff]
  intro A hA
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  let M := Matrix (Fin n) (Fin n) 𝕜
  let c : M →L[ℝ] M →L[ℝ] M :=
    (ContinuousLinearMap.mul ℝ M).comp (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap
  have hmul : HasFDerivAt (fun X : M ↦ star X * X)
      ((c A).comp (ContinuousLinearMap.id ℝ M) + c.flip A) A :=
    c.hasFDerivAt.clm_apply (hasFDerivAt_id A)
  have hgram : HasFDerivAt (gramMap n 𝕜)
      ((selfPartCLM n 𝕜).comp ((c A).comp (ContinuousLinearMap.id ℝ M) + c.flip A)) A :=
    (selfPartCLM n 𝕜).hasFDerivAt.comp A hmul
  rw [hgram.fderiv]
  intro S
  refine ⟨(1 / 2 : ℝ) • (A * (S : M)), ?_⟩
  have hAA : star A * A = 1 := by
    have := congrArg Subtype.val hA
    simpa [gramMap_apply] using this
  have hval : ((c A).comp (ContinuousLinearMap.id ℝ M) + c.flip A)
      ((1 / 2 : ℝ) • (A * (S : M))) = (S : M) := by
    change star A * ((1 / 2 : ℝ) • (A * (S : M))) +
      star ((1 / 2 : ℝ) • (A * (S : M))) * A = (S : M)
    have hS : star (S : M) = (S : M) := S.property
    have hstar : star ((1 / 2 : ℝ) • (A * (S : M))) = (1 / 2 : ℝ) • ((S : M) * star A) := by
      rw [star_smul, star_trivial, star_mul, hS]
    rw [hstar, mul_smul_comm, smul_mul_assoc, ← mul_assoc (star A), ← smul_add,
      mul_assoc (S : M), hAA, one_mul, mul_one, ← two_smul ℝ, smul_smul]
    norm_num
  change selfPartCLM n 𝕜 (((c A).comp (ContinuousLinearMap.id ℝ M) + c.flip A)
    ((1 / 2 : ℝ) • (A * (S : M)))) = S
  rw [hval, selfPartCLM_apply_of_mem S.property]

private theorem unitaryGroup_finiteCWType_aux (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TauCeti.FiniteCWType (unitaryGroup (Fin n) 𝕜) := by
  let c₁ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) := ⟨1, IsSelfAdjoint.one _⟩
  have hfm : ∀ A, gramMap n 𝕜 A = c₁ →
      ContMDiffAt 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜)
        𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) ∞ (gramMap n 𝕜) A :=
    fun A _ ↦ (contDiff_gramMap n 𝕜).contMDiff.contMDiffAt
  have hreg := isRegularValue_gramMap_one n 𝕜
  let d := Module.finrank ℝ (Matrix (Fin n) (Fin n) 𝕜) -
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))
  let _ := TauCeti.regularLevelChartedSpace
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜))
    (fun A hA ↦ (hfm A hA).of_le (by simp)) hreg (rfl : _ = d)
  let _ : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ {A : Matrix (Fin n) (Fin n) 𝕜 // gramMap n 𝕜 A = c₁} :=
    TauCeti.isManifold_regularLevel
      (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜)) (by simp) hfm hreg (rfl : _ = d)
  let e : unitaryGroup (Fin n) 𝕜 ≃ₜ {A : Matrix (Fin n) (Fin n) 𝕜 // gramMap n 𝕜 A = c₁} :=
    { toFun := fun U ↦ ⟨U.val,
      Subtype.ext ((gramMap_apply U.val).trans (mem_unitaryGroup_iff'.mp U.property))⟩
      invFun := fun A ↦ ⟨A.val, mem_unitaryGroup_iff'.mpr (by
        have h := congrArg Subtype.val A.property
        simpa [gramMap_apply, c₁] using h)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  let _ : CompactSpace (unitaryGroup (Fin n) 𝕜) :=
    isCompact_iff_compactSpace.mp TauCeti.Matrix.isCompact_unitaryGroup
  let _ : CompactSpace {A : Matrix (Fin n) (Fin n) 𝕜 // gramMap n 𝕜 A = c₁} :=
    e.compactSpace
  let _ : TauCeti.FiniteCWType {A : Matrix (Fin n) (Fin n) 𝕜 // gramMap n 𝕜 A = c₁} :=
    TauCeti.FiniteCWType.of_isManifold
      {A : Matrix (Fin n) (Fin n) 𝕜 // gramMap n 𝕜 A = c₁} 𝓘(ℝ, Fin d → ℝ)
  exact e.finiteCWType

end RegularLevel

/-- For every `n : ℕ` and `RCLike` field `𝕜` (`ℝ` or `ℂ`), the unitary/orthogonal group
`Matrix.unitaryGroup (Fin n) 𝕜` has finite CW type, as a compact boundaryless smooth real
manifold. -/
theorem unitaryGroup_finiteCWType (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TauCeti.FiniteCWType (unitaryGroup (Fin n) 𝕜) :=
  unitaryGroup_finiteCWType_aux n 𝕜

/-- For every `n : ℕ` and `RCLike` field `𝕜` (`ℝ` or `ℂ`), the unitary/orthogonal group
`Matrix.unitaryGroup (Fin n) 𝕜` has CW type. -/
theorem unitaryGroup_cwType (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TauCeti.CWType (unitaryGroup (Fin n) 𝕜) :=
  let _ := unitaryGroup_finiteCWType n 𝕜
  TauCeti.FiniteCWType.toCWType _

namespace GeneralLinearGroup

private theorem continuous_polarUnitary (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Continuous (fun A : GL (Fin n) 𝕜 ↦ A.polarUnitary) := by
  have h1 : Continuous (fun A : GL (Fin n) 𝕜 ↦ Unitary.toUnits A.polarUnitary) := by
    have h := (polarHomotopy (Fin n) 𝕜).continuous.comp
      (continuous_const.prodMk continuous_id :
        Continuous fun A : GL (Fin n) 𝕜 ↦ ((1 : unitInterval), A))
    simpa only [Function.comp_def, polarHomotopy_apply, Set.Icc.coe_one, polarDeformation_one]
      using h
  exact (Units.continuous_val.comp h1).subtype_mk _

/-- The polar decomposition induces a homotopy equivalence between `GL (Fin n) 𝕜` and
`Matrix.unitaryGroup (Fin n) 𝕜` for every `n : ℕ` and `RCLike` field `𝕜`. -/
def homotopyEquivUnitaryGroup (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    GL (Fin n) 𝕜 ≃ₕ Matrix.unitaryGroup (Fin n) 𝕜 where
  toFun := ⟨fun A ↦ A.polarUnitary, continuous_polarUnitary n 𝕜⟩
  invFun := ⟨Unitary.toUnits, Unitary.continuous_toUnits⟩
  left_inv := ⟨(polarHomotopy (Fin n) 𝕜).toHomotopy.symm⟩
  right_inv := by
    rw [show (⟨fun A : GL (Fin n) 𝕜 ↦ A.polarUnitary, continuous_polarUnitary n 𝕜⟩ :
          C(GL (Fin n) 𝕜, Matrix.unitaryGroup (Fin n) 𝕜)).comp
          ⟨Unitary.toUnits, Unitary.continuous_toUnits⟩ = ContinuousMap.id _ from
        ContinuousMap.ext fun U ↦ Units.polarUnitary_toUnits U]

/-- The forward map of `PaperLib.Matrix.GeneralLinearGroup.homotopyEquivUnitaryGroup` sends an
invertible matrix to its unitary polar factor. -/
@[simp]
theorem homotopyEquivUnitaryGroup_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] (A : GL (Fin n) 𝕜) :
    homotopyEquivUnitaryGroup n 𝕜 A = A.polarUnitary := by rfl

/-- The homotopy inverse of `PaperLib.Matrix.GeneralLinearGroup.homotopyEquivUnitaryGroup` is
the canonical inclusion `Unitary.toUnits`. -/
@[simp]
theorem homotopyEquivUnitaryGroup_symm_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    (homotopyEquivUnitaryGroup n 𝕜).symm U = Unitary.toUnits U := by rfl

/-- Applying the polar homotopy equivalence after the unitary inclusion recovers the unitary
matrix identically. -/
theorem homotopyEquivUnitaryGroup_toUnits (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    homotopyEquivUnitaryGroup n 𝕜 (Unitary.toUnits U) = U :=
  Units.polarUnitary_toUnits U

/-- Both `homotopyEquivUnitaryGroup` and its homotopy inverse preserve the identity matrix. -/
private theorem homotopyEquivUnitaryGroup_one_witness (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    homotopyEquivUnitaryGroup n 𝕜 1 = 1 ∧
      (homotopyEquivUnitaryGroup n 𝕜).symm 1 = 1 :=
  ⟨Units.polarUnitary_one,
    map_one (Unitary.toUnits : Matrix.unitaryGroup (Fin n) 𝕜 →* GL (Fin n) 𝕜)⟩

/-- For every `n : ℕ` and `RCLike` field `𝕜` (`ℝ` or `ℂ`), the general linear group
`GL (Fin n) 𝕜` has CW type. -/
theorem cwType (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TauCeti.CWType (GL (Fin n) 𝕜) :=
  let _ := unitaryGroup_cwType n 𝕜
  (homotopyEquivUnitaryGroup n 𝕜).cwType

end GeneralLinearGroup

end PaperLib.Matrix
