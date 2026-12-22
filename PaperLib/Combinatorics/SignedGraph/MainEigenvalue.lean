/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Signed Simple Graph Switching, Main Eigenvalues, and Acyclic Signatures

This module extends `PaperLib.Combinatorics.SignedGraph.Simple` and
`PaperLib.Combinatorics.SignedGraph.Spectrum` with Rademacher switching vectors, diagonal
switching conjugation, signed adjacency eigenspaces, main eigenvalues, orthonormal main-eigenvector
bases, Zaslavsky's acyclic switching lemma, and concrete witnesses on `pathGraph 2` and
`pathGraph 5`.

## Main declarations

- **Rademacher vectors & signed switchings**:
  `SimpleGraph.SignedGraph.rademacherVec`, `SimpleGraph.SignedGraph.subsetSwitching`,
  `SimpleGraph.SignedGraph.vertexSwitching`, `SimpleGraph.SignedGraph.pairSwitching`,
  `SimpleGraph.signedSwitch`, `SimpleGraph.SignedGraph.spectrumMultiset_switchBy`,
  `SimpleGraph.SignedGraph.eigenvalueMultiplicity_toAllPos`,
  `SimpleGraph.SignedGraph.eigenvalueMultiplicity_switchBy`,
  `SimpleGraph.spectrumMultiset_signedSwitch`,
  `SimpleGraph.eigenvalueMultiplicity_signedSwitch`.
- **Diagonal switching matrices & conjugation**:
  `SimpleGraph.SignedGraph.switchDiag`, `SimpleGraph.SignedGraph.adjMatrix_switchBy_eq_switchDiag`,
  `SimpleGraph.SignedGraph.mulVec_adjMatrix_switchBy_iff`.
- **Eigenspaces, distinct spectrum, main eigenvalues & main eigenbases**:
  `SimpleGraph.SignedGraph.eigenspace`, `SimpleGraph.SignedGraph.euclideanEigenspace`,
  `SimpleGraph.SignedGraph.eigenspaceEquivEuclideanEigenspace`,
  `SimpleGraph.SignedGraph.spec`, `SimpleGraph.SignedGraph.spec_toAllPos`,
  `SimpleGraph.spec_signedSwitch`,
  `SimpleGraph.SignedGraph.sum_eigenvalueMultiplicity_spec`,
  `SimpleGraph.SignedGraph.finrank_eigenspace_eq_eigenvalueMultiplicity`,
  `SimpleGraph.SignedGraph.mem_spec_iff_eigenspace_ne_bot`,
  `SimpleGraph.SignedGraph.exists_nonzero_eigenvector_of_mem_spec`,
  `SimpleGraph.SignedGraph.IsMainEigenvalue`, `SimpleGraph.SignedGraph.mainEigenvalues`,
  `SimpleGraph.SignedGraph.isMainEigenvalue_toAllPos_iff`,
  `SimpleGraph.SignedGraph.isMainEigenvalue_switchBy_iff`,
  `SimpleGraph.SignedGraph.isMainEigenvalue_signedSwitch_iff`,
  `SimpleGraph.SignedGraph.exists_orthonormalBasis_eigenspace_isMainVec`,
  `SimpleGraph.SignedGraph.forall_isMainEigenvalue_iff_exists_orthonormalEigenbasis_isMainVec`.
- **Acyclic signed simple graphs (Zaslavsky)**:
  `SimpleGraph.SignedGraph.IsAcyclic.exists_switchBy_toAllPos_eq`,
  `SimpleGraph.IsAcyclic.exists_signedSwitch_eq`.
- **Concrete witnesses**:
  `SimpleGraph.SignedGraph.not_forall_isMainEigenvalue_signedSwitch_pathGraph_two`,
  `SimpleGraph.SignedGraph.forall_isMainEigenvalue_signedSwitch_pathGraph_five`.

## References

* Saieed Akbari, Hitesh Kumar, Bojan Mohar, Shivaramakrishna Pragada, *The switching conjecture
  for main eigenvalues is asymptotically true*, arXiv:2609.27046 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Rademacher Vectors, Switching Potentials, and Signed Switchings -/

section RademacherAndSignedSwitch

variable {V : Type*}

namespace SignedGraph

/-- Real Rademacher vector `s : V → ℝ` associated with a switching potential `s : V → ℤˣ`. -/
def rademacherVec (s : V → ℤˣ) : V → ℝ :=
  fun v ↦ ((s v : ℤ) : ℝ)

/-- Definitional expansion of `SimpleGraph.SignedGraph.rademacherVec`. -/
theorem rademacherVec_def (s : V → ℤˣ) :
    rademacherVec s = fun v ↦ ((s v : ℤ) : ℝ) := by rfl

@[simp, grind =]
theorem rademacherVec_apply (s : V → ℤˣ) (v : V) :
    rademacherVec s v = ((s v : ℤ) : ℝ) := by rfl

/-- Subset switching potential `s_U` assigning `-1` on `U` and `1` outside `U`. -/
def subsetSwitching (U : Set V) [DecidablePred (· ∈ U)] : V → ℤˣ :=
  fun v ↦ if v ∈ U then -1 else 1

/-- Definitional expansion of `SimpleGraph.SignedGraph.subsetSwitching`. -/
theorem subsetSwitching_def (U : Set V) [DecidablePred (· ∈ U)] :
    subsetSwitching U = fun v ↦ if v ∈ U then -1 else 1 := by rfl

@[simp, grind =]
theorem subsetSwitching_apply (U : Set V) [DecidablePred (· ∈ U)] (v : V) :
    subsetSwitching U v = if v ∈ U then -1 else 1 := by rfl

/-- Single-vertex switching potential `s_v` assigning `-1` at `v` and `1` elsewhere. -/
def vertexSwitching [DecidableEq V] (v : V) : V → ℤˣ :=
  fun w ↦ if w = v then -1 else 1

/-- Definitional expansion of `SimpleGraph.SignedGraph.vertexSwitching`. -/
theorem vertexSwitching_def [DecidableEq V] (v : V) :
    vertexSwitching v = fun w ↦ if w = v then -1 else 1 := by rfl

@[simp, grind =]
theorem vertexSwitching_apply [DecidableEq V] (v w : V) :
    vertexSwitching v w = if w = v then -1 else 1 := by rfl

/-- Two-vertex switching potential `s_{u,v}` assigning `-1` on `{u, v}` and `1` elsewhere. -/
def pairSwitching [DecidableEq V] (u v : V) : V → ℤˣ :=
  fun w ↦ if w = u ∨ w = v then -1 else 1

/-- Definitional expansion of `SimpleGraph.SignedGraph.pairSwitching`. -/
theorem pairSwitching_def [DecidableEq V] (u v : V) :
    pairSwitching u v = fun w ↦ if w = u ∨ w = v then -1 else 1 := by rfl

@[simp, grind =]
theorem pairSwitching_apply [DecidableEq V] (u v w : V) :
    pairSwitching u v w = if w = u ∨ w = v then -1 else 1 := by rfl

end SignedGraph

/-- Signed simple graph `G^s` obtained by switching the all-positive signed graph `G.toAllPos`
by the potential `s : V → ℤˣ`. -/
@[expose] def signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) : SignedGraph V :=
  G.toAllPos.switchBy s

/-- Definitional expansion of `SimpleGraph.signedSwitch`. -/
theorem signedSwitch_def (G : SimpleGraph V) (s : V → ℤˣ) :
    G.signedSwitch s = G.toAllPos.switchBy s := by rfl

@[simp, grind =]
theorem ground_signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) :
    (G.signedSwitch s).ground = G := by rfl

@[simp, grind =]
theorem edgeSign_signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) {u v : V} (h : G.Adj u v) :
    (G.signedSwitch s).edgeSign h = s u * s v :=
  (SignedGraph.edgeSign_switchBy G.toAllPos s h).trans (by
    rw [SignedGraph.edgeSign_toAllPos, mul_one])

/-- Signed adjacency matrix of `G.signedSwitch s` agrees with `(G.toAllPos.switchBy s)`. -/
theorem adjMatrix_signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) (R : Type*) [Ring R] :
    (G.signedSwitch s).adjMatrix R = (G.toAllPos.switchBy s).adjMatrix R := by rfl

/-- Real characteristic polynomial of `G.signedSwitch s` equals `G.toAllPos.charpoly`. -/
@[simp, grind =]
theorem charpoly_signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) [Fintype V] :
    (G.signedSwitch s).charpoly = G.toAllPos.charpoly := by
  rw [signedSwitch_def, SignedGraph.charpoly_switchBy]

namespace SignedGraph

/-- Potential switching preserves the real spectrum multiset `S.spectrumMultiset`. -/
@[simp, grind =]
theorem spectrumMultiset_switchBy (S : SignedGraph V) (η : V → ℤˣ) [Fintype V] :
    (S.switchBy η).spectrumMultiset = S.spectrumMultiset := by
  rw [spectrumMultiset_def, spectrumMultiset_def, charpoly_switchBy]

/-- Potential switching preserves `S.eigenvalueMultiplicity μ`. -/
@[simp, grind =]
theorem eigenvalueMultiplicity_switchBy (S : SignedGraph V) (η : V → ℤˣ) [Fintype V] (μ : ℝ) :
    (S.switchBy η).eigenvalueMultiplicity μ = S.eigenvalueMultiplicity μ := by
  rw [eigenvalueMultiplicity_def, eigenvalueMultiplicity_def, spectrumMultiset_switchBy]

/-- Algebraic eigenvalue multiplicity of `G.toAllPos` agrees with `G.eigenvalueMultiplicity`. -/
@[simp, grind =]
theorem eigenvalueMultiplicity_toAllPos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) :
    G.toAllPos.eigenvalueMultiplicity μ = G.eigenvalueMultiplicity μ := by
  rw [eigenvalueMultiplicity_def, SimpleGraph.eigenvalueMultiplicity_def,
    spectrumMultiset_toAllPos]

end SignedGraph

/-- Real spectrum multiset of `G.signedSwitch s` equals `G.toAllPos.spectrumMultiset`. -/
@[simp, grind =]
theorem spectrumMultiset_signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) [Fintype V] :
    (G.signedSwitch s).spectrumMultiset = G.toAllPos.spectrumMultiset := by
  rw [signedSwitch_def, SignedGraph.spectrumMultiset_switchBy]

/-- Algebraic eigenvalue multiplicity of `G.signedSwitch s` equals
`G.toAllPos.eigenvalueMultiplicity`. -/
@[simp, grind =]
theorem eigenvalueMultiplicity_signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) [Fintype V]
    (μ : ℝ) :
    (G.signedSwitch s).eigenvalueMultiplicity μ = G.toAllPos.eigenvalueMultiplicity μ := by
  rw [signedSwitch_def, SignedGraph.eigenvalueMultiplicity_switchBy]

end RademacherAndSignedSwitch

/-! ### 2. Diagonal Switching Matrices and Adjacency Conjugation -/

section SwitchDiag

variable {V : Type*}

namespace SignedGraph

/-- Diagonal `±1` matrix `D_s` associated with a switching potential `s : V → ℤˣ` over `R`. -/
def switchDiag (s : V → ℤˣ) (R : Type*) [Ring R] [DecidableEq V] : Matrix V V R :=
  Matrix.diagonal fun v ↦ ((s v : ℤ) : R)

/-- Definitional expansion of `SimpleGraph.SignedGraph.switchDiag`. -/
theorem switchDiag_def (s : V → ℤˣ) (R : Type*) [Ring R] [DecidableEq V] :
    switchDiag s R = Matrix.diagonal fun v ↦ ((s v : ℤ) : R) := by rfl

@[simp, grind =]
theorem switchDiag_apply_self [DecidableEq V] (s : V → ℤˣ) (R : Type*) [Ring R] (v : V) :
    switchDiag s R v v = ((s v : ℤ) : R) := by
  simp [switchDiag_def]

@[simp, grind =]
theorem switchDiag_apply_ne [DecidableEq V] (s : V → ℤˣ) (R : Type*) [Ring R] {u v : V}
    (h : u ≠ v) : switchDiag s R u v = 0 := by
  simp [switchDiag_def, h]

@[simp]
theorem switchDiag_mul_self [Fintype V] [DecidableEq V] (s : V → ℤˣ) (R : Type*) [Ring R] :
    switchDiag s R * switchDiag s R = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have hmul : ((s u : ℤ) : R) * ((s u : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    simp [switchDiag_def, hmul]
  · simp [switchDiag_def, huv]

/-- The diagonal switching matrix `D_s` is symmetric. -/
theorem switchDiag_transpose [DecidableEq V] (s : V → ℤˣ) (R : Type*) [Ring R] :
    (switchDiag s R)ᵀ = switchDiag s R :=
  Matrix.diagonal_transpose _

/-- Applying `D_s` twice returns the original vector: `D_s (D_s x) = x`. -/
theorem switchDiag_mulVec_switchDiag [Fintype V] [DecidableEq V] (s : V → ℤˣ) (R : Type*)
    [Ring R] (x : V → R) :
    switchDiag s R *ᵥ (switchDiag s R *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, switchDiag_mul_self, Matrix.one_mulVec]

/-- Switching preserves dot products over commutative rings: `(D_s x) ⬝ᵥ (D_s y) = x ⬝ᵥ y`. -/
theorem dotProduct_switchDiag_mulVec [Fintype V] [DecidableEq V] (s : V → ℤˣ) (R : Type*)
    [CommRing R] (x y : V → R) :
    (switchDiag s R *ᵥ x) ⬝ᵥ (switchDiag s R *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, switchDiag_transpose,
    Matrix.vecMul_vecMul, switchDiag_mul_self, Matrix.vecMul_one]

/-- Dot product of the all-ones vector with `D_s x` equals `rademacherVec s ⬝ᵥ x`. -/
theorem dotProduct_allOnes_switchDiag_mulVec [Fintype V] [DecidableEq V] (s : V → ℤˣ)
    (x : V → ℝ) :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (switchDiag s ℝ *ᵥ x) = rademacherVec s ⬝ᵥ x := by
  simp [dotProduct, switchDiag_def, Matrix.mulVec_diagonal]

/-- Switching conjugates the signed adjacency matrix by `D_s`: `A(S.switchBy s) = D_s A(S) D_s`.
-/
theorem adjMatrix_switchBy_eq_switchDiag [Fintype V] [DecidableEq V] (S : SignedGraph V)
    (s : V → ℤˣ) (R : Type*) [Ring R] :
    (S.switchBy s).adjMatrix R = switchDiag s R * S.adjMatrix R * switchDiag s R :=
  S.adjMatrix_switchBy s R

/-- Switching equivalence for eigenvectors: `D_s x` is a `μ`-eigenvector of `S.switchBy s`
if and only if `x` is a `μ`-eigenvector of `S`. -/
theorem mulVec_adjMatrix_switchBy_iff [Fintype V] [DecidableEq V] (S : SignedGraph V)
    (s : V → ℤˣ) (μ : ℝ) (x : V → ℝ) :
    (S.switchBy s).adjMatrix ℝ *ᵥ (switchDiag s ℝ *ᵥ x) = μ • (switchDiag s ℝ *ᵥ x) ↔
      S.adjMatrix ℝ *ᵥ x = μ • x := by
  rw [S.adjMatrix_switchBy_eq_switchDiag s ℝ,
    ← Matrix.mulVec_mulVec (M := switchDiag s ℝ * S.adjMatrix ℝ) (N := switchDiag s ℝ),
    switchDiag_mulVec_switchDiag, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (switchDiag s ℝ *ᵥ ·) h
    rw [switchDiag_mulVec_switchDiag, Matrix.mulVec_smul, switchDiag_mulVec_switchDiag] at h'
    exact h'
  · intro h
    rw [h, Matrix.mulVec_smul]

end SignedGraph

end SwitchDiag

/-! ### 3. Eigenspaces, Distinct Spectrum, Main Eigenvalues, and Main Eigenbases -/

section MainEigenvalues

variable {V : Type*}

namespace SignedGraph

/-- Real `μ`-eigenspace of the signed adjacency matrix `S.adjMatrix ℝ`. -/
noncomputable def eigenspace (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    Submodule ℝ (V → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin (S.adjMatrix ℝ) - μ • LinearMap.id)

/-- Definitional expansion of `SimpleGraph.SignedGraph.eigenspace`. -/
theorem eigenspace_def (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    S.eigenspace μ =
      LinearMap.ker (Matrix.mulVecLin (S.adjMatrix ℝ) - μ • LinearMap.id) := by rfl

@[simp, grind =]
theorem mem_eigenspace_iff (S : SignedGraph V) [Fintype V] (μ : ℝ) (x : V → ℝ) :
    x ∈ S.eigenspace μ ↔ S.adjMatrix ℝ *ᵥ x = μ • x := by
  rw [eigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Matrix.mulVecLin_apply]

@[simp, grind =]
theorem eigenspace_toAllPos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) :
    G.toAllPos.eigenspace μ = G.eigenspace μ := by
  ext x
  simp [SimpleGraph.mem_eigenspace_iff]

/-- Real Euclidean `μ`-eigenspace of `S` inside `EuclideanSpace ℝ V`. -/
noncomputable def euclideanEigenspace (S : SignedGraph V) [Fintype V] [DecidableEq V] (μ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  LinearMap.ker (Matrix.toEuclideanLin (S.adjMatrix ℝ) - μ • LinearMap.id)

/-- Definitional expansion of `SimpleGraph.SignedGraph.euclideanEigenspace`. -/
theorem euclideanEigenspace_def (S : SignedGraph V) [Fintype V] [DecidableEq V] (μ : ℝ) :
    S.euclideanEigenspace μ =
      LinearMap.ker (Matrix.toEuclideanLin (S.adjMatrix ℝ) - μ • LinearMap.id) := by rfl

@[simp, grind =]
theorem mem_euclideanEigenspace_iff (S : SignedGraph V) [Fintype V] [DecidableEq V] (μ : ℝ)
    (x : EuclideanSpace ℝ V) :
    x ∈ S.euclideanEigenspace μ ↔ S.adjMatrix ℝ *ᵥ x.ofLp = μ • x.ofLp := by
  rw [euclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Matrix.toLpLin_apply]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h,
    fun h ↦ WithLp.ofLp_injective 2 (by simpa using h)⟩

/-- Linear equivalence between `S.eigenspace μ` and `S.euclideanEigenspace μ`. -/
noncomputable def eigenspaceEquivEuclideanEigenspace (S : SignedGraph V) [Fintype V]
    [DecidableEq V] (μ : ℝ) :
    S.eigenspace μ ≃ₗ[ℝ] S.euclideanEigenspace μ where
  toFun x := ⟨WithLp.toLp 2 x.val, (S.mem_euclideanEigenspace_iff μ _).mpr
    ((S.mem_eigenspace_iff μ x.val).mp x.property)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun y := ⟨y.val.ofLp, (S.mem_eigenspace_iff μ _).mpr
    ((S.mem_euclideanEigenspace_iff μ y.val).mp y.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (WithLp.ofLp_injective 2 rfl)

/-- Dimension equality between `S.euclideanEigenspace μ` and `S.eigenspace μ`. -/
theorem finrank_euclideanEigenspace_eq_finrank_eigenspace (S : SignedGraph V) [Fintype V]
    [DecidableEq V] (μ : ℝ) :
    Module.finrank ℝ (S.euclideanEigenspace μ) = Module.finrank ℝ (S.eigenspace μ) :=
  (S.eigenspaceEquivEuclideanEigenspace μ).symm.finrank_eq

private lemma euclideanEigenspace_eq_moduleEnd (S : SignedGraph V) [Fintype V] [DecidableEq V]
    (θ : ℝ) :
    S.euclideanEigenspace θ = Module.End.eigenspace (Matrix.toEuclideanLin (S.adjMatrix ℝ)) θ := by
  ext x
  rw [euclideanEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Module.End.mem_eigenspace_iff]

/-- Distinct Euclidean eigenspaces of `S` are orthogonal. -/
theorem isOrtho_euclideanEigenspace (S : SignedGraph V) [Fintype V] [DecidableEq V]
    {μ ν : ℝ} (hne : μ ≠ ν) :
    S.euclideanEigenspace μ ⟂ S.euclideanEigenspace ν := by
  have hsym : (Matrix.toEuclideanLin (S.adjMatrix ℝ)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr S.isHermitian_adjMatrix_real
  rw [S.euclideanEigenspace_eq_moduleEnd μ, S.euclideanEigenspace_eq_moduleEnd ν]
  intro x hx y hy
  exact hsym.orthogonalFamily_eigenspaces hne.symm ⟨y, hy⟩ ⟨x, hx⟩

/-- Eigenvectors of `S` belonging to distinct eigenvalues have zero dot product. -/
theorem dotProduct_eq_zero_of_mem_eigenspace_ne (S : SignedGraph V) [Fintype V]
    {μ ν : ℝ} (hne : μ ≠ ν) {x y : V → ℝ} (hx : x ∈ S.eigenspace μ) (hy : y ∈ S.eigenspace ν) :
    x ⬝ᵥ y = 0 := by
  classical
  have h := (S.isOrtho_euclideanEigenspace hne).inner_eq
    ((S.mem_euclideanEigenspace_iff μ (WithLp.toLp 2 x)).mpr ((S.mem_eigenspace_iff μ x).mp hx))
    ((S.mem_euclideanEigenspace_iff ν (WithLp.toLp 2 y)).mpr ((S.mem_eigenspace_iff ν y).mp hy))
  rw [EuclideanSpace.inner_toLp_toLp] at h
  simpa [dotProduct, mul_comm] using h

/-- Finset of distinct real eigenvalues `spec(S)` of `S`. -/
noncomputable def spec (S : SignedGraph V) [Fintype V] : Finset ℝ := by
  classical exact S.spectrumMultiset.toFinset

/-- Definitional expansion of `SimpleGraph.SignedGraph.spec`. -/
theorem spec_def (S : SignedGraph V) [Fintype V] :
    S.spec = by classical exact S.spectrumMultiset.toFinset := by rfl

/-- Potential switching preserves the set of distinct real eigenvalues `S.spec`. -/
@[simp, grind =]
theorem spec_switchBy (S : SignedGraph V) (η : V → ℤˣ) [Fintype V] :
    (S.switchBy η).spec = S.spec := by
  classical
  simp only [spec_def, spectrumMultiset_switchBy]

/-- Distinct spectrum of `G.toAllPos` agrees with `G.spectrumMultiset.toFinset`. -/
theorem spec_toAllPos (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.toAllPos.spec = G.spectrumMultiset.toFinset := by
  classical
  rw [spec_def, spectrumMultiset_toAllPos]

end SignedGraph

/-- Distinct real eigenvalues of `G.signedSwitch s` coincide with `G.toAllPos.spec`. -/
@[simp, grind =]
theorem spec_signedSwitch (G : SimpleGraph V) (s : V → ℤˣ) [Fintype V] :
    (G.signedSwitch s).spec = G.toAllPos.spec := by
  rw [signedSwitch_def, SignedGraph.spec_switchBy]

namespace SignedGraph

/-- Multiplicities over `S.spec` sum to `Fintype.card V`. -/
theorem sum_eigenvalueMultiplicity_spec (S : SignedGraph V) [Fintype V] :
    ∑ μ ∈ S.spec, S.eigenvalueMultiplicity μ = Fintype.card V := by
  classical
  rw [← S.card_spectrumMultiset, spec_def]
  simp only [eigenvalueMultiplicity_def]
  exact Multiset.toFinset_sum_count_eq S.spectrumMultiset

/-- Geometric multiplicity equals algebraic multiplicity for every finite signed simple graph `S`.
-/
theorem finrank_eigenspace_eq_eigenvalueMultiplicity (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    Module.finrank ℝ (S.eigenspace μ) = S.eigenvalueMultiplicity μ := by
  classical
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr S.isHermitian_adjMatrix_real
  rw [← S.finrank_euclideanEigenspace_eq_finrank_eigenspace, S.euclideanEigenspace_eq_moduleEnd μ,
    ← hsym.card_filter_eigenvalues_eq finrank_euclideanSpace μ,
    eigenvalueMultiplicity_def, S.spectrumMultiset_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- A real number `μ` belongs to `S.spec` if and only if `S.eigenspace μ ≠ ⊥`. -/
theorem mem_spec_iff_eigenspace_ne_bot (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    μ ∈ S.spec ↔ S.eigenspace μ ≠ ⊥ := by
  classical
  rw [spec_def]
  convert_to μ ∈ S.spectrumMultiset.toFinset ↔ S.eigenspace μ ≠ ⊥ using 2
  rw [Multiset.mem_toFinset, ← Multiset.count_pos, ← S.eigenvalueMultiplicity_def,
    ← S.finrank_eigenspace_eq_eigenvalueMultiplicity, Nat.pos_iff_ne_zero, ne_eq,
    Submodule.finrank_eq_zero]

/-- Every eigenvalue `μ ∈ S.spec` admits a nonzero eigenvector in `S.eigenspace μ`. -/
theorem exists_nonzero_eigenvector_of_mem_spec (S : SignedGraph V) [Fintype V] {μ : ℝ}
    (hμ : μ ∈ S.spec) :
    ∃ x ∈ S.eigenspace μ, x ≠ 0 := by
  have hne := (S.mem_spec_iff_eigenspace_ne_bot μ).mp hμ
  rw [Submodule.ne_bot_iff] at hne
  rcases hne with ⟨x, hx, hx0⟩
  exact ⟨x, hx, hx0⟩

/-- A real number `μ` is a **main eigenvalue** of a finite signed simple graph `S` if
`S.eigenspace μ` contains a vector with nonzero coordinate sum. -/
def IsMainEigenvalue (S : SignedGraph V) [Fintype V] (μ : ℝ) : Prop :=
  ∃ x ∈ S.eigenspace μ, ∑ v : V, x v ≠ 0

/-- Definitional expansion of `SimpleGraph.SignedGraph.IsMainEigenvalue`. -/
theorem isMainEigenvalue_def (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    S.IsMainEigenvalue μ ↔ ∃ x ∈ S.eigenspace μ, ∑ v : V, x v ≠ 0 := Iff.rfl

/-- Characterization of `SimpleGraph.SignedGraph.IsMainEigenvalue` in terms of `S.adjMatrix ℝ`.
-/
theorem isMainEigenvalue_iff (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    S.IsMainEigenvalue μ ↔ ∃ x : V → ℝ, S.adjMatrix ℝ *ᵥ x = μ • x ∧ ∑ v : V, x v ≠ 0 := by
  simp only [isMainEigenvalue_def, mem_eigenspace_iff]

/-- The set of real main eigenvalues of a finite signed simple graph `S`. -/
def mainEigenvalues (S : SignedGraph V) [Fintype V] : Set ℝ :=
  {μ | S.IsMainEigenvalue μ}

/-- Definitional expansion of `SimpleGraph.SignedGraph.mainEigenvalues`. -/
theorem mainEigenvalues_def (S : SignedGraph V) [Fintype V] :
    S.mainEigenvalues = {μ | S.IsMainEigenvalue μ} := by rfl

@[simp, grind =]
theorem mem_mainEigenvalues_iff (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    μ ∈ S.mainEigenvalues ↔ S.IsMainEigenvalue μ := Iff.rfl

/-- Every main eigenvalue of `S` belongs to `S.spec`. -/
theorem isMainEigenvalue_mem_spec {S : SignedGraph V} [Fintype V] {μ : ℝ}
    (h : S.IsMainEigenvalue μ) : μ ∈ S.spec := by
  rw [S.mem_spec_iff_eigenspace_ne_bot]
  rcases h with ⟨x, hx, hxsum⟩
  rw [Submodule.ne_bot_iff]
  exact ⟨x, hx, fun hx0 ↦ hxsum (by simp [hx0])⟩

/-- Main eigenvalues of `G.toAllPos` agree with `SimpleGraph.IsMainEigenvalue` of `G`. -/
@[simp, grind =]
theorem isMainEigenvalue_toAllPos_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (μ : ℝ) :
    G.toAllPos.IsMainEigenvalue μ ↔ G.IsMainEigenvalue μ := by
  rw [isMainEigenvalue_iff, SimpleGraph.isMainEigenvalue_iff]
  refine exists_congr fun x ↦ ?_
  rw [adjMatrix_toAllPos]

/-- `μ` is a main eigenvalue of `S.switchBy s` if and only if some `μ`-eigenvector of `S` has
nonzero dot product with `rademacherVec s`. -/
theorem isMainEigenvalue_switchBy_iff (S : SignedGraph V) [Fintype V] (s : V → ℤˣ) (μ : ℝ) :
    (S.switchBy s).IsMainEigenvalue μ ↔
      ∃ x ∈ S.eigenspace μ, rademacherVec s ⬝ᵥ x ≠ 0 := by
  classical
  rw [isMainEigenvalue_def]
  constructor
  · rintro ⟨y, hy, hysum⟩
    have hy' : S.adjMatrix ℝ *ᵥ (switchDiag s ℝ *ᵥ y) = μ • (switchDiag s ℝ *ᵥ y) := by
      have hmul := (S.mulVec_adjMatrix_switchBy_iff s μ (switchDiag s ℝ *ᵥ y)).mp
      rw [switchDiag_mulVec_switchDiag] at hmul
      exact hmul ((mem_eigenspace_iff _ _ _).mp hy)
    refine ⟨switchDiag s ℝ *ᵥ y, (mem_eigenspace_iff S μ _).mpr hy', ?_⟩
    rw [← dotProduct_allOnes_switchDiag_mulVec, switchDiag_mulVec_switchDiag]
    simpa [dotProduct] using hysum
  · rintro ⟨x, hx, hdot⟩
    refine ⟨switchDiag s ℝ *ᵥ x, ?_, ?_⟩
    · rw [mem_eigenspace_iff, S.mulVec_adjMatrix_switchBy_iff s μ x]
      exact (mem_eigenspace_iff S μ x).mp hx
    · have hsum : ∑ v : V, (switchDiag s ℝ *ᵥ x) v =
          (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (switchDiag s ℝ *ᵥ x) := by simp [dotProduct]
      rw [hsum, dotProduct_allOnes_switchDiag_mulVec]
      exact hdot

/-- A scalar `μ` is a main eigenvalue of `G.signedSwitch s` if and only if some `μ`-eigenvector
of `G` has nonzero dot product with `rademacherVec s`. -/
theorem isMainEigenvalue_signedSwitch_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (s : V → ℤˣ) (μ : ℝ) :
    (G.signedSwitch s).IsMainEigenvalue μ ↔
      ∃ x ∈ G.eigenspace μ, rademacherVec s ⬝ᵥ x ≠ 0 := by
  rw [signedSwitch_def, isMainEigenvalue_switchBy_iff, eigenspace_toAllPos]

/-- Switching-eigenbasis lemma (single eigenspace): if `μ` is a main eigenvalue of `S`, then
`S.euclideanEigenspace μ` admits an orthonormal basis consisting entirely of main eigenvectors. -/
theorem exists_orthonormalBasis_eigenspace_isMainVec (S : SignedGraph V) [Fintype V] [DecidableEq V]
    {μ : ℝ} (hμ : S.IsMainEigenvalue μ) :
    ∃ b : OrthonormalBasis (Fin (S.eigenvalueMultiplicity μ)) ℝ (S.euclideanEigenspace μ),
      ∀ j, ∑ v : V, (b j).val.ofLp v ≠ 0 := by
  rcases hμ with ⟨x₀, hx₀mem, hx₀sum⟩
  let jE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let E := S.euclideanEigenspace μ
  let p : EuclideanSpace ℝ V := E.starProjection jE
  have hp_mem : p ∈ E := E.starProjection_apply_mem jE
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hz : WithLp.toLp 2 x₀ ∈ E :=
      (S.mem_euclideanEigenspace_iff μ _).mpr ((S.mem_eigenspace_iff μ x₀).mp hx₀mem)
    have horth := E.starProjection_inner_eq_zero jE (WithLp.toLp 2 x₀) hz
    change inner ℝ (jE - p) (WithLp.toLp 2 x₀) = 0 at horth
    rw [hp0, sub_zero, EuclideanSpace.inner_toLp_toLp] at horth
    apply hx₀sum
    simpa [jE, dotProduct] using horth
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  let e₀E : EuclideanSpace ℝ V := ‖p‖⁻¹ • p
  have he₀_mem : e₀E ∈ E := E.smul_mem _ hp_mem
  let e₀ : E := ⟨e₀E, he₀_mem⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖‖p‖⁻¹ • p‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hinner_jE_p : inner ℝ jE p = ‖p‖ ^ 2 := by
    have hsub : inner ℝ (jE - p) p = 0 := E.starProjection_inner_eq_zero jE p hp_mem
    change inner ℝ (jE - p) p = 0 at hsub
    rw [inner_sub_left, sub_eq_zero] at hsub
    rw [hsub, real_inner_self_eq_norm_sq]
  have hinner_jE_e₀ : inner ℝ jE e₀E = ‖p‖ := by
    change inner ℝ jE (‖p‖⁻¹ • p) = ‖p‖
    rw [inner_smul_right, hinner_jE_p, sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  let m := S.eigenvalueMultiplicity μ
  have hm_eq : Module.finrank ℝ E = m := by
    rw [S.finrank_euclideanEigenspace_eq_finrank_eigenspace,
      S.finrank_eigenspace_eq_eigenvalueMultiplicity]
  have hm_pos : 0 < m := by
    have he₀_ne : e₀E ≠ 0 := by
      intro h0
      have hnorm0 : ‖e₀‖ = 0 := by simp [e₀, h0]
      linarith
    have hE_ne : E ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨e₀E, he₀_mem, he₀_ne⟩
    rw [← hm_eq, Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    exact hE_ne
  let z0 : Fin m := ⟨0, hm_pos⟩
  have horth_set : Orthonormal ℝ (({z0} : Set (Fin m)).domRestrict (fun _ ↦ e₀)) := by
    refine ⟨fun _ ↦ he₀_norm, fun {i j} hij ↦ ?_⟩
    exfalso
    exact hij (Subtype.ext (i.property.trans j.property.symm))
  obtain ⟨eBasis, heBasis_eq⟩ := horth_set.exists_orthonormalBasis_extension_of_card_eq (by
    rw [hm_eq, Fintype.card_fin])
  have heBasis0 : eBasis z0 = e₀ := heBasis_eq z0 (Set.mem_singleton z0)
  have hinner_jE_eBasis : ∀ i : Fin m, i ≠ z0 → inner ℝ jE (eBasis i).val = 0 := fun i hi ↦ by
    have hi_e₀ : inner ℝ p (eBasis i).val = 0 := by
      have hi_sub : inner ℝ e₀ (eBasis i) = 0 := by
        rw [← heBasis0]
        exact eBasis.orthonormal.2 hi.symm
      rw [Submodule.coe_inner] at hi_sub
      change inner ℝ (‖p‖⁻¹ • p) (eBasis i).val = 0 at hi_sub
      rw [inner_smul_left, RCLike.conj_to_real] at hi_sub
      exact (mul_eq_zero.mp hi_sub).resolve_left (inv_ne_zero hnorm_pos.ne')
    have hsub : inner ℝ (jE - p) (eBasis i).val = 0 :=
      E.starProjection_inner_eq_zero jE (eBasis i).val (eBasis i).property
    change inner ℝ (jE - p) (eBasis i).val = 0 at hsub
    rw [inner_sub_left] at hsub
    linarith
  let rowV : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt m)⁻¹
  have hrowV : rowV * rowVᴴ = 1 := by
    ext a b
    fin_cases a; fin_cases b
    have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [Matrix.conjTranspose_apply, star_trivial, rowV, Matrix.of_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_inv, Real.mul_self_sqrt hmR_pos.le, mul_inv_cancel₀ hmR_pos.ne']
  obtain ⟨Q, hQQ, hQsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq rowV
    (fun a b _ ↦ Subsingleton.elim a b : Function.Injective (fun _ : Fin 1 ↦ z0)) hrowV
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQQ
  have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQ
  have hQ_z0 : ∀ j : Fin m, Q z0 j = (Real.sqrt m)⁻¹ := fun j ↦ by
    have hsub0 := congrArg (fun M : Matrix (Fin 1) (Fin m) ℝ ↦ M 0 j) hQsub
    simpa [rowV, Matrix.of_apply, Matrix.submatrix_apply] using hsub0
  let q : Fin m → Fin m → ℝ := fun i j ↦ Q i j
  let y : Fin m → E := fun j ↦ ∑ i : Fin m, q i j • eBasis i
  have hy_orth : Orthonormal ℝ y := by
    rw [orthonormal_iff_ite]
    intro j k
    have hstep : inner ℝ (y j) (y k) = ∑ i : Fin m, q i j * q i k := by
      dsimp only [y]
      simp only [Submodule.coe_inner, Submodule.coe_sum, Submodule.coe_smul]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · have hunit : inner ℝ (eBasis i).val (eBasis i).val = 1 := by
          rw [← Submodule.coe_inner, real_inner_self_eq_norm_sq,
            eBasis.orthonormal.1 i, one_pow]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hunit, mul_one]
      · intro l _ hli
        have hperp : inner ℝ (eBasis i).val (eBasis l).val = 0 := by
          rw [← Submodule.coe_inner]
          exact eBasis.orthonormal.2 hli.symm
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hperp, mul_zero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hstep]
    have hjk := congrFun (congrFun hQTQ j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
    exact hjk
  let b0 := basisOfLinearIndependentOfCardEqFinrank' y hy_orth.linearIndependent
    (by rw [hm_eq, Fintype.card_fin])
  have hb0_orth : Orthonormal ℝ b0 := by rwa [coe_basisOfLinearIndependentOfCardEqFinrank']
  let yBasis : OrthonormalBasis (Fin m) ℝ E := b0.toOrthonormalBasis hb0_orth
  refine ⟨yBasis, fun j ↦ ?_⟩
  have hyBasis_j : yBasis j = y j := by simp [yBasis, b0]
  rw [hyBasis_j]
  have hsum_inner : ∑ v : V, (y j).val.ofLp v = inner ℝ jE (y j).val := by
    simp [jE, PiLp.inner_apply]
  rw [hsum_inner]
  simp only [y, Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single z0 (fun i _ hiz ↦ by rw [hinner_jE_eBasis i hiz, mul_zero])
    (fun hz ↦ absurd (Finset.mem_univ z0) hz), heBasis0, hinner_jE_e₀]
  have hsqrt_ne : (Real.sqrt m)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm_pos))
  simpa [q] using mul_ne_zero (hQ_z0 j ▸ hsqrt_ne) hnorm_pos.ne'

/-- **Switching eigenbasis equivalence**: all distinct eigenvalues of `S` are main if and only
if `EuclideanSpace ℝ V` admits an orthonormal eigenbasis of `S` consisting exclusively of main
eigenvectors. -/
theorem forall_isMainEigenvalue_iff_exists_orthonormalEigenbasis_isMainVec
    (S : SignedGraph V) [Fintype V] :
    (∀ μ ∈ S.spec, S.IsMainEigenvalue μ) ↔
      ∃ (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
        (lam : Fin (Fintype.card V) → ℝ),
        ∀ j : Fin (Fintype.card V),
          S.adjMatrix ℝ *ᵥ (b j).ofLp = lam j • (b j).ofLp ∧ ∑ v : V, (b j).ofLp v ≠ 0 := by
  classical
  constructor
  · intro hall
    choose b hb_main using fun (μ : S.spec) ↦
      S.exists_orthonormalBasis_eigenspace_isMainVec (hall μ.val μ.property)
    let ι := (μ : S.spec) × Fin (S.eigenvalueMultiplicity μ.val)
    have hcard : Fintype.card ι = Fintype.card V := by
      simp only [ι, Fintype.card_sigma, Fintype.card_fin]
      rw [Finset.sum_coe_sort S.spec (fun μ ↦ S.eigenvalueMultiplicity μ),
        S.sum_eigenvalueMultiplicity_spec]
    let e := Fintype.equivFinOfCardEq hcard
    let vec : ι → EuclideanSpace ℝ V := fun ⟨μ, k⟩ ↦ (b μ k).val
    have hvec_orth : Orthonormal ℝ vec := by
      refine ⟨fun ⟨μ, k⟩ ↦ (b μ).orthonormal.1 k, fun {p q} hpq ↦ ?_⟩
      rcases p with ⟨μ, k⟩; rcases q with ⟨ν, l⟩
      by_cases hμν : μ = ν
      · subst hμν
        have hkl : k ≠ l := fun h ↦ hpq (by subst h; rfl)
        exact (b μ).orthonormal.2 hkl
      · exact (S.isOrtho_euclideanEigenspace (Subtype.coe_ne_coe.mpr hμν)).inner_eq
          (b μ k).property (b ν l).property
    let f : Fin (Fintype.card V) → EuclideanSpace ℝ V := vec ∘ e.symm
    have hf_orth : Orthonormal ℝ f := hvec_orth.comp e.symm e.symm.injective
    let fb0 := basisOfLinearIndependentOfCardEqFinrank' f hf_orth.linearIndependent
      ((Fintype.card_fin (Fintype.card V)).trans finrank_euclideanSpace.symm)
    have hfb0_orth : Orthonormal ℝ fb0 := by rwa [coe_basisOfLinearIndependentOfCardEqFinrank']
    let fBasis : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      fb0.toOrthonormalBasis hfb0_orth
    refine ⟨fBasis, fun j ↦ (e.symm j).1.val, fun j ↦ ?_⟩
    have hfj : fBasis j = f j := by simp [fBasis, fb0]
    rw [hfj]
    refine ⟨?_, hb_main (e.symm j).1 (e.symm j).2⟩
    exact (S.mem_euclideanEigenspace_iff (e.symm j).1.val _).mp (b (e.symm j).1
        (e.symm j).2).property
  · rintro ⟨b, lam, hb⟩ μ hμ
    obtain ⟨x, hxmem, hxne⟩ := S.exists_nonzero_eigenvector_of_mem_spec hμ
    let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
    have hcoeff : ∀ j, lam j ≠ μ → (b.repr xE).ofLp j = 0 := fun j hne ↦ by
      have hsymm := ((Matrix.isSymmetric_toEuclideanLin_iff.mpr S.isHermitian_adjMatrix_real)
        (b j) xE).symm
      have hxE : Matrix.toEuclideanLin (S.adjMatrix ℝ) xE = μ • xE := by
        ext v
        simpa [Matrix.toLpLin_apply, xE] using congrFun ((S.mem_eigenspace_iff μ x).mp hxmem) v
      have hbj : Matrix.toEuclideanLin (S.adjMatrix ℝ) (b j) = lam j • b j := by
        ext v; simpa [Matrix.toLpLin_apply] using congrFun (hb j).1 v
      rw [hxE, hbj, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
        ← b.repr_apply_apply] at hsymm
      exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hne)
    have hnz : ∃ j, (b.repr xE).ofLp j ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hx0 : xE = 0 := by
        rw [← b.sum_repr xE]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
      exact hxne (funext fun v ↦
        by simpa [xE] using congrArg (fun y : EuclideanSpace ℝ V ↦ y v) hx0)
    obtain ⟨j, hj⟩ := hnz
    have hlam : lam j = μ := by
      by_contra hne
      exact hj (hcoeff j hne)
    exact ⟨(b j).ofLp, (S.mem_eigenspace_iff μ _).mpr (by rw [← hlam]; exact (hb j).1), (hb j).2⟩

end SignedGraph

end MainEigenvalues

/-! ### 4. Acyclic Signed Simple Graphs (Zaslavsky's Switching Lemma) -/

section AcyclicSwitching

namespace SignedGraph

/-- **Zaslavsky's acyclic switching lemma (1982)**: every signed simple graph on a finite acyclic
ground graph (forest or tree) is switching-equivalent to its all-positive graph `S.ground.toAllPos`.
-/
theorem IsAcyclic.exists_switchBy_toAllPos_eq {V : Type*} [Finite V] (S : SignedGraph V)
    (hacyc : S.ground.IsAcyclic) :
    ∃ s : V → ℤˣ, S = S.ground.toAllPos.switchBy s := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n := ⟨_, rfl⟩
  induction n generalizing V with
  | zero =>
    have instFin : Fintype V := Fintype.ofFinite V
    have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by rwa [← Nat.card_eq_fintype_card])
    exact ⟨isEmptyElim, ext_edgeSign rfl fun u _ _ _ ↦ (hEmpty.false u).elim⟩
  | succ n ih =>
    have instFin : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card] at hn
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hvdeg⟩ := hacyc.exists_degree_le_one
    let V' := {u : V // u ≠ v}
    have hcardV' : Nat.card V' = n := by
      rw [Nat.card_eq_fintype_card]
      have hc : Fintype.card V' = Fintype.card V - 1 := by simp [V', Fintype.card_unique]
      omega
    let S' : SignedGraph V' := S.deleteVertex v
    have hacyc' : S'.ground.IsAcyclic :=
      hacyc.embedding (SimpleGraph.Embedding.induce {w : V | w ≠ v})
    obtain ⟨s', hs'⟩ := ih S' hacyc' hcardV'
    have hswitch : ∀ ⦃u w : V'⦄ (h : S.ground.Adj u.val w.val), S.edgeSign h = s' u * s' w := by
      intro u w h
      have h' : S'.ground.Adj u w := h
      have hs'_apply := (ext_edgeSign_iff.mp hs').2 h' h'
      have hs'_rhs : (S'.ground.toAllPos.switchBy s').edgeSign h' = s' u * s' w :=
        (edgeSign_switchBy S'.ground.toAllPos s' h').trans (by rw [edgeSign_toAllPos, mul_one])
      rw [hs'_rhs] at hs'_apply
      exact (S.edgeSign_deleteVertex v h).symm.trans hs'_apply
    by_cases hnbr : ∃ w : V, S.ground.Adj v w
    · let w := Classical.choose hnbr
      have hvw : S.ground.Adj v w := Classical.choose_spec hnbr
      let sv : ℤˣ := s' ⟨w, hvw.ne.symm⟩ * S.edgeSign hvw
      let s : V → ℤˣ := fun x ↦ if hx : x = v then sv else s' ⟨x, hx⟩
      refine ⟨s, ext_edgeSign rfl fun x y hxy hxy' ↦ ?_⟩
      have hrhs : (S.ground.toAllPos.switchBy s).edgeSign hxy' = s x * s y :=
        (edgeSign_switchBy S.ground.toAllPos s hxy).trans (by rw [edgeSign_toAllPos, mul_one])
      rw [hrhs]
      by_cases hx : x = v
      · subst hx
        have hxy_ne : y ≠ x := hxy.ne.symm
        have hyw : y = w := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hvdeg
          exact Finset.card_le_one.mp hvdeg y ((SimpleGraph.mem_neighborFinset ..).mpr hxy)
            w ((SimpleGraph.mem_neighborFinset ..).mpr hvw)
        subst hyw
        simp only [s, ↓reduceDIte, hxy_ne, sv]
        rw [mul_right_comm (s' _), Int.units_mul_self, one_mul]
      · by_cases hy : y = v
        · subst hy
          have hxw : x = w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hvdeg
            exact Finset.card_le_one.mp hvdeg x
              ((SimpleGraph.mem_neighborFinset ..).mpr hxy.symm)
              w ((SimpleGraph.mem_neighborFinset ..).mpr hvw)
          subst hxw
          simp only [s, hx, ↓reduceDIte, sv]
          rw [← mul_assoc, Int.units_mul_self, one_mul]
          exact (S.edgeSign_symm hxy).symm.trans (S.edgeSign_congr rfl rfl hxy.symm hvw)
        · simp only [s, hx, hy, ↓reduceDIte]
          exact hswitch (u := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy
    · let s : V → ℤˣ := fun x ↦ if hx : x = v then 1 else s' ⟨x, hx⟩
      refine ⟨s, ext_edgeSign rfl fun x y hxy hxy' ↦ ?_⟩
      have hx : x ≠ v := fun h ↦ hnbr ⟨y, h ▸ hxy⟩
      have hy : y ≠ v := fun h ↦ hnbr ⟨x, h ▸ hxy.symm⟩
      have hrhs : (S.ground.toAllPos.switchBy s).edgeSign hxy' = s x * s y :=
        (edgeSign_switchBy S.ground.toAllPos s hxy).trans (by rw [edgeSign_toAllPos, mul_one])
      rw [hrhs]
      simp only [s, hx, hy, ↓reduceDIte]
      exact hswitch (u := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy

end SignedGraph

/-- Every signed simple graph supported on an acyclic simple graph `G` is of the form
`G.signedSwitch s`. -/
theorem IsAcyclic.exists_signedSwitch_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {S : SignedGraph V} (hS : S.ground = G) :
    ∃ s : V → ℤˣ, S = G.signedSwitch s := by
  obtain ⟨s, hs⟩ := SignedGraph.IsAcyclic.exists_switchBy_toAllPos_eq S (hS ▸ hG)
  refine ⟨s, ?_⟩
  rw [hs, hS, signedSwitch_def]

end AcyclicSwitching

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace SignedGraph

section Witnesses

/-- `pathGraph 2` (`K₂`) fails the switching conjecture: every switching leaves either `+1` or `-1`
as a non-main eigenvalue. -/
theorem not_forall_isMainEigenvalue_signedSwitch_pathGraph_two (s : Fin 2 → ℤˣ) :
    ¬ ∀ μ ∈ ((SimpleGraph.pathGraph 2).signedSwitch s).spec,
      ((SimpleGraph.pathGraph 2).signedSwitch s).IsMainEigenvalue μ := by
  intro hall
  have hp2_ne : (Polynomial.X ^ 2 - 1 : ℝ[X]) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun p : ℝ[X] ↦ p.eval 0) h
  have h1mem : (1 : ℝ) ∈ (SimpleGraph.pathGraph 2).toAllPos.spec := by
    rw [spec_toAllPos, SimpleGraph.spectrumMultiset_def,
      SimpleGraph.charpoly_adjMatrix_pathGraph_two, Multiset.mem_toFinset,
      Polynomial.mem_roots hp2_ne]
    simp
  have hn1mem : (-1 : ℝ) ∈ (SimpleGraph.pathGraph 2).toAllPos.spec := by
    rw [spec_toAllPos, SimpleGraph.spectrumMultiset_def,
      SimpleGraph.charpoly_adjMatrix_pathGraph_two, Multiset.mem_toFinset,
      Polynomial.mem_roots hp2_ne]
    simp
  have h1 := (isMainEigenvalue_signedSwitch_iff (SimpleGraph.pathGraph 2) s 1).mp
    (hall 1 (by rw [SimpleGraph.spec_signedSwitch]; exact h1mem))
  have hn1 := (isMainEigenvalue_signedSwitch_iff (SimpleGraph.pathGraph 2) s (-1)).mp
    (hall (-1) (by rw [SimpleGraph.spec_signedSwitch]; exact hn1mem))
  rcases h1 with ⟨x, hx, hxnz⟩
  rcases hn1 with ⟨y, hy, hynz⟩
  rw [SimpleGraph.mem_eigenspace_iff] at hx hy
  have hx01 : x 0 = x 1 := by
    have h0 := congrFun hx 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj] at h0
    linarith
  have hy01 : y 1 = -y 0 := by
    have h0 := congrFun hy 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj] at h0
    linarith
  rcases Int.units_eq_one_or (s 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (s 1) with h1' | h1'
  · apply hynz
    simp [dotProduct, Fin.sum_univ_two, rademacherVec, h0, h1', hy01]
  · apply hxnz
    simp [dotProduct, Fin.sum_univ_two, rademacherVec, h0, h1', hx01]
  · apply hxnz
    simp [dotProduct, Fin.sum_univ_two, rademacherVec, h0, h1', hx01]
  · apply hynz
    simp [dotProduct, Fin.sum_univ_two, rademacherVec, h0, h1', hy01]

private lemma pathGraph_five_charpoly_eq :
    ((SimpleGraph.pathGraph 5).adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X ^ 2 - 3) := by
  have h5 := SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 3
  have h4 := SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 2
  have h3 := SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 1
  have h2 := SimpleGraph.charpoly_adjMatrix_pathGraph_two (R := ℝ)
  have h1 := SimpleGraph.charpoly_adjMatrix_of_unique (R := ℝ) (SimpleGraph.pathGraph 1)
  simp only [Nat.reduceAdd] at h5 h4 h3
  rw [h5, h4, h3, h2, h1]
  ring

/-- Concrete `n = 5` witness showing that all distinct eigenvalues of `pathGraph 5` become main
under the switching `![1, 1, 1, -1, 1]`. -/
theorem forall_isMainEigenvalue_signedSwitch_pathGraph_five :
    let s : Fin 5 → ℤˣ := ![1, 1, 1, -1, 1]
    ∀ μ ∈ ((SimpleGraph.pathGraph 5).signedSwitch s).spec,
      ((SimpleGraph.pathGraph 5).signedSwitch s).IsMainEigenvalue μ := by
  intro s μ hμ
  rw [SimpleGraph.spec_signedSwitch, spec_toAllPos, SimpleGraph.spectrumMultiset_def,
    Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot, pathGraph_five_charpoly_eq] at hμ
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_ofNat, mul_eq_zero] at hμ
  rw [isMainEigenvalue_signedSwitch_iff]
  have hrad : ∀ i : Fin 5, rademacherVec s i = ![1, 1, 1, -1, 1] i := fun i ↦ by
    fin_cases i <;> simp [s, rademacherVec]
  have hadj : ∀ x : Fin 5 → ℝ,
      (SimpleGraph.pathGraph 5).adjMatrix ℝ *ᵥ x =
        ![x 1, x 0 + x 2, x 1 + x 3, x 2 + x 4, x 3] := fun x ↦ by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, SimpleGraph.adjMatrix_apply,
        SimpleGraph.pathGraph_adj]
  rcases hμ with (((h0 | h1) | hn1) | hsq)
  · refine ⟨![1, 0, -1, 0, 1], ?_, ?_⟩
    · rw [SimpleGraph.mem_eigenspace_iff, hadj, h0]; ext i; fin_cases i <;> norm_num
    · simp only [dotProduct, Fin.sum_univ_five, hrad]; norm_num
  · refine ⟨![1, 1, 0, -1, -1], ?_, ?_⟩
    · rw [SimpleGraph.mem_eigenspace_iff, hadj, sub_eq_zero.mp h1]; ext i; fin_cases i <;> norm_num
    · simp only [dotProduct, Fin.sum_univ_five, hrad]; norm_num
  · refine ⟨![1, -1, 0, 1, -1], ?_, ?_⟩
    · rw [SimpleGraph.mem_eigenspace_iff, hadj, eq_neg_of_add_eq_zero_left hn1]
      ext i; fin_cases i <;> norm_num
    · simp only [dotProduct, Fin.sum_univ_five, hrad]; norm_num
  · have hμsq : μ * μ = 3 := by linear_combination hsq
    refine ⟨![1, μ, 2, μ, 1], ?_, ?_⟩
    · rw [SimpleGraph.mem_eigenspace_iff, hadj]
      ext i; fin_cases i <;> simp [smul_eq_mul] <;> linarith
    · have hdot : rademacherVec s ⬝ᵥ ![1, μ, 2, μ, 1] = 4 := by
        simp only [dotProduct, Fin.sum_univ_five, hrad]
        norm_num
        ring
      rw [hdot]
      norm_num

end Witnesses

end SignedGraph

end SimpleGraph
