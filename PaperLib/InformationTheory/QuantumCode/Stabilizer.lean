module

public import PaperLib.InformationTheory.QuantumCode.SymplecticBinary
public import PaperLib.InformationTheory.QuantumCode.CSS
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Binary Quantum Stabilizer Codes, Logical Operators, and the Pauli Stabilizer Bridge

This module formalizes binary quantum stabilizer codes in the binary symplectic formalism over
`ZMod 2` (Gottesman 1997; Calderbank--Rains--Shor--Sloane 1998; Nielsen--Chuang 2000), together
with the canonical embedding from Calderbank--Shor--Steane (CSS) codes, the Hilbert-space Pauli
stabilizer subgroup bridge on `QuantumInformation.QubitSpace n`, and a verification of the
`[[5, 1, 3]]` five-qubit perfect stabilizer code. All results are proved under standard Lean
axioms.

## Main declarations

* `QuantumCode.StabilizerCode`: binary stabilizer code carrier with check matrix
  `checkMatrix : Matrix ρ (ι ⊕ ι) (ZMod 2)` satisfying `checkMatrix * Matrix.J ι (ZMod 2) *
  checkMatrixᵀ = 0`, together with `syndromeMatrix`, `syndrome`, `stabilizerSpace`,
  `normalizerSpace`, `logicalQubits`, `minDist`, `IsLogicalMatrix`, `IsDegenerate`, and
  `ofCSSCode`.
* `QuantumCode.PauliStabilizerGroup`: abelian subgroup of `QuantumInformation.pauliQubitGroup n`
  excluding `-I`, with `codeSpace`, `sq_eq_one_of_mem`, `pauliToBinary_injective_on`,
  `degenerate_action_eq_on_codeSpace`, `binarySubspace`, and `normalizerSubgroup`.
* `QuantumCode.fiveQubitCode`, `QuantumCode.fiveQubitLogicalMatrix`: the `[[5, 1, 3]]`
  five-qubit perfect stabilizer code with verified rank `4`, `1` logical qubit, logical matrix,
  and minimum distance `3`.

## References

* Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi Lai, *Efficient Approximate Degenerate Ordered
  Statistics Decoding for Quantum Codes via Reliable Subset Reduction*, arXiv:2412.21118 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace QuantumCode

open Matrix

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma zmod2_fun_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 := by
  funext x; exact zmod2_add_self (u x)

private lemma zmod2_eq_of_add_eq_zero {α : Type*} {u v : α → ZMod 2} (h : u + v = 0) :
    u = v := by
  have h1 : u + (v + v) = v := by rw [← add_assoc, h, zero_add]
  simpa [zmod2_fun_add_self] using h1

private lemma matrix_J_eq_fromBlocks (ι : Type*) [DecidableEq ι] :
    Matrix.J ι (ZMod 2) = Matrix.fromBlocks 0 (1 : Matrix ι ι (ZMod 2)) 1 0 := by
  ext (i | i) (j | j)
  · rw [← symplecticMatrix_def, symplecticMatrix_apply_inl_inl]; simp
  · rw [← symplecticMatrix_def, symplecticMatrix_apply_inl_inr]; simp [Matrix.one_apply]
  · rw [← symplecticMatrix_def, symplecticMatrix_apply_inr_inl]; simp [Matrix.one_apply]
  · rw [← symplecticMatrix_def, symplecticMatrix_apply_inr_inr]; simp

/-! ### 1. Binary Stabilizer Code Carrier and Core Subspaces -/

/-- A binary quantum stabilizer code on physical qubit index type `ι` with stabilizer check index
type `ρ`, presented by a binary symplectic check matrix `checkMatrix : Matrix ρ (ι ⊕ ι) (ZMod 2)`
satisfying the pairwise commutativity relation `checkMatrix * Matrix.J ι (ZMod 2) * checkMatrixᵀ =
0`. -/
@[ext]
structure StabilizerCode (ι ρ : Type*) [Fintype ι] [Fintype ρ] [DecidableEq ι] where
  /-- Binary symplectic check matrix whose rows represent the stabilizer generators. -/
  checkMatrix : Matrix ρ (ι ⊕ ι) (ZMod 2)
  /-- Symplectic self-orthogonality condition expressing pairwise commutativity of generators. -/
  comm : checkMatrix * Matrix.J ι (ZMod 2) * checkMatrixᵀ = 0

namespace StabilizerCode

section Core

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- The symplectic syndrome check matrix `H * J` whose kernel is the normalizer subspace. -/
def syndromeMatrix (Q : StabilizerCode ι ρ) : Matrix ρ (ι ⊕ ι) (ZMod 2) :=
  Q.checkMatrix * Matrix.J ι (ZMod 2)

/-- Definitional unfolding of `StabilizerCode.syndromeMatrix`. -/
theorem syndromeMatrix_def (Q : StabilizerCode ι ρ) :
    Q.syndromeMatrix = Q.checkMatrix * Matrix.J ι (ZMod 2) := by rfl

/-- Multiplying on the right by the invertible symplectic matrix `J` preserves rank. -/
theorem syndromeMatrix_rank (Q : StabilizerCode ι ρ) :
    Q.syndromeMatrix.rank = Q.checkMatrix.rank := by
  have hle₁ : Q.syndromeMatrix.rank ≤ Q.checkMatrix.rank := by
    rw [syndromeMatrix_def]
    exact Matrix.rank_mul_le_left Q.checkMatrix (Matrix.J ι (ZMod 2))
  have hle₂ : Q.checkMatrix.rank ≤ Q.syndromeMatrix.rank := by
    have hmul : Q.syndromeMatrix * Matrix.J ι (ZMod 2) = Q.checkMatrix := by
      rw [syndromeMatrix_def, Matrix.mul_assoc, ← symplecticMatrix_def,
        symplecticMatrix_mul_self, Matrix.mul_one]
    conv_lhs => rw [← hmul]
    exact Matrix.rank_mul_le_left Q.syndromeMatrix (Matrix.J ι (ZMod 2))
  exact le_antisymm hle₁ hle₂

/-- The binary error syndrome `Q.syndromeMatrix *ᵥ e` of a symplectic Pauli error vector `e`. -/
def syndrome (Q : StabilizerCode ι ρ) (e : ι ⊕ ι → ZMod 2) : ρ → ZMod 2 :=
  Q.syndromeMatrix *ᵥ e

/-- Definitional unfolding of `StabilizerCode.syndrome`. -/
theorem syndrome_def (Q : StabilizerCode ι ρ) (e : ι ⊕ ι → ZMod 2) :
    Q.syndrome e = Q.syndromeMatrix *ᵥ e := by rfl

/-- Each syndrome entry is the binary symplectic inner product of the corresponding check row with
the error vector. -/
theorem syndrome_apply (Q : StabilizerCode ι ρ) (e : ι ⊕ ι → ZMod 2) (r : ρ) :
    Q.syndrome e r = symplecticInner (Q.checkMatrix.row r) e := by
  rw [syndrome_def, syndromeMatrix_def, ← Matrix.mulVec_mulVec, symplecticInner_def]
  rfl

/-- The zero error has zero syndrome. -/
@[simp]
theorem syndrome_zero (Q : StabilizerCode ι ρ) : Q.syndrome 0 = 0 := by
  rw [syndrome_def, Matrix.mulVec_zero]

/-- The syndrome map is additive on error vectors. -/
@[simp]
theorem syndrome_add (Q : StabilizerCode ι ρ) (e₁ e₂ : ι ⊕ ι → ZMod 2) :
    Q.syndrome (e₁ + e₂) = Q.syndrome e₁ + Q.syndrome e₂ := by
  rw [syndrome_def, syndrome_def, syndrome_def, Matrix.mulVec_add]

/-- The syndrome map is `ZMod 2`-homogeneous. -/
@[simp]
theorem syndrome_smul (Q : StabilizerCode ι ρ) (c : ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    Q.syndrome (c • e) = c • Q.syndrome e := by
  rw [syndrome_def, syndrome_def, Matrix.mulVec_smul]

/-- An error has zero syndrome iff it commutes symplectically with every stabilizer check row. -/
theorem syndrome_eq_zero_iff (Q : StabilizerCode ι ρ) {e : ι ⊕ ι → ZMod 2} :
    Q.syndrome e = 0 ↔ ∀ r : ρ, symplecticInner (Q.checkMatrix.row r) e = 0 := by
  constructor
  · intro h r; rw [← Q.syndrome_apply e r, h, Pi.zero_apply]
  · intro h; funext r; rw [Q.syndrome_apply, h r, Pi.zero_apply]

/-- The stabilizer subspace `S = Q.checkMatrix.generatedBy` spanned by the check-matrix rows. -/
def stabilizerSpace (Q : StabilizerCode ι ρ) : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι) :=
  Q.checkMatrix.generatedBy

/-- The normalizer subspace `N = Q.syndromeMatrix.checkedBy` of all zero-syndrome vectors. -/
def normalizerSpace (Q : StabilizerCode ι ρ) : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι) :=
  Q.syndromeMatrix.checkedBy

/-- Definitional unfolding of `StabilizerCode.stabilizerSpace`. -/
theorem stabilizerSpace_def (Q : StabilizerCode ι ρ) :
    Q.stabilizerSpace = Q.checkMatrix.generatedBy := by rfl

/-- Definitional unfolding of `StabilizerCode.normalizerSpace`. -/
theorem normalizerSpace_def (Q : StabilizerCode ι ρ) :
    Q.normalizerSpace = Q.syndromeMatrix.checkedBy := by rfl

/-- Membership in `Q.stabilizerSpace` is equivalent to lying in the row span of `Q.checkMatrix`. -/
@[simp]
theorem mem_stabilizerSpace_iff (Q : StabilizerCode ι ρ) {v : ι ⊕ ι → ZMod 2} :
    v ∈ Q.stabilizerSpace ↔ ∃ a : ρ → ZMod 2, a ᵥ* Q.checkMatrix = v := by
  rw [stabilizerSpace_def, Matrix.mem_generatedBy_iff]

/-- Membership in `Q.normalizerSpace` is equivalent to having vanishing syndrome. -/
@[simp]
theorem mem_normalizerSpace_iff (Q : StabilizerCode ι ρ) {v : ι ⊕ ι → ZMod 2} :
    v ∈ Q.normalizerSpace ↔ Q.syndrome v = 0 := by
  rw [normalizerSpace_def, Matrix.mem_checkedBy_iff, syndrome_def]

/-- The normalizer subspace equals the symplectic dual of the stabilizer subspace. -/
theorem normalizerSpace_eq_symplecticDual (Q : StabilizerCode ι ρ) :
    Q.normalizerSpace = symplecticDual Q.stabilizerSpace := by
  rw [normalizerSpace_def, syndromeMatrix_def, stabilizerSpace_def,
    symplecticDual_generatedBy_eq_checkedBy_mul_J]

/-- The stabilizer subspace is symplectic self-orthogonal. -/
theorem stabilizerSpace_isSymplecticSelfOrthogonal (Q : StabilizerCode ι ρ) :
    IsSymplecticSelfOrthogonal Q.stabilizerSpace := by
  rw [stabilizerSpace_def, isSymplecticSelfOrthogonal_generatedBy_iff]
  exact Q.comm

/-- Every stabilizer lies in the normalizer subspace. -/
theorem stabilizerSpace_le_normalizerSpace (Q : StabilizerCode ι ρ) :
    Q.stabilizerSpace ≤ Q.normalizerSpace := by
  rw [normalizerSpace_eq_symplecticDual, ← isSymplecticSelfOrthogonal_def]
  exact Q.stabilizerSpace_isSymplecticSelfOrthogonal

/-- Every stabilizer vector has vanishing syndrome. -/
theorem syndrome_eq_zero_of_mem_stabilizerSpace (Q : StabilizerCode ι ρ)
    {g : ι ⊕ ι → ZMod 2} (hg : g ∈ Q.stabilizerSpace) : Q.syndrome g = 0 :=
  (Q.mem_normalizerSpace_iff).mp (Q.stabilizerSpace_le_normalizerSpace hg)

/-- Adding a stabilizer vector leaves the error syndrome unchanged. -/
theorem syndrome_add_of_mem_stabilizerSpace (Q : StabilizerCode ι ρ)
    (e : ι ⊕ ι → ZMod 2) {g : ι ⊕ ι → ZMod 2} (hg : g ∈ Q.stabilizerSpace) :
    Q.syndrome (e + g) = Q.syndrome e := by
  rw [Q.syndrome_add, Q.syndrome_eq_zero_of_mem_stabilizerSpace hg, add_zero]

/-- The dimension of the stabilizer subspace equals the rank of the check matrix. -/
theorem finrank_stabilizerSpace (Q : StabilizerCode ι ρ) :
    Module.finrank (ZMod 2) Q.stabilizerSpace = Q.checkMatrix.rank := by
  rw [stabilizerSpace_def, Matrix.finrank_generatedBy]

/-- A binary stabilizer check matrix on `ι` qubits has rank at most `Fintype.card ι`. -/
theorem rank_le_card (Q : StabilizerCode ι ρ) : Q.checkMatrix.rank ≤ Fintype.card ι := by
  rw [← Q.finrank_stabilizerSpace]
  exact Q.stabilizerSpace_isSymplecticSelfOrthogonal.finrank_le

/-- The number of encoded logical qubits `k = Fintype.card ι - Q.checkMatrix.rank`. -/
noncomputable def logicalQubits (Q : StabilizerCode ι ρ) : ℕ :=
  Fintype.card ι - Q.checkMatrix.rank

/-- Definitional unfolding of `StabilizerCode.logicalQubits`. -/
theorem logicalQubits_def (Q : StabilizerCode ι ρ) :
    Q.logicalQubits = Fintype.card ι - Q.checkMatrix.rank := by rfl

/-- The normalizer subspace has dimension `2 * Fintype.card ι - Q.checkMatrix.rank`. -/
theorem finrank_normalizerSpace (Q : StabilizerCode ι ρ) :
    Module.finrank (ZMod 2) Q.normalizerSpace = 2 * Fintype.card ι - Q.checkMatrix.rank := by
  have hsum := finrank_add_finrank_symplecticDual Q.stabilizerSpace
  rw [← Q.normalizerSpace_eq_symplecticDual, Q.finrank_stabilizerSpace] at hsum
  omega

/-- The normalizer subspace has dimension `Fintype.card ι + Q.logicalQubits`. -/
theorem finrank_normalizerSpace_eq_add (Q : StabilizerCode ι ρ) :
    Module.finrank (ZMod 2) Q.normalizerSpace = Fintype.card ι + Q.logicalQubits := by
  have hle := Q.rank_le_card
  rw [Q.finrank_normalizerSpace, Q.logicalQubits_def]
  omega

/-- The logical operator quotient `N / S` has dimension `2 * Q.logicalQubits`. -/
theorem finrank_logicalQuotient (Q : StabilizerCode ι ρ) :
    Module.finrank (ZMod 2)
        (Q.normalizerSpace ⧸ Q.stabilizerSpace.comap Q.normalizerSpace.subtype) =
      2 * Q.logicalQubits := by
  have hquot :=
    Submodule.finrank_quotient_add_finrank (Q.stabilizerSpace.comap Q.normalizerSpace.subtype)
  have hcomap :
      Module.finrank (ZMod 2) (Q.stabilizerSpace.comap Q.normalizerSpace.subtype) =
        Q.checkMatrix.rank := by
    rw [(Submodule.comapSubtypeEquivOfLe Q.stabilizerSpace_le_normalizerSpace).finrank_eq,
      Q.finrank_stabilizerSpace]
  have hnorm := Q.finrank_normalizerSpace
  have hle := Q.rank_le_card
  rw [Q.logicalQubits_def]
  omega

end Core

/-! ### 2. Canonical Bridge from `TauCeti.CSSCode` -/

section CSSBridge

variable {ι ρX ρZ : Type*} [Fintype ι] [Fintype ρX] [Fintype ρZ] [DecidableEq ι]

/-- The block-diagonal check matrix of a binary CSS code satisfies the stabilizer commutativity
equation `H * J * Hᵀ = 0`. -/
theorem ofCSSCode_comm (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) :
    Matrix.fromBlocks Q.checkX 0 0 Q.checkZ * Matrix.J ι (ZMod 2) *
      (Matrix.fromBlocks Q.checkX 0 0 Q.checkZ)ᵀ = 0 := by
  have hZX : Q.checkZ * Q.checkXᵀ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose Q.comm
  rw [matrix_J_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp [Q.comm, hZX, Matrix.fromBlocks_zero]

/-- Canonical embedding of a binary CSS code `TauCeti.CSSCode (ZMod 2) ι ρX ρZ` into
`StabilizerCode ι (ρX ⊕ ρZ)` with block check matrix `fromBlocks Q.checkX 0 0 Q.checkZ`. -/
def ofCSSCode (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) : StabilizerCode ι (ρX ⊕ ρZ) where
  checkMatrix := Matrix.fromBlocks Q.checkX 0 0 Q.checkZ
  comm := ofCSSCode_comm Q

/-- The check matrix of `ofCSSCode Q` is `Matrix.fromBlocks Q.checkX 0 0 Q.checkZ`. -/
@[simp]
theorem ofCSSCode_checkMatrix (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) :
    (ofCSSCode Q).checkMatrix = Matrix.fromBlocks Q.checkX 0 0 Q.checkZ := by rfl

/-- The syndrome matrix of `ofCSSCode Q` swaps the `X` and `Z` check blocks. -/
theorem ofCSSCode_syndromeMatrix (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) :
    (ofCSSCode Q).syndromeMatrix = Matrix.fromBlocks 0 Q.checkX Q.checkZ 0 := by
  rw [syndromeMatrix_def, ofCSSCode_checkMatrix, matrix_J_eq_fromBlocks,
    Matrix.fromBlocks_multiply]
  simp

/-- A symplectic vector lies in `(ofCSSCode Q).stabilizerSpace` iff its `X`-block lies in
`Q.stabX` and its `Z`-block lies in `Q.stabZ`. -/
theorem ofCSSCode_mem_stabilizerSpace_iff (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ)
    {v : ι ⊕ ι → ZMod 2} :
    v ∈ (ofCSSCode Q).stabilizerSpace ↔
      (v ∘ Sum.inl) ∈ Q.stabX ∧ (v ∘ Sum.inr) ∈ Q.stabZ := by
  rw [mem_stabilizerSpace_iff, ofCSSCode_checkMatrix, Q.mem_stabX_iff, Q.mem_stabZ_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨a ∘ Sum.inl, funext fun i ↦ ?_⟩, ⟨a ∘ Sum.inr, funext fun i ↦ ?_⟩⟩
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using congrFun ha (Sum.inl i)
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using congrFun ha (Sum.inr i)
  · rintro ⟨⟨aX, haX⟩, ⟨aZ, haZ⟩⟩
    refine ⟨Sum.elim aX aZ, funext fun x ↦ ?_⟩
    cases x with
    | inl i => simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using congrFun haX i
    | inr i => simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using congrFun haZ i

/-- A symplectic vector lies in `(ofCSSCode Q).normalizerSpace` iff its `X`-block lies in
`Q.codeX` and its `Z`-block lies in `Q.codeZ`. -/
theorem ofCSSCode_mem_normalizerSpace_iff (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ)
    {v : ι ⊕ ι → ZMod 2} :
    v ∈ (ofCSSCode Q).normalizerSpace ↔
      (v ∘ Sum.inl) ∈ Q.codeX ∧ (v ∘ Sum.inr) ∈ Q.codeZ := by
  rw [mem_normalizerSpace_iff, syndrome_def, ofCSSCode_syndromeMatrix,
    Q.mem_codeX_iff, Q.mem_codeZ_iff]
  constructor
  · intro h
    refine ⟨funext fun rz ↦ ?_, funext fun rx ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun h (Sum.inr rz)
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun h (Sum.inl rx)
  · rintro ⟨hX, hZ⟩
    funext r
    cases r with
    | inl rx => simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hZ rx
    | inr rz => simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hX rz

/-- The check-matrix rank of `ofCSSCode Q` is the sum `Q.checkX.rank + Q.checkZ.rank`. -/
theorem ofCSSCode_rank (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) :
    (ofCSSCode Q).checkMatrix.rank = Q.checkX.rank + Q.checkZ.rank := by
  let e : (ofCSSCode Q).stabilizerSpace ≃ₗ[ZMod 2] (Q.stabX × Q.stabZ) :=
    { toFun := fun v ↦
        (⟨v.val ∘ Sum.inl, ((ofCSSCode_mem_stabilizerSpace_iff Q).mp v.property).1⟩,
         ⟨v.val ∘ Sum.inr, ((ofCSSCode_mem_stabilizerSpace_iff Q).mp v.property).2⟩)
      invFun := fun p ↦
        ⟨Sum.elim p.1.val p.2.val,
            (ofCSSCode_mem_stabilizerSpace_iff Q).mpr ⟨p.1.property, p.2.property⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (by funext x; cases x <;> rfl)
      right_inv := fun _ ↦ rfl }
  have hdim := e.finrank_eq
  rw [finrank_stabilizerSpace, Module.finrank_prod, Q.stabX_def, Q.stabZ_def,
    Matrix.finrank_generatedBy, Matrix.finrank_generatedBy] at hdim
  exact hdim

/-- Embedding a binary CSS code as a stabilizer code preserves the number of logical qubits. -/
@[simp]
theorem ofCSSCode_logicalQubits (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) :
    (ofCSSCode Q).logicalQubits = Q.logicalQubits := by
  rw [logicalQubits_def, ofCSSCode_rank, Q.logicalQubits_def]
  omega

end CSSBridge

/-! ### 3. Minimum Distance -/

section MinDist

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- The minimum Pauli distance of a binary stabilizer code: the least Pauli weight of a nontrivial
logical operator in `Q.normalizerSpace \ Q.stabilizerSpace` (with `sInf ∅ = 0`). -/
noncomputable def minDist (Q : StabilizerCode ι ρ) : ℕ :=
  sInf {d : ℕ | ∃ v ∈ Q.normalizerSpace, v ∉ Q.stabilizerSpace ∧ symplecticWeight v = d}

/-- Definitional unfolding of `StabilizerCode.minDist`. -/
theorem minDist_def (Q : StabilizerCode ι ρ) :
    Q.minDist =
      sInf {d : ℕ | ∃ v ∈ Q.normalizerSpace, v ∉ Q.stabilizerSpace ∧ symplecticWeight v = d} := by
        rfl

/-- The minimum distance bounds from below the Pauli weight of any nontrivial logical operator. -/
theorem minDist_le (Q : StabilizerCode ι ρ) {v : ι ⊕ ι → ZMod 2}
    (hv : v ∈ Q.normalizerSpace) (hvS : v ∉ Q.stabilizerSpace) :
    Q.minDist ≤ symplecticWeight v := by
  rw [minDist_def]
  exact Nat.sInf_le ⟨v, hv, hvS, rfl⟩

/-- Every zero-syndrome vector with Pauli weight strictly less than `Q.minDist` is a stabilizer. -/
theorem mem_stabilizerSpace_of_symplecticWeight_lt_minDist (Q : StabilizerCode ι ρ)
    {v : ι ⊕ ι → ZMod 2} (hv : v ∈ Q.normalizerSpace) (hwt : symplecticWeight v < Q.minDist) :
    v ∈ Q.stabilizerSpace := by
  by_contra hvS
  exact not_le.mpr hwt (Q.minDist_le hv hvS)

/-- A stabilizer code with at least one logical qubit possesses a nontrivial logical operator. -/
theorem exists_nontrivialLogical_of_logicalQubits_pos (Q : StabilizerCode ι ρ)
    (hk : 0 < Q.logicalQubits) :
    ∃ v ∈ Q.normalizerSpace, v ∉ Q.stabilizerSpace := by
  by_contra h
  push Not at h
  have hdim := Submodule.finrank_mono (show Q.normalizerSpace ≤ Q.stabilizerSpace from h)
  rw [Q.finrank_normalizerSpace, Q.finrank_stabilizerSpace] at hdim
  rw [Q.logicalQubits_def] at hk
  omega

/-- When `0 < Q.logicalQubits`, the minimum distance is attained by a nontrivial logical
operator. -/
theorem exists_nontrivialLogical_symplecticWeight_eq_minDist (Q : StabilizerCode ι ρ)
    (hk : 0 < Q.logicalQubits) :
    ∃ v ∈ Q.normalizerSpace, v ∉ Q.stabilizerSpace ∧ symplecticWeight v = Q.minDist := by
  obtain ⟨v₀, hv₀N, hv₀S⟩ := Q.exists_nontrivialLogical_of_logicalQubits_pos hk
  have hne :
      {d : ℕ | ∃ v ∈ Q.normalizerSpace, v ∉ Q.stabilizerSpace ∧ symplecticWeight v = d}.Nonempty :=
    ⟨symplecticWeight v₀, v₀, hv₀N, hv₀S, rfl⟩
  rw [minDist_def]
  exact Nat.sInf_mem hne

/-- A stabilizer code with `0 < Q.logicalQubits` has strictly positive minimum distance. -/
theorem minDist_pos (Q : StabilizerCode ι ρ) (hk : 0 < Q.logicalQubits) : 0 < Q.minDist := by
  obtain ⟨v, _, hvS, hwt⟩ := Q.exists_nontrivialLogical_symplecticWeight_eq_minDist hk
  have hv0 : v ≠ 0 := fun h0 ↦ hvS (h0 ▸ Q.stabilizerSpace.zero_mem)
  rw [← hwt]
  exact symplecticWeight_pos_iff.mpr hv0

/-- Lower bound criterion for `Q.minDist` when `0 < Q.logicalQubits`. -/
theorem le_minDist (Q : StabilizerCode ι ρ) (hk : 0 < Q.logicalQubits) {d : ℕ}
    (hd : ∀ v ∈ Q.normalizerSpace, v ∉ Q.stabilizerSpace → d ≤ symplecticWeight v) :
    d ≤ Q.minDist := by
  obtain ⟨v, hvN, hvS, hwt⟩ := Q.exists_nontrivialLogical_symplecticWeight_eq_minDist hk
  rw [← hwt]
  exact hd v hvN hvS

end MinDist

/-! ### 4. Logical Matrices and Symplectic Duality Test -/

section LogicalMatrix

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- A matrix `L : Matrix κ (ι ⊕ ι) (ZMod 2)` is a logical operator matrix for `Q` if its rows lie
in `Q.normalizerSpace` and together with `Q.stabilizerSpace` span all of `Q.normalizerSpace`. -/
def IsLogicalMatrix [Fintype κ] (Q : StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) : Prop :=
  L.generatedBy ≤ Q.normalizerSpace ∧ Q.stabilizerSpace ⊔ L.generatedBy = Q.normalizerSpace

/-- Definitional unfolding of `StabilizerCode.IsLogicalMatrix`. -/
theorem isLogicalMatrix_def [Fintype κ] (Q : StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) :
    Q.IsLogicalMatrix L ↔
      L.generatedBy ≤ Q.normalizerSpace ∧ Q.stabilizerSpace ⊔ L.generatedBy = Q.normalizerSpace :=
  Iff.rfl

/-- Every logical operator matrix commutes symplectically with the stabilizer check matrix:
`H * J * Lᵀ = 0`. -/
theorem IsLogicalMatrix.comm [Fintype κ] {Q : StabilizerCode ι ρ}
    {L : Matrix κ (ι ⊕ ι) (ZMod 2)} (hL : Q.IsLogicalMatrix L) :
    Q.checkMatrix * Matrix.J ι (ZMod 2) * Lᵀ = 0 := by
  have hle : L.generatedBy ≤ (Q.checkMatrix * Matrix.J ι (ZMod 2)).checkedBy := by
    simpa [normalizerSpace_def, syndromeMatrix_def] using hL.1
  exact Matrix.generatedBy_le_checkedBy_iff.mp hle

/-- Symplectic duality membership test: for a logical operator matrix `L` and any zero-syndrome
vector `v ∈ Q.normalizerSpace`, `v` is a stabilizer iff it commutes symplectically with all rows
of `L`, i.e. `(L * J) *ᵥ v = 0`. -/
theorem IsLogicalMatrix.mem_stabilizerSpace_iff [Fintype κ] {Q : StabilizerCode ι ρ}
    {L : Matrix κ (ι ⊕ ι) (ZMod 2)} (hL : Q.IsLogicalMatrix L)
    {v : ι ⊕ ι → ZMod 2} (hv : v ∈ Q.normalizerSpace) :
    v ∈ Q.stabilizerSpace ↔ (L * Matrix.J ι (ZMod 2)) *ᵥ v = 0 := by
  have hv_dual : v ∈ symplecticDual Q.stabilizerSpace := by
    rwa [← Q.normalizerSpace_eq_symplecticDual]
  calc
    v ∈ Q.stabilizerSpace
        ↔ v ∈ symplecticDual (symplecticDual Q.stabilizerSpace) := by
          rw [symplecticDual_symplecticDual]
    _ ↔ v ∈ symplecticDual Q.normalizerSpace := by rw [Q.normalizerSpace_eq_symplecticDual]
    _ ↔ v ∈ symplecticDual (Q.stabilizerSpace ⊔ L.generatedBy) := by rw [hL.2]
    _ ↔ v ∈ symplecticDual Q.stabilizerSpace ⊓ symplecticDual L.generatedBy := by
          rw [symplecticDual_sup]
    _ ↔ v ∈ symplecticDual L.generatedBy := by simp [hv_dual]
    _ ↔ v ∈ (L * Matrix.J ι (ZMod 2)).checkedBy := by
          rw [symplecticDual_generatedBy_eq_checkedBy_mul_J]
    _ ↔ (L * Matrix.J ι (ZMod 2)) *ᵥ v = 0 := Matrix.mem_checkedBy_iff

/-- Any logical operator matrix for `Q` has at least `2 * Q.logicalQubits` rows. -/
theorem IsLogicalMatrix.card_ge_two_mul_logicalQubits [Fintype κ] {Q : StabilizerCode ι ρ}
    {L : Matrix κ (ι ⊕ ι) (ZMod 2)} (hL : Q.IsLogicalMatrix L) :
    2 * Q.logicalQubits ≤ Fintype.card κ := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq Q.stabilizerSpace L.generatedBy
  rw [hL.2, Q.finrank_normalizerSpace, Q.finrank_stabilizerSpace,
    Matrix.finrank_generatedBy] at hsup
  have hrank : L.rank ≤ Fintype.card κ := Matrix.rank_le_card_height L
  have hle := Q.rank_le_card
  rw [Q.logicalQubits_def]
  omega

/-- Every binary stabilizer code admits a full-row-rank logical operator matrix with
`2 * Q.logicalQubits` rows. -/
theorem exists_isLogicalMatrix (Q : StabilizerCode ι ρ) :
    ∃ L : Matrix (Fin (2 * Q.logicalQubits)) (ι ⊕ ι) (ZMod 2),
      Q.IsLogicalMatrix L ∧ LinearIndependent (ZMod 2) L.row := by
  let S' : Submodule (ZMod 2) Q.normalizerSpace :=
    Q.stabilizerSpace.comap Q.normalizerSpace.subtype
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl S'
  let W : TauCeti.LinearCode (ZMod 2) (ι ⊕ ι) := W'.map Q.normalizerSpace.subtype
  have hW_le : W ≤ Q.normalizerSpace := by rintro v ⟨⟨w, hwN⟩, _, rfl⟩; exact hwN
  have hSW : Q.stabilizerSpace ⊔ W = Q.normalizerSpace := by
    apply le_antisymm (sup_le Q.stabilizerSpace_le_normalizerSpace hW_le)
    intro v hv
    have hmem : (⟨v, hv⟩ : Q.normalizerSpace) ∈ S' ⊔ W' := by rw [hW'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨s, hs, w, hw, hsw⟩
    have hv_eq : s.val + w.val = v := congrArg Subtype.val hsw
    rw [← hv_eq]
    exact Submodule.add_mem_sup hs ⟨w, hw, rfl⟩
  have hdimW : Module.finrank (ZMod 2) W = 2 * Q.logicalQubits := by
    rw [Submodule.finrank_map_subtype_eq Q.normalizerSpace W',
      (Submodule.quotientEquivOfIsCompl S' W' hW').symm.finrank_eq]
    exact Q.finrank_logicalQuotient
  let b : Module.Basis (Fin (2 * Q.logicalQubits)) (ZMod 2) W :=
    (Module.finBasis (ZMod 2) W).reindex (finCongr hdimW)
  let L : Matrix (Fin (2 * Q.logicalQubits)) (ι ⊕ ι) (ZMod 2) :=
    Matrix.of fun r ↦ (b r : ι ⊕ ι → ZMod 2)
  have hgen : L.generatedBy = W :=
    (TauCeti.LinearCode.isGeneratorMatrix_def W L).mp
      (TauCeti.LinearCode.isGeneratorMatrix_of_basis b)
  refine ⟨L, ⟨?_, ?_⟩, TauCeti.LinearCode.linearIndependent_row_of_basis b⟩
  · rw [hgen]; exact hW_le
  · rw [hgen]; exact hSW

end LogicalMatrix

/-! ### 5. Error Degeneracy Equivalence -/

section Degeneracy

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- Two Pauli error vectors `e₁` and `e₂` are degenerate (equivalent up to a stabilizer) for `Q`
if their sum `e₁ + e₂` lies in `Q.stabilizerSpace`. -/
def IsDegenerate (Q : StabilizerCode ι ρ) (e₁ e₂ : ι ⊕ ι → ZMod 2) : Prop :=
  e₁ + e₂ ∈ Q.stabilizerSpace

/-- Definitional unfolding of `StabilizerCode.IsDegenerate`. -/
theorem isDegenerate_def (Q : StabilizerCode ι ρ) (e₁ e₂ : ι ⊕ ι → ZMod 2) :
    Q.IsDegenerate e₁ e₂ ↔ e₁ + e₂ ∈ Q.stabilizerSpace := Iff.rfl

/-- Error degeneracy is an equivalence relation on `ι ⊕ ι → ZMod 2`. -/
theorem isDegenerate_equivalence (Q : StabilizerCode ι ρ) : Equivalence Q.IsDegenerate where
  refl e := by rw [isDegenerate_def, zmod2_fun_add_self]; exact Q.stabilizerSpace.zero_mem
  symm h := by rw [isDegenerate_def, add_comm]; exact h
  trans {e₁ e₂ e₃} h₁₂ h₂₃ := by
    rw [isDegenerate_def] at h₁₂ h₂₃ ⊢
    have hsum : e₁ + e₃ = (e₁ + e₂) + (e₂ + e₃) := by
      funext x
      have hx := zmod2_add_self (e₂ x)
      calc
        e₁ x + e₃ x = e₁ x + (e₂ x + e₂ x) + e₃ x := by rw [hx, add_zero]
        _ = (e₁ x + e₂ x) + (e₂ x + e₃ x) := by abel
    rw [hsum]
    exact Q.stabilizerSpace.add_mem h₁₂ h₂₃

/-- Degenerate errors produce identical stabilizer syndromes. -/
theorem IsDegenerate.syndrome_eq {Q : StabilizerCode ι ρ} {e₁ e₂ : ι ⊕ ι → ZMod 2}
    (h : Q.IsDegenerate e₁ e₂) : Q.syndrome e₁ = Q.syndrome e₂ := by
  have h0 : Q.syndrome (e₁ + e₂) = 0 := Q.syndrome_eq_zero_of_mem_stabilizerSpace h
  rw [Q.syndrome_add] at h0
  exact zmod2_eq_of_add_eq_zero h0

/-- Degenerate errors produce identical logical syndromes under any logical operator matrix `L`. -/
theorem IsDegenerate.logicalSyndrome_eq {κ : Type*} [Fintype κ] {Q : StabilizerCode ι ρ}
    {L : Matrix κ (ι ⊕ ι) (ZMod 2)} (hL : Q.IsLogicalMatrix L)
    {e₁ e₂ : ι ⊕ ι → ZMod 2} (h : Q.IsDegenerate e₁ e₂) :
    (L * Matrix.J ι (ZMod 2)) *ᵥ e₁ = (L * Matrix.J ι (ZMod 2)) *ᵥ e₂ := by
  have hN : e₁ + e₂ ∈ Q.normalizerSpace := Q.stabilizerSpace_le_normalizerSpace h
  have h0 : (L * Matrix.J ι (ZMod 2)) *ᵥ (e₁ + e₂) = 0 :=
    (hL.mem_stabilizerSpace_iff hN).mp h
  rw [Matrix.mulVec_add] at h0
  exact zmod2_eq_of_add_eq_zero h0

end Degeneracy

end StabilizerCode

/-! ### 6. Hilbert-Space Pauli Stabilizer Subgroup Bridge -/

section PauliStabilizer

private lemma equivPauliQubitGroup_mk {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    QuantumInformation.equivPauliQubitGroup n (k, x, z) =
      ⟨QuantumInformation.pauliNUnitary k x z,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ :=
  Subtype.ext (QuantumInformation.equivPauliQubitGroup_apply (k, x, z))

private lemma pauliNUnitary_sq_eq {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (⟨QuantumInformation.pauliNUnitary k x z,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ :
        ↥(QuantumInformation.pauliQubitGroup n)) *
      ⟨QuantumInformation.pauliNUnitary k x z,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      ⟨QuantumInformation.pauliNUnitary (k + k) (fun _ ↦ false) (fun _ ↦ false),
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup (k + k) _ _⟩ := by
  apply Subtype.ext
  change QuantumInformation.pauliNUnitary k x z * QuantumInformation.pauliNUnitary k x z = _
  rw [QuantumInformation.pauliNUnitary_mul]
  simp

private lemma toEuclideanLin_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin (A * B) ψ =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  let b := (EuclideanSpace.basisFun α ℂ).toBasis
  have h : Matrix.toEuclideanLin (A * B) =
      Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_mul b b b A B
  rw [h, LinearMap.comp_apply]

/-- An $n$-qubit Pauli stabilizer group: an abelian subgroup of
`QuantumInformation.pauliQubitGroup n` that does not contain `-I`. -/
@[ext]
structure PauliStabilizerGroup (n : ℕ) where
  /-- Underlying subgroup of the $n$-qubit Pauli group. -/
  subgroup : Subgroup ↥(QuantumInformation.pauliQubitGroup n)
  /-- All elements of the stabilizer subgroup pairwise commute. -/
  isComm : ∀ g ∈ subgroup, ∀ h ∈ subgroup, g * h = h * g
  /-- The operator `-I` does not lie in the stabilizer subgroup. -/
  neg_one_not_mem :
    (⟨QuantumInformation.pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false),
      QuantumInformation.pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ :
      ↥(QuantumInformation.pauliQubitGroup n)) ∉ subgroup

namespace PauliStabilizerGroup

variable {n : ℕ}

/-- The protected quantum code space of `S`: the joint `+1` eigenspace in
`QuantumInformation.QubitSpace n` of all operators in `S.subgroup`. -/
noncomputable def codeSpace (S : PauliStabilizerGroup n) :
    Submodule ℂ (QuantumInformation.QubitSpace n) where
  carrier := {ψ | ∀ g ∈ S.subgroup,
    Matrix.toEuclideanLin (g.val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ = ψ}
  add_mem' {ψ₁ ψ₂} h₁ h₂ g hg := by rw [map_add, h₁ g hg, h₂ g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c {ψ} hψ g hg := by rw [map_smul, hψ g hg]

/-- Membership characterization for `PauliStabilizerGroup.codeSpace`. -/
@[simp]
theorem mem_codeSpace_iff (S : PauliStabilizerGroup n) {ψ : QuantumInformation.QubitSpace n} :
    ψ ∈ S.codeSpace ↔
      ∀ g ∈ S.subgroup,
        Matrix.toEuclideanLin (g.val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ = ψ :=
  Iff.rfl

private lemma odd_phase_not_mem (S : PauliStabilizerGroup n) {k : ZMod 4}
    (hk : k + k = 2) {x z : Fin n → Bool}
    (hg : (⟨QuantumInformation.pauliNUnitary k x z,
      QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ :
      ↥(QuantumInformation.pauliQubitGroup n)) ∈ S.subgroup) : False := by
  have hmem := S.subgroup.mul_mem hg hg
  rw [pauliNUnitary_sq_eq, hk] at hmem
  exact S.neg_one_not_mem hmem

/-- Every element of a Pauli stabilizer group is an involution (`g * g = 1`), excluding phases
`±i`. -/
theorem sq_eq_one_of_mem (S : PauliStabilizerGroup n)
    {g : ↥(QuantumInformation.pauliQubitGroup n)} (hg : g ∈ S.subgroup) : g * g = 1 := by
  obtain ⟨⟨k, x, z⟩, rfl⟩ := (QuantumInformation.equivPauliQubitGroup n).surjective g
  rw [equivPauliQubitGroup_mk] at hg ⊢
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · rw [pauliNUnitary_sq_eq]
    exact Subtype.ext QuantumInformation.pauliNUnitary_zero_false_false
  · exact (S.odd_phase_not_mem (by decide) hg).elim
  · rw [pauliNUnitary_sq_eq, show (2 : ZMod 4) + 2 = 0 by decide]
    exact Subtype.ext QuantumInformation.pauliNUnitary_zero_false_false
  · exact (S.odd_phase_not_mem (by decide) hg).elim

/-- The binary symplectic projection `pauliToBinary` is injective on `S.subgroup`. -/
theorem pauliToBinary_injective_on (S : PauliStabilizerGroup n) :
    Set.InjOn pauliToBinary (S.subgroup : Set ↥(QuantumInformation.pauliQubitGroup n)) := by
  intro g₁ hg₁ g₂ hg₂ heq
  have hh_mem : g₁ * g₂⁻¹ ∈ S.subgroup := S.subgroup.mul_mem hg₁ (S.subgroup.inv_mem hg₂)
  have hh_bin : pauliToBinary (g₁ * g₂⁻¹) = 0 := by
    rw [pauliToBinary_mul, pauliToBinary_inv, heq, zmod2_fun_add_self]
  obtain ⟨k, hk⟩ := (pauliToBinary_eq_zero_iff (g₁ * g₂⁻¹)).mp hh_bin
  rw [hk] at hh_mem
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · have h1 : g₁ * g₂⁻¹ = 1 := by
      rw [hk]; exact Subtype.ext QuantumInformation.pauliNUnitary_zero_false_false
    exact mul_inv_eq_one.mp h1
  · exact (S.odd_phase_not_mem (by decide) hh_mem).elim
  · exact absurd hh_mem S.neg_one_not_mem
  · exact (S.odd_phase_not_mem (by decide) hh_mem).elim

/-- Multiplying a Pauli error `e` on the right by a stabilizer `g ∈ S.subgroup` leaves its action
on every code state `ψ ∈ S.codeSpace` unchanged. -/
theorem degenerate_action_eq_on_codeSpace (S : PauliStabilizerGroup n)
    (e : ↥(QuantumInformation.pauliQubitGroup n))
    {g : ↥(QuantumInformation.pauliQubitGroup n)} (hg : g ∈ S.subgroup)
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ S.codeSpace) :
    Matrix.toEuclideanLin ((e * g).val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ =
      Matrix.toEuclideanLin (e.val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ := by
  have hmul : ((e * g).val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (e.val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (g.val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := rfl
  rw [hmul, toEuclideanLin_mul_apply, (S.mem_codeSpace_iff.mp hψ) g hg]

/-- The binary symplectic subspace `pauliToBinary '' S.subgroup` associated with `S`. -/
noncomputable def binarySubspace (S : PauliStabilizerGroup n) :
    TauCeti.LinearCode (ZMod 2) (Fin n ⊕ Fin n) where
  carrier := pauliToBinary '' (S.subgroup : Set ↥(QuantumInformation.pauliQubitGroup n))
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, S.subgroup.mul_mem hg hh, pauliToBinary_mul g h⟩
  zero_mem' := ⟨1, S.subgroup.one_mem, pauliToBinary_one⟩
  smul_mem' c {v} hv := by
    rcases zmod2_cases c with rfl | rfl
    · rw [zero_smul]; exact ⟨1, S.subgroup.one_mem, pauliToBinary_one⟩
    · rw [one_smul]; exact hv

/-- Membership characterization for `PauliStabilizerGroup.binarySubspace`. -/
@[simp]
theorem mem_binarySubspace_iff (S : PauliStabilizerGroup n) {v : Fin n ⊕ Fin n → ZMod 2} :
    v ∈ S.binarySubspace ↔ ∃ g ∈ S.subgroup, pauliToBinary g = v := Iff.rfl

/-- Every element of `S.subgroup` projects into `S.binarySubspace`. -/
theorem pauliToBinary_mem_binarySubspace (S : PauliStabilizerGroup n)
    {g : ↥(QuantumInformation.pauliQubitGroup n)} (hg : g ∈ S.subgroup) :
    pauliToBinary g ∈ S.binarySubspace :=
  ⟨g, hg, rfl⟩

/-- The binary symplectic subspace of a Pauli stabilizer group is symplectic self-orthogonal. -/
theorem binarySubspace_isSymplecticSelfOrthogonal (S : PauliStabilizerGroup n) :
    IsSymplecticSelfOrthogonal S.binarySubspace := by
  rw [isSymplecticSelfOrthogonal_iff]
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  exact (commute_pauliQubitGroup_iff_symplecticInner_eq_zero g h).mp (S.isComm g hg h hh)

/-- The normalizer (centralizer) of `S.subgroup` inside `QuantumInformation.pauliQubitGroup n`. -/
noncomputable def normalizerSubgroup (S : PauliStabilizerGroup n) :
    Subgroup ↥(QuantumInformation.pauliQubitGroup n) :=
  Subgroup.centralizer (S.subgroup : Set ↥(QuantumInformation.pauliQubitGroup n))

/-- Definitional unfolding of `PauliStabilizerGroup.normalizerSubgroup`. -/
theorem normalizerSubgroup_def (S : PauliStabilizerGroup n) :
    S.normalizerSubgroup =
      Subgroup.centralizer (S.subgroup : Set ↥(QuantumInformation.pauliQubitGroup n)) := by rfl

/-- Membership in `S.normalizerSubgroup` means commuting with every stabilizer in `S.subgroup`. -/
@[simp]
theorem mem_normalizerSubgroup_iff (S : PauliStabilizerGroup n)
    {g : ↥(QuantumInformation.pauliQubitGroup n)} :
    g ∈ S.normalizerSubgroup ↔ ∀ h ∈ S.subgroup, g * h = h * g := by
  rw [normalizerSubgroup_def, Subgroup.mem_centralizer_iff]
  exact ⟨fun hg h hh ↦ (hg h hh).symm, fun hg h hh ↦ (hg h hh).symm⟩

/-- Every stabilizer lies in the normalizer subgroup. -/
theorem subgroup_le_normalizerSubgroup (S : PauliStabilizerGroup n) :
    S.subgroup ≤ S.normalizerSubgroup := by
  intro g hg
  rw [mem_normalizerSubgroup_iff]
  exact fun h hh ↦ S.isComm g hg h hh

/-- A Pauli operator lies in `S.normalizerSubgroup` iff its binary symplectic vector lies in the
symplectic dual of `S.binarySubspace`. -/
theorem mem_normalizerSubgroup_iff_mem_symplecticDual (S : PauliStabilizerGroup n)
    {g : ↥(QuantumInformation.pauliQubitGroup n)} :
    g ∈ S.normalizerSubgroup ↔ pauliToBinary g ∈ symplecticDual S.binarySubspace := by
  rw [mem_normalizerSubgroup_iff, mem_symplecticDual_iff]
  constructor
  · rintro hg _ ⟨h, hh, rfl⟩
    exact (commute_pauliQubitGroup_iff_symplecticInner_eq_zero h g).mp (hg h hh).symm
  · intro hg h hh
    exact ((commute_pauliQubitGroup_iff_symplecticInner_eq_zero h g).mpr
      (hg (pauliToBinary h) (S.pauliToBinary_mem_binarySubspace hh))).symm

end PauliStabilizerGroup

end PauliStabilizer

/-! ### 7. The `[[5, 1, 3]]` Five-Qubit Perfect Stabilizer Code -/

section FiveQubitCode

private lemma rank_eq_card_of_vecMul_eq_zero {m : ℕ} {α : Type*} [Finite α]
    (M : Matrix (Fin m) α (ZMod 2)) (h : ∀ a : Fin m → ZMod 2, a ᵥ* M = 0 → a = 0) :
    M.rank = m := by
  have hli : LinearIndependent (ZMod 2) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hvm : a ᵥ* M = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun ha j
    intro r
    rw [h a hvm, Pi.zero_apply]
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy M) hli
  rw [Matrix.finrank_generatedBy, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Binary symplectic check matrix of the `[[5, 1, 3]]` five-qubit perfect stabilizer code,
encoding the four cyclic generators `XZZXI`, `IXZZX`, `XIXZZ`, and `ZXIXZ`. -/
def fiveQubitCheckMatrix : Matrix (Fin 4) (Fin 5 ⊕ Fin 5) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, Sum.inl 0 | 0, Sum.inl 3 | 0, Sum.inr 1 | 0, Sum.inr 2 => 1
    | 1, Sum.inl 1 | 1, Sum.inl 4 | 1, Sum.inr 2 | 1, Sum.inr 3 => 1
    | 2, Sum.inl 0 | 2, Sum.inl 2 | 2, Sum.inr 3 | 2, Sum.inr 4 => 1
    | 3, Sum.inl 1 | 3, Sum.inl 3 | 3, Sum.inr 0 | 3, Sum.inr 4 => 1
    | _, _ => 0

/-- Definitional unfolding of `fiveQubitCheckMatrix`. -/
theorem fiveQubitCheckMatrix_def :
    fiveQubitCheckMatrix =
      Matrix.of fun r c ↦
        match r, c with
        | 0, Sum.inl 0 | 0, Sum.inl 3 | 0, Sum.inr 1 | 0, Sum.inr 2 => 1
        | 1, Sum.inl 1 | 1, Sum.inl 4 | 1, Sum.inr 2 | 1, Sum.inr 3 => 1
        | 2, Sum.inl 0 | 2, Sum.inl 2 | 2, Sum.inr 3 | 2, Sum.inr 4 => 1
        | 3, Sum.inl 1 | 3, Sum.inl 3 | 3, Sum.inr 0 | 3, Sum.inr 4 => 1
        | _, _ => 0 := by rfl

private lemma fiveQubitCheckMatrix_comm :
    fiveQubitCheckMatrix * Matrix.J (Fin 5) (ZMod 2) * fiveQubitCheckMatrixᵀ = 0 := by
  decide

/-- The `[[5, 1, 3]]` five-qubit perfect quantum stabilizer code. -/
def fiveQubitCode : StabilizerCode (Fin 5) (Fin 4) where
  checkMatrix := fiveQubitCheckMatrix
  comm := fiveQubitCheckMatrix_comm

/-- The check matrix of `fiveQubitCode` is `fiveQubitCheckMatrix`. -/
@[simp]
theorem fiveQubitCode_checkMatrix : fiveQubitCode.checkMatrix = fiveQubitCheckMatrix := by rfl

/-- Logical operator matrix for the `[[5, 1, 3]]` five-qubit code with rows $\bar{X} = XXXXX$
and $\bar{Z} = ZZZZZ$. -/
def fiveQubitLogicalMatrix : Matrix (Fin 2) (Fin 5 ⊕ Fin 5) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, Sum.inl _ => 1
    | 1, Sum.inr _ => 1
    | _, _ => 0

/-- Definitional unfolding of `fiveQubitLogicalMatrix`. -/
theorem fiveQubitLogicalMatrix_def :
    fiveQubitLogicalMatrix =
      Matrix.of fun r c ↦
        match r, c with
        | 0, Sum.inl _ => 1
        | 1, Sum.inr _ => 1
        | _, _ => 0 := by rfl

private lemma fiveQubit_vecMul_eq_zero :
    ∀ a : Fin 4 → ZMod 2, a ᵥ* fiveQubitCheckMatrix = 0 → a = 0 := by decide

private lemma fiveQubit_logical_vecMul_eq_zero :
    ∀ b : Fin 2 → ZMod 2, b ᵥ* fiveQubitLogicalMatrix = 0 → b = 0 := by decide

private lemma fiveQubit_disjoint_vecMul :
    ∀ (a : Fin 4 → ZMod 2) (b : Fin 2 → ZMod 2),
      a ᵥ* fiveQubitCheckMatrix = b ᵥ* fiveQubitLogicalMatrix → b = 0 := by decide

private lemma fiveQubit_syndrome_mul_logical :
    fiveQubitCheckMatrix * Matrix.J (Fin 5) (ZMod 2) * fiveQubitLogicalMatrixᵀ = 0 := by decide

private lemma fiveQubit_nontrivial_symplecticWeight_ge_three :
    ∀ (a : Fin 4 → ZMod 2) (b : Fin 2 → ZMod 2), b ≠ 0 →
      3 ≤ (Finset.univ.filter fun i : Fin 5 ↦
        (a ᵥ* fiveQubitCheckMatrix + b ᵥ* fiveQubitLogicalMatrix) (Sum.inl i) ≠ 0 ∨
        (a ᵥ* fiveQubitCheckMatrix + b ᵥ* fiveQubitLogicalMatrix) (Sum.inr i) ≠ 0).card := by
  decide

/-- The four stabilizer generators of the five-qubit code are linearly independent, so its check
matrix has rank `4`. -/
theorem fiveQubitCode_rank : fiveQubitCode.checkMatrix.rank = 4 :=
  rank_eq_card_of_vecMul_eq_zero fiveQubitCheckMatrix fiveQubit_vecMul_eq_zero

/-- The five-qubit code encodes `1` logical qubit. -/
theorem fiveQubitCode_logicalQubits : fiveQubitCode.logicalQubits = 1 := by
  rw [StabilizerCode.logicalQubits_def, fiveQubitCode_rank, Fintype.card_fin]

/-- The matrix `fiveQubitLogicalMatrix` (`XXXXX`, `ZZZZZ`) is a logical operator matrix for
`fiveQubitCode`. -/
theorem fiveQubitCode_isLogicalMatrix :
    fiveQubitCode.IsLogicalMatrix fiveQubitLogicalMatrix := by
  have hL_le : fiveQubitLogicalMatrix.generatedBy ≤ fiveQubitCode.normalizerSpace := by
    rw [StabilizerCode.normalizerSpace_def, StabilizerCode.syndromeMatrix_def,
      fiveQubitCode_checkMatrix, Matrix.generatedBy_le_checkedBy_iff]
    exact fiveQubit_syndrome_mul_logical
  have hL_rank : fiveQubitLogicalMatrix.rank = 2 :=
    rank_eq_card_of_vecMul_eq_zero fiveQubitLogicalMatrix fiveQubit_logical_vecMul_eq_zero
  have hinf : fiveQubitCode.stabilizerSpace ⊓ fiveQubitLogicalMatrix.generatedBy = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hvS, hvL⟩
    rw [StabilizerCode.mem_stabilizerSpace_iff, fiveQubitCode_checkMatrix] at hvS
    rw [Matrix.mem_generatedBy_iff] at hvL
    rcases hvS with ⟨a, ha⟩
    rcases hvL with ⟨b, hb⟩
    have hb0 : b = 0 := fiveQubit_disjoint_vecMul a b (ha.trans hb.symm)
    rw [Submodule.mem_bot, ← hb, hb0, Matrix.zero_vecMul]
  have hsup_le :
      fiveQubitCode.stabilizerSpace ⊔ fiveQubitLogicalMatrix.generatedBy ≤
        fiveQubitCode.normalizerSpace :=
    sup_le fiveQubitCode.stabilizerSpace_le_normalizerSpace hL_le
  have hdim_eq :
      Module.finrank (ZMod 2)
          ↥(fiveQubitCode.stabilizerSpace ⊔ fiveQubitLogicalMatrix.generatedBy) =
        Module.finrank (ZMod 2) fiveQubitCode.normalizerSpace := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      fiveQubitCode.stabilizerSpace fiveQubitLogicalMatrix.generatedBy
    rw [hinf, finrank_bot, add_zero, fiveQubitCode.finrank_stabilizerSpace, fiveQubitCode_rank,
      Matrix.finrank_generatedBy, hL_rank] at hsup
    rw [hsup, fiveQubitCode.finrank_normalizerSpace, fiveQubitCode_rank, Fintype.card_fin]
  exact ⟨hL_le, Submodule.eq_of_le_of_finrank_eq hsup_le hdim_eq⟩

/-- The `[[5, 1, 3]]` five-qubit perfect stabilizer code has minimum Pauli distance `3`. -/
theorem fiveQubitCode_minDist : fiveQubitCode.minDist = 3 := by
  have hk : 0 < fiveQubitCode.logicalQubits := by rw [fiveQubitCode_logicalQubits]; omega
  apply le_antisymm
  · let a₀ : Fin 4 → ZMod 2 := Pi.single 0 1
    let b₀ : Fin 2 → ZMod 2 := Pi.single 0 1
    let v : Fin 5 ⊕ Fin 5 → ZMod 2 :=
      a₀ ᵥ* fiveQubitCheckMatrix + b₀ ᵥ* fiveQubitLogicalMatrix
    have hvN : v ∈ fiveQubitCode.normalizerSpace :=
      fiveQubitCode.normalizerSpace.add_mem
        (fiveQubitCode.stabilizerSpace_le_normalizerSpace
          ((fiveQubitCode.mem_stabilizerSpace_iff).mpr ⟨a₀, rfl⟩))
        (fiveQubitCode_isLogicalMatrix.1 (Matrix.mem_generatedBy_iff.mpr ⟨b₀, rfl⟩))
    have hvS : v ∉ fiveQubitCode.stabilizerSpace := by
      rw [fiveQubitCode_isLogicalMatrix.mem_stabilizerSpace_iff hvN]
      decide
    have hwt : symplecticWeight v = 3 := by rw [symplecticWeight_def]; decide
    rw [← hwt]
    exact fiveQubitCode.minDist_le hvN hvS
  · apply fiveQubitCode.le_minDist hk
    intro v hvN hvS
    have hmem : v ∈ fiveQubitCode.stabilizerSpace ⊔ fiveQubitLogicalMatrix.generatedBy := by
      rw [fiveQubitCode_isLogicalMatrix.2]; exact hvN
    rcases Submodule.mem_sup.mp hmem with ⟨u, huS, w, hwL, rfl⟩
    obtain ⟨a, rfl⟩ := (fiveQubitCode.mem_stabilizerSpace_iff).mp huS
    obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hwL
    have hb0 : b ≠ 0 := by
      intro hb
      subst hb
      apply hvS
      rw [Matrix.zero_vecMul, add_zero]
      exact (fiveQubitCode.mem_stabilizerSpace_iff).mpr ⟨a, rfl⟩
    rw [symplecticWeight_def]
    exact fiveQubit_nontrivial_symplecticWeight_ge_three a b hb0

end FiveQubitCode

end QuantumCode
