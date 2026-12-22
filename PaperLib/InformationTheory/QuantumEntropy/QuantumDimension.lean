module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.OperationalDimension
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith

/-!
# Quantum State-Effect Spaces and Equality of Operational and Information Dimension

This module instantiates the generalized probabilistic theory (GPT) framework of
`PaperLib.InformationTheory.QuantumEntropy.OperationalDimension` on finite-dimensional complex
quantum systems `Matrix.HermFrobenius m` under standard Lean axioms:

1. **Quantum state-effect space** (`QuantumInformation.hermUnit`,
   `QuantumInformation.quantumTheory`): built on `Matrix.HermFrobenius m` from the self-dual
   positive semidefinite cone `ProperCone.hermPsdCone m` and identity order unit `hermUnit m`,
   identifying normalized states with `Matrix.IsDensityMatrix`
   (`quantumTheory_isNormalizedState_iff`) and effects with operator order intervals `0 ≤ E ≤ I`
   (`quantumTheory_isEffect_iff`).
2. **Orthogonal-support rigidity and dimension bound**: two density matrices perfectly distinguished
   by a quantum effect `0 ≤ E ≤ I` have orthogonal supports `ρ₁ * ρ₂ = 0`
   (`quantum_pairwiseDistinguishable_mul_eq_zero`), and any finite family of density matrices on `m`
   with pairwise zero products has cardinality at most `Fintype.card m`
   (`quantum_card_le_of_pairwise_mul_eq_zero`).
3. **Computational basis projectors and exact dimensions**: `QuantumInformation.hermBasisProj`,
   establishing that both the operational dimension (`quantumTheory_hasOperationalDim`) and the
   information dimension (`quantumTheory_hasInformationDim`) of `quantumTheory m` equal the Hilbert
   space dimension `Fintype.card m` (so finite-dimensional quantum theory exhibits no dimension
   mismatch: `quantumTheory_operationalDim_eq_informationDim`).

## Main declarations

- `QuantumInformation.hermUnit`, `QuantumInformation.quantumTheory`,
  `QuantumInformation.quantumTheory_isNormalizedState_iff`,
  `QuantumInformation.quantumTheory_isEffect_iff`.
- `QuantumInformation.hermBasisProj`, `QuantumInformation.hermBasisProj_mem_hermPsdCone`,
  `QuantumInformation.sum_hermBasisProj_eq_hermUnit`.
- `QuantumInformation.quantum_pairwiseDistinguishable_mul_eq_zero`,
  `QuantumInformation.quantum_card_le_of_pairwise_mul_eq_zero`.
- `QuantumInformation.quantumTheory_hasOperationalDim`,
  `QuantumInformation.quantumTheory_hasInformationDim`,
  `QuantumInformation.quantumTheory_operationalDim_eq_informationDim`,
  `QuantumInformation.qubit_quantumTheory_dims`.

## References

* Sahil Gopalkrishna Naik, Edwin Peter Lobo, Samrat Sen, Ramkrishna Patra, Mir Alimuddin, et
  al., *Composition of multipartite quantum systems: perspective from time-like paradigm*,
  arXiv:2107.08675 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace

namespace QuantumInformation

private lemma im_trace_eq_zero {p : Type*} [Fintype p] {X : Matrix p p ℂ}
    (hX : X.IsHermitian) : X.trace.im = 0 := by
  have hconj : star X.trace = X.trace := by
    rw [← Matrix.trace_conjTranspose, hX.eq]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-! ### 1. Quantum state-effect space -/

/-- The identity matrix `1` bundled as an element of `Matrix.HermFrobenius m`. -/
def hermUnit (m : Type*) [DecidableEq m] : Matrix.HermFrobenius m :=
  Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one

/-- Definitional expansion of `QuantumInformation.hermUnit`. -/
theorem hermUnit_def (m : Type*) [DecidableEq m] :
    hermUnit m = Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one := by
  rfl

/-- Underlying matrix of `QuantumInformation.hermUnit m`. -/
@[simp, grind =]
theorem toMatrix_hermUnit (m : Type*) [DecidableEq m] :
    (hermUnit m).toMatrix = (1 : Matrix m m ℂ) := by
  rfl

/-- Left real Frobenius inner product with `hermUnit m` equals `(X.toMatrix.trace).re`. -/
theorem inner_hermUnit_left {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix.HermFrobenius m) : ⟪hermUnit m, X⟫_ℝ = (X.toMatrix.trace).re := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermUnit, Matrix.one_mul]

/-- Right real Frobenius inner product with `hermUnit m` equals `(X.toMatrix.trace).re`. -/
theorem inner_hermUnit_right {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix.HermFrobenius m) : ⟪X, hermUnit m⟫_ℝ = (X.toMatrix.trace).re := by
  rw [real_inner_comm, inner_hermUnit_left]

/-- Squared norm / self-pairing of `hermUnit m` equals `Fintype.card m`. -/
theorem inner_hermUnit_self (m : Type*) [Fintype m] [DecidableEq m] :
    ⟪hermUnit m, hermUnit m⟫_ℝ = Fintype.card m := by
  rw [inner_hermUnit_left, toMatrix_hermUnit, Matrix.trace_one]
  simp

/-- `hermUnit m` belongs to the Hermitian positive semidefinite cone `ProperCone.hermPsdCone m`. -/
theorem hermUnit_mem_hermPsdCone (m : Type*) [Fintype m] [DecidableEq m] :
    hermUnit m ∈ ProperCone.hermPsdCone m := by
  rw [ProperCone.mem_hermPsdCone_iff, toMatrix_hermUnit]
  exact Matrix.PosSemidef.one

/-- The finite-dimensional quantum state-effect space on `Matrix.HermFrobenius m`, built from the
self-dual positive semidefinite cone `ProperCone.hermPsdCone m` and identity unit `hermUnit m`. -/
def quantumTheory (m : Type*) [Fintype m] [DecidableEq m] :
    StateEffectSpace (Matrix.HermFrobenius m) :=
  StateEffectSpace.ofProperCone (ProperCone.hermPsdCone m) (hermUnit m)
    ((ProperCone.innerDual_hermPsdCone m).symm ▸ hermUnit_mem_hermPsdCone m)

/-- Definitional expansion of `QuantumInformation.quantumTheory`. -/
theorem quantumTheory_def (m : Type*) [Fintype m] [DecidableEq m] :
    quantumTheory m =
      StateEffectSpace.ofProperCone (ProperCone.hermPsdCone m) (hermUnit m)
        ((ProperCone.innerDual_hermPsdCone m).symm ▸ hermUnit_mem_hermPsdCone m) := by
  rfl

/-- The state cone of `quantumTheory m` is `ProperCone.hermPsdCone m`. -/
@[simp]
theorem quantumTheory_stateCone (m : Type*) [Fintype m] [DecidableEq m] :
    (quantumTheory m).stateCone = ProperCone.hermPsdCone m := by
  rw [quantumTheory_def, StateEffectSpace.ofProperCone_stateCone]

/-- The unit effect of `quantumTheory m` is `hermUnit m`. -/
@[simp]
theorem quantumTheory_unit (m : Type*) [Fintype m] [DecidableEq m] :
    (quantumTheory m).unit = hermUnit m := by
  rw [quantumTheory_def, StateEffectSpace.ofProperCone_unit]

/-- Membership in the effect cone of `quantumTheory m` is positive semidefiniteness. -/
@[simp]
theorem mem_quantumTheory_effectCone_iff {m : Type*} [Fintype m] [DecidableEq m]
    {E : Matrix.HermFrobenius m} :
    E ∈ (quantumTheory m).effectCone ↔ E.toMatrix.PosSemidef := by
  rw [quantumTheory_def, StateEffectSpace.mem_ofProperCone_effectCone_iff,
    ProperCone.innerDual_hermPsdCone, ProperCone.mem_hermPsdCone_iff]

/-- Normalized states in `quantumTheory m` are precisely quantum density matrices. -/
theorem quantumTheory_isNormalizedState_iff {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix.HermFrobenius m} :
    (quantumTheory m).IsNormalizedState ρ ↔ ρ.toMatrix.IsDensityMatrix := by
  rw [StateEffectSpace.isNormalizedState_iff, quantumTheory_stateCone, quantumTheory_unit,
    inner_hermUnit_left, Matrix.isDensityMatrix_iff]
  change (ρ ∈ ProperCone.hermPsdCone m ∧ _) ↔ _
  rw [ProperCone.mem_hermPsdCone_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hre
    exact Complex.ext hre (by simp [im_trace_eq_zero ρ.isHermitian_toMatrix])
  · intro htr
    simp [htr]

/-- Effects in `quantumTheory m` are Hermitian matrices `E` with `0 ≤ E` and `0 ≤ 1 - E`. -/
theorem quantumTheory_isEffect_iff {m : Type*} [Fintype m] [DecidableEq m]
    {E : Matrix.HermFrobenius m} :
    (quantumTheory m).IsEffect E ↔ E.toMatrix.PosSemidef ∧ (1 - E.toMatrix).PosSemidef := by
  rw [StateEffectSpace.isEffect_iff, mem_quantumTheory_effectCone_iff,
    mem_quantumTheory_effectCone_iff, quantumTheory_unit, map_sub, toMatrix_hermUnit]

/-- Every positive semidefinite matrix `A` satisfies `A ≤ (Tr A).re • 1` in the Loewner order. -/
theorem posSemidef_re_trace_smul_one_sub {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosSemidef) :
    ((A.trace).re • (1 : Matrix p p ℂ) - A).PosSemidef := by
  let U : Matrix p p ℂ := hA.isHermitian.eigenvectorUnitary
  have hdiag_eq : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    have hst := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star] at hst
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have htr : (A.trace).re = ∑ j : p, hA.isHermitian.eigenvalues j := by
    simpa using congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  have hsub_conj : Uᴴ * ((A.trace).re • (1 : Matrix p p ℂ) - A) * U =
      diagonal (fun i : p => (((A.trace).re - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU,
      hdiag_eq]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.real_smul]
    · simp [hij]
  have hpsd_diag : (Uᴴ * ((A.trace).re • (1 : Matrix p p ℂ) - A) * U).PosSemidef := by
    rw [hsub_conj, posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real, sub_nonneg, htr]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hU_eq : U * (Uᴴ * ((A.trace).re • (1 : Matrix p p ℂ) - A) * U) * Uᴴ =
      (A.trace).re • (1 : Matrix p p ℂ) - A := by
    have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    calc
      U * (Uᴴ * ((A.trace).re • (1 : Matrix p p ℂ) - A) * U) * Uᴴ
          = (U * Uᴴ) * ((A.trace).re • (1 : Matrix p p ℂ) - A) * (U * Uᴴ) := by
              simp only [Matrix.mul_assoc]
      _ = (A.trace).re • (1 : Matrix p p ℂ) - A := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  rw [← hU_eq]
  exact hpsd_diag.mul_mul_conjTranspose_same U

/-- Bundled trace-unit domination: for `A ∈ ProperCone.hermPsdCone m`,
`⟪hermUnit m, A⟫_ℝ • hermUnit m - A ∈ ProperCone.hermPsdCone m`. -/
theorem inner_hermUnit_smul_sub_mem_hermPsdCone {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix.HermFrobenius m} (hA : A ∈ ProperCone.hermPsdCone m) :
    ⟪hermUnit m, A⟫_ℝ • hermUnit m - A ∈ ProperCone.hermPsdCone m := by
  rw [ProperCone.mem_hermPsdCone_iff, map_sub, map_smul, toMatrix_hermUnit, inner_hermUnit_left]
  exact posSemidef_re_trace_smul_one_sub hA

/-! ### 2. Computational basis rank-one projectors -/

/-- The computational basis rank-one projector `|i⟩⟨i|` (`Matrix.single i i 1`) bundled in
`Matrix.HermFrobenius m`. -/
def hermBasisProj {m : Type*} [DecidableEq m] (i : m) :
    Matrix.HermFrobenius m :=
  Matrix.HermFrobenius.ofIsHermitian (Matrix.single i i (1 : ℂ))
    (by ext a b; simp [Matrix.single_apply, and_comm])

/-- Definitional expansion of `QuantumInformation.hermBasisProj`. -/
theorem hermBasisProj_def {m : Type*} [DecidableEq m] (i : m) :
    hermBasisProj i =
      Matrix.HermFrobenius.ofIsHermitian (Matrix.single i i (1 : ℂ))
        (by ext a b; simp [Matrix.single_apply, and_comm]) := by
  rfl

/-- Underlying matrix of `QuantumInformation.hermBasisProj i`. -/
@[simp, grind =]
theorem toMatrix_hermBasisProj {m : Type*} [DecidableEq m] (i : m) :
    (hermBasisProj i).toMatrix = Matrix.single i i (1 : ℂ) := by
  rfl

/-- Each computational basis projector `hermBasisProj i` lies in `ProperCone.hermPsdCone m`. -/
theorem hermBasisProj_mem_hermPsdCone {m : Type*} [Fintype m] [DecidableEq m] (i : m) :
    hermBasisProj i ∈ ProperCone.hermPsdCone m := by
  rw [ProperCone.mem_hermPsdCone_iff, toMatrix_hermBasisProj]
  have hvec : Matrix.single i i (1 : ℂ) =
      Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; simp [Matrix.vecMulVec_apply]
    · subst ha; simp [Matrix.vecMulVec_apply, hb, Ne.symm hb]
    · subst hb; simp [Matrix.vecMulVec_apply, ha, Ne.symm ha]
    · simp [Matrix.vecMulVec_apply, ha, Ne.symm ha]
  rw [hvec]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Each computational basis projector `hermBasisProj i` has trace `1`. -/
@[simp]
theorem inner_hermUnit_hermBasisProj {m : Type*} [Fintype m] [DecidableEq m] (i : m) :
    ⟪hermUnit m, hermBasisProj i⟫_ℝ = 1 := by
  rw [inner_hermUnit_left, toMatrix_hermBasisProj, Matrix.trace]
  simp

/-- Orthonormality of computational basis projectors under the real Frobenius inner product. -/
@[simp]
theorem inner_hermBasisProj_self {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    ⟪hermBasisProj i, hermBasisProj j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermBasisProj, toMatrix_hermBasisProj]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.trace]
  · have hmul : Matrix.single i i (1 : ℂ) * Matrix.single j j (1 : ℂ) = 0 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.2.trans h2.1.symm) hij
      · ring
      · ring
      · ring
    simp [hmul, hij]

/-- Resolution of the identity: `∑ i, hermBasisProj i = hermUnit m`. -/
theorem sum_hermBasisProj_eq_hermUnit (m : Type*) [Fintype m] [DecidableEq m] :
    ∑ i : m, hermBasisProj i = hermUnit m := by
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [map_sum, toMatrix_hermUnit]
  ext a b
  simp only [Matrix.sum_apply, toMatrix_hermBasisProj, Matrix.single_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hab

/-! ### 3. Orthogonal-support rigidity and operational / information dimension -/

/-- Two density matrices perfectly distinguished by a quantum effect `E` (`Tr(E ρ₁) = 1` and
`Tr(E ρ₂) = 0`) have orthogonal supports (`ρ₁ * ρ₂ = 0`). -/
theorem quantum_pairwiseDistinguishable_mul_eq_zero
    {m : Type*} [Fintype m] [DecidableEq m] {ρ₁ ρ₂ E : Matrix m m ℂ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix)
    (hE : E.PosSemidef) (h1E : (1 - E).PosSemidef)
    (h1 : ((E * ρ₁).trace).re = 1) (h0 : ((E * ρ₂).trace).re = 0) :
    ρ₁ * ρ₂ = 0 := by
  have hEρ₂ : E * ρ₂ = 0 :=
    (hE.hermTraceInner_eq_zero_iff_mul_eq_zero hρ₂.posSemidef).mp h0
  have h1E_tr : Matrix.hermTraceInner (1 - E) ρ₁ = 0 := by
    rw [Matrix.hermTraceInner_def, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Complex.sub_re, hρ₁.trace, Complex.one_re, h1, sub_self]
  have h1Eρ₁ : (1 - E) * ρ₁ = 0 :=
    (h1E.hermTraceInner_eq_zero_iff_mul_eq_zero hρ₁.posSemidef).mp h1E_tr
  have hEρ₁ : E * ρ₁ = ρ₁ := (sub_eq_zero.mp (by simpa [sub_mul] using h1Eρ₁)).symm
  have hρ₁E : ρ₁ * E = ρ₁ := by
    calc
      ρ₁ * E = ρ₁ᴴ * Eᴴ := by rw [hρ₁.isHermitian.eq, hE.isHermitian.eq]
      _ = (E * ρ₁)ᴴ := (Matrix.conjTranspose_mul E ρ₁).symm
      _ = ρ₁ᴴ := by rw [hEρ₁]
      _ = ρ₁ := hρ₁.isHermitian.eq
  calc
    ρ₁ * ρ₂ = (ρ₁ * E) * ρ₂ := by rw [hρ₁E]
    _ = ρ₁ * (E * ρ₂) := Matrix.mul_assoc ρ₁ E ρ₂
    _ = 0 := by rw [hEρ₂, Matrix.mul_zero]

/-- Any family of density matrices on `m` with pairwise zero products (`ρ i * ρ j = 0` for
`i ≠ j`) has cardinality at most `Fintype.card m`. -/
theorem quantum_card_le_of_pairwise_mul_eq_zero
    {ι m : Type*} [Fintype ι] [Fintype m] {ρ : ι → Matrix m m ℂ}
    (hρ : ∀ i, (ρ i).IsDensityMatrix) (hmul : ∀ ⦃i j : ι⦄, i ≠ j → ρ i * ρ j = 0) :
    Fintype.card ι ≤ Fintype.card m := by
  classical
  have hcol : ∀ i : ι, ∃ c : m, (WithLp.toLp 2 fun r : m => ρ i r c) ≠ 0 := by
    intro i
    have hne : ρ i ≠ 0 := fun h0 => by
      have htr := (hρ i).trace
      simp [h0] at htr
    obtain ⟨r, c, hrc⟩ : ∃ r c : m, ρ i r c ≠ 0 := by
      by_contra! hall
      exact hne (Matrix.ext hall)
    refine ⟨c, fun hv => hrc ?_⟩
    simpa using congrArg (fun v : EuclideanSpace ℂ m => v r) hv
  choose c hc using hcol
  let v : ι → EuclideanSpace ℂ m := fun i => WithLp.toLp 2 fun r : m => ρ i r (c i)
  have horth : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, dotProduct, Pi.star_apply]
    have hprod : ∑ r : m, ρ j r (c j) * star (ρ i r (c i)) = (ρ i * ρ j) (c i) (c j) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hi_herm := congrFun (congrFun (hρ i).isHermitian.eq (c i)) r
      simp only [Matrix.conjTranspose_apply] at hi_herm
      rw [← hi_herm, mul_comm]
    rw [hprod, hmul hij, Matrix.zero_apply]
  have hli : LinearIndependent ℂ v := linearIndependent_of_ne_zero_of_inner_eq_zero hc horth
  simpa [finrank_euclideanSpace] using hli.fintype_card_le_finrank

private lemma quantumTheory_isDistinguishable_basis (m : Type*) [Fintype m] [DecidableEq m] :
    (quantumTheory m).IsDistinguishable
      (fun k : Fin (Fintype.card m) => hermBasisProj ((Fintype.equivFin m).symm k)) := by
  classical
  rw [StateEffectSpace.isDistinguishable_iff]
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let ω : Fin (Fintype.card m) → Matrix.HermFrobenius m := fun k => hermBasisProj (e k)
  refine ⟨fun k => ?_, ω, ?_, fun k l => ?_⟩
  · rw [StateEffectSpace.isNormalizedState_iff, quantumTheory_stateCone, quantumTheory_unit]
    exact ⟨hermBasisProj_mem_hermPsdCone (e k), inner_hermUnit_hermBasisProj (e k)⟩
  · refine (quantumTheory m).isMeasurement_of_mem_effectCone_sum_eq (fun k => ?_) ?_
    · rw [mem_quantumTheory_effectCone_iff]
      exact hermBasisProj_mem_hermPsdCone (e k)
    · rw [quantumTheory_unit]
      exact (e.sum_comp hermBasisProj).trans (sum_hermBasisProj_eq_hermUnit m)
  · by_cases hkl : k = l <;>
      simp only [ω, e, inner_hermBasisProj_self, Equiv.apply_eq_iff_eq, hkl, ↓reduceIte]

private lemma card_le_of_quantumTheory_isPairwiseDistinguishable
    {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    {ω : Fin n → Matrix.HermFrobenius m}
    (hω : (quantumTheory m).IsPairwiseDistinguishable ω) : n ≤ Fintype.card m := by
  rw [StateEffectSpace.isPairwiseDistinguishable_iff] at hω
  have hdens : ∀ i : Fin n, (ω i).toMatrix.IsDensityMatrix := fun i =>
    (quantumTheory_isNormalizedState_iff).mp (hω.1 i)
  have hmul : ∀ ⦃i j : Fin n⦄, i ≠ j → (ω i).toMatrix * (ω j).toMatrix = 0 := by
    intro i j hij
    obtain ⟨E, hE, h1, h0⟩ := hω.2 hij
    rw [quantumTheory_isEffect_iff] at hE
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul] at h1 h0
    exact quantum_pairwiseDistinguishable_mul_eq_zero (hdens i) (hdens j) hE.1 hE.2 h1 h0
  simpa using quantum_card_le_of_pairwise_mul_eq_zero hdens hmul

/-- The information dimension of `quantumTheory m` equals `Fintype.card m`. -/
theorem quantumTheory_hasInformationDim (m : Type*) [Fintype m] [DecidableEq m] :
    (quantumTheory m).HasInformationDim (Fintype.card m) := by
  rw [StateEffectSpace.hasInformationDim_iff]
  exact ⟨⟨_, (quantumTheory_isDistinguishable_basis m).isPairwiseDistinguishable⟩,
    fun _ _ hω => card_le_of_quantumTheory_isPairwiseDistinguishable hω⟩

/-- The operational dimension of `quantumTheory m` equals `Fintype.card m`. -/
theorem quantumTheory_hasOperationalDim (m : Type*) [Fintype m] [DecidableEq m] :
    (quantumTheory m).HasOperationalDim (Fintype.card m) := by
  rw [StateEffectSpace.hasOperationalDim_iff]
  exact ⟨⟨_, quantumTheory_isDistinguishable_basis m⟩,
    fun _ _ hω =>
      card_le_of_quantumTheory_isPairwiseDistinguishable hω.isPairwiseDistinguishable⟩

/-- For every finite-dimensional quantum system `quantumTheory m`, operational dimension and
information dimension coincide with `Fintype.card m`. -/
theorem quantumTheory_operationalDim_eq_informationDim (m : Type*) [Fintype m] [DecidableEq m] :
    (quantumTheory m).operationalDim = Fintype.card m ∧
      (quantumTheory m).informationDim = Fintype.card m :=
  ⟨(quantumTheory_hasOperationalDim m).operationalDim_eq,
    (quantumTheory_hasInformationDim m).informationDim_eq⟩

/-- Concrete qubit witness: `quantumTheory (Fin 2)` has operational and information dimension `2`.
-/
theorem qubit_quantumTheory_dims :
    (quantumTheory (Fin 2)).HasOperationalDim 2 ∧
      (quantumTheory (Fin 2)).HasInformationDim 2 := by
  simpa using And.intro (quantumTheory_hasOperationalDim (Fin 2))
    (quantumTheory_hasInformationDim (Fin 2))

end QuantumInformation
