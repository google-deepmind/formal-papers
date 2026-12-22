module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Sequential Quantum Combs and Unitary Circuit Chains

This module develops the finite-dimensional theory of sequential $m$-slot quantum combs on
matrix C⋆-algebras `CStarMatrix n n ℂ`:

1. **Unitary channels, density-matrix prepending, basis reindexing, and Choi projectors**:
   `QuantumInformation.QuantumChannel.ofUnitary`,
   `QuantumInformation.QuantumChannel.prependDensity`,
   `QuantumInformation.QuantumChannel.reindex`, and `QuantumInformation.choiVecProj`, together with
   composition, Kronecker, pure-state, partial-trace factorization, and flattened-Choi laws.
2. **Sequential $m$-slot quantum combs**: `QuantumInformation.combInWire`,
   `QuantumInformation.combOutWire`, `QuantumInformation.SequentialComb`,
   `QuantumInformation.SequentialComb.composeChain`, `QuantumInformation.SequentialComb.eval`,
   and `QuantumInformation.SequentialComb.evalWithEffect`, modeling $m + 1$ adaptive memory
   teeth $\mathcal{V}_0, \dots, \mathcal{V}_m$ wired across $m$ slot operations
   $\mathcal{N}_0, \dots, \mathcal{N}_{m-1}$ with trace-out or post-selection on the final
   ancilla register.
3. **Unitary comb chains and canonical realizations**: `QuantumInformation.unitaryChainOp`,
   `QuantumInformation.SequentialComb.ofUnitaryTeeth`,
   `QuantumInformation.SequentialComb.eval_ofUnitaryTeeth`,
   `QuantumInformation.SequentialComb.evalWithEffect_ofUnitaryTeeth`, and
   `QuantumInformation.SequentialComb.idComb`, showing that sequential combs with unitary teeth
   and unitary slot inputs compose coherently via the matrix product of teeth and slot unitaries.

## Main declarations

- `QuantumInformation.QuantumChannel.ofUnitary`,
  `QuantumInformation.QuantumChannel.prependDensity`,
  `QuantumInformation.QuantumChannel.reindex`, `QuantumInformation.choiVecProj`,
  `QuantumInformation.block_choiMatrix_ofUnitary`.
- `QuantumInformation.combInWire`, `QuantumInformation.combOutWire`,
  `QuantumInformation.combOutWireCastEquiv`, `QuantumInformation.combOutWireLastEquiv`,
  `QuantumInformation.SequentialComb`, `QuantumInformation.SequentialComb.composeChain`,
  `QuantumInformation.SequentialComb.eval`, `QuantumInformation.SequentialComb.evalWithEffect`.
- `QuantumInformation.unitaryChainOp`, `QuantumInformation.SequentialComb.ofUnitaryTeeth`,
  `QuantumInformation.SequentialComb.evalWithEffect_ofUnitaryTeeth`,
  `QuantumInformation.SequentialComb.eval_ofUnitaryTeeth`,
  `QuantumInformation.SequentialComb.idComb`,
  `QuantumInformation.exists_sequentialComb_fin_two_unitary_witness`.

## References

* Yin Mo, Lei Zhang, Yu-Ao Chen, Yingjian Liu, Tengxiang Lin, et al., *Parameterized quantum
  comb and simpler circuits for reversing unknown qubit-unitary operations*, arXiv:2403.03761
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

universe u v

namespace QuantumInformation

/-! ### 1. Unitary channels, density-matrix prepending, reindexing, and Choi vectorization -/

section UnitaryAndPrepend

private lemma kronecker_one_left_mem_unitary {a n : Type*} [Fintype a] [Fintype n]
    [DecidableEq a] [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ((1 : Matrix a a ℂ) ⊗ₖ U) ∈ Matrix.unitaryGroup (a × n) ℂ :=
  Matrix.kronecker_mem_unitary (Submonoid.one_mem (Matrix.unitaryGroup a ℂ)) hU

private lemma ofMatrix_symm_conjTranspose {m n : Type*} (M : Matrix m n ℂ) :
    CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix M).conjTranspose = Mᴴ := rfl

/-- Unitary conjugation channel `X ↦ U * X * Uᴴ` on `CStarMatrix n n ℂ`. -/
def QuantumChannel.ofUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) : QuantumChannel n n :=
  QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ CStarMatrix.ofMatrix U) (by
    simp only [Fintype.sum_unique]
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU)

/-- Evaluation of `QuantumChannel.ofUnitary U hU`. -/
@[simp, grind =]
theorem QuantumChannel.ofUnitary_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (X : CStarMatrix n n ℂ) :
    QuantumChannel.ofUnitary U hU X =
      CStarMatrix.ofMatrix U * X * (CStarMatrix.ofMatrix U).conjTranspose := by
  unfold QuantumChannel.ofUnitary
  simp

/-- `QuantumChannel.ofUnitary 1` is the identity channel. -/
@[simp]
theorem QuantumChannel.ofUnitary_one (n : Type*) [Fintype n] [DecidableEq n] :
    QuantumChannel.ofUnitary (1 : Matrix n n ℂ) (Submonoid.one_mem _) = QuantumChannel.id n := by
  refine QuantumChannel.ext fun X ↦ ?_
  rw [QuantumChannel.ofUnitary_apply, QuantumChannel.id_apply]
  apply CStarMatrix.ofMatrix.symm.injective
  simp [CStarMatrix.ofMatrix_symm_mul]

/-- Composition of unitary channels equals the channel of the product unitary. -/
theorem QuantumChannel.ofUnitary_comp {n : Type*} [Fintype n] [DecidableEq n]
    {V U : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    (QuantumChannel.ofUnitary V hV).comp (QuantumChannel.ofUnitary U hU) =
      QuantumChannel.ofUnitary (V * U) (Submonoid.mul_mem _ hV hU) := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [QuantumChannel.comp_apply, QuantumChannel.ofUnitary_apply]
  apply CStarMatrix.ofMatrix.symm.injective
  simp [CStarMatrix.ofMatrix_symm_mul, Matrix.conjTranspose_mul, mul_assoc]

/-- Tensor product of unitary channels equals the channel of the Kronecker product unitary. -/
theorem QuantumChannel.ofUnitary_kronecker {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] {U₁ : Matrix n₁ n₁ ℂ} {U₂ : Matrix n₂ n₂ ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup n₁ ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup n₂ ℂ) :
    (QuantumChannel.ofUnitary U₁ hU₁).kronecker (QuantumChannel.ofUnitary U₂ hU₂) =
      QuantumChannel.ofUnitary (U₁ ⊗ₖ U₂) (Matrix.kronecker_mem_unitary hU₁ hU₂) := by
  refine QuantumChannel.ext fun X ↦ ?_
  have hact (A₁ : Matrix n₁ n₁ ℂ) (A₂ : Matrix n₂ n₂ ℂ) :
      ((QuantumChannel.ofUnitary U₁ hU₁).kronecker (QuantumChannel.ofUnitary U₂ hU₂))
          (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
        QuantumChannel.ofUnitary (U₁ ⊗ₖ U₂) (Matrix.kronecker_mem_unitary hU₁ hU₂)
          (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) := by
    rw [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.ofUnitary_apply,
      QuantumChannel.ofUnitary_apply, QuantumChannel.ofUnitary_apply]
    apply CStarMatrix.ofMatrix.symm.injective
    simp [CStarMatrix.ofMatrix_symm_mul, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp_rw [map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  have hstd : CStarMatrix.stdBasis p q =
      CStarMatrix.ofMatrix (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
  simpa [hstd] using hact (Matrix.single p.1 q.1 1) (Matrix.single p.2 q.2 1)

/-- Action of a unitary channel on a pure state `CStarMatrix.pureState ψ` gives
`CStarMatrix.pureState (U *ᵥ ψ)`. -/
theorem QuantumChannel.ofUnitary_pureState {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ : n → ℂ) :
    QuantumChannel.ofUnitary U hU (CStarMatrix.pureState ψ) = CStarMatrix.pureState (U *ᵥ ψ) := by
  ext i j
  simp only [QuantumChannel.ofUnitary_apply, CStarMatrix.pureState_apply,
    CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Left partial trace of a rank-one tensor-product state `pureState (fun p ↦ α p.1 * β p.2)`
scales `pureState β` by `∑ a, α a * star (α a)`. -/
theorem partialTraceLeftCP_pureState_prod {A S : Type*} [Fintype A] [Fintype S]
    (α : A → ℂ) (β : S → ℂ) :
    CStarMatrix.partialTraceLeftCP A S (CStarMatrix.pureState (fun p : A × S ↦ α p.1 * β p.2)) =
      (∑ a : A, α a * star (α a)) • CStarMatrix.pureState β := by
  ext s₁ s₂
  simp only [CStarMatrix.partialTraceLeftCP_apply, CStarMatrix.pureState_apply,
    CStarMatrix.smul_apply, smul_eq_mul, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private def prependUnitLinearMap (n : Type*) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Unit × n) (Unit × n) ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ X p.2 q.2)
  map_add' _ _ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

private lemma prependUnitLinearMap_nonneg_of {n : Type*} [Fintype n] (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)) (hM : 0 ≤ M) :
    0 ≤ M.map (prependUnitLinearMap n) := by
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff] at hM ⊢
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
  intro x
  let e : Fin k × (Unit × n) ≃ Fin k × n := (Equiv.refl (Fin k)).prodCongr (Equiv.punitProd n)
  let y : Fin k × n → ℂ := fun p ↦ x (e.symm p)
  have heq :
      (∑ p : Fin k × (Unit × n), ∑ q : Fin k × (Unit × n),
          star (x p) * (CStarMatrix.blockNonUnitalStarAlgEquiv (M.map (prependUnitLinearMap n)))
            p q * x q) =
        ∑ p : Fin k × n, ∑ q : Fin k × n,
          star (y p) * (CStarMatrix.blockNonUnitalStarAlgEquiv M) p q * y q := by
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rfl
  rw [heq]
  exact hM y

private def prependUnitChannel (n : Type*) [Fintype n] :
    QuantumChannel n (Unit × n) :=
  ⟨{ toLinearMap := prependUnitLinearMap n
     map_cstarMatrix_nonneg' := fun k M hM ↦ prependUnitLinearMap_nonneg_of k M hM },
   fun X ↦ by
     change CStarMatrix.trace (CStarMatrix.ofMatrix (Matrix.of fun (p q : Unit × n) ↦ X p.2 q.2)) =
       CStarMatrix.trace X
     simp [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type]⟩

/-- Quantum channel appending a fixed ancilla density matrix `σ : CStarMatrix a a ℂ` on the left:
`X ↦ σ ⊗ₖ X`. -/
def QuantumChannel.prependDensity {a n : Type*} [Fintype a] [Fintype n]
    (σ : CStarMatrix a a ℂ) (hσ : CStarMatrix.IsDensityMatrix σ) :
    QuantumChannel n (a × n) :=
  ((QuantumChannel.replace (n := Unit) σ hσ).kronecker (QuantumChannel.id n)).comp
    (prependUnitChannel n)

/-- Pointwise action of `QuantumChannel.prependDensity σ hσ`. -/
@[simp, grind =]
theorem QuantumChannel.prependDensity_apply {a n : Type*} [Fintype a] [Fintype n]
    (σ : CStarMatrix a a ℂ) (hσ : CStarMatrix.IsDensityMatrix σ) (X : CStarMatrix n n ℂ) :
    QuantumChannel.prependDensity σ hσ X =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm σ ⊗ₖ CStarMatrix.ofMatrix.symm X) := by
  classical
  have hmat : prependUnitChannel n X =
      CStarMatrix.ofMatrix ((1 : Matrix Unit Unit ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm X) := by
    ext ⟨_, i⟩ ⟨_, j⟩
    change X i j = (1 : Matrix Unit Unit ℂ) () () * X i j
    simp
  change ((QuantumChannel.replace (n := Unit) σ hσ).kronecker (QuantumChannel.id n))
      (prependUnitChannel n X) = _
  rw [hmat, QuantumChannel.kronecker_ofMatrix_kronecker]
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [Equiv.apply_symm_apply, QuantumChannel.replace_apply, QuantumChannel.id_apply,
    CStarMatrix.trace_ofMatrix, Matrix.trace_one, Fintype.card_unit, Nat.cast_one, one_smul]

private def reindexLinearMap {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun := CStarMatrix.reindexₐ ℂ ℂ e
  map_add' := map_add (CStarMatrix.reindexₐ ℂ ℂ e)
  map_smul' := map_smul (CStarMatrix.reindexₐ ℂ ℂ e)

private lemma reindexLinearMap_nonneg_of {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)) (hM : 0 ≤ M) :
    0 ≤ M.map (reindexLinearMap e) := by
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff] at hM ⊢
  let e' : (Fin k × m) ≃ (Fin k × n) := Equiv.prodCongr (Equiv.refl (Fin k)) e
  have hflat : CStarMatrix.blockNonUnitalStarAlgEquiv (M.map (reindexLinearMap e)) =
      CStarMatrix.reindexₐ ℂ ℂ e' (CStarMatrix.blockNonUnitalStarAlgEquiv M) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    simp [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply, reindexLinearMap, e']
  rw [hflat]
  exact map_nonneg (CStarMatrix.reindexₐ ℂ ℂ e') hM

private def reindexChannel {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) :
    QuantumChannel m n :=
  ⟨{ toLinearMap := reindexLinearMap e
     map_cstarMatrix_nonneg' := fun k M hM ↦ reindexLinearMap_nonneg_of e k M hM },
   fun X ↦ by
     change CStarMatrix.trace (CStarMatrix.reindexₐ ℂ ℂ e X) = CStarMatrix.trace X
     simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
       CStarMatrix.ofMatrix_symm_apply, CStarMatrix.reindexₐ_apply_apply]
     exact Equiv.sum_comp e.symm (fun k ↦ X k k)⟩

/-- Reindex input and output Hilbert space bases of a `QuantumChannel` along equivalences. -/
def QuantumChannel.reindex {A₁ A₂ B₁ B₂ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (Φ : QuantumChannel A₁ B₁) : QuantumChannel A₂ B₂ :=
  (reindexChannel eB).comp (Φ.comp (reindexChannel eA.symm))

/-- Definitional unfolding of `QuantumChannel.reindex`. -/
theorem QuantumChannel.reindex_def {A₁ A₂ B₁ B₂ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (Φ : QuantumChannel A₁ B₁) :
    ⇑(Φ.reindex eA eB) =
      fun X ↦ CStarMatrix.reindexₐ ℂ ℂ eB (Φ (CStarMatrix.reindexₐ ℂ ℂ eA.symm X)) := by
  rfl

/-- Pointwise evaluation of `QuantumChannel.reindex`. -/
@[simp, grind =]
theorem QuantumChannel.reindex_apply {A₁ A₂ B₁ B₂ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (Φ : QuantumChannel A₁ B₁) (X : CStarMatrix A₂ A₂ ℂ) :
    Φ.reindex eA eB X = CStarMatrix.reindexₐ ℂ ℂ eB (Φ (CStarMatrix.reindexₐ ℂ ℂ eA.symm X)) := by
  unfold QuantumChannel.reindex
  rfl

/-- Reindexing by identity equivalences is the original channel. -/
@[simp]
theorem QuantumChannel.reindex_refl {A B : Type*} [Fintype A] [Fintype B]
    (Φ : QuantumChannel A B) : Φ.reindex (Equiv.refl A) (Equiv.refl B) = Φ := by
  refine QuantumChannel.ext fun X ↦ ?_
  have hrA : CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl A) X = X := by
    ext i j; simp
  have hrB : CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl B) (Φ X) = Φ X := by
    ext i j; simp
  rw [QuantumChannel.reindex_apply, Equiv.refl_symm, hrA, hrB]

/-- Rank-one Choi projector
$|U\rangle\!\rangle\langle\!\langle U| \in M_{a \times b}(\mathbb{C})$ built from the column
vectorization `Matrix.vec U`. -/
def choiVecProj {a b : Type*} (U : Matrix b a ℂ) : CStarMatrix (a × b) (a × b) ℂ :=
  CStarMatrix.pureState (Matrix.vec U)

/-- Definitional unfolding of `choiVecProj`. -/
theorem choiVecProj_def {a b : Type*} (U : Matrix b a ℂ) :
    choiVecProj U = CStarMatrix.pureState (Matrix.vec U) := by
  rfl

/-- Entrywise evaluation of `choiVecProj`. -/
@[simp, grind =]
theorem choiVecProj_apply {a b : Type*} (U : Matrix b a ℂ) (p q : a × b) :
    choiVecProj U p q = U p.2 p.1 * star (U q.2 q.1) := by
  rfl

/-- `choiVecProj U` is positive in `CStarMatrix (a × b) (a × b) ℂ`. -/
theorem choiVecProj_nonneg {a b : Type*} [Fintype a] [Fintype b] (U : Matrix b a ℂ) :
    0 ≤ choiVecProj U :=
  CStarMatrix.pureState_nonneg (Matrix.vec U)

/-- Flattened Choi matrix of `QuantumChannel.ofUnitary U hU` equals `choiVecProj U`. -/
theorem block_choiMatrix_ofUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix (QuantumChannel.ofUnitary U hU).toCP.toLinearMap) =
      choiVecProj U := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]
  change (QuantumChannel.ofUnitary U hU) (CStarMatrix.stdBasis a₁ a₂) b₁ b₂ = _
  rw [QuantumChannel.ofUnitary_apply, choiVecProj_apply]
  have h1 (k : n) :
      (CStarMatrix.ofMatrix U * CStarMatrix.stdBasis a₁ a₂) b₁ k =
        if k = a₂ then U b₁ a₁ else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single a₁]
    · simp [CStarMatrix.stdBasis_apply, eq_comm]
    · intro r _ hr
      simp [CStarMatrix.stdBasis_apply, Ne.symm hr]
    · intro ha; exact absurd (Finset.mem_univ a₁) ha
  rw [CStarMatrix.mul_apply]
  simp_rw [h1]
  rw [Finset.sum_eq_single a₂]
  · simp [CStarMatrix.conjTranspose_apply]
  · intro k _ hk; simp [hk]
  · intro ha; exact absurd (Finset.mem_univ a₂) ha

end UnitaryAndPrepend

/-! ### 2. Sequential quantum combs -/

section SequentialCombDef

/-- Wire input types for the $m + 1$ teeth of an $m$-slot sequential quantum comb:
tooth `0` takes main input `P`, and tooth `k.succ` takes the output `O k` of slot `k`. -/
@[expose] def combInWire (P : Type u) {m : ℕ} (O : Fin m → Type u) : Fin (m + 1) → Type u :=
  Fin.cases P O

/-- Wire output types for the $m + 1$ teeth of an $m$-slot sequential quantum comb:
tooth `k.castSucc` outputs the input `I k` of slot `k`, and tooth `Fin.last m` outputs `F`. -/
@[expose] def combOutWire {m : ℕ} (I : Fin m → Type u) (F : Type u) : Fin (m + 1) → Type u :=
  Fin.lastCases F I

@[simp] theorem combInWire_zero (P : Type u) {m : ℕ} (O : Fin m → Type u) :
    combInWire P O 0 = P := by
  rfl

@[simp] theorem combInWire_succ (P : Type u) {m : ℕ} (O : Fin m → Type u) (k : Fin m) :
    combInWire P O k.succ = O k := by
  rfl

@[simp] theorem combOutWire_last {m : ℕ} (I : Fin m → Type u) (F : Type u) :
    combOutWire I F (Fin.last m) = F :=
  Fin.lastCases_last

@[simp] theorem combOutWire_castSucc {m : ℕ} (I : Fin m → Type u) (F : Type u) (k : Fin m) :
    combOutWire I F k.castSucc = I k :=
  Fin.lastCases_castSucc k

/-- Canonical equivalence identifying `combOutWire I F j.castSucc` with `I j`. -/
@[expose] def combOutWireCastEquiv {m : ℕ} (I : Fin m → Type u) (F : Type u) (j : Fin m) :
    combOutWire I F j.castSucc ≃ I j :=
  Equiv.cast (combOutWire_castSucc I F j)

/-- Canonical equivalence identifying `combOutWire I F (Fin.last m)` with `F`. -/
@[expose] def combOutWireLastEquiv {m : ℕ} (I : Fin m → Type u) (F : Type u) :
    combOutWire I F (Fin.last m) ≃ F :=
  Equiv.cast (combOutWire_last I F)

/-- `Fintype` instance on `combInWire P O k`. -/
instance instFintypeCombInWire (P : Type u) {m : ℕ} (O : Fin m → Type u)
    [Fintype P] [∀ j, Fintype (O j)] (k : Fin (m + 1)) : Fintype (combInWire P O k) :=
  Fin.cases (inferInstance : Fintype P) (fun j ↦ (inferInstance : Fintype (O j))) k

/-- `Fintype` instance on `combOutWire I F k`. -/
instance instFintypeCombOutWire {m : ℕ} (I : Fin m → Type u) (F : Type u)
    [∀ j, Fintype (I j)] [Fintype F] (k : Fin (m + 1)) : Fintype (combOutWire I F k) :=
  Fin.lastCases (motive := fun k ↦ Fintype (combOutWire I F k))
    (Fintype.ofEquiv F (combOutWireLastEquiv I F).symm)
    (fun j ↦ Fintype.ofEquiv (I j) (combOutWireCastEquiv I F j).symm) k

/-- `DecidableEq` instance on `combInWire P O k`. -/
instance instDecidableEqCombInWire (P : Type u) {m : ℕ} (O : Fin m → Type u)
    [DecidableEq P] [∀ j, DecidableEq (O j)] (k : Fin (m + 1)) :
    DecidableEq (combInWire P O k) :=
  Fin.cases (inferInstance : DecidableEq P) (fun j ↦ (inferInstance : DecidableEq (O j))) k

/-- A sequential $m$-slot quantum comb with main input `P`, main output `F`, slot inputs
`I : Fin m → Type u`, slot outputs `O : Fin m → Type u`, auxiliary memory spaces
`Aux : Fin (m + 2) → Type v`, initial ancilla state `initAux`, and $m + 1$ teeth quantum channels
$\mathcal{V}_0, \dots, \mathcal{V}_m$. -/
structure SequentialComb (m : ℕ) (P F : Type u) (I O : Fin m → Type u)
    (Aux : Fin (m + 2) → Type v)
    [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)]
    [∀ k, Fintype (Aux k)] where
  /-- Initial density matrix prepared on the starting auxiliary system `Aux 0`. -/
  initAux : CStarMatrix (Aux 0) (Aux 0) ℂ
  /-- Proof that `initAux` is a valid density matrix. -/
  initAux_isDensity : CStarMatrix.IsDensityMatrix initAux
  /-- The $k$-th tooth channel from `(Aux k.castSucc × combInWire P O k)` to
  `(Aux k.succ × combOutWire I F k)`. -/
  tooth : (k : Fin (m + 1)) →
    QuantumChannel (Aux k.castSucc × combInWire P O k) (Aux k.succ × combOutWire I F k)

section CombEval

variable {m : ℕ} {P F : Type u} {I O : Fin m → Type u} {Aux : Fin (m + 2) → Type v}
  [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]

/-- Prefix chain channel of `c` after plugging the first `k` slots (`k ≤ m`), mapping
`(Aux 0 × P)` to `(Aux ⟨k + 1, ...⟩ × combOutWire I F ⟨k, ...⟩)`. -/
def SequentialComb.composeChainPrefix (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    ∀ k : ℕ, (hk : k ≤ m) →
      QuantumChannel (Aux 0 × P)
        (Aux ⟨k + 1, by omega⟩ × combOutWire I F ⟨k, by omega⟩)
  | 0, _ => c.tooth 0
  | k + 1, hk =>
      let prev := c.composeChainPrefix slots k (Nat.le_of_succ_le hk)
      let j : Fin m := ⟨k, hk⟩
      let slotStep : QuantumChannel
          (Aux j.succ.castSucc × combOutWire I F j.castSucc)
          (Aux j.succ.castSucc × combInWire P O j.succ) :=
        (QuantumChannel.id (Aux j.succ.castSucc)).kronecker
          ((slots j).reindex (combOutWireCastEquiv I F j).symm (Equiv.refl (O j)))
      (c.tooth j.succ).comp (slotStep.comp prev)

/-- Full sequential chain channel of `c` with slot channels `slots`, mapping `(Aux 0 × P)` to
`(Aux (Fin.last (m + 1)) × F)`. -/
def SequentialComb.composeChain (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    QuantumChannel (Aux 0 × P) (Aux (Fin.last (m + 1)) × F) :=
  (c.composeChainPrefix slots m le_rfl).reindex (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl (Aux (Fin.last (m + 1)))) (combOutWireLastEquiv I F))

/-- Base case `k = 0` for `SequentialComb.composeChainPrefix`. -/
theorem SequentialComb.composeChainPrefix_zero_eq (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    c.composeChainPrefix slots 0 (Nat.zero_le m) = c.tooth 0 := by
  rfl

/-- Step recurrence for `SequentialComb.composeChainPrefix`. -/
theorem SequentialComb.composeChainPrefix_succ (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) (k : ℕ) (hk : k + 1 ≤ m) :
    c.composeChainPrefix slots (k + 1) hk =
      (c.tooth ⟨k + 1, by omega⟩).comp
        (((QuantumChannel.id (Aux ⟨k + 1, by omega⟩)).kronecker
            ((slots ⟨k, hk⟩).reindex (combOutWireCastEquiv I F ⟨k, hk⟩).symm
              (Equiv.refl (O ⟨k, hk⟩)))).comp
          (c.composeChainPrefix slots k (Nat.le_of_succ_le hk))) := by
  rfl

/-- Pointwise evaluation of `SequentialComb.composeChain`. -/
theorem SequentialComb.composeChain_apply (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j))
    (X : CStarMatrix (Aux 0 × P) (Aux 0 × P) ℂ) :
    c.composeChain slots X =
      CStarMatrix.reindexₐ ℂ ℂ
        (Equiv.prodCongr (Equiv.refl (Aux (Fin.last (m + 1)))) (combOutWireLastEquiv I F))
        (c.composeChainPrefix slots m le_rfl X) := by
  unfold SequentialComb.composeChain
  rw [QuantumChannel.reindex_apply, Equiv.refl_symm]
  have hrefl : CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl (Aux 0 × P)) X = X := by
    ext u v; rfl
  rw [hrefl]

/-- Deterministic quantum channel `P → F` realized by sequential comb `c` plugged with `slots`
(initializing `Aux 0` in `c.initAux` and tracing out `Aux (Fin.last (m + 1))`). -/
def SequentialComb.eval (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) : QuantumChannel P F :=
  ((QuantumChannel.partialTraceLeft (Aux (Fin.last (m + 1))) F).comp
    (c.composeChain slots)).comp (QuantumChannel.prependDensity c.initAux c.initAux_isDensity)

/-- Definitional expansion of `SequentialComb.eval`. -/
theorem SequentialComb.eval_def (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    c.eval slots =
      ((QuantumChannel.partialTraceLeft (Aux (Fin.last (m + 1))) F).comp
        (c.composeChain slots)).comp
          (QuantumChannel.prependDensity c.initAux c.initAux_isDensity) := by
  rfl

/-- Pointwise evaluation of `SequentialComb.eval`. -/
@[simp, grind =]
theorem SequentialComb.eval_apply (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) (X : CStarMatrix P P ℂ) :
    c.eval slots X =
      CStarMatrix.partialTraceLeftCP (Aux (Fin.last (m + 1))) F
        (c.composeChain slots
          (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ
            CStarMatrix.ofMatrix.symm X))) := by
  simp [SequentialComb.eval_def]

/-- Post-selected action of sequential comb `c` with effect matrix `E` on the output ancilla
`Aux (Fin.last (m + 1))`: `X ↦ Tr_{Aux}[(E ⊗ I_F) · composeChain(c, slots)(initAux ⊗ X)]`. -/
def SequentialComb.evalWithEffect (c : SequentialComb m P F I O Aux) [DecidableEq F]
    (E : CStarMatrix (Aux (Fin.last (m + 1))) (Aux (Fin.last (m + 1))) ℂ)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    CStarMatrix P P ℂ →ₗ[ℂ] CStarMatrix F F ℂ where
  toFun X := CStarMatrix.partialTraceLeftLinearMap (Aux (Fin.last (m + 1))) F
    (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm E ⊗ₖ (1 : Matrix F F ℂ)) *
      c.composeChain slots
        (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ
          CStarMatrix.ofMatrix.symm X)))
  map_add' X Y := by
    have hadd : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ
        CStarMatrix.ofMatrix.symm (X + Y)) =
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ
          CStarMatrix.ofMatrix.symm X) +
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ
          CStarMatrix.ofMatrix.symm Y) := by
      ext ⟨a, p⟩ ⟨b, q⟩
      simp [mul_add]
    rw [hadd, map_add, mul_add, map_add]
  map_smul' r X := by
    have hsmul : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ
        CStarMatrix.ofMatrix.symm (r • X)) =
        r • CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ
          CStarMatrix.ofMatrix.symm X) := by
      ext ⟨a, p⟩ ⟨b, q⟩
      simp only [CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
        CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply, smul_eq_mul]
      ring
    rw [hsmul, map_smul, mul_smul_comm, map_smul]
    rfl

/-- `SequentialComb.evalWithEffect` with `E = 1` reduces to `SequentialComb.eval`. -/
@[simp]
theorem SequentialComb.evalWithEffect_one (c : SequentialComb m P F I O Aux)
    [DecidableEq (Aux (Fin.last (m + 1)))] [DecidableEq F]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) (X : CStarMatrix P P ℂ) :
    c.evalWithEffect 1 slots X = c.eval slots X := by
  change CStarMatrix.partialTraceLeftLinearMap (Aux (Fin.last (m + 1))) F
      (CStarMatrix.ofMatrix ((1 : Matrix (Aux (Fin.last (m + 1))) (Aux (Fin.last (m + 1))) ℂ) ⊗ₖ
        (1 : Matrix F F ℂ)) * _) = _
  rw [Matrix.one_kronecker_one]
  change CStarMatrix.partialTraceLeftLinearMap (Aux (Fin.last (m + 1))) F (1 * _) = _
  rw [one_mul]
  exact (c.eval_apply slots X).symm

end CombEval

end SequentialCombDef

/-! ### 3. Unitary sequential comb chains and concrete realizations -/

section UnitaryComb

private lemma combInWire_const_eq (S : Type u) (m : ℕ) (k : Fin (m + 1)) :
    combInWire S (fun _ ↦ S) k = S :=
  Fin.cases rfl (fun _ ↦ rfl) k

private lemma combOutWire_const_eq (S : Type u) (m : ℕ) (k : Fin (m + 1)) :
    combOutWire (fun _ ↦ S) S k = S :=
  Fin.lastCases (motive := fun k ↦ combOutWire (fun _ ↦ S) S k = S)
    (combOutWire_last _ _) (fun j ↦ combOutWire_castSucc _ _ j) k

private def combInWireConstEquiv (S : Type u) (m : ℕ) (k : Fin (m + 1)) :
    combInWire S (fun _ ↦ S) k ≃ S :=
  Equiv.cast (combInWire_const_eq S m k)

private def combOutWireConstEquiv (S : Type u) (m : ℕ) (k : Fin (m + 1)) :
    combOutWire (fun _ ↦ S) S k ≃ S :=
  Equiv.cast (combOutWire_const_eq S m k)

/-- Prefix unitary matrix of a uniform-wire sequential comb with teeth `V k` and slot
unitaries `U j` on `(A × S)`. -/
def unitaryChainOpPrefix {m : ℕ} {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ) :
    ∀ k : ℕ, k ≤ m → Matrix (A × S) (A × S) ℂ
  | 0, _ => V 0
  | k + 1, hk =>
      V ⟨k + 1, by omega⟩ *
        (((1 : Matrix A A ℂ) ⊗ₖ U ⟨k, hk⟩) * unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk))

/-- Full unitary matrix `unitaryChainOp V U` of a uniform-wire unitary sequential comb with teeth
`V` and slot unitaries `U`. -/
def unitaryChainOp {m : ℕ} {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ) : Matrix (A × S) (A × S) ℂ :=
  unitaryChainOpPrefix V U m le_rfl

/-- Definitional unfolding of `unitaryChainOp`. -/
theorem unitaryChainOp_def {m : ℕ} {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ) :
    unitaryChainOp V U = unitaryChainOpPrefix V U m le_rfl := by
  rfl

/-- Unitary matrix product step recurrence. -/
theorem unitaryChainOpPrefix_succ {m : ℕ} {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ) (k : ℕ) (hk : k + 1 ≤ m) :
    unitaryChainOpPrefix V U (k + 1) hk =
      V ⟨k + 1, by omega⟩ *
        (((1 : Matrix A A ℂ) ⊗ₖ U ⟨k, hk⟩) *
          unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk)) := by
  rfl

/-- Unitary matrix product at the `0`-th tooth. -/
theorem unitaryChainOpPrefix_zero {m : ℕ} {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ) :
    unitaryChainOpPrefix V U 0 (Nat.zero_le m) = V 0 := by
  rfl

/-- For uniform wire types `A` and `S`, `unitaryChainOp V U` is unitary whenever all teeth `V k`
and slots `U j` are unitary. -/
theorem unitaryChainOp_mem_unitaryGroup {m : ℕ} {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup S ℂ) :
    unitaryChainOp V U ∈ Matrix.unitaryGroup (A × S) ℂ := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m),
      unitaryChainOpPrefix V U k hk ∈ Matrix.unitaryGroup (A × S) ℂ := by
    intro k
    induction k with
    | zero =>
        intro _
        exact hV 0
    | succ k ih =>
        intro hk
        rw [unitaryChainOpPrefix_succ]
        refine Submonoid.mul_mem _ (hV ⟨k + 1, by omega⟩) (Submonoid.mul_mem _ ?_ (ih _))
        exact kronecker_one_left_mem_unitary (hU ⟨k, hk⟩)
  exact hprefix m le_rfl

/-- Canonical `SequentialComb` built from uniform unitary teeth `V : Fin (m + 1) → U(A × S)`
and initial ancilla density matrix `initAux`. -/
def SequentialComb.ofUnitaryTeeth {m : ℕ} {A : Type v} {S : Type u} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (initAux : CStarMatrix A A ℂ) (hinit : CStarMatrix.IsDensityMatrix initAux)
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × S) ℂ) :
    SequentialComb m S S (fun _ ↦ S) (fun _ ↦ S) (fun _ ↦ A) where
  initAux := initAux
  initAux_isDensity := hinit
  tooth k :=
    (QuantumChannel.ofUnitary (V k) (hV k)).reindex
      (Equiv.prodCongr (Equiv.refl A) (combInWireConstEquiv S m k)).symm
      (Equiv.prodCongr (Equiv.refl A) (combOutWireConstEquiv S m k)).symm

private lemma composeChain_ofUnitaryTeeth {m : ℕ} {A : Type v} {S : Type u} [Fintype A]
    [Fintype S] [DecidableEq A] [DecidableEq S]
    (initAux : CStarMatrix A A ℂ) (hinit : CStarMatrix.IsDensityMatrix initAux)
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup S ℂ)
    (Y : CStarMatrix (A × S) (A × S) ℂ) :
    (SequentialComb.ofUnitaryTeeth initAux hinit V hV).composeChain
        (fun j ↦ QuantumChannel.ofUnitary (U j) (hU j)) Y =
      CStarMatrix.ofMatrix (unitaryChainOp V U * CStarMatrix.ofMatrix.symm Y *
        (unitaryChainOp V U)ᴴ) := by
  let c := SequentialComb.ofUnitaryTeeth initAux hinit V hV
  let slots : Fin m → QuantumChannel S S := fun j ↦ QuantumChannel.ofUnitary (U j) (hU j)
  let eIn (k : Fin (m + 1)) : (A × combInWire S (fun _ ↦ S) k) ≃ (A × S) :=
    Equiv.prodCongr (Equiv.refl A) (combInWireConstEquiv S m k)
  let eOut (k : Fin (m + 1)) : (A × combOutWire (fun _ ↦ S) S k) ≃ (A × S) :=
    Equiv.prodCongr (Equiv.refl A) (combOutWireConstEquiv S m k)
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m) (Z : CStarMatrix (A × S) (A × S) ℂ),
      c.composeChainPrefix slots k hk Z =
        CStarMatrix.reindexₐ ℂ ℂ (eOut ⟨k, by omega⟩).symm
          (CStarMatrix.ofMatrix (unitaryChainOpPrefix V U k hk * CStarMatrix.ofMatrix.symm Z *
            (unitaryChainOpPrefix V U k hk)ᴴ)) := by
    intro k
    induction k with
    | zero =>
        intro hk Z
        rw [SequentialComb.composeChainPrefix_zero_eq, unitaryChainOpPrefix_zero]
        change CStarMatrix.reindexₐ ℂ ℂ (eOut 0).symm
            ((QuantumChannel.ofUnitary (V 0) (hV 0))
              (CStarMatrix.reindexₐ ℂ ℂ (eIn 0) Z)) = _
        have hZ : CStarMatrix.reindexₐ ℂ ℂ (eIn 0) Z = Z := by
          ext ⟨a, s⟩ ⟨b, t⟩; rfl
        rw [hZ, QuantumChannel.ofUnitary_apply]
        rfl
    | succ k ih =>
        intro hk Z
        rw [SequentialComb.composeChainPrefix_succ, unitaryChainOpPrefix_succ]
        let j : Fin m := ⟨k, hk⟩
        have hstep1 := ih (Nat.le_of_succ_le hk) Z
        change (c.tooth j.succ)
            (((QuantumChannel.id A).kronecker
                ((slots j).reindex (combOutWireCastEquiv (fun _ ↦ S) S j).symm (Equiv.refl S)))
              (c.composeChainPrefix slots k (Nat.le_of_succ_le hk) Z)) = _
        rw [hstep1]
        have hkr :
            ((QuantumChannel.id A).kronecker
                ((slots j).reindex (combOutWireCastEquiv (fun _ ↦ S) S j).symm (Equiv.refl S))) =
              ((QuantumChannel.ofUnitary ((1 : Matrix A A ℂ) ⊗ₖ U j)
                  (kronecker_one_left_mem_unitary (hU j))).reindex
                (eOut j.castSucc).symm (Equiv.refl (A × S))) := by
          refine QuantumChannel.ext fun W ↦ ?_
          rw [QuantumChannel.reindex_apply, Equiv.symm_symm,
            ← QuantumChannel.ofUnitary_kronecker (Submonoid.one_mem _) (hU j),
            QuantumChannel.ofUnitary_one]
          have hz : ∀ (A₁ : Matrix A A ℂ)
              (A₂ : Matrix (combOutWire (fun _ ↦ S) S j.castSucc)
                (combOutWire (fun _ ↦ S) S j.castSucc) ℂ),
              ((QuantumChannel.id A).kronecker
                ((slots j).reindex (combOutWireCastEquiv (fun _ ↦ S) S j).symm (Equiv.refl S)))
                (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
              ((QuantumChannel.id A).kronecker (slots j))
                (CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc)
                  (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂))) := by
            intro A₁ A₂
            rw [QuantumChannel.kronecker_ofMatrix_kronecker]
            have hre : CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc)
                (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
                CStarMatrix.ofMatrix (A₁ ⊗ₖ CStarMatrix.ofMatrix.symm
                  (CStarMatrix.reindexₐ ℂ ℂ (combOutWireConstEquiv S m j.castSucc)
                    (CStarMatrix.ofMatrix A₂))) := by
              ext ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
              rfl
            rw [hre, QuantumChannel.kronecker_ofMatrix_kronecker]
            apply congrArg CStarMatrix.ofMatrix
            apply congrArg (fun M ↦ A₁ ⊗ₖ M)
            simp only [QuantumChannel.reindex_apply, Equiv.symm_symm]
            have hr1 : CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl S)
                (slots j (CStarMatrix.reindexₐ ℂ ℂ (combOutWireCastEquiv (fun _ ↦ S) S j)
                  (CStarMatrix.ofMatrix A₂))) =
                slots j (CStarMatrix.reindexₐ ℂ ℂ (combOutWireCastEquiv (fun _ ↦ S) S j)
                  (CStarMatrix.ofMatrix A₂)) := by
              ext s₁ s₂; simp
            rw [hr1]
            congr 2
          classical
          rw [CStarMatrix.matrix_eq_sum_stdBasis W]
          simp_rw [map_sum, map_smul]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          congr 1
          have hstd : CStarMatrix.stdBasis p q =
              CStarMatrix.ofMatrix
                (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
            rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
          rw [hstd, hz]
          have hrr : CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl (A × S))
              (((QuantumChannel.id A).kronecker (slots j))
                (CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc)
                  (CStarMatrix.ofMatrix
                    (Matrix.single p.1 q.1 1 ⊗ₖ Matrix.single p.2 q.2 1)))) =
              ((QuantumChannel.id A).kronecker (slots j))
                (CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc)
                  (CStarMatrix.ofMatrix
                    (Matrix.single p.1 q.1 1 ⊗ₖ Matrix.single p.2 q.2 1))) := by
            ext a b; simp
          exact hrr.symm
        have hslot :
            ((QuantumChannel.id A).kronecker
                ((slots j).reindex (combOutWireCastEquiv (fun _ ↦ S) S j).symm (Equiv.refl S)))
              (CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc).symm
                (CStarMatrix.ofMatrix (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk) *
                  CStarMatrix.ofMatrix.symm Z *
                  (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk))ᴴ))) =
              CStarMatrix.ofMatrix (((1 : Matrix A A ℂ) ⊗ₖ U j) *
                (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk) *
                  CStarMatrix.ofMatrix.symm Z *
                  (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk))ᴴ) *
                ((1 : Matrix A A ℂ) ⊗ₖ U j)ᴴ) := by
          rw [hkr, QuantumChannel.reindex_apply, Equiv.symm_symm]
          have h1 : CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc)
              (CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc).symm
                (CStarMatrix.ofMatrix (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk) *
                  CStarMatrix.ofMatrix.symm Z *
                  (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk))ᴴ))) =
              CStarMatrix.ofMatrix (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk) *
                CStarMatrix.ofMatrix.symm Z *
                (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk))ᴴ) := by
            rw [CStarMatrix.reindexₐ_symm, StarAlgEquiv.apply_symm_apply]
          have h2 : ∀ M : CStarMatrix (A × S) (A × S) ℂ,
              CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl (A × S)) M = M := by
            intro M; ext p q; simp
          rw [h1, h2, QuantumChannel.ofUnitary_apply]
          apply congrArg CStarMatrix.ofMatrix
          simp [CStarMatrix.ofMatrix_symm_mul]
        have htoothj : ∀ W : CStarMatrix (A × S) (A × S) ℂ,
            (c.tooth j.succ) W =
              CStarMatrix.reindexₐ ℂ ℂ (eOut j.succ).symm
                (CStarMatrix.ofMatrix
                  (V j.succ * CStarMatrix.ofMatrix.symm W * (V j.succ)ᴴ)) := by
          intro W
          change CStarMatrix.reindexₐ ℂ ℂ (eOut j.succ).symm
              ((QuantumChannel.ofUnitary (V j.succ) (hV j.succ))
                (CStarMatrix.reindexₐ ℂ ℂ (eIn j.succ) W)) = _
          have hW : CStarMatrix.reindexₐ ℂ ℂ (eIn j.succ) W = W := by
            ext ⟨a, s⟩ ⟨b, t⟩; rfl
          rw [hW, QuantumChannel.ofUnitary_apply]
          rfl
        have hstep1' :
            (c.tooth j.succ)
              (((QuantumChannel.id A).kronecker
                  ((slots j).reindex (combOutWireCastEquiv (fun _ ↦ S) S j).symm (Equiv.refl S)))
                (CStarMatrix.reindexₐ ℂ ℂ (eOut j.castSucc).symm
                  (CStarMatrix.ofMatrix (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk) *
                    CStarMatrix.ofMatrix.symm Z *
                    (unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk))ᴴ)))) =
              CStarMatrix.reindexₐ ℂ ℂ (eOut ⟨k + 1, by omega⟩).symm
                (CStarMatrix.ofMatrix
                  (V ⟨k + 1, by omega⟩ *
                      (((1 : Matrix A A ℂ) ⊗ₖ U ⟨k, hk⟩) *
                        unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk)) *
                    CStarMatrix.ofMatrix.symm Z *
                    (V ⟨k + 1, by omega⟩ *
                      (((1 : Matrix A A ℂ) ⊗ₖ U ⟨k, hk⟩) *
                        unitaryChainOpPrefix V U k (Nat.le_of_succ_le hk)))ᴴ)) := by
          rw [hslot, htoothj]
          congr 1
          apply congrArg CStarMatrix.ofMatrix
          simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul, mul_assoc]
          rfl
        exact hstep1'
  rw [SequentialComb.composeChain, QuantumChannel.reindex_apply, Equiv.refl_symm]
  have hreflY : CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl (A × S)) Y = Y := by
    ext p q; simp
  rw [hreflY, hprefix m le_rfl Y]
  have hcast : ∀ s : S, combOutWireConstEquiv S m ⟨m, Nat.lt_succ_self m⟩
      ((combOutWireLastEquiv (fun _ ↦ S) S).symm s) = s := fun s ↦ by
    change Equiv.cast _ (Equiv.cast _ s) = s
    simp
  ext ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
  rw [CStarMatrix.reindexₐ_apply_apply, CStarMatrix.reindexₐ_apply_apply]
  simp only [Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, eOut, hcast]
  rfl

/-- Post-selected action of `SequentialComb.ofUnitaryTeeth` on unitary slot channels. -/
theorem SequentialComb.evalWithEffect_ofUnitaryTeeth {m : ℕ} {A : Type v} {S : Type u}
    [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]
    (initAux : CStarMatrix A A ℂ) (hinit : CStarMatrix.IsDensityMatrix initAux)
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × S) ℂ)
    (E : CStarMatrix A A ℂ)
    (U : Fin m → Matrix S S ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup S ℂ)
    (X : CStarMatrix S S ℂ) :
    (SequentialComb.ofUnitaryTeeth initAux hinit V hV).evalWithEffect E
        (fun j ↦ QuantumChannel.ofUnitary (U j) (hU j)) X =
      CStarMatrix.partialTraceLeftLinearMap A S
        (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm E ⊗ₖ (1 : Matrix S S ℂ)) *
          CStarMatrix.ofMatrix (unitaryChainOp V U *
            (CStarMatrix.ofMatrix.symm initAux ⊗ₖ CStarMatrix.ofMatrix.symm X) *
            (unitaryChainOp V U)ᴴ)) := by
  change CStarMatrix.partialTraceLeftLinearMap A S
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm E ⊗ₖ (1 : Matrix S S ℂ)) *
        (SequentialComb.ofUnitaryTeeth initAux hinit V hV).composeChain
          (fun j ↦ QuantumChannel.ofUnitary (U j) (hU j))
          (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm initAux ⊗ₖ
            CStarMatrix.ofMatrix.symm X))) = _
  rw [composeChain_ofUnitaryTeeth]
  rfl

/-- Evaluating `SequentialComb.ofUnitaryTeeth` on unitary slot channels `ofUnitary (U j) (hU j)`
equals conjugation by `unitaryChainOp V U` followed by partial trace over `A`. -/
theorem SequentialComb.eval_ofUnitaryTeeth {m : ℕ} {A : Type v} {S : Type u} [Fintype A]
    [Fintype S] [DecidableEq A] [DecidableEq S]
    (initAux : CStarMatrix A A ℂ) (hinit : CStarMatrix.IsDensityMatrix initAux)
    (V : Fin (m + 1) → Matrix (A × S) (A × S) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × S) ℂ)
    (U : Fin m → Matrix S S ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup S ℂ)
    (X : CStarMatrix S S ℂ) :
    (SequentialComb.ofUnitaryTeeth initAux hinit V hV).eval
        (fun j ↦ QuantumChannel.ofUnitary (U j) (hU j)) X =
      CStarMatrix.partialTraceLeftCP A S
        (CStarMatrix.ofMatrix (unitaryChainOp V U *
          (CStarMatrix.ofMatrix.symm initAux ⊗ₖ CStarMatrix.ofMatrix.symm X) *
          (unitaryChainOp V U)ᴴ)) := by
  rw [← SequentialComb.evalWithEffect_one]
  rw [SequentialComb.evalWithEffect_ofUnitaryTeeth]
  have h1 : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (1 : CStarMatrix A A ℂ) ⊗ₖ
      (1 : Matrix S S ℂ)) = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    exact Matrix.one_kronecker_one
  change CStarMatrix.partialTraceLeftLinearMap A S (CStarMatrix.ofMatrix _ * _) = _
  rw [h1, one_mul]
  rfl

/-- Canonical `0`-slot identity sequential comb realizing `QuantumChannel.id S`. -/
def SequentialComb.idComb (S : Type u) [Fintype S] [DecidableEq S] :
    SequentialComb 0 S S (fun _ ↦ S) (fun _ ↦ S) (fun _ ↦ Unit) :=
  SequentialComb.ofUnitaryTeeth
    (CStarMatrix.stdBasis () ()) (CStarMatrix.isDensityMatrix_pure_stdBasis ())
    (fun _ ↦ 1) (fun _ ↦ Submonoid.one_mem _)

/-- `SequentialComb.idComb S` evaluates to `QuantumChannel.id S`. -/
@[simp]
theorem SequentialComb.idComb_eval (S : Type u) [Fintype S] [DecidableEq S]
    (slots : ∀ _ : Fin 0, QuantumChannel S S) :
    (SequentialComb.idComb S).eval slots = QuantumChannel.id S := by
  refine QuantumChannel.ext fun X ↦ ?_
  have hslots : slots = fun j ↦ QuantumChannel.ofUnitary (1 : Matrix S S ℂ) (Submonoid.one_mem _) :=
    funext fun j ↦ Fin.elim0 j
  rw [hslots]
  unfold SequentialComb.idComb
  rw [SequentialComb.eval_ofUnitaryTeeth]
  have hu : unitaryChainOp (m := 0) (A := Unit) (S := S) (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
    rfl
  rw [hu, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    CStarMatrix.partialTraceLeftCP_ofMatrix_kronecker]
  simp [CStarMatrix.stdBasis_def, Matrix.trace]

/-- Non-vacuity witness on `Fin 2`: a `1`-slot unitary qubit comb that cancels an arbitrary
unknown slot unitary `U` when paired with `Uᴴ` as its second tooth. -/
theorem exists_sequentialComb_fin_two_unitary_witness
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (c : SequentialComb 1 (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Unit)),
      c.eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
        QuantumChannel.id (Fin 2) := by
  let V : Fin 2 → Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ :=
    Fin.cases 1 (fun _ ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ Uᴴ)
  have hUdag : Uᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        ← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hU)
  have hV : ∀ k, V k ∈ Matrix.unitaryGroup (Unit × Fin 2) ℂ := by
    intro k
    fin_cases k
    · exact Submonoid.one_mem _
    · exact kronecker_one_left_mem_unitary hUdag
  refine ⟨SequentialComb.ofUnitaryTeeth
    (CStarMatrix.stdBasis () ()) (CStarMatrix.isDensityMatrix_pure_stdBasis ()) V hV, ?_⟩
  refine QuantumChannel.ext fun X ↦ ?_
  rw [SequentialComb.eval_ofUnitaryTeeth]
  have hchain : unitaryChainOp V (fun _ ↦ U) = 1 := by
    change ((1 : Matrix Unit Unit ℂ) ⊗ₖ Uᴴ) * (((1 : Matrix Unit Unit ℂ) ⊗ₖ U) * 1) = 1
    rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_kronecker_one]
  rw [hchain, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    CStarMatrix.partialTraceLeftCP_ofMatrix_kronecker]
  simp [CStarMatrix.stdBasis_def, Matrix.trace]

end UnitaryComb

end QuantumInformation

end

end
