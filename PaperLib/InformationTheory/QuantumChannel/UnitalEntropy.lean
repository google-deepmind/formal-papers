module

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Unital Quantum Channels, Entropy Monotonicity, and Block-Uniform Dephasing

Theory of unital quantum channels, entropy non-decrease under unital positive trace-preserving
maps, complete orthogonal projection families and their block-uniform dephasing (pinching)
channels, and continuity and local Lipschitz regularity of von Neumann entropy:

1. **Unital linear maps and quantum channels**: `QuantumInformation.IsUnital` and
   `QuantumInformation.QuantumChannel.IsUnital`, Heisenberg-dual and Kraus characterizations,
   equality of input and output dimensions for unital trace-preserving maps, and closure under
   identity, composition, and Kronecker tensor products.
2. **Von Neumann entropy monotonicity**: any positive, trace-preserving, unital linear map on
   `Matrix n n 𝕜` increases von Neumann entropy on positive semidefinite matrices and contracts
   Umegaki relative entropy with respect to `(Fintype.card n : ℝ)⁻¹ • 1`.
3. **Complete orthogonal projection families and block-uniform dephasing**:
   `Matrix.IsCompleteOrthProjFamily`, continuous functional calculus and explicit von Neumann
   entropy of block-scalar states, `Matrix.blockDephase`, `Matrix.blockDephaseLM`, and the unital
   quantum channel `QuantumInformation.QuantumChannel.blockDephase`.
4. **Continuity, positive-definite Lipschitz regularity, and sharpness**: continuity of
   `Matrix.vonNeumannEntropy` on Hermitian matrices, local Lipschitz bounds around the maximally
   mixed state `(Fintype.card n : ℝ)⁻¹ • 1`, and a `Fin 2` pure off-diagonal state whose entropy
   strictly increases under computational-basis dephasing.

## Main declarations

- `QuantumInformation.IsUnital`, `QuantumInformation.isUnital_iff_isTracePreserving_dual`,
  `QuantumInformation.isUnital_schrodingerKrausMap_iff`,
  `QuantumInformation.card_eq_of_isTracePreserving_of_isUnital`,
  `QuantumInformation.QuantumChannel.IsUnital`,
  `QuantumInformation.QuantumChannel.vonNeumannEntropy_le_of_isUnital`,
  `QuantumInformation.QuantumChannel.relativeEntropy_inv_card_le_of_isUnital`.
- `Matrix.vonNeumannEntropy_le_of_unital_tracePreserving`,
  `Matrix.relativeEntropy_inv_card_smul_one_le_of_unital_tracePreserving`.
- `Matrix.IsCompleteOrthProjFamily`, `Matrix.IsCompleteOrthProjFamily.cfc_sum_smul`,
  `Matrix.IsCompleteOrthProjFamily.vonNeumannEntropy_sum_div_re_trace_smul`,
  `Matrix.blockDephase`, `Matrix.blockDephaseLM`,
  `QuantumInformation.QuantumChannel.blockDephase`.
- `Matrix.continuousOn_vonNeumannEntropy_unital_entropy`,
  `Matrix.exists_lipschitz_vonNeumannEntropy_inv_card_smul_one`,
  `Matrix.exists_lipschitz_vonNeumannEntropy_inv_card_smul_one_frobenius`,
  `QuantumInformation.exists_lipschitz_vonNeumannEntropy_inv_card_smul_one`,
  `Matrix.exists_pure_offDiag_vonNeumannEntropy_blockDephase_pos_fin_two`.

## References

* Alessandro Foligno, Bruno Bertini, *Entanglement of Disjoint Intervals in Dual-Unitary
  Circuits: Exact Results*, arXiv:2408.16750 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder CStarAlgebra Matrix MatrixOrder

/-! ### Section 1: Unital Linear Maps and Unital Quantum Channels -/

namespace QuantumInformation

/-- A complex linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is *unital* if
`Φ 1 = 1`. -/
def IsUnital {n k : Type*} [DecidableEq n] [DecidableEq k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) : Prop := Φ 1 = 1

/-- Definitional unfolding of `QuantumInformation.IsUnital`. -/
theorem isUnital_def {n k : Type*} [DecidableEq n] [DecidableEq k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) : IsUnital Φ = (Φ 1 = 1) := by rfl

/-- Characterization of `QuantumInformation.IsUnital`. -/
@[simp, grind =] theorem isUnital_iff {n k : Type*} [DecidableEq n] [DecidableEq k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) : IsUnital Φ ↔ Φ 1 = 1 := by exact Iff.rfl

/-- The identity linear map on `CStarMatrix n n ℂ` is unital. -/
theorem isUnital_id (n : Type*) [DecidableEq n] :
    IsUnital (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) := by simp

/-- Composition of unital linear maps is unital. -/
theorem IsUnital.comp {n k m : Type*} [DecidableEq n] [DecidableEq k] [DecidableEq m]
    {Ψ : CStarMatrix k k ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ} (hΨ : IsUnital Ψ) (hΦ : IsUnital Φ) :
    IsUnital (Ψ.comp Φ) := by
  rw [isUnital_iff] at hΨ hΦ ⊢; simp [hΦ, hΨ]

/-- A completely positive map is unital if and only if its Heisenberg dual is trace-preserving. -/
theorem isUnital_iff_isTracePreserving_dual {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    IsUnital Φ.toLinearMap ↔ IsTracePreserving Φ.dual.toLinearMap := by
  rw [isTracePreserving_iff_dual_one, CompletelyPositiveMap.dual_dual, isUnital_iff]; rfl

/-- A Schrödinger-picture Kraus map `schrodingerKrausMap K` is unital if and only if
`∑ s, K s * (K s).conjTranspose = 1`. -/
theorem isUnital_schrodingerKrausMap_iff {ι n m : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (K : ι → CStarMatrix m n ℂ) :
    IsUnital (CStarMatrix.schrodingerKrausMap K).toLinearMap ↔
      ∑ s, K s * (K s).conjTranspose = 1 := by
  have hmul1 (s : ι) : K s * (1 : CStarMatrix n n ℂ) = K s := by
    ext i j; rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [isUnital_iff]; change CStarMatrix.schrodingerKrausMap K 1 = 1 ↔ _
  simp_rw [CStarMatrix.schrodingerKrausMap_apply, hmul1]

/-- Every trace-preserving unital linear map between finite matrix algebras preserves index
cardinality. -/
theorem card_eq_of_isTracePreserving_of_isUnital {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    (htr : IsTracePreserving Φ) (hun : IsUnital Φ) : Fintype.card n = Fintype.card k := by
  have h1 : CStarMatrix.trace (Φ 1) = CStarMatrix.trace (1 : CStarMatrix n n ℂ) := htr 1
  rw [(isUnital_iff Φ).mp hun, CStarMatrix.trace_one, CStarMatrix.trace_one] at h1
  exact Nat.cast_injective h1.symm

/-- A quantum channel `Φ : QuantumChannel n n` is *unital* (bistochastic) if `Φ 1 = 1`. -/
def QuantumChannel.IsUnital {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) : Prop := Φ 1 = 1

/-- Definitional unfolding of `QuantumInformation.QuantumChannel.IsUnital`. -/
theorem QuantumChannel.isUnital_def {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) : Φ.IsUnital = (Φ 1 = 1) := by rfl

/-- Characterization of `QuantumInformation.QuantumChannel.IsUnital`. -/
@[simp, grind =] theorem QuantumChannel.isUnital_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) : Φ.IsUnital ↔ Φ 1 = 1 := by exact Iff.rfl

/-- Equivalence between `QuantumInformation.IsUnital` on `Φ.toCP.toLinearMap` and
`QuantumChannel.IsUnital`. -/
theorem QuantumChannel.isUnital_toLinearMap_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) :
    QuantumInformation.IsUnital Φ.toCP.toLinearMap ↔ Φ.IsUnital := by
  rw [QuantumInformation.isUnital_iff, QuantumChannel.isUnital_iff]; rfl

/-- A unital quantum channel preserves the identity matrix. -/
theorem QuantumChannel.IsUnital.map_one {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : QuantumChannel n n} (hΦ : Φ.IsUnital) : Φ 1 = 1 := hΦ

/-- Every unital quantum channel fixes the maximally mixed state `(Fintype.card n : ℝ)⁻¹ • 1`. -/
theorem QuantumChannel.IsUnital.map_inv_card_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : QuantumChannel n n} (hΦ : Φ.IsUnital) :
    Φ ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)) =
      (Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ) := by
  have hsmul (r : ℝ) (X : CStarMatrix n n ℂ) : r • X = (r : ℂ) • X := rfl
  rw [hsmul, map_smul, hΦ.map_one, ← hsmul]

/-- The identity quantum channel is unital. -/
theorem QuantumChannel.isUnital_id (n : Type*) [Fintype n] [DecidableEq n] :
    (QuantumChannel.id n).IsUnital := by simp

/-- Composition of unital quantum channels is unital. -/
theorem QuantumChannel.IsUnital.comp {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ Φ : QuantumChannel n n} (hΨ : Ψ.IsUnital) (hΦ : Φ.IsUnital) : (Ψ.comp Φ).IsUnital := by
  rw [QuantumChannel.isUnital_iff] at hΨ hΦ ⊢; simp [hΦ, hΨ]

/-- Kronecker tensor product of unital quantum channels is unital. -/
theorem QuantumChannel.IsUnital.kronecker {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {Φ₁ : QuantumChannel n₁ n₁} {Φ₂ : QuantumChannel n₂ n₂}
    (hΦ₁ : Φ₁.IsUnital) (hΦ₂ : Φ₂.IsUnital) : (Φ₁.kronecker Φ₂).IsUnital := by
  rw [QuantumChannel.isUnital_iff] at hΦ₁ hΦ₂ ⊢
  have h1 : CStarMatrix.ofMatrix (1 : Matrix n₁ n₁ ℂ) = 1 := rfl
  have h2 : CStarMatrix.ofMatrix (1 : Matrix n₂ n₂ ℂ) = 1 := rfl
  have h12 : CStarMatrix.ofMatrix (1 : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) = 1 := rfl
  rw [← h12, ← Matrix.one_kronecker_one, QuantumChannel.kronecker_ofMatrix_kronecker,
    h1, h2, hΦ₁, hΦ₂, ← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.one_kronecker_one, h12]

/-- Characterization of unitality for a channel in Schrödinger Kraus form. -/
theorem QuantumChannel.isUnital_ofSchrodingerKraus_iff {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (K : ι → CStarMatrix n n ℂ) (hK : ∑ s, (K s).conjTranspose * K s = 1) :
    (QuantumChannel.ofSchrodingerKraus K hK).IsUnital ↔
      ∑ s, K s * (K s).conjTranspose = 1 := by
  simp [QuantumChannel.isUnital_iff]

end QuantumInformation

/-! ### Section 2: Entropy Monotonicity under Unital Positive Trace-Preserving Maps -/

namespace Matrix

section UnitalEntropyMonotonicity

private lemma diagonal_eq_sum_single {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    (d : n → R) : diagonal d = ∑ a : n, d a • single a a (1 : R) := by
  ext i j
  have happ (a : n) : (d a • single a a (1 : R)) i j = if a = i ∧ a = j then d a else 0 := by
    rw [Matrix.smul_apply (d a) (single a a (1 : R)) i j, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [Matrix.sum_apply i j Finset.univ (fun a ↦ d a • single a a (1 : R))]
  simp_rw [happ]
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [diagonal_apply_ne _ hij, Finset.sum_eq_zero]
    intro b _; by_cases hbi : b = i
    · subst hbi; simp [hij]
    · simp [hbi]

private lemma posSemidef_conjStarAlgAut {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : unitaryGroup n 𝕜) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    (Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U X).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  have hU : star (U : Matrix n n 𝕜) = (U : Matrix n n 𝕜)ᴴ := rfl
  rw [hU, show (U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)ᴴ =
      ((U : Matrix n n 𝕜)ᴴ)ᴴ * X * (U : Matrix n n 𝕜)ᴴ by simp]
  exact hX.conjTranspose_mul_mul_same _

private lemma trace_conjStarAlgAut {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : unitaryGroup n 𝕜) (X : Matrix n n 𝕜) :
    (Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U X).trace = X.trace := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self U, one_mul]

private lemma re_diag_nonneg_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜]
    {X : Matrix n n 𝕜} (hX : X.PosSemidef) (b : n) : 0 ≤ RCLike.re (X b b) :=
  (RCLike.nonneg_iff.mp hX.diag_nonneg).1

/-- **Monotonicity of von Neumann entropy under unital positive trace-preserving maps**:
if a `𝕜`-linear map `Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜` preserves positive semidefiniteness,
preserves trace, and satisfies `Φ 1 = 1`, then `ρ.vonNeumannEntropy ≤ (Φ ρ).vonNeumannEntropy`
for every positive semidefinite matrix `ρ`. -/
theorem vonNeumannEntropy_le_of_unital_tracePreserving {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (hpos : ∀ X : Matrix n n 𝕜, X.PosSemidef → (Φ X).PosSemidef)
    (htr : ∀ X : Matrix n n 𝕜, (Φ X).trace = X.trace) (hunital : Φ 1 = 1)
    {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    ρ.vonNeumannEntropy ≤ (Φ ρ).vonNeumannEntropy := by
  let hρH : ρ.IsHermitian := hρ.isHermitian
  let hσ : (Φ ρ).PosSemidef := hpos ρ hρ
  let hσH : (Φ ρ).IsHermitian := hσ.isHermitian
  let U : unitaryGroup n 𝕜 := hρH.eigenvectorUnitary
  let V : unitaryGroup n 𝕜 := hσH.eigenvectorUnitary
  let P : n → Matrix n n 𝕜 := fun a ↦ Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U (single a a 1)
  let B : n → Matrix n n 𝕜 := fun a ↦ Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) (star V) (Φ (P a))
  let M : n → n → ℝ := fun b a ↦ RCLike.re (B a b b)
  have hP_psd (a : n) : (P a).PosSemidef := by
    refine posSemidef_conjStarAlgAut U ?_
    have hsq : (single a a (1 : 𝕜))ᴴ * single a a (1 : 𝕜) = single a a 1 := by
      ext i j; simp [single_apply]
    rw [← hsq]; exact posSemidef_conjTranspose_mul_self _
  have hP_sum : ∑ a : n, P a = 1 := by
    dsimp only [P]; rw [← map_sum]
    have h1 : (∑ a : n, single a a (1 : 𝕜)) = 1 := by
      simpa using (diagonal_eq_sum_single (fun _ : n ↦ (1 : 𝕜))).symm
    rw [h1, map_one]
  have hρ_decomp : ρ = ∑ a : n, (hρH.eigenvalues a : 𝕜) • P a := by
    have hspec := hρH.spectral_theorem
    rw [diagonal_eq_sum_single, map_sum] at hspec
    refine hspec.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [Function.comp_apply, map_smul]
  have hM_nonneg (b a : n) : 0 ≤ M b a :=
    re_diag_nonneg_of_posSemidef (posSemidef_conjStarAlgAut (star V) (hpos (P a) (hP_psd a))) b
  have hM_row (b : n) : ∑ a : n, M b a = 1 := by
    have hB_sum : ∑ a : n, B a = 1 := by
      dsimp only [B]; rw [← map_sum, ← map_sum, hP_sum, hunital, map_one]
    have hbb : RCLike.re ((∑ a : n, B a) b b) = 1 := by rw [hB_sum]; simp
    rw [Matrix.sum_apply b b Finset.univ B, map_sum] at hbb
    exact hbb
  have hM_col (a : n) : ∑ b : n, M b a = 1 := by
    have htrB : (B a).trace = 1 := by
      rw [trace_conjStarAlgAut, htr (P a), trace_conjStarAlgAut]
      simp [Matrix.trace]
    simpa [M, Matrix.trace] using congrArg RCLike.re htrB
  have hq_eq (b : n) : hσH.eigenvalues b = ∑ a : n, M b a * hρH.eigenvalues a := by
    have hlhs : RCLike.re ((Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) (star V) (Φ ρ)) b b) =
        hσH.eigenvalues b := by
      rw [hσH.conjStarAlgAut_star_eigenvectorUnitary]; simp
    rw [← hlhs]
    conv_lhs => rw [hρ_decomp]
    rw [map_sum, map_sum,
      Matrix.sum_apply b b Finset.univ (fun a ↦
        (Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) (star V)) (Φ ((hρH.eigenvalues a : 𝕜) • P a))),
      map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, map_smul, Matrix.smul_apply (hρH.eigenvalues a : 𝕜) (B a) b b,
      smul_eq_mul, RCLike.mul_re]
    simp [M, mul_comm]
  rw [hρH.vonNeumannEntropy_eq_sum_negMulLog, hσH.vonNeumannEntropy_eq_sum_negMulLog]
  have hjensen (b : n) :
      ∑ a : n, M b a * Real.negMulLog (hρH.eigenvalues a) ≤
        Real.negMulLog (hσH.eigenvalues b) := by
    rw [hq_eq b]
    exact Real.concaveOn_negMulLog.le_map_sum (fun a _ ↦ hM_nonneg b a) (hM_row b)
      (fun a _ ↦ hρ.eigenvalues_nonneg a)
  calc ∑ a : n, Real.negMulLog (hρH.eigenvalues a)
      = ∑ a : n, (∑ b : n, M b a) * Real.negMulLog (hρH.eigenvalues a) := by simp [hM_col]
    _ = ∑ b : n, ∑ a : n, M b a * Real.negMulLog (hρH.eigenvalues a) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ ∑ b : n, Real.negMulLog (hσH.eigenvalues b) := Finset.sum_le_sum fun b _ ↦ hjensen b

/-- **Monotonicity of relative entropy to the maximally mixed state under unital positive
trace-preserving maps**:
`relativeEntropy (Φ ρ) ((card n)⁻¹ • 1) ≤ relativeEntropy ρ ((card n)⁻¹ • 1)`. -/
theorem relativeEntropy_inv_card_smul_one_le_of_unital_tracePreserving {𝕜 n : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (hpos : ∀ X : Matrix n n 𝕜, X.PosSemidef → (Φ X).PosSemidef)
    (htr : ∀ X : Matrix n n 𝕜, (Φ X).trace = X.trace) (hunital : Φ 1 = 1)
    {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    relativeEntropy (Φ ρ) ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) ≤
      relativeEntropy ρ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) := by
  by_cases hn : Nonempty n
  · have hc : (Fintype.card n : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hσ : (Φ ρ).PosSemidef := hpos ρ hρ
    have hent := vonNeumannEntropy_le_of_unital_tracePreserving Φ hpos htr hunital hρ
    rw [hσ.isHermitian.relativeEntropy_smul_one hc,
      hρ.isHermitian.relativeEntropy_smul_one hc, htr ρ, EReal.coe_le_coe_iff]
    linarith
  · rw [not_nonempty_iff] at hn; rw [Subsingleton.elim (Φ ρ) ρ]

end UnitalEntropyMonotonicity

end Matrix

namespace QuantumInformation

section ChannelEntropyMonotonicity

private def toMatrixLinearMap {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ :=
  CStarMatrix.ofMatrixₗ.symm.toLinearMap.comp
    (Φ.toCP.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap)

private lemma toMatrixLinearMap_apply {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (X : Matrix n n ℂ) :
    toMatrixLinearMap Φ X = CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) := rfl

private lemma toMatrixLinearMap_posSemidef {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    (toMatrixLinearMap Φ X).PosSemidef := by
  rw [toMatrixLinearMap_apply, ← CStarMatrix.nonneg_iff_posSemidef]
  exact Φ.map_nonneg (CStarMatrix.nonneg_iff_posSemidef.mpr (by simpa using hX))

private lemma toMatrixLinearMap_trace {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (X : Matrix n n ℂ) :
    (toMatrixLinearMap Φ X).trace = X.trace := by
  rw [toMatrixLinearMap_apply, ← CStarMatrix.trace_def, Φ.trace_map, CStarMatrix.trace_ofMatrix]

private lemma toMatrixLinearMap_one {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : QuantumChannel n n} (hΦ : Φ.IsUnital) : toMatrixLinearMap Φ 1 = 1 := by
  rw [toMatrixLinearMap_apply]; change CStarMatrix.ofMatrix.symm (Φ 1) = 1
  rw [(QuantumChannel.isUnital_iff Φ).mp hΦ]; rfl

/-- A unital quantum channel increases von Neumann entropy on every nonnegative operator
`0 ≤ ρ` in `CStarMatrix n n ℂ`. -/
theorem QuantumChannel.vonNeumannEntropy_le_of_isUnital_of_nonneg {n : Type*}
    [Fintype n] [DecidableEq n] {Φ : QuantumChannel n n} (hΦ : Φ.IsUnital)
    {ρ : CStarMatrix n n ℂ} (hρ : 0 ≤ ρ) :
    (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy ≤
      (CStarMatrix.ofMatrix.symm (Φ ρ)).vonNeumannEntropy := by
  simpa [toMatrixLinearMap_apply] using
    Matrix.vonNeumannEntropy_le_of_unital_tracePreserving (toMatrixLinearMap Φ)
      (toMatrixLinearMap_posSemidef Φ) (toMatrixLinearMap_trace Φ)
      (toMatrixLinearMap_one hΦ) (CStarMatrix.nonneg_iff_posSemidef.mp hρ)

/-- **Unital quantum channels do not decrease von Neumann entropy**: for any unital channel
`Φ : QuantumChannel n n` and density matrix `ρ : CStarMatrix n n ℂ`,
`(ofMatrix.symm ρ).vonNeumannEntropy ≤ (ofMatrix.symm (Φ ρ)).vonNeumannEntropy`. -/
theorem QuantumChannel.vonNeumannEntropy_le_of_isUnital {n : Type*}
    [Fintype n] [DecidableEq n] {Φ : QuantumChannel n n} (hΦ : Φ.IsUnital)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy ≤
      (CStarMatrix.ofMatrix.symm (Φ ρ)).vonNeumannEntropy :=
  QuantumChannel.vonNeumannEntropy_le_of_isUnital_of_nonneg hΦ hρ.nonneg

/-- Unital quantum channels contract Umegaki relative entropy with respect to the maximally mixed
state `(Fintype.card n : ℝ)⁻¹ • 1`. -/
theorem QuantumChannel.relativeEntropy_inv_card_le_of_isUnital {n : Type*}
    [Fintype n] [DecidableEq n] {Φ : QuantumChannel n n} (hΦ : Φ.IsUnital)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    Matrix.relativeEntropy (CStarMatrix.ofMatrix.symm (Φ ρ))
        ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) ≤
      Matrix.relativeEntropy (CStarMatrix.ofMatrix.symm ρ)
        ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) := by
  simpa [toMatrixLinearMap_apply] using
    Matrix.relativeEntropy_inv_card_smul_one_le_of_unital_tracePreserving (toMatrixLinearMap Φ)
      (toMatrixLinearMap_posSemidef Φ) (toMatrixLinearMap_trace Φ)
      (toMatrixLinearMap_one hΦ) (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg)

end ChannelEntropyMonotonicity

end QuantumInformation

/-! ### Section 3: Complete Orthogonal Projection Families and Block-Uniform Dephasing -/

namespace Matrix

section OrthProjFamily

private lemma eq_ofReal_re_of_star_eq {z : ℂ} (h : star z = z) : z = ((RCLike.re z : ℝ) : ℂ) := by
  have him : z.im = 0 := by
    have h2 := congrArg Complex.im h; simp at h2; linarith
  exact Complex.ext rfl him

/-- A finite family `P : α → Matrix n n ℂ` is a *complete orthogonal projection family*
(projective resolution of the identity) if each `P a` is Hermitian and idempotent, distinct
projections are mutually orthogonal, and `∑ a, P a = 1`. -/
structure IsCompleteOrthProjFamily {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (P : α → Matrix n n ℂ) : Prop where
  /-- Every projection `P a` is Hermitian. -/
  isHermitian : ∀ a, (P a).IsHermitian
  /-- Every projection `P a` is idempotent (`P a * P a = P a`). -/
  mul_self : ∀ a, P a * P a = P a
  /-- Distinct projections have zero product (`a ≠ b → P a * P b = 0`). -/
  mul_eq_zero_of_ne : ∀ {a b}, a ≠ b → P a * P b = 0
  /-- The projections resolve the identity (`∑ a, P a = 1`). -/
  sum_eq_one : ∑ a, P a = 1

/-- The rank-one coordinate projections `a ↦ Matrix.single a a 1` form a complete orthogonal
projection family on `Matrix n n ℂ`. -/
theorem isCompleteOrthProjFamily_single (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompleteOrthProjFamily (fun a : n ↦ single a a (1 : ℂ)) where
  isHermitian a := by
    ext i j
    simp only [conjTranspose_apply, single_apply, and_comm]
    split_ifs <;> simp
  mul_self a := by ext i j; simp [single_apply]
  mul_eq_zero_of_ne {a b} hab := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [single_apply]
    by_cases hka : a = k
    · subst hka; simp [Ne.symm hab]
    · simp [hka]
  sum_eq_one := by simpa using (diagonal_eq_sum_single (fun _ : n ↦ (1 : ℂ))).symm

section OrthProjAPI

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α] {P : α → Matrix n n ℂ}

/-- Every member of a complete orthogonal projection family is positive semidefinite. -/
theorem IsCompleteOrthProjFamily.posSemidef (hP : IsCompleteOrthProjFamily P) (a : α) :
    (P a).PosSemidef := by
  have hsq : (P a)ᴴ * P a = P a := by rw [(hP.isHermitian a).eq, hP.mul_self a]
  rw [← hsq]; exact posSemidef_conjTranspose_mul_self (P a)

/-- The trace of each orthogonal projection `P a` equals the complex cast of its real part. -/
theorem IsCompleteOrthProjFamily.trace_eq_ofReal_re (hP : IsCompleteOrthProjFamily P) (a : α) :
    (P a).trace = ((RCLike.re (P a).trace : ℝ) : ℂ) :=
  eq_ofReal_re_of_star_eq (by rw [← trace_conjTranspose, (hP.isHermitian a).eq])

/-- The real trace (rank) of each orthogonal projection `P a` is nonnegative. -/
theorem IsCompleteOrthProjFamily.re_trace_nonneg (hP : IsCompleteOrthProjFamily P) (a : α) :
    0 ≤ RCLike.re (P a).trace := by
  simpa [Matrix.trace] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    re_diag_nonneg_of_posSemidef (hP.posSemidef a) i

/-- The real trace of `P a` vanishes if and only if `P a = 0`. -/
theorem IsCompleteOrthProjFamily.re_trace_eq_zero_iff (hP : IsCompleteOrthProjFamily P) (a : α) :
    RCLike.re (P a).trace = 0 ↔ P a = 0 :=
  (hP.posSemidef a).re_trace_eq_zero_iff

/-- The complex trace of `P a` vanishes if and only if `P a = 0`. -/
theorem IsCompleteOrthProjFamily.trace_eq_zero_iff (hP : IsCompleteOrthProjFamily P) (a : α) :
    (P a).trace = 0 ↔ P a = 0 := by
  rw [hP.trace_eq_ofReal_re a, Complex.ofReal_eq_zero, hP.re_trace_eq_zero_iff a]

private lemma sum_smul_mul_proj (hP : IsCompleteOrthProjFamily P) (c : α → ℂ) (b : α) :
    (∑ a, c a • P a) * P b = c b • P b := by
  classical
  rw [Finset.sum_mul, Finset.sum_eq_single b]
  · rw [smul_mul_assoc, hP.mul_self b]
  · intro a _ hab; rw [smul_mul_assoc, hP.mul_eq_zero_of_ne hab, smul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- **Continuous functional calculus on a complete orthogonal projection family**: for any real
coefficients `c : α → ℝ` and function `f : ℝ → ℝ`,
`cfc f (∑ a, c a • P a) = ∑ a, f (c a) • P a`. -/
theorem IsCompleteOrthProjFamily.cfc_sum_smul (hP : IsCompleteOrthProjFamily P)
    (f : ℝ → ℝ) (c : α → ℝ) :
    cfc f (∑ a, c a • P a) = ∑ a, f (c a) • P a := by
  have hA : (∑ a, c a • P a).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (((c a : ℂ) • P a)ᴴ) = (c a : ℂ) • P a
    rw [conjTranspose_smul, (hP.isHermitian a).eq]; simp
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  have hx : ∑ b : α, toEuclideanLin (P b) x = x := by
    have hsum : toEuclideanLin (∑ b : α, P b) x = toEuclideanLin (1 : Matrix n n ℂ) x := by
      rw [hP.sum_eq_one]
    simpa [map_sum] using hsum
  have hrsmul (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M := rfl
  have heig (b : α) : toEuclideanLin (cfc f (∑ a, c a • P a)) (toEuclideanLin (P b) x) =
      (f (c b) : ℂ) • toEuclideanLin (P b) x := by
    refine hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f ?_
    have hmul : toEuclideanLin (∑ a, c a • P a) (toEuclideanLin (P b) x) =
        toEuclideanLin ((∑ a, (c a : ℂ) • P a) * P b) x := by
      ext i; simp [toLpLin_apply, mulVec_mulVec]
    rw [hmul, sum_smul_mul_proj hP (fun a ↦ (c a : ℂ)) b, map_smul, LinearMap.smul_apply]
    rfl
  calc toEuclideanLin (cfc f (∑ a, c a • P a)) x
      = toEuclideanLin (cfc f (∑ a, c a • P a)) (∑ b, toEuclideanLin (P b) x) := by rw [hx]
    _ = ∑ b, toEuclideanLin (cfc f (∑ a, c a • P a)) (toEuclideanLin (P b) x) := map_sum _ _ _
    _ = ∑ b, (f (c b) : ℂ) • toEuclideanLin (P b) x := Finset.sum_congr rfl fun b _ ↦ heig b
    _ = toEuclideanLin (∑ b, f (c b) • P b) x := by
        simp_rw [hrsmul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Von Neumann entropy of a real linear combination `∑ a, c a • P a` over a complete orthogonal
projection family. -/
theorem IsCompleteOrthProjFamily.vonNeumannEntropy_sum_smul (hP : IsCompleteOrthProjFamily P)
    (c : α → ℝ) :
    (∑ a, c a • P a).vonNeumannEntropy =
      ∑ a, Real.negMulLog (c a) * RCLike.re (P a).trace := by
  rw [vonNeumannEntropy_def, hP.cfc_sum_smul Real.negMulLog c, trace_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change RCLike.re (((Real.negMulLog (c a) : ℂ) • P a).trace) = _
  rw [trace_smul, smul_eq_mul, RCLike.mul_re]; simp

/-- **Explicit von Neumann entropy of block-scalar states**: for nonnegative block weights
`w : α → ℝ`, the matrix `∑ a, (w a / re (P a).trace) • P a` has von Neumann entropy
`∑ a, if P a = 0 then 0 else w a * (log (re (P a).trace) - log (w a))`. -/
theorem IsCompleteOrthProjFamily.vonNeumannEntropy_sum_div_re_trace_smul
    (hP : IsCompleteOrthProjFamily P) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (∑ a, (w a / RCLike.re (P a).trace) • P a).vonNeumannEntropy =
      ∑ a, if P a = 0 then 0
        else w a * (Real.log (RCLike.re (P a).trace) - Real.log (w a)) := by
  classical
  rw [hP.vonNeumannEntropy_sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with hPa
  · simp [hPa]
  · have hd_pos : 0 < RCLike.re (P a).trace := (hP.posSemidef a).re_trace_pos_of_ne_zero hPa
    rcases eq_or_lt_of_le (hw a) with hw0 | hw_pos
    · simp [← hw0]
    · rw [Real.negMulLog, Real.log_div hw_pos.ne' hd_pos.ne']
      field_simp [hd_pos.ne']; ring

end OrthProjAPI

/-- Block-uniform dephasing (pinching) associated with a projection family `P : α → Matrix n n ℂ`:
`X ↦ ∑ a, (if (P a).trace = 0 then 0 else ((P a).trace)⁻¹ * (P a * X).trace) • P a`. -/
def blockDephase {n α : Type*} [Fintype n] [Fintype α]
    (P : α → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, (if (P a).trace = 0 then 0 else ((P a).trace)⁻¹ * (P a * X).trace) • P a

/-- Definitional unfolding of `Matrix.blockDephase`. -/
theorem blockDephase_def {n α : Type*} [Fintype n] [Fintype α]
    (P : α → Matrix n n ℂ) (X : Matrix n n ℂ) :
    blockDephase P X =
      ∑ a, (if (P a).trace = 0 then 0 else ((P a).trace)⁻¹ * (P a * X).trace) • P a := by rfl

/-- Branch-free algebraic expression for `Matrix.blockDephase` using `0⁻¹ = 0`. -/
theorem blockDephase_eq_sum {n α : Type*} [Fintype n] [Fintype α]
    (P : α → Matrix n n ℂ) (X : Matrix n n ℂ) :
    blockDephase P X = ∑ a, (((P a).trace)⁻¹ * (P a * X).trace) • P a := by
  rw [blockDephase_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs with h <;> simp [h]

/-- `Matrix.blockDephase P` packaged as a `ℂ`-linear endomorphism of `Matrix n n ℂ`. -/
def blockDephaseLM {n α : Type*} [Fintype n] [Fintype α]
    (P : α → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := blockDephase P
  map_add' X Y := by
    simp only [blockDephase_eq_sum, mul_add, trace_add, ← Finset.sum_add_distrib, add_smul]
  map_smul' c X := by
    simp only [blockDephase_eq_sum, mul_smul_comm, trace_smul, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf

/-- Evaluating `Matrix.blockDephaseLM` agrees with `Matrix.blockDephase`. -/
@[simp, grind =] theorem blockDephaseLM_apply {n α : Type*} [Fintype n] [Fintype α]
    (P : α → Matrix n n ℂ) (X : Matrix n n ℂ) : blockDephaseLM P X = blockDephase P X := by rfl

section BlockDephaseAPI

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α] {P : α → Matrix n n ℂ}

/-- `Matrix.blockDephase P` is trace-preserving when `P` is a complete orthogonal projection
family. -/
@[simp] theorem IsCompleteOrthProjFamily.trace_blockDephase (hP : IsCompleteOrthProjFamily P)
    (X : Matrix n n ℂ) : (blockDephase P X).trace = X.trace := by
  rw [blockDephase_eq_sum, trace_sum]
  have hterm (a : α) :
      ((((P a).trace)⁻¹ * (P a * X).trace) • P a).trace = (P a * X).trace := by
    by_cases h0 : (P a).trace = 0
    · simp [(hP.trace_eq_zero_iff a).mp h0]
    · rw [trace_smul, smul_eq_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  simp_rw [hterm, ← trace_sum, ← Finset.sum_mul, hP.sum_eq_one, one_mul]

/-- `Matrix.blockDephase P` is unital (`blockDephase P 1 = 1`) when `P` is a complete orthogonal
projection family. -/
@[simp] theorem IsCompleteOrthProjFamily.blockDephase_one (hP : IsCompleteOrthProjFamily P) :
    blockDephase P 1 = 1 := by
  rw [blockDephase_eq_sum]
  have hterm (a : α) : (((P a).trace)⁻¹ * (P a * 1).trace) • P a = P a := by
    by_cases h0 : (P a).trace = 0
    · simp [(hP.trace_eq_zero_iff a).mp h0]
    · rw [mul_one, inv_mul_cancel₀ h0, one_smul]
  simp_rw [hterm, hP.sum_eq_one]

/-- `Matrix.blockDephase P` preserves positive semidefiniteness for a complete orthogonal
projection family. -/
theorem IsCompleteOrthProjFamily.posSemidef_blockDephase (hP : IsCompleteOrthProjFamily P)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : (blockDephase P X).PosSemidef := by
  rw [blockDephase_eq_sum]
  have hterm (a : α) : ((((P a).trace)⁻¹ * (P a * X).trace) • P a).PosSemidef := by
    have hPXP : (P a * X * P a).PosSemidef := by
      simpa [(hP.isHermitian a).eq] using hX.conjTranspose_mul_mul_same (P a)
    have hcyc : (P a * X).trace = (P a * X * P a).trace := by
      rw [trace_mul_cycle, hP.mul_self a]
    have htr_re : (P a * X * P a).trace = ((RCLike.re (P a * X * P a).trace : ℝ) : ℂ) :=
      eq_ofReal_re_of_star_eq (by rw [← trace_conjTranspose, hPXP.isHermitian.eq])
    have hnonneg : 0 ≤ (RCLike.re (P a).trace)⁻¹ * RCLike.re (P a * X * P a).trace :=
      mul_nonneg (inv_nonneg.mpr (hP.re_trace_nonneg a))
        (by simpa [Matrix.trace] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          re_diag_nonneg_of_posSemidef hPXP i)
    have hsc : (((P a).trace)⁻¹ * (P a * X).trace) • P a =
        ((RCLike.re (P a).trace)⁻¹ * RCLike.re (P a * X * P a).trace) • P a := by
      rw [hcyc, htr_re, hP.trace_eq_ofReal_re a]
      change (((RCLike.re (P a).trace : ℂ))⁻¹ * (RCLike.re (P a * X * P a).trace : ℂ)) • P a =
        (((RCLike.re (P a).trace)⁻¹ * RCLike.re (P a * X * P a).trace : ℝ) : ℂ) • P a
      push_cast; rfl
    rw [hsc]; exact (hP.posSemidef a).smul hnonneg
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simpa using PosSemidef.zero
  | cons a s _ ih => rw [Finset.sum_cons]; exact (hterm a).add ih

/-- `Matrix.blockDephase P` is idempotent:
`blockDephase P (blockDephase P X) = blockDephase P X`. -/
@[simp] theorem IsCompleteOrthProjFamily.blockDephase_idem (hP : IsCompleteOrthProjFamily P)
    (X : Matrix n n ℂ) : blockDephase P (blockDephase P X) = blockDephase P X := by
  classical
  have hmul (a : α) : P a * blockDephase P X = (((P a).trace)⁻¹ * (P a * X).trace) • P a := by
    rw [blockDephase_eq_sum, Finset.mul_sum, Finset.sum_eq_single a]
    · rw [mul_smul_comm, hP.mul_self a]
    · intro b _ hba; rw [mul_smul_comm, hP.mul_eq_zero_of_ne (Ne.symm hba), smul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [blockDephase_eq_sum P (blockDephase P X)]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (blockDephase_eq_sum P X).symm
  rw [hmul a, trace_smul, smul_eq_mul]
  by_cases h0 : (P a).trace = 0
  · simp [h0]
  · congr 1; field_simp [h0]

/-- Block-uniform dephasing does not decrease von Neumann entropy on positive semidefinite
matrices. -/
theorem IsCompleteOrthProjFamily.vonNeumannEntropy_le_blockDephase
    (hP : IsCompleteOrthProjFamily P) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    ρ.vonNeumannEntropy ≤ (blockDephase P ρ).vonNeumannEntropy :=
  vonNeumannEntropy_le_of_unital_tracePreserving (blockDephaseLM P)
    (fun _ hX ↦ hP.posSemidef_blockDephase hX) hP.trace_blockDephase hP.blockDephase_one hρ

/-- Explicit formula for the von Neumann entropy of `blockDephase P ρ` on a positive semidefinite
matrix `ρ`. -/
theorem IsCompleteOrthProjFamily.vonNeumannEntropy_blockDephase
    (hP : IsCompleteOrthProjFamily P) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (blockDephase P ρ).vonNeumannEntropy =
      ∑ a, if P a = 0 then 0
        else RCLike.re (P a * ρ).trace *
          (Real.log (RCLike.re (P a).trace) - Real.log (RCLike.re (P a * ρ).trace)) := by
  let w : α → ℝ := fun a ↦ RCLike.re (P a * ρ).trace
  have hPρP (a : α) : (P a * ρ * P a).PosSemidef := by
    simpa [(hP.isHermitian a).eq] using hρ.conjTranspose_mul_mul_same (P a)
  have hcyc (a : α) : (P a * ρ).trace = (P a * ρ * P a).trace := by
    rw [trace_mul_cycle, hP.mul_self a]
  have hw_eq (a : α) : (P a * ρ).trace = (w a : ℂ) :=
    eq_ofReal_re_of_star_eq (by rw [hcyc a, ← trace_conjTranspose, (hPρP a).isHermitian.eq])
  have hw_nonneg (a : α) : 0 ≤ w a := by
    dsimp only [w]; rw [hcyc a]
    simpa [Matrix.trace] using
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ re_diag_nonneg_of_posSemidef (hPρP a) i
  have hbd : blockDephase P ρ = ∑ a, (w a / RCLike.re (P a).trace) • P a := by
    rw [blockDephase_eq_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hw_eq a, hP.trace_eq_ofReal_re a, div_eq_inv_mul]
    change (((RCLike.re (P a).trace : ℂ))⁻¹ * (w a : ℂ)) • P a =
      (((RCLike.re (P a).trace)⁻¹ * w a : ℝ) : ℂ) • P a
    push_cast; rfl
  rw [hbd, hP.vonNeumannEntropy_sum_div_re_trace_smul hw_nonneg]

end BlockDephaseAPI

end OrthProjFamily

end Matrix

namespace QuantumInformation

private lemma single_mul_middle {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i j : n) :
    Matrix.single i j (1 : ℂ) * M * Matrix.single j i (1 : ℂ) = M j j • Matrix.single i i 1 := by
  ext r s
  have hL (k : n) : (Matrix.single i j (1 : ℂ) * M) r k = if i = r then M j k else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply]; by_cases hri : i = r <;> simp [hri]
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [Matrix.mul_apply]; simp_rw [hL]; rw [Finset.sum_eq_single j]
  · simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hri : i = r <;> by_cases hsi : i = s <;> simp [hri, hsi]
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def blockDephaseKraus {n α : Type*} [Fintype n] [DecidableEq n]
    (P : α → Matrix n n ℂ) (s : α × n × n) : CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix (((Real.sqrt (RCLike.re (P s.1).trace)⁻¹ : ℝ) : ℂ) •
    (P s.1 * Matrix.single s.2.1 s.2.2 1 * P s.1))

private lemma blockDephaseKraus_conjTranspose {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] {P : α → Matrix n n ℂ} (hP : Matrix.IsCompleteOrthProjFamily P)
    (a : α) (i j : n) :
    (blockDephaseKraus P (a, i, j)).conjTranspose = blockDephaseKraus P (a, j, i) := by
  have hsct : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
    ext p q; simp only [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    split_ifs <;> simp
  apply CStarMatrix.ofMatrix.symm.injective
  change (CStarMatrix.ofMatrix.symm (blockDephaseKraus P (a, i, j)))ᴴ = _
  dsimp only [blockDephaseKraus]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP.isHermitian a).eq, hsct,
    Matrix.mul_assoc, show star (((Real.sqrt (RCLike.re (P a).trace)⁻¹ : ℝ) : ℂ)) =
      ((Real.sqrt (RCLike.re (P a).trace)⁻¹ : ℝ) : ℂ) by simp]

private lemma blockDephaseKraus_sum_mul {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    {P : α → Matrix n n ℂ} (hP : Matrix.IsCompleteOrthProjFamily P) (X : CStarMatrix n n ℂ) :
    ∑ s : α × n × n, blockDephaseKraus P s * X * (blockDephaseKraus P s).conjTranspose =
      CStarMatrix.ofMatrix (Matrix.blockDephase P (CStarMatrix.ofMatrix.symm X)) := by
  apply CStarMatrix.ofMatrix.symm.injective
  have hsum_symm (f : α × n × n → CStarMatrix n n ℂ) :
      CStarMatrix.ofMatrix.symm (∑ s : α × n × n, f s) =
        ∑ s : α × n × n, CStarMatrix.ofMatrix.symm (f s) :=
    map_sum (CStarMatrix.ofMatrixₗ (R := ℂ)).symm f Finset.univ
  rw [Equiv.symm_apply_apply, Matrix.blockDephase_eq_sum, hsum_symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  set r : ℝ := RCLike.re (P a).trace
  set c : ℂ := ((Real.sqrt r⁻¹ : ℝ) : ℂ)
  have hc_sq : c * c = ((P a).trace)⁻¹ := by
    have hsq : Real.sqrt r⁻¹ * Real.sqrt r⁻¹ = r⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr (hP.re_trace_nonneg a))
    rw [show c * c = ((Real.sqrt r⁻¹ * Real.sqrt r⁻¹ : ℝ) : ℂ) by push_cast; rfl, hsq,
      hP.trace_eq_ofReal_re a]
    push_cast; rfl
  let M : Matrix n n ℂ := P a * CStarMatrix.ofMatrix.symm X * P a
  have hterm (i j : n) :
      CStarMatrix.ofMatrix.symm
        (blockDephaseKraus P (a, i, j) * X * (blockDephaseKraus P (a, i, j)).conjTranspose) =
        (((P a).trace)⁻¹ * M j j) • (P a * Matrix.single i i 1 * P a) := by
    rw [blockDephaseKraus_conjTranspose hP a i j, CStarMatrix.ofMatrix_symm_mul,
      CStarMatrix.ofMatrix_symm_mul]
    have hk (p q : n) : CStarMatrix.ofMatrix.symm (blockDephaseKraus P (a, p, q)) =
        c • (P a * Matrix.single p q 1 * P a) := Equiv.symm_apply_apply _ _
    rw [hk i j, hk j i]
    have hassoc : P a * Matrix.single i j 1 * P a * CStarMatrix.ofMatrix.symm X *
        (P a * Matrix.single j i 1 * P a) =
        P a * (Matrix.single i j 1 * M * Matrix.single j i 1) * P a := by
      simp only [M, Matrix.mul_assoc]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hassoc, single_mul_middle M i j, mul_smul_comm, smul_mul_assoc, smul_smul, ← hc_sq]
  simp_rw [hterm]
  have hinner (i : n) :
      ∑ j : n, (((P a).trace)⁻¹ * M j j) • (P a * Matrix.single i i 1 * P a) =
        (((P a).trace)⁻¹ * (P a * CStarMatrix.ofMatrix.symm X).trace) •
          (P a * Matrix.single i i 1 * P a) := by
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    have htrM : (∑ j : n, M j j) = (P a * CStarMatrix.ofMatrix.symm X).trace := by
      change M.trace = _; dsimp only [M]; rw [Matrix.trace_mul_cycle, hP.mul_self a]
    rw [htrM]
  simp_rw [hinner]
  rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    (Matrix.isCompleteOrthProjFamily_single n).sum_eq_one, mul_one, hP.mul_self a]

private lemma blockDephaseKraus_conjTranspose_sum {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] {P : α → Matrix n n ℂ} (hP : Matrix.IsCompleteOrthProjFamily P) :
    ∑ s : α × n × n, (blockDephaseKraus P s).conjTranspose * blockDephaseKraus P s = 1 := by
  have h1 := blockDephaseKraus_sum_mul hP 1
  have hone : CStarMatrix.ofMatrix.symm (1 : CStarMatrix n n ℂ) = 1 := rfl
  have hone' : CStarMatrix.ofMatrix (1 : Matrix n n ℂ) = 1 := rfl
  rw [hone, hP.blockDephase_one, hone'] at h1
  rw [Fintype.sum_prod_type] at h1 ⊢; rw [← h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hmul1 (i j : n) : blockDephaseKraus P (a, j, i) * 1 = blockDephaseKraus P (a, j, i) :=
    mul_one _
  simp_rw [blockDephaseKraus_conjTranspose hP, hmul1]
  exact Finset.sum_comm

/-- The block-uniform dephasing quantum channel associated with a complete orthogonal projection
family `P : α → Matrix n n ℂ`. -/
def QuantumChannel.blockDephase {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (P : α → Matrix n n ℂ) (hP : Matrix.IsCompleteOrthProjFamily P) : QuantumChannel n n :=
  QuantumChannel.ofSchrodingerKraus (blockDephaseKraus P) (blockDephaseKraus_conjTranspose_sum hP)

/-- Pointwise action of `QuantumChannel.blockDephase` via `Matrix.blockDephase`. -/
@[simp, grind =] theorem QuantumChannel.blockDephase_apply {n α : Type*} [Fintype n]
    [DecidableEq n] [Fintype α] (P : α → Matrix n n ℂ)
    (hP : Matrix.IsCompleteOrthProjFamily P) (X : CStarMatrix n n ℂ) :
    QuantumChannel.blockDephase P hP X =
      CStarMatrix.ofMatrix (Matrix.blockDephase P (CStarMatrix.ofMatrix.symm X)) :=
  blockDephaseKraus_sum_mul hP X

/-- Matrix-level action of `QuantumChannel.blockDephase`. -/
theorem QuantumChannel.ofMatrix_symm_blockDephase_apply {n α : Type*} [Fintype n]
    [DecidableEq n] [Fintype α] (P : α → Matrix n n ℂ)
    (hP : Matrix.IsCompleteOrthProjFamily P) (X : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (QuantumChannel.blockDephase P hP X) =
      Matrix.blockDephase P (CStarMatrix.ofMatrix.symm X) := by
  rw [QuantumChannel.blockDephase_apply, Equiv.symm_apply_apply]

/-- Every block-uniform dephasing channel `QuantumChannel.blockDephase P hP` is unital. -/
theorem QuantumChannel.isUnital_blockDephase {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] (P : α → Matrix n n ℂ) (hP : Matrix.IsCompleteOrthProjFamily P) :
    (QuantumChannel.blockDephase P hP).IsUnital := by
  rw [QuantumChannel.isUnital_iff, QuantumChannel.blockDephase_apply]
  have hone : CStarMatrix.ofMatrix.symm (1 : CStarMatrix n n ℂ) = 1 := rfl
  rw [hone, hP.blockDephase_one]; rfl

end QuantumInformation

/-! ### Section 4: Continuity, Local Lipschitz Regularity, and `Fin 2` Sharpness Witness -/

namespace Matrix

/-- Von Neumann entropy `ρ ↦ ρ.vonNeumannEntropy` is continuous on the set of Hermitian matrices
`{A : Matrix n n 𝕜 | A.IsHermitian}`. -/
theorem continuousOn_vonNeumannEntropy_unital_entropy {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] :
    ContinuousOn (Matrix.vonNeumannEntropy : Matrix n n 𝕜 → ℝ) {A | A.IsHermitian} := by
  have htr : Continuous (Matrix.trace : Matrix n n 𝕜 → 𝕜) := by
    rw [show (Matrix.trace : Matrix n n 𝕜 → 𝕜) = fun M ↦ ∑ i : n, M i i from rfl]; fun_prop
  rw [show (Matrix.vonNeumannEntropy : Matrix n n 𝕜 → ℝ) =
      (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) ∘ cfc Real.negMulLog from
    funext Matrix.vonNeumannEntropy_def]
  exact (RCLike.continuous_re.comp htr).comp_continuousOn
    (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)

private lemma eigenvalues_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (c : ℝ) (hc : (c • (1 : Matrix n n 𝕜)).IsHermitian) (i : n) : hc.eigenvalues i = c := by
  have hv := hc.toEuclideanLin_eigenvectorBasis i
  have h1 : (c • (1 : Matrix n n 𝕜)).toEuclideanLin (hc.eigenvectorBasis i) =
      (c : 𝕜) • hc.eigenvectorBasis i := by
    ext j
    simp [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
  rw [h1] at hv
  have hsub : ((c : 𝕜) - (hc.eigenvalues i : 𝕜)) • hc.eigenvectorBasis i = 0 := by
    rw [sub_smul, hv, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | h0
  · exact RCLike.ofReal_injective (sub_eq_zero.mp h0).symm
  · exact absurd h0 (hc.eigenvectorBasis.orthonormal.ne_zero i)

private lemma abs_vonNeumannEntropy_sub_log_card_le_of_eig_bound {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Nonempty n] {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian)
    {ε : ℝ} (hε_le : ε ≤ (2 * (Fintype.card n : ℝ))⁻¹)
    (heig : ∀ i : n, |hρ.eigenvalues i - (Fintype.card n : ℝ)⁻¹| ≤ ε) :
    |ρ.vonNeumannEntropy - Real.log (Fintype.card n)| ≤
      ((Fintype.card n : ℝ) * (|Real.log ((2 * (Fintype.card n : ℝ))⁻¹)| +
        |Real.log (2 * (Fintype.card n : ℝ)⁻¹)| + 1)) * ε := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set a : ℝ := (2 * N)⁻¹
  set b : ℝ := 2 * N⁻¹
  have ha_pos : 0 < a := by positivity
  set C : ℝ := |Real.log a| + |Real.log b| + 1
  have hμ : (N⁻¹ • (1 : Matrix n n 𝕜)).IsHermitian :=
    (posDef_inv_card_smul_one (m := n) (𝕜 := 𝕜)).posSemidef.isHermitian
  have hmem_N : N⁻¹ ∈ Set.Icc a b :=
    ⟨by dsimp only [a]; field_simp; linarith, by dsimp only [b]; linarith [inv_pos.mpr hN_pos]⟩
  have hmem_eig (i : n) : hρ.eigenvalues i ∈ Set.Icc a b := by
    have hi := abs_sub_le_iff.mp ((heig i).trans hε_le)
    exact ⟨by have : N⁻¹ - a = a := by dsimp only [a]; field_simp; ring
              linarith,
           by have : N⁻¹ + a ≤ b := by dsimp only [a, b]; field_simp; linarith
              linarith⟩
  have hmvt (i : n) : |Real.negMulLog (hρ.eigenvalues i) - Real.negMulLog N⁻¹| ≤ C * ε := by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.negMulLog) (f' := fun x ↦ -Real.log x - 1) (s := Set.Icc a b) (C := C)
      (fun x hx ↦ (Real.hasDerivAt_negMulLog (ha_pos.trans_le hx.1).ne').hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hx_pos : 0 < x := ha_pos.trans_le hx.1
        have hlo : Real.log a ≤ Real.log x := Real.log_le_log ha_pos hx.1
        have hhi : Real.log x ≤ Real.log b := Real.log_le_log hx_pos hx.2
        have habs : |Real.log x| ≤ |Real.log a| + |Real.log b| := abs_le.mpr
          ⟨by linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)],
            by linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]⟩
        have htri : |-Real.log x - 1| ≤ |Real.log x| + 1 := by
          rw [show -Real.log x - 1 = -(Real.log x + 1) by ring, abs_neg]
          exact (abs_add_le _ _).trans (by simp)
        linarith)
      (convex_Icc a b) hmem_N (hmem_eig i)
    simp only [Real.norm_eq_abs] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (heig i) (by positivity))
  have hlogN : Real.log N = ∑ _i : n, Real.negMulLog N⁻¹ := by
    have hent := vonNeumannEntropy_inv_card_smul_one (m := n) (𝕜 := 𝕜)
    rw [hμ.vonNeumannEntropy_eq_sum_negMulLog] at hent
    simpa [N, eigenvalues_smul_one N⁻¹ hμ] using hent.symm
  rw [hρ.vonNeumannEntropy_eq_sum_negMulLog, hlogN, ← Finset.sum_sub_distrib]
  calc |∑ i : n, (Real.negMulLog (hρ.eigenvalues i) - Real.negMulLog N⁻¹)|
      ≤ ∑ i : n, |Real.negMulLog (hρ.eigenvalues i) - Real.negMulLog N⁻¹| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : n, C * ε := Finset.sum_le_sum fun i _ ↦ hmvt i
    _ = (N * C) * ε := by simp [Finset.sum_const, nsmul_eq_mul, N, mul_assoc]

private lemma abs_eigenvalues_sub_smul_one_of_eigenvalues₀ {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) (c : ℝ)
    (hc : (c • (1 : Matrix n n 𝕜)).IsHermitian) {B : ℝ}
    (h0 : ∀ k : Fin (Fintype.card n), |hρ.eigenvalues₀ k - hc.eigenvalues₀ k| ≤ B) (i : n) :
    |hρ.eigenvalues i - c| ≤ B := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hk := h0 (e.symm i)
  have hr : hρ.eigenvalues₀ (e.symm i) = hρ.eigenvalues i := by
    simpa [e] using (hρ.eigenvalues_apply_equivOfCardEq (e.symm i)).symm
  have h1 : hc.eigenvalues₀ (e.symm i) = hc.eigenvalues i := by
    simpa [e] using (hc.eigenvalues_apply_equivOfCardEq (e.symm i)).symm
  rwa [hr, h1.trans (eigenvalues_smul_one c hc i)] at hk

open scoped Matrix.Norms.L2Operator in
/-- **Local Lipschitz bound for von Neumann entropy around the maximally mixed state** (with
respect to the Euclidean operator norm `Matrix.Norms.L2Operator`). -/
theorem exists_lipschitz_vonNeumannEntropy_inv_card_smul_one {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Nonempty n] :
    ∃ δ > 0, ∃ L > 0, ∀ ρ : Matrix n n 𝕜, ρ.IsHermitian →
      ‖ρ - (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)‖ ≤ δ →
      |ρ.vonNeumannEntropy - Real.log (Fintype.card n)| ≤
        L * ‖ρ - (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)‖ := by
  open scoped Matrix.Norms.L2Operator in
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(2 * N)⁻¹, by positivity,
    N * (|Real.log ((2 * N)⁻¹)| + |Real.log (2 * N⁻¹)| + 1), by positivity, fun ρ hρ hnorm ↦ ?_⟩
  have hμ : (N⁻¹ • (1 : Matrix n n 𝕜)).IsHermitian :=
    (posDef_inv_card_smul_one (m := n) (𝕜 := 𝕜)).posSemidef.isHermitian
  exact abs_vonNeumannEntropy_sub_log_card_le_of_eig_bound hρ hnorm
    (abs_eigenvalues_sub_smul_one_of_eigenvalues₀ hρ N⁻¹ hμ (hρ.abs_eigenvalues₀_sub_le_norm hμ))

open scoped Matrix.Norms.Frobenius in
/-- **Local Lipschitz bound for von Neumann entropy around the maximally mixed state** (with
respect to the Frobenius norm `Matrix.Norms.Frobenius`). -/
theorem exists_lipschitz_vonNeumannEntropy_inv_card_smul_one_frobenius {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Nonempty n] :
    ∃ δ > 0, ∃ L > 0, ∀ ρ : Matrix n n 𝕜, ρ.IsHermitian →
      ‖ρ - (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)‖ ≤ δ →
      |ρ.vonNeumannEntropy - Real.log (Fintype.card n)| ≤
        L * ‖ρ - (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)‖ := by
  open scoped Matrix.Norms.Frobenius in
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set K : ℝ := N * (|Real.log ((2 * N)⁻¹)| + |Real.log (2 * N⁻¹)| + 1)
  refine ⟨(2 * N ^ 2)⁻¹, by positivity, K * N, by positivity, fun ρ hρ hnorm ↦ ?_⟩
  have hμ : (N⁻¹ • (1 : Matrix n n 𝕜)).IsHermitian :=
    (posDef_inv_card_smul_one (m := n) (𝕜 := 𝕜)).posSemidef.isHermitian
  have hentry (i j : n) :
      ‖ρ i j - (N⁻¹ • (1 : Matrix n n 𝕜)) i j‖ ≤ ‖ρ - N⁻¹ • (1 : Matrix n n 𝕜)‖ := by
    set X := ρ - N⁻¹ • (1 : Matrix n n 𝕜)
    refine (sq_le_sq₀ (norm_nonneg (X i j)) (norm_nonneg X)).mp ?_
    have hsq : ‖X‖ ^ 2 = ∑ p : n, ∑ q : n, ‖X p q‖ ^ 2 := by
      rw [frobenius_norm_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    rw [hsq]
    exact (Finset.single_le_sum (f := fun q : n ↦ ‖X i q‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun p : n ↦ ∑ q : n, ‖X p q‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hN_eps : N * ‖ρ - N⁻¹ • (1 : Matrix n n 𝕜)‖ ≤ (2 * N)⁻¹ :=
    (mul_le_mul_of_nonneg_left hnorm hN_pos.le).trans_eq (by field_simp)
  simpa [K, mul_assoc] using abs_vonNeumannEntropy_sub_log_card_le_of_eig_bound hρ hN_eps
    (abs_eigenvalues_sub_smul_one_of_eigenvalues₀ hρ N⁻¹ hμ
      (hρ.abs_eigenvalues₀_sub_le_of_entry_le hμ hentry))

/-- **Non-vacuity and strict entropy-increase witness on `Fin 2`**: the pure coherent qubit state
`ρ = |+⟩⟨+|` with all entries `1/2` is an idempotent density matrix with nonzero off-diagonal
coherence (`ρ 0 1 ≠ 0`) and zero von Neumann entropy, whose computational-basis dephasing has
strictly positive entropy `Real.log 2 > 0`. -/
theorem exists_pure_offDiag_vonNeumannEntropy_blockDephase_pos_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ ρ * ρ = ρ ∧ ρ 0 1 ≠ 0 ∧ ρ.vonNeumannEntropy = 0 ∧
      (blockDephase (fun a : Fin 2 ↦ single a a 1) ρ).vonNeumannEntropy = Real.log 2 ∧
      0 < (blockDephase (fun a : Fin 2 ↦ single a a 1) ρ).vonNeumannEntropy := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
  have hρH : ρ.IsHermitian := by ext i j; simp [ρ]
  have hρ_idem : ρ * ρ = ρ := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [ρ]; norm_num
  have hρ_psd : ρ.PosSemidef := by
    have hsq : ρᴴ * ρ = ρ := by rw [hρH.eq, hρ_idem]
    rw [← hsq]; exact posSemidef_conjTranspose_mul_self ρ
  have hρ_dens : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ_psd, by simp [ρ, Matrix.trace]⟩
  have hQ : IsCompleteOrthProjFamily (fun b : Bool ↦ if b then ρ else 1 - ρ) :=
    { isHermitian := fun b ↦ by cases b <;> simp [hρH, isHermitian_one.sub hρH]
      mul_self := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, one_mul, mul_one, hρ_idem,
            sub_self, sub_zero]
        · simp [hρ_idem]
      mul_eq_zero_of_ne := fun {a b} hab ↦ by
        cases a <;> cases b
        · exact absurd rfl hab
        · simp [sub_mul, hρ_idem]
        · simp [mul_sub, hρ_idem]
        · exact absurd rfl hab
      sum_eq_one := by simp }
  have hρ_ent : ρ.vonNeumannEntropy = 0 := by
    have hsum : (∑ b : Bool, (if b then (1 : ℝ) else 0) • (if b then ρ else 1 - ρ)) = ρ := by simp
    rw [← hsum, hQ.vonNeumannEntropy_sum_smul]; simp
  have hbd_eq : blockDephase (fun a : Fin 2 ↦ single a a 1) ρ =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have htr (a : Fin 2) : (single a a (1 : ℂ)).trace = 1 := by
      fin_cases a <;> simp [Matrix.trace]
    have htrρ (a : Fin 2) : (single a a (1 : ℂ) * ρ).trace = 2⁻¹ := by
      fin_cases a <;> simp [Matrix.trace, Fin.sum_univ_two, ρ]
    ext i j
    rw [blockDephase_eq_sum,
      Matrix.sum_apply i j Finset.univ (fun a : Fin 2 ↦
        (((single a a (1 : ℂ)).trace)⁻¹ * (single a a (1 : ℂ) * ρ).trace) • single a a 1)]
    simp only [Fin.sum_univ_two, htr, htrρ, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hbd_ent : (blockDephase (fun a : Fin 2 ↦ single a a 1) ρ).vonNeumannEntropy =
      Real.log 2 := by rw [hbd_eq, vonNeumannEntropy_inv_card_smul_one]; simp
  exact ⟨ρ, hρ_dens, hρ_idem, by simp [ρ], hρ_ent, hbd_ent, hbd_ent ▸ Real.log_pos one_lt_two⟩

end Matrix

namespace QuantumInformation

/-- Local Lipschitz bound for von Neumann entropy around the maximally mixed state in the
canonical C⋆-norm on `CStarMatrix n n ℂ`. -/
theorem exists_lipschitz_vonNeumannEntropy_inv_card_smul_one {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] :
    ∃ δ > 0, ∃ L > 0, ∀ ρ : CStarMatrix n n ℂ, IsSelfAdjoint ρ →
      ‖ρ - (Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)‖ ≤ δ →
      |(CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy - Real.log (Fintype.card n)| ≤
        L * ‖ρ - (Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)‖ := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set K : ℝ := N * (|Real.log ((2 * N)⁻¹)| + |Real.log (2 * N⁻¹)| + 1)
  refine ⟨(2 * N ^ 2)⁻¹, by positivity, K * N, by positivity, fun ρ hρ hnorm ↦ ?_⟩
  have hμ : (N⁻¹ • (1 : Matrix n n ℂ)).IsHermitian :=
    (Matrix.posDef_inv_card_smul_one (m := n) (𝕜 := ℂ)).posSemidef.isHermitian
  have hρH : (CStarMatrix.ofMatrix.symm ρ).IsHermitian := by
    rw [Matrix.IsHermitian, ← CStarMatrix.ofMatrix_symm_star, hρ.star_eq]
  have hentry (i j : n) :
      ‖(CStarMatrix.ofMatrix.symm ρ) i j - (N⁻¹ • (1 : Matrix n n ℂ)) i j‖ ≤
        ‖ρ - N⁻¹ • (1 : CStarMatrix n n ℂ)‖ := by
    change ‖(ρ - N⁻¹ • (1 : CStarMatrix n n ℂ)) i j‖ ≤ _
    exact CStarMatrix.norm_entry_le_norm
  have hN_eps : N * ‖ρ - N⁻¹ • (1 : CStarMatrix n n ℂ)‖ ≤ (2 * N)⁻¹ :=
    (mul_le_mul_of_nonneg_left hnorm hN_pos.le).trans_eq (by field_simp)
  simpa [K, mul_assoc] using Matrix.abs_vonNeumannEntropy_sub_log_card_le_of_eig_bound hρH hN_eps
    (Matrix.abs_eigenvalues_sub_smul_one_of_eigenvalues₀ hρH N⁻¹ hμ
      (hρH.abs_eigenvalues₀_sub_le_of_entry_le hμ hentry))

end QuantumInformation

end
