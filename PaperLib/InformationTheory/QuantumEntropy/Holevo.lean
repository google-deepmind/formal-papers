module

public import PaperLib.InformationTheory.QuantumEntropy.DataProcessingExtra
public import PaperLib.InformationTheory.QuantumEntropy.ParentChannel

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Multipartite Quantum Entropy, Classical-Quantum States, and the Holevo Bound

This module develops bipartite and tripartite quantum information measures (quantum mutual
information, conditional von Neumann entropy, coherent information, and conditional mutual
information), tensor amplification `Λ ⊗ id`, the data processing inequalities for coherent and
quantum mutual information, unital-channel and sharp-Lüders entropy monotonicity, classical-quantum
states, and the Holevo `χ` quantity together with its nonnegativity and data processing inequality.

## Main declarations

- `QuantumInformation.quantumMutualInformation`,
  `QuantumInformation.quantumMutualInformation_nonneg`,
  `QuantumInformation.quantumMutualInformation_kronecker_of_isDensityMatrix`.
- `QuantumInformation.quantumConditionalEntropy`, `QuantumInformation.coherentInformation`,
  `QuantumInformation.tensorIdRight`, `QuantumInformation.IsQuantumChannel.tensorIdRight`,
  `QuantumInformation.relativeEntropy_partialTraceRight_kronecker_one`,
  `QuantumInformation.IsQuantumChannel.coherentInformation_tensorIdRight_le`,
  `QuantumInformation.IsQuantumChannel.quantumMutualInformation_tensorIdRight_le`,
  `QuantumInformation.IsQuantumChannel.quantumMutualInformation_blockLift_le`.
- `QuantumInformation.IsQuantumChannel.vonNeumannEntropy_le_of_unital`,
  `QuantumInformation.IsSharpObservable.luedersChannel_one`,
  `QuantumInformation.IsSharpObservable.vonNeumannEntropy_le_luedersChannel`.
- `QuantumInformation.cfc_diagonal_ofReal`,
  `QuantumInformation.vonNeumannEntropy_diagonal_ofReal`,
  `QuantumInformation.cqState`, `QuantumInformation.cqState_eq_sum_single_kronecker`,
  `QuantumInformation.partialTraceLeft_cqState`, `QuantumInformation.partialTraceRight_cqState`,
  `QuantumInformation.isHermitian_cqState`, `QuantumInformation.posSemidef_cqState`,
  `QuantumInformation.trace_cqState`, `QuantumInformation.isDensityMatrix_cqState`,
  `QuantumInformation.blockLift_cqState`, `QuantumInformation.vonNeumannEntropy_cqState`.
- `QuantumInformation.holevoQuantity`,
  `QuantumInformation.holevoQuantity_eq_quantumMutualInformation`,
  `QuantumInformation.holevoQuantity_nonneg`,
  `QuantumInformation.IsQuantumChannel.holevoQuantity_le`.
- `QuantumInformation.partialTraceMiddle`,
  `QuantumInformation.partialTraceMiddle_cqState`,
  `QuantumInformation.quantumConditionalMutualInformation`,
  `QuantumInformation.quantumConditionalMutualInformation_kronecker_of_isDensityMatrix`,
  `QuantumInformation.quantumConditionalMutualInformation_cqState_sub_tensorIdRight`.

## References

* Arindam Mitra, Gautam Sharma, Sibasish Ghosh, *Information leak and incompatibility of
  physical context: A modified approach*, arXiv:2102.07732 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace QuantumInformation

/-! ### Section 1: Multipartite Information Measures and Coherent Information DPI -/

section MultipartiteMeasures

/-- The quantum mutual information `I(A : B)_ρ = S(ρ_A) + S(ρ_B) - S(ρ_AB)` of a bipartite operator
`ρ_AB : Matrix (n_A × n_B) (n_A × n_B) ℂ`. -/
def quantumMutualInformation {n_A n_B : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    (ρ_AB : Matrix (n_A × n_B) (n_A × n_B) ℂ) : ℝ :=
  ρ_AB.partialTraceRight.vonNeumannEntropy + ρ_AB.partialTraceLeft.vonNeumannEntropy -
    ρ_AB.vonNeumannEntropy

theorem quantumMutualInformation_def {n_A n_B : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    (ρ_AB : Matrix (n_A × n_B) (n_A × n_B) ℂ) :
    quantumMutualInformation ρ_AB =
      ρ_AB.partialTraceRight.vonNeumannEntropy + ρ_AB.partialTraceLeft.vonNeumannEntropy -
        ρ_AB.vonNeumannEntropy := by rfl

/-- Quantum mutual information is nonnegative for every bipartite density matrix. -/
theorem quantumMutualInformation_nonneg {n_A n_B : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    {ρ_AB : Matrix (n_A × n_B) (n_A × n_B) ℂ} (hρ : ρ_AB.IsDensityMatrix) :
    0 ≤ quantumMutualInformation ρ_AB :=
  sub_nonneg.mpr (hρ.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft
    hρ.trace)

/-- Quantum mutual information vanishes on product density matrices `ρ_A ⊗ₖ ρ_B`. -/
theorem quantumMutualInformation_kronecker_of_isDensityMatrix {n_A n_B : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    {ρ_A : Matrix n_A n_A ℂ} {ρ_B : Matrix n_B n_B ℂ}
    (hρA : ρ_A.IsDensityMatrix) (hρB : ρ_B.IsDensityMatrix) :
    quantumMutualInformation (ρ_A ⊗ₖ ρ_B) = 0 := by
  rw [quantumMutualInformation_def, Matrix.partialTraceRight_kronecker,
    Matrix.partialTraceLeft_kronecker, hρA.trace, hρB.trace, one_smul, one_smul,
    vonNeumannEntropy_kronecker_of_isDensityMatrix hρA hρB, sub_self]

/-- The quantum conditional von Neumann entropy `S(A | B)_ρ = S(ρ_AB) - S(ρ_B)`. -/
def quantumConditionalEntropy {n_A n_B : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    (ρ_AB : Matrix (n_A × n_B) (n_A × n_B) ℂ) : ℝ :=
  ρ_AB.vonNeumannEntropy - ρ_AB.partialTraceLeft.vonNeumannEntropy

theorem quantumConditionalEntropy_def {n_A n_B : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    (ρ_AB : Matrix (n_A × n_B) (n_A × n_B) ℂ) :
    quantumConditionalEntropy ρ_AB =
      ρ_AB.vonNeumannEntropy - ρ_AB.partialTraceLeft.vonNeumannEntropy := by rfl

/-- The coherent information `I^{coh}(M ⟩ A)_ρ = S(ρ_A) - S(ρ_AM)` of a bipartite operator `ρ_AM`.
-/
def coherentInformation {n_A n_M : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_M] [DecidableEq n_M]
    (ρ_AM : Matrix (n_A × n_M) (n_A × n_M) ℂ) : ℝ :=
  ρ_AM.partialTraceRight.vonNeumannEntropy - ρ_AM.vonNeumannEntropy

theorem coherentInformation_def {n_A n_M : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_M] [DecidableEq n_M]
    (ρ_AM : Matrix (n_A × n_M) (n_A × n_M) ℂ) :
    coherentInformation ρ_AM =
      ρ_AM.partialTraceRight.vonNeumannEntropy - ρ_AM.vonNeumannEntropy := by rfl

/-- Tensor amplification `Λ ⊗ id_{n_M}` of a linear map `Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ`
acting on the left tensor factor of `Matrix (n₁ × n_M) (n₁ × n_M) ℂ`. -/
def tensorIdRight (n_M : Type*) {n₁ n₂ : Type*}
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    Matrix (n₁ × n_M) (n₁ × n_M) ℂ →ₗ[ℂ] Matrix (n₂ × n_M) (n₂ × n_M) ℂ where
  toFun M := Matrix.of fun p q ↦ Λ (Matrix.of fun i j ↦ M (i, p.2) (j, q.2)) p.1 q.1
  map_add' M N := by
    ext p q
    have harg : (Matrix.of fun i j ↦ (M + N) (i, p.2) (j, q.2)) =
        (Matrix.of fun i j ↦ M (i, p.2) (j, q.2)) +
          Matrix.of fun i j ↦ N (i, p.2) (j, q.2) := by
      ext i j; rfl
    change Λ (Matrix.of fun i j ↦ (M + N) (i, p.2) (j, q.2)) p.1 q.1 =
      Λ (Matrix.of fun i j ↦ M (i, p.2) (j, q.2)) p.1 q.1 +
        Λ (Matrix.of fun i j ↦ N (i, p.2) (j, q.2)) p.1 q.1
    rw [harg, map_add, Matrix.add_apply]
  map_smul' c M := by
    ext p q
    have harg : (Matrix.of fun i j ↦ (c • M) (i, p.2) (j, q.2)) =
        c • Matrix.of fun i j ↦ M (i, p.2) (j, q.2) := by
      ext i j; rfl
    change Λ (Matrix.of fun i j ↦ (c • M) (i, p.2) (j, q.2)) p.1 q.1 =
      c * Λ (Matrix.of fun i j ↦ M (i, p.2) (j, q.2)) p.1 q.1
    rw [harg, map_smul, Matrix.smul_apply, smul_eq_mul]

theorem tensorIdRight_def (n_M : Type*) {n₁ n₂ : Type*}
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (n₁ × n_M) (n₁ × n_M) ℂ) :
    tensorIdRight n_M Λ M =
      Matrix.of fun p q ↦ Λ (Matrix.of fun i j ↦ M (i, p.2) (j, q.2)) p.1 q.1 := by rfl

@[simp, grind =]
theorem tensorIdRight_apply (n_M : Type*) {n₁ n₂ : Type*}
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (n₁ × n_M) (n₁ × n_M) ℂ) (p q : n₂ × n_M) :
    tensorIdRight n_M Λ M p q = Λ (Matrix.of fun i j ↦ M (i, p.2) (j, q.2)) p.1 q.1 := by rfl

@[simp, grind =]
theorem tensorIdRight_kronecker (n_M : Type*) {n₁ n₂ : Type*}
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n_M n_M ℂ) :
    tensorIdRight n_M Λ (A ⊗ₖ B) = Λ A ⊗ₖ B := by
  ext ⟨i₂, m₁⟩ ⟨j₂, m₂⟩
  have hblk : (Matrix.of fun i₁ j₁ ↦ (A ⊗ₖ B) (i₁, m₁) (j₁, m₂)) = B m₁ m₂ • A := by
    ext i₁ j₁; simp [kroneckerMap_apply, mul_comm]
  rw [tensorIdRight_apply, hblk, map_smul, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    mul_comm]

@[simp, grind =]
theorem partialTraceRight_tensorIdRight (n_M : Type*) [Fintype n_M] {n₁ n₂ : Type*}
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (n₁ × n_M) (n₁ × n_M) ℂ) :
    (tensorIdRight n_M Λ M).partialTraceRight = Λ M.partialTraceRight := by
  ext i₂ j₂
  have hsum : (∑ m : n_M, Matrix.of fun i₁ j₁ ↦ M (i₁, m) (j₁, m)) = M.partialTraceRight := by
    ext i₁ j₁; simp [Matrix.partialTraceRight_apply, Matrix.sum_apply]
  simp [Matrix.partialTraceRight_apply, ← Matrix.sum_apply, ← map_sum, hsum]

/-- Amplifying a completely positive map on the left tensor factor preserves complete positivity. -/
theorem IsCPMap.tensorIdRight (n_M : Type*) [Finite n_M] {n₁ n₂ : Type*}
    [Finite n₁] [Finite n₂] {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsCPMap Λ) :
    IsCPMap (QuantumInformation.tensorIdRight n_M Λ) := by
  classical
  let _ : Fintype n_M := Fintype.ofFinite n_M
  let _ : Fintype n₁ := Fintype.ofFinite n₁
  let _ : Fintype n₂ := Fintype.ofFinite n₂
  obtain ⟨K, hK⟩ := isCPMap_iff_exists_kraus.mp hΛ
  have hEq : QuantumInformation.tensorIdRight n_M Λ =
      ∑ s : n₁ × n₂, krausConjLinearMap (K s ⊗ₖ (1 : Matrix n_M n_M ℂ)) := by
    ext M ⟨i₂, m₁⟩ ⟨j₂, m₂⟩
    simp only [QuantumInformation.tensorIdRight_apply, hK, Matrix.sum_apply, LinearMap.sum_apply,
      krausConjLinearMap_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    have hL (y₁ : n₁) : (∑ x₁ : n₁, ∑ x₂ : n_M,
        K s i₂ x₁ * (if m₁ = x₂ then (1 : ℂ) else 0) * M (x₁, x₂) (y₁, m₂)) =
        ∑ x₁ : n₁, K s i₂ x₁ * M (x₁, m₁) (y₁, m₂) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single m₁ (fun x₂ _ hx₂ ↦ Finset.sum_eq_zero fun x₁ _ ↦ by
        simp [hx₂.symm]) (by simp)]
      simp
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single m₂ (fun y₂ _ hy₂ ↦ Finset.sum_eq_zero fun y₁ _ ↦ by
      simp [hy₂.symm]) (by simp)]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [hL y₁]
    simp
  rw [hEq]
  exact isCPMap_sum Finset.univ _ fun s _ ↦ isCPMap_conj _

/-- Amplifying a quantum channel on the left tensor factor yields a quantum channel. -/
theorem IsQuantumChannel.tensorIdRight (n_M : Type*) [Fintype n_M] {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) :
    IsQuantumChannel (QuantumInformation.tensorIdRight n_M Λ) := by
  rw [isQuantumChannel_iff]
  refine ⟨hΛ.isCPMap.tensorIdRight n_M, fun M ↦ ?_⟩
  rw [← Matrix.trace_partialTraceRight, partialTraceRight_tensorIdRight, hΛ.trace_eq,
    Matrix.trace_partialTraceRight]

/-- A quantum channel acting on the left subsystem leaves the right marginal unchanged. -/
theorem IsQuantumChannel.partialTraceLeft_tensorIdRight (n_M : Type*) {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) (M : Matrix (n₁ × n_M) (n₁ × n_M) ℂ) :
    (QuantumInformation.tensorIdRight n_M Λ M).partialTraceLeft = M.partialTraceLeft := by
  ext m₁ m₂
  simp only [Matrix.partialTraceLeft_apply, QuantumInformation.tensorIdRight_apply]
  have htr := hΛ.trace_eq (Matrix.of fun i₁ j₁ ↦ M (i₁, m₁) (j₁, m₂))
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply] using htr

/-- **Coherent Information as Relative Entropy**: for any bipartite Hermitian positive semidefinite
operator `ρ_AM`, `D(ρ_AM ‖ ρ_A ⊗ₖ 1) = coherentInformation ρ_AM`. -/
theorem relativeEntropy_partialTraceRight_kronecker_one {n_A n_M : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_M] [DecidableEq n_M]
    {ρ_AM : Matrix (n_A × n_M) (n_A × n_M) ℂ} (hρ : ρ_AM.PosSemidef) :
    Matrix.relativeEntropy ρ_AM (ρ_AM.partialTraceRight ⊗ₖ (1 : Matrix n_M n_M ℂ)) =
      ((coherentInformation ρ_AM : ℝ) : EReal) := by
  have hker : LinearMap.ker (ρ_AM.partialTraceRight ⊗ₖ (1 : Matrix n_M n_M ℂ)).mulVecLin ≤
      LinearMap.ker ρ_AM.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hslice_ker (m : n_M) : ρ_AM.partialTraceRight *ᵥ (fun a ↦ v (a, m)) = 0 := by
      ext a
      have ham := congrFun hv (a, m)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, Pi.zero_apply] at ham ⊢
      rw [← ham]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [hm'.symm]) (by simp)]
      simp
    let slice (m₀ b : n_M) : n_A × n_M → ℂ := fun p ↦ if p.2 = b then v (p.1, m₀) else 0
    have hslice_zero (m₀ : n_M) : ρ_AM *ᵥ slice m₀ m₀ = 0 := by
      have hsum : ∑ b : n_M, star (slice m₀ b) ⬝ᵥ ρ_AM *ᵥ slice m₀ b = 0 := by
        have h0 :
            star (fun a ↦ v (a, m₀)) ⬝ᵥ ρ_AM.partialTraceRight *ᵥ (fun a ↦ v (a, m₀)) = 0 := by
          rw [hslice_ker m₀, dotProduct_zero]
        rw [← h0]
        simp only [slice, dotProduct, Matrix.mulVec, Matrix.partialTraceRight_apply,
          Fintype.sum_prod_type, Pi.star_apply, apply_ite star, star_zero]
        calc ∑ b : n_M, ∑ a₁ : n_A, ∑ b₁ : n_M,
              (if b₁ = b then star (v (a₁, m₀)) else 0) *
                ∑ a₂ : n_A, ∑ b₂ : n_M, ρ_AM (a₁, b₁) (a₂, b₂) *
                  (if b₂ = b then v (a₂, m₀) else 0)
            = ∑ b : n_M, ∑ a₁ : n_A, star (v (a₁, m₀)) *
                ∑ a₂ : n_A, ρ_AM (a₁, b) (a₂, b) * v (a₂, m₀) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single b (fun b₁ _ hb₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [hb₁]) (by simp)]
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
              rw [Finset.sum_eq_single b (fun b₂ _ hb₂ ↦ by simp [hb₂]) (by simp)]
              simp
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₂ _ ↦ (Finset.sum_mul ..).symm
      exact hρ.dotProduct_mulVec_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          hρ.dotProduct_mulVec_nonneg (slice m₀ b)).mp hsum m₀ (Finset.mem_univ m₀))
    have hv_sum : v = ∑ m₀ : n_M, slice m₀ m₀ := by
      ext ⟨a, m⟩
      simp only [Finset.sum_apply, slice]
      rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [hm'.symm]) (by simp)]
      simp
    rw [hv_sum, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun m₀ _ ↦ hslice_zero m₀
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, coherentInformation_def,
    Matrix.cfc_kronecker_one, ← Matrix.trace_partialTraceRight (ρ_AM * _),
    Matrix.partialTraceRight_mul_kronecker_one,
    hρ.partialTraceRight.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    EReal.coe_eq_coe_iff]
  ring

/-- **Data Processing Inequality for Coherent Information**: applying a quantum channel `Λ` to the
target subsystem `A` does not increase coherent information `I^{coh}(M ⟩ A)`:
`coherentInformation (tensorIdRight n_M Λ ρ_AM) ≤ coherentInformation ρ_AM`. -/
theorem IsQuantumChannel.coherentInformation_tensorIdRight_le {n₁ n₂ n_M : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n_M] [DecidableEq n_M]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ)
    {ρ_AM : Matrix (n₁ × n_M) (n₁ × n_M) ℂ} (hρ : ρ_AM.IsDensityMatrix) :
    coherentInformation (QuantumInformation.tensorIdRight n_M Λ ρ_AM) ≤
      coherentInformation ρ_AM := by
  have hle := (hΛ.tensorIdRight n_M).relativeEntropy_le hρ.posSemidef
    (hρ.posSemidef.partialTraceRight.kronecker PosSemidef.one)
  rw [tensorIdRight_kronecker, ← partialTraceRight_tensorIdRight n_M Λ ρ_AM,
    relativeEntropy_partialTraceRight_kronecker_one
      ((hΛ.tensorIdRight n_M).posSemidef hρ.posSemidef),
    relativeEntropy_partialTraceRight_kronecker_one hρ.posSemidef, EReal.coe_le_coe_iff] at hle
  exact hle

/-- **Data Processing Inequality for Quantum Mutual Information (Left Subsystem)**: applying a
quantum channel `Λ` to the left subsystem does not increase quantum mutual information. -/
theorem IsQuantumChannel.quantumMutualInformation_tensorIdRight_le {n₁ n₂ n_M : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n_M] [DecidableEq n_M]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ)
    {ρ_AM : Matrix (n₁ × n_M) (n₁ × n_M) ℂ} (hρ : ρ_AM.IsDensityMatrix) :
    quantumMutualInformation (QuantumInformation.tensorIdRight n_M Λ ρ_AM) ≤
      quantumMutualInformation ρ_AM := by
  have hcoh := hΛ.coherentInformation_tensorIdRight_le hρ
  rw [quantumMutualInformation_def, quantumMutualInformation_def,
    hΛ.partialTraceLeft_tensorIdRight n_M ρ_AM]
  rw [coherentInformation_def, coherentInformation_def] at hcoh
  linarith

private theorem quantumMutualInformation_submatrix_prodComm {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    quantumMutualInformation (M.submatrix (Equiv.prodComm β α) (Equiv.prodComm β α)) =
      quantumMutualInformation M := by
  have hptr1 : (M.submatrix (Equiv.prodComm β α) (Equiv.prodComm β α)).partialTraceRight =
      M.partialTraceLeft := by
    ext i j; simp [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  have hptr2 : (M.submatrix (Equiv.prodComm β α) (Equiv.prodComm β α)).partialTraceLeft =
      M.partialTraceRight := by
    ext i j; simp [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  rw [quantumMutualInformation_def, quantumMutualInformation_def, hptr1, hptr2,
    Matrix.vonNeumannEntropy_submatrix_equiv]
  ring

/-- **Data Processing Inequality for Quantum Mutual Information (Right Subsystem / `blockLift`)**:
applying `blockLift k Λ` (`id_k ⊗ Λ`) does not increase quantum mutual information. -/
theorem IsQuantumChannel.quantumMutualInformation_blockLift_le {k n₁ n₂ : Type*}
    [Fintype k] [DecidableEq k] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ)
    {ρ : Matrix (k × n₁) (k × n₁) ℂ} (hρ : ρ.IsDensityMatrix) :
    quantumMutualInformation (blockLift k Λ ρ) ≤ quantumMutualInformation ρ := by
  let e₁ : n₁ × k ≃ k × n₁ := Equiv.prodComm n₁ k
  let e₂ : k × n₂ ≃ n₂ × k := Equiv.prodComm k n₂
  have hlift : blockLift k Λ ρ =
      (QuantumInformation.tensorIdRight k Λ (ρ.submatrix e₁ e₁)).submatrix e₂ e₂ := by
    ext ⟨a, i₂⟩ ⟨b, j₂⟩
    simp [blockLift_apply, QuantumInformation.tensorIdRight_apply, e₁, e₂]
  have h2 := quantumMutualInformation_submatrix_prodComm (QuantumInformation.tensorIdRight k Λ
    (ρ.submatrix (Equiv.prodComm n₁ k) (Equiv.prodComm n₁ k)))
  have h1 := quantumMutualInformation_submatrix_prodComm ρ
  dsimp only [e₁, e₂] at hlift
  rw [hlift, h2, ← h1]
  exact hΛ.quantumMutualInformation_tensorIdRight_le
    ((isDensityMatrix_submatrix_equiv (Equiv.prodComm n₁ k)).mpr hρ)

end MultipartiteMeasures

/-! ### Section 2: Unital Channels and Lüders Entropy Monotonicity -/

section UnitalEntropy

/-- Every unital quantum channel `Λ` (`Λ 1 = 1`) does not decrease the von Neumann entropy of a
density matrix `ρ`. -/
theorem IsQuantumChannel.vonNeumannEntropy_le_of_unital {n : Type*}
    [Fintype n] [DecidableEq n]
    {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΛ : IsQuantumChannel Λ) (h1 : Λ 1 = 1)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ (Λ ρ).vonNeumannEntropy := by
  have : Nonempty n := hρ.nonempty
  let c : ℝ := (Fintype.card n : ℝ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let τ : Matrix n n ℂ := c • (1 : Matrix n n ℂ)
  have hτ : τ.PosSemidef := posDef_inv_card_smul_one.posSemidef
  have hΛτ : Λ τ = τ := by
    change Λ (c • (1 : Matrix n n ℂ)) = c • (1 : Matrix n n ℂ)
    rw [← Complex.coe_smul, map_smul, h1]
  have hdpi := hΛ.relativeEntropy_le hρ.posSemidef hτ
  rw [hΛτ, (hΛ.isDensityMatrix hρ).isHermitian.relativeEntropy_smul_one hc,
    hρ.isHermitian.relativeEntropy_smul_one hc, (hΛ.isDensityMatrix hρ).re_trace, hρ.re_trace,
    EReal.coe_le_coe_iff] at hdpi
  linarith

/-- The Lüders channel `luedersChannel A` of any sharp observable `A` is unital (`luedersChannel A
1 = 1`). -/
theorem IsSharpObservable.luedersChannel_one {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) :
    luedersChannel A 1 = 1 := by
  rw [hA.luedersChannel_apply]
  simp_rw [Matrix.mul_one, hA.mul_self, hA.isPOVM.sum_eq_one]

/-- Measuring a sharp observable `A` via its Lüders channel does not decrease von Neumann entropy:
`S(ρ) ≤ S(luedersChannel A ρ)`. -/
theorem IsSharpObservable.vonNeumannEntropy_le_luedersChannel {Ω n : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ (luedersChannel A ρ).vonNeumannEntropy :=
  hA.isQuantumChannel_luedersChannel.vonNeumannEntropy_le_of_unital hA.luedersChannel_one hρ

end UnitalEntropy

/-! ### Section 3: Classical-Quantum States and the Holevo Quantity -/

section HolevoBound

/-- Continuous functional calculus of a real diagonal matrix `Matrix.diagonal (fun x ↦ (d x : ℂ))`
applies `f` entrywise along the diagonal. -/
theorem cfc_diagonal_ofReal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : ℝ → ℝ) (d : Ω → ℝ) :
    cfc f (Matrix.diagonal fun x ↦ (d x : ℂ)) =
      Matrix.diagonal fun x ↦ (f (d x) : ℂ) := by
  let D : Matrix Ω Ω ℂ := Matrix.diagonal fun x ↦ (d x : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    simp only [D, conjTranspose_apply, diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  ext i j
  let ej : EuclideanSpace ℂ Ω := EuclideanSpace.single j (1 : ℂ)
  have hej : D.toEuclideanLin ej = (d j : ℂ) • ej := by
    ext k
    change (D *ᵥ ej.ofLp) k = (d j : ℂ) * ej.ofLp k
    simp only [D, Matrix.mulVec_diagonal, ej, EuclideanSpace.single, PiLp.single_apply]
    by_cases hk : k = j <;> simp [hk]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hej
  have hL : ((cfc f D).toEuclideanLin ej).ofLp i = cfc f D i j := by
    change (cfc f D *ᵥ ej.ofLp) i = cfc f D i j
    simp only [Matrix.mulVec, dotProduct, ej, EuclideanSpace.single, PiLp.single_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  have hR : ((f (d j) : ℂ) • ej).ofLp i = (Matrix.diagonal fun x ↦ (f (d x) : ℂ)) i j := by
    change (f (d j) : ℂ) * ej.ofLp i = (Matrix.diagonal fun x ↦ (f (d x) : ℂ)) i j
    simp only [ej, EuclideanSpace.single, PiLp.single_apply, diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  calc cfc f D i j = ((cfc f D).toEuclideanLin ej).ofLp i := hL.symm
    _ = ((f (d j) : ℂ) • ej).ofLp i := congrArg (fun v : EuclideanSpace ℂ Ω ↦ v.ofLp i) hcfc
    _ = (Matrix.diagonal fun x ↦ (f (d x) : ℂ)) i j := hR

/-- The von Neumann entropy of a real diagonal matrix `Matrix.diagonal (fun x ↦ (d x : ℂ))` equals
`∑ x, Real.negMulLog (d x)`. -/
theorem vonNeumannEntropy_diagonal_ofReal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (d : Ω → ℝ) :
    (Matrix.diagonal fun x ↦ (d x : ℂ)).vonNeumannEntropy = ∑ x, Real.negMulLog (d x) := by
  rw [Matrix.vonNeumannEntropy_def, cfc_diagonal_ofReal, Matrix.trace_diagonal]
  simp

/-- The classical-quantum block matrix `cqState p ρ = ∑ x, p x • (|x⟩⟨x| ⊗ ρ x)` indexed by
`Ω × n`. -/
def cqState {Ω n : Type*} [DecidableEq Ω] (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) :
    Matrix (Ω × n) (Ω × n) ℂ :=
  Matrix.of fun a b ↦ if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) * ρ a.1 a.2 b.2 else 0

theorem cqState_def {Ω n : Type*} [DecidableEq Ω] (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) :
    cqState p ρ =
      Matrix.of fun a b ↦ if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) * ρ a.1 a.2 b.2 else 0 := by rfl

@[simp, grind =]
theorem cqState_apply {Ω n : Type*} [DecidableEq Ω] (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ)
    (a b : Ω × n) :
    cqState p ρ a b = if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) * ρ a.1 a.2 b.2 else 0 := by rfl

/-- Kronecker-sum expansion of `cqState p ρ`:
`cqState p ρ = ∑ x, p x • (Matrix.single x x 1 ⊗ₖ ρ x)`. -/
theorem cqState_eq_sum_single_kronecker {Ω n : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) :
    cqState p ρ = ∑ x : Ω, p x • (Matrix.single x x (1 : ℂ) ⊗ₖ ρ x) := by
  ext ⟨x₁, i⟩ ⟨x₂, j⟩
  simp only [cqState_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    Matrix.single_apply, Complex.real_smul]
  by_cases h12 : x₁ = x₂
  · subst h12
    rw [Finset.sum_eq_single x₁ (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp
  · have hzero : (∑ x : Ω, (p x : ℂ) *
        ((if x = x₁ ∧ x = x₂ then (1 : ℂ) else 0) * ρ x i j)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hx : x = x₁
        · subst hx; simp [h12]
        · simp [hx]
    simpa [h12] using hzero.symm

@[simp, grind =]
theorem partialTraceLeft_cqState {Ω n : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) :
    (cqState p ρ).partialTraceLeft = ∑ x : Ω, p x • ρ x := by
  ext i j
  simp [Matrix.partialTraceLeft_apply, cqState_apply, Matrix.sum_apply, Complex.real_smul]

theorem partialTraceRight_cqState {Ω n : Type*} [DecidableEq Ω] [Fintype n]
    (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) :
    (cqState p ρ).partialTraceRight = Matrix.diagonal fun x ↦ (p x : ℂ) * (ρ x).trace := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.partialTraceRight_apply, cqState_apply, Matrix.trace, Finset.mul_sum]
  · simp [Matrix.partialTraceRight_apply, cqState_apply, hxy]

@[simp, grind =]
theorem partialTraceRight_cqState_of_trace_eq_one {Ω n : Type*} [DecidableEq Ω] [Fintype n]
    (p : Ω → ℝ) {ρ : Ω → Matrix n n ℂ} (htr : ∀ x, (ρ x).trace = 1) :
    (cqState p ρ).partialTraceRight = Matrix.diagonal fun x ↦ (p x : ℂ) := by
  rw [partialTraceRight_cqState]
  ext x y
  simp [htr]

/-- `cqState p ρ` is Hermitian whenever each `ρ x` is Hermitian. -/
theorem isHermitian_cqState {Ω n : Type*} [DecidableEq Ω] {p : Ω → ℝ} {ρ : Ω → Matrix n n ℂ}
    (hρ : ∀ x, (ρ x).IsHermitian) : (cqState p ρ).IsHermitian := by
  ext ⟨x₁, i⟩ ⟨x₂, j⟩
  simp only [conjTranspose_apply, cqState_apply]
  by_cases h : x₁ = x₂
  · subst h
    have hij := congrFun₂ (hρ x₁).eq i j
    simpa [conjTranspose_apply] using congrArg (fun z : ℂ ↦ (p x₁ : ℂ) * z) hij
  · simp [h, Ne.symm h]

/-- `cqState p ρ` is positive semidefinite when `0 ≤ p x` and each `ρ x` is positive semidefinite.
-/
theorem posSemidef_cqState {Ω n : Type*} [Finite Ω] [DecidableEq Ω] [Finite n]
    {p : Ω → ℝ} {ρ : Ω → Matrix n n ℂ} (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef) :
    (cqState p ρ).PosSemidef := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : Fintype n := Fintype.ofFinite n
  rw [cqState_eq_sum_single_kronecker]
  refine posSemidef_sum _ fun x _ ↦ PosSemidef.smul ?_ (hp x)
  have hsingle : (Matrix.single x x (1 : ℂ)).PosSemidef := by
    let e : Ω → ℂ := fun y ↦ if y = x then 1 else 0
    have he : Matrix.single x x (1 : ℂ) = vecMulVec e (star e) := by
      ext a b
      simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, e]
      by_cases ha : a = x <;> by_cases hb : b = x
      · subst ha; subst hb; simp
      · subst ha; simp [hb, Ne.symm hb]
      · subst hb; simp [ha, Ne.symm ha]
      · simp [ha, hb, Ne.symm ha]
    rw [he]
    exact posSemidef_vecMulVec_self_star e
  exact hsingle.kronecker (hρ x)

/-- Trace of `cqState p ρ`: `Tr(cqState p ρ) = ∑ x, p x * Tr(ρ x)`. -/
theorem trace_cqState {Ω n : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype n]
    (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) :
    (cqState p ρ).trace = ∑ x : Ω, (p x : ℂ) * (ρ x).trace := by
  rw [← Matrix.trace_partialTraceRight, partialTraceRight_cqState, Matrix.trace_diagonal]

/-- `cqState p ρ` is a density matrix whenever `p` is a probability distribution and each `ρ x` is a
density matrix. -/
theorem isDensityMatrix_cqState {Ω n : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype n]
    {p : Ω → ℝ} {ρ : Ω → Matrix n n ℂ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqState p ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_cqState hp fun x ↦ (hρ x).posSemidef, ?_⟩
  rw [trace_cqState]
  simp_rw [fun x ↦ (hρ x).trace, mul_one, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]

@[simp, grind =]
theorem blockLift_cqState {Ω n₁ n₂ : Type*} [DecidableEq Ω]
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (p : Ω → ℝ) (ρ : Ω → Matrix n₁ n₁ ℂ) :
    blockLift Ω Λ (cqState p ρ) = cqState p fun x ↦ Λ (ρ x) := by
  ext ⟨x₁, i₂⟩ ⟨x₂, j₂⟩
  simp only [blockLift_apply, cqState_apply]
  by_cases h : x₁ = x₂
  · subst h
    have hblk : (Matrix.of fun i j ↦ ((p x₁ : ℝ) : ℂ) * ρ x₁ i j) = (p x₁ : ℂ) • ρ x₁ := by
      ext i j; simp
    simp only [↓reduceIte, hblk, map_smul, Matrix.smul_apply, smul_eq_mul]
  · have hblk : (Matrix.of fun _ _ : n₁ ↦ (0 : ℂ)) = 0 := by ext; rfl
    simp [h, hblk]

/-- Exact von Neumann entropy formula for a classical-quantum block state:
`S(cqState p ρ) = ∑ x, (p x * S(ρ x) + negMulLog (p x) * Re Tr(ρ x))`. -/
theorem vonNeumannEntropy_cqState {Ω n : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype n] [DecidableEq n] {p : Ω → ℝ} {ρ : Ω → Matrix n n ℂ}
    (hρ : ∀ x, (ρ x).IsHermitian) :
    (cqState p ρ).vonNeumannEntropy =
      ∑ x : Ω, (p x * (ρ x).vonNeumannEntropy + Real.negMulLog (p x) * (ρ x).trace.re) := by
  let W (x : Ω) : Matrix (Ω × n) n ℂ := Matrix.of fun a i ↦ if a.1 = x ∧ a.2 = i then 1 else 0
  have hW_iso (x : Ω) : (W x)ᴴ * W x = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun y _ hy ↦ Finset.sum_eq_zero fun k _ ↦ by
      simp [hy]) (by simp)]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
    by_cases hij : i = j <;> simp [hij]
  have hW_sum : ∑ x : Ω, W x * (W x)ᴴ = 1 := by
    ext ⟨x₁, i⟩ ⟨x₂, j⟩
    simp only [W, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h12 : x₁ = x₂
    · subst h12
      rw [Finset.sum_eq_single x₁ (fun x _ hx ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [hx.symm]) (by simp)]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
        simp
      · have hzero : (∑ k : n, (if i = k then (1 : ℂ) else 0) *
            star (if j = k then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            by_cases hik : i = k
            · subst hik; simp [Ne.symm hij]
            · simp [hik]
        simp [hij]
    · have hzero : (∑ x : Ω, ∑ k : n, (if x₁ = x ∧ i = k then (1 : ℂ) else 0) *
          star (if x₂ = x ∧ j = k then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          by_cases hx1 : x₁ = x
          · subst hx1; simp [Ne.symm h12]
          · simp [hx1]
      simpa [h12] using hzero
  have hint (x : Ω) : cqState p ρ * W x = W x * (p x • ρ x) := by
    ext ⟨y, i⟩ j
    simp only [W, Matrix.mul_apply, Fintype.sum_prod_type, cqState_apply, Matrix.of_apply,
      Matrix.smul_apply, Complex.real_smul]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y (fun z _ hz ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [hz]) (by simp)]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      simp
    · have hL : (∑ z : Ω, ∑ k : n, (if y = z then (p y : ℂ) * ρ y i k else 0) *
          if z = x ∧ k = j then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          by_cases hyz : y = z
          · subst hyz; simp [hyx]
          · simp [hyz]
      have hR : (∑ k : n, (if y = x ∧ i = k then (1 : ℂ) else 0) * ((p x : ℂ) * ρ x k j)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hyx]
      rw [hL, hR]
  have hcq_herm : (cqState p ρ).IsHermitian := isHermitian_cqState hρ
  have hcfc : cfc Real.negMulLog (cqState p ρ) =
      ∑ x : Ω, W x * cfc Real.negMulLog (p x • ρ x) * (W x)ᴴ := by
    have hmul : ∀ x : Ω, cfc Real.negMulLog (cqState p ρ) * W x * (W x)ᴴ =
        W x * cfc Real.negMulLog (p x • ρ x) * (W x)ᴴ := fun x ↦ by
      have hpx : (p x • ρ x).IsHermitian := (hρ x).smul (IsSelfAdjoint.all _)
      rw [hcq_herm.cfc_mul_eq_mul_cfc hpx (hint x) Real.negMulLog]
    calc cfc Real.negMulLog (cqState p ρ)
        = cfc Real.negMulLog (cqState p ρ) * ∑ x : Ω, W x * (W x)ᴴ := by
          rw [hW_sum, Matrix.mul_one]
      _ = ∑ x : Ω, cfc Real.negMulLog (cqState p ρ) * W x * (W x)ᴴ := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by simp only [Matrix.mul_assoc]
      _ = ∑ x : Ω, W x * cfc Real.negMulLog (p x • ρ x) * (W x)ᴴ :=
          Finset.sum_congr rfl fun x _ ↦ hmul x
  have hent_sum : (cqState p ρ).vonNeumannEntropy = ∑ x : Ω, (p x • ρ x).vonNeumannEntropy := by
    rw [Matrix.vonNeumannEntropy_def, hcfc, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.trace_conj_of_conjTranspose_mul_self (hW_iso x), ← Matrix.vonNeumannEntropy_def]
  rw [hent_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simpa only [RCLike.re_eq_complex_re] using (hρ x).vonNeumannEntropy_smul (p x)

/-- The Holevo `χ` quantity `χ(p, ρ) = S(∑ x, p x • ρ x) - ∑ x, p x * S(ρ x)` of an ensemble. -/
def holevoQuantity {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) : ℝ :=
  (∑ x, p x • ρ x).vonNeumannEntropy - ∑ x, p x * (ρ x).vonNeumannEntropy

theorem holevoQuantity_def {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (p : Ω → ℝ) (ρ : Ω → Matrix n n ℂ) :
    holevoQuantity p ρ =
      (∑ x, p x • ρ x).vonNeumannEntropy - ∑ x, p x * (ρ x).vonNeumannEntropy := by rfl

/-- The Holevo quantity equals the quantum mutual information of the associated classical-quantum
state `cqState p ρ`. -/
theorem holevoQuantity_eq_quantumMutualInformation {Ω n : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype n] [DecidableEq n]
    (p : Ω → ℝ) {ρ : Ω → Matrix n n ℂ}
    (hHerm : ∀ x, (ρ x).IsHermitian) (htr : ∀ x, (ρ x).trace = 1) :
    holevoQuantity p ρ = quantumMutualInformation (cqState p ρ) := by
  rw [holevoQuantity_def, quantumMutualInformation_def,
    partialTraceRight_cqState_of_trace_eq_one p htr, partialTraceLeft_cqState,
    vonNeumannEntropy_diagonal_ofReal, vonNeumannEntropy_cqState hHerm]
  have htr_re (x : Ω) : (ρ x).trace.re = 1 := by rw [htr x, Complex.one_re]
  simp_rw [htr_re, mul_one, Finset.sum_add_distrib]
  ring

/-- Nonnegativity of the Holevo quantity for every convex ensemble of positive semidefinite
operators. -/
theorem holevoQuantity_nonneg {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    {p : Ω → ℝ} {ρ : Ω → Matrix n n ℂ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hρ : ∀ x, (ρ x).PosSemidef) :
    0 ≤ holevoQuantity p ρ := by
  rw [holevoQuantity_def]
  exact sub_nonneg.mpr
    (Matrix.sum_mul_vonNeumannEntropy_le Finset.univ (fun x _ ↦ hp x) hp1 fun x _ ↦ hρ x)

/-- **Data Processing Inequality for the Holevo Quantity**: post-processing an ensemble of density
matrices by a quantum channel `Λ` cannot increase its Holevo information. -/
theorem IsQuantumChannel.holevoQuantity_le {Ω n₁ n₂ : Type*}
    [Fintype Ω] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ)
    {p : Ω → ℝ} {ρ : Ω → Matrix n₁ n₁ ℂ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    holevoQuantity p (fun x ↦ Λ (ρ x)) ≤ holevoQuantity p ρ := by
  classical
  have hcq : (cqState p ρ).IsDensityMatrix := isDensityMatrix_cqState hp hp1 hρ
  have hdpi := hΛ.quantumMutualInformation_blockLift_le hcq
  rw [blockLift_cqState,
    ← holevoQuantity_eq_quantumMutualInformation p
      (fun x ↦ (hΛ.isDensityMatrix (hρ x)).isHermitian)
      (fun x ↦ (hΛ.isDensityMatrix (hρ x)).trace),
    ← holevoQuantity_eq_quantumMutualInformation p
      (fun x ↦ (hρ x).isHermitian) (fun x ↦ (hρ x).trace)] at hdpi
  exact hdpi

end HolevoBound

/-! ### Section 4: Tripartite Quantum Conditional Mutual Information -/

section ConditionalMutualInformation

/-- Partial trace over the middle subsystem `n₂` of a tripartite matrix
`ρ : Matrix (n₁ × (n₂ × n₃)) (n₁ × (n₂ × n₃)) R`. -/
def partialTraceMiddle {R n₁ n₂ n₃ : Type*} [AddCommMonoid R] [Fintype n₂]
    (ρ : Matrix (n₁ × (n₂ × n₃)) (n₁ × (n₂ × n₃)) R) : Matrix (n₁ × n₃) (n₁ × n₃) R :=
  Matrix.of fun p q ↦ ∑ b : n₂, ρ (p.1, (b, p.2)) (q.1, (b, q.2))

theorem partialTraceMiddle_def {R n₁ n₂ n₃ : Type*} [AddCommMonoid R] [Fintype n₂]
    (ρ : Matrix (n₁ × (n₂ × n₃)) (n₁ × (n₂ × n₃)) R) :
    partialTraceMiddle ρ =
      Matrix.of fun p q ↦ ∑ b : n₂, ρ (p.1, (b, p.2)) (q.1, (b, q.2)) := by rfl

@[simp, grind =]
theorem partialTraceMiddle_apply {R n₁ n₂ n₃ : Type*} [AddCommMonoid R] [Fintype n₂]
    (ρ : Matrix (n₁ × (n₂ × n₃)) (n₁ × (n₂ × n₃)) R) (p q : n₁ × n₃) :
    partialTraceMiddle ρ p q = ∑ b : n₂, ρ (p.1, (b, p.2)) (q.1, (b, q.2)) := by rfl

@[simp, grind =]
theorem partialTraceMiddle_cqState {Ω n_A n_M : Type*} [DecidableEq Ω] [Fintype n_A]
    (p : Ω → ℝ) (ρ : Ω → Matrix (n_A × n_M) (n_A × n_M) ℂ) :
    partialTraceMiddle (cqState p ρ) = cqState p fun x ↦ (ρ x).partialTraceLeft := by
  ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
  simp only [partialTraceMiddle_apply, cqState_apply]
  by_cases h : x₁ = x₂
  · subst h
    simp only [↓reduceIte, Matrix.partialTraceLeft_apply, Finset.mul_sum]
  · simp [h]

/-- Tripartite quantum conditional mutual information
`I(A : B | C)_ρ = S(ρ_{AC}) + S(ρ_{BC}) - S(ρ_C) - S(ρ_{ABC})`
for `ρ : Matrix (n_A × (n_B × n_C)) (n_A × (n_B × n_C)) ℂ`. -/
def quantumConditionalMutualInformation {n_A n_B n_C : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    [Fintype n_C] [DecidableEq n_C]
    (ρ : Matrix (n_A × (n_B × n_C)) (n_A × (n_B × n_C)) ℂ) : ℝ :=
  (partialTraceMiddle ρ).vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
    ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy - ρ.vonNeumannEntropy

theorem quantumConditionalMutualInformation_def {n_A n_B n_C : Type*}
    [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    [Fintype n_C] [DecidableEq n_C]
    (ρ : Matrix (n_A × (n_B × n_C)) (n_A × (n_B × n_C)) ℂ) :
    quantumConditionalMutualInformation ρ =
      (partialTraceMiddle ρ).vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy - ρ.vonNeumannEntropy := by rfl

/-- Tripartite quantum conditional mutual information vanishes on completely factorized product
density matrices `ρ_A ⊗ₖ (ρ_B ⊗ₖ ρ_C)`. -/
theorem quantumConditionalMutualInformation_kronecker_of_isDensityMatrix
    {n_A n_B n_C : Type*} [Fintype n_A] [DecidableEq n_A] [Fintype n_B] [DecidableEq n_B]
    [Fintype n_C] [DecidableEq n_C]
    {ρ_A : Matrix n_A n_A ℂ} {ρ_B : Matrix n_B n_B ℂ} {ρ_C : Matrix n_C n_C ℂ}
    (hA : ρ_A.IsDensityMatrix) (hB : ρ_B.IsDensityMatrix) (hC : ρ_C.IsDensityMatrix) :
    quantumConditionalMutualInformation (ρ_A ⊗ₖ (ρ_B ⊗ₖ ρ_C)) = 0 := by
  have hmid : partialTraceMiddle (ρ_A ⊗ₖ (ρ_B ⊗ₖ ρ_C)) = ρ_A ⊗ₖ ρ_C := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [partialTraceMiddle_apply, kroneckerMap_apply]
    calc ∑ b : n_B, ρ_A a₁ a₂ * (ρ_B b b * ρ_C c₁ c₂)
        = ρ_A a₁ a₂ * ((∑ b : n_B, ρ_B b b) * ρ_C c₁ c₂) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ρ_A a₁ a₂ * ρ_C c₁ c₂ := by
          have htr : ∑ b : n_B, ρ_B b b = 1 := hB.trace
          rw [htr, one_mul]
  have hBC : (ρ_A ⊗ₖ (ρ_B ⊗ₖ ρ_C)).partialTraceLeft = ρ_B ⊗ₖ ρ_C := by
    rw [Matrix.partialTraceLeft_kronecker, hA.trace, one_smul]
  have hC' : (ρ_A ⊗ₖ (ρ_B ⊗ₖ ρ_C)).partialTraceLeft.partialTraceLeft = ρ_C := by
    rw [hBC, Matrix.partialTraceLeft_kronecker, hB.trace, one_smul]
  have hBC_dm : (ρ_B ⊗ₖ ρ_C).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    exact ⟨hB.posSemidef.kronecker hC.posSemidef, by rw [Matrix.trace_kronecker, hB.trace, hC.trace,
      mul_one]⟩
  rw [quantumConditionalMutualInformation_def, hmid, hC', hBC,
    vonNeumannEntropy_kronecker_of_isDensityMatrix hA hC,
    vonNeumannEntropy_kronecker_of_isDensityMatrix hB hC,
    vonNeumannEntropy_kronecker_of_isDensityMatrix hA hBC_dm,
    vonNeumannEntropy_kronecker_of_isDensityMatrix hB hC]
  ring

/-- Difference of tripartite conditional mutual information under a local channel `Λ ⊗ id_{n_M}`
acting on the middle subsystem of a classical-quantum state `cqState p ρ_AM`: the classical-memory
marginal terms `S(ρ_{CM})` and `S(ρ_M)` cancel identically. -/
theorem quantumConditionalMutualInformation_cqState_sub_tensorIdRight
    {Ω n₁ n₂ n_M : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n_M] [DecidableEq n_M]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ)
    (p : Ω → ℝ) {ρ_AM : Ω → Matrix (n₁ × n_M) (n₁ × n_M) ℂ}
    (hHerm : ∀ x, (ρ_AM x).IsHermitian) :
    quantumConditionalMutualInformation (cqState p ρ_AM) -
        quantumConditionalMutualInformation
          (cqState p fun x ↦ tensorIdRight n_M Λ (ρ_AM x)) =
      (∑ x, p x • ρ_AM x).vonNeumannEntropy -
        (∑ x, p x • tensorIdRight n_M Λ (ρ_AM x)).vonNeumannEntropy +
        ∑ x, p x * (tensorIdRight n_M Λ (ρ_AM x)).vonNeumannEntropy -
        ∑ x, p x * (ρ_AM x).vonNeumannEntropy := by
  have hHerm' (x : Ω) : (tensorIdRight n_M Λ (ρ_AM x)).IsHermitian :=
    (hΛ.tensorIdRight n_M).isHermitian (hHerm x)
  have htr' (x : Ω) : (tensorIdRight n_M Λ (ρ_AM x)).trace = (ρ_AM x).trace :=
    (hΛ.tensorIdRight n_M).trace_eq (ρ_AM x)
  have hL_eq (x : Ω) : (tensorIdRight n_M Λ (ρ_AM x)).partialTraceLeft =
      (ρ_AM x).partialTraceLeft :=
    hΛ.partialTraceLeft_tensorIdRight n_M (ρ_AM x)
  have hmid_eq :
      partialTraceMiddle (cqState p fun x ↦ tensorIdRight n_M Λ (ρ_AM x)) =
        partialTraceMiddle (cqState p ρ_AM) := by
    simp only [partialTraceMiddle_cqState, hL_eq]
  have hM_eq :
      (cqState p fun x ↦ tensorIdRight n_M Λ (ρ_AM x)).partialTraceLeft.partialTraceLeft =
        (cqState p ρ_AM).partialTraceLeft.partialTraceLeft := by
    rw [partialTraceLeft_cqState, partialTraceLeft_cqState]
    ext m₁ m₂
    simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul]
    calc ∑ i : n₂, ∑ x : Ω, (p x : ℂ) * tensorIdRight n_M Λ (ρ_AM x) (i, m₁) (i, m₂)
        = ∑ x : Ω, ∑ i : n₂, (p x : ℂ) * tensorIdRight n_M Λ (ρ_AM x) (i, m₁) (i, m₂) :=
          Finset.sum_comm
      _ = ∑ x : Ω, ∑ j : n₁, (p x : ℂ) * ρ_AM x (j, m₁) (j, m₂) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          simpa only [Matrix.partialTraceLeft_apply] using congrFun₂ (hL_eq x) m₁ m₂
      _ = ∑ j : n₁, ∑ x : Ω, (p x : ℂ) * ρ_AM x (j, m₁) (j, m₂) := Finset.sum_comm
  rw [quantumConditionalMutualInformation_def, quantumConditionalMutualInformation_def,
    hmid_eq, hM_eq, partialTraceLeft_cqState, partialTraceLeft_cqState,
    vonNeumannEntropy_cqState hHerm, vonNeumannEntropy_cqState hHerm']
  simp_rw [htr', Finset.sum_add_distrib]
  ring

end ConditionalMutualInformation

end QuantumInformation
