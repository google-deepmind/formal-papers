module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Finite-Dimensional Quantum Measurement Models and Quantum Instruments

This module develops finite-dimensional quantum measurement models, their induced Born-rule
observables and average post-measurement channels, quantum instruments (families of completely
positive maps summing to a quantum channel), observable-instrument compatibility, post-processing
composition of instruments, Lüders-root measurement-model instruments, and Ozawa's dilation
theorem realizing every compatible instrument on a finite-dimensional system via an ancilla state,
a joint unitary evolution, and a sharp ancilla pointer observable.

## Main declarations

- `QuantumInformation.IsMeasurementModel`, `QuantumInformation.measurementModelObservable`,
  `QuantumInformation.trace_mul_measurementModelObservable`,
  `QuantumInformation.IsMeasurementModel.isPOVM_measurementModelObservable`,
  `QuantumInformation.measurementModelChannel`,
  `QuantumInformation.IsMeasurementModel.isQuantumChannel_measurementModelChannel`.
- `QuantumInformation.instrumentChannel`, `QuantumInformation.IsQuantumInstrument`,
  `QuantumInformation.IsQuantumInstrument.posSemidef`,
  `QuantumInformation.IsQuantumInstrument.re_trace_le`,
  `QuantumInformation.IsCompatibleInstrument`,
  `QuantumInformation.IsCompatibleInstrument.re_trace_eq`,
  `QuantumInformation.compatibleInstruments`.
- `QuantumInformation.composeInstrument`,
  `QuantumInformation.instrumentChannel_composeInstrument`,
  `QuantumInformation.IsCompatibleInstrument.composeInstrument`,
  `QuantumInformation.composeInstrument_apply_eq_trace_smul`.
- `QuantumInformation.measurementModelInstrument`,
  `QuantumInformation.trace_measurementModelInstrument`,
  `QuantumInformation.instrumentChannel_measurementModelInstrument`,
  `QuantumInformation.IsMeasurementModel.isCompatibleInstrument_measurementModelInstrument`,
  `QuantumInformation.IsCompatibleInstrument.exists_isMeasurementModel_eq`,
  `QuantumInformation.IsCompatibleInstrument.exists_isMeasurementModel_trace_eq`.

## References

* Arindam Mitra, Gautam Sharma, Sibasish Ghosh, *Information leak and incompatibility of
  physical context: A modified approach*, arXiv:2102.07732 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace QuantumInformation

/-! ### Private Matrix and Functional-Calculus Helpers -/

private lemma matrix_eq_of_trace_mul_eq {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (h : ∀ ρ : Matrix n n ℂ, (ρ * A).trace = (ρ * B).trace) : A = B := by
  classical
  ext i j
  have hij := h (Matrix.single j i 1)
  have hsingle (M : Matrix n n ℂ) : (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
      (by simp), Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simp
  rwa [hsingle A, hsingle B] at hij

private lemma cfc_sqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} : (cfc Real.sqrt M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt M)

private lemma cfc_sqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : cfc Real.sqrt M * cfc Real.sqrt M = M := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ M) := M.finite_real_spectrum.continuousOn _
  rw [← cfc_mul Real.sqrt Real.sqrt M hcont hcont]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) M = cfc (fun x : ℝ ↦ x) M :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt
      (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hM) hx)
  rw [hcongr, cfc_id' ℝ M hM.1.isSelfAdjoint]

private lemma cfc_sqrt_eq_self_of_isIdempotent {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP_herm : P.IsHermitian) (hP_idem : P * P = P) : cfc Real.sqrt P = P := by
  have hspec : spectrum ℝ P ⊆ {0, 1} := IsIdempotentElem.spectrum_subset ℝ hP_idem
  have hcongr : cfc Real.sqrt P = cfc (fun t : ℝ ↦ t) P := by
    refine cfc_congr fun t ht ↦ ?_
    rcases hspec ht with rfl | rfl <;> simp
  rw [hcongr, cfc_id' ℝ P hP_herm.isSelfAdjoint]

private lemma one_kronecker_sum {Ω n n_a : Type*} [Fintype Ω] [DecidableEq n]
    (A' : Ω → Matrix n_a n_a ℂ) :
    ∑ x : Ω, ((1 : Matrix n n ℂ) ⊗ₖ A' x) = (1 : Matrix n n ℂ) ⊗ₖ ∑ x : Ω, A' x := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

private lemma partialTraceRight_one_kronecker_mul_mul_one_kronecker
    {n n_a : Type*} [Fintype n] [DecidableEq n] [Fintype n_a]
    {B : Matrix n_a n_a ℂ} (Y : Matrix (n × n_a) (n × n_a) ℂ) :
    (((1 : Matrix n n ℂ) ⊗ₖ B) * Y * ((1 : Matrix n n ℂ) ⊗ₖ B)).partialTraceRight =
      (Y * ((1 : Matrix n n ℂ) ⊗ₖ (B * B))).partialTraceRight := by
  classical
  apply matrix_eq_of_trace_mul_eq; intro ρ
  rw [← Matrix.partialTraceRight_kronecker_one_mul, Matrix.trace_partialTraceRight,
    ← Matrix.partialTraceRight_kronecker_one_mul, Matrix.trace_partialTraceRight]
  have hcomm : Commute (ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ B) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  calc ((ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)) *
          (((1 : Matrix n n ℂ) ⊗ₖ B) * Y * ((1 : Matrix n n ℂ) ⊗ₖ B))).trace
      = (((1 : Matrix n n ℂ) ⊗ₖ B) * ((ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)) * Y) *
          ((1 : Matrix n n ℂ) ⊗ₖ B)).trace := by simp only [← Matrix.mul_assoc, hcomm.eq]
    _ = ((ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)) * Y *
          (((1 : Matrix n n ℂ) ⊗ₖ B) * ((1 : Matrix n n ℂ) ⊗ₖ B))).trace := by
          simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm ((1 : Matrix n n ℂ) ⊗ₖ B)]
          simp only [Matrix.mul_assoc]
    _ = ((ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)) * (Y * ((1 : Matrix n n ℂ) ⊗ₖ (B * B)))).trace := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]

/-! ### Quantum Measurement Models -/

section ModelObservableAndChannel

variable {n n_a Ω : Type*}

/-- The system observable `A(x) = Tr_a[Uᴴ (1 ⊗ A'(x)) U (1 ⊗ σ_a)]` induced by a measurement
model `(σ_a, U, A')`. -/
def measurementModelObservable [Fintype n] [DecidableEq n] [Fintype n_a]
    (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ)
    (A' : Ω → Matrix n_a n_a ℂ) (x : Ω) : Matrix n n ℂ :=
  (Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U * ((1 : Matrix n n ℂ) ⊗ₖ σ_a)).partialTraceRight

theorem measurementModelObservable_def [Fintype n] [DecidableEq n] [Fintype n_a]
    (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ) (A' : Ω → Matrix n_a n_a ℂ) :
    measurementModelObservable σ_a U A' = fun x ↦
      (Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U *
        ((1 : Matrix n n ℂ) ⊗ₖ σ_a)).partialTraceRight := by
  rfl

@[simp, grind =] theorem measurementModelObservable_apply [Fintype n] [DecidableEq n]
    [Fintype n_a] (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ)
    (A' : Ω → Matrix n_a n_a ℂ) (x : Ω) :
    measurementModelObservable σ_a U A' x =
      (Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U *
        ((1 : Matrix n n ℂ) ⊗ₖ σ_a)).partialTraceRight := by
  rfl

/-- Born-rule trace identity for a measurement model:
`Tr[ρ A(x)] = Tr[U (ρ ⊗ σ_a) Uᴴ (1 ⊗ A'(x))]`. -/
theorem trace_mul_measurementModelObservable [Fintype n] [DecidableEq n] [Fintype n_a]
    (ρ : Matrix n n ℂ) (σ_a : Matrix n_a n_a ℂ)
    (U : Matrix (n × n_a) (n × n_a) ℂ) (A' : Ω → Matrix n_a n_a ℂ) (x : Ω) :
    (ρ * measurementModelObservable σ_a U A' x).trace =
      (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).trace := by
  classical
  rw [measurementModelObservable_apply, ← Matrix.partialTraceRight_kronecker_one_mul ρ,
    Matrix.trace_partialTraceRight]
  have h1 : ((ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)) *
      (Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U * ((1 : Matrix n n ℂ) ⊗ₖ σ_a))).trace =
      ((Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U) *
        (((1 : Matrix n n ℂ) ⊗ₖ σ_a) * (ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)))).trace := by
    rw [Matrix.trace_mul_comm (ρ ⊗ₖ (1 : Matrix n_a n_a ℂ)), Matrix.mul_assoc]
  rw [h1, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc (Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U * (ρ ⊗ₖ σ_a)).trace
      = (Uᴴ * (((1 : Matrix n n ℂ) ⊗ₖ A' x) * (U * (ρ ⊗ₖ σ_a)))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((((1 : Matrix n n ℂ) ⊗ₖ A' x) * (U * (ρ ⊗ₖ σ_a))) * Uᴴ).trace :=
          Matrix.trace_mul_comm Uᴴ _
    _ = ((1 : Matrix n n ℂ) ⊗ₖ A' x * (U * (ρ ⊗ₖ σ_a) * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).trace :=
          Matrix.trace_mul_comm ((1 : Matrix n n ℂ) ⊗ₖ A' x) _

/-- The average post-measurement channel `Λ(ρ) = Tr_a[U (ρ ⊗ σ_a) Uᴴ]` associated with an ancilla
state `σ_a` and joint evolution `U`. -/
def measurementModelChannel [Fintype n] [Fintype n_a]
    (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := (U * (ρ ⊗ₖ σ_a) * Uᴴ).partialTraceRight
  map_add' ρ₁ ρ₂ := by
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceRight_add]
  map_smul' c ρ := by
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceRight_smul,
      RingHom.id_apply]

theorem measurementModelChannel_def [Fintype n] [Fintype n_a]
    (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ) (ρ : Matrix n n ℂ) :
    measurementModelChannel σ_a U ρ = (U * (ρ ⊗ₖ σ_a) * Uᴴ).partialTraceRight := by rfl

@[simp, grind =] theorem measurementModelChannel_apply [Fintype n] [Fintype n_a]
    (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ) (ρ : Matrix n n ℂ) :
    measurementModelChannel σ_a U ρ = (U * (ρ ⊗ₖ σ_a) * Uᴴ).partialTraceRight := by rfl

private lemma isCPMap_measurementModelChannel
    [Fintype n] [Fintype n_a] {σ_a : Matrix n_a n_a ℂ} (hσ : σ_a.PosSemidef)
    (W : Matrix (n × n_a) (n × n_a) ℂ) :
    IsCPMap (measurementModelChannel σ_a W) := by
  classical
  set S : Matrix n_a n_a ℂ := cfc Real.sqrt σ_a
  have hS : S.IsHermitian := cfc_sqrt_isHermitian
  have hSS : S * S = σ_a := cfc_sqrt_mul_self hσ
  let E_r (r : n_a) : Matrix (n × n_a) n ℂ :=
    Matrix.of fun p j ↦ if p.1 = j then S p.2 r else 0
  let P_a (a : n_a) : Matrix n (n × n_a) ℂ :=
    Matrix.of fun i p ↦ if i = p.1 ∧ a = p.2 then 1 else 0
  have hkr (ρ : Matrix n n ℂ) : ρ ⊗ₖ σ_a = ∑ r : n_a, E_r r * ρ * (E_r r)ᴴ := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [E_r, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      kroneckerMap_apply]
    have hterm (r : n_a) :
        (∑ j₂ : n, (∑ j₁ : n, (if i₁ = j₁ then S b₁ r else 0) * ρ j₁ j₂) *
            star (if i₂ = j₂ then S b₂ r else 0)) = ρ i₁ i₂ * (S b₁ r * star (S b₂ r)) := by
      rw [Fintype.sum_eq_single i₂ (fun j₂ hj₂ ↦ by simp [hj₂.symm]),
        Fintype.sum_eq_single i₁ (fun j₁ hj₁ ↦ by simp [hj₁.symm])]
      simp [mul_assoc, mul_left_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    have hS_entry : ∑ r : n_a, S b₁ r * star (S b₂ r) = σ_a b₁ b₂ := by
      calc ∑ r : n_a, S b₁ r * star (S b₂ r) = (S * Sᴴ) b₁ b₂ := by
            simp [Matrix.mul_apply, conjTranspose_apply]
        _ = σ_a b₁ b₂ := by rw [hS.eq, hSS]
    rw [hS_entry]
  have hpt (Y : Matrix (n × n_a) (n × n_a) ℂ) :
      Y.partialTraceRight = ∑ a : n_a, P_a a * Y * (P_a a)ᴴ := by
    ext i j
    simp only [P_a, Matrix.partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply,
      conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_eq_single (j, a) (fun q hq ↦ by
      simp [show ¬(j = q.1 ∧ a = q.2) from fun h ↦ hq (Prod.ext h.1.symm h.2.symm)]),
      Fintype.sum_eq_single (i, a) (fun p hp ↦ by
      simp [show ¬(i = p.1 ∧ a = p.2) from fun h ↦ hp (Prod.ext h.1.symm h.2.symm)])]
    simp
  have heq : measurementModelChannel σ_a W =
      ∑ a : n_a, ∑ r : n_a, krausConjLinearMap (P_a a * W * E_r r) := by
    ext ρ i j; rw [measurementModelChannel_apply, hkr, hpt]
    simp only [LinearMap.sum_apply, krausConjLinearMap_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, conjTranspose_mul,
      Matrix.mul_assoc]
  rw [heq]
  exact isCPMap_sum Finset.univ _ fun a _ ↦
    isCPMap_sum Finset.univ _ fun r _ ↦ isCPMap_conj _

end ModelObservableAndChannel

section ModelDefs

variable {n n_a Ω : Type*} [Fintype n] [DecidableEq n] [Fintype n_a] [DecidableEq n_a] [Fintype Ω]
  {σ_a : Matrix n_a n_a ℂ} {U : Matrix (n × n_a) (n × n_a) ℂ} {A' : Ω → Matrix n_a n_a ℂ}

/-- A quantum measurement model `(σ_a, U, A')` consists of an ancilla state `σ_a` (a density
matrix), a joint unitary `U` on the system-ancilla composite `n × n_a`, and an ancilla pointer
POVM `A'`. -/
def IsMeasurementModel (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ)
    (A' : Ω → Matrix n_a n_a ℂ) : Prop := σ_a.IsDensityMatrix ∧ U * Uᴴ = 1 ∧ IsPOVM A'

theorem isMeasurementModel_def (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ)
    (A' : Ω → Matrix n_a n_a ℂ) :
    IsMeasurementModel σ_a U A' = (σ_a.IsDensityMatrix ∧ U * Uᴴ = 1 ∧ IsPOVM A') := by rfl

@[simp, grind =] theorem isMeasurementModel_iff :
    IsMeasurementModel σ_a U A' ↔ σ_a.IsDensityMatrix ∧ U * Uᴴ = 1 ∧ IsPOVM A' := by rfl

theorem IsMeasurementModel.isDensityMatrix_ancilla (hM : IsMeasurementModel σ_a U A') :
    σ_a.IsDensityMatrix := hM.1

theorem IsMeasurementModel.mul_conjTranspose_eq_one (hM : IsMeasurementModel σ_a U A') :
    U * Uᴴ = 1 := hM.2.1

theorem IsMeasurementModel.conjTranspose_mul_eq_one (hM : IsMeasurementModel σ_a U A') :
    Uᴴ * U = 1 := mul_eq_one_comm.mp hM.2.1

theorem IsMeasurementModel.isPOVM_pointer (hM : IsMeasurementModel σ_a U A') : IsPOVM A' := hM.2.2

/-- The induced observable `measurementModelObservable σ_a U A'` of any measurement model is a
POVM. -/
theorem IsMeasurementModel.isPOVM_measurementModelObservable (hM : IsMeasurementModel σ_a U A') :
    IsPOVM (measurementModelObservable σ_a U A') := by
  rw [isPOVM_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · set S : Matrix n_a n_a ℂ := cfc Real.sqrt σ_a
    have hS : S.IsHermitian := cfc_sqrt_isHermitian
    have hSS : S * S = σ_a := cfc_sqrt_mul_self hM.isDensityMatrix_ancilla.posSemidef
    have h1S : ((1 : Matrix n n ℂ) ⊗ₖ S)ᴴ = (1 : Matrix n n ℂ) ⊗ₖ S := by
      rw [conjTranspose_kronecker, conjTranspose_one, hS.eq]
    have hsum : measurementModelObservable σ_a U A' x =
        (((1 : Matrix n n ℂ) ⊗ₖ S) * (Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U) *
          ((1 : Matrix n n ℂ) ⊗ₖ S)ᴴ).partialTraceRight := by
      rw [h1S, measurementModelObservable_apply,
        partialTraceRight_one_kronecker_mul_mul_one_kronecker, hSS]
    rw [hsum]
    have hmid : (Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U).PosSemidef := by
      simpa only [conjTranspose_conjTranspose] using
        (PosSemidef.one.kronecker (hM.isPOVM_pointer.posSemidef x)).conjTranspose_mul_mul_same U
    exact (hmid.mul_mul_conjTranspose_same ((1 : Matrix n n ℂ) ⊗ₖ S)).partialTraceRight
  · apply matrix_eq_of_trace_mul_eq; intro ρ
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_one]
    simp_rw [trace_mul_measurementModelObservable]
    rw [← Matrix.trace_sum, ← Finset.mul_sum, one_kronecker_sum, hM.isPOVM_pointer.sum_eq_one,
      Matrix.one_kronecker_one, Matrix.mul_one, Matrix.trace_mul_cycle,
      hM.conjTranspose_mul_eq_one, Matrix.one_mul, Matrix.trace_kronecker,
      hM.isDensityMatrix_ancilla.trace, mul_one]

/-- The average post-measurement map `measurementModelChannel σ_a U` of a measurement model is a
quantum channel. -/
theorem IsMeasurementModel.isQuantumChannel_measurementModelChannel
    (hM : IsMeasurementModel σ_a U A') : IsQuantumChannel (measurementModelChannel σ_a U) := by
  rw [isQuantumChannel_iff]
  refine ⟨isCPMap_measurementModelChannel hM.isDensityMatrix_ancilla.posSemidef U,
    fun X ↦ ?_⟩
  rw [measurementModelChannel_apply, Matrix.trace_partialTraceRight, Matrix.trace_mul_cycle,
    hM.conjTranspose_mul_eq_one, Matrix.one_mul, Matrix.trace_kronecker,
    hM.isDensityMatrix_ancilla.trace, mul_one]

end ModelDefs

/-! ### Quantum Instruments, Observable Compatibility, and Post-Processing -/

/-- The total channel `∑ x, Φ x` associated with a quantum instrument `Φ`. -/
def instrumentChannel {Ω n₁ n₂ : Type*} [Fintype Ω]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ :=
  ∑ x, Φ x

theorem instrumentChannel_def {Ω n₁ n₂ : Type*} [Fintype Ω]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) : instrumentChannel Φ = ∑ x, Φ x := by rfl

@[simp, grind =] theorem instrumentChannel_apply {Ω n₁ n₂ : Type*} [Fintype Ω]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (X : Matrix n₁ n₁ ℂ) :
    instrumentChannel Φ X = ∑ x, Φ x X := by rw [instrumentChannel, LinearMap.sum_apply]

section InstrumentDefs

variable {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁] [Fintype n₂]
  {A : Ω → Matrix n₁ n₁ ℂ} {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)}

/-- A quantum instrument is a family `Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)` of
completely positive maps whose sum `instrumentChannel Φ` is a quantum channel. -/
def IsQuantumInstrument (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) : Prop :=
  (∀ x, IsCPMap (Φ x)) ∧ IsQuantumChannel (instrumentChannel Φ)

theorem isQuantumInstrument_def (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) :
    IsQuantumInstrument Φ =
      ((∀ x, IsCPMap (Φ x)) ∧ IsQuantumChannel (instrumentChannel Φ)) := by rfl

@[simp, grind =] theorem isQuantumInstrument_iff :
    IsQuantumInstrument Φ ↔
      (∀ x, IsCPMap (Φ x)) ∧ IsQuantumChannel (instrumentChannel Φ) := by rfl

theorem IsQuantumInstrument.isCPMap (hΦ : IsQuantumInstrument Φ) (x : Ω) :
    IsCPMap (Φ x) := hΦ.1 x

theorem IsQuantumInstrument.isQuantumChannel (hΦ : IsQuantumInstrument Φ) :
    IsQuantumChannel (instrumentChannel Φ) := hΦ.2

/-- Every component `Φ x` of a quantum instrument preserves positive semidefiniteness. -/
theorem IsQuantumInstrument.posSemidef (hΦ : IsQuantumInstrument Φ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) (x : Ω) : (Φ x ρ).PosSemidef :=
  (hΦ.isCPMap x).posSemidef hρ

/-- Every component `Φ x` of a quantum instrument is trace non-increasing on positive semidefinite
matrices `ρ`. -/
theorem IsQuantumInstrument.re_trace_le (hΦ : IsQuantumInstrument Φ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) (x : Ω) : (Φ x ρ).trace.re ≤ ρ.trace.re := by
  classical
  have hsum : ∑ y : Ω, (Φ y ρ).trace.re = ρ.trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← instrumentChannel_apply,
      hΦ.isQuantumChannel.trace_eq]
  rw [← hsum]
  refine Finset.single_le_sum (f := fun y ↦ (Φ y ρ).trace.re) (fun y _ ↦ ?_) (Finset.mem_univ x)
  have hpos : (Φ y ρ).PosSemidef := hΦ.posSemidef hρ y
  rw [show (Φ y ρ).trace.re = RCLike.re (Φ y ρ).trace by rfl, hpos.1.trace_eq_sum_eigenvalues,
    map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hpos.eigenvalues_nonneg i

/-- A quantum instrument `Φ` is compatible with an observable `A` if it is a quantum instrument
and implements the Born-rule probabilities of `A` via `Tr(ρ A(x)) = Tr(Φ_x(ρ))` for all `x` and
`ρ`. -/
def IsCompatibleInstrument (A : Ω → Matrix n₁ n₁ ℂ)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) : Prop :=
  IsQuantumInstrument Φ ∧ ∀ (x : Ω) (ρ : Matrix n₁ n₁ ℂ), (ρ * A x).trace = (Φ x ρ).trace

theorem isCompatibleInstrument_def (A : Ω → Matrix n₁ n₁ ℂ)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) :
    IsCompatibleInstrument A Φ =
      (IsQuantumInstrument Φ ∧
        ∀ (x : Ω) (ρ : Matrix n₁ n₁ ℂ), (ρ * A x).trace = (Φ x ρ).trace) := by rfl

@[simp, grind =] theorem isCompatibleInstrument_iff :
    IsCompatibleInstrument A Φ ↔
      IsQuantumInstrument Φ ∧
        ∀ (x : Ω) (ρ : Matrix n₁ n₁ ℂ), (ρ * A x).trace = (Φ x ρ).trace := by rfl

theorem IsCompatibleInstrument.isQuantumInstrument (hΦ : IsCompatibleInstrument A Φ) :
    IsQuantumInstrument Φ := hΦ.1

theorem IsCompatibleInstrument.trace_eq (hΦ : IsCompatibleInstrument A Φ)
    (x : Ω) (ρ : Matrix n₁ n₁ ℂ) : (ρ * A x).trace = (Φ x ρ).trace := hΦ.2 x ρ

/-- Real-trace Born-rule identity for an `A`-compatible instrument:
`(Φ x ρ).trace.re = (ρ * A x).trace.re`. -/
theorem IsCompatibleInstrument.re_trace_eq (hΦ : IsCompatibleInstrument A Φ)
    (x : Ω) (ρ : Matrix n₁ n₁ ℂ) : (Φ x ρ).trace.re = (ρ * A x).trace.re :=
  congrArg Complex.re (hΦ.trace_eq x ρ).symm

end InstrumentDefs

/-- The set of all `A`-compatible quantum instruments with output index type `n₂`. -/
def compatibleInstruments (n₂ : Type*) [Fintype n₂] {Ω n₁ : Type*} [Fintype Ω] [Fintype n₁]
    (A : Ω → Matrix n₁ n₁ ℂ) : Set (Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) :=
  {Φ | IsCompatibleInstrument A Φ}

theorem compatibleInstruments_def (n₂ : Type*) [Fintype n₂] {Ω n₁ : Type*} [Fintype Ω]
    [Fintype n₁] (A : Ω → Matrix n₁ n₁ ℂ) :
    compatibleInstruments n₂ A = {Φ | IsCompatibleInstrument A Φ} := by rfl

@[simp, grind =] theorem mem_compatibleInstruments_iff {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁]
    [Fintype n₂] {A : Ω → Matrix n₁ n₁ ℂ}
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} :
    Φ ∈ compatibleInstruments n₂ A ↔ IsCompatibleInstrument A Φ := by rfl

section ComposeInstrument

variable {Ω n₁ n₂ n₃ : Type*}

/-- Post-processing composition `{Θ ∘ Φ_x}_{x ∈ Ω}` of an instrument `Φ` by a linear map `Θ`. -/
def composeInstrument (Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (x : Ω) :
    Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ := Θ.comp (Φ x)

theorem composeInstrument_def (Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (x : Ω) :
    composeInstrument Θ Φ x = Θ.comp (Φ x) := by rfl

@[simp, grind =] theorem composeInstrument_apply (Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (x : Ω) (X : Matrix n₁ n₁ ℂ) :
    composeInstrument Θ Φ x X = Θ (Φ x X) := by rfl

theorem instrumentChannel_composeInstrument [Fintype Ω]
    (Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) :
    instrumentChannel (composeInstrument Θ Φ) = Θ.comp (instrumentChannel Φ) := by
  ext X i j; simp only [instrumentChannel_apply, composeInstrument_apply, LinearMap.comp_apply,
    map_sum]

/-- Post-composing an `A`-compatible instrument `Φ` with a quantum channel `Θ` produces another
`A`-compatible instrument `composeInstrument Θ Φ`. -/
theorem IsCompatibleInstrument.composeInstrument [Fintype Ω] [Fintype n₁] [Fintype n₂]
    [Fintype n₃] {A : Ω → Matrix n₁ n₁ ℂ} {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)}
    (hΦ : IsCompatibleInstrument A Φ) {Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ}
    (hΘ : IsQuantumChannel Θ) : IsCompatibleInstrument A (composeInstrument Θ Φ) := by
  refine ⟨⟨fun x ↦ hΘ.isCPMap.comp (hΦ.isQuantumInstrument.isCPMap x),
    ?_⟩, fun x ρ ↦ ?_⟩
  · rw [instrumentChannel_composeInstrument]
    exact hΘ.comp hΦ.isQuantumInstrument.isQuantumChannel
  · rw [composeInstrument_apply, hΘ.trace_eq, hΦ.trace_eq]

/-- Normalized conditional-state decomposition
`(Θ ∘ Φ_x)(ρ) = Tr[Φ_x(ρ)] • Θ(Tr[Φ_x(ρ)]⁻¹ • Φ_x(ρ))` whenever `Tr[Φ_x(ρ)] ≠ 0`. -/
theorem composeInstrument_apply_eq_trace_smul [Fintype n₂]
    (Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (x : Ω) (ρ : Matrix n₁ n₁ ℂ)
    (htr : (Φ x ρ).trace ≠ 0) :
    composeInstrument Θ Φ x ρ = (Φ x ρ).trace • Θ ((Φ x ρ).trace⁻¹ • Φ x ρ) := by
  rw [composeInstrument_apply, map_smul, smul_smul, mul_inv_cancel₀ htr, one_smul]

end ComposeInstrument

/-! ### Measurement-Model Instruments and Ozawa's Dilation Theorem -/

section ModelInstrument

variable {n n_a Ω : Type*} [Fintype n] [DecidableEq n] [Fintype n_a] [DecidableEq n_a]

/-- The quantum instrument `Φ_x(ρ) = Tr_a[(1 ⊗ √A'(x)) U (ρ ⊗ σ_a) Uᴴ (1 ⊗ √A'(x))]` induced by
a measurement model `(σ_a, U, A')`. -/
def measurementModelInstrument (σ_a : Matrix n_a n_a ℂ) (U : Matrix (n × n_a) (n × n_a) ℂ)
    (A' : Ω → Matrix n_a n_a ℂ) (x : Ω) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ :=
    (((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) * U * (ρ ⊗ₖ σ_a) * Uᴴ *
      ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x))).partialTraceRight
  map_add' ρ₁ ρ₂ := by
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.partialTraceRight_add]
  map_smul' c ρ := by
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.partialTraceRight_smul, RingHom.id_apply]

theorem measurementModelInstrument_def (σ_a : Matrix n_a n_a ℂ)
    (U : Matrix (n × n_a) (n × n_a) ℂ) (A' : Ω → Matrix n_a n_a ℂ) (x : Ω) (ρ : Matrix n n ℂ) :
    measurementModelInstrument σ_a U A' x ρ =
      (((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) * U * (ρ ⊗ₖ σ_a) * Uᴴ *
        ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x))).partialTraceRight := by rfl

@[simp, grind =] theorem measurementModelInstrument_apply (σ_a : Matrix n_a n_a ℂ)
    (U : Matrix (n × n_a) (n × n_a) ℂ) (A' : Ω → Matrix n_a n_a ℂ) (x : Ω) (ρ : Matrix n n ℂ) :
    measurementModelInstrument σ_a U A' x ρ =
      (((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) * U * (ρ ⊗ₖ σ_a) * Uᴴ *
        ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x))).partialTraceRight := by rfl

/-- Outcome-trace formula for a measurement-model instrument:
`Tr[Φ_x(ρ)] = Tr[U (ρ ⊗ σ_a) Uᴴ (1 ⊗ A'(x))]`. -/
theorem trace_measurementModelInstrument [Fintype Ω] {σ_a : Matrix n_a n_a ℂ}
    {U : Matrix (n × n_a) (n × n_a) ℂ} {A' : Ω → Matrix n_a n_a ℂ}
    (hA' : IsPOVM A') (x : Ω) (ρ : Matrix n n ℂ) :
    (measurementModelInstrument σ_a U A' x ρ).trace =
      (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).trace := by
  rw [measurementModelInstrument_apply, Matrix.trace_partialTraceRight]
  have hsq : ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) *
      ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) = (1 : Matrix n n ℂ) ⊗ₖ A' x := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, cfc_sqrt_mul_self (hA'.posSemidef x)]
  calc (((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) * U * (ρ ⊗ₖ σ_a) * Uᴴ *
          ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x))).trace
      = (((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) *
          (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x))) *
          ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x))).trace :=
          Matrix.trace_mul_comm ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) _
    _ = (U * (ρ ⊗ₖ σ_a) * Uᴴ * (((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) *
          ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).trace := by rw [hsq]

/-- Summing `measurementModelInstrument` over all outcomes recovers `measurementModelChannel`. -/
theorem instrumentChannel_measurementModelInstrument [Fintype Ω] {σ_a : Matrix n_a n_a ℂ}
    {U : Matrix (n × n_a) (n × n_a) ℂ} {A' : Ω → Matrix n_a n_a ℂ} (hA' : IsPOVM A') :
    instrumentChannel (measurementModelInstrument σ_a U A') = measurementModelChannel σ_a U := by
  ext ρ i j; rw [instrumentChannel_apply, measurementModelChannel_apply]
  have htr_id (x : Ω) :
      (((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) * U * (ρ ⊗ₖ σ_a) * Uᴴ *
          ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x))).partialTraceRight =
        (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).partialTraceRight := by
    have hassoc : ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) * U * (ρ ⊗ₖ σ_a) * Uᴴ *
        ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) =
        ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) * (U * (ρ ⊗ₖ σ_a) * Uᴴ) *
          ((1 : Matrix n n ℂ) ⊗ₖ cfc Real.sqrt (A' x)) := by simp only [Matrix.mul_assoc]
    rw [hassoc, partialTraceRight_one_kronecker_mul_mul_one_kronecker,
      cfc_sqrt_mul_self (hA'.posSemidef x)]
  have hsum : ∑ x : Ω, (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).partialTraceRight =
      (U * (ρ ⊗ₖ σ_a) * Uᴴ).partialTraceRight := by
    have hpt : ∑ x : Ω, (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).partialTraceRight =
        (∑ x : Ω, U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).partialTraceRight := by
      ext a b; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply]; exact Finset.sum_comm
    rw [hpt, ← Finset.mul_sum, one_kronecker_sum, hA'.sum_eq_one, Matrix.one_kronecker_one,
      Matrix.mul_one]
  calc (∑ x : Ω, measurementModelInstrument σ_a U A' x ρ) i j
      = (∑ x : Ω,
          (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).partialTraceRight) i j := by
          simp_rw [measurementModelInstrument_apply, htr_id]
    _ = (U * (ρ ⊗ₖ σ_a) * Uᴴ).partialTraceRight i j := by rw [hsum]

/-- A measurement model `(σ_a, U, A')` induces a quantum instrument compatible with its induced
observable `measurementModelObservable σ_a U A'`. -/
theorem IsMeasurementModel.isCompatibleInstrument_measurementModelInstrument [Fintype Ω]
    {σ_a : Matrix n_a n_a ℂ} {U : Matrix (n × n_a) (n × n_a) ℂ} {A' : Ω → Matrix n_a n_a ℂ}
    (hM : IsMeasurementModel σ_a U A') :
    IsCompatibleInstrument (measurementModelObservable σ_a U A')
      (measurementModelInstrument σ_a U A') := by
  refine ⟨⟨fun x ↦ ?_, ?_⟩, fun x ρ ↦ ?_⟩
  · set Sx : Matrix n_a n_a ℂ := cfc Real.sqrt (A' x)
    have hSx : Sx.IsHermitian := cfc_sqrt_isHermitian
    let Wx : Matrix (n × n_a) (n × n_a) ℂ := ((1 : Matrix n n ℂ) ⊗ₖ Sx) * U
    have hWx : Wxᴴ = Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ Sx) := by
      rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hSx.eq]
    have heq : measurementModelInstrument σ_a U A' x = measurementModelChannel σ_a Wx := by
      ext ρ i j; rw [measurementModelInstrument_apply, measurementModelChannel_apply]
      dsimp only [Wx]; rw [hWx]; simp only [Matrix.mul_assoc]; rfl
    rw [heq]
    exact isCPMap_measurementModelChannel hM.isDensityMatrix_ancilla.posSemidef Wx
  · rw [instrumentChannel_measurementModelInstrument hM.isPOVM_pointer]
    exact hM.isQuantumChannel_measurementModelChannel
  · rw [trace_mul_measurementModelObservable, trace_measurementModelInstrument hM.isPOVM_pointer]

end ModelInstrument

/-- **Ozawa's Measurement-Model Dilation Theorem**: every quantum instrument
`Φ : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)` compatible with an observable `A` on a nonempty finite
basis `n` with nonempty finite outcome set `Ω` is realized on ancilla `Ω × (n × n)` by a pure
ancilla density matrix `σ_a`, a joint unitary `U`, and a sharp pointer observable `A'` such that
`IsMeasurementModel σ_a U A'`, `measurementModelObservable σ_a U A' = A`, and
`measurementModelInstrument σ_a U A' = Φ`. -/
theorem IsCompatibleInstrument.exists_isMeasurementModel_eq {n Ω : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {A : Ω → Matrix n n ℂ} {Φ : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    (hΦ : IsCompatibleInstrument A Φ) :
    ∃ (σ_a : Matrix (Ω × (n × n)) (Ω × (n × n)) ℂ)
      (U : Matrix (n × (Ω × (n × n))) (n × (Ω × (n × n))) ℂ)
      (A' : Ω → Matrix (Ω × (n × n)) (Ω × (n × n)) ℂ),
      IsSharpObservable A' ∧ IsMeasurementModel σ_a U A' ∧
        measurementModelObservable σ_a U A' = A ∧
        measurementModelInstrument σ_a U A' = Φ := by
  choose K hK using fun x : Ω ↦ isCPMap_iff_exists_kraus.mp
    (hΦ.isQuantumInstrument.isCPMap x)
  have hK_sum : ∑ x : Ω, ∑ s : n × n, (K x s)ᴴ * K x s = 1 := by
    apply matrix_eq_of_trace_mul_eq; intro ρ
    rw [Matrix.mul_one, ← hΦ.isQuantumInstrument.isQuantumChannel.trace_eq ρ,
      instrumentChannel_apply, Matrix.trace_sum, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hK x ρ, Matrix.trace_sum, Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  let a₀ : Ω × (n × n) := (Classical.arbitrary Ω, (Classical.arbitrary n, Classical.arbitrary n))
  let σ_a : Matrix (Ω × (n × n)) (Ω × (n × n)) ℂ := Matrix.single a₀ a₀ 1
  have hσ_pos : σ_a.PosSemidef := by
    have hvec : σ_a = vecMulVec (Pi.single a₀ (1 : ℂ)) (star (Pi.single a₀ (1 : ℂ))) := by
      ext b₁ b₂; simp only [σ_a, Matrix.single, vecMulVec_apply, Pi.star_apply, Pi.single_apply,
        Matrix.of_apply]
      by_cases h₁ : b₁ = a₀ <;> by_cases h₂ : b₂ = a₀ <;> simp [h₁, h₂, eq_comm]
    rw [hvec]; exact posSemidef_vecMulVec_self_star _
  have hσ : σ_a.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hσ_pos, by simp [σ_a, Matrix.trace, Matrix.single]⟩
  let W : Matrix (n × (Ω × (n × n))) n ℂ := Matrix.of fun q i ↦ K q.2.1 q.2.2 q.1 i
  have hWW : Wᴴ * W = 1 := by
    rw [← hK_sum]; ext i₁ i₂
    simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.sum_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [Finset.sum_comm]
  let E := EuclideanSpace ℂ (n × (Ω × (n × n)))
  let S_idx : Set (n × (Ω × (n × n))) := {p | p.2 = a₀}
  let v : (n × (Ω × (n × n))) → E :=
    fun p ↦ (EuclideanSpace.equiv (n × (Ω × (n × n))) ℂ).symm (fun q ↦ W q p.1)
  have hv : Orthonormal ℂ (S_idx.domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    have hp₁' : p₁.2 = a₀ := hp₁; have hp₂' : p₂.2 = a₀ := hp₂
    rw [Set.domRestrict_apply, Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : (v p₂ : (n × (Ω × (n × n))) → ℂ) ⬝ᵥ star (v p₁ : (n × (Ω × (n × n))) → ℂ) =
        (Wᴴ * W) p₁.1 p₂.1 := by
      simp only [v, dotProduct, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply]
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    rw [hdot, hWW, Matrix.one_apply]
    by_cases hp : p₁.1 = p₂.1
    · have hsub : (⟨p₁, hp₁⟩ : S_idx) = ⟨p₂, hp₂⟩ :=
        Subtype.ext (Prod.ext hp (hp₁'.trans hp₂'.symm))
      simp [hp, hsub]
    · have hsub : (⟨p₁, hp₁⟩ : S_idx) ≠ ⟨p₂, hp₂⟩ :=
        fun h ↦ hp (congrArg (fun x : S_idx ↦ x.val.1) h)
      simp [hp, hsub]
  obtain ⟨b, hb⟩ :=
    hv.exists_orthonormalBasis_extension_of_card_eq (finrank_euclideanSpace (𝕜 := ℂ))
  let U : Matrix (n × (Ω × (n × n))) (n × (Ω × (n × n))) ℂ :=
    Matrix.of fun q p ↦ (b p : (n × (Ω × (n × n))) → ℂ) q
  have hUHU : Uᴴ * U = 1 := by
    ext p₁ p₂
    have horth := orthonormal_iff_ite.mp b.orthonormal p₁ p₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    calc (Uᴴ * U) p₁ p₂
        = ∑ q, star ((b p₁ : (n × (Ω × (n × n))) → ℂ) q) *
            (b p₂ : (n × (Ω × (n × n))) → ℂ) q := by
          simp [U, Matrix.mul_apply, conjTranspose_apply]
      _ = (b p₂ : (n × (Ω × (n × n))) → ℂ) ⬝ᵥ star (b p₁ : (n × (Ω × (n × n))) → ℂ) := by
          simp only [dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      _ = (1 : Matrix _ _ ℂ) p₁ p₂ := by rw [horth, Matrix.one_apply]
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hUHU
  let E_a₀ : Matrix (n × (Ω × (n × n))) n ℂ :=
    Matrix.of fun p i ↦ if p = (i, a₀) then 1 else 0
  have hUE : U * E_a₀ = W := by
    ext q i; simp only [Matrix.mul_apply, E_a₀, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrFun (congrArg (fun w : E ↦ (w : (n × (Ω × (n × n))) → ℂ)) (hb (i, a₀) rfl)) q
  have hE_kron (ρ : Matrix n n ℂ) : E_a₀ * ρ * E_a₀ᴴ = ρ ⊗ₖ σ_a := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    have hl : (E_a₀ * ρ * E_a₀ᴴ) (i₁, b₁) (i₂, b₂) =
        if b₁ = a₀ ∧ b₂ = a₀ then ρ i₁ i₂ else 0 := by
      simp only [E_a₀, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      simp_rw [Finset.sum_mul]
      rw [Fintype.sum_eq_single i₂ (fun k₂ hk₂ ↦ Finset.sum_eq_zero fun k₁ _ ↦ by
        simp [show (i₂, b₂) ≠ (k₂, a₀) from fun h ↦ hk₂ (Prod.mk.inj h).1.symm]),
        Fintype.sum_eq_single i₁ (fun k₁ hk₁ ↦ by
        simp [show (i₁, b₁) ≠ (k₁, a₀) from fun h ↦ hk₁ (Prod.mk.inj h).1.symm])]
      by_cases hb₁ : b₁ = a₀ <;> by_cases hb₂ : b₂ = a₀ <;> simp [hb₁, hb₂]
    rw [hl]; simp only [σ_a, kroneckerMap_apply, Matrix.single_apply]
    by_cases hb₁ : b₁ = a₀ <;> by_cases hb₂ : b₂ = a₀ <;> simp [hb₁, hb₂, eq_comm]
  have hU_conj (ρ : Matrix n n ℂ) : U * (ρ ⊗ₖ σ_a) * Uᴴ = W * ρ * Wᴴ := by
    rw [← hE_kron, ← hUE, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  let A' : Ω → Matrix (Ω × (n × n)) (Ω × (n × n)) ℂ := fun x ↦
    Matrix.of fun c₁ c₂ ↦ if c₁.1 = x ∧ c₂.1 = x ∧ c₁.2 = c₂.2 then 1 else 0
  have hA'_pos (x : Ω) : (A' x).PosSemidef := by
    let P : Matrix (Ω × (n × n)) (n × n) ℂ :=
      Matrix.of fun c s ↦ if c.1 = x ∧ c.2 = s then 1 else 0
    have hPP : A' x = P * Pᴴ := by
      ext ⟨y, s₁⟩ ⟨z, s₂⟩
      simp only [A', P, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      by_cases hy : y = x <;> by_cases hz : z = x <;> by_cases hs : s₁ = s₂ <;> simp [hy, hz, hs]
    rw [hPP]; exact posSemidef_self_mul_conjTranspose P
  have hA'_sum : ∑ x : Ω, A' x = 1 := by
    ext ⟨y, s₁⟩ ⟨z, s₂⟩
    simp only [A', Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    rw [Fintype.sum_eq_single y (fun x hx ↦ by simp [hx.symm])]
    by_cases hyz : y = z <;> simp [hyz, eq_comm]
  have hA'_idem (x : Ω) : A' x * A' x = A' x := by
    ext ⟨y, s₁⟩ ⟨z, s₂⟩; simp only [A', Matrix.mul_apply, Matrix.of_apply]
    by_cases hy : y = x <;> by_cases hz : z = x
    · rw [Fintype.sum_eq_single (x, s₁) (fun c hc ↦ by
        by_cases hc1 : c.1 = x
        · have hc2 : s₁ ≠ c.2 := fun h ↦ hc (Prod.ext hc1 h.symm)
          simp only [hy, hz, hc1, hc2, ↓reduceIte, true_and, and_false, zero_mul]
        · simp only [hy, hz, hc1, ↓reduceIte, true_and, false_and, zero_mul])]
      by_cases hs : s₁ = s₂ <;> simp [hy, hz, hs]
    all_goals simp [hy, hz]
  have hA'_povm : IsPOVM A' := isPOVM_iff.mpr ⟨hA'_pos, hA'_sum⟩
  have hA'_sharp : IsSharpObservable A' := isSharpObservable_iff.mpr ⟨hA'_povm, hA'_idem⟩
  have hM : IsMeasurementModel σ_a U A' := ⟨hσ, hUU, hA'_povm⟩
  have hinst : measurementModelInstrument σ_a U A' = Φ := by
    ext x ρ j₁ j₂
    have hsqrt : cfc Real.sqrt (A' x) = A' x :=
      cfc_sqrt_eq_self_of_isIdempotent (hA'_povm.isHermitian x) (hA'_idem x)
    rw [measurementModelInstrument_apply, hsqrt]
    have hassoc : ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U * (ρ ⊗ₖ σ_a) * Uᴴ *
        ((1 : Matrix n n ℂ) ⊗ₖ A' x) =
        (((1 : Matrix n n ℂ) ⊗ₖ A' x) * W) * ρ * (((1 : Matrix n n ℂ) ⊗ₖ A' x) * W)ᴴ := by
      have h1A : ((1 : Matrix n n ℂ) ⊗ₖ A' x)ᴴ = (1 : Matrix n n ℂ) ⊗ₖ A' x := by
        rw [conjTranspose_kronecker, conjTranspose_one, hA'_sharp.conjTranspose_eq x]
      calc ((1 : Matrix n n ℂ) ⊗ₖ A' x) * U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)
          = ((1 : Matrix n n ℂ) ⊗ₖ A' x) * (U * (ρ ⊗ₖ σ_a) * Uᴴ) *
              ((1 : Matrix n n ℂ) ⊗ₖ A' x) := by simp only [Matrix.mul_assoc]
        _ = (((1 : Matrix n n ℂ) ⊗ₖ A' x) * W) * ρ * (((1 : Matrix n n ℂ) ⊗ₖ A' x) * W)ᴴ := by
            rw [hU_conj, conjTranspose_mul, h1A]; simp only [Matrix.mul_assoc]
    have hAW : ((1 : Matrix n n ℂ) ⊗ₖ A' x) * W =
        Matrix.of fun q i ↦ if q.2.1 = x then K x q.2.2 q.1 i else 0 := by
      ext ⟨j, ⟨y, s⟩⟩ i
      simp only [A', W, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      rw [Fintype.sum_eq_single (j, (x, s)) (fun q hq ↦ by
        by_cases hj : j = q.1
        · by_cases hx1 : q.2.1 = x
          · have hs' : s ≠ q.2.2 := fun h ↦ hq (Prod.ext hj.symm (Prod.ext hx1 h.symm))
            simp only [hj, hx1, hs', ↓reduceIte, and_false, mul_zero, zero_mul]
          · simp only [hj, hx1, ↓reduceIte, false_and, and_false, mul_zero, zero_mul]
        · simp only [hj, ↓reduceIte, zero_mul])]
      by_cases hy : y = x <;> simp [hy]
    rw [hassoc, hAW, hK x ρ]
    simp only [Matrix.partialTraceRight_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply]
    rw [Fintype.sum_eq_single x (fun y hy ↦ Finset.sum_eq_zero fun s₁ _ ↦
      Finset.sum_eq_zero fun s₂ _ ↦ by simp [hy])]
    simp only [↓reduceIte]
  have hobs : measurementModelObservable σ_a U A' = A := by
    ext x i j; refine congrFun₂ (matrix_eq_of_trace_mul_eq fun ρ ↦ ?_) i j
    rw [trace_mul_measurementModelObservable, ← trace_measurementModelInstrument hA'_povm,
      hinst, ← hΦ.trace_eq]
  exact ⟨σ_a, U, A', hA'_sharp, hM, hobs, hinst⟩

/-- Heterogeneous outcome-trace realization: for any `A`-compatible instrument
`Φ : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)` on a nonempty finite basis `n` with `hA : IsPOVM A`,
there exists a measurement model `(σ_a, U, A')` on ancilla `n` satisfying
`Tr[Φ_x(ρ)] = Tr[U (ρ ⊗ σ_a) Uᴴ (1 ⊗ A'(x))]` for all matrices `ρ`. -/
theorem IsCompatibleInstrument.exists_isMeasurementModel_trace_eq {n n₂ Ω : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n₂] [Fintype Ω]
    {A : Ω → Matrix n n ℂ} (hA : IsPOVM A)
    {Φ : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : IsCompatibleInstrument A Φ) :
    ∃ (σ_a : Matrix n n ℂ) (U : Matrix (n × n) (n × n) ℂ) (A' : Ω → Matrix n n ℂ),
      IsMeasurementModel σ_a U A' ∧
        ∀ (x : Ω) (ρ : Matrix n n ℂ),
          (Φ x ρ).trace = (U * (ρ ⊗ₖ σ_a) * Uᴴ * ((1 : Matrix n n ℂ) ⊗ₖ A' x)).trace := by
  let σ_a : Matrix n n ℂ := (Fintype.card n : ℝ)⁻¹ • 1
  let U : Matrix (n × n) (n × n) ℂ := Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  have hU_herm : Uᴴ = U := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [U, conjTranspose_apply, and_comm, eq_comm]
  have hUU : U * Uᴴ = 1 := by
    rw [hU_herm]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    rw [Fintype.sum_eq_single (i₂, i₁) (fun p hp ↦ by
      simp [show ¬(i₁ = p.2 ∧ i₂ = p.1) from fun h ↦ hp (Prod.ext h.2.symm h.1.symm)])]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  have hM : IsMeasurementModel σ_a U A := ⟨Matrix.isDensityMatrix_inv_card_smul_one, hUU, hA⟩
  refine ⟨σ_a, U, A, hM, fun x ρ ↦ ?_⟩
  have hswap : U * (ρ ⊗ₖ σ_a) * Uᴴ = σ_a ⊗ₖ ρ := by
    rw [hU_herm]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [U, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply]; simp_rw [Finset.sum_mul]
    rw [Fintype.sum_eq_single (j₂, j₁) (fun q hq ↦ Finset.sum_eq_zero fun p _ ↦ by
      simp [show ¬(q.1 = j₂ ∧ q.2 = j₁) from fun h ↦ hq (Prod.ext h.1 h.2)]),
      Fintype.sum_eq_single (i₂, i₁) (fun p hp ↦ by
      simp [show ¬(i₁ = p.2 ∧ i₂ = p.1) from fun h ↦ hp (Prod.ext h.2.symm h.1.symm)])]
    simp [mul_comm]
  rw [hswap, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
    hM.isDensityMatrix_ancilla.trace, one_mul, hΦ.trace_eq x ρ]

end QuantumInformation
