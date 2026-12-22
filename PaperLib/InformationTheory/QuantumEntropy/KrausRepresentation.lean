module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.LinearAlgebra.Matrix.IsDiag
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Kraus Representation and Heisenberg Adjoint of Quantum Channels

For finite-dimensional matrix algebras over `ℂ` (and computational-basis POVMs over `[RCLike 𝕜]`),
this module bridges `Matrix.IsCompletelyPositiveMap` and `Matrix.IsQuantumChannel` to the Choi
and Kraus theorem on `CStarMatrix`, characterizes trace preservation on Kraus maps, computes the
Hilbert–Schmidt adjoint of a Kraus channel, shows that quantum channels preserve POVMs under
Hilbert–Schmidt duality, and provides the standard computational-basis POVM `Matrix.stdBasisPOVM`.

## Main declarations

- `Matrix.stdBasisPOVM`, `Matrix.stdBasisPOVM_def`, `Matrix.stdBasisPOVM_apply`,
  `Matrix.isPOVM_stdBasisPOVM`, `Matrix.trace_stdBasisPOVM_mul`, `Matrix.trace_mul_stdBasisPOVM`:
  computational-basis projective POVM and its trace pairing.
- `Matrix.isCompletelyPositiveMap_iff_exists_kraus`, `Matrix.isTracePreservingMap_krausChannel_iff`,
  `Matrix.isQuantumChannel_iff_exists_kraus`, `Matrix.IsQuantumChannel.exists_kraus`: Kraus
  operator-sum characterization of completely positive maps and quantum channels.
- `Matrix.adjointMap_krausChannel`, `Matrix.IsQuantumChannel.adjointMap_one`,
  `Matrix.IsQuantumChannel.adjointMap_isPOVM`, `Matrix.trace_stdBasisPOVM_mul_apply_eq`:
  Heisenberg-picture Kraus adjoint, POVM preservation, and outcome probability duality.

## References

* Zachariah Malik, Quinn Langfitt, Zain Saleem, *Coherence Response in Noisy Quantum
  Measurements*, arXiv:2512.13949 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder

namespace Matrix

section StdBasisPOVM

variable (𝕜 m : Type*) [RCLike 𝕜] [DecidableEq m]

/-- The computational-basis projective POVM `k ↦ Matrix.single k k (1 : 𝕜)` on `Matrix m m 𝕜`.
-/
def stdBasisPOVM : m → Matrix m m 𝕜 :=
  fun k ↦ Matrix.single k k (1 : 𝕜)

/-- Definitional expansion of `Matrix.stdBasisPOVM`. -/
theorem stdBasisPOVM_def :
    stdBasisPOVM 𝕜 m = fun k ↦ Matrix.single k k (1 : 𝕜) := by
  ext k i j
  simp [stdBasisPOVM]

variable {𝕜 m}

/-- Entrywise evaluation of `Matrix.stdBasisPOVM`. -/
@[simp, grind =]
theorem stdBasisPOVM_apply (k i j : m) :
    stdBasisPOVM 𝕜 m k i j = if i = k ∧ j = k then 1 else 0 := by
  simp [stdBasisPOVM, Matrix.single, eq_comm]

/-- Each element of `Matrix.stdBasisPOVM` is positive semidefinite. -/
theorem posSemidef_stdBasisPOVM [Finite m] (k : m) : (stdBasisPOVM 𝕜 m k).PosSemidef := by
  have := Fintype.ofFinite m
  have hsingle : stdBasisPOVM 𝕜 m k = Matrix.diagonal (fun i ↦ if i = k then (1 : 𝕜) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [stdBasisPOVM_apply]
    · simp only [stdBasisPOVM_apply, Matrix.diagonal_apply_ne _ hij]
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hij
      · rfl
  rw [hsingle]
  refine PosSemidef.diagonal fun i ↦ ?_
  split_ifs <;> norm_num

/-- The computational-basis projectors form a valid POVM (`Matrix.IsPOVM`). -/
theorem isPOVM_stdBasisPOVM [Fintype m] : IsPOVM (stdBasisPOVM 𝕜 m) := by
  refine (isPOVM_iff).mpr ⟨posSemidef_stdBasisPOVM, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, stdBasisPOVM_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hx
    · exact absurd (hx.1.trans hx.2.symm) hij
    · rfl

/-- Multiplying on the left by `stdBasisPOVM 𝕜 m k` extracts the `(k, k)` diagonal entry via
trace. -/
@[simp]
theorem trace_stdBasisPOVM_mul [Fintype m] (k : m) (ρ : Matrix m m 𝕜) :
    (stdBasisPOVM 𝕜 m k * ρ).trace = ρ k k := by
  simp only [trace, diag_apply, Matrix.mul_apply, stdBasisPOVM_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · simp
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hik]
  · simp

/-- Multiplying on the right by `stdBasisPOVM 𝕜 m k` extracts the `(k, k)` diagonal entry via
trace. -/
@[simp]
theorem trace_mul_stdBasisPOVM [Fintype m] (k : m) (ρ : Matrix m m 𝕜) :
    (ρ * stdBasisPOVM 𝕜 m k).trace = ρ k k := by
  rw [trace_mul_comm, trace_stdBasisPOVM_mul]

end StdBasisPOVM

section KrausCharacterization

private def liftToCStar {m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun M := CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm M))
  map_add' X Y := by
    change CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y)) =
      CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X)) +
        CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm Y))
    rw [map_add]
    rfl
  map_smul' c X := by
    change CStarMatrix.ofMatrix (Φ (c • CStarMatrix.ofMatrix.symm X)) =
      c • CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X))
    rw [map_smul]
    rfl

private lemma liftToCStar_apply {m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : CStarMatrix m m ℂ) :
    liftToCStar Φ M = CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm M)) := rfl

private lemma block_map_liftToCStar {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)) :
    CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv (M.map (liftToCStar Φ))) =
      idTensorMap (Fin k) Φ
        (CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rfl

/-- **Kraus Representation Theorem** for completely positive linear maps between matrix algebras:
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` is completely positive iff `Φ = krausChannel K` for some
family `K : (m × n) → Matrix n m ℂ`. -/
theorem isCompletelyPositiveMap_iff_exists_kraus {m n : Type*}
    [Fintype m] [Fintype n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔ ∃ K : (m × n) → Matrix n m ℂ, Φ = krausChannel K := by
  classical
  constructor
  · intro hΦ
    have hcp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)),
        0 ≤ M → 0 ≤ M.map (liftToCStar Φ) := by
      intro k M hM
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef,
        block_map_liftToCStar]
      apply hΦ k
      rw [← CStarMatrix.nonneg_iff_posSemidef, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
      exact hM
    obtain ⟨K', hK'⟩ :=
      (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus (liftToCStar Φ)).mp hcp
    refine ⟨fun s ↦ (CStarMatrix.ofMatrix.symm (K' s))ᴴ, ?_⟩
    ext1 X
    have hX := congrArg CStarMatrix.ofMatrix.symm (hK' (CStarMatrix.ofMatrix X))
    simp only [liftToCStar_apply, Equiv.symm_apply_apply] at hX
    rw [hX]
    ext i j
    simp only [krausChannel_apply, Matrix.sum_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul : CStarMatrix.ofMatrix.symm ((K' s).conjTranspose * CStarMatrix.ofMatrix X * K' s) =
        (CStarMatrix.ofMatrix.symm (K' s))ᴴ * X *
          ((CStarMatrix.ofMatrix.symm (K' s))ᴴ)ᴴ := by
      ext a b
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
        CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, conjTranspose_conjTranspose]
    exact congrFun (congrFun hmul i) j
  · rintro ⟨K, rfl⟩ k X hX
    have hleft (r : m × n) (a : Fin k) (i : n) (d : Fin k) (q : m) :
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r) * X) (a, i) (d, q) =
          ∑ p : m, K r i p * X (a, p) (d, q) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        simp [hca.symm]
      · simp
    have hsum : idTensorMap (Fin k) (krausChannel K) X =
        ∑ r : m × n, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r) * X *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r)ᴴ := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp only [idTensorMap_apply, krausChannel_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, hleft, Matrix.conjTranspose_apply,
        Matrix.kronecker_apply, Matrix.one_apply, Matrix.submatrix_apply]
      rw [Finset.sum_eq_single b]
      · simp [Finset.sum_mul, mul_assoc]
      · intro d _ hdb
        simp [hdb.symm]
      · simp
    rw [hsum]
    exact posSemidef_sum _ fun r _ ↦
      hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r)

/-- A Kraus map `krausChannel K` is trace-preserving iff `∑ r, (K r)ᴴ * K r = 1`. -/
theorem isTracePreservingMap_krausChannel_iff {ι m n : Type*}
    [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] (K : ι → Matrix n m ℂ) :
    IsTracePreservingMap (krausChannel K) ↔ ∑ r, (K r)ᴴ * K r = 1 := by
  classical
  constructor
  · intro htp
    ext i j
    have htr : ((∑ r, (K r)ᴴ * K r) * Matrix.single j i (1 : ℂ)).trace =
        (Matrix.single j i (1 : ℂ)).trace := by
      calc ((∑ r, (K r)ᴴ * K r) * Matrix.single j i (1 : ℂ)).trace
          = ∑ r, ((K r)ᴴ * K r * Matrix.single j i (1 : ℂ)).trace := by
            rw [Finset.sum_mul, trace_sum]
        _ = ∑ r, (K r * Matrix.single j i (1 : ℂ) * (K r)ᴴ).trace := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [trace_mul_cycle (K r) (Matrix.single j i (1 : ℂ)) (K r)ᴴ]
        _ = (krausChannel K (Matrix.single j i (1 : ℂ))).trace := by
            rw [krausChannel_apply, trace_sum]
        _ = (Matrix.single j i (1 : ℂ)).trace := htp _
    have hlhs : ((∑ r, (K r)ᴴ * K r) * Matrix.single j i (1 : ℂ)).trace =
        (∑ r, (K r)ᴴ * K r) i j := by
      simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro q _ hqj
          simp [hqj.symm]
        · simp
      · intro p _ hpi
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hpi.symm]
      · simp
    have hrhs : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix m m ℂ) i j := by
      simp only [trace, diag_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · exact absurd (hk.2.trans hk.1.symm) hij
        · rfl
    rw [← hlhs, htr, hrhs]
  · intro hK A
    simp only [krausChannel_apply, trace_sum]
    have hcyc (r : ι) : (K r * A * (K r)ᴴ).trace = ((K r)ᴴ * K r * A).trace := by
      rw [trace_mul_cycle]
    simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- Characterization of `Matrix.IsQuantumChannel` via Kraus operators. -/
theorem isQuantumChannel_iff_exists_kraus {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQuantumChannel Φ ↔
      ∃ K : (m × n) → Matrix n m ℂ, Φ = krausChannel K ∧ ∑ r, (K r)ᴴ * K r = 1 := by
  classical
  constructor
  · intro hΦ
    obtain ⟨K, rfl⟩ := (isCompletelyPositiveMap_iff_exists_kraus Φ).mp hΦ.isCompletelyPositiveMap
    exact ⟨K, rfl, (isTracePreservingMap_krausChannel_iff K).mp hΦ.isTracePreservingMap⟩
  · rintro ⟨K, rfl, hK⟩
    exact isQuantumChannel_krausChannel hK

/-- Every quantum channel `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` admits a Kraus representation
`Φ = krausChannel K` with `∑ r, (K r)ᴴ * K r = 1`. -/
theorem IsQuantumChannel.exists_kraus {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) :
    ∃ K : (m × n) → Matrix n m ℂ, Φ = krausChannel K ∧ ∑ r, (K r)ᴴ * K r = 1 :=
  (isQuantumChannel_iff_exists_kraus Φ).mp hΦ

end KrausCharacterization

section AdjointPOVM

/-- The Hilbert–Schmidt adjoint of a Kraus channel `krausChannel K` sends `P` to
`∑ r, (K r)ᴴ * P * K r`. -/
theorem adjointMap_krausChannel {𝕜 ι m n : Type*} [RCLike 𝕜] [Fintype ι] [Fintype m]
    [DecidableEq m] [Fintype n] (K : ι → Matrix n m 𝕜) (P : Matrix n n 𝕜) :
    adjointMap (krausChannel K) P = ∑ r, (K r)ᴴ * P * K r := by
  ext i j
  rw [adjointMap_apply, krausChannel_apply, Matrix.mul_sum, trace_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcyc : (P * (K r * Matrix.single j i (1 : 𝕜) * (K r)ᴴ)).trace =
      ((K r)ᴴ * P * K r * Matrix.single j i (1 : 𝕜)).trace := by
    calc (P * (K r * Matrix.single j i (1 : 𝕜) * (K r)ᴴ)).trace
        = ((K r)ᴴ * (P * (K r * Matrix.single j i (1 : 𝕜)))).trace := by
          rw [← Matrix.mul_assoc P, trace_mul_comm]
      _ = ((K r)ᴴ * P * K r * Matrix.single j i (1 : 𝕜)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hqj
      simp [hqj.symm]
    · simp
  · intro p _ hpi
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [hpi.symm]
  · simp

/-- The Hilbert–Schmidt adjoint of a quantum channel is unital. -/
theorem IsQuantumChannel.adjointMap_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsQuantumChannel Φ) :
    adjointMap Φ 1 = 1 :=
  hΦ.isTracePreservingMap.adjointMap_one

/-- Pushing a POVM backward through the Hilbert–Schmidt adjoint of a quantum channel yields a
valid POVM (`Matrix.IsPOVM`). -/
theorem IsQuantumChannel.adjointMap_isPOVM {κ m n : Type*} [Fintype κ] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsQuantumChannel Φ) {P : κ → Matrix n n ℂ} (hP : IsPOVM P) :
    IsPOVM (fun k ↦ adjointMap Φ (P k)) := by
  rw [isPOVM_iff] at hP ⊢
  refine ⟨fun k ↦ hΦ.isPositiveMap.adjointMap (hP.1 k), ?_⟩
  rw [← map_sum, hP.2, hΦ.adjointMap_one]

/-- Heisenberg-picture duality for computational-basis measurement outcomes:
`((stdBasisPOVM ℂ n k) * Φ ρ).trace = (adjointMap Φ (stdBasisPOVM ℂ n k) * ρ).trace`. -/
theorem trace_stdBasisPOVM_mul_apply_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (k : n) :
    (stdBasisPOVM ℂ n k * Φ ρ).trace = (adjointMap Φ (stdBasisPOVM ℂ n k) * ρ).trace :=
  (trace_mul_adjointMap_eq Φ (stdBasisPOVM ℂ n k) ρ).symm

end AdjointPOVM

end Matrix
