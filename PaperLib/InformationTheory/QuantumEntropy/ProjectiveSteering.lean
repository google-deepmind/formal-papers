module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Projective Quantum Measurements, Steering Assemblages, and Multi-Copy Linear Criteria

This module develops textbook projective quantum steering theory on finite-dimensional bipartite
complex matrix algebras `Matrix (m × n) (m × n) ℂ` under standard Lean axioms.

## Main declarations

* `Matrix.IsProjectiveMeasurement`, `Matrix.unitaryBasisPVM`: finite-outcome orthogonal
  projective measurements and rank-one projectors associated with an orthonormal unitary basis.
* `Matrix.steeringAssemblage`, `Matrix.HasProjectiveLHS`, `Matrix.IsProjectivelySteerable`:
  Bob's conditional unnormalized post-measurement steering assemblage and Wiseman–Jones–Doherty
  local hidden state (LHS) models over arbitrary probability spaces, together with unsteerability
  of product states and finite convex combinations of product states.
* `Matrix.bipartiteTensorPower`, `Matrix.IsKCopyProjectivelySteerable`,
  `Matrix.HasProjectiveSteeringSuperactivation`: `k`-copy bipartite Kronecker tensor powers on
  `(Fin k → m) × (Fin k → n)`, `k`-copy projective steerability, superactivation, and `k`-copy
  monotonicity (`Matrix.IsDensityMatrix.hasProjectiveLHS_of_bipartiteTensorPower`).
* `Matrix.conjBasisAssemblageCorr`, `Matrix.HasProjectiveLHS.avg_conjBasisAssemblageCorr_le`,
  `Matrix.not_hasProjectiveLHS_fin_two_of_forall_corr_eq`,
  `Matrix.not_hasProjectiveLHS_fin_of_forall_corr_eq`: finite-unitary-ensemble linear steering
  inequalities, the two-qubit computational/Hadamard criterion `(1 + (√2)⁻¹) / 2`, and the
  general-dimension `ℤ₄ᵈ`-phased discrete Fourier criterion `√(2d - 1) / d`.

## Formalization Notes

None.

## References

* Narayan S Iyer, Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum
  correlations through implicit bounds*, arXiv:2510.07241 (2025) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

universe u v

namespace Matrix

/-! ### 1. Projective measurements, steering assemblages, and local hidden state models -/

section MeasurementsAndLHS

/-- A finite-outcome family `P : O → Matrix m m ℂ` is a projective measurement (PVM) if its
elements are mutually orthogonal Hermitian idempotents summing to the identity matrix. -/
def IsProjectiveMeasurement {m : Type u} {O : Type*} [Fintype m] [DecidableEq m]
    [Fintype O] [DecidableEq O] (P : O → Matrix m m ℂ) : Prop :=
  (∀ a, (P a).IsHermitian) ∧ (∀ a b, P a * P b = if a = b then P a else 0) ∧ ∑ a, P a = 1

/-- Definitional expansion of `Matrix.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_def {m : Type u} {O : Type*} [Fintype m] [DecidableEq m]
    [Fintype O] [DecidableEq O] (P : O → Matrix m m ℂ) :
    IsProjectiveMeasurement P =
      ((∀ a, (P a).IsHermitian) ∧ (∀ a b, P a * P b = if a = b then P a else 0) ∧
        ∑ a, P a = 1) := by rfl

@[simp, grind =] theorem isProjectiveMeasurement_iff {m : Type u} {O : Type*} [Fintype m]
    [DecidableEq m] [Fintype O] [DecidableEq O] {P : O → Matrix m m ℂ} :
    IsProjectiveMeasurement P ↔
      (∀ a, (P a).IsHermitian) ∧ (∀ a b, P a * P b = if a = b then P a else 0) ∧
        ∑ a, P a = 1 := by rfl

/-- Every element `P a` of a projective measurement is positive semidefinite. -/
theorem IsProjectiveMeasurement.posSemidef {m : Type u} {O : Type*} [Fintype m] [DecidableEq m]
    [Fintype O] [DecidableEq O] {P : O → Matrix m m ℂ} (hP : IsProjectiveMeasurement P) (a : O) :
    (P a).PosSemidef := by
  have hidem : P a * P a = P a := by simpa using hP.2.1 a a
  have h : P a = (P a)ᴴ * P a := by rw [(hP.1 a).eq, hidem]
  rw [h]
  exact posSemidef_conjTranspose_mul_self (P a)

/-- The rank-one projective measurement onto the columns of a unitary matrix
`U : Matrix.unitaryGroup m ℂ`, given by `(unitaryBasisPVM U b) i j = U.1 i b * star (U.1 j b)`. -/
def unitaryBasisPVM {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (b : m) : Matrix m m ℂ :=
  Matrix.of fun i j ↦ U.val i b * star (U.val j b)

/-- Definitional expansion of `Matrix.unitaryBasisPVM`. -/
theorem unitaryBasisPVM_def {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (b : m) :
    unitaryBasisPVM U b = Matrix.of fun i j ↦ U.val i b * star (U.val j b) := by rfl

@[simp, grind =] theorem unitaryBasisPVM_apply {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (b i j : m) :
    unitaryBasisPVM U b i j = U.val i b * star (U.val j b) := by rfl

/-- The rank-one projectors onto the columns of a unitary matrix form a projective measurement. -/
theorem isProjectiveMeasurement_unitaryBasisPVM {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) : IsProjectiveMeasurement (unitaryBasisPVM U) := by
  have hU_left : (U.val)ᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property
  have hU_right : U.val * (U.val)ᴴ = 1 := mem_unitaryGroup_iff.mp U.property
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_, ?_⟩
  · ext i j
    simp [conjTranspose_apply, unitaryBasisPVM_apply, mul_comm]
  · ext i j
    have hcol : ∑ k : m, star (U.val k a) * U.val k b = (1 : Matrix m m ℂ) a b := by
      simpa [Matrix.mul_apply, conjTranspose_apply] using congr_fun₂ hU_left a b
    have hmul :
        (unitaryBasisPVM U a * unitaryBasisPVM U b) i j =
          U.val i a * (∑ k : m, star (U.val k a) * U.val k b) * star (U.val j b) := by
      simp only [Matrix.mul_apply, unitaryBasisPVM_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, hcol]
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply, unitaryBasisPVM_apply]
  · ext i j
    simpa [Matrix.sum_apply, unitaryBasisPVM_apply, Matrix.mul_apply, conjTranspose_apply] using
      congr_fun₂ hU_right i j

/-- Bob's conditional unnormalized post-measurement assemblage `Tr₁((P a ⊗ I_n) ρ)` induced by
Alice's measurement family `P : O → Matrix m m ℂ` on a bipartite matrix `ρ`. -/
def steeringAssemblage {m : Type u} {n : Type v} {O : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (P : O → Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ) (a : O) :
    Matrix n n ℂ :=
  Matrix.partialTraceLeft ((P a ⊗ₖ (1 : Matrix n n ℂ)) * ρ)

/-- Definitional expansion of `Matrix.steeringAssemblage`. -/
theorem steeringAssemblage_def {m : Type u} {n : Type v} {O : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (P : O → Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ) (a : O) :
    steeringAssemblage P ρ a = Matrix.partialTraceLeft ((P a ⊗ₖ (1 : Matrix n n ℂ)) * ρ) := by rfl

@[simp, grind =] theorem steeringAssemblage_apply {m : Type u} {n : Type v} {O : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (P : O → Matrix m m ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) (a : O) (r s : n) :
    steeringAssemblage P ρ a r s = ∑ k : m, ∑ k' : m, P a k k' * ρ (k', r) (k, s) := by
  simp only [steeringAssemblage_def, partialTraceLeft_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    simp [hr'.symm]
  · simp

/-- A bipartite matrix `ρ : Matrix (m × n) (m × n) ℂ` admits a local hidden state (LHS) model for
projective measurements if there exists a probability space `(Λ, μ)` and a measurable family of
density matrices `σ : Λ → Matrix n n ℂ` reproducing Bob's steering assemblage for every finite
projective measurement `P : O → Matrix m m ℂ` via classical response probabilities `p a ω`. -/
def HasProjectiveLHS {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (Λ : Type (max u v)) (_ : MeasurableSpace Λ) (μ : Measure Λ)
    (_ : IsProbabilityMeasure μ) (σ : Λ → Matrix n n ℂ),
    (∀ ω, (σ ω).IsDensityMatrix) ∧
    AEStronglyMeasurable σ μ ∧
    ∀ (O : Type u) [Fintype O] [DecidableEq O] (P : O → Matrix m m ℂ),
      IsProjectiveMeasurement P →
      ∃ p : O → Λ → ℝ,
        (∀ a ω, 0 ≤ p a ω) ∧
        (∀ ω, ∑ a, p a ω = 1) ∧
        (∀ a, Integrable (fun ω ↦ (p a ω : ℂ) • σ ω) μ) ∧
        ∀ a, steeringAssemblage P ρ a = ∫ ω, (p a ω : ℂ) • σ ω ∂μ

/-- Definitional expansion of `Matrix.HasProjectiveLHS`. -/
theorem hasProjectiveLHS_def {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    ρ.HasProjectiveLHS =
      ∃ (Λ : Type (max u v)) (_ : MeasurableSpace Λ) (μ : Measure Λ)
        (_ : IsProbabilityMeasure μ) (σ : Λ → Matrix n n ℂ),
        (∀ ω, (σ ω).IsDensityMatrix) ∧
        AEStronglyMeasurable σ μ ∧
        ∀ (O : Type u) [Fintype O] [DecidableEq O] (P : O → Matrix m m ℂ),
          IsProjectiveMeasurement P →
          ∃ p : O → Λ → ℝ,
            (∀ a ω, 0 ≤ p a ω) ∧
            (∀ ω, ∑ a, p a ω = 1) ∧
            (∀ a, Integrable (fun ω ↦ (p a ω : ℂ) • σ ω) μ) ∧
            ∀ a, steeringAssemblage P ρ a = ∫ ω, (p a ω : ℂ) • σ ω ∂μ := by rfl

/-- A bipartite state `ρ` is projectively steerable from Alice to Bob if `ρ` is a density matrix
that admits no local hidden state model for projective measurements. -/
def IsProjectivelySteerable {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ¬ ρ.HasProjectiveLHS

/-- Definitional expansion of `Matrix.IsProjectivelySteerable`. -/
theorem isProjectivelySteerable_def {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    ρ.IsProjectivelySteerable = (ρ.IsDensityMatrix ∧ ¬ ρ.HasProjectiveLHS) := by rfl

@[simp, grind =] theorem isProjectivelySteerable_iff {m : Type u} {n : Type v} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ} :
    ρ.IsProjectivelySteerable ↔ ρ.IsDensityMatrix ∧ ¬ ρ.HasProjectiveLHS := by rfl

private lemma pvm_trace_mul_posSemidef {m : Type u} {O : Type*} [Fintype m] [DecidableEq m]
    [Fintype O] [DecidableEq O] {P : O → Matrix m m ℂ} (hP : IsProjectiveMeasurement P)
    {ρA : Matrix m m ℂ} (hA : ρA.PosSemidef) (a : O) :
    0 ≤ RCLike.re (P a * ρA).trace ∧
      ((RCLike.re (P a * ρA).trace : ℝ) : ℂ) = (P a * ρA).trace := by
  have hidem : P a * P a = P a := by simpa using hP.2.1 a a
  have htr : (P a * ρA).trace = (P a * ρA * (P a)ᴴ).trace := by
    rw [trace_mul_cycle, (hP.1 a).eq, hidem]
  have hpsd : (P a * ρA * (P a)ᴴ).PosSemidef := hA.mul_mul_conjTranspose_same (P a)
  rw [htr]
  rcases Complex.nonneg_iff.mp hpsd.trace_nonneg with ⟨hre, him⟩
  refine ⟨hre, ?_⟩
  apply Complex.ext
  · rfl
  · exact him

private lemma measure_finset_sum_univ {Λ ι : Type*} [MeasurableSpace Λ] (s : Finset ι)
    (ν : ι → Measure Λ) : (∑ i ∈ s, ν i) Set.univ = ∑ i ∈ s, ν i Set.univ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ih => simp [Finset.sum_cons, ih]

private lemma integrable_and_integral_finset_measure_sum {Λ ι E : Type*} [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (ν : ι → Measure Λ) (f : Λ → E)
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) ∧
      ∫ ω, f ω ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ ω, f ω ∂(ν i) := by
  induction s using Finset.cons_induction with
  | empty => simp [integrable_zero_measure]
  | cons i s his ih =>
    have hi : Integrable f (ν i) := hf i (Finset.mem_cons_self i s)
    have hs := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ⟨hi.add_measure hs.1, by rw [integral_add_measure hi hs.1, hs.2]⟩

/-- Any finite convex combination of product density matrices admits a local hidden state model
for projective measurements. -/
theorem hasProjectiveLHS_sum_kronecker {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : ℕ} {w : Fin r → ℝ} {ρA : Fin r → Matrix m m ℂ}
    {ρB : Fin r → Matrix n n ℂ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hA : ∀ i, (ρA i).IsDensityMatrix) (hB : ∀ i, (ρB i).IsDensityMatrix) :
    (∑ i, (w i : ℂ) • (ρA i ⊗ₖ ρB i)).HasProjectiveLHS := by
  let Λ : Type (max u v) := ULift.{max u v} (Fin r)
  let mΛ : MeasurableSpace Λ := ⊤
  let _ : MeasurableSpace Λ := mΛ
  have hmSing : MeasurableSingletonClass Λ := ⟨fun _ ↦ trivial⟩
  have hmDisc : DiscreteMeasurableSpace Λ := ⟨fun _ ↦ trivial⟩
  let ν : Fin r → Measure Λ := fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (ULift.up i)
  let μ : Measure Λ := ∑ i : Fin r, ν i
  have hprob : IsProbabilityMeasure μ := by
    refine isProbabilityMeasure_iff.mpr ?_
    rw [measure_finset_sum_univ]
    have hterm (i : Fin r) : ν i Set.univ = ENNReal.ofReal (w i) := by
      simp [ν, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw0 i), hw1, ENNReal.ofReal_one]
  refine ⟨Λ, mΛ, μ, hprob, fun ω ↦ ρB ω.down, fun ω ↦ hB ω.down,
    Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  intro O _ _ P hP
  refine ⟨fun a ω ↦ RCLike.re (P a * ρA ω.down).trace,
    fun a ω ↦ (pvm_trace_mul_posSemidef hP (hA ω.down).posSemidef a).1,
    fun ω ↦ ?_, ?_⟩
  · have hsum : ∑ a : O, (P a * ρA ω.down).trace = (ρA ω.down).trace := by
      rw [← trace_sum, ← Finset.sum_mul, hP.2.2, Matrix.one_mul]
    calc
      ∑ a : O, RCLike.re (P a * ρA ω.down).trace
          = RCLike.re (∑ a : O, (P a * ρA ω.down).trace) := (map_sum RCLike.re _ _).symm
      _ = RCLike.re (ρA ω.down).trace := by rw [hsum]
      _ = 1 := (hA ω.down).re_trace
  · have hint_single (a : O) (i : Fin r) :
        Integrable
          (fun ω : Λ ↦ ((RCLike.re (P a * ρA ω.down).trace : ℝ) : ℂ) • ρB ω.down) (ν i) :=
      (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨fun a ↦ (integrable_and_integral_finset_measure_sum Finset.univ ν _
      fun i _ ↦ hint_single a i).1, fun a ↦ ?_⟩
    have hLHS_eq :
        steeringAssemblage P (∑ i : Fin r, (w i : ℂ) • (ρA i ⊗ₖ ρB i)) a =
          ∑ i : Fin r, (w i : ℂ) • ((P a * ρA i).trace • ρB i) := by
      rw [steeringAssemblage_def, Matrix.mul_sum]
      have hpt_sum :
          ∀ s : Finset (Fin r), ∀ f : Fin r → Matrix (m × n) (m × n) ℂ,
            partialTraceLeft (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceLeft (f i) := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons j s hjs ih => rw [Finset.sum_cons, Finset.sum_cons, partialTraceLeft_add, ih]
      rw [hpt_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, partialTraceLeft_smul, ← mul_kronecker_mul, Matrix.one_mul,
        partialTraceLeft_kronecker]
    rw [hLHS_eq, (integrable_and_integral_finset_measure_sum Finset.univ ν _
      fun i _ ↦ hint_single a i).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ν]
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 i),
      (pvm_trace_mul_posSemidef hP (hA i).posSemidef a).2]
    ext p q
    simp [Complex.real_smul]

/-- Every product density matrix `ρA ⊗ₖ ρB` admits a local hidden state model for projective
measurements. -/
theorem IsDensityMatrix.hasProjectiveLHS_kronecker {m : Type u} {n : Type v} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {ρA : Matrix m m ℂ} {ρB : Matrix n n ℂ}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    (ρA ⊗ₖ ρB).HasProjectiveLHS := by
  simpa using hasProjectiveLHS_sum_kronecker (r := 1) (w := fun _ ↦ 1)
    (ρA := fun _ ↦ ρA) (ρB := fun _ ↦ ρB) (fun _ ↦ zero_le_one) (by simp)
    (fun _ ↦ hA) (fun _ ↦ hB)

end MeasurementsAndLHS

/-! ### 2. `k`-copy bipartite tensor power and `k`-copy steerability monotonicity -/

section KCopySteering

/-- The `k`-copy bipartite tensor power of `ρ : Matrix (m × n) (m × n) ℂ`, reindexed onto
`((Fin k → m) × (Fin k → n))` so that Alice holds `Fin k → m` and Bob holds `Fin k → n`. -/
def bipartiteTensorPower {m : Type u} {n : Type v} (k : ℕ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    Matrix ((Fin k → m) × (Fin k → n)) ((Fin k → m) × (Fin k → n)) ℂ :=
  (Matrix.piKronecker fun _ : Fin k ↦ ρ).submatrix
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ m) (fun _ ↦ n)).symm
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ m) (fun _ ↦ n)).symm

/-- Definitional expansion of `Matrix.bipartiteTensorPower`. -/
theorem bipartiteTensorPower_def {m : Type u} {n : Type v} (k : ℕ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    bipartiteTensorPower k ρ =
      (Matrix.piKronecker fun _ : Fin k ↦ ρ).submatrix
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ m) (fun _ ↦ n)).symm
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ m) (fun _ ↦ n)).symm := by rfl

@[simp, grind =] theorem bipartiteTensorPower_apply {m : Type u} {n : Type v} (k : ℕ)
    (ρ : Matrix (m × n) (m × n) ℂ) (p q : (Fin k → m) × (Fin k → n)) :
    bipartiteTensorPower k ρ p q = ∏ j : Fin k, ρ (p.1 j, p.2 j) (q.1 j, q.2 j) := by
  simp [bipartiteTensorPower_def, piKronecker_apply]

/-- The `k`-copy bipartite tensor power of a density matrix is a density matrix. -/
theorem IsDensityMatrix.bipartiteTensorPower {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    {k : ℕ} {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    (Matrix.bipartiteTensorPower k ρ).IsDensityMatrix := by
  rw [bipartiteTensorPower_def, isDensityMatrix_submatrix_equiv]
  exact isDensityMatrix_iff.mpr
    ⟨PosSemidef.piKronecker fun _ ↦ hρ.posSemidef, by simp [trace_piKronecker, hρ.trace]⟩

/-- A bipartite matrix `ρ` is `k`-copy projectively steerable if its `k`-copy bipartite tensor
power `bipartiteTensorPower k ρ` is projectively steerable. -/
def IsKCopyProjectivelySteerable {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (k : ℕ) (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  (bipartiteTensorPower k ρ).IsProjectivelySteerable

/-- Definitional expansion of `Matrix.IsKCopyProjectivelySteerable`. -/
theorem isKCopyProjectivelySteerable_def {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (k : ℕ) (ρ : Matrix (m × n) (m × n) ℂ) :
    IsKCopyProjectivelySteerable k ρ =
      (bipartiteTensorPower k ρ).IsProjectivelySteerable := by rfl

@[simp, grind =] theorem isKCopyProjectivelySteerable_iff {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    {ρ : Matrix (m × n) (m × n) ℂ} :
    IsKCopyProjectivelySteerable k ρ ↔
      (bipartiteTensorPower k ρ).IsProjectivelySteerable := by rfl

/-- A bipartite density matrix `ρ` exhibits `k`-copy projective steering superactivation if `ρ`
admits a single-copy projective LHS model while its `k`-copy tensor power is projectively
steerable. -/
def HasProjectiveSteeringSuperactivation {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (k : ℕ) (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ρ.HasProjectiveLHS ∧ IsKCopyProjectivelySteerable k ρ

/-- Definitional expansion of `Matrix.HasProjectiveSteeringSuperactivation`. -/
theorem hasProjectiveSteeringSuperactivation_def {m : Type u} {n : Type v} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (k : ℕ) (ρ : Matrix (m × n) (m × n) ℂ) :
    HasProjectiveSteeringSuperactivation k ρ =
      (ρ.IsDensityMatrix ∧ ρ.HasProjectiveLHS ∧ IsKCopyProjectivelySteerable k ρ) := by rfl

@[simp, grind =] theorem hasProjectiveSteeringSuperactivation_iff {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    {ρ : Matrix (m × n) (m × n) ℂ} :
    HasProjectiveSteeringSuperactivation k ρ ↔
      ρ.IsDensityMatrix ∧ ρ.HasProjectiveLHS ∧ IsKCopyProjectivelySteerable k ρ := by rfl

private lemma isProjectiveMeasurement_subsystemLift {m : Type u} {O : Type*} [Fintype m]
    [DecidableEq m] [Fintype O] [DecidableEq O] {k : ℕ} (i₀ : Fin k)
    {P : O → Matrix m m ℂ} (hP : IsProjectiveMeasurement P) :
    IsProjectiveMeasurement
      (fun a ↦ Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (P a)) := by
  refine ⟨fun a ↦ (hP.1 a).subsystemLift i₀, fun a b ↦ ?_, ?_⟩
  · rw [← subsystemLift_mul, hP.2.1 a b]
    split_ifs <;> simp
  · have hsum :
        ∀ s : Finset O,
          ∑ a ∈ s, Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (P a) =
            Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (∑ a ∈ s, P a) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, subsystemLift_add, ih]
    rw [hsum, hP.2.2, subsystemLift_one]

private lemma prod_eq_prod_ne_mul {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (i₀ : α) (f : α → M) :
    (∏ j : α, f j) = (∏ j : {j : α // j ≠ i₀}, f j.val) * f i₀ := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀), mul_comm]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀) (fun _ ↦ by simp) f

private lemma marginal_steeringAssemblage_bipartiteTensorPower {m : Type u} {n : Type v}
    {O : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ} (i₀ : Fin k)
    (P : O → Matrix m m ℂ) {ρ : Matrix (m × n) (m × n) ℂ} (htr : ρ.trace = 1) (a : O) :
    Matrix.marginal (α := fun _ : Fin k ↦ n) i₀
        (steeringAssemblage
          (fun b ↦ Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (P b))
          (bipartiteTensorPower k ρ) a) =
      steeringAssemblage P ρ a := by
  ext r s
  rw [marginal_apply, steeringAssemblage_apply]
  have hinner (τB : {j : Fin k // j ≠ i₀} → n) :
      steeringAssemblage
          (fun b ↦ Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (P b))
          (bipartiteTensorPower k ρ) a
          ((piSplitRight i₀ (fun _ : Fin k ↦ n)).symm (τB, r))
          ((piSplitRight i₀ (fun _ : Fin k ↦ n)).symm (τB, s)) =
        (∑ τA : {j : Fin k // j ≠ i₀} → m, ∏ j : {j : Fin k // j ≠ i₀},
          ρ (τA j, τB j) (τA j, τB j)) *
          ∑ k₁ : m, ∑ k₂ : m, P a k₁ k₂ * ρ (k₂, r) (k₁, s) := by
    rw [steeringAssemblage_apply,
      ← Equiv.sum_comp (piSplitRight i₀ (fun _ : Fin k ↦ m)).symm]
    simp_rw [← Equiv.sum_comp (piSplitRight i₀ (fun _ : Fin k ↦ m)).symm]
    simp only [Fintype.sum_prod_type]
    have hcond (τA₁ τA₂ : {j : Fin k // j ≠ i₀} → m) (k₁ k₂ : m) :
        (∀ j : Fin k, j ≠ i₀ →
          (piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₁, k₁) j =
            (piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₂, k₂) j) ↔ τA₁ = τA₂ := by
      constructor
      · intro h
        ext ⟨j, hj⟩
        have h' := h j hj
        rwa [piSplitRight_symm_apply_ne hj, piSplitRight_symm_apply_ne hj] at h'
      · rintro rfl j hj
        rw [piSplitRight_symm_apply_ne hj, piSplitRight_symm_apply_ne hj]
    have hprod (τA : {j : Fin k // j ≠ i₀} → m) (k₁ k₂ : m) :
        bipartiteTensorPower k ρ
            ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA, k₂),
              (piSplitRight i₀ (fun _ : Fin k ↦ n)).symm (τB, r))
            ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA, k₁),
              (piSplitRight i₀ (fun _ : Fin k ↦ n)).symm (τB, s)) =
          (∏ j : {j : Fin k // j ≠ i₀}, ρ (τA j, τB j) (τA j, τB j)) * ρ (k₂, r) (k₁, s) := by
      rw [bipartiteTensorPower_apply, prod_eq_prod_ne_mul i₀]
      congr 1
      · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        simp only [piSplitRight_symm_apply_ne hj]
      · simp only [piSplitRight_symm_apply_self]
    have hentry (τA₁ τA₂ : {j : Fin k // j ≠ i₀} → m) (k₁ k₂ : m) :
        Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (P a)
            ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₁, k₁))
            ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₂, k₂)) =
          if τA₁ = τA₂ then P a k₁ k₂ else 0 := by
      rw [subsystemLift_apply, piSplitRight_symm_apply_self, piSplitRight_symm_apply_self]
      simp only [hcond]
    have hstep (τA₁ : {j : Fin k // j ≠ i₀} → m) (k₁ : m) :
        ∑ τA₂ : {j : Fin k // j ≠ i₀} → m, ∑ k₂ : m,
            Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (P a)
              ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₁, k₁))
              ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₂, k₂)) *
            bipartiteTensorPower k ρ
              ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₂, k₂),
                (piSplitRight i₀ (fun _ : Fin k ↦ n)).symm (τB, r))
              ((piSplitRight i₀ (fun _ : Fin k ↦ m)).symm (τA₁, k₁),
                (piSplitRight i₀ (fun _ : Fin k ↦ n)).symm (τB, s)) =
          (∏ j : {j : Fin k // j ≠ i₀}, ρ (τA₁ j, τB j) (τA₁ j, τB j)) *
            ∑ k₂ : m, P a k₁ k₂ * ρ (k₂, r) (k₁, s) := by
      simp_rw [hentry]
      rw [Finset.sum_eq_single τA₁]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [hprod τA₁ k₁ k₂]
        ring
      · intro τA₂ _ hne
        exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ τA₁) hmem
    simp_rw [hstep, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  simp_rw [hinner]
  rw [← Finset.sum_mul]
  have htrace_prod :
      (∑ τB : {j : Fin k // j ≠ i₀} → n,
        ∑ τA : {j : Fin k // j ≠ i₀} → m,
          ∏ j : {j : Fin k // j ≠ i₀}, ρ (τA j, τB j) (τA j, τB j)) = 1 := by
    have hswap :
        (∑ τB : {j : Fin k // j ≠ i₀} → n,
          ∑ τA : {j : Fin k // j ≠ i₀} → m,
            ∏ j : {j : Fin k // j ≠ i₀}, ρ (τA j, τB j) (τA j, τB j)) =
          ∑ p : ({j : Fin k // j ≠ i₀} → m) × ({j : Fin k // j ≠ i₀} → n),
            ∏ j : {j : Fin k // j ≠ i₀}, ρ (p.1 j, p.2 j) (p.1 j, p.2 j) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hswap, ← Equiv.sum_comp
      (Equiv.arrowProdEquivProdArrow {j : Fin k // j ≠ i₀} (fun _ ↦ m) (fun _ ↦ n))]
    have hps :
        (∑ g : {j : Fin k // j ≠ i₀} → m × n,
            ∏ j : {j : Fin k // j ≠ i₀}, ρ (g j) (g j)) =
          ∏ _ : {j : Fin k // j ≠ i₀}, ∑ x : m × n, ρ x x :=
      (Fintype.prod_sum fun (_ : {j : Fin k // j ≠ i₀}) (x : m × n) ↦ ρ x x).symm
    change (∑ g : {j : Fin k // j ≠ i₀} → m × n,
      ∏ j : {j : Fin k // j ≠ i₀}, ρ (g j) (g j)) = 1
    rw [hps]
    have htr' : (∑ x : m × n, ρ x x) = 1 := by simpa [Matrix.trace, diag_apply] using htr
    simp [htr']
  rw [htrace_prod, one_mul]

/-- Monotonicity of projective LHS models under tensor powers: for `k ≥ 1`, if the `k`-copy
bipartite tensor power of a density matrix `ρ` admits a projective LHS model, then `ρ` itself
admits a projective LHS model. -/
theorem IsDensityMatrix.hasProjectiveLHS_of_bipartiteTensorPower {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ} (hk : 1 ≤ k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix)
    (hLHS : (Matrix.bipartiteTensorPower k ρ).HasProjectiveLHS) :
    ρ.HasProjectiveLHS := by
  let i₀ : Fin k := ⟨0, hk⟩
  let L := Matrix.marginalCLM (𝕜 := ℂ) (α := fun _ : Fin k ↦ n) i₀
  rcases hLHS with ⟨Λ, mΛ, μ, hprob, σK, hσ_dens, hσ_meas, hσ_resp⟩
  refine ⟨Λ, mΛ, μ, hprob, fun ω ↦ Matrix.marginal (α := fun _ : Fin k ↦ n) i₀ (σK ω),
    fun ω ↦ isDensityMatrix_iff.mpr
      ⟨(hσ_dens ω).posSemidef.marginal, by rw [trace_marginal, (hσ_dens ω).trace]⟩,
    ?_, ?_⟩
  · simpa only [L, marginalCLM_apply] using L.continuous.comp_aestronglyMeasurable hσ_meas
  · intro O _ _ P hP
    rcases hσ_resp O (fun a ↦ Matrix.subsystemLift (α := fun _ : Fin k ↦ m) i₀ (P a))
        (isProjectiveMeasurement_subsystemLift i₀ hP) with ⟨p, hp0, hp1, hp_int, hp_eq⟩
    refine ⟨p, hp0, hp1, fun a ↦ ?_, fun a ↦ ?_⟩
    · simpa only [L, marginalCLM_apply, marginal_smul] using L.integrable_comp (hp_int a)
    · rw [← marginal_steeringAssemblage_bipartiteTensorPower i₀ P hρ.trace a,
        hp_eq a, ← marginalCLM_apply, ← L.integral_comp_comm (hp_int a)]
      simp only [L, marginalCLM_apply, marginal_smul]

/-- Monotonicity of projective steerability under tensor powers: if `ρ` is single-copy
projectively steerable, then `ρ` is `k`-copy projectively steerable for every `k ≥ 1`. -/
theorem IsProjectivelySteerable.isKCopyProjectivelySteerable {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ} (hk : 1 ≤ k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hst : ρ.IsProjectivelySteerable) :
    IsKCopyProjectivelySteerable k ρ :=
  ⟨hst.1.bipartiteTensorPower,
    fun hLHS ↦ hst.2 (hst.1.hasProjectiveLHS_of_bipartiteTensorPower hk hLHS)⟩

end KCopySteering

/-! ### 3. Finite-unitary-ensemble linear steering inequality and concrete bounds -/

section EnsembleSteeringCriteria

/-- The conjugate-basis steering correlation functional associated with a unitary basis
`U : Matrix.unitaryGroup m ℂ` on a bipartite matrix `ρ : Matrix (m × m) (m × m) ℂ`. -/
def conjBasisAssemblageCorr {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (ρ : Matrix (m × m) (m × m) ℂ) : ℝ :=
  ∑ b : m, RCLike.re (∑ r : m, ∑ s : m,
    U.val r b * steeringAssemblage (unitaryBasisPVM U) ρ b r s * star (U.val s b))

/-- Definitional expansion of `Matrix.conjBasisAssemblageCorr`. -/
theorem conjBasisAssemblageCorr_def {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (ρ : Matrix (m × m) (m × m) ℂ) :
    conjBasisAssemblageCorr U ρ =
      ∑ b : m, RCLike.re (∑ r : m, ∑ s : m,
        U.val r b * steeringAssemblage (unitaryBasisPVM U) ρ b r s * star (U.val s b)) := by rfl

private def quadFormReCLM {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (b : m) : Matrix m m ℂ →L[ℝ] ℝ where
  toFun M := RCLike.re (∑ r : m, ∑ s : m, (U : Matrix m m ℂ) r b * M r s *
    star ((U : Matrix m m ℂ) s b))
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, map_add]
  map_smul' c M := by
    have hM (r s : m) : (c • M) r s = (c : ℂ) * M r s := by
      simp [Complex.real_smul]
    simp_rw [hM]
    have h :
        (∑ r : m, ∑ s : m, (U : Matrix m m ℂ) r b * ((c : ℂ) * M r s) *
            star ((U : Matrix m m ℂ) s b)) =
          (c : ℂ) * ∑ r : m, ∑ s : m, (U : Matrix m m ℂ) r b * M r s *
            star ((U : Matrix m m ℂ) s b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h]
    simp
  cont := by
    have hfun :
        (fun M : Matrix m m ℂ ↦ RCLike.re (∑ r : m, ∑ s : m,
          (U : Matrix m m ℂ) r b * M r s * star ((U : Matrix m m ℂ) s b))) =
        fun M : Matrix m m ℂ ↦ Complex.re (∑ r : m, ∑ s : m,
          (U : Matrix m m ℂ) r b * M r s * star ((U : Matrix m m ℂ) s b)) := by
      ext M
      simp
    rw [hfun]
    refine Complex.continuous_re.comp <| continuous_finsetSum _ fun r _ ↦
      continuous_finsetSum _ fun s _ ↦ ?_
    exact (continuous_const.mul (continuous_id.matrix_elem r s)).mul continuous_const

private lemma quadFormReCLM_eq_spectral_sum {m : Type u} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (b : m) {τ : Matrix m m ℂ} (hτ : τ.IsDensityMatrix) :
    quadFormReCLM U b τ =
      ∑ k : m, hτ.isHermitian.eigenvalues k *
        ‖∑ r : m, (U : Matrix m m ℂ) r b *
          (hτ.isHermitian.eigenvectorUnitary : Matrix m m ℂ) r k‖ ^ 2 := by
  let u : m → ℂ := fun r ↦ (U : Matrix m m ℂ) r b
  let w : m → m → ℂ := fun k r ↦ (hτ.isHermitian.eigenvectorUnitary : Matrix m m ℂ) r k
  let lam : m → ℝ := hτ.isHermitian.eigenvalues
  have hexpand :
      (∑ r : m, ∑ s : m, u r * τ r s * star (u s)) =
        ∑ k : m, (lam k : ℂ) *
          ((∑ r : m, u r * w k r) * star (∑ s : m, u s * w k s)) := by
    have hτ_eq (r s : m) :
        u r * τ r s * star (u s) =
          ∑ k : m, (lam k : ℂ) * (u r * w k r * star (u s) * star (w k s)) := by
      rw [hτ.isHermitian.apply_eq_sum_eigenvalues r s]
      simp only [RCLike.ofReal_eq_complex_ofReal, Finset.mul_sum, Finset.sum_mul, lam, w]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hτ_eq]
    have h3 :
        (∑ r : m, ∑ s : m, ∑ k : m,
            (lam k : ℂ) * (u r * w k r * star (u s) * star (w k s))) =
          ∑ k : m, ∑ r : m, ∑ s : m,
            (lam k : ℂ) * (u r * w k r * star (u s) * star (w k s)) := by
      conv_lhs =>
        arg 2; ext r
        rw [Finset.sum_comm]
      exact Finset.sum_comm
    rw [h3]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [star_mul]
    ring
  change RCLike.re (∑ r : m, ∑ s : m, u r * τ r s * star (u s)) =
    ∑ k : m, lam k * ‖∑ r : m, u r * w k r‖ ^ 2
  rw [hexpand, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnorm :
      (∑ r : m, u r * w k r) * star (∑ s : m, u s * w k s) =
        ((‖∑ r : m, u r * w k r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, ← Complex.ofReal_mul]
  exact RCLike.ofReal_re _

private lemma norm_eigenvectorUnitary_col {m : Type u} [Fintype m] [DecidableEq m]
    (W : Matrix.unitaryGroup m ℂ) (k : m) :
    ‖(WithLp.toLp 2 fun r : m ↦ W.val r k : EuclideanSpace ℂ m)‖ = 1 := by
  let ξ : EuclideanSpace ℂ m := WithLp.toLp 2 fun r : m ↦ W.val r k
  have hW : (W.val)ᴴ * W.val = 1 := mem_unitaryGroup_iff'.mp W.property
  have hcol : ∑ r : m, star (W.val r k) * W.val r k = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply] using congr_fun₂ hW k k
  have hsq : ‖ξ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hre := congr_arg Complex.re hcol
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hz : star (W.val r k) * W.val r k = ((‖W.val r k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change ‖W.val r k‖ ^ 2 = (star (W.val r k) * W.val r k).re
    rw [hz, Complex.ofReal_re]
  nlinarith [norm_nonneg ξ]

private lemma integrable_and_integral_finset_sum {Λ ι : Type*} [MeasurableSpace Λ]
    {μ : Measure Λ} (s : Finset ι) {f : ι → Λ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    have hi : Integrable (f i) μ := hf i (Finset.mem_cons_self i s)
    have hs := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    simp only [Finset.sum_cons]
    exact ⟨hi.add hs.1, by rw [integral_add hi hs.1, hs.2]⟩

/-- General finite-unitary-ensemble linear steering inequality: if `ρ` admits a projective LHS
model and the average over `s : S` of `max_b ‖∑_r (U s)_{r, b} ξ_r‖²` is at most `C` for every
unit vector `ξ`, then the ensemble-averaged correlation functional of `ρ` is at most `C`. -/
theorem HasProjectiveLHS.avg_conjBasisAssemblageCorr_le
    {m : Type u} [Fintype m] [DecidableEq m] [Nonempty m]
    {S : Type*} [Fintype S] [Nonempty S]
    (U : S → Matrix.unitaryGroup m ℂ) {ρ : Matrix (m × m) (m × m) ℂ}
    (hLHS : ρ.HasProjectiveLHS) {C : ℝ}
    (hC : ∀ ξ : EuclideanSpace ℂ m, ‖ξ‖ = 1 →
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
        Finset.univ.sup' Finset.univ_nonempty
          (fun b : m ↦ ‖∑ r : m, (U s).val r b * ξ r‖ ^ 2) ≤ C) :
    (Fintype.card S : ℝ)⁻¹ * ∑ s : S, conjBasisAssemblageCorr (U s) ρ ≤ C := by
  rcases hLHS with ⟨Λ, mΛ, μ, hprob, σ, hσ_dens, _, hresp⟩
  let _ : MeasurableSpace Λ := mΛ
  choose p hp0 hp1 hp_int hp_eq using fun s : S ↦
    hresp m (unitaryBasisPVM (U s)) (isProjectiveMeasurement_unitaryBasisPVM (U s))
  have hsmul_eq (s : S) (b : m) (ω : Λ) :
      ((p s b ω : ℂ) • σ ω) = p s b ω • σ ω := by
    ext i j
    simp [Complex.real_smul]
  have hterm_int (s : S) (b : m) :
      Integrable (fun ω ↦ p s b ω * quadFormReCLM (U s) b (σ ω)) μ := by
    have h := (quadFormReCLM (U s) b).integrable_comp (hp_int s b)
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    change (quadFormReCLM (U s) b) ((p s b ω : ℂ) • σ ω) = _
    rw [hsmul_eq, (quadFormReCLM (U s) b).map_smul, smul_eq_mul]
  have hterm_eq (s : S) (b : m) :
      quadFormReCLM (U s) b (steeringAssemblage (unitaryBasisPVM (U s)) ρ b) =
        ∫ ω, p s b ω * quadFormReCLM (U s) b (σ ω) ∂μ := by
    rw [hp_eq s b, ← (quadFormReCLM (U s) b).integral_comp_comm (hp_int s b)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change (quadFormReCLM (U s) b) ((p s b ω : ℂ) • σ ω) = _
    rw [hsmul_eq, (quadFormReCLM (U s) b).map_smul, smul_eq_mul]
  have hb_sum (s : S) :=
    integrable_and_integral_finset_sum (μ := μ) Finset.univ
      (f := fun b ω ↦ p s b ω * quadFormReCLM (U s) b (σ ω)) fun b _ ↦ hterm_int s b
  have hs_sum :=
    integrable_and_integral_finset_sum (μ := μ) Finset.univ
      (f := fun s ω ↦ ∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω))
      fun s _ ↦ (hb_sum s).1
  have havg_eq :
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S, conjBasisAssemblageCorr (U s) ρ =
        ∫ ω, ((Fintype.card S : ℝ)⁻¹ *
          ∑ s : S, ∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω)) ∂μ := by
    simp only [conjBasisAssemblageCorr_def]
    have h1 (s : S) :
        (∑ b : m, RCLike.re (∑ r : m, ∑ r' : m,
            (U s).val r b * steeringAssemblage (unitaryBasisPVM (U s)) ρ b r r' *
              star ((U s).val r' b))) =
          ∫ ω, (∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω)) ∂μ := by
      change (∑ b : m, quadFormReCLM (U s) b
        (steeringAssemblage (unitaryBasisPVM (U s)) ρ b)) = _
      simp_rw [hterm_eq]
      exact (hb_sum s).2.symm
    simp_rw [h1]
    rw [← hs_sum.2, ← integral_const_mul]
  have hpt (ω : Λ) :
      (Fintype.card S : ℝ)⁻¹ *
          ∑ s : S, ∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω) ≤ C := by
    let hH := (hσ_dens ω).isHermitian
    let ξ : m → EuclideanSpace ℂ m :=
      fun k ↦ WithLp.toLp 2 fun r : m ↦ (hH.eigenvectorUnitary : Matrix m m ℂ) r k
    let M (s : S) (k : m) : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : m ↦ ‖∑ r : m, (U s).val r b * ξ k r‖ ^ 2)
    have hμ0 (k : m) : 0 ≤ hH.eigenvalues k := (hσ_dens ω).posSemidef.eigenvalues_nonneg k
    have hμ1 : ∑ k : m, hH.eigenvalues k = 1 := by
      have htr1 := congr_arg RCLike.re (hH.trace_pow_eq_sum_eigenvalues_pow 1)
      simp only [pow_one, map_sum, RCLike.ofReal_re, (hσ_dens ω).re_trace] at htr1
      exact htr1.symm
    have hb_le (s : S) (b : m) :
        quadFormReCLM (U s) b (σ ω) ≤ ∑ k : m, hH.eigenvalues k * M s k := by
      rw [quadFormReCLM_eq_spectral_sum (U s) b (hσ_dens ω)]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ0 k)
      exact Finset.le_sup' (fun b' : m ↦ ‖∑ r : m, (U s).val r b' * ξ k r‖ ^ 2)
        (Finset.mem_univ b)
    have hs_le (s : S) :
        ∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω) ≤
          ∑ k : m, hH.eigenvalues k * M s k := by
      calc
        ∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω)
            ≤ ∑ b : m, p s b ω * (∑ k : m, hH.eigenvalues k * M s k) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hb_le s b) (hp0 s b ω)
        _ = (∑ b : m, p s b ω) * (∑ k : m, hH.eigenvalues k * M s k) :=
          (Finset.sum_mul _ _ _).symm
        _ = ∑ k : m, hH.eigenvalues k * M s k := by rw [hp1 s ω, one_mul]
    calc
      (Fintype.card S : ℝ)⁻¹ *
          ∑ s : S, ∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω)
          ≤ (Fintype.card S : ℝ)⁻¹ * ∑ s : S, ∑ k : m, hH.eigenvalues k * M s k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hs_le s) (by positivity)
      _ = ∑ k : m, hH.eigenvalues k * ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, M s k) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]; ring
      _ ≤ ∑ k : m, hH.eigenvalues k * C := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ0 k)
        exact hC (ξ k) (norm_eigenvectorUnitary_col hH.eigenvectorUnitary k)
      _ = (∑ k : m, hH.eigenvalues k) * C := (Finset.sum_mul _ _ _).symm
      _ = C := by rw [hμ1, one_mul]
  rw [havg_eq]
  calc
    ∫ ω, ((Fintype.card S : ℝ)⁻¹ *
        ∑ s : S, ∑ b : m, p s b ω * quadFormReCLM (U s) b (σ ω)) ∂μ
        ≤ ∫ _, C ∂μ := integral_mono (hs_sum.1.const_mul _) (integrable_const C) hpt
    _ = C := by simp [probReal_univ]

/-! #### Two-qubit computational/Hadamard criterion -/

private def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ((Real.sqrt 2)⁻¹ : ℂ) * if i = 1 ∧ j = 1 then -1 else 1

private lemma hadamardMat_mem_unitaryGroup :
    hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
    have h1 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = ((2 : ℂ)⁻¹) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h1]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      hadamardMat, of_apply, Matrix.one_apply]
  · simp; linear_combination hsq
  · simp
  · simp
  · simp; linear_combination hsq

private def twoQubitEnsemble : Bool → Matrix.unitaryGroup (Fin 2) ℂ
  | false => 1
  | true => ⟨hadamardMat, hadamardMat_mem_unitaryGroup⟩

private lemma max_eq_half_add_abs_sub {a b : ℝ} (hab : a + b = 1) :
    max a b = (1 + |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; linarith
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith

private lemma sup_fin_two_eq_max (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    fin_cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

private lemma twoQubitEnsemble_unit_bound (ξ : EuclideanSpace ℂ (Fin 2)) (hξ : ‖ξ‖ = 1) :
    (Fintype.card Bool : ℝ)⁻¹ * ∑ s : Bool,
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : Fin 2 ↦ ‖∑ r : Fin 2, (twoQubitEnsemble s).val r b * ξ r‖ ^ 2) ≤
      (1 + (Real.sqrt 2)⁻¹) / 2 := by
  have hsum : ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ξ
    rw [hξ, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have h0 :
      Finset.univ.sup' Finset.univ_nonempty
          (fun b : Fin 2 ↦ ‖∑ r : Fin 2, (twoQubitEnsemble false).val r b * ξ r‖ ^ 2) =
        (1 + |‖ξ 0‖ ^ 2 - ‖ξ 1‖ ^ 2|) / 2 := by
    rw [sup_fin_two_eq_max]
    have hb0 : ‖∑ r : Fin 2, (twoQubitEnsemble false).val r 0 * ξ r‖ ^ 2 = ‖ξ 0‖ ^ 2 := by
      simp [twoQubitEnsemble, Fin.sum_univ_two]
    have hb1 : ‖∑ r : Fin 2, (twoQubitEnsemble false).val r 1 * ξ r‖ ^ 2 = ‖ξ 1‖ ^ 2 := by
      simp [twoQubitEnsemble, Fin.sum_univ_two]
    rw [hb0, hb1, max_eq_half_add_abs_sub hsum]
  let y : ℝ := 2 * (ξ 0 * star (ξ 1)).re
  have hnorm_inv_sqrt2 : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 2⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]
  have h1_0 :
      ‖∑ r : Fin 2, (twoQubitEnsemble true).val r 0 * ξ r‖ ^ 2 = (1 + y) / 2 := by
    have heq :
        ∑ r : Fin 2, (twoQubitEnsemble true).val r 0 * ξ r =
          ((Real.sqrt 2)⁻¹ : ℂ) * (ξ 0 + ξ 1) := by
      simp only [twoQubitEnsemble, hadamardMat, Fin.sum_univ_two, of_apply]
      norm_num
      ring
    rw [heq, norm_mul, mul_pow, hnorm_inv_sqrt2]
    have hnsq : ‖ξ 0 + ξ 1‖ ^ 2 = ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 + y := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, y]
      ring
    rw [hnsq, hsum]; ring
  have h1_1 :
      ‖∑ r : Fin 2, (twoQubitEnsemble true).val r 1 * ξ r‖ ^ 2 = (1 - y) / 2 := by
    have heq :
        ∑ r : Fin 2, (twoQubitEnsemble true).val r 1 * ξ r =
          ((Real.sqrt 2)⁻¹ : ℂ) * (ξ 0 - ξ 1) := by
      simp only [twoQubitEnsemble, hadamardMat, Fin.sum_univ_two, of_apply]
      norm_num
      ring
    rw [heq, norm_mul, mul_pow, hnorm_inv_sqrt2]
    have hnsq : ‖ξ 0 - ξ 1‖ ^ 2 = ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 - y := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, y]
      ring
    rw [hnsq, hsum]; ring
  have h1 :
      Finset.univ.sup' Finset.univ_nonempty
          (fun b : Fin 2 ↦ ‖∑ r : Fin 2, (twoQubitEnsemble true).val r b * ξ r‖ ^ 2) =
        (1 + |y|) / 2 := by
    rw [sup_fin_two_eq_max, h1_0, h1_1]
    have hmax := max_eq_half_add_abs_sub (a := (1 + y) / 2) (b := (1 - y) / 2) (by ring)
    have hsub : (1 + y) / 2 - (1 - y) / 2 = y := by ring
    rw [hsub] at hmax
    exact hmax
  let x : ℝ := ‖ξ 0‖ ^ 2 - ‖ξ 1‖ ^ 2
  have hxy_sq : x ^ 2 + y ^ 2 ≤ 1 := by
    have hy_le : y ^ 2 ≤ 4 * ‖ξ 0‖ ^ 2 * ‖ξ 1‖ ^ 2 := by
      have hre_le : |(ξ 0 * star (ξ 1)).re| ≤ ‖ξ 0 * star (ξ 1)‖ := Complex.abs_re_le_norm _
      have hsq_le : ((ξ 0 * star (ξ 1)).re) ^ 2 ≤ ‖ξ 0 * star (ξ 1)‖ ^ 2 :=
        sq_le_sq' (neg_le_of_abs_le hre_le) (le_of_abs_le hre_le)
      rw [norm_mul, norm_star, mul_pow] at hsq_le
      nlinarith
    calc
      x ^ 2 + y ^ 2 ≤ (‖ξ 0‖ ^ 2 - ‖ξ 1‖ ^ 2) ^ 2 + 4 * ‖ξ 0‖ ^ 2 * ‖ξ 1‖ ^ 2 := by linarith
      _ = (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hsum, one_pow]
  have habs_sum : |x| + |y| ≤ Real.sqrt 2 := by
    have hsq2 : (|x| + |y|) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      have hdiff : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs x, sq_abs y]
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg 2) hsq2
  have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
  have hbool_sum :
      (∑ s : Bool, Finset.univ.sup' Finset.univ_nonempty
        (fun b : Fin 2 ↦ ‖∑ r : Fin 2, (twoQubitEnsemble s).val r b * ξ r‖ ^ 2)) =
        (1 + |x|) / 2 + (1 + |y|) / 2 := by
    rw [Fintype.sum_bool, add_comm, h0, h1]
  rw [hcard, hbool_sum]
  have hsqrt : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hgoal_eq : (2 + Real.sqrt 2) / 4 = (1 + (Real.sqrt 2)⁻¹) / 2 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    apply mul_right_cancel₀ hpos.ne'
    calc
      (2 + Real.sqrt 2) / 4 * Real.sqrt 2
          = (Real.sqrt 2 + (Real.sqrt 2) ^ 2 / 2) / 2 := by ring
      _ = (Real.sqrt 2 + 1) / 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ = (1 + (Real.sqrt 2)⁻¹) / 2 * Real.sqrt 2 := by
        linear_combination -hsqrt / 2
  linarith

/-- Two-qubit projective steering criterion: if Bob's conjugate-basis correlation functional
equals `q > (1 + (√2)⁻¹) / 2` in every unitary basis, then `ρ` admits no projective LHS model. -/
theorem not_hasProjectiveLHS_fin_two_of_forall_corr_eq
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {q : ℝ}
    (hcorr : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, conjBasisAssemblageCorr U ρ = q)
    (hq : (1 + (Real.sqrt 2)⁻¹) / 2 < q) : ¬ ρ.HasProjectiveLHS := by
  intro hLHS
  have hle := hLHS.avg_conjBasisAssemblageCorr_le twoQubitEnsemble twoQubitEnsemble_unit_bound
  have havg :
      (Fintype.card Bool : ℝ)⁻¹ *
        ∑ s : Bool, conjBasisAssemblageCorr (twoQubitEnsemble s) ρ = q := by
    simp [hcorr]
  linarith

/-! #### General-dimension `ℤ₄ᵈ`-phased discrete Fourier criterion -/

private lemma z4_second_moment_step (a c : ℂ) :
    (4 : ℝ)⁻¹ * ∑ k : Fin 4, ‖(Complex.I ^ (k : ℕ)) * a + c‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, Complex.I_sq,
    show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
    one_mul, neg_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

private lemma z4_fourth_moment_step (a c : ℂ) :
    (4 : ℝ)⁻¹ * ∑ k : Fin 4, ‖(Complex.I ^ (k : ℕ)) * a + c‖ ^ 4 =
      ‖a‖ ^ 4 + 4 * ‖a‖ ^ 2 * ‖c‖ ^ 2 + ‖c‖ ^ 4 := by
  have hp4 (w : ℂ) : ‖w‖ ^ 4 = (Complex.normSq w) ^ 2 := by
    calc
      ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
      _ = (Complex.normSq w) ^ 2 := by rw [Complex.normSq_eq_norm_sq]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, Complex.I_sq,
    show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
    one_mul, neg_mul, hp4, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

private lemma z4_second_moment (d : ℕ) (z : Fin d → ℂ) :
    ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4,
      ‖∑ r : Fin d, (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 2 = ∑ r : Fin d, ‖z r‖ ^ 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (∑ ε : Fin (n + 1) → Fin 4,
            ‖∑ r : Fin (n + 1), (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 2) =
          ∑ ε' : Fin n → Fin 4, ∑ k : Fin 4,
            ‖(Complex.I ^ (k : ℕ)) * z 0 +
              ∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 2 := by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 4)
        (fun ε : Fin (n + 1) → Fin 4 ↦
          ‖∑ r : Fin (n + 1), (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 2)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, pow_succ, mul_inv]
    have hstep (ε' : Fin n → Fin 4) :
        (4 : ℝ)⁻¹ * ∑ k : Fin 4,
          ‖(Complex.I ^ (k : ℕ)) * z 0 +
            ∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 2 =
          ‖z 0‖ ^ 2 + ‖∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 2 :=
      z4_second_moment_step _ _
    calc
      ((4 : ℝ) ^ n)⁻¹ * (4 : ℝ)⁻¹ * ∑ ε' : Fin n → Fin 4, ∑ k : Fin 4,
          ‖(Complex.I ^ (k : ℕ)) * z 0 +
            ∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 2
          = ((4 : ℝ) ^ n)⁻¹ * ∑ ε' : Fin n → Fin 4,
              ((4 : ℝ)⁻¹ * ∑ k : Fin 4,
                ‖(Complex.I ^ (k : ℕ)) * z 0 +
                  ∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 2) := by
            rw [← Finset.mul_sum]; ring
      _ = ((4 : ℝ) ^ n)⁻¹ * ∑ ε' : Fin n → Fin 4,
            (‖z 0‖ ^ 2 + ‖∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 2) := by
            simp_rw [hstep]
      _ = ((4 : ℝ) ^ n)⁻¹ * (∑ _ : Fin n → Fin 4, ‖z 0‖ ^ 2) +
            ((4 : ℝ) ^ n)⁻¹ * ∑ ε' : Fin n → Fin 4,
              ‖∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 2 := by
            rw [Finset.sum_add_distrib, mul_add]
      _ = ‖z 0‖ ^ 2 + ∑ r : Fin n, ‖z r.succ‖ ^ 2 := by
            rw [ih fun r ↦ z r.succ]
            simp [Finset.sum_const, Fintype.card_pi]
      _ = ∑ r : Fin (n + 1), ‖z r‖ ^ 2 :=
            (Fin.sum_univ_succ fun r : Fin (n + 1) ↦ ‖z r‖ ^ 2).symm

private lemma z4_fourth_moment (d : ℕ) (z : Fin d → ℂ) :
    ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4,
      ‖∑ r : Fin d, (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 4 =
      2 * (∑ r : Fin d, ‖z r‖ ^ 2) ^ 2 - ∑ r : Fin d, ‖z r‖ ^ 4 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (∑ ε : Fin (n + 1) → Fin 4,
            ‖∑ r : Fin (n + 1), (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 4) =
          ∑ ε' : Fin n → Fin 4, ∑ k : Fin 4,
            ‖(Complex.I ^ (k : ℕ)) * z 0 +
              ∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ‖ ^ 4 := by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 4)
        (fun ε : Fin (n + 1) → Fin 4 ↦
          ‖∑ r : Fin (n + 1), (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 4)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, pow_succ, mul_inv]
    let C : (Fin n → Fin 4) → ℂ := fun ε' ↦ ∑ r : Fin n, (Complex.I ^ (ε' r : ℕ)) * z r.succ
    have hstep (ε' : Fin n → Fin 4) :
        (4 : ℝ)⁻¹ * ∑ k : Fin 4, ‖(Complex.I ^ (k : ℕ)) * z 0 + C ε'‖ ^ 4 =
          ‖z 0‖ ^ 4 + 4 * ‖z 0‖ ^ 2 * ‖C ε'‖ ^ 2 + ‖C ε'‖ ^ 4 :=
      z4_fourth_moment_step _ _
    have h0_avg : ((4 : ℝ) ^ n)⁻¹ * (∑ _ : Fin n → Fin 4, ‖z 0‖ ^ 4) = ‖z 0‖ ^ 4 := by
      simp [Finset.sum_const, Fintype.card_pi]
    have h2_avg :
        ((4 : ℝ) ^ n)⁻¹ * (∑ ε' : Fin n → Fin 4, 4 * ‖z 0‖ ^ 2 * ‖C ε'‖ ^ 2) =
          4 * ‖z 0‖ ^ 2 * ∑ r : Fin n, ‖z r.succ‖ ^ 2 := by
      rw [← Finset.mul_sum]
      calc
        ((4 : ℝ) ^ n)⁻¹ * (4 * ‖z 0‖ ^ 2 * ∑ ε' : Fin n → Fin 4, ‖C ε'‖ ^ 2)
            = 4 * ‖z 0‖ ^ 2 * (((4 : ℝ) ^ n)⁻¹ * ∑ ε' : Fin n → Fin 4, ‖C ε'‖ ^ 2) := by ring
        _ = 4 * ‖z 0‖ ^ 2 * ∑ r : Fin n, ‖z r.succ‖ ^ 2 := by
            rw [z4_second_moment n fun r ↦ z r.succ]
    have h4_avg :
        ((4 : ℝ) ^ n)⁻¹ * (∑ ε' : Fin n → Fin 4, ‖C ε'‖ ^ 4) =
          2 * (∑ r : Fin n, ‖z r.succ‖ ^ 2) ^ 2 - ∑ r : Fin n, ‖z r.succ‖ ^ 4 :=
      ih fun r ↦ z r.succ
    calc
      ((4 : ℝ) ^ n)⁻¹ * (4 : ℝ)⁻¹ *
          ∑ ε' : Fin n → Fin 4, ∑ k : Fin 4, ‖(Complex.I ^ (k : ℕ)) * z 0 + C ε'‖ ^ 4
          = ((4 : ℝ) ^ n)⁻¹ * ∑ ε' : Fin n → Fin 4,
              ((4 : ℝ)⁻¹ * ∑ k : Fin 4, ‖(Complex.I ^ (k : ℕ)) * z 0 + C ε'‖ ^ 4) := by
            rw [← Finset.mul_sum]; ring
      _ = ((4 : ℝ) ^ n)⁻¹ * (∑ _ : Fin n → Fin 4, ‖z 0‖ ^ 4) +
            ((4 : ℝ) ^ n)⁻¹ * (∑ ε' : Fin n → Fin 4, 4 * ‖z 0‖ ^ 2 * ‖C ε'‖ ^ 2) +
            ((4 : ℝ) ^ n)⁻¹ * (∑ ε' : Fin n → Fin 4, ‖C ε'‖ ^ 4) := by
            simp_rw [hstep]
            simp only [Finset.sum_add_distrib]
            ring
      _ = ‖z 0‖ ^ 4 + 4 * ‖z 0‖ ^ 2 * (∑ r : Fin n, ‖z r.succ‖ ^ 2) +
            (2 * (∑ r : Fin n, ‖z r.succ‖ ^ 2) ^ 2 - ∑ r : Fin n, ‖z r.succ‖ ^ 4) := by
            rw [h0_avg, h2_avg, h4_avg]
      _ = 2 * (‖z 0‖ ^ 2 + ∑ r : Fin n, ‖z r.succ‖ ^ 2) ^ 2 -
            (‖z 0‖ ^ 4 + ∑ r : Fin n, ‖z r.succ‖ ^ 4) := by ring
      _ = 2 * (∑ r : Fin (n + 1), ‖z r‖ ^ 2) ^ 2 - ∑ r : Fin (n + 1), ‖z r‖ ^ 4 := by
            rw [Fin.sum_univ_succ fun r : Fin (n + 1) ↦ ‖z r‖ ^ 2,
              Fin.sum_univ_succ fun r : Fin (n + 1) ↦ ‖z r‖ ^ 4]

private def dftPhase (d r b : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (r : ℝ) * (b : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_dftPhase (d r b : ℕ) : ‖dftPhase d r b‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def z4DftMat (d : ℕ) (ε : Fin d → Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r b ↦ ((Real.sqrt d)⁻¹ : ℂ) * (Complex.I ^ (ε r : ℕ)) * dftPhase d r b

private lemma z4DftMat_mem_unitaryGroup {d : ℕ} (hd : 1 ≤ d) (ε : Fin d → Fin 4) :
    z4DftMat d ε ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [mem_unitaryGroup_iff']
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  ext b₁ b₂
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, z4DftMat, of_apply,
    Matrix.one_apply]
  let ζ : ℂ :=
    Complex.exp (((2 * Real.pi * ((b₂ : ℝ) - (b₁ : ℝ)) / (d : ℝ) : ℝ) : ℂ) * Complex.I)
  have hterm (r : Fin d) :
      star (((Real.sqrt d)⁻¹ : ℂ) * (Complex.I ^ (ε r : ℕ)) * dftPhase d r b₁) *
        (((Real.sqrt d)⁻¹ : ℂ) * (Complex.I ^ (ε r : ℕ)) * dftPhase d r b₂) =
        (d : ℂ)⁻¹ * ζ ^ (r : ℕ) := by
    have hI : star (Complex.I ^ (ε r : ℕ)) * (Complex.I ^ (ε r : ℕ)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
        Complex.norm_I, one_pow, one_pow, Complex.ofReal_one]
    have hsqrt : star (((Real.sqrt d : ℂ)⁻¹)) * (((Real.sqrt d : ℂ)⁻¹)) = (d : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← sq,
        ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le, Complex.ofReal_natCast]
    have hphase : star (dftPhase d r b₁) * dftPhase d r b₂ = ζ ^ (r : ℕ) := by
      simp only [dftPhase, ζ, ← Complex.exp_natCast_mul]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    calc
      star (((Real.sqrt d)⁻¹ : ℂ) * (Complex.I ^ (ε r : ℕ)) * dftPhase d r b₁) *
          (((Real.sqrt d)⁻¹ : ℂ) * (Complex.I ^ (ε r : ℕ)) * dftPhase d r b₂)
          = (star (((Real.sqrt d : ℂ)⁻¹)) * (((Real.sqrt d : ℂ)⁻¹))) *
              (star (Complex.I ^ (ε r : ℕ)) * (Complex.I ^ (ε r : ℕ))) *
              (star (dftPhase d r b₁) * dftPhase d r b₂) := by
            simp only [star_mul]; ring
      _ = (d : ℂ)⁻¹ * ζ ^ (r : ℕ) := by rw [hsqrt, hI, hphase, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hb : b₁ = b₂
  · subst hb
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1, Finset.sum_const, hd_ne]
  · simp only [hb, ↓reduceIte]
    have hζ_pow : ζ ^ d = 1 := by
      rw [← Complex.exp_natCast_mul]
      have hexp :
          (d : ℂ) * (((2 * Real.pi * ((b₂ : ℝ) - (b₁ : ℝ)) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
            (((b₂ : ℤ) - (b₁ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hd_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rcases Complex.exp_eq_one_iff.mp hζ1 with ⟨m, hm⟩
      have hm_re :
          (((2 * Real.pi * ((b₂ : ℝ) - (b₁ : ℝ)) / (d : ℝ) : ℝ) : ℂ)) =
            (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc
          (((2 * Real.pi * ((b₂ : ℝ) - (b₁ : ℝ)) / (d : ℝ) : ℝ) : ℂ)) * Complex.I
              = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      have him_eq : 2 * Real.pi * ((b₂ : ℝ) - (b₁ : ℝ)) / (d : ℝ) = 2 * Real.pi * (m : ℝ) :=
        Complex.ofReal_injective hm_re
      rw [mul_div_assoc] at him_eq
      have him' : (b₂ : ℝ) - (b₁ : ℝ) = (m : ℝ) * (d : ℝ) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h1 : ((b₂ : ℝ) - (b₁ : ℝ)) / (d : ℝ) = (m : ℝ) :=
          mul_left_cancel₀ hpi him_eq
        exact (div_eq_iff hd_pos.ne').mp h1
      have hint : ((b₂ : ℕ) : ℤ) - ((b₁ : ℕ) : ℤ) = m * (d : ℤ) := by exact_mod_cast him'
      have hb1 : ((b₁ : ℕ) : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr b₁.isLt
      have hb2 : ((b₂ : ℕ) : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr b₂.isLt
      have hb10 : (0 : ℤ) ≤ (b₁ : ℕ) := Nat.cast_nonneg _
      have hb20 : (0 : ℤ) ≤ (b₂ : ℕ) := Nat.cast_nonneg _
      have hm_lt : m < 1 := by
        by_contra hge
        push Not at hge
        nlinarith
      have hm_gt : -1 < m := by
        by_contra hle
        push Not at hle
        nlinarith
      have hm0 : m = 0 := by omega
      rw [hm0, zero_mul] at hint
      apply hb
      exact Fin.ext (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ζ ^ r) d, geom_sum_eq hζ_ne, hζ_pow,
      sub_self, zero_div, mul_zero]

private def z4DftEnsemble {d : ℕ} (hd : 1 ≤ d) (ε : Fin d → Fin 4) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨z4DftMat d ε, z4DftMat_mem_unitaryGroup hd ε⟩

private lemma z4DftEnsemble_unit_bound {d : ℕ} (hd : 1 ≤ d) [Nonempty (Fin d)]
    (ξ : EuclideanSpace ℂ (Fin d)) (hξ : ‖ξ‖ = 1) :
    (Fintype.card (Fin d → Fin 4) : ℝ)⁻¹ * ∑ ε : Fin d → Fin 4,
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : Fin d ↦ ‖∑ r : Fin d, (z4DftEnsemble hd ε).val r b * ξ r‖ ^ 2) ≤
      Real.sqrt (2 * (d : ℝ) - 1) / (d : ℝ) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hξ_sum : ∑ r : Fin d, ‖ξ r‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ξ
    rw [hξ, one_pow] at h
    exact h.symm
  let f (ε : Fin d → Fin 4) (b : Fin d) : ℝ :=
    ‖∑ r : Fin d, (z4DftEnsemble hd ε).val r b * ξ r‖ ^ 2
  let M (ε : Fin d → Fin 4) : ℝ := Finset.univ.sup' Finset.univ_nonempty (f ε)
  have hM_sq_le (ε : Fin d → Fin 4) : M ε ^ 2 ≤ ∑ b : Fin d, f ε b ^ 2 := by
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (f ε) with ⟨b₀, _, hb₀⟩
    have hb₀' : M ε = f ε b₀ := hb₀
    rw [hb₀']
    exact Finset.single_le_sum (fun b _ ↦ sq_nonneg (f ε b)) (Finset.mem_univ b₀)
  have hb_avg (b : Fin d) :
      ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, f ε b ^ 2 =
        ((d : ℝ) ^ 2)⁻¹ * (2 - ∑ r : Fin d, ‖ξ r‖ ^ 4) := by
    let z : Fin d → ℂ := fun r ↦ dftPhase d r b * ξ r
    have hfeq (ε : Fin d → Fin 4) :
        f ε b ^ 2 = ((d : ℝ) ^ 2)⁻¹ * ‖∑ r : Fin d, (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 4 := by
      have hsum_eq :
          ∑ r : Fin d, (z4DftEnsemble hd ε).val r b * ξ r =
            ((Real.sqrt d)⁻¹ : ℂ) * ∑ r : Fin d, (Complex.I ^ (ε r : ℕ)) * z r := by
        simp only [z4DftEnsemble, z4DftMat, of_apply, z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hnorm_d : ‖((Real.sqrt d : ℂ)⁻¹)‖ ^ 2 = (d : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hd_pos.le]
      change (‖∑ r : Fin d, (z4DftEnsemble hd ε).val r b * ξ r‖ ^ 2) ^ 2 = _
      rw [hsum_eq, norm_mul, mul_pow, mul_pow, hnorm_d, inv_pow, ← pow_mul]
    have hz_norm (r : Fin d) : ‖z r‖ = ‖ξ r‖ := by
      simp [z, norm_dftPhase]
    simp_rw [hfeq, ← Finset.mul_sum]
    calc
      ((4 : ℝ) ^ d)⁻¹ * (((d : ℝ) ^ 2)⁻¹ *
          ∑ ε : Fin d → Fin 4, ‖∑ r : Fin d, (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 4)
          = ((d : ℝ) ^ 2)⁻¹ * (((4 : ℝ) ^ d)⁻¹ *
              ∑ ε : Fin d → Fin 4, ‖∑ r : Fin d, (Complex.I ^ (ε r : ℕ)) * z r‖ ^ 4) := by ring
      _ = ((d : ℝ) ^ 2)⁻¹ * (2 * (∑ r : Fin d, ‖z r‖ ^ 2) ^ 2 - ∑ r : Fin d, ‖z r‖ ^ 4) := by
          rw [z4_fourth_moment]
      _ = ((d : ℝ) ^ 2)⁻¹ * (2 - ∑ r : Fin d, ‖ξ r‖ ^ 4) := by
          simp_rw [hz_norm, hξ_sum, one_pow, mul_one]
  have hfourth_lb : (d : ℝ)⁻¹ ≤ ∑ r : Fin d, ‖ξ r‖ ^ 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d ↦ (1 : ℝ)) (fun r : Fin d ↦ ‖ξ r‖ ^ 2)
    simp only [one_mul, one_pow, hξ_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hpow4 : ∑ r : Fin d, (‖ξ r‖ ^ 2) ^ 2 = ∑ r : Fin d, ‖ξ r‖ ^ 4 :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hpow4] at hcs
    exact (inv_le_iff_one_le_mul₀ hd_pos).mpr (by linarith)
  have hM_sq_avg :
      ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, M ε ^ 2 ≤
        (2 * (d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    calc
      ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, M ε ^ 2
          ≤ ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, ∑ b : Fin d, f ε b ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hM_sq_le ε) (by positivity)
      _ = ∑ b : Fin d, (((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, f ε b ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
      _ = (d : ℝ) * (((d : ℝ) ^ 2)⁻¹ * (2 - ∑ r : Fin d, ‖ξ r‖ ^ 4)) := by
        simp [hb_avg, Finset.sum_const]
      _ ≤ (d : ℝ) * (((d : ℝ) ^ 2)⁻¹ * (2 - (d : ℝ)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hd_pos.le
      _ = (2 * (d : ℝ) - 1) / (d : ℝ) ^ 2 := by
        field_simp [hd_pos.ne']
  have hcard : (Fintype.card (Fin d → Fin 4) : ℝ) = (4 : ℝ) ^ d := by
    simp [Fintype.card_pi]
  rw [hcard]
  have hcs_M :
      (((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, M ε) ^ 2 ≤
        ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, M ε ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d → Fin 4 ↦ (1 : ℝ)) M
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat] at hcs
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    rw [mul_pow, inv_pow]
    calc
      (((4 : ℝ) ^ d) ^ 2)⁻¹ * (∑ ε : Fin d → Fin 4, M ε) ^ 2
          ≤ (((4 : ℝ) ^ d) ^ 2)⁻¹ * ((4 : ℝ) ^ d * ∑ ε : Fin d → Fin 4, M ε ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, M ε ^ 2 := by
        field_simp [h4pos.ne']
  have hrhs_sq :
      (Real.sqrt (2 * (d : ℝ) - 1) / (d : ℝ)) ^ 2 = (2 * (d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
  have hsq_final :
      (((4 : ℝ) ^ d)⁻¹ * ∑ ε : Fin d → Fin 4, M ε) ^ 2 ≤
        (Real.sqrt (2 * (d : ℝ) - 1) / (d : ℝ)) ^ 2 := by
    rw [hrhs_sq]
    exact hcs_M.trans hM_sq_avg
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_final

/-- General-qudit projective steering criterion via the `ℤ₄ᵈ`-phased discrete Fourier ensemble:
for `d ≥ 1`, if Bob's conjugate-basis correlation functional equals `q > √(2d - 1) / d` in every
unitary basis, then `ρ` admits no projective LHS model. -/
theorem not_hasProjectiveLHS_fin_of_forall_corr_eq {d : ℕ} (hd : 1 ≤ d)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {q : ℝ}
    (hcorr : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, conjBasisAssemblageCorr U ρ = q)
    (hq : Real.sqrt (2 * (d : ℝ) - 1) / (d : ℝ) < q) : ¬ ρ.HasProjectiveLHS := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr hd
  intro hLHS
  have hle := hLHS.avg_conjBasisAssemblageCorr_le (z4DftEnsemble hd) (z4DftEnsemble_unit_bound hd)
  have havg :
      (Fintype.card (Fin (n + 1) → Fin 4) : ℝ)⁻¹ *
          ∑ ε : Fin (n + 1) → Fin 4,
            conjBasisAssemblageCorr (z4DftEnsemble hd ε) ρ = q := by
    simp [hcorr, Fintype.card_pi]
  linarith

end EnsembleSteeringCriteria

end Matrix
