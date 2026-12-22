module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Topology.Instances.Matrix

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Fubini–Study Measure, Pure-State Projectors, and Projective Moment Identities

This module constructs the normalized Haar probability measure on the unitary group $U(n)$, its
pushforward Fubini–Study probability and dimension-scaled measures on
`TauCeti.ComplexProjectiveSpace n`, quantum density-matrix and overlap properties of the rank-one
Hermitian projector `p ↦ (homeomorphProjectivization n p).hermitianProjector`, and the exact first-
and second-moment matrix integrals over $\mathbb{CP}^n$.

## Main declarations

* `MeasureTheory.unitaryHaarProbMeasure`, `MeasureTheory.unitaryHaarProbMeasure_def`,
  `MeasureTheory.eq_unitaryHaarProbMeasure_of_isMulLeftInvariant`: normalized Haar probability
  measure on `Matrix.unitaryGroup (Fin n) ℂ` and left-invariance uniqueness.
* `TauCeti.ComplexProjectiveSpace.hermitianProjector_homeomorphProjectivization_mk_apply`,
  `continuous_hermitianProjector_homeomorphProjectivization`,
  `isDensityMatrix_hermitianProjector_homeomorphProjectivization`,
  `trace_hermitianProjector_homeomorphProjectivization_mul`,
  `re_trace_hermitianProjector_homeomorphProjectivization_mul_eq_zero_iff`:
  entrywise formula, continuity, quantum density-matrix property, overlap square formula, and
  projective orthogonality characterization for the rank-one projector
  `Projectivization.hermitianProjector ∘ homeomorphProjectivization n`.
* `MeasureTheory.fubiniStudyProbMeasure`, `MeasureTheory.fubiniStudyProbMeasure_def`,
  `MeasureTheory.measurePreserving_smul_fubiniStudyProbMeasure`,
  `MeasureTheory.eq_fubiniStudyProbMeasure_of_unitaryInvariant`,
  `MeasureTheory.fubiniStudyMeasure`, `MeasureTheory.fubiniStudyMeasure_def`,
  `MeasureTheory.fubiniStudyMeasure_univ`: canonical $U(n + 1)$-invariant Fubini–Study probability
  measure on $\mathbb{CP}^n$, its uniqueness, and the $(n + 1)$-scaled Fubini–Study volume measure.
* `MeasureTheory.integral_hermitianProjector_fubiniStudyProbMeasure`,
  `MeasureTheory.integral_hermitianProjector_fubiniStudyMeasure`,
  `MeasureTheory.integral_trace_mul_smul_hermitianProjector_fubiniStudyProbMeasure`,
  `MeasureTheory.integral_trace_mul_smul_hermitianProjector_fubiniStudyMeasure`: first-moment
  resolution of the identity $\int_{\mathbb{CP}^n} |\psi\rangle\langle\psi|\,\mathrm{d}\mu_\psi =
  I_{n+1}$ and second-moment identity
  $\int_{\mathbb{CP}^n} \mathrm{Tr}(A |\psi\rangle\langle\psi|)\,|\psi\rangle\langle\psi|\,
  \mathrm{d}\mu_\psi = \frac{1}{n + 2}(A + \mathrm{Tr}(A) I_{n+1})$.

## References

* Dorje C. Brody, Rishindra Melanathuru, *Decoherence from universal tomographic measurements*,
  arXiv:2511.07369 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Topology
open scoped ComplexOrder InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Normalized Haar Probability Measure on $U(n)$ -/

namespace MeasureTheory

/-- `Matrix.unitaryGroup (Fin n) ℂ` inherits second-countability from `Matrix`. -/
scoped instance instSecondCountableTopologyUnitaryGroup (n : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℂ) Subtype.val

/-- `Matrix.unitaryGroup (Fin n) ℂ` carries the Borel `σ`-algebra of its subspace topology. -/
scoped instance instBorelSpaceUnitaryGroup (n : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  Subtype.borelSpace _

/-- Multiplication on `Matrix.unitaryGroup (Fin n) ℂ` is jointly Borel measurable. -/
scoped instance instMeasurableMul₂UnitaryGroup (n : ℕ) :
    MeasurableMul₂ (Matrix.unitaryGroup (Fin n) ℂ) :=
  ContinuousMul.measurableMul₂

/-- Inversion on `Matrix.unitaryGroup (Fin n) ℂ` is Borel measurable. -/
scoped instance instMeasurableInvUnitaryGroup (n : ℕ) :
    MeasurableInv (Matrix.unitaryGroup (Fin n) ℂ) :=
  ⟨continuous_inv.measurable⟩

/-- The normalized Haar probability measure on the compact unitary group
`Matrix.unitaryGroup (Fin n) ℂ`, defined as `Measure.haarMeasure ⊤`. -/
def unitaryHaarProbMeasure (n : ℕ) : Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
  Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin n) ℂ))

/-- Definitional unfolding of `MeasureTheory.unitaryHaarProbMeasure`. -/
theorem unitaryHaarProbMeasure_def (n : ℕ) :
    unitaryHaarProbMeasure n =
      Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin n) ℂ)) := by
  rfl

/-- `unitaryHaarProbMeasure n` is a Haar measure on `U(n)`. -/
instance instIsHaarMeasureUnitaryHaarProbMeasure (n : ℕ) :
    (unitaryHaarProbMeasure n).IsHaarMeasure := by
  rw [unitaryHaarProbMeasure_def]
  infer_instance

/-- `unitaryHaarProbMeasure n` is a probability measure on `U(n)`. -/
instance instIsProbabilityMeasureUnitaryHaarProbMeasure (n : ℕ) :
    IsProbabilityMeasure (unitaryHaarProbMeasure n) where
  measure_univ := by
    rw [unitaryHaarProbMeasure_def,
      ← TopologicalSpace.PositiveCompacts.coe_top (α := Matrix.unitaryGroup (Fin n) ℂ)]
    exact Measure.haarMeasure_self

/-- `unitaryHaarProbMeasure n` is left-translation invariant on `U(n)`. -/
instance instIsMulLeftInvariantUnitaryHaarProbMeasure (n : ℕ) :
    (unitaryHaarProbMeasure n).IsMulLeftInvariant :=
  inferInstance

/-- `unitaryHaarProbMeasure n` is right-translation invariant on `U(n)`. -/
instance instIsMulRightInvariantUnitaryHaarProbMeasure (n : ℕ) :
    (unitaryHaarProbMeasure n).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaarProbMeasure n)

/-- `unitaryHaarProbMeasure n` is inversion-invariant on `U(n)`. -/
instance instIsInvInvariantUnitaryHaarProbMeasure (n : ℕ) :
    (unitaryHaarProbMeasure n).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaarProbMeasure n)

/-- Any left-invariant probability measure on `Matrix.unitaryGroup (Fin n) ℂ` coincides with
`unitaryHaarProbMeasure n`. -/
theorem eq_unitaryHaarProbMeasure_of_isMulLeftInvariant (n : ℕ)
    (ν : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = unitaryHaarProbMeasure n :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (unitaryHaarProbMeasure n) (by simp)

end MeasureTheory

/-! ### 2. Borel Structure and Pure-State Projection Matrix on $\mathbb{CP}^n$ -/

namespace TauCeti.ComplexProjectiveSpace

/-- Scoped Borel `σ`-algebra on `ComplexProjectiveSpace n`. -/
scoped instance instMeasurableSpace (n : ℕ) :
    MeasurableSpace (ComplexProjectiveSpace n) :=
  borel (ComplexProjectiveSpace n)

/-- `ComplexProjectiveSpace n` is a Borel space with its scoped `MeasurableSpace`. -/
scoped instance instBorelSpace (n : ℕ) :
    BorelSpace (ComplexProjectiveSpace n) :=
  ⟨rfl⟩

/-- Explicit entry formula for `(homeomorphProjectivization n ·).hermitianProjector` on a
unit-sphere representative:
`(homeomorphProjectivization n (mk n v)).hermitianProjector i j = v.1 i * star (v.1 j)`. -/
@[simp]
theorem hermitianProjector_homeomorphProjectivization_mk_apply {n : ℕ}
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (i j : Fin (n + 1)) :
    (homeomorphProjectivization n (mk n v)).hermitianProjector i j =
      (v : EuclideanSpace ℂ (Fin (n + 1))) i * star ((v : EuclideanSpace ℂ (Fin (n + 1))) j) := by
  rw [homeomorphProjectivization_mk, Projectivization.hermitianProjector_mk,
    rankOneHermitianProjector_apply, EuclideanSpace.star_dotProduct_self_eq_norm_sq,
    norm_eq_of_mem_sphere v]
  simp

/-- Continuity of `p ↦ (homeomorphProjectivization n p).hermitianProjector` on
`ComplexProjectiveSpace n`. -/
@[fun_prop]
theorem continuous_hermitianProjector_homeomorphProjectivization (n : ℕ) :
    Continuous (fun p : ComplexProjectiveSpace n ↦
      (homeomorphProjectivization n p).hermitianProjector) :=
  Projectivization.continuous_hermitianProjector.comp (homeomorphProjectivization n).continuous

/-- Every rank-one projector `(homeomorphProjectivization n p).hermitianProjector` is Hermitian. -/
theorem isHermitian_hermitianProjector_homeomorphProjectivization {n : ℕ}
    (p : ComplexProjectiveSpace n) :
    (homeomorphProjectivization n p).hermitianProjector.IsHermitian :=
  (mem_hermitianProjectorLocus.mp
    (Projectivization.hermitianProjector_mem_hermitianProjectorLocus _)).1.isSelfAdjoint

/-- Every rank-one projector `(homeomorphProjectivization n p).hermitianProjector` has unit
trace. -/
@[simp]
theorem trace_hermitianProjector_homeomorphProjectivization {n : ℕ}
    (p : ComplexProjectiveSpace n) :
    (homeomorphProjectivization n p).hermitianProjector.trace = 1 :=
  (mem_hermitianProjectorLocus.mp
    (Projectivization.hermitianProjector_mem_hermitianProjectorLocus _)).2

/-- Every rank-one projector `(homeomorphProjectivization n p).hermitianProjector` is idempotent
(`P * P = P`). -/
@[simp]
theorem hermitianProjector_homeomorphProjectivization_mul_self {n : ℕ}
    (p : ComplexProjectiveSpace n) :
    (homeomorphProjectivization n p).hermitianProjector *
        (homeomorphProjectivization n p).hermitianProjector =
      (homeomorphProjectivization n p).hermitianProjector :=
  (mem_hermitianProjectorLocus.mp
    (Projectivization.hermitianProjector_mem_hermitianProjectorLocus _)).1.isIdempotentElem

/-- Every rank-one projector `(homeomorphProjectivization n p).hermitianProjector` is positive
semidefinite. -/
theorem posSemidef_hermitianProjector_homeomorphProjectivization {n : ℕ}
    (p : ComplexProjectiveSpace n) :
    (homeomorphProjectivization n p).hermitianProjector.PosSemidef := by
  have h : (homeomorphProjectivization n p).hermitianProjectorᴴ *
      (homeomorphProjectivization n p).hermitianProjector =
      (homeomorphProjectivization n p).hermitianProjector := by
    rw [(isHermitian_hermitianProjector_homeomorphProjectivization p).eq,
      hermitianProjector_homeomorphProjectivization_mul_self]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every rank-one projector `(homeomorphProjectivization n p).hermitianProjector` is a quantum
density matrix. -/
theorem isDensityMatrix_hermitianProjector_homeomorphProjectivization {n : ℕ}
    (p : ComplexProjectiveSpace n) :
    (homeomorphProjectivization n p).hermitianProjector.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_hermitianProjector_homeomorphProjectivization p,
    trace_hermitianProjector_homeomorphProjectivization p⟩

/-- Expectation trace formula on a unit-sphere representative:
`(A * (homeomorphProjectivization n (mk n v)).hermitianProjector).trace =
⟪v, A.toEuclideanLin v⟫_ℂ`. -/
theorem trace_mul_hermitianProjector_homeomorphProjectivization_mk {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (A * (homeomorphProjectivization n (mk n v)).hermitianProjector).trace =
      inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (A.toEuclideanLin (v : EuclideanSpace ℂ (Fin (n + 1)))) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    hermitianProjector_homeomorphProjectivization_mk_apply, PiLp.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Finset.sum_mul Finset.univ (fun j ↦ A i j * v.val j) _).symm
  ring

/-- Trace overlap identity:
`((homeomorphProjectivization n p).hermitianProjector *
(homeomorphProjectivization n q).hermitianProjector).trace = (innerNorm p q)^2`. -/
theorem trace_hermitianProjector_homeomorphProjectivization_mul {n : ℕ}
    (p q : ComplexProjectiveSpace n) :
    ((homeomorphProjectivization n p).hermitianProjector *
        (homeomorphProjectivization n q).hermitianProjector).trace =
      ((innerNorm p q : ℝ) ^ 2 : ℂ) := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    induction q using ComplexProjectiveSpace.inductionOn with
    | h w =>
      rw [innerNorm_mk]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        hermitianProjector_homeomorphProjectivization_mk_apply]
      have hsum : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ((v : EuclideanSpace ℂ (Fin (n + 1))) i * star (v.val j)) *
            ((w : EuclideanSpace ℂ (Fin (n + 1))) j * star (w.val i))) =
          star (inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) w.val) *
            inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) w.val := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, map_sum, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum, RCLike.star_def, RCLike.conj_mul]
      norm_cast

/-- Real-part trace overlap formula:
`RCLike.re ((homeomorphProjectivization n p).hermitianProjector *
(homeomorphProjectivization n q).hermitianProjector).trace = innerNorm p q ^ 2`. -/
theorem re_trace_hermitianProjector_homeomorphProjectivization_mul {n : ℕ}
    (p q : ComplexProjectiveSpace n) :
    RCLike.re ((homeomorphProjectivization n p).hermitianProjector *
        (homeomorphProjectivization n q).hermitianProjector).trace =
      innerNorm p q ^ 2 := by
  rw [trace_hermitianProjector_homeomorphProjectivization_mul]
  norm_cast

/-- Two rays `p, q : ComplexProjectiveSpace n` are projectively orthogonal if and only if
`RCLike.re ((homeomorphProjectivization n p).hermitianProjector *
(homeomorphProjectivization n q).hermitianProjector).trace = 0`. -/
theorem re_trace_hermitianProjector_homeomorphProjectivization_mul_eq_zero_iff {n : ℕ}
    {p q : ComplexProjectiveSpace n} :
    RCLike.re ((homeomorphProjectivization n p).hermitianProjector *
        (homeomorphProjectivization n q).hermitianProjector).trace = 0 ↔
      IsOrthogonal p q := by
  rw [re_trace_hermitianProjector_homeomorphProjectivization_mul, sq_eq_zero_iff,
    isOrthogonal_iff]

end TauCeti.ComplexProjectiveSpace

/-! ### 3. Fubini–Study Probability and Volume Measures on $\mathbb{CP}^n$ -/

namespace MeasureTheory

open scoped TauCeti.ComplexProjectiveSpace

private lemma continuous_orbitBasePoint (n : ℕ) :
    Continuous fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
      U • TauCeti.ComplexProjectiveSpace.basePoint n :=
  continuous_id.smul continuous_const

private lemma measurable_orbitBasePoint (n : ℕ) :
    Measurable fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
      U • TauCeti.ComplexProjectiveSpace.basePoint n :=
  (continuous_orbitBasePoint n).measurable

private lemma measurable_unitary_smul_right {n : ℕ}
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    Measurable fun p : TauCeti.ComplexProjectiveSpace n ↦ U • p :=
  (Continuous.smul
    (continuous_const : Continuous fun _ : TauCeti.ComplexProjectiveSpace n ↦ U)
    continuous_id).measurable

private lemma measurable_unitary_smul (n : ℕ) :
    Measurable fun q : Matrix.unitaryGroup (Fin (n + 1)) ℂ × TauCeti.ComplexProjectiveSpace n ↦
      q.1 • q.2 :=
  continuous_smul.measurable

/-- The canonical $U(n + 1)$-invariant Fubini–Study probability measure on
`TauCeti.ComplexProjectiveSpace n`, defined as the pushforward of
`unitaryHaarProbMeasure (n + 1)` along the orbit map `U ↦ U • basePoint n`. -/
def fubiniStudyProbMeasure (n : ℕ) : Measure (TauCeti.ComplexProjectiveSpace n) :=
  (unitaryHaarProbMeasure (n + 1)).map
    (fun U ↦ U • TauCeti.ComplexProjectiveSpace.basePoint n)

/-- Definitional unfolding of `MeasureTheory.fubiniStudyProbMeasure`. -/
theorem fubiniStudyProbMeasure_def (n : ℕ) :
    fubiniStudyProbMeasure n =
      (unitaryHaarProbMeasure (n + 1)).map
        (fun U ↦ U • TauCeti.ComplexProjectiveSpace.basePoint n) := by
  rfl

/-- `fubiniStudyProbMeasure n` is a probability measure on `ComplexProjectiveSpace n`. -/
instance instIsProbabilityMeasureFubiniStudyProbMeasure (n : ℕ) :
    IsProbabilityMeasure (fubiniStudyProbMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_orbitBasePoint n).aemeasurable).2 inferInstance

/-- Left action by any `U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ` preserves
`fubiniStudyProbMeasure n`. -/
theorem measurePreserving_smul_fubiniStudyProbMeasure (n : ℕ)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    MeasurePreserving (fun p : TauCeti.ComplexProjectiveSpace n ↦ U • p)
      (fubiniStudyProbMeasure n) (fubiniStudyProbMeasure n) where
  measurable := measurable_unitary_smul_right U
  map_eq := by
    rw [fubiniStudyProbMeasure_def,
      Measure.map_map (measurable_unitary_smul_right U) (measurable_orbitBasePoint n)]
    have hcomp : (fun p : TauCeti.ComplexProjectiveSpace n ↦ U • p) ∘
        (fun V : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
          V • TauCeti.ComplexProjectiveSpace.basePoint n) =
        (fun V : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
          V • TauCeti.ComplexProjectiveSpace.basePoint n) ∘ (U * ·) :=
      funext fun V ↦ by simp [mul_smul]
    rw [hcomp, ← Measure.map_map (measurable_orbitBasePoint n) (measurable_const_mul U),
      map_mul_left_eq_self]

/-- **Uniqueness of the $U(n + 1)$-invariant Borel probability measure on $\mathbb{CP}^n$**: any
probability measure `μ` on `TauCeti.ComplexProjectiveSpace n` invariant under the action of
`Matrix.unitaryGroup (Fin (n + 1)) ℂ` equals `fubiniStudyProbMeasure n`. -/
theorem eq_fubiniStudyProbMeasure_of_unitaryInvariant (n : ℕ)
    (μ : Measure (TauCeti.ComplexProjectiveSpace n)) [IsProbabilityMeasure μ]
    (hinv : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ, μ.map (fun p ↦ U • p) = μ) :
    μ = fubiniStudyProbMeasure n := by
  let γ := unitaryHaarProbMeasure (n + 1)
  let p₀ := TauCeti.ComplexProjectiveSpace.basePoint n
  ext s hs
  let g : TauCeti.ComplexProjectiveSpace n → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hs
  let f : Matrix.unitaryGroup (Fin (n + 1)) ℂ × TauCeti.ComplexProjectiveSpace n → ℝ≥0∞ :=
    fun q ↦ g (q.1 • q.2)
  have hf : Measurable f := hg.comp (measurable_unitary_smul n)
  have hLHS : ∫⁻ U, ∫⁻ p, f (U, p) ∂μ ∂γ = μ s := by
    have hinner : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ, ∫⁻ p, f (U, p) ∂μ = μ s :=
      fun U ↦ by
        change ∫⁻ p, g (U • p) ∂μ = μ s
        rw [← lintegral_map hg (measurable_unitary_smul_right U), hinv U]
        exact lintegral_indicator_one hs
    simp_rw [hinner]
    simp [γ]
  have hRHS : ∫⁻ p, ∫⁻ U, f (U, p) ∂γ ∂μ = fubiniStudyProbMeasure n s := by
    have hinner : ∀ p : TauCeti.ComplexProjectiveSpace n,
        ∫⁻ U, f (U, p) ∂γ = fubiniStudyProbMeasure n s := fun p ↦ by
      obtain ⟨V, rfl⟩ := MulAction.exists_smul_eq (Matrix.unitaryGroup (Fin (n + 1)) ℂ) p₀ p
      change ∫⁻ U, g (U • (V • p₀)) ∂γ = _
      simp_rw [← mul_smul]
      rw [lintegral_mul_right_eq_self (fun U ↦ g (U • p₀)) V,
        fubiniStudyProbMeasure_def, ← lintegral_map hg (measurable_orbitBasePoint n)]
      exact lintegral_indicator_one hs
    simp_rw [hinner]
    simp
  have hfub := (lintegral_prod (μ := γ) (ν := μ) f hf.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := μ) f hf.aemeasurable)
  rw [hLHS, hRHS] at hfub
  exact hfub

/-- The dimension-scaled Fubini–Study measure $\mathrm{d}\mu_\psi = (n + 1)\,\mathrm{d}\mu_{\rm FS}$
on `TauCeti.ComplexProjectiveSpace n` with total volume `n + 1`. -/
def fubiniStudyMeasure (n : ℕ) : Measure (TauCeti.ComplexProjectiveSpace n) :=
  ((n + 1 : ℕ) : ℝ≥0∞) • fubiniStudyProbMeasure n

/-- Definitional unfolding of `MeasureTheory.fubiniStudyMeasure`. -/
theorem fubiniStudyMeasure_def (n : ℕ) :
    fubiniStudyMeasure n = ((n + 1 : ℕ) : ℝ≥0∞) • fubiniStudyProbMeasure n := by
  rfl

/-- `fubiniStudyMeasure n` is a finite measure on `ComplexProjectiveSpace n`. -/
instance instIsFiniteMeasureFubiniStudyMeasure (n : ℕ) :
    IsFiniteMeasure (fubiniStudyMeasure n) :=
  ⟨by simp [fubiniStudyMeasure_def]⟩

/-- The total mass of `fubiniStudyMeasure n` is `n + 1` (the Hilbert-space dimension). -/
@[simp]
theorem fubiniStudyMeasure_univ (n : ℕ) :
    fubiniStudyMeasure n Set.univ = (n + 1 : ℕ) := by
  simp [fubiniStudyMeasure_def]

/-! ### 4. First and Second Projective Moment Identities -/

section Moments

private def matrixEntryCLM (m : Type*) [Fintype m] (i j : m) :
    Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma integral_matrix_apply {X m : Type*} [MeasurableSpace X] [Fintype m] [DecidableEq m]
    {μ : Measure X} {F : X → Matrix m m ℂ} (hF : Integrable F μ) (i j : m) :
    (∫ x, F x ∂μ) i j = ∫ x, F x i j ∂μ :=
  ((matrixEntryCLM m i j).integral_comp_comm hF).symm

private lemma continuous_sum_fn {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_unitary_entry {m : ℕ} (r s : Fin m) :
    Continuous fun U : Matrix.unitaryGroup (Fin m) ℂ ↦
      (U : Matrix (Fin m) (Fin m) ℂ) r s :=
  (continuous_apply s).comp ((continuous_apply r).comp continuous_subtypeVal)

private lemma hermitianProjector_orbitBasePoint_apply {n : ℕ}
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
        (U • TauCeti.ComplexProjectiveSpace.basePoint n)).hermitianProjector i j =
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0) := by
  rw [TauCeti.ComplexProjectiveSpace.basePoint_def, TauCeti.ComplexProjectiveSpace.smul_mk,
    TauCeti.ComplexProjectiveSpace.hermitianProjector_homeomorphProjectivization_mk_apply,
    LinearIsometryEquiv.coe_smul_unitSphere,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_single]
  rfl

private def phaseDiagUnitary {n : ℕ} (r : Fin (n + 1)) (z : ℂ) (hz : z * star z = 1) :
    Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨Matrix.diagonal (fun i ↦ if i = r then z else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      split_ifs
      · exact hz
      · simp
    · simp [hij]⟩

private lemma phaseDiagUnitary_mul_apply {n : ℕ} (r : Fin (n + 1)) (z : ℂ) (hz : z * star z = 1)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    ((phaseDiagUnitary r z hz * U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j =
      (if i = r then z else 1) * (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j := by
  change (Matrix.diagonal (fun k ↦ if k = r then z else 1) *
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i j = _
  rw [Matrix.diagonal_mul]

private def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨Matrix.of (fun i j ↦ if σ i = j then 1 else 0), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h
        exact absurd (Finset.mem_univ (σ i)) h
    · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [hij])
      by_cases hik : σ i = k
      · subst hik
        have hjk : σ j ≠ σ i := fun h ↦ hij (σ.injective h.symm)
        simp [hjk]
      · simp [hik]⟩

private lemma permUnitary_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    ((permUnitary σ * U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j =
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ i) j := by
  change (Matrix.of (fun r s ↦ if σ r = s then (1 : ℂ) else 0) *
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i j = _
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ (σ i)) h

private lemma unitary_col_zero_norm_sum {n : ℕ}
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∑ i : Fin (n + 1),
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0) = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
  have h00 := congrFun (congrFun hU 0) 0
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h00
  simpa [mul_comm] using h00

private lemma integral_col_two_point {n : ℕ} (i j : Fin (n + 1)) :
    ∫ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0)
      ∂unitaryHaarProbMeasure (n + 1) =
      if i = j then ((n + 1 : ℂ)⁻¹) else 0 := by
  let μ := unitaryHaarProbMeasure (n + 1)
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hdiag_eq : ∀ k : Fin (n + 1),
        (∫ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
          (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0 *
            star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0) ∂μ) =
        ∫ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
          (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
            star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0) ∂μ := by
      intro k
      have hinv := integral_mul_left_eq_self (μ := μ)
        (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
          (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
            star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0))
        (permUnitary (Equiv.swap i k))
      rw [← hinv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      simp [permUnitary_mul_apply]
    have hsum : ∑ k : Fin (n + 1),
        (∫ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
          (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0 *
            star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0) ∂μ) = 1 := by
      rw [← integral_finsetSum Finset.univ fun k _ ↦ ?_]
      · simp_rw [unitary_col_zero_norm_sum]
        simp [μ]
      · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        exact (continuous_unitary_entry k 0).mul (continuous_unitary_entry k 0).star
    simp_rw [hdiag_eq] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcast : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact eq_inv_of_mul_eq_one_right hsum
  · simp only [hij, ↓reduceIte]
    have hneg1 : (-1 : ℂ) * star (-1 : ℂ) = 1 := by norm_num
    let F : Matrix.unitaryGroup (Fin (n + 1)) ℂ → ℂ := fun U ↦
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0)
    have hinv := integral_mul_left_eq_self (μ := μ) F (phaseDiagUnitary i (-1) hneg1)
    have hji : j ≠ i := Ne.symm hij
    have hneg_fn : ∀ U, F (phaseDiagUnitary i (-1) hneg1 * U) = -F U := fun U ↦ by
      simp only [F, phaseDiagUnitary_mul_apply, ↓reduceIte, hji, one_mul]
      ring
    simp_rw [hneg_fn, integral_neg] at hinv
    change ∫ U, F U ∂μ = 0
    linear_combination -(2⁻¹ : ℂ) * hinv

/-- **First Fubini–Study moment (probability normalization)**:
$\int_{\mathbb{CP}^n} |\psi\rangle\langle\psi|\,\mathrm{d}\mu_{\rm FS,prob}(\psi) =
\frac{1}{n + 1} I_{n+1}$. -/
theorem integral_hermitianProjector_fubiniStudyProbMeasure (n : ℕ) :
    ∫ p, (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ∂fubiniStudyProbMeasure n =
      ((n + 1 : ℂ)⁻¹) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hint : Integrable
      (fun p ↦ (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector)
      (fubiniStudyProbMeasure n) :=
    (TauCeti.ComplexProjectiveSpace.continuous_hermitianProjector_homeomorphProjectivization
      n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext i j
  rw [integral_matrix_apply hint i j]
  let g : TauCeti.ComplexProjectiveSpace n → ℂ :=
    fun p ↦ (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector i j
  have hg : Continuous g :=
    (continuous_apply j).comp
      ((continuous_apply i).comp
        (TauCeti.ComplexProjectiveSpace.continuous_hermitianProjector_homeomorphProjectivization n))
  change ∫ p, g p ∂fubiniStudyProbMeasure n = _
  rw [fubiniStudyProbMeasure_def,
    integral_map (measurable_orbitBasePoint n).aemeasurable hg.measurable.aestronglyMeasurable]
  simp_rw [g, hermitianProjector_orbitBasePoint_apply]
  rw [integral_col_two_point i j]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Resolution of the identity under the scaled Fubini–Study measure**:
$\int_{\mathbb{CP}^n} |\psi\rangle\langle\psi|\,\mathrm{d}\mu_\psi = I_{n+1}$. -/
theorem integral_hermitianProjector_fubiniStudyMeasure (n : ℕ) :
    ∫ p, (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ∂fubiniStudyMeasure n =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  rw [fubiniStudyMeasure_def, integral_smul_measure,
    integral_hermitianProjector_fubiniStudyProbMeasure]
  ext i j
  simp only [ENNReal.toReal_natCast, Matrix.smul_apply, Matrix.one_apply]
  rw [Complex.real_smul, smul_eq_mul]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  split_ifs
  · field_simp [hn]
  · ring

private lemma i_factor_eq_one_iff (p1 p2 q1 q2 : Bool) :
    (if p1 then Complex.I else 1) * (if p2 then Complex.I else 1) *
      ((if q1 then -Complex.I else 1) * (if q2 then -Complex.I else 1)) = 1 ↔
      (p1.toNat + p2.toNat = q1.toNat + q2.toNat) := by
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [Complex.ext_iff, Complex.I_re, Complex.I_im] <;> norm_num

private lemma multiset_pair_of_counts {α : Type*} [DecidableEq α] (i j k l : α)
    (h : ∀ r : α, (decide (i = r)).toNat + (decide (k = r)).toNat =
      (decide (j = r)).toNat + (decide (l = r)).toNat) :
    (i = j ∧ k = l) ∨ (i = l ∧ k = j) := by
  have hi := h i
  have hk := h k
  by_cases hik : i = k
  · subst hik
    simp only [decide_true, Bool.toNat_true] at hi
    by_cases hij : j = i <;> by_cases hil : l = i
    · exact Or.inl ⟨hij.symm, hil.symm⟩
    · simp [hij, hil] at hi
    · simp [hij, hil] at hi
    · simp [hij, hil] at hi
  · have hki : k ≠ i := Ne.symm hik
    simp only [decide_true, hki, decide_false, Bool.toNat_true, Bool.toNat_false, add_zero] at hi
    simp only [hik, decide_false, decide_true, Bool.toNat_false, Bool.toNat_true, zero_add] at hk
    by_cases hij : j = i
    · subst hij
      left
      refine ⟨rfl, ?_⟩
      by_cases hlk : l = k
      · exact hlk.symm
      · simp [hik, hlk] at hk
    · right
      have hil : l = i := by
        by_contra hli
        simp [hij, hli] at hi
      subst hil
      refine ⟨rfl, ?_⟩
      by_contra hkj
      have hjk : j ≠ k := Ne.symm hkj
      simp [hjk, hik] at hk

private lemma integral_col_four_point_eq_zero_of_not_pair {n : ℕ}
    {i j k l : Fin (n + 1)} (hnot : ¬ ((i = j ∧ k = l) ∨ (i = l ∧ k = j))) :
    ∫ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0) *
        ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0 *
          star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) l 0))
      ∂unitaryHaarProbMeasure (n + 1) = 0 := by
  have hex : ∃ r : Fin (n + 1),
      (decide (i = r)).toNat + (decide (k = r)).toNat ≠
        (decide (j = r)).toNat + (decide (l = r)).toNat := by
    by_contra hall
    push Not at hall
    exact hnot (multiset_pair_of_counts i j k l hall)
  obtain ⟨r, hr⟩ := hex
  have hI : Complex.I * star Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  let c : ℂ :=
    (if decide (i = r) then Complex.I else 1) * (if decide (k = r) then Complex.I else 1) *
      ((if decide (j = r) then -Complex.I else 1) * (if decide (l = r) then -Complex.I else 1))
  have hc_ne : c ≠ 1 := fun hc1 ↦ hr ((i_factor_eq_one_iff _ _ _ _).mp hc1)
  let F : Matrix.unitaryGroup (Fin (n + 1)) ℂ → ℂ := fun U ↦
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
      star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0) *
      ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) l 0))
  have hinv := integral_mul_left_eq_self (μ := unitaryHaarProbMeasure (n + 1)) F
    (phaseDiagUnitary r Complex.I hI)
  have hmul : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      F (phaseDiagUnitary r Complex.I hI * U) = c * F U := by
    intro U
    have hstar : ∀ p : Prop, [Decidable p] →
        star (if p then Complex.I else (1 : ℂ)) = if p then -Complex.I else 1 := by
      intro p _
      split_ifs <;> simp
    simp only [F, c, phaseDiagUnitary_mul_apply, star_mul, hstar, decide_eq_true_eq]
    ring
  simp_rw [hmul, integral_const_mul] at hinv
  have hsub : (c - 1) * ∫ U, F U ∂unitaryHaarProbMeasure (n + 1) = 0 := by
    linear_combination hinv
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc_ne)

private lemma fin_zero_ne_one (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  simpa using congrArg Fin.val h

private lemma fin_one_ne_zero (n : ℕ) : (1 : Fin (n + 2)) ≠ 0 :=
  (fin_zero_ne_one n).symm

private noncomputable def planeHadamardMatrix (n : ℕ) (ζ : ℂ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then s else if j = 1 then s * ζ else 0
    else if i = 1 then
      if j = 0 then s else if j = 1 then -(s * ζ) else 0
    else if i = j then 1 else 0

private lemma planeHadamard_mem_unitaryGroup (n : ℕ) {ζ : ℂ} (hζ : ζ * star ζ = 1) :
    planeHadamardMatrix n ζ ∈ Matrix.unitaryGroup (Fin (n + 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs_star : star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = (2⁻¹ : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
        = (((((Real.sqrt 2 : ℝ)⁻¹) ^ 2 : ℝ) : ℂ)) := by norm_cast; ring
      _ = (2⁻¹ : ℂ) := by rw [h2]; push_cast; rfl
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fin_zero_ne_one n
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fin_one_ne_zero n
  ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  have hsplit : ∀ f : Fin (n + 2) → ℂ,
      (∑ k : Fin (n + 2), f k) = f 0 + f 1 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1), f k := by
    intro f
    have h1 := (Finset.add_sum_erase (s := Finset.univ) (a := (0 : Fin (n + 2))) f
      (Finset.mem_univ 0)).symm
    have hmem1 : (1 : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0 :=
      Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩
    have h2 := (Finset.add_sum_erase (s := Finset.univ.erase 0) (a := (1 : Fin (n + 2))) f
      hmem1).symm
    have hfilt : ((Finset.univ : Finset (Fin (n + 2))).erase 0).erase 1 =
        Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1) := by
      ext k
      simp [and_comm]
    rw [h1, h2, hfilt, add_assoc]
  rw [hsplit]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1),
          (planeHadamardMatrix n ζ 0 k * star (planeHadamardMatrix n ζ 0 k))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases (Finset.mem_filter.mp hk).2 with ⟨hk0, hk1⟩
        simp [planeHadamardMatrix, hk0, hk1]
      rw [hrest, add_zero]
      simp only [planeHadamardMatrix, Matrix.of_apply, ↓reduceIte, h10, star_mul, hs_star]
      linear_combination (1 + ζ * star ζ) * hs2 + (2⁻¹ : ℂ) * hζ
    · by_cases hj1 : j = 1
      · subst hj1
        have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1),
            (planeHadamardMatrix n ζ 0 k * star (planeHadamardMatrix n ζ 1 k))) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rcases (Finset.mem_filter.mp hk).2 with ⟨hk0, hk1⟩
          simp [planeHadamardMatrix, hk0, hk1]
        rw [hrest, add_zero]
        simp only [planeHadamardMatrix, Matrix.of_apply, ↓reduceIte, h01, h10, star_neg, star_mul,
          hs_star]
        linear_combination -((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * hζ
      · have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1),
            (planeHadamardMatrix n ζ 0 k * star (planeHadamardMatrix n ζ j k))) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rcases (Finset.mem_filter.mp hk).2 with ⟨hk0, hk1⟩
          simp [planeHadamardMatrix, hk0, hk1]
        rw [hrest, add_zero]
        have h0j : (0 : Fin (n + 2)) ≠ j := Ne.symm hj0
        simp [planeHadamardMatrix, hj0, hj1, h0j, h10]
  · by_cases hi1 : i = 1
    · subst hi1
      by_cases hj0 : j = 0
      · subst hj0
        have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1),
            (planeHadamardMatrix n ζ 1 k * star (planeHadamardMatrix n ζ 0 k))) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rcases (Finset.mem_filter.mp hk).2 with ⟨hk0, hk1⟩
          simp [planeHadamardMatrix, hk0, hk1]
        rw [hrest, add_zero]
        simp only [planeHadamardMatrix, Matrix.of_apply, ↓reduceIte, h10, star_mul, hs_star]
        linear_combination -((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * hζ
      · by_cases hj1 : j = 1
        · subst hj1
          have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1),
              (planeHadamardMatrix n ζ 1 k * star (planeHadamardMatrix n ζ 1 k))) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rcases (Finset.mem_filter.mp hk).2 with ⟨hk0, hk1⟩
            simp [planeHadamardMatrix, hk0, hk1]
          rw [hrest, add_zero]
          simp only [planeHadamardMatrix, Matrix.of_apply, ↓reduceIte, h10, star_neg, star_mul,
            hs_star]
          linear_combination (1 + ζ * star ζ) * hs2 + (2⁻¹ : ℂ) * hζ
        · have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) ↦ k ≠ 0 ∧ k ≠ 1),
              (planeHadamardMatrix n ζ 1 k * star (planeHadamardMatrix n ζ j k))) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rcases (Finset.mem_filter.mp hk).2 with ⟨hk0, hk1⟩
            simp [planeHadamardMatrix, hk0, hk1]
          rw [hrest, add_zero]
          have h1j : (1 : Fin (n + 2)) ≠ j := Ne.symm hj1
          simp [planeHadamardMatrix, hj0, hj1, h1j, h10]
    · have hi0' : (planeHadamardMatrix n ζ i 0) = 0 := by simp [planeHadamardMatrix, hi0, hi1]
      have hi1' : (planeHadamardMatrix n ζ i 1) = 0 := by simp [planeHadamardMatrix, hi0, hi1]
      rw [hi0', zero_mul, hi1', zero_mul, add_zero, zero_add]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp [planeHadamardMatrix, hi0, hi1]
        · intro k _ hki
          simp [planeHadamardMatrix, hi0, hi1, Ne.symm hki]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, hi1⟩) hmem
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          simp [planeHadamardMatrix, hi0, hi1, Ne.symm hij]
        · simp [planeHadamardMatrix, hi0, hi1, hik]

private noncomputable def planeHadamardUnitary (n : ℕ) (ζ : ℂ) (hζ : ζ * star ζ = 1) :
    Matrix.unitaryGroup (Fin (n + 2)) ℂ :=
  ⟨planeHadamardMatrix n ζ, planeHadamard_mem_unitaryGroup n hζ⟩

private lemma planeHadamardUnitary_mul_zero {n : ℕ} (ζ : ℂ) (hζ : ζ * star ζ = 1)
    (U : Matrix.unitaryGroup (Fin (n + 2)) ℂ) :
    ((planeHadamardUnitary n ζ hζ * U : Matrix.unitaryGroup (Fin (n + 2)) ℂ) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 0 0 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 0 0 +
          ζ * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 1 0) := by
  change (planeHadamardMatrix n ζ * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) 0 0 = _
  rw [Matrix.mul_apply]
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fin_one_ne_zero n
  have hsplit := (Finset.add_sum_erase (s := Finset.univ) (a := (0 : Fin (n + 2)))
    (fun k ↦ planeHadamardMatrix n ζ 0 k * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) k 0)
    (Finset.mem_univ 0)).symm
  have hmem1 : (1 : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0 :=
    Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩
  have hsplit2 := (Finset.add_sum_erase (s := Finset.univ.erase 0) (a := (1 : Fin (n + 2)))
    (fun k ↦ planeHadamardMatrix n ζ 0 k * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) k 0)
    hmem1).symm
  rw [hsplit, hsplit2]
  have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin (n + 2))).erase 0).erase 1,
      planeHadamardMatrix n ζ 0 k * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) k 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [planeHadamardMatrix, hk0, hk1]
  rw [hrest, add_zero]
  simp only [planeHadamardMatrix, Matrix.of_apply, ↓reduceIte, h10]
  ring

private lemma planeHadamardUnitary_mul_one {n : ℕ} (ζ : ℂ) (hζ : ζ * star ζ = 1)
    (U : Matrix.unitaryGroup (Fin (n + 2)) ℂ) :
    ((planeHadamardUnitary n ζ hζ * U : Matrix.unitaryGroup (Fin (n + 2)) ℂ) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 1 0 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 0 0 -
          ζ * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 1 0) := by
  change (planeHadamardMatrix n ζ * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) 1 0 = _
  rw [Matrix.mul_apply]
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fin_one_ne_zero n
  have hsplit := (Finset.add_sum_erase (s := Finset.univ) (a := (0 : Fin (n + 2)))
    (fun k ↦ planeHadamardMatrix n ζ 1 k * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) k 0)
    (Finset.mem_univ 0)).symm
  have hmem1 : (1 : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0 :=
    Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩
  have hsplit2 := (Finset.add_sum_erase (s := Finset.univ.erase 0) (a := (1 : Fin (n + 2)))
    (fun k ↦ planeHadamardMatrix n ζ 1 k * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) k 0)
    hmem1).symm
  rw [hsplit, hsplit2]
  have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin (n + 2))).erase 0).erase 1,
      planeHadamardMatrix n ζ 1 k * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) k 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [planeHadamardMatrix, h10, hk0, hk1]
  rw [hrest, add_zero]
  simp only [planeHadamardMatrix, Matrix.of_apply, ↓reduceIte, h10]
  ring

private lemma hadamard_quartic_identity (a b : ℂ) :
    let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
    let q : ℂ → ℂ := fun z ↦ (z * star z) * (z * star z)
    q (s * (a + b)) + q (s * (a - b)) +
      q (s * (a + Complex.I * b)) + q (s * (a - Complex.I * b)) =
      q a + q b + 4 * ((a * star a) * (b * star b)) := by
  intro s q
  have hs_star : star s = s := Complex.conj_ofReal _
  have hs4 : s ^ 4 = (4⁻¹ : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ)⁻¹) ^ 4 = (4⁻¹ : ℝ) := by
      have hsq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = (2⁻¹ : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc ((Real.sqrt 2 : ℝ)⁻¹) ^ 4 = (((Real.sqrt 2 : ℝ)⁻¹) ^ 2) ^ 2 := by ring
        _ = 4⁻¹ := by rw [hsq]; norm_num
    calc s ^ 4 = (((((Real.sqrt 2 : ℝ)⁻¹) ^ 4 : ℝ) : ℂ)) := by simp [s]
      _ = 4⁻¹ := by rw [h2]; push_cast; rfl
  have hI_star : star Complex.I = -Complex.I := by simp
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  dsimp only [q]
  simp only [star_mul, star_add, star_sub, hs_star, hI_star]
  linear_combination
    (4 * (a * star a) ^ 2 + 4 * (b * star b) ^ 2 + 16 * ((a * star a) * (b * star b))) * hs4 +
      s ^ 4 * (-8 * a * b * star a * star b + 2 * a ^ 2 * (star b) ^ 2 +
        2 * b ^ 2 * (star a) ^ 2 + 2 * b ^ 2 * (star b) ^ 2 * (Complex.I ^ 2 - 1)) * hI2

private lemma exists_perm_zero_one {n : ℕ} {i k : Fin (n + 2)} (hik : i ≠ k) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = k := by
  let τ := Equiv.swap (0 : Fin (n + 2)) i
  have hτ0 : τ 0 = i := Equiv.swap_apply_left 0 i
  have hτ1_ne_i : τ 1 ≠ i := fun h ↦ by
    have : (1 : Fin (n + 2)) = 0 := τ.injective (h.trans hτ0.symm)
    exact fin_one_ne_zero n this
  refine ⟨τ.trans (Equiv.swap (τ 1) k), ?_, ?_⟩
  · rw [Equiv.trans_apply, hτ0, Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ1_ne_i) hik]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

private lemma integral_col_four_point_succ (n : ℕ) :
    let μ := unitaryHaarProbMeasure (n + 2)
    let q : ℂ → ℂ := fun z ↦ (z * star z) * (z * star z)
    (∫ U : Matrix.unitaryGroup (Fin (n + 2)) ℂ,
        q ((U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 0 0) ∂μ) =
      2 * ∫ U : Matrix.unitaryGroup (Fin (n + 2)) ℂ,
        ((U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 0 0 *
          star ((U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 0 0)) *
        ((U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 1 0 *
          star ((U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 1 0)) ∂μ := by
  intro μ q
  have hq_cont : Continuous q := (continuous_id.mul continuous_star).mul
    (continuous_id.mul continuous_star)
  let u0 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ :=
    fun U ↦ (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 0 0
  let u1 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ :=
    fun U ↦ (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) 1 0
  have hu0 : Continuous u0 := continuous_unitary_entry 0 0
  have hu1 : Continuous u1 := continuous_unitary_entry 1 0
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  let f1 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ := fun U ↦ q (s * (u0 U + u1 U))
  let f2 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ := fun U ↦ q (s * (u0 U - u1 U))
  let f3 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ := fun U ↦ q (s * (u0 U + Complex.I * u1 U))
  let f4 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ := fun U ↦ q (s * (u0 U - Complex.I * u1 U))
  let g0 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ := fun U ↦ q (u0 U)
  let g1 : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ := fun U ↦ q (u1 U)
  let gb : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ :=
    fun U ↦ (u0 U * star (u0 U)) * (u1 U * star (u1 U))
  let α : ℂ := ∫ U, g0 U ∂μ
  let β : ℂ := ∫ U, gb U ∂μ
  have hα1 : (∫ U, g1 U ∂μ) = α := by
    have hinv := integral_mul_left_eq_self (μ := μ) g0 (permUnitary (Equiv.swap 0 1))
    dsimp only [α]
    rw [← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [g0, g1, u0, u1, permUnitary_mul_apply]
  have h1 : (1 : ℂ) * star (1 : ℂ) = 1 := by simp
  have hI : Complex.I * star Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  have ht1 : (∫ U, f1 U ∂μ) = α := by
    have hinv := integral_mul_left_eq_self (μ := μ) g0 (planeHadamardUnitary n 1 h1)
    dsimp only [α]
    rw [← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [f1, g0, u0, u1, s, planeHadamardUnitary_mul_zero]
  have ht2 : (∫ U, f2 U ∂μ) = α := by
    have hinv := integral_mul_left_eq_self (μ := μ) g1 (planeHadamardUnitary n 1 h1)
    rw [← hα1, ← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [f2, g1, u0, u1, s, planeHadamardUnitary_mul_one]
  have ht3 : (∫ U, f3 U ∂μ) = α := by
    have hinv := integral_mul_left_eq_self (μ := μ) g0 (planeHadamardUnitary n Complex.I hI)
    dsimp only [α]
    rw [← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [f3, g0, u0, u1, s, planeHadamardUnitary_mul_zero]
  have ht4 : (∫ U, f4 U ∂μ) = α := by
    have hinv := integral_mul_left_eq_self (μ := μ) g1 (planeHadamardUnitary n Complex.I hI)
    rw [← hα1, ← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [f4, g1, u0, u1, s, planeHadamardUnitary_mul_one]
  have hint_cont : ∀ g : Matrix.unitaryGroup (Fin (n + 2)) ℂ → ℂ,
      Continuous g → Integrable g μ := fun g hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable f1 μ := hint_cont _ (hq_cont.comp (continuous_const.mul (hu0.add hu1)))
  have hi2 : Integrable f2 μ := hint_cont _ (hq_cont.comp (continuous_const.mul (hu0.sub hu1)))
  have hi3 : Integrable f3 μ := hint_cont _
    (hq_cont.comp (continuous_const.mul (hu0.add (continuous_const.mul hu1))))
  have hi4 : Integrable f4 μ := hint_cont _
    (hq_cont.comp (continuous_const.mul (hu0.sub (continuous_const.mul hu1))))
  have hiα0 : Integrable g0 μ := hint_cont _ (hq_cont.comp hu0)
  have hiα1 : Integrable g1 μ := hint_cont _ (hq_cont.comp hu1)
  have hiβ : Integrable gb μ := hint_cont _
    ((hu0.mul hu0.star).mul (hu1.mul hu1.star))
  have hi12 : Integrable (fun U ↦ f1 U + f2 U) μ := hi1.add hi2
  have hi123 : Integrable (fun U ↦ f1 U + f2 U + f3 U) μ := hi12.add hi3
  have hig01 : Integrable (fun U ↦ g0 U + g1 U) μ := hiα0.add hiα1
  have higb4 : Integrable (fun U ↦ 4 * gb U) μ := hiβ.const_mul 4
  have hsum_id : (∫ U, (f1 U + f2 U + f3 U + f4 U) ∂μ) =
      ∫ U, (g0 U + g1 U + 4 * gb U) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    exact hadamard_quartic_identity (u0 U) (u1 U)
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2, ht1, ht2, ht3, ht4,
    integral_add hig01 higb4, integral_add hiα0 hiα1, integral_const_mul, hα1] at hsum_id
  change α = 2 * β
  linear_combination (2⁻¹ : ℂ) * hsum_id

private lemma integral_col_four_point {n : ℕ} (i j k l : Fin (n + 1)) :
    ∫ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0) *
        ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0 *
          star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) l 0))
      ∂unitaryHaarProbMeasure (n + 1) =
      (((n + 1 : ℂ) * (n + 2 : ℂ))⁻¹) *
        ((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) := by
  by_cases hpair : (i = j ∧ k = l) ∨ (i = l ∧ k = j)
  · rcases n with _ | m
    · have hi0 : i = 0 := Fin.fin_one_eq_zero i
      have hj0 : j = 0 := Fin.fin_one_eq_zero j
      have hk0 : k = 0 := Fin.fin_one_eq_zero k
      have hl0 : l = 0 := Fin.fin_one_eq_zero l
      subst hi0 hj0 hk0 hl0
      have h1 : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
          (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * star ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 := by
        intro U
        simpa using unitary_col_zero_norm_sum U
      simp_rw [h1]
      simp
      norm_num
    · let μ := unitaryHaarProbMeasure (m + 2)
      let g : Fin (m + 2) → Fin (m + 2) → Matrix.unitaryGroup (Fin (m + 2)) ℂ → ℂ :=
        fun r s U ↦
          ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) r 0 *
            star ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) r 0)) *
          ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) s 0 *
            star ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) s 0))
      let β : ℂ := ∫ U, g 0 1 U ∂μ
      have hα_eq : ∀ r : Fin (m + 2), (∫ U, g r r U ∂μ) = 2 * β := by
        intro r
        have hinv := integral_mul_left_eq_self (μ := μ) (g 0 0) (permUnitary (Equiv.swap 0 r))
        have hr0 : (∫ U, g r r U ∂μ) = ∫ U, g 0 0 U ∂μ := by
          rw [← hinv]
          refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          simp [g, permUnitary_mul_apply]
        rw [hr0]
        exact integral_col_four_point_succ m
      have hβ_eq : ∀ {r s : Fin (m + 2)}, r ≠ s → (∫ U, g r s U ∂μ) = β := by
        intro r s hrs
        obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hrs
        have hinv := integral_mul_left_eq_self (μ := μ) (g 0 1) (permUnitary σ)
        change (∫ U, g r s U ∂μ) = ∫ U, g 0 1 U ∂μ
        rw [← hinv]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        simp [g, permUnitary_mul_apply, hσ0, hσ1]
      have hg_val : ∀ r s : Fin (m + 2), (∫ U, g r s U ∂μ) =
          β * (1 + if r = s then 1 else 0) := by
        intro r s
        by_cases hrs : r = s
        · subst hrs
          rw [hα_eq r]
          simp
          ring
        · rw [hβ_eq hrs]
          simp [hrs]
      have hβ_val : β = (((m + 1 + 1 : ℂ) * (m + 1 + 2 : ℂ))⁻¹) := by
        have htot : ∑ r : Fin (m + 2), ∑ s : Fin (m + 2), (∫ U, g r s U ∂μ) = 1 := by
          have hg_cont : ∀ r s : Fin (m + 2), Continuous (g r s) := fun r s ↦
            ((continuous_unitary_entry r 0).mul (continuous_unitary_entry r 0).star).mul
              ((continuous_unitary_entry s 0).mul (continuous_unitary_entry s 0).star)
          have hint : ∀ r s : Fin (m + 2), Integrable (g r s) μ := fun r s ↦
            (hg_cont r s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hinner_int : ∀ r : Fin (m + 2),
              Integrable (fun U ↦ ∑ s : Fin (m + 2), g r s U) μ := fun r ↦
            (continuous_sum_fn Finset.univ fun s _ ↦
              hg_cont r s).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          simp_rw [← integral_finsetSum Finset.univ fun s _ ↦ hint _ s]
          rw [← integral_finsetSum Finset.univ fun r _ ↦ hinner_int r]
          have h1 : ∀ U : Matrix.unitaryGroup (Fin (m + 2)) ℂ,
              (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), g r s U) = 1 := by
            intro U
            have hu := unitary_col_zero_norm_sum U
            calc (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), g r s U)
                = (∑ r : Fin (m + 2), (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) r 0 *
                    star ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) r 0)) *
                  (∑ s : Fin (m + 2), (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) s 0 *
                    star ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) s 0)) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  rw [Finset.mul_sum]
              _ = 1 := by rw [hu, mul_one]
          simp_rw [h1]
          simp [μ]
        simp_rw [hg_val] at htot
        have hcard : (∑ r : Fin (m + 2), ∑ s : Fin (m + 2),
            β * (1 + if r = s then (1 : ℂ) else 0)) =
            ((m + 1 + 1 : ℂ) * (m + 1 + 2 : ℂ)) * β := by
          have hinner : ∀ r : Fin (m + 2),
              (∑ s : Fin (m + 2), β * (1 + if r = s then (1 : ℂ) else 0)) =
              β * ((m : ℂ) + 3) := by
            intro r
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            push_cast
            ring
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
        rw [hcard] at htot
        exact eq_inv_of_mul_eq_one_right htot
      have hcast : (((m + 1 : ℕ) + 1 : ℂ) * (((m + 1 : ℕ) + 2 : ℂ))) =
          ((m + 1 + 1 : ℂ) * (m + 1 + 2 : ℂ)) := by push_cast; ring
      rw [hcast, ← hβ_val]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hik : i = k
        · subst hik
          simpa [g] using hg_val i i
        · simpa [g, hik] using hg_val i k
      · have hcomm : (∫ U : Matrix.unitaryGroup (Fin (m + 2)) ℂ,
            (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) i 0 *
              star ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) k 0) *
              ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) k 0 *
                star ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) i 0)) ∂μ) =
            ∫ U, g i k U ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          dsimp only [g]
          ring
        rw [hcomm, hg_val i k]
        by_cases hik : i = k
        · subst hik
          simp
        · simp [hik]
  · rw [integral_col_four_point_eq_zero_of_not_pair hpair]
    have h1 : ¬ (i = j ∧ k = l) := fun h ↦ hpair (Or.inl h)
    have h2 : ¬ (i = l ∧ k = j) := fun h ↦ hpair (Or.inr h)
    simp [h1, h2]

/-- **Second Fubini–Study moment (probability normalization)**: for every matrix
`A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ`,
$\int_{\mathbb{CP}^n} \mathrm{Tr}(A |\psi\rangle\langle\psi|)\,|\psi\rangle\langle\psi|\,
\mathrm{d}\mu_{\rm FS,prob}(\psi) = \frac{1}{(n + 1)(n + 2)}(A + \mathrm{Tr}(A) I_{n+1})$. -/
theorem integral_trace_mul_smul_hermitianProjector_fubiniStudyProbMeasure (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∫ p, (A * (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ).trace •
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ∂fubiniStudyProbMeasure n =
      (((n + 1 : ℂ) * (n + 2 : ℂ))⁻¹) •
        (A + A.trace • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  let F : TauCeti.ComplexProjectiveSpace n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun p ↦ (A * (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ).trace •
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
  have hP := TauCeti.ComplexProjectiveSpace.continuous_hermitianProjector_homeomorphProjectivization
    n
  have hF_cont : Continuous F := by
    have htr : Continuous
        (fun p ↦ (A *
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_sum_fn _ fun r _ ↦ continuous_sum_fn _ fun s _ ↦
        continuous_const.mul ((continuous_apply r).comp ((continuous_apply s).comp hP))
    exact htr.smul hP
  have hF_int : Integrable F (fubiniStudyProbMeasure n) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext i j
  rw [integral_matrix_apply hF_int i j]
  let g : TauCeti.ComplexProjectiveSpace n → ℂ := fun p ↦ F p i j
  have hg : Continuous g := (continuous_apply j).comp ((continuous_apply i).comp hF_cont)
  change ∫ p, g p ∂fubiniStudyProbMeasure n = _
  rw [fubiniStudyProbMeasure_def,
    integral_map (measurable_orbitBasePoint n).aemeasurable hg.measurable.aestronglyMeasurable]
  let term : Fin (n + 1) → Fin (n + 1) → Matrix.unitaryGroup (Fin (n + 1)) ℂ → ℂ :=
    fun k l U ↦ A k l * ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 *
      star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0) *
      ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) l 0 *
        star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k 0)))
  have hexpand : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      g (U • TauCeti.ComplexProjectiveSpace.basePoint n) =
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), term k l U := by
    intro U
    simp only [g, F, term, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, hermitianProjector_orbitBasePoint_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  simp_rw [hexpand]
  have hterm_cont : ∀ k l : Fin (n + 1), Continuous (term k l) := fun k l ↦
    continuous_const.mul
      (((continuous_unitary_entry i 0).mul (continuous_unitary_entry j 0).star).mul
        ((continuous_unitary_entry l 0).mul (continuous_unitary_entry k 0).star))
  have hint_term : ∀ k l : Fin (n + 1), Integrable (term k l) (unitaryHaarProbMeasure (n + 1)) :=
    fun k l ↦ (hterm_cont k l).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_inner : ∀ k : Fin (n + 1),
      Integrable (fun U ↦ ∑ l : Fin (n + 1), term k l U) (unitaryHaarProbMeasure (n + 1)) :=
    fun k ↦ (continuous_sum_fn Finset.univ fun l _ ↦ hterm_cont k l
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_inner k]
  simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hint_term _ l, term, integral_const_mul,
    integral_col_four_point i j]
  let c : ℂ := (((n + 1 : ℂ) * (n + 2 : ℂ))⁻¹)
  have hstep : ∀ k l : Fin (n + 1),
      A k l * (c * ((if i = j ∧ l = k then (1 : ℂ) else 0) +
        (if i = k ∧ l = j then (1 : ℂ) else 0))) =
      c * (A k l * (if i = j ∧ l = k then 1 else 0)) +
        c * (A k l * (if i = k ∧ l = j then 1 else 0)) := fun k l ↦ by ring
  simp_rw [show (((n + 1 : ℂ) * (n + 2 : ℂ))⁻¹) = c from rfl, hstep, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hs1 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      A k l * (if i = j ∧ l = k then (1 : ℂ) else 0)) =
      A.trace * (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, true_and, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [hlk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · simp [hij]
  have hs2 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      A k l * (if i = k ∧ l = j then (1 : ℂ) else 0)) = A i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [hlj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hs1, hs2]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- **Second Fubini–Study moment under the scaled volume measure**: for every matrix
`A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ`,
$\int_{\mathbb{CP}^n} \mathrm{Tr}(A |\psi\rangle\langle\psi|)\,|\psi\rangle\langle\psi|\,
\mathrm{d}\mu_\psi = \frac{1}{n + 2}(A + \mathrm{Tr}(A) I_{n+1})$. -/
theorem integral_trace_mul_smul_hermitianProjector_fubiniStudyMeasure (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∫ p, (A * (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ).trace •
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n p).hermitianProjector
        ∂fubiniStudyMeasure n =
      ((n + 2 : ℂ)⁻¹) • (A + A.trace • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  rw [fubiniStudyMeasure_def, integral_smul_measure,
    integral_trace_mul_smul_hermitianProjector_fubiniStudyProbMeasure]
  ext i j
  simp only [ENNReal.toReal_natCast, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
  rw [Complex.real_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  push_cast
  field_simp [hn1, hn2]

end Moments

end MeasureTheory
