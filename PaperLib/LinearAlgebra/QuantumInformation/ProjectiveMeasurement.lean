module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Projective Measurements, Density Operators, and Born Pushforwards

This module develops finite-dimensional Hilbert-space projective measurements, density operators,
pure-state rank-one density operators, trace positivity for products of positive operators, and the
Born-rule outcome distribution (`bornFinsupp` and `IsDensityOperator.bornPMF`) together with its
functoriality under `Finsupp.mapDomain` and `PMF.map`.

## Main declarations

- `QuantumInformation.IsProjectiveMeasurement`,
  `QuantumInformation.exists_isProjectiveMeasurement`,
  `QuantumInformation.exists_not_isProjectiveMeasurement`: predicate asserting that a finitely
  supported operator-valued family $\Pi : U \to_0 (H \to_{\mathbb{C}} H)$ consists of pairwise
  orthogonal self-adjoint projections summing to the identity operator, with positive and negative
  separation witnesses on nontrivial carriers.
- `QuantumInformation.IsProjectiveMeasurement.mapDomain`: preservation of projective measurements
  under finitely supported domain pushforward `Finsupp.mapDomain`.
- `QuantumInformation.IsDensityOperator`, `QuantumInformation.exists_isDensityOperator`,
  `QuantumInformation.exists_not_isDensityOperator`, `QuantumInformation.bornFinsupp`: positive
  operators of unit algebraic trace (`LinearMap.trace ℂ H`) on a complex inner product space $H$,
  positive and negative separation witnesses on nontrivial carriers, pure-state rank-one density
  operators on finite-dimensional spaces, and the Born-rule finitely supported real outcome
  distribution.
- `QuantumInformation.IsDensityOperator.bornPMF`, `QuantumInformation.bornPMF_mapDomain`: canonical
  Mathlib `PMF` induced by the Born rule and its functoriality under classical post-processing.

## References

* Selman Ipek, Cihan Okay, *The degenerate vertices of the $2$-qubit $\Lambda$-polytope and
  their update rules*, arXiv:2312.10734 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ProjectiveMeasurements

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

private lemma isStarProjection_sum {ι R : Type*} [NonUnitalNonAssocSemiring R] [StarRing R]
    (s : Finset ι) {p : ι → R} (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : (s : Set ι).Pairwise fun i j ↦ p i * p j = 0) :
    IsStarProjection (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hpa : IsStarProjection (p a) := hp a (Finset.mem_insert_self a s)
    have hps : IsStarProjection (∑ i ∈ s, p i) :=
      ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
        (horth.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
    refine hpa.add hps ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    exact horth (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
      (fun hab ↦ ha (hab ▸ hb))

private lemma finsupp_mapDomain_apply_sum_filter {U V M : Type*} [AddCommMonoid M] [DecidableEq V]
    (f : U → V) (P : U →₀ M) (v : V) :
    Finsupp.mapDomain f P v = ∑ u ∈ P.support with f u = v, P u := by
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_filter, eq_comm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Let $H$ be a finite-dimensional complex inner product space and $U$ be an outcome type. A
finitely supported operator family $\Pi : U \to_0 (H \to_{\mathbb{C}} H)$ is a projective
measurement if every value $\Pi(u)$ is a self-adjoint idempotent ($*$-projection), distinct outcomes
satisfy $\Pi(u)\,\Pi(v) = 0$, and $\sum_{u \in \mathrm{supp}(\Pi)} \Pi(u) = 1$. -/
def IsProjectiveMeasurement {U : Type*} (P : U →₀ (H →ₗ[ℂ] H)) : Prop :=
  (∀ u, IsStarProjection (P u)) ∧
    (∀ ⦃u v⦄, u ≠ v → P u * P v = 0) ∧
    P.sum (fun _ T ↦ T) = 1

/-- Unfolding characterization of `IsProjectiveMeasurement` in terms of self-adjoint idempotence,
distinct-outcome orthogonality, and support completeness. -/
@[simp, grind =]
lemma isProjectiveMeasurement_iff {U : Type*} (P : U →₀ (H →ₗ[ℂ] H)) :
    IsProjectiveMeasurement P ↔
      (∀ u, IsStarProjection (P u)) ∧
        (∀ ⦃u v⦄, u ≠ v → P u * P v = 0) ∧
        P.sum (fun _ T ↦ T) = 1 :=
  Iff.rfl

/-- Every operator in a projective measurement is a self-adjoint projection. -/
lemma IsProjectiveMeasurement.isStarProjection {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) (u : U) :
    IsStarProjection (P u) :=
  hP.1 u

/-- Every operator in a projective measurement is positive (`LinearMap.IsPositive`). -/
lemma IsProjectiveMeasurement.isPositive {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) (u : U) :
    (P u).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP.1 u)).isPositive

/-- Every operator in a projective measurement is symmetric (`LinearMap.IsSymmetric`). -/
lemma IsProjectiveMeasurement.isSymmetric {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) (u : U) :
    (P u).IsSymmetric :=
  (hP.isPositive u).isSymmetric

/-- For every outcome $u$ of a projective measurement $\Pi$ and vector $x \in H$, one has
$\langle x, \Pi(u) x \rangle_{\mathbb{C}} = \langle \Pi(u) x, \Pi(u) x \rangle_{\mathbb{C}}$. -/
lemma IsProjectiveMeasurement.inner_apply_self {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) (u : U) (x : H) :
    ⟪x, P u x⟫_ℂ = ⟪P u x, P u x⟫_ℂ := by
  calc
    ⟪x, P u x⟫_ℂ = ⟪x, (P u * P u) x⟫_ℂ := by
      rw [(hP.isStarProjection u).isIdempotentElem.eq]
    _ = ⟪P u x, P u x⟫_ℂ := ((hP.isSymmetric u) x (P u x)).symm

/-- For every outcome $u$ of a projective measurement $\Pi$ and vector $x \in H$, one has
$\langle x, \Pi(u) x \rangle_{\mathbb{C}} = (\|\Pi(u) x\| : \mathbb{C})^2$. -/
lemma IsProjectiveMeasurement.inner_apply_eq_norm_sq {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) (u : U) (x : H) :
    ⟪x, P u x⟫_ℂ = (‖P u x‖ : ℂ) ^ 2 := by
  rw [hP.inner_apply_self, inner_self_eq_norm_sq_to_K]
  rfl

/-- Distinct outcomes of a projective measurement have orthogonal projectors. -/
lemma IsProjectiveMeasurement.mul_eq_zero_of_ne {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) {u v : U} (huv : u ≠ v) :
    P u * P v = 0 :=
  hP.2.1 huv

/-- The projectors of a projective measurement sum over its support to $1$. -/
lemma IsProjectiveMeasurement.sum_eq_one {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) :
    P.sum (fun _ T ↦ T) = 1 :=
  hP.2.2

/-- For any finite superset $s \supseteq \mathrm{supp}(\Pi)$ of a projective measurement $\Pi$, the
sum $\sum_{u \in s} \Pi(u)$ equals $1$. -/
lemma IsProjectiveMeasurement.sum_finset_eq_one {U : Type*} {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) {s : Finset U} (hs : P.support ⊆ s) :
    ∑ u ∈ s, P u = 1 := by
  rw [← Finsupp.sum_of_support_subset P hs (fun _ T ↦ T) (fun _ _ ↦ rfl)]
  exact hP.sum_eq_one

/-- On a finite outcome type $U$, the projectors of a projective measurement sum over all $u \in U$
to $1$. -/
lemma IsProjectiveMeasurement.sum_univ_eq_one {U : Type*} [Fintype U] {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) :
    ∑ u : U, P u = 1 :=
  hP.sum_finset_eq_one (Finset.subset_univ _)

/-- Pushing forward a projective measurement $\Pi : U \to_0 (H \to_{\mathbb{C}} H)$ along any map
$f : U \to V$ via `Finsupp.mapDomain` yields a projective measurement on $V$. -/
theorem IsProjectiveMeasurement.mapDomain {U V : Type*} (f : U → V)
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    IsProjectiveMeasurement (Finsupp.mapDomain f P) := by
  classical
  refine ⟨fun v ↦ ?_, fun v₁ v₂ hv ↦ ?_, ?_⟩
  · rw [finsupp_mapDomain_apply_sum_filter]
    exact isStarProjection_sum _ (fun u _ ↦ hP.isStarProjection u)
      (fun u₁ _ u₂ _ hu ↦ hP.mul_eq_zero_of_ne hu)
  · rw [finsupp_mapDomain_apply_sum_filter, finsupp_mapDomain_apply_sum_filter, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u₁ hu₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun u₂ hu₂ ↦ hP.mul_eq_zero_of_ne ?_
    rintro rfl
    exact hv ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact hP.sum_eq_one

/-- For any outcome $u_0 \in U$, the point-mass operator family `Finsupp.single u₀ 1` is a
projective measurement on $H$. -/
lemma isProjectiveMeasurement_single_one {U : Type*} (u₀ : U) :
    IsProjectiveMeasurement (Finsupp.single u₀ (1 : H →ₗ[ℂ] H)) := by
  refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_, by simp⟩
  · by_cases hu : u = u₀
    · subst hu; simp
    · rw [Finsupp.single_eq_of_ne hu]; simp
  · by_cases hu : u = u₀
    · subst hu
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv.symm, mul_zero]
    · rw [Finsupp.single_eq_of_ne hu, zero_mul]

/-- On a nontrivial finite-dimensional complex inner product space $H$, the zero finitely supported
family is not a projective measurement. -/
lemma not_isProjectiveMeasurement_zero [Nontrivial H] (U : Type*) :
    ¬ IsProjectiveMeasurement (0 : U →₀ (H →ₗ[ℂ] H)) := by
  intro h
  exact zero_ne_one h.sum_eq_one

end QuantumInformation

end ProjectiveMeasurements

section ProjectiveMeasurementWitnesses

open scoped InnerProductSpace

namespace QuantumInformation

/-- Non-vacuity witness: on the nontrivial $2$-dimensional Hilbert space $\mathbb{C}^2$ and outcome
type `Bool`, there exists a projective measurement. -/
theorem exists_isProjectiveMeasurement :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H) (U : Type) (_ : Nontrivial U)
      (P : U →₀ (H →ₗ[ℂ] H)), IsProjectiveMeasurement P :=
  ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    Bool, inferInstance, Finsupp.single true 1, isProjectiveMeasurement_single_one true⟩

/-- Non-tautology witness: on the nontrivial $2$-dimensional Hilbert space $\mathbb{C}^2$ and
outcome type `Bool`, there exists a finitely supported operator family that is not a projective
measurement. -/
theorem exists_not_isProjectiveMeasurement :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H) (U : Type) (_ : Nontrivial U)
      (P : U →₀ (H →ₗ[ℂ] H)), ¬ IsProjectiveMeasurement P :=
  ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    Bool, inferInstance, 0, not_isProjectiveMeasurement_zero Bool⟩

end QuantumInformation

end ProjectiveMeasurementWitnesses

section DensityOperatorDefs

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On a complex inner product space $H$, a linear operator $\rho : H \to_{\mathbb{C}} H$ is a
density operator if $\rho$ is positive (`LinearMap.IsPositive`) and has unit algebraic trace
`LinearMap.trace ℂ H ρ = 1` (which coincides with the Hilbert-space trace when $H$ is
finite-dimensional and is totalized to `0` otherwise). -/
def IsDensityOperator (ρ : H →ₗ[ℂ] H) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ H ρ = 1

/-- Unfolding characterization of `IsDensityOperator`: $\rho$ is positive and has unit algebraic
trace `LinearMap.trace ℂ H ρ = 1`. -/
@[simp, grind =]
lemma isDensityOperator_iff (ρ : H →ₗ[ℂ] H) :
    IsDensityOperator ρ ↔ ρ.IsPositive ∧ LinearMap.trace ℂ H ρ = 1 :=
  Iff.rfl

/-- Every density operator is positive (`LinearMap.IsPositive`). -/
lemma IsDensityOperator.isPositive {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ρ.IsPositive :=
  hρ.1

/-- Every density operator has unit algebraic trace `LinearMap.trace ℂ H ρ = 1`. -/
lemma IsDensityOperator.trace_eq_one {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    LinearMap.trace ℂ H ρ = 1 :=
  hρ.2

/-- Every density operator is nonzero. -/
lemma IsDensityOperator.ne_zero {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ρ ≠ 0 := by
  rintro rfl
  have h0 : (0 : ℂ) = 1 := by simpa using hρ.trace_eq_one
  exact zero_ne_one h0

/-- The zero operator on a complex inner product space $H$ is never a density operator. -/
lemma not_isDensityOperator_zero : ¬ IsDensityOperator (0 : H →ₗ[ℂ] H) :=
  fun h ↦ h.ne_zero rfl

/-- Real-valued algebraic-trace linear functional $T \mapsto \mathrm{Re}\,\mathrm{Tr}(\rho T)$
associated with an operator $\rho : H \to_{\mathbb{C}} H$ on a complex inner product space $H$
(coinciding with the Hilbert-space trace when $H$ is finite-dimensional, and totalized to `0`
otherwise). -/
noncomputable def bornTraceLinear (ρ : H →ₗ[ℂ] H) : (H →ₗ[ℂ] H) →ₗ[ℝ] ℝ where
  toFun T := (LinearMap.trace ℂ H (ρ * T)).re
  map_add' T₁ T₂ := by simp [mul_add]
  map_smul' c T := by
    rw [← Complex.coe_smul, mul_smul_comm, map_smul, smul_eq_mul, Complex.mul_re]
    simp

/-- Pointwise evaluation of `bornTraceLinear` as $\mathrm{Re}\,\mathrm{Tr}(\rho T)$ using the
algebraic trace `LinearMap.trace ℂ H`. -/
@[simp, grind =]
lemma bornTraceLinear_apply (ρ T : H →ₗ[ℂ] H) :
    bornTraceLinear ρ T = (LinearMap.trace ℂ H (ρ * T)).re :=
  rfl

/-- Born-rule pushforward $\rho_*\Pi : U \to_0 \mathbb{R}$ on a complex inner product space $H$,
sending a finitely supported operator family $\Pi : U \to_0 (H \to_{\mathbb{C}} H)$ to the finitely
supported real function $u \mapsto \mathrm{Re}\,\mathrm{Tr}(\rho\,\Pi(u))$ via the algebraic trace
`LinearMap.trace ℂ H`. -/
noncomputable def bornFinsupp {U : Type*} (ρ : H →ₗ[ℂ] H)
    (P : U →₀ (H →ₗ[ℂ] H)) : U →₀ ℝ :=
  P.mapRange (bornTraceLinear ρ) (map_zero _)

/-- Unfolding identity expressing `bornFinsupp` as `Finsupp.mapRange` along `bornTraceLinear`. -/
lemma bornFinsupp_def {U : Type*} (ρ : H →ₗ[ℂ] H) (P : U →₀ (H →ₗ[ℂ] H)) :
    bornFinsupp ρ P = P.mapRange (bornTraceLinear ρ) (map_zero _) :=
  rfl

/-- Pointwise Born-rule formula $(\rho_*\Pi)(u) = \mathrm{Re}\,\mathrm{Tr}(\rho\,\Pi(u))$ via the
algebraic trace `LinearMap.trace ℂ H`. -/
@[simp, grind =]
lemma bornFinsupp_apply {U : Type*} (ρ : H →ₗ[ℂ] H) (P : U →₀ (H →ₗ[ℂ] H)) (u : U) :
    bornFinsupp ρ P u = (LinearMap.trace ℂ H (ρ * P u)).re := by
  rw [bornFinsupp_def, Finsupp.mapRange_apply, bornTraceLinear_apply]

/-- Naturality of the Born-rule map under `Finsupp.mapDomain`: for any $f : U \to V$, pushing
forward $\Pi$ along $f$ and then applying $\rho_*$ equals pushing forward $\rho_*\Pi$ along $f$. -/
theorem bornFinsupp_mapDomain {U V : Type*} (f : U → V) (ρ : H →ₗ[ℂ] H)
    (P : U →₀ (H →ₗ[ℂ] H)) :
    bornFinsupp ρ (Finsupp.mapDomain f P) = Finsupp.mapDomain f (bornFinsupp ρ P) := by
  rw [bornFinsupp_def, bornFinsupp_def]
  exact (Finsupp.mapDomain_mapRange f P (bornTraceLinear ρ) (map_zero _) (map_add _)).symm

end QuantumInformation

end DensityOperatorDefs

section DensityOperatorsFiniteDimensional

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The trace of a linear operator composed with the rank-one operator $|u\rangle\langle u|$ equals
$\langle u, A u \rangle_{\mathbb{C}}$. -/
lemma trace_mul_rankOne_self (A : H →ₗ[ℂ] H) (u : H) :
    LinearMap.trace ℂ H (A * (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)) = ⟪u, A u⟫_ℂ := by
  simpa using InnerProductSpace.trace_mul_rankOne A.toContinuousLinearMap u u

/-- The trace of a rank-one self-outer-product $|u\rangle\langle u|$ equals
$(\|u\| : \mathbb{C})^2$. -/
lemma trace_rankOne_self_eq_norm_sq (u : H) :
    LinearMap.trace ℂ H (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) = (‖u‖ : ℂ) ^ 2 := by
  rw [InnerProductSpace.trace_rankOne u u, inner_self_eq_norm_sq_to_K]
  rfl

/-- If $A$ and $B$ are positive linear operators on a finite-dimensional complex inner product space
$H$, then $\mathrm{Tr}(A B) \ge 0$ in the complex real-line order. -/
theorem trace_mul_nonneg_of_isPositive {A B : H →ₗ[ℂ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    0 ≤ LinearMap.trace ℂ H (A * B) := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (B.isPositive_toContinuousLinearMap_iff.mpr hB)
  have hB' : B = ∑ i : Fin m, (InnerProductSpace.rankOne ℂ (u i) (u i) : H →ₗ[ℂ] H) := by
    simpa using congr_arg ContinuousLinearMap.toLinearMap hu
  rw [hB', Finset.mul_sum, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [trace_mul_rankOne_self]
  exact hA.inner_nonneg_right (u i)

/-- Real-part nonnegativity $\mathrm{Re}\,\mathrm{Tr}(A B) \ge 0$ for positive linear operators
$A, B$ on a finite-dimensional complex inner product space $H$. -/
lemma re_trace_mul_nonneg_of_isPositive {A B : H →ₗ[ℂ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    0 ≤ (LinearMap.trace ℂ H (A * B)).re :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg_of_isPositive hA hB)).1

/-- Vanishing imaginary part $\mathrm{Im}\,\mathrm{Tr}(A B) = 0$ for positive linear operators
$A, B$ on a finite-dimensional complex inner product space $H$. -/
lemma im_trace_mul_eq_zero_of_isPositive {A B : H →ₗ[ℂ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    (LinearMap.trace ℂ H (A * B)).im = 0 :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg_of_isPositive hA hB)).2.symm

/-- For any unit vector $\psi \in H$ ($\|\psi\| = 1$), the pure-state rank-one projection
$|\psi\rangle\langle\psi|$ (`InnerProductSpace.rankOne`) is a density operator. -/
theorem isDensityOperator_rankOne {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsDensityOperator (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) := by
  rw [isDensityOperator_iff]
  refine ⟨(ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self ψ), ?_⟩
  rw [trace_rankOne_self_eq_norm_sq, hψ]
  simp

/-- Complex Born-rule identity: when $\rho$ and $\Pi(u)$ are positive (in particular when $\rho$ is
a density operator and $\Pi$ is a projective measurement), $((\rho_*\Pi)(u) : \mathbb{C}) =
\mathrm{Tr}(\rho\,\Pi(u))$. -/
theorem coe_bornFinsupp_apply_of_isPositive {U : Type*} {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive)
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : ∀ u, (P u).IsPositive) (u : U) :
    (bornFinsupp ρ P u : ℂ) = LinearMap.trace ℂ H (ρ * P u) := by
  rw [bornFinsupp_apply, ← Complex.re_add_im (LinearMap.trace ℂ H (ρ * P u)),
    im_trace_mul_eq_zero_of_isPositive hρ (hP u)]
  simp

/-- Every outcome weight assigned by `bornFinsupp` to a density operator $\rho$ and a projective
measurement $\Pi$ is nonnegative. -/
theorem IsDensityOperator.bornFinsupp_nonneg {U : Type*} {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) (u : U) :
    0 ≤ bornFinsupp ρ P u := by
  rw [bornFinsupp_apply]
  exact re_trace_mul_nonneg_of_isPositive hρ.isPositive (hP.isPositive u)

/-- For a density operator $\rho$ and a projective measurement $\Pi$, the finitely supported total
mass `(bornFinsupp ρ P).sum (fun _ r ↦ r)` equals $1$. -/
theorem IsDensityOperator.bornFinsupp_sum_eq_one {U : Type*} {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    (bornFinsupp ρ P).sum (fun _ r ↦ r) = 1 := by
  rw [bornFinsupp_def, Finsupp.sum_mapRange_index (fun _ ↦ rfl),
    ← map_finsuppSum (bornTraceLinear ρ), bornTraceLinear_apply, hP.sum_eq_one, mul_one,
    hρ.trace_eq_one, Complex.one_re]

/-- For a density operator $\rho$ and a projective measurement $\Pi$, the sum of `bornFinsupp ρ P`
over its support equals $1$. -/
theorem IsDensityOperator.sum_support_bornFinsupp_eq_one {U : Type*} {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    ∑ u ∈ (bornFinsupp ρ P).support, bornFinsupp ρ P u = 1 := by
  simpa [Finsupp.sum] using hρ.bornFinsupp_sum_eq_one hP

/-- Discrete probability mass function (`PMF U`) induced via the Born rule by a density operator
$\rho$ and a projective measurement $\Pi : U \to_0 (H \to_{\mathbb{C}} H)$. -/
noncomputable def IsDensityOperator.bornPMF {U : Type*} {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    PMF U :=
  PMF.ofFinset (fun u ↦ ENNReal.ofReal (bornFinsupp ρ P u)) (bornFinsupp ρ P).support
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hρ.bornFinsupp_nonneg hP u),
        hρ.sum_support_bornFinsupp_eq_one hP]
      simp)
    (fun u hu ↦ by simp [Finsupp.notMem_support_iff.mp hu])

/-- Unfolding identity expressing `IsDensityOperator.bornPMF` via `PMF.ofFinset` over the support
of `bornFinsupp ρ P`. -/
lemma bornPMF_def {U : Type*} {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    hρ.bornPMF hP = PMF.ofFinset (fun u ↦ ENNReal.ofReal (bornFinsupp ρ P u))
      (bornFinsupp ρ P).support
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hρ.bornFinsupp_nonneg hP u),
          hρ.sum_support_bornFinsupp_eq_one hP]
        simp)
      (fun u hu ↦ by simp [Finsupp.notMem_support_iff.mp hu]) :=
  rfl

/-- Pointwise extended-nonnegative-real probability evaluation of `IsDensityOperator.bornPMF`. -/
@[simp, grind =]
lemma bornPMF_apply {U : Type*} {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) (u : U) :
    hρ.bornPMF hP u = ENNReal.ofReal (bornFinsupp ρ P u) :=
  rfl

/-- Pointwise real probability evaluation of `IsDensityOperator.bornPMF` as `bornFinsupp ρ P u`. -/
@[grind =]
lemma toReal_bornPMF_apply {U : Type*} {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) (u : U) :
    (hρ.bornPMF hP u).toReal = bornFinsupp ρ P u := by
  rw [bornPMF_apply, ENNReal.toReal_ofReal (hρ.bornFinsupp_nonneg hP u)]

/-- Functoriality of the Born-rule `PMF` under classical post-processing: pushing forward a
projective measurement along $f : U \to V$ via `Finsupp.mapDomain` agrees with `PMF.map f`. -/
theorem bornPMF_mapDomain {U V : Type*} (f : U → V) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    hρ.bornPMF (hP.mapDomain f) = (hρ.bornPMF hP).map f := by
  classical
  ext v
  rw [bornPMF_apply, bornFinsupp_mapDomain, finsupp_mapDomain_apply_sum_filter, PMF.map_apply]
  have htsum :
      (∑' u, if v = f u then hρ.bornPMF hP u else 0) =
        ∑ u ∈ (bornFinsupp ρ P).support, if v = f u then hρ.bornPMF hP u else 0 :=
    tsum_eq_sum fun u hu ↦ by
      split_ifs
      · rw [bornPMF_apply, Finsupp.notMem_support_iff.mp hu, ENNReal.ofReal_zero]
      · rfl
  rw [htsum, ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hρ.bornFinsupp_nonneg hP u),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huv : f u = v
  · simp [huv]
  · have hvu : v ≠ f u := Ne.symm huv
    simp [huv, hvu]

end QuantumInformation

end DensityOperatorsFiniteDimensional

section DensityOperatorWitnesses

open scoped InnerProductSpace

namespace QuantumInformation

/-- Non-vacuity witness: on the nontrivial $2$-dimensional Hilbert space $\mathbb{C}^2$, there
exists a density operator. -/
theorem exists_isDensityOperator :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H) (ρ : H →ₗ[ℂ] H), IsDensityOperator ρ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    (InnerProductSpace.rankOne ℂ e₀ e₀ :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
    isDensityOperator_rankOne ?_⟩
  simp [e₀]

/-- Non-tautology witness: on the nontrivial $2$-dimensional Hilbert space $\mathbb{C}^2$, there
exists a linear operator that is not a density operator. -/
theorem exists_not_isDensityOperator :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H) (ρ : H →ₗ[ℂ] H), ¬ IsDensityOperator ρ :=
  ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    0, not_isDensityOperator_zero⟩

end QuantumInformation

end DensityOperatorWitnesses
