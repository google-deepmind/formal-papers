module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multi-Qubit QAOA Circuits, Diagonal Phase and Mixer Flows, and Born Probabilities

This module develops the Born-rule probability bridge, multi-qubit binary projector and general
Ising Hamiltonian calculus, spectral Rayleigh–Ritz bounds for diagonal Hamiltonians, the
transverse-field QAOA mixer Hamiltonian and its Robertson–Schrödinger uncertainty relation with
linear-$Z$ observables, and the unitary one-parameter flows and general depth-$p$ circuit calculus
of the Quantum Approximate Optimization Algorithm (QAOA) on `QubitSpace n`.

## Main declarations

- `QuantumInformation.bornProb`, `QuantumInformation.isProbDist_bornProb_iff`,
  `QuantumInformation.sqrtState`, `QuantumInformation.bornProb_sqrtState`,
  `QuantumInformation.isNormalizedState_sqrtState_of_isProbDist`:
  Born-rule probabilities on `EuclideanSpace ℂ ι`, equivalence with `ProbabilityTheory.IsProbDist`,
  and canonical square-root state realization.
- `QuantumInformation.sum_diagBasisOp`, `QuantumInformation.binaryProjectorOp`,
  `QuantumInformation.generalIsingHamiltonianOp`,
  `QuantumInformation.expectationValue_diagBasisOp_eq_sum`,
  `QuantumInformation.le_expectationValue_diagBasisOp`,
  `QuantumInformation.exists_ground_ket_diagBasisOp`:
  diagonal sum calculus, binary projectors, general Ising Hamiltonians, and Rayleigh–Ritz bounds.
- `QuantumInformation.qaoaMixerHamiltonian`,
  `QuantumInformation.commutatorOp_linearZ_qaoaMixerHamiltonian`,
  `QuantumInformation.robertson_schrodinger_linearZ_qaoaMixerHamiltonian`,
  `QuantumInformation.heisenberg_stdDev_linearZ_qaoaMixerHamiltonian`:
  transverse-field mixer Hamiltonian, linear-$Z$ commutator, and Pauli uncertainty bounds.
- `QuantumInformation.diagPhaseUnitary`, `QuantumInformation.diagPhaseLinearIsometryEquiv`,
  `QuantumInformation.hasDerivAt_diagPhaseUnitary`, `QuantumInformation.pauliXRotOp`,
  `QuantumInformation.pauliXRotLinearIsometryEquiv`, `QuantumInformation.hasDerivAt_pauliXRotOp`,
  `QuantumInformation.qaoaMixerUnitary`, `QuantumInformation.qaoaMixerLinearIsometryEquiv`,
  `QuantumInformation.hasDerivAt_qaoaMixerUnitary`:
  diagonal phase, single-qubit Pauli-$X$ rotation, and multi-qubit mixer unitary flows with exact
  generator derivatives at $t = 0$.
- `QuantumInformation.qaoaLayer`, `QuantumInformation.qaoaUnitary`, `QuantumInformation.qaoaState`,
  `QuantumInformation.qaoaEnergy`, `QuantumInformation.le_qaoaEnergy`,
  `QuantumInformation.exists_ground_ket_le_qaoaEnergy`:
  general depth-$p$ QAOA circuits, state preparation, energy expectation, and Rayleigh–Ritz bounds.

## References

* Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang, *Fault-Tolerant Quantum Error Correction for
  Constant-Excitation Stabilizer Codes under Coherent Noise*, arXiv:2507.10395 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section BornRule

variable {ι : Type*}

/-- The computational-basis Born-rule probability $p_\psi(i) = |\psi(i)|^2$ for
$\psi \in \ell^2(\iota, \mathbb{C})$ at outcome $i \in \iota$. -/
noncomputable def bornProb (ψ : EuclideanSpace ℂ ι) (i : ι) : ℝ := ‖ψ.ofLp i‖ ^ 2

/-- Unfolding formula for `bornProb`. -/
lemma bornProb_def (ψ : EuclideanSpace ℂ ι) : bornProb ψ = fun i ↦ ‖ψ.ofLp i‖ ^ 2 := rfl

/-- Pointwise evaluation of `bornProb`. -/
@[simp, grind =] lemma bornProb_apply (ψ : EuclideanSpace ℂ ι) (i : ι) :
    bornProb ψ i = ‖ψ.ofLp i‖ ^ 2 := rfl

/-- Every Born probability $p_\psi(i) = |\psi(i)|^2$ is nonnegative. -/
lemma bornProb_nonneg (ψ : EuclideanSpace ℂ ι) (i : ι) : 0 ≤ bornProb ψ i := sq_nonneg _

/-- The Born distribution of a computational basis ket $|x\rangle$ is the Dirac indicator at $x$. -/
lemma bornProb_ket {n : ℕ} (x y : Fin n → Bool) :
    bornProb (ket x) y = if y = x then 1 else 0 := by
  rw [bornProb_apply, ket_apply]; split_ifs <;> simp

/-- On a finite index type $\iota$, the sum of the Born probabilities equals $\|\psi\|^2$. -/
lemma sum_bornProb_eq_norm_sq [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ∑ i, bornProb ψ i = ‖ψ‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp

/-- On a finite index type $\iota$, `bornProb ψ` is a probability distribution if and only if
$\psi$ is a normalized quantum state ($\|\psi\| = 1$). -/
theorem isProbDist_bornProb_iff [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ProbabilityTheory.IsProbDist (bornProb ψ) ↔ IsNormalizedState ψ := by
  rw [ProbabilityTheory.isProbDist_iff, isNormalizedState_iff, sum_bornProb_eq_norm_sq]
  refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun hnorm ↦ ⟨bornProb_nonneg ψ, by rw [hnorm, one_pow]⟩⟩
  exact (sq_eq_sq₀ (norm_nonneg ψ) zero_le_one).mp (by simpa using hsum)

/-- Every normalized state vector on a finite index type induces a probability distribution. -/
lemma IsNormalizedState.isProbDist_bornProb [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : IsNormalizedState ψ) : ProbabilityTheory.IsProbDist (bornProb ψ) :=
  (isProbDist_bornProb_iff ψ).mpr hψ

/-- The Born probabilities of a normalized state sum to $1$. -/
lemma IsNormalizedState.sum_bornProb_eq_one [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : IsNormalizedState ψ) : ∑ i, bornProb ψ i = 1 := hψ.isProbDist_bornProb.sum_eq_one

/-- Every Born probability of a normalized state is at most $1$. -/
lemma IsNormalizedState.bornProb_le_one [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : IsNormalizedState ψ) (i : ι) : bornProb ψ i ≤ 1 := hψ.isProbDist_bornProb.le_one i

/-- The canonical nonnegative real-amplitude state $\psi_p(i) = \sqrt{p(i)}$ associated with a
real weight function $p : \iota \to \mathbb{R}$. -/
noncomputable def sqrtState (p : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i ↦ (Real.sqrt (p i) : ℂ))

/-- Unfolding formula for `sqrtState`. -/
lemma sqrtState_def (p : ι → ℝ) :
    sqrtState p = WithLp.toLp 2 (fun i ↦ (Real.sqrt (p i) : ℂ)) := rfl

/-- Coordinate evaluation of `sqrtState p`. -/
@[simp, grind =] lemma sqrtState_apply (p : ι → ℝ) (i : ι) :
    (sqrtState p).ofLp i = (Real.sqrt (p i) : ℂ) := rfl

/-- For any pointwise nonnegative $p : \iota \to \mathbb{R}$, `bornProb (sqrtState p) = p`. -/
lemma bornProb_sqrtState {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : bornProb (sqrtState p) = p := by
  funext i
  rw [bornProb_apply, sqrtState_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp i)]

/-- Every finite probability distribution $p : \iota \to \mathbb{R}$ is realized by the normalized
quantum state `sqrtState p`. -/
theorem isNormalizedState_sqrtState_of_isProbDist [Fintype ι] {p : ι → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) : IsNormalizedState (sqrtState p) := by
  rw [← isProbDist_bornProb_iff, bornProb_sqrtState hp.nonneg]; exact hp

/-- Every finite probability distribution is the Born distribution of a normalized state. -/
theorem exists_isNormalizedState_bornProb_eq [Fintype ι] {p : ι → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ∃ ψ : EuclideanSpace ℂ ι, IsNormalizedState ψ ∧ bornProb ψ = p :=
  ⟨sqrtState p, isNormalizedState_sqrtState_of_isProbDist hp, bornProb_sqrtState hp.nonneg⟩

end BornRule

section BinaryProjectorAndIsing

variable {n : ℕ}

private lemma isSymmetric_sum {H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (T : ι → H →ₗ[ℂ] H) (hT : ∀ i ∈ s, (T i).IsSymmetric) :
    (∑ i ∈ s, T i).IsSymmetric := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact LinearMap.IsSymmetric.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

/-- Finite sums of diagonal computational-basis operators correspond to pointwise sums of their
real pseudo-Boolean potentials. -/
lemma sum_diagBasisOp {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℝ) :
    (∑ i ∈ s, diagBasisOp (f i)) = diagBasisOp (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : Fin n → Bool ↦ (0 : ℝ)) = 0 from rfl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← diagBasisOp_add]; congr 1; ext x; simp [Finset.sum_insert ha]

/-- The multi-qubit binary indicator projector $\Pi_{1,i} = \frac{1}{2}(\mathrm{id} - Z_i)$ on
`QubitSpace n`. -/
noncomputable def binaryProjectorOp (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((1 / 2 : ℝ) : ℂ) • (LinearMap.id - pauliZOp i)

/-- Definitional expansion of `binaryProjectorOp i`. -/
lemma binaryProjectorOp_def (i : Fin n) :
    binaryProjectorOp i = ((1 / 2 : ℝ) : ℂ) • (LinearMap.id - pauliZOp i) := rfl

/-- Coordinate evaluation of `binaryProjectorOp i`. -/
@[simp, grind =] lemma binaryProjectorOp_apply (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (binaryProjectorOp i ψ).ofLp x = if x i then ψ.ofLp x else 0 := by
  rw [binaryProjectorOp_def]; cases hx : x i <;> simp [hx]; ring

/-- Representation of `binaryProjectorOp i` as a diagonal indicator operator. -/
lemma binaryProjectorOp_eq_diagBasisOp (i : Fin n) :
    binaryProjectorOp i = diagBasisOp (fun x ↦ if x i then 1 else 0) := by
  ext ψ x; by_cases hx : x i <;> simp [hx]

/-- Every multi-qubit binary projector `binaryProjectorOp i` is symmetric (Hermitian). -/
lemma isSymmetric_binaryProjectorOp (i : Fin n) : (binaryProjectorOp i).IsSymmetric := by
  rw [binaryProjectorOp_eq_diagBasisOp]; exact isSymmetric_diagBasisOp _

/-- Every multi-qubit binary projector `binaryProjectorOp i` is idempotent. -/
@[simp] lemma binaryProjectorOp_comp_self (i : Fin n) :
    binaryProjectorOp i ∘ₗ binaryProjectorOp i = binaryProjectorOp i := by
  ext ψ x; by_cases hx : x i <;> simp [hx]

/-- Action of `binaryProjectorOp i` on a computational basis ket $|x\rangle$. -/
lemma binaryProjectorOp_ket (i : Fin n) (x : Fin n → Bool) :
    binaryProjectorOp i (ket x) = if x i then ket x else 0 := by
  rw [binaryProjectorOp_eq_diagBasisOp, diagBasisOp_ket]; cases x i <;> simp

/-- The general $n$-qubit Ising Hamiltonian
$H(J, h, c) = \sum_{i,j} J_{ij} Z_i Z_j + \sum_i h_i Z_i + c\,\mathrm{id}$. -/
def generalIsingHamiltonianOp (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (c : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (∑ i, ∑ j, (J i j : ℂ) • ((pauliZOp i).comp (pauliZOp j))) +
    (∑ i, (h i : ℂ) • pauliZOp i) + (c : ℂ) • LinearMap.id

/-- Definitional expansion of `generalIsingHamiltonianOp J h c`. -/
lemma generalIsingHamiltonianOp_def (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (c : ℝ) :
    generalIsingHamiltonianOp J h c =
      (∑ i, ∑ j, (J i j : ℂ) • ((pauliZOp i).comp (pauliZOp j))) +
        (∑ i, (h i : ℂ) • pauliZOp i) + (c : ℂ) • LinearMap.id := rfl

/-- Every general Ising Hamiltonian is diagonal in the computational basis with classical Ising
eigenvalues $\sum_{i,j} J_{ij} s(x_i) s(x_j) + \sum_i h_i s(x_i) + c$. -/
lemma generalIsingHamiltonianOp_eq_diagBasisOp (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (c : ℝ) :
    generalIsingHamiltonianOp J h c =
      diagBasisOp (fun x ↦
        (∑ i, ∑ j, J i j * (bitSpin (x i) * bitSpin (x j))) +
          (∑ i, h i * bitSpin (x i)) + c) := by
  rw [generalIsingHamiltonianOp_def]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n, (J i j : ℂ) • ((pauliZOp i).comp (pauliZOp j))) =
        diagBasisOp (fun x ↦ ∑ i, ∑ j, J i j * (bitSpin (x i) * bitSpin (x j))) := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, (J i j : ℂ) • ((pauliZOp i).comp (pauliZOp j))) =
          diagBasisOp (fun x ↦ ∑ j, J i j * (bitSpin (x i) * bitSpin (x j))) := fun i ↦ by
      rw [← sum_diagBasisOp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pauliZOp_eq_diagBasisOp, pauliZOp_eq_diagBasisOp, diagBasisOp_comp, ← diagBasisOp_smul]
      rfl
    simp_rw [hinner]; exact sum_diagBasisOp Finset.univ _
  have hlin : (∑ i : Fin n, (h i : ℂ) • pauliZOp i) =
      diagBasisOp (fun x ↦ ∑ i, h i * bitSpin (x i)) := by
    rw [← sum_diagBasisOp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pauliZOp_eq_diagBasisOp, ← diagBasisOp_smul]; rfl
  have hconst : (c : ℂ) • (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n) =
      diagBasisOp (fun _ ↦ c) := by rw [← diagBasisOp_one, ← diagBasisOp_smul]; ext ψ x; simp
  rw [hquad, hlin, hconst, ← diagBasisOp_add, ← diagBasisOp_add]; rfl

/-- Every general Ising Hamiltonian is symmetric (Hermitian). -/
lemma isSymmetric_generalIsingHamiltonianOp (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (c : ℝ) : (generalIsingHamiltonianOp J h c).IsSymmetric := by
  rw [generalIsingHamiltonianOp_eq_diagBasisOp]; exact isSymmetric_diagBasisOp _

/-- Any two general Ising Hamiltonians commute. -/
@[simp] lemma commutatorOp_generalIsingHamiltonianOp (J₁ J₂ : Matrix (Fin n) (Fin n) ℝ)
    (h₁ h₂ : Fin n → ℝ) (c₁ c₂ : ℝ) :
    commutatorOp (generalIsingHamiltonianOp J₁ h₁ c₁)
      (generalIsingHamiltonianOp J₂ h₂ c₂) = 0 := by
  rw [generalIsingHamiltonianOp_eq_diagBasisOp, generalIsingHamiltonianOp_eq_diagBasisOp,
    commutatorOp_diagBasisOp]

/-- **Born-Rule Expectation Formula for Diagonal Hamiltonians**:
$\langle H_f \rangle_\psi = \sum_x f(x)\,|\psi(x)|^2$. -/
theorem expectationValue_diagBasisOp_eq_sum (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    expectationValue (diagBasisOp f) ψ = ∑ x, f x * bornProb ψ x := by
  rw [expectationValue_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [diagBasisOp_apply, RCLike.inner_apply, bornProb_apply]
  have hmul : (f x : ℂ) * ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x) =
      (f x : ℂ) * ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Spectral Rayleigh–Ritz Lower Bound for Diagonal Hamiltonians**: if $E_0 \le f(x)$ for all
$x$, then $E_0 \le \langle H_f \rangle_\psi$ for every normalized state $\psi$. -/
theorem le_expectationValue_diagBasisOp {f : (Fin n → Bool) → ℝ} {E₀ : ℝ}
    (hE : ∀ x, E₀ ≤ f x) {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    E₀ ≤ expectationValue (diagBasisOp f) ψ := by
  rw [expectationValue_diagBasisOp_eq_sum]
  calc E₀ = E₀ * ∑ x, bornProb ψ x := by rw [hψ.sum_bornProb_eq_one, mul_one]
    _ = ∑ x, E₀ * bornProb ψ x := by rw [Finset.mul_sum]
    _ ≤ ∑ x, f x * bornProb ψ x :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hE x) (bornProb_nonneg ψ x)

/-- **Spectral Rayleigh–Ritz Upper Bound for Diagonal Hamiltonians**: if $f(x) \le E_1$ for all
$x$, then $\langle H_f \rangle_\psi \le E_1$ for every normalized state $\psi$. -/
theorem expectationValue_diagBasisOp_le {f : (Fin n → Bool) → ℝ} {E₁ : ℝ}
    (hE : ∀ x, f x ≤ E₁) {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    expectationValue (diagBasisOp f) ψ ≤ E₁ := by
  rw [expectationValue_diagBasisOp_eq_sum]
  calc ∑ x, f x * bornProb ψ x
      ≤ ∑ x, E₁ * bornProb ψ x :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hE x) (bornProb_nonneg ψ x)
    _ = E₁ * ∑ x, bornProb ψ x := by rw [← Finset.mul_sum]
    _ = E₁ := by rw [hψ.sum_bornProb_eq_one, mul_one]

/-- **Ground-State Attainment for Diagonal Hamiltonians**: every diagonal Hamiltonian $H_f$ attains
its minimum expectation value over all normalized states at some computational basis ket
$|x^*\rangle$. -/
theorem exists_ground_ket_diagBasisOp (f : (Fin n → Bool) → ℝ) :
    ∃ xStar : Fin n → Bool, ∀ ψ : QubitSpace n, IsNormalizedState ψ →
      expectationValue (diagBasisOp f) (ket xStar) ≤ expectationValue (diagBasisOp f) ψ := by
  obtain ⟨xStar, _, hxStar⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨xStar, fun ψ hψ ↦ ?_⟩
  rw [expectationValue_diagBasisOp_ket]
  exact le_expectationValue_diagBasisOp (fun x ↦ hxStar x (Finset.mem_univ x)) hψ

end BinaryProjectorAndIsing

section MixerHamiltonian

variable {n : ℕ}

private lemma commutatorOp_sum_left {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (s : Finset ι) (A : ι → V →ₗ[R] V) (B : V →ₗ[R] V) :
    commutatorOp (∑ i ∈ s, A i) B = ∑ i ∈ s, commutatorOp (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, commutatorOp_add_left, ih]

private lemma commutatorOp_sum_right {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (A : V →ₗ[R] V) (s : Finset ι) (B : ι → V →ₗ[R] V) :
    commutatorOp A (∑ i ∈ s, B i) = ∑ i ∈ s, commutatorOp A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, commutatorOp_add_right, ih]

/-- The $n$-qubit QAOA transverse-field mixer Hamiltonian $H_M = \sum_{i=0}^{n-1} X_i$. -/
def qaoaMixerHamiltonian : QubitSpace n →ₗ[ℂ] QubitSpace n := ∑ i : Fin n, pauliXOp i

/-- Definitional expansion of `qaoaMixerHamiltonian`. -/
lemma qaoaMixerHamiltonian_def :
    (qaoaMixerHamiltonian : QubitSpace n →ₗ[ℂ] QubitSpace n) = ∑ i : Fin n, pauliXOp i := rfl

/-- Evaluation of `qaoaMixerHamiltonian` on a state vector $\psi$. -/
@[simp, grind =] lemma qaoaMixerHamiltonian_apply (ψ : QubitSpace n) :
    qaoaMixerHamiltonian ψ = ∑ i : Fin n, pauliXOp i ψ := by
  rw [qaoaMixerHamiltonian_def, LinearMap.sum_apply]

/-- The QAOA transverse-field mixer Hamiltonian $H_M$ is symmetric (Hermitian). -/
lemma isSymmetric_qaoaMixerHamiltonian : (qaoaMixerHamiltonian (n := n)).IsSymmetric :=
  isSymmetric_sum Finset.univ pauliXOp fun i _ ↦ isSymmetric_pauliXOp i

/-- **Linear-$Z$ / QAOA-Mixer Commutator Identity**:
$[\sum_i w_i Z_i, H_M] = \sum_i (2 w_i)(i Y_i)$. -/
theorem commutatorOp_linearZ_qaoaMixerHamiltonian (w : Fin n → ℝ) :
    commutatorOp (∑ i : Fin n, (w i : ℂ) • pauliZOp i) qaoaMixerHamiltonian =
      ∑ i : Fin n, ((2 * w i : ℝ) : ℂ) • (Complex.I • pauliYOp i) := by
  rw [qaoaMixerHamiltonian_def, commutatorOp_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [commutatorOp_sum_right, Finset.sum_eq_single i]
  · rw [commutatorOp_smul_left, commutatorOp_pauliZOp_pauliXOp_same, smul_smul, smul_smul]
    congr 1; push_cast; ring
  · intro j _ hji
    rw [commutatorOp_smul_left, commutatorOp_pauliZOp_pauliXOp_of_ne hji.symm, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isSymmetric_linearZ (w : Fin n → ℝ) :
    (∑ i : Fin n, (w i : ℂ) • pauliZOp i).IsSymmetric :=
  isSymmetric_sum Finset.univ (fun i ↦ (w i : ℂ) • pauliZOp i) fun i _ ↦
    (isSymmetric_pauliZOp i).smul (Complex.conj_ofReal _)

private lemma norm_inner_commutatorOp_linearZ_qaoaMixerHamiltonian (w : Fin n → ℝ)
    (ψ : QubitSpace n) :
    ‖⟪ψ, commutatorOp (∑ i : Fin n, (w i : ℂ) • pauliZOp i) qaoaMixerHamiltonian ψ⟫_ℂ‖ =
      2 * |∑ i : Fin n, w i * expectationValue (pauliYOp i) ψ| := by
  rw [commutatorOp_linearZ_qaoaMixerHamiltonian, LinearMap.sum_apply, inner_sum]
  have hsum : (∑ i : Fin n, ⟪ψ, (((2 * w i : ℝ) : ℂ) • (Complex.I • pauliYOp i)) ψ⟫_ℂ) =
      ((2 : ℂ) * Complex.I) * ((∑ i : Fin n, w i * expectationValue (pauliYOp i) ψ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_right, inner_smul_right,
      ← coe_expectationValue_of_isSymmetric (isSymmetric_pauliYOp i) ψ]
    push_cast; ring
  rw [hsum, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- **Robertson–Schrödinger Uncertainty Relation for Linear-$Z$ Observables and the QAOA Mixer**:
for any weights $w : \mathrm{Fin}\,n \to \mathbb{R}$ and normalized state $\psi$,
$\mathrm{Cov}_\psi(M, H_M)^2 + (\sum_i w_i \langle Y_i \rangle_\psi)^2 \le
\mathrm{Var}_\psi(M)\,\mathrm{Var}_\psi(H_M)$, where $M = \sum_i w_i Z_i$. -/
theorem robertson_schrodinger_linearZ_qaoaMixerHamiltonian (w : Fin n → ℝ)
    {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    covariance (∑ i : Fin n, (w i : ℂ) • pauliZOp i) qaoaMixerHamiltonian ψ ^ 2 +
        (∑ i : Fin n, w i * expectationValue (pauliYOp i) ψ) ^ 2 ≤
      variance (∑ i : Fin n, (w i : ℂ) • pauliZOp i) ψ * variance qaoaMixerHamiltonian ψ := by
  have hrs := robertson_schrodinger_uncertainty hψ (isSymmetric_linearZ w)
    isSymmetric_qaoaMixerHamiltonian
  rw [norm_inner_commutatorOp_linearZ_qaoaMixerHamiltonian, mul_pow, sq_abs] at hrs; linarith

/-- **Robertson–Heisenberg Standard-Deviation Bound for Linear-$Z$ Observables and the QAOA
Mixer**: $|\sum_i w_i \langle Y_i \rangle_\psi| \le \sigma_\psi(M)\,\sigma_\psi(H_M)$. -/
theorem heisenberg_stdDev_linearZ_qaoaMixerHamiltonian (w : Fin n → ℝ) (ψ : QubitSpace n) :
    |∑ i : Fin n, w i * expectationValue (pauliYOp i) ψ| ≤
      stdDev (∑ i : Fin n, (w i : ℂ) • pauliZOp i) ψ * stdDev qaoaMixerHamiltonian ψ := by
  have hstd := heisenberg_stdDev_uncertainty (ψ := ψ) (isSymmetric_linearZ w)
    isSymmetric_qaoaMixerHamiltonian
  rw [norm_inner_commutatorOp_linearZ_qaoaMixerHamiltonian] at hstd; linarith

end MixerHamiltonian

section DiagPhaseAndPauliXFlows

variable {n : ℕ}

private lemma norm_of_inner_eq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ[ℂ] H} (hT : ∀ ψ φ, ⟪T ψ, T φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (ψ : H) : ‖T ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hT, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private lemma hasDerivAt_qubitSpace_of_coord {g : ℝ → QubitSpace n} {g' : QubitSpace n} {t₀ : ℝ}
    (h : ∀ x : Fin n → Bool, HasDerivAt (fun t ↦ (g t).ofLp x) (g'.ofLp x) t₀) :
    HasDerivAt g g' t₀ := by
  have hpi : HasDerivAt (fun t x ↦ (g t).ofLp x) (fun x ↦ g'.ofLp x) t₀ := hasDerivAt_pi.mpr h
  let L := ((EuclideanSpace.equiv (Fin n → Bool) ℂ).symm.toContinuousLinearMap).restrictScalars ℝ
  have hlift := L.hasFDerivAt.comp_hasDerivAt t₀ hpi
  convert hlift using 1
  · funext t; rfl
  · rfl

private lemma hasDerivAt_complex_cos_zero : HasDerivAt (fun t : ℝ ↦ Complex.cos (t : ℂ)) 0 0 := by
  simpa [Complex.sin_zero] using (Complex.hasDerivAt_cos (0 : ℂ)).comp_ofReal

private lemma hasDerivAt_complex_sin_zero : HasDerivAt (fun t : ℝ ↦ Complex.sin (t : ℂ)) 1 0 := by
  simpa [Complex.cos_zero] using (Complex.hasDerivAt_sin (0 : ℂ)).comp_ofReal

/-- The diagonal phase separation unitary $U_C(\gamma) = e^{-i\gamma H_f}$ on `QubitSpace n`. -/
noncomputable def diagPhaseUnitary (γ : ℝ) (f : (Fin n → Bool) → ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ Complex.exp (-Complex.I * γ * f x) * ψ.ofLp x)
  map_add' ψ φ := by ext x; simp [mul_add]
  map_smul' c ψ := by ext x; simp [mul_left_comm]

/-- Definitional action of `diagPhaseUnitary γ f`. -/
lemma diagPhaseUnitary_def (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    diagPhaseUnitary γ f ψ =
      WithLp.toLp 2 (fun x ↦ Complex.exp (-Complex.I * γ * f x) * ψ.ofLp x) := rfl

/-- Coordinate evaluation of `diagPhaseUnitary γ f`. -/
@[simp, grind =] lemma diagPhaseUnitary_apply (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagPhaseUnitary γ f ψ).ofLp x = Complex.exp (-Complex.I * γ * f x) * ψ.ofLp x := rfl

/-- Action of `diagPhaseUnitary γ f` on a computational basis ket $|x\rangle$. -/
lemma diagPhaseUnitary_ket (γ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    diagPhaseUnitary γ f (ket x) = Complex.exp (-Complex.I * γ * f x) • ket x := by
  ext y; by_cases h : y = x <;> simp [h]

/-- At $\gamma = 0$, `diagPhaseUnitary 0 f` is the identity operator. -/
@[simp] lemma diagPhaseUnitary_zero_left (f : (Fin n → Bool) → ℝ) :
    diagPhaseUnitary 0 f = LinearMap.id := by ext ψ x; simp

/-- For $f = 0$, `diagPhaseUnitary γ 0` is the identity operator. -/
@[simp] lemma diagPhaseUnitary_zero_right (γ : ℝ) :
    diagPhaseUnitary γ (0 : (Fin n → Bool) → ℝ) = LinearMap.id := by ext ψ x; simp

/-- One-parameter group law $U_C(\gamma_1 + \gamma_2) = U_C(\gamma_1) \circ U_C(\gamma_2)$. -/
lemma diagPhaseUnitary_add_left (γ₁ γ₂ : ℝ) (f : (Fin n → Bool) → ℝ) :
    diagPhaseUnitary (γ₁ + γ₂) f = diagPhaseUnitary γ₁ f ∘ₗ diagPhaseUnitary γ₂ f := by
  ext ψ x
  simp only [diagPhaseUnitary_apply, LinearMap.comp_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Additive factorization $e^{-i\gamma H_{f+g}} = e^{-i\gamma H_f} \circ e^{-i\gamma H_g}$. -/
lemma diagPhaseUnitary_add_right (γ : ℝ) (f g : (Fin n → Bool) → ℝ) :
    diagPhaseUnitary γ (f + g) = diagPhaseUnitary γ f ∘ₗ diagPhaseUnitary γ g := by
  ext ψ x
  simp only [diagPhaseUnitary_apply, LinearMap.comp_apply, Pi.add_apply, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Product-of-clauses factorization of `diagPhaseUnitary` over a list sum of potentials. -/
lemma diagPhaseUnitary_list_sum (γ : ℝ) (l : List ((Fin n → Bool) → ℝ)) :
    diagPhaseUnitary γ l.sum = (l.map (diagPhaseUnitary γ)).foldr LinearMap.comp LinearMap.id := by
  induction l with
  | nil => simp
  | cons f fs ih =>
    simp only [List.sum_cons, List.map_cons, List.foldr_cons, diagPhaseUnitary_add_right, ih]

private lemma norm_exp_neg_I_mul (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have hre : (-Complex.I * (a : ℂ) * (b : ℂ)).re = 0 := by simp [mul_assoc]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Every diagonal phase operator `diagPhaseUnitary γ f` preserves inner products (is unitary). -/
lemma inner_diagPhaseUnitary (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ φ : QubitSpace n) :
    ⟪diagPhaseUnitary γ f ψ, diagPhaseUnitary γ f φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, diagPhaseUnitary_apply, RCLike.inner_apply, map_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hphase : Complex.exp (-Complex.I * ↑γ * ↑(f x)) *
      starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f x))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_neg_I_mul]; simp
  linear_combination (φ.ofLp x * starRingEnd ℂ (ψ.ofLp x)) * hphase

/-- Every diagonal phase operator preserves the $\ell^2$ norm. -/
@[simp] lemma norm_diagPhaseUnitary (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    ‖diagPhaseUnitary γ f ψ‖ = ‖ψ‖ := norm_of_inner_eq (inner_diagPhaseUnitary γ f) ψ

/-- `diagPhaseUnitary γ f` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_diagPhaseUnitary_iff (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    IsNormalizedState (diagPhaseUnitary γ f ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_diagPhaseUnitary]

/-- Diagonal phase operators leave computational-basis Born probabilities invariant. -/
lemma bornProb_diagPhaseUnitary (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) : bornProb (diagPhaseUnitary γ f ψ) x = bornProb ψ x := by
  rw [bornProb_apply, bornProb_apply, diagPhaseUnitary_apply, norm_mul, norm_exp_neg_I_mul, one_mul]

/-- `diagPhaseUnitary γ f` bundled as a $\mathbb{C}$-linear isometric equivalence on
`QubitSpace n`, with explicit inverse `diagPhaseUnitary (-γ) f`. -/
noncomputable def diagPhaseLinearIsometryEquiv (γ : ℝ) (f : (Fin n → Bool) → ℝ) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (diagPhaseUnitary γ f) (diagPhaseUnitary (-γ) f)
      (by rw [← diagPhaseUnitary_add_left, add_neg_cancel, diagPhaseUnitary_zero_left])
      (by rw [← diagPhaseUnitary_add_left, neg_add_cancel, diagPhaseUnitary_zero_left])
  norm_map' := norm_diagPhaseUnitary γ f

/-- Evaluation of `diagPhaseLinearIsometryEquiv γ f`. -/
@[simp, grind =] lemma diagPhaseLinearIsometryEquiv_apply (γ : ℝ) (f : (Fin n → Bool) → ℝ)
    (ψ : QubitSpace n) : diagPhaseLinearIsometryEquiv γ f ψ = diagPhaseUnitary γ f ψ := rfl

/-- The inverse of `diagPhaseLinearIsometryEquiv γ f` is `diagPhaseLinearIsometryEquiv (-γ) f`. -/
@[simp] lemma diagPhaseLinearIsometryEquiv_symm (γ : ℝ) (f : (Fin n → Bool) → ℝ) :
    (diagPhaseLinearIsometryEquiv γ f).symm = diagPhaseLinearIsometryEquiv (-γ) f := by ext ψ; rfl

/-- **Infinitesimal Generator Derivative of the Diagonal Phase Unitary**:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} U_C(t)\psi = -i H_f \psi$. -/
theorem hasDerivAt_diagPhaseUnitary (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    HasDerivAt (fun t : ℝ ↦ diagPhaseUnitary t f ψ) (-Complex.I • diagBasisOp f ψ) 0 := by
  refine hasDerivAt_qubitSpace_of_coord fun x ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ) * (f x : ℂ))
      (-Complex.I * (f x : ℂ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℂ)).comp_ofReal
    simpa [mul_one, mul_comm, mul_assoc] using (h1.const_mul (-Complex.I)).mul_const (f x : ℂ)
  simpa [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_assoc] using
    hlin.cexp.mul_const (ψ.ofLp x)

/-- The single-qubit Pauli-$X$ rotation operator
$R_{X,i}(\beta) = \cos(\beta)\,\mathrm{id} - i\sin(\beta)\,X_i$ on `QubitSpace n`. -/
noncomputable def pauliXRotOp (β : ℝ) (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Complex.cos β • LinearMap.id - (Complex.I * Complex.sin β) • pauliXOp i

/-- Definitional expansion of `pauliXRotOp β i`. -/
lemma pauliXRotOp_def (β : ℝ) (i : Fin n) :
    pauliXRotOp β i =
      Complex.cos β • LinearMap.id - (Complex.I * Complex.sin β) • pauliXOp i := rfl

/-- Coordinate evaluation of `pauliXRotOp β i`. -/
@[simp, grind =] lemma pauliXRotOp_apply (β : ℝ) (i : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (pauliXRotOp β i ψ).ofLp x =
      Complex.cos β * ψ.ofLp x - Complex.I * Complex.sin β * ψ.ofLp (bitFlip i x) := by
  simp [pauliXRotOp_def]

/-- At $\beta = 0$, `pauliXRotOp 0 i` is the identity operator. -/
@[simp] lemma pauliXRotOp_zero (i : Fin n) : pauliXRotOp 0 i = LinearMap.id := by ext ψ x; simp

/-- One-parameter group law
$R_{X,i}(\beta_1 + \beta_2) = R_{X,i}(\beta_1) \circ R_{X,i}(\beta_2)$. -/
lemma pauliXRotOp_add (β₁ β₂ : ℝ) (i : Fin n) :
    pauliXRotOp (β₁ + β₂) i = pauliXRotOp β₁ i ∘ₗ pauliXRotOp β₂ i := by
  ext ψ x
  simp only [pauliXRotOp_apply, LinearMap.comp_apply, bitFlip_bitFlip, Complex.ofReal_add,
    Complex.cos_add, Complex.sin_add]
  linear_combination -(Complex.sin ↑β₁ * Complex.sin ↑β₂ * ψ.ofLp x) * Complex.I_sq

/-- Left inverse relation: `pauliXRotOp (-β) i ∘ₗ pauliXRotOp β i = LinearMap.id`. -/
@[simp] lemma pauliXRotOp_neg_comp_self (β : ℝ) (i : Fin n) :
    pauliXRotOp (-β) i ∘ₗ pauliXRotOp β i = LinearMap.id := by
  rw [← pauliXRotOp_add, neg_add_cancel, pauliXRotOp_zero]

/-- Single-qubit Pauli-$X$ rotations pairwise commute across all sites and angles. -/
lemma pauliXRotOp_comm (β₁ β₂ : ℝ) (i j : Fin n) :
    pauliXRotOp β₁ i ∘ₗ pauliXRotOp β₂ j = pauliXRotOp β₂ j ∘ₗ pauliXRotOp β₁ i := by
  ext ψ x; simp only [LinearMap.comp_apply, pauliXRotOp_apply, bitFlip_comm i j x]; ring

/-- The adjoint of `pauliXRotOp β i` is `pauliXRotOp (-β) i`. -/
lemma inner_pauliXRotOp_left (β : ℝ) (i : Fin n) (ψ φ : QubitSpace n) :
    ⟪pauliXRotOp β i ψ, φ⟫_ℂ = ⟪ψ, pauliXRotOp (-β) i φ⟫_ℂ := by
  have hcos : starRingEnd ℂ (Complex.cos (β : ℂ)) = Complex.cos (β : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : starRingEnd ℂ (Complex.sin (β : ℂ)) = Complex.sin (β : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  rw [pauliXRotOp_def, pauliXRotOp_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, map_mul, Complex.conj_I, hcos, hsin, isSymmetric_pauliXOp i ψ φ]
  ring

/-- Every single-qubit Pauli-$X$ rotation preserves inner products (is unitary). -/
lemma inner_pauliXRotOp (β : ℝ) (i : Fin n) (ψ φ : QubitSpace n) :
    ⟪pauliXRotOp β i ψ, pauliXRotOp β i φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [inner_pauliXRotOp_left, ← LinearMap.comp_apply, pauliXRotOp_neg_comp_self, LinearMap.id_apply]

/-- Every single-qubit Pauli-$X$ rotation preserves the $\ell^2$ norm. -/
@[simp] lemma norm_pauliXRotOp (β : ℝ) (i : Fin n) (ψ : QubitSpace n) :
    ‖pauliXRotOp β i ψ‖ = ‖ψ‖ := norm_of_inner_eq (inner_pauliXRotOp β i) ψ

/-- `pauliXRotOp β i` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_pauliXRotOp_iff (β : ℝ) (i : Fin n) (ψ : QubitSpace n) :
    IsNormalizedState (pauliXRotOp β i ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_pauliXRotOp]

/-- `pauliXRotOp β i` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`,
with explicit inverse `pauliXRotOp (-β) i`. -/
noncomputable def pauliXRotLinearIsometryEquiv (β : ℝ) (i : Fin n) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (pauliXRotOp β i) (pauliXRotOp (-β) i)
      (by rw [← pauliXRotOp_add, add_neg_cancel, pauliXRotOp_zero])
      (pauliXRotOp_neg_comp_self β i)
  norm_map' := norm_pauliXRotOp β i

/-- Evaluation of `pauliXRotLinearIsometryEquiv β i`. -/
@[simp, grind =] lemma pauliXRotLinearIsometryEquiv_apply (β : ℝ) (i : Fin n) (ψ : QubitSpace n) :
    pauliXRotLinearIsometryEquiv β i ψ = pauliXRotOp β i ψ := rfl

/-- The inverse of `pauliXRotLinearIsometryEquiv β i` is `pauliXRotLinearIsometryEquiv (-β) i`. -/
@[simp] lemma pauliXRotLinearIsometryEquiv_symm (β : ℝ) (i : Fin n) :
    (pauliXRotLinearIsometryEquiv β i).symm = pauliXRotLinearIsometryEquiv (-β) i := by
  ext ψ; rfl

/-- **Infinitesimal Generator Derivative of Single-Qubit Pauli-$X$ Rotations**:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} R_{X,i}(t)\psi = -i X_i \psi$. -/
theorem hasDerivAt_pauliXRotOp (i : Fin n) (ψ : QubitSpace n) :
    HasDerivAt (fun t : ℝ ↦ pauliXRotOp t i ψ) (-Complex.I • pauliXOp i ψ) 0 := by
  refine hasDerivAt_qubitSpace_of_coord fun x ↦ ?_
  have hsub := (hasDerivAt_complex_cos_zero.mul_const (ψ.ofLp x)).sub
    ((hasDerivAt_complex_sin_zero.const_mul Complex.I).mul_const (ψ.ofLp (bitFlip i x)))
  convert hsub using 1
  · funext t; simp only [pauliXRotOp_apply, Pi.sub_apply, mul_assoc]
  · simp [pauliXOp_apply]

end DiagPhaseAndPauliXFlows

section QAOACircuit

variable {n : ℕ}

private noncomputable def qaoaMixerList (β : ℝ) (l : List (Fin n)) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id

private lemma qaoaMixerList_cons (β : ℝ) (i : Fin n) (l : List (Fin n)) :
    qaoaMixerList β (i :: l) = pauliXRotOp β i ∘ₗ qaoaMixerList β l := rfl

private lemma qaoaMixerList_zero (l : List (Fin n)) :
    qaoaMixerList (n := n) 0 l = LinearMap.id := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [qaoaMixerList_cons, pauliXRotOp_zero, ih, LinearMap.id_comp]

private lemma qaoaMixerList_comm_pauliXRotOp (β₁ β₂ : ℝ) (l : List (Fin n)) (j : Fin n) :
    qaoaMixerList β₁ l ∘ₗ pauliXRotOp β₂ j = pauliXRotOp β₂ j ∘ₗ qaoaMixerList β₁ l := by
  induction l with
  | nil => simp [qaoaMixerList]
  | cons i l ih =>
    rw [qaoaMixerList_cons, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, pauliXRotOp_comm,
      LinearMap.comp_assoc]

private lemma qaoaMixerList_add (β₁ β₂ : ℝ) (l : List (Fin n)) :
    qaoaMixerList (β₁ + β₂) l = qaoaMixerList β₁ l ∘ₗ qaoaMixerList β₂ l := by
  induction l with
  | nil => simp [qaoaMixerList]
  | cons i l ih =>
    rw [qaoaMixerList_cons, qaoaMixerList_cons, qaoaMixerList_cons, pauliXRotOp_add, ih]
    calc (pauliXRotOp β₁ i ∘ₗ pauliXRotOp β₂ i) ∘ₗ (qaoaMixerList β₁ l ∘ₗ qaoaMixerList β₂ l)
        = pauliXRotOp β₁ i ∘ₗ (pauliXRotOp β₂ i ∘ₗ qaoaMixerList β₁ l) ∘ₗ
            qaoaMixerList β₂ l := by simp only [LinearMap.comp_assoc]
      _ = pauliXRotOp β₁ i ∘ₗ (qaoaMixerList β₁ l ∘ₗ pauliXRotOp β₂ i) ∘ₗ
            qaoaMixerList β₂ l := by rw [← qaoaMixerList_comm_pauliXRotOp]
      _ = (pauliXRotOp β₁ i ∘ₗ qaoaMixerList β₁ l) ∘ₗ
            (pauliXRotOp β₂ i ∘ₗ qaoaMixerList β₂ l) := by simp only [LinearMap.comp_assoc]

private lemma inner_qaoaMixerList (β : ℝ) (l : List (Fin n)) (ψ φ : QubitSpace n) :
    ⟪qaoaMixerList β l ψ, qaoaMixerList β l φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  induction l with
  | nil => simp [qaoaMixerList]
  | cons i l ih =>
    rw [qaoaMixerList_cons, LinearMap.comp_apply, LinearMap.comp_apply, inner_pauliXRotOp, ih]

private lemma hasDerivAt_qaoaMixerList_coord (l : List (Fin n)) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    HasDerivAt (fun t : ℝ ↦ (qaoaMixerList t l ψ).ofLp x)
      ((-Complex.I • (l.map (fun i ↦ pauliXOp i ψ)).sum).ofLp x) 0 := by
  induction l generalizing x with
  | nil => simpa [qaoaMixerList] using hasDerivAt_const (0 : ℝ) (ψ.ofLp x)
  | cons i l ih =>
    have hg0 : ∀ y, (qaoaMixerList (0 : ℝ) l ψ).ofLp y = ψ.ofLp y := fun y ↦ by
      rw [qaoaMixerList_zero, LinearMap.id_apply]
    have hsub := (hasDerivAt_complex_cos_zero.mul (ih x)).sub
      ((hasDerivAt_complex_sin_zero.const_mul Complex.I).mul (ih (bitFlip i x)))
    convert hsub using 1
    · funext t; rw [qaoaMixerList_cons, LinearMap.comp_apply, pauliXRotOp_apply]; rfl
    · simp only [hg0, Complex.ofReal_zero, Complex.cos_zero, Complex.sin_zero, zero_mul, one_mul,
        mul_zero, zero_add, add_zero, mul_one, List.map_cons, List.sum_cons, smul_add,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pauliXOp_apply, neg_mul]; ring

/-- The multi-qubit QAOA transverse-field mixer unitary
$U_M(\beta) = \prod_{i=0}^{n-1} R_{X,i}(\beta)$ on `QubitSpace n`. -/
noncomputable def qaoaMixerUnitary (β : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((List.finRange n).map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id

/-- Definitional expansion of `qaoaMixerUnitary β`. -/
lemma qaoaMixerUnitary_def (β : ℝ) :
    qaoaMixerUnitary (n := n) β =
      ((List.finRange n).map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id := rfl

/-- At $\beta = 0$, `qaoaMixerUnitary 0` is the identity operator. -/
@[simp] lemma qaoaMixerUnitary_zero : qaoaMixerUnitary (n := n) 0 = LinearMap.id :=
  qaoaMixerList_zero (List.finRange n)

/-- One-parameter group law $U_M(\beta_1 + \beta_2) = U_M(\beta_1) \circ U_M(\beta_2)$. -/
lemma qaoaMixerUnitary_add (β₁ β₂ : ℝ) :
    qaoaMixerUnitary (n := n) (β₁ + β₂) = qaoaMixerUnitary β₁ ∘ₗ qaoaMixerUnitary β₂ :=
  qaoaMixerList_add β₁ β₂ (List.finRange n)

/-- The multi-qubit QAOA mixer unitary preserves inner products (is unitary). -/
lemma inner_qaoaMixerUnitary (β : ℝ) (ψ φ : QubitSpace n) :
    ⟪qaoaMixerUnitary β ψ, qaoaMixerUnitary β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_qaoaMixerList β (List.finRange n) ψ φ

/-- The multi-qubit QAOA mixer unitary preserves the $\ell^2$ norm. -/
@[simp] lemma norm_qaoaMixerUnitary (β : ℝ) (ψ : QubitSpace n) :
    ‖qaoaMixerUnitary β ψ‖ = ‖ψ‖ := norm_of_inner_eq (inner_qaoaMixerUnitary β) ψ

/-- `qaoaMixerUnitary β` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_qaoaMixerUnitary_iff (β : ℝ) (ψ : QubitSpace n) :
    IsNormalizedState (qaoaMixerUnitary β ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_qaoaMixerUnitary]

/-- `qaoaMixerUnitary β` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`,
with explicit inverse `qaoaMixerUnitary (-β)`. -/
noncomputable def qaoaMixerLinearIsometryEquiv (β : ℝ) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (qaoaMixerUnitary β) (qaoaMixerUnitary (-β))
      (by rw [← qaoaMixerUnitary_add, add_neg_cancel, qaoaMixerUnitary_zero])
      (by rw [← qaoaMixerUnitary_add, neg_add_cancel, qaoaMixerUnitary_zero])
  norm_map' := norm_qaoaMixerUnitary β

/-- Evaluation of `qaoaMixerLinearIsometryEquiv β`. -/
@[simp, grind =] lemma qaoaMixerLinearIsometryEquiv_apply (β : ℝ) (ψ : QubitSpace n) :
    qaoaMixerLinearIsometryEquiv β ψ = qaoaMixerUnitary β ψ := rfl

/-- The inverse of `qaoaMixerLinearIsometryEquiv β` is `qaoaMixerLinearIsometryEquiv (-β)`. -/
@[simp] lemma qaoaMixerLinearIsometryEquiv_symm (β : ℝ) :
    (qaoaMixerLinearIsometryEquiv (n := n) β).symm = qaoaMixerLinearIsometryEquiv (-β) := by
  ext ψ; rfl

/-- **Infinitesimal Generator Derivative of the Multi-Qubit QAOA Mixer Unitary**:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} U_M(t)\psi = -i H_M \psi$. -/
theorem hasDerivAt_qaoaMixerUnitary (ψ : QubitSpace n) :
    HasDerivAt (fun t : ℝ ↦ qaoaMixerUnitary t ψ) (-Complex.I • qaoaMixerHamiltonian ψ) 0 := by
  refine hasDerivAt_qubitSpace_of_coord fun x ↦ ?_
  have hsum : ((List.finRange n).map (fun i ↦ pauliXOp i ψ)).sum = qaoaMixerHamiltonian ψ := by
    rw [qaoaMixerHamiltonian_apply, ← Fin.sum_univ_def]
  simpa only [qaoaMixerUnitary_def, qaoaMixerList, hsum] using
    hasDerivAt_qaoaMixerList_coord (List.finRange n) ψ x

/-- A single QAOA alternating layer $U_M(\beta) \circ U_C(\gamma)$. -/
noncomputable def qaoaLayer (f : (Fin n → Bool) → ℝ) (γ β : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := (qaoaMixerUnitary β).comp (diagPhaseUnitary γ f)

/-- Definitional expansion of `qaoaLayer f γ β`. -/
lemma qaoaLayer_def (f : (Fin n → Bool) → ℝ) (γ β : ℝ) :
    qaoaLayer f γ β = (qaoaMixerUnitary β).comp (diagPhaseUnitary γ f) := rfl

/-- Evaluation of `qaoaLayer f γ β` on a state vector $\psi$. -/
@[simp, grind =] lemma qaoaLayer_apply (f : (Fin n → Bool) → ℝ) (γ β : ℝ) (ψ : QubitSpace n) :
    qaoaLayer f γ β ψ = qaoaMixerUnitary β (diagPhaseUnitary γ f ψ) := rfl

/-- At zero angles $(\gamma, \beta) = (0, 0)$, `qaoaLayer f 0 0` is the identity operator. -/
@[simp] lemma qaoaLayer_zero (f : (Fin n → Bool) → ℝ) : qaoaLayer f 0 0 = LinearMap.id := by
  rw [qaoaLayer_def, qaoaMixerUnitary_zero, diagPhaseUnitary_zero_left, LinearMap.id_comp]

/-- Every QAOA alternating layer preserves inner products (is unitary). -/
lemma inner_qaoaLayer (f : (Fin n → Bool) → ℝ) (γ β : ℝ) (ψ φ : QubitSpace n) :
    ⟪qaoaLayer f γ β ψ, qaoaLayer f γ β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [qaoaLayer_apply, qaoaLayer_apply, inner_qaoaMixerUnitary, inner_diagPhaseUnitary]

/-- Every QAOA alternating layer preserves the $\ell^2$ norm. -/
lemma norm_qaoaLayer (f : (Fin n → Bool) → ℝ) (γ β : ℝ) (ψ : QubitSpace n) :
    ‖qaoaLayer f γ β ψ‖ = ‖ψ‖ := by
  rw [qaoaLayer_apply, norm_qaoaMixerUnitary, norm_diagPhaseUnitary]

/-- The general depth-$p$ QAOA circuit unitary
$U_p(\gamma, \beta) = \prod_{k=0}^{p-1} U_M(\beta_k) U_C(\gamma_k)$ on `QubitSpace n`. -/
noncomputable def qaoaUnitary (f : (Fin n → Bool) → ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → (QubitSpace n →ₗ[ℂ] QubitSpace n)
  | 0, _, _ => LinearMap.id
  | p + 1, γ, β =>
    (qaoaLayer f (γ (Fin.last p)) (β (Fin.last p))).comp
      (qaoaUnitary f (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc))

/-- A depth-$0$ QAOA circuit is the identity operator. -/
@[simp] lemma qaoaUnitary_zero (f : (Fin n → Bool) → ℝ) (γ β : Fin 0 → ℝ) :
    qaoaUnitary f γ β = LinearMap.id := rfl

/-- Recursive step of a depth-$(p + 1)$ QAOA circuit. -/
lemma qaoaUnitary_succ {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin (p + 1) → ℝ) :
    qaoaUnitary f γ β =
      (qaoaLayer f (γ (Fin.last p)) (β (Fin.last p))).comp
        (qaoaUnitary f (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) := rfl

/-- At zero parameter schedules, the depth-$p$ QAOA circuit is the identity operator. -/
@[simp] lemma qaoaUnitary_zero_angles {p : ℕ} (f : (Fin n → Bool) → ℝ) :
    qaoaUnitary f (0 : Fin p → ℝ) (0 : Fin p → ℝ) = LinearMap.id := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [qaoaUnitary_succ]
    have h0 : ((0 : Fin (p + 1) → ℝ) ∘ Fin.castSucc) = (0 : Fin p → ℝ) := rfl
    rw [h0, ih]; simp only [Pi.zero_apply, qaoaLayer_zero, LinearMap.comp_id]

/-- Every depth-$p$ QAOA circuit unitary preserves inner products (is unitary). -/
lemma inner_qaoaUnitary {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ)
    (ψ φ : QubitSpace n) : ⟪qaoaUnitary f γ β ψ, qaoaUnitary f γ β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [qaoaUnitary_succ, LinearMap.comp_apply, LinearMap.comp_apply, inner_qaoaLayer, ih]

/-- Every depth-$p$ QAOA circuit unitary preserves the $\ell^2$ norm. -/
@[simp] lemma norm_qaoaUnitary {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ)
    (ψ : QubitSpace n) : ‖qaoaUnitary f γ β ψ‖ = ‖ψ‖ :=
  norm_of_inner_eq (inner_qaoaUnitary f γ β) ψ

/-- `qaoaUnitary f γ β` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_qaoaUnitary_iff {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ)
    (ψ : QubitSpace n) : IsNormalizedState (qaoaUnitary f γ β ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_qaoaUnitary]

/-- The depth-$p$ QAOA output state $U_p(\gamma, \beta)|\psi_0\rangle$. -/
noncomputable def qaoaState {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ)
    (ψ₀ : QubitSpace n) : QubitSpace n := qaoaUnitary f γ β ψ₀

/-- Definitional expansion of `qaoaState`. -/
lemma qaoaState_def {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ) (ψ₀ : QubitSpace n) :
    qaoaState f γ β ψ₀ = qaoaUnitary f γ β ψ₀ := rfl

/-- A depth-$p$ QAOA state is normalized if and only if its initial state is normalized. -/
lemma isNormalizedState_qaoaState_iff {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ)
    (ψ₀ : QubitSpace n) : IsNormalizedState (qaoaState f γ β ψ₀) ↔ IsNormalizedState ψ₀ :=
  isNormalizedState_qaoaUnitary_iff f γ β ψ₀

/-- Preparing a depth-$p$ QAOA state from a normalized initial state yields a normalized state. -/
lemma IsNormalizedState.qaoaState {p : ℕ} {ψ₀ : QubitSpace n} (hψ₀ : IsNormalizedState ψ₀)
    (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ) :
    IsNormalizedState (QuantumInformation.qaoaState f γ β ψ₀) :=
  (isNormalizedState_qaoaState_iff f γ β ψ₀).mpr hψ₀

/-- The depth-$p$ QAOA expected cost energy
$F_p(\gamma, \beta) = \langle H_f \rangle_{|\psi_p(\gamma, \beta)\rangle}$. -/
noncomputable def qaoaEnergy {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ)
    (ψ₀ : QubitSpace n) : ℝ := expectationValue (diagBasisOp f) (qaoaState f γ β ψ₀)

/-- Definitional expansion of `qaoaEnergy`. -/
lemma qaoaEnergy_def {p : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : Fin p → ℝ) (ψ₀ : QubitSpace n) :
    qaoaEnergy f γ β ψ₀ = expectationValue (diagBasisOp f) (qaoaState f γ β ψ₀) := rfl

/-- At zero angles starting from a basis ket $|x\rangle$, the QAOA energy equals $f(x)$. -/
lemma qaoaEnergy_zero_angles_ket {p : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    qaoaEnergy f (0 : Fin p → ℝ) (0 : Fin p → ℝ) (ket x) = f x := by
  rw [qaoaEnergy_def, qaoaState_def, qaoaUnitary_zero_angles, LinearMap.id_apply,
    expectationValue_diagBasisOp_ket]

/-- **QAOA Rayleigh–Ritz Lower Bound**: if $E_0 \le f(x)$ for every bitstring $x$, then for any
depth $p$, angle schedules $(\gamma, \beta)$, and normalized initial state $\psi_0$,
$E_0 \le F_p(\gamma, \beta)$. -/
theorem le_qaoaEnergy {p : ℕ} {f : (Fin n → Bool) → ℝ} {E₀ : ℝ} (hE : ∀ x, E₀ ≤ f x)
    (γ β : Fin p → ℝ) {ψ₀ : QubitSpace n} (hψ₀ : IsNormalizedState ψ₀) :
    E₀ ≤ qaoaEnergy f γ β ψ₀ := le_expectationValue_diagBasisOp hE (hψ₀.qaoaState f γ β)

/-- **QAOA Rayleigh–Ritz Upper Bound**: if $f(x) \le E_1$ for every bitstring $x$, then for any
depth $p$, angle schedules $(\gamma, \beta)$, and normalized initial state $\psi_0$,
$F_p(\gamma, \beta) \le E_1$. -/
theorem qaoaEnergy_le {p : ℕ} {f : (Fin n → Bool) → ℝ} {E₁ : ℝ} (hE : ∀ x, f x ≤ E₁)
    (γ β : Fin p → ℝ) {ψ₀ : QubitSpace n} (hψ₀ : IsNormalizedState ψ₀) :
    qaoaEnergy f γ β ψ₀ ≤ E₁ := expectationValue_diagBasisOp_le hE (hψ₀.qaoaState f γ β)

/-- **QAOA Ground-State Lower Bound**: every diagonal cost function $f$ admits a ground bitstring
$x^*$ whose classical cost $f(x^*)$ lower-bounds `qaoaEnergy f γ β ψ₀` for every depth $p$, angle
pair $(\gamma, \beta)$, and normalized initial state $\psi_0$. -/
theorem exists_ground_ket_le_qaoaEnergy (f : (Fin n → Bool) → ℝ) :
    ∃ xStar : Fin n → Bool, ∀ {p : ℕ} (γ β : Fin p → ℝ) {ψ₀ : QubitSpace n},
      IsNormalizedState ψ₀ → f xStar ≤ qaoaEnergy f γ β ψ₀ := by
  obtain ⟨xStar, hxStar⟩ := exists_ground_ket_diagBasisOp f
  refine ⟨xStar, fun γ β ψ₀ hψ₀ ↦ ?_⟩
  rw [← expectationValue_diagBasisOp_ket f xStar]
  exact hxStar (qaoaState f γ β ψ₀) (hψ₀.qaoaState f γ β)

end QAOACircuit

end QuantumInformation
