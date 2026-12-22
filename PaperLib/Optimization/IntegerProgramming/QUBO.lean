module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Unconstrained Binary Optimization and Ising Spin Models

This module develops the algebraic, combinatorial, and spectral theory of quadratic unconstrained
binary optimization (QUBO) problems, classical Ising spin-glass objectives, exact quadratic penalty
reductions for assignment (permutation-matrix) constraints, and the diagonal quantum Hamiltonian
ground-state principle under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.boolBit`, `PaperLib.Optimization.boolSpin`: embedding of Boolean variables
  `Bool` into `{0, 1}` and Ising spins `{-1, 1}` in a ring `R`.
* `PaperLib.Optimization.QUBO`, `PaperLib.Optimization.QUBO.eval`: quadratic unconstrained binary
  objective `∑ i j, Q i j * z_i * z_j + ∑ i, c_i * z_i + c₀` over a finite index type `ι`.
* `PaperLib.Optimization.QUBO.extractDiag`, `PaperLib.Optimization.QUBO.absorbLinear`,
  `PaperLib.Optimization.QUBO.symmetrize`, `PaperLib.Optimization.QUBO.couplingGraph`: zero-diagonal
  and symmetric normal forms preserving `eval`, and the undirected quadratic interaction graph.
* `PaperLib.Optimization.IsingForm`, `PaperLib.Optimization.IsingForm.eval`,
  `PaperLib.Optimization.QUBO.toIsing`, `PaperLib.Optimization.IsingForm.toQUBO`: classical Ising
  spin model `∑ i j, J i j * σ_i * σ_j + ∑ i, h_i * σ_i + E₀` and exact objective-preserving
  translations between QUBO and Ising representations under `σ = 2 z - 1`.
* `PaperLib.Optimization.permOneHot`, `PaperLib.Optimization.IsAssignmentMatrix`,
  `PaperLib.Optimization.assignmentPenalty`, `PaperLib.Optimization.assignmentPenaltyQUBO`:
  one-hot permutation matrices, exact two-way assignment constraints, and the associated quadratic
  penalty function and QUBO representation.
* `PaperLib.Optimization.diagHamiltonian`, `PaperLib.Optimization.QUBO.hamiltonian`,
  `PaperLib.Optimization.IsingForm.hamiltonian`: diagonal Hermitian optimization Hamiltonians on
  `EuclideanSpace ℂ X`.

## Main results

* `PaperLib.Optimization.QUBO.eval_toIsing`, `PaperLib.Optimization.IsingForm.eval_toQUBO`,
  `PaperLib.Optimization.QUBO.couplingGraph_toIsing`: pointwise objective equality and
  interaction-graph preservation under the QUBO–Ising correspondence.
* `PaperLib.Optimization.penalty_minimizer_feasible`,
  `PaperLib.Optimization.penalty_minimizer_iff`: exact penalty theorem guaranteeing that global
  minimizers of `f + λ g` coincide with constrained minimizers of `f` on `{x | g x = 0}` above the
  sharp gap threshold `(f x₀ - m) < λ * δ`.
* `PaperLib.Optimization.isAssignmentMatrix_iff_existsUnique_perm`,
  `PaperLib.Optimization.assignmentPenalty_eq_zero_iff`,
  `PaperLib.Optimization.two_le_assignmentPenalty_of_not`,
  `PaperLib.Optimization.eval_assignmentPenaltyQUBO`: bijection between binary assignment matrices
  and permutations, sharp minimum infeasible penalty gap `2`, and exact QUBO realization.
* `PaperLib.Optimization.minEigenval_diagHamiltonian`,
  `PaperLib.Optimization.rayleighQuot_diagHamiltonian_eq_minEigenval_iff`,
  `PaperLib.Optimization.minEigenval_ising_eq_inf_qubo`: ground energy and ground-state support
  characterization of diagonal optimization and Ising Hamiltonians.

## References

* E. Boros and P. L. Hammer, *Pseudo-Boolean optimization*, Discrete Applied Mathematics 123
  (2002), 155–225, doi:10.1016/S0166-218X(01)00341-9.
* A. Lucas, *Ising formulations of many NP problems*, Frontiers in Physics 2 (2014), 5,
  doi:10.3389/fphy.2014.00005.
* G. Kochenberger, J.-K. Hao, F. Glover, M. Lewis, Z. Lü, H. Wang, and Y. Wang, *The unconstrained
  binary quadratic programming problem: a survey*, Journal of Combinatorial Optimization 28 (2014),
  58–81, doi:10.1007/s10878-014-9734-0.
* Vladimir Vargas-Calderón, Nicolas Parra-A., Herbert Vinck-Posada, Fabio A. González,
  *Many-Qudit representation for the Travelling Salesman Problem Optimisation*, arXiv:2102.13298
  (2021) (source licensed under CC BY 4.0).

## Tags

QUBO, Ising model, binary optimization, penalty method, permutation matrix, ground state
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PaperLib.Optimization

universe u v

/-! ### 1. Binary `{0, 1}` and Ising spin `{-1, 1}` encodings -/

section BoolEncodings

/-- Embeds a Boolean value into `{0, 1}` in a semiring `R` (`false ↦ 0`, `true ↦ 1`). -/
def boolBit {R : Type v} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

@[simp]
theorem boolBit_false {R : Type v} [Zero R] [One R] : (boolBit false : R) = 0 := by
  rfl

@[simp]
theorem boolBit_true {R : Type v} [Zero R] [One R] : (boolBit true : R) = 1 := by
  rfl

/-- Every embedded Boolean bit is idempotent (`z * z = z`). -/
@[simp]
theorem boolBit_mul_self {R : Type v} [MulZeroOneClass R] (b : Bool) :
    (boolBit b : R) * boolBit b = boolBit b := by
  cases b <;> simp

/-- Every embedded Boolean bit satisfies `z ^ 2 = z`. -/
@[simp]
theorem boolBit_sq {R : Type v} [MonoidWithZero R] (b : Bool) :
    (boolBit b : R) ^ 2 = boolBit b := by
  cases b <;> simp

/-- Natural-number cast commutes with `boolBit`. -/
@[simp, norm_cast]
theorem cast_boolBit_nat {R : Type v} [AddMonoidWithOne R] (b : Bool) :
    ((boolBit b : ℕ) : R) = boolBit b := by
  cases b <;> simp

/-- A ring homomorphism preserves `boolBit`. -/
theorem map_boolBit {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (b : Bool) :
    f (boolBit b) = boolBit b := by
  cases b <;> simp

/-- An embedded Boolean bit is nonnegative in an ordered semiring. -/
theorem boolBit_nonneg {R : Type v} [Semiring R] [PartialOrder R] [IsOrderedRing R] (b : Bool) :
    (0 : R) ≤ boolBit b := by
  cases b <;> simp

/-- An embedded Boolean bit is at most `1` in an ordered semiring. -/
theorem boolBit_le_one {R : Type v} [Semiring R] [PartialOrder R] [IsOrderedRing R] (b : Bool) :
    (boolBit b : R) ≤ 1 := by
  cases b <;> simp

/-- Embeds a Boolean value as an Ising spin in `{-1, 1}` (`false ↦ -1`, `true ↦ 1`). -/
def boolSpin {R : Type v} [One R] [Neg R] (b : Bool) : R :=
  if b then 1 else -1

@[simp]
theorem boolSpin_false {R : Type v} [One R] [Neg R] : (boolSpin false : R) = -1 := by
  rfl

@[simp]
theorem boolSpin_true {R : Type v} [One R] [Neg R] : (boolSpin true : R) = 1 := by
  rfl

/-- Affine spin-to-bit relation `σ = 2 z - 1`. -/
theorem boolSpin_eq_two_mul_boolBit_sub_one {R : Type v} [Ring R] (b : Bool) :
    (boolSpin b : R) = 2 * boolBit b - 1 := by
  cases b <;> norm_num

/-- Inverse affine relation `2 z = σ + 1`. -/
theorem two_mul_boolBit_eq_boolSpin_add_one {R : Type v} [Ring R] (b : Bool) :
    2 * (boolBit b : R) = boolSpin b + 1 := by
  cases b <;> norm_num

/-- Inverse relation `z = (σ + 1) / 2` over a field of characteristic distinct from `2`. -/
theorem boolBit_eq_boolSpin_add_one_div_two {R : Type v} [Field R] [CharZero R] (b : Bool) :
    (boolBit b : R) = (boolSpin b + 1) / 2 := by
  cases b <;> norm_num

/-- Every Ising spin squares to `1` (`σ * σ = 1`). -/
@[simp]
theorem boolSpin_mul_self {R : Type v} [Ring R] (b : Bool) :
    (boolSpin b : R) * boolSpin b = 1 := by
  cases b <;> simp

/-- Every Ising spin satisfies `σ ^ 2 = 1`. -/
@[simp]
theorem boolSpin_sq {R : Type v} [Ring R] (b : Bool) :
    (boolSpin b : R) ^ 2 = 1 := by
  cases b <;> simp

end BoolEncodings

/-! ### 2. Quadratic unconstrained binary optimization (QUBO) -/

/-- A quadratic unconstrained binary optimization (QUBO) objective on binary variables indexed by
`ι` with coefficients in `R`, representing `∑ i j, quad i j * z_i * z_j + ∑ i, lin i * z_i + const`.
-/
@[ext]
structure QUBO (ι : Type u) (R : Type v) where
  /-- Quadratic interaction matrix `Q_{i,j}`. -/
  quad : Matrix ι ι R
  /-- Linear bias coefficients `c_i`. -/
  lin : ι → R
  /-- Constant energy offset `c₀`. -/
  const : R

namespace QUBO

section Algebra

variable {ι : Type u} {R : Type v}

instance [Zero R] : Zero (QUBO ι R) :=
  ⟨⟨0, 0, 0⟩⟩

instance [Zero R] : Inhabited (QUBO ι R) :=
  ⟨0⟩

instance [Add R] : Add (QUBO ι R) :=
  ⟨fun P Q ↦ ⟨P.quad + Q.quad, P.lin + Q.lin, P.const + Q.const⟩⟩

instance [Neg R] : Neg (QUBO ι R) :=
  ⟨fun Q ↦ ⟨-Q.quad, -Q.lin, -Q.const⟩⟩

instance [Sub R] : Sub (QUBO ι R) :=
  ⟨fun P Q ↦ ⟨P.quad - Q.quad, P.lin - Q.lin, P.const - Q.const⟩⟩

instance {S : Type*} [SMul S R] : SMul S (QUBO ι R) :=
  ⟨fun a Q ↦ ⟨a • Q.quad, a • Q.lin, a • Q.const⟩⟩

@[simp] theorem zero_quad [Zero R] : (0 : QUBO ι R).quad = 0 := by rfl

@[simp] theorem zero_lin [Zero R] : (0 : QUBO ι R).lin = 0 := by rfl

@[simp] theorem zero_const [Zero R] : (0 : QUBO ι R).const = 0 := by rfl

@[simp] theorem add_quad [Add R] (P Q : QUBO ι R) : (P + Q).quad = P.quad + Q.quad := by rfl

@[simp] theorem add_lin [Add R] (P Q : QUBO ι R) : (P + Q).lin = P.lin + Q.lin := by rfl

@[simp] theorem add_const [Add R] (P Q : QUBO ι R) : (P + Q).const = P.const + Q.const := by rfl

@[simp] theorem smul_quad {S : Type*} [SMul S R] (a : S) (Q : QUBO ι R) :
    (a • Q).quad = a • Q.quad := by rfl

@[simp] theorem smul_lin {S : Type*} [SMul S R] (a : S) (Q : QUBO ι R) :
    (a • Q).lin = a • Q.lin := by rfl

@[simp] theorem smul_const {S : Type*} [SMul S R] (a : S) (Q : QUBO ι R) :
    (a • Q).const = a • Q.const := by rfl

/-- Evaluates a QUBO objective at a binary assignment `z : ι → Bool`. -/
def eval [Fintype ι] [CommSemiring R] (Q : QUBO ι R) (z : ι → Bool) : R :=
  (∑ i, ∑ j, Q.quad i j * boolBit (z i) * boolBit (z j)) +
    (∑ i, Q.lin i * boolBit (z i)) + Q.const

/-- Evaluates a homogeneous zero-linear zero-constant QUBO objective `⟨Q, 0, 0⟩`. -/
theorem eval_mk_zero [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) (z : ι → Bool) :
    (QUBO.mk M 0 0).eval z = ∑ i, ∑ j, M i j * boolBit (z i) * boolBit (z j) := by
  simp [eval]

@[simp]
theorem eval_zero [Fintype ι] [CommSemiring R] (z : ι → Bool) :
    (0 : QUBO ι R).eval z = 0 := by
  simp [eval]

@[simp]
theorem eval_add [Fintype ι] [CommSemiring R] (P Q : QUBO ι R) (z : ι → Bool) :
    (P + Q).eval z = P.eval z + Q.eval z := by
  simp only [eval, add_quad, Matrix.add_apply, add_lin, Pi.add_apply, add_const, add_mul,
    Finset.sum_add_distrib]
  ring

@[simp]
theorem eval_smul [Fintype ι] [CommSemiring R] (a : R) (Q : QUBO ι R) (z : ι → Bool) :
    (a • Q).eval z = a * Q.eval z := by
  simp only [eval, smul_quad, Matrix.smul_apply, smul_lin, Pi.smul_apply, smul_const, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Extracts the diagonal of `Q.quad` into `Q.lin` using `z_i ^ 2 = z_i`, producing a zero-diagonal
quadratic matrix with identical objective values. -/
def extractDiag [DecidableEq ι] [Add R] [Zero R] (Q : QUBO ι R) : QUBO ι R where
  quad := Matrix.of fun i j ↦ if i = j then 0 else Q.quad i j
  lin i := Q.lin i + Q.quad i i
  const := Q.const

@[simp]
theorem extractDiag_quad_diag [DecidableEq ι] [Add R] [Zero R] (Q : QUBO ι R) (i : ι) :
    Q.extractDiag.quad i i = 0 := by
  simp [extractDiag]

theorem extractDiag_quad_offDiag [DecidableEq ι] [Add R] [Zero R] (Q : QUBO ι R) {i j : ι}
    (hij : i ≠ j) : Q.extractDiag.quad i j = Q.quad i j := by
  simp [extractDiag, hij]

/-- Extracting the diagonal preserves the QUBO objective at every binary assignment. -/
@[simp]
theorem eval_extractDiag [Fintype ι] [DecidableEq ι] [CommSemiring R] (Q : QUBO ι R)
    (z : ι → Bool) : Q.extractDiag.eval z = Q.eval z := by
  have hrow : ∀ i : ι,
      (∑ j, Q.extractDiag.quad i j * boolBit (z i) * boolBit (z j)) +
          Q.quad i i * boolBit (z i) =
        ∑ j, Q.quad i j * boolBit (z i) * boolBit (z j) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ Q.quad i j * boolBit (z i) * boolBit (z j)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
        (fun j ↦ Q.extractDiag.quad i j * boolBit (z i) * boolBit (z j)) (Finset.mem_univ i),
      extractDiag_quad_diag, zero_mul, zero_mul, zero_add, add_comm]
    congr 1
    · rw [mul_assoc, boolBit_mul_self]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [extractDiag_quad_offDiag Q (Finset.ne_of_mem_erase hj).symm]
  simp only [eval, extractDiag, add_mul, Finset.sum_add_distrib]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ)
    fun i _ ↦ hrow i
  simp only [Finset.sum_add_distrib, extractDiag] at hsum
  calc
    (∑ x, ∑ j, (Matrix.of fun i j ↦ if i = j then 0 else Q.quad i j) x j *
          boolBit (z x) * boolBit (z j)) +
        ((∑ x, Q.lin x * boolBit (z x)) + ∑ x, Q.quad x x * boolBit (z x)) + Q.const
      = ((∑ x, ∑ j, (Matrix.of fun i j ↦ if i = j then 0 else Q.quad i j) x j *
            boolBit (z x) * boolBit (z j)) + ∑ x, Q.quad x x * boolBit (z x)) +
          (∑ x, Q.lin x * boolBit (z x)) + Q.const := by ring
    _ = (∑ i, ∑ j, Q.quad i j * boolBit (z i) * boolBit (z j)) +
          (∑ i, Q.lin i * boolBit (z i)) + Q.const := by rw [hsum]

/-- Absorbs the linear vector `Q.lin` into the diagonal of `Q.quad` using `z_i = z_i ^ 2`, yielding
a canonical homogeneous-plus-constant QUBO form `zᵀ Q' z + c₀`. -/
def absorbLinear [DecidableEq ι] [Add R] [Zero R] (Q : QUBO ι R) : QUBO ι R where
  quad := Q.quad + Matrix.diagonal Q.lin
  lin := 0
  const := Q.const

/-- Absorbing the linear vector into the diagonal preserves the QUBO objective pointwise. -/
@[simp]
theorem eval_absorbLinear [Fintype ι] [DecidableEq ι] [CommSemiring R] (Q : QUBO ι R)
    (z : ι → Bool) : Q.absorbLinear.eval z = Q.eval z := by
  have hdiag :
      ∑ i : ι, ∑ j : ι, Matrix.diagonal Q.lin i j * boolBit (z i) * boolBit (z j) =
        ∑ i : ι, Q.lin i * boolBit (z i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_assoc]
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [eval, absorbLinear, Matrix.add_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, add_mul, Finset.sum_add_distrib, hdiag]

/-- Symmetrizes the quadratic matrix of a QUBO via `Q ↦ (Q + Qᵀ) / 2`. -/
def symmetrize [Field R] (Q : QUBO ι R) : QUBO ι R where
  quad := Matrix.of fun i j ↦ (Q.quad i j + Q.quad j i) / 2
  lin := Q.lin
  const := Q.const

/-- The symmetrized quadratic matrix is symmetric. -/
theorem isSymm_symmetrize [Field R] (Q : QUBO ι R) : Q.symmetrize.quad.IsSymm := by
  ext i j
  simp [symmetrize, add_comm]

/-- Symmetrizing `Q.quad` leaves the QUBO objective unchanged at every binary assignment. -/
@[simp]
theorem eval_symmetrize [Fintype ι] [Field R] [CharZero R] (Q : QUBO ι R) (z : ι → Bool) :
    Q.symmetrize.eval z = Q.eval z := by
  have hquad :
      ∑ i : ι, ∑ j : ι, (Q.quad i j + Q.quad j i) / 2 * boolBit (z i) * boolBit (z j) =
        ∑ i : ι, ∑ j : ι, Q.quad i j * boolBit (z i) * boolBit (z j) := by
    have hswap :
        ∑ i : ι, ∑ j : ι, Q.quad j i * boolBit (z i) * boolBit (z j) =
          ∑ i : ι, ∑ j : ι, Q.quad i j * boolBit (z i) * boolBit (z j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsplit : ∀ i j : ι,
        (Q.quad i j + Q.quad j i) / 2 * boolBit (z i) * boolBit (z j) =
          (2 : R)⁻¹ * (Q.quad i j * boolBit (z i) * boolBit (z j)) +
            (2 : R)⁻¹ * (Q.quad j i * boolBit (z i) * boolBit (z j)) := by
      intro i j
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    set S := ∑ i : ι, ∑ j : ι, Q.quad i j * boolBit (z i) * boolBit (z j)
    field_simp
    ring
  simp [eval, symmetrize, hquad]

/-- The undirected interaction graph of a QUBO, joining distinct variables `i ≠ j` whose net
quadratic coupling `Q_{i,j} + Q_{j,i}` is nonzero. -/
def couplingGraph [AddCommMonoid R] (Q : QUBO ι R) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ Q.quad i j + Q.quad j i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem couplingGraph_adj [AddCommMonoid R] (Q : QUBO ι R) (i j : ι) :
    Q.couplingGraph.Adj i j ↔ i ≠ j ∧ Q.quad i j + Q.quad j i ≠ 0 := by
  rfl

@[simp]
theorem couplingGraph_extractDiag [DecidableEq ι] [AddCommMonoid R] (Q : QUBO ι R) :
    Q.extractDiag.couplingGraph = Q.couplingGraph := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [couplingGraph]
  · simp [couplingGraph, extractDiag, hij, Ne.symm hij]

end Algebra

end QUBO

/-! ### 3. Classical Ising spin models and exact QUBO–Ising correspondence -/

/-- A classical Ising spin-glass objective on spin variables indexed by `ι` with coefficients in
`R`, representing `∑ i j, coupling i j * σ_i * σ_j + ∑ i, field i * σ_i + const` where
`σ_i ∈ {-1, 1}`. -/
@[ext]
structure IsingForm (ι : Type u) (R : Type v) where
  /-- Pairwise spin-spin coupling matrix `J_{i,j}`. -/
  coupling : Matrix ι ι R
  /-- Local longitudinal field vector `h_i`. -/
  field : ι → R
  /-- Constant energy offset `E₀`. -/
  const : R

namespace IsingForm

variable {ι : Type u} {R : Type v}

instance [Zero R] : Zero (IsingForm ι R) :=
  ⟨⟨0, 0, 0⟩⟩

instance [Zero R] : Inhabited (IsingForm ι R) :=
  ⟨0⟩

/-- Evaluates an Ising model at a binary assignment `z : ι → Bool` via `σ_i = 2 z_i - 1 ∈ {-1, 1}`.
-/
def eval [Fintype ι] [CommRing R] (M : IsingForm ι R) (z : ι → Bool) : R :=
  (∑ i, ∑ j, M.coupling i j * boolSpin (z i) * boolSpin (z j)) +
    (∑ i, M.field i * boolSpin (z i)) + M.const

/-- The undirected qubit-qubit coupling graph of an Ising model, joining distinct spins `i ≠ j`
whose net bilinear interaction `J_{i,j} + J_{j,i}` is nonzero. -/
def couplingGraph [AddCommMonoid R] (M : IsingForm ι R) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ M.coupling i j + M.coupling j i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem couplingGraph_adj [AddCommMonoid R] (M : IsingForm ι R) (i j : ι) :
    M.couplingGraph.Adj i j ↔ i ≠ j ∧ M.coupling i j + M.coupling j i ≠ 0 := by
  rfl

/-- Translates an Ising model to an equivalent QUBO via the spin substitution `σ_i = 2 z_i - 1`. -/
def toQUBO [Fintype ι] [CommRing R] (M : IsingForm ι R) : QUBO ι R where
  quad := Matrix.of fun i j ↦ 4 * M.coupling i j
  lin i := 2 * M.field i - 2 * ∑ j, (M.coupling i j + M.coupling j i)
  const := M.const - (∑ i, M.field i) + ∑ i, ∑ j, M.coupling i j

/-- Evaluating `M.toQUBO` agrees identically with `M.eval` at every binary assignment. -/
@[simp]
theorem eval_toQUBO [Fintype ι] [CommRing R] (M : IsingForm ι R) (z : ι → Bool) :
    M.toQUBO.eval z = M.eval z := by
  simp only [eval, QUBO.eval, toQUBO, Matrix.of_apply, boolSpin_eq_two_mul_boolBit_sub_one]
  have hquad :
      ∑ i : ι, ∑ j : ι,
          M.coupling i j * (2 * boolBit (z i) - 1) * (2 * boolBit (z j) - 1) =
        (∑ i, ∑ j, 4 * M.coupling i j * boolBit (z i) * boolBit (z j)) -
          (∑ i, 2 * (∑ j, M.coupling i j) * boolBit (z i)) -
          (∑ i, 2 * (∑ j, M.coupling j i) * boolBit (z i)) +
          ∑ i, ∑ j, M.coupling i j := by
    have hexp : ∀ i j : ι,
        M.coupling i j * (2 * boolBit (z i) - 1) * (2 * boolBit (z j) - 1) =
          ((4 * M.coupling i j * boolBit (z i) * boolBit (z j) -
              2 * M.coupling i j * boolBit (z i)) -
            2 * M.coupling i j * boolBit (z j)) + M.coupling i j := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∀ i : ι,
        ∑ j : ι, 2 * M.coupling i j * boolBit (z i) =
          2 * (∑ j, M.coupling i j) * boolBit (z i) := by
      intro i
      rw [Finset.mul_sum, Finset.sum_mul]
    have h2 :
        ∑ i : ι, ∑ j : ι, 2 * M.coupling i j * boolBit (z j) =
          ∑ i : ι, 2 * (∑ j, M.coupling j i) * boolBit (z i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [h1, h2]
  have hlin :
      ∑ i : ι, M.field i * (2 * boolBit (z i) - 1) =
        (∑ i, 2 * M.field i * boolBit (z i)) - ∑ i, M.field i := by
    have hexp : ∀ i : ι,
        M.field i * (2 * boolBit (z i) - 1) = 2 * M.field i * boolBit (z i) - M.field i := by
      intro i; ring
    simp_rw [hexp, Finset.sum_sub_distrib]
  have hlin2 :
      ∑ i : ι, (2 * M.field i - 2 * ∑ j, (M.coupling i j + M.coupling j i)) * boolBit (z i) =
        (∑ i, 2 * M.field i * boolBit (z i)) -
          (∑ i, 2 * (∑ j, M.coupling i j) * boolBit (z i)) -
          ∑ i, 2 * (∑ j, M.coupling j i) * boolBit (z i) := by
    simp_rw [Finset.sum_add_distrib, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  rw [hquad, hlin, hlin2]
  ring

end IsingForm

namespace QUBO

variable {ι : Type u} {R : Type v}

/-- Translates a QUBO objective into a canonical zero-diagonal Ising model via `z_i = (σ_i + 1) / 2`
and `σ_i ^ 2 = 1`, with off-diagonal couplings `J_{i,j} = Q_{i,j} / 4`. -/
def toIsing [Fintype ι] [DecidableEq ι] [Field R] (Q : QUBO ι R) :
    IsingForm ι R :=
  let Q₀ := Q.extractDiag
  { coupling := Matrix.of fun i j ↦ Q₀.quad i j / 4
    field := fun i ↦ Q₀.lin i / 2 + (∑ j, (Q₀.quad i j + Q₀.quad j i)) / 4
    const := Q₀.const + (∑ i, Q₀.lin i) / 2 + (∑ i, ∑ j, Q₀.quad i j) / 4 }

@[simp]
theorem toIsing_coupling_diag [Fintype ι] [DecidableEq ι] [Field R] (Q : QUBO ι R)
    (i : ι) : Q.toIsing.coupling i i = 0 := by
  simp [toIsing]

theorem toIsing_coupling_offDiag [Fintype ι] [DecidableEq ι] [Field R] (Q : QUBO ι R)
    {i j : ι} (hij : i ≠ j) : Q.toIsing.coupling i j = Q.quad i j / 4 := by
  simp [toIsing, extractDiag, hij]

/-- Evaluating `Q.toIsing` reproduces `Q.eval` identically at every binary configuration. -/
@[simp]
theorem eval_toIsing [Fintype ι] [DecidableEq ι] [Field R] [CharZero R] (Q : QUBO ι R)
    (z : ι → Bool) : Q.toIsing.eval z = Q.eval z := by
  rw [← Q.eval_extractDiag z]
  set Q₀ := Q.extractDiag
  change IsingForm.eval
    { coupling := Matrix.of fun i j ↦ Q₀.quad i j / 4
      field := fun i ↦ Q₀.lin i / 2 + (∑ j, (Q₀.quad i j + Q₀.quad j i)) / 4
      const := Q₀.const + (∑ i, Q₀.lin i) / 2 + (∑ i, ∑ j, Q₀.quad i j) / 4 } z = Q₀.eval z
  rw [← IsingForm.eval_toQUBO]
  have hfour : ∀ i j : ι, 4 * (Q₀.quad i j / 4) = Q₀.quad i j := by
    intro i j; ring
  have hlin : ∀ i : ι,
      2 * (Q₀.lin i / 2 + (∑ j, (Q₀.quad i j + Q₀.quad j i)) / 4) -
          2 * ∑ j, (Q₀.quad i j / 4 + Q₀.quad j i / 4) = Q₀.lin i := by
    intro i
    have hs : ∑ j, (Q₀.quad i j / 4 + Q₀.quad j i / 4) =
        (∑ j, (Q₀.quad i j + Q₀.quad j i)) / 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs]
    ring
  have hconst :
      Q₀.const + (∑ i, Q₀.lin i) / 2 + (∑ i, ∑ j, Q₀.quad i j) / 4 -
          (∑ i, (Q₀.lin i / 2 + (∑ j, (Q₀.quad i j + Q₀.quad j i)) / 4)) +
          (∑ i, ∑ j, Q₀.quad i j / 4) = Q₀.const := by
    have hs1 : ∑ i, Q₀.lin i / 2 = (∑ i, Q₀.lin i) / 2 := (Finset.sum_div _ _ _).symm
    have hs2 : ∑ i, ∑ j, Q₀.quad i j / 4 = (∑ i, ∑ j, Q₀.quad i j) / 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_div _ _ _).symm
    have hs3 :
        ∑ i, (∑ j, (Q₀.quad i j + Q₀.quad j i)) / 4 =
          2 * ((∑ i, ∑ j, Q₀.quad i j) / 4) := by
      rw [← Finset.sum_div]
      simp_rw [Finset.sum_add_distrib]
      have hsw : (∑ x : ι, ∑ y : ι, Q₀.quad y x) = ∑ x : ι, ∑ y : ι, Q₀.quad x y :=
        Finset.sum_comm
      rw [hsw]
      ring
    rw [Finset.sum_add_distrib, hs1, hs2, hs3]
    ring
  simp only [QUBO.eval, IsingForm.toQUBO, Matrix.of_apply, hfour, hlin, hconst]

/-- The QUBO-to-Ising translation preserves the exact undirected qubit-qubit coupling graph. -/
@[simp]
theorem couplingGraph_toIsing [Fintype ι] [DecidableEq ι] [Field R] [CharZero R] (Q : QUBO ι R) :
    Q.toIsing.couplingGraph = Q.couplingGraph := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [IsingForm.couplingGraph, couplingGraph]
  · simp only [IsingForm.couplingGraph_adj, couplingGraph_adj, ne_eq, hij, not_false_eq_true,
      true_and, toIsing_coupling_offDiag Q hij, toIsing_coupling_offDiag Q (Ne.symm hij)]
    rw [show Q.quad i j / 4 + Q.quad j i / 4 = (Q.quad i j + Q.quad j i) / 4 by ring]
    exact div_ne_zero_iff.trans (and_iff_left (by norm_num : (4 : R) ≠ 0))

/-- Global minimizers of `Q.toIsing` coincide with global minimizers of `Q`. -/
theorem toIsing_minimizer_iff [Fintype ι] [DecidableEq ι] [Field R] [CharZero R] [PartialOrder R]
    (Q : QUBO ι R) (z : ι → Bool) :
    (∀ z', Q.toIsing.eval z ≤ Q.toIsing.eval z') ↔ ∀ z', Q.eval z ≤ Q.eval z' := by
  simp only [eval_toIsing]

end QUBO

/-! ### 4. Exact penalty theorem for constrained finite optimization -/

section ExactPenalty

variable {X : Type u}

/-- If a penalty function `g : X → ℝ` vanishes at a feasible point `x₀` and is bounded below by
`δ` on all infeasible points where `f ≥ m`, then for every multiplier `lam ≥ 0` with
`f x₀ - m < lam * δ`, every infeasible point has strictly larger penalized cost than `x₀`. -/
theorem penalty_strict_lt_of_infeasible {f g : X → ℝ} {x₀ x : X} {δ m lam : ℝ}
    (hx₀ : g x₀ = 0) (hgap : ∀ y, g y ≠ 0 → δ ≤ g y)
    (hlow : ∀ y, g y ≠ 0 → m ≤ f y) (hlam0 : 0 ≤ lam) (hlam : f x₀ - m < lam * δ) (hx : g x ≠ 0) :
    f x₀ + lam * g x₀ < f x + lam * g x := by
  have hmul : lam * δ ≤ lam * g x := mul_le_mul_of_nonneg_left (hgap x hx) hlam0
  have hf : m ≤ f x := hlow x hx
  rw [hx₀, mul_zero, add_zero]
  linarith

/-- Exact penalty feasibility: under a positive penalty gap `δ` and `0 ≤ lam` with
`f x₀ - m < lam * δ`, every global minimizer of `f + lam * g` is feasible (`g x = 0`). -/
theorem penalty_minimizer_feasible {f g : X → ℝ} {x₀ x : X} {δ m lam : ℝ}
    (hx₀ : g x₀ = 0) (hgap : ∀ y, g y ≠ 0 → δ ≤ g y)
    (hlow : ∀ y, g y ≠ 0 → m ≤ f y) (hlam0 : 0 ≤ lam) (hlam : f x₀ - m < lam * δ)
    (hmin : ∀ y, f x + lam * g x ≤ f y + lam * g y) : g x = 0 := by
  by_contra hx
  have hg : δ ≤ g x := hgap x hx
  have hf : m ≤ f x := hlow x hx
  have hmul : lam * δ ≤ lam * g x := mul_le_mul_of_nonneg_left hg hlam0
  have hle := hmin x₀
  rw [hx₀, mul_zero, add_zero] at hle
  linarith

/-- Exact penalty equivalence: above the gap threshold, `x` is a global minimizer of `f + lam * g`
if and only if `x` is feasible (`g x = 0`) and minimizes `f` over all feasible configurations. -/
theorem penalty_minimizer_iff {f g : X → ℝ} {x₀ : X} {δ m lam : ℝ}
    (hx₀ : g x₀ = 0) (hgap : ∀ y, g y ≠ 0 → δ ≤ g y)
    (hlow : ∀ y, g y ≠ 0 → m ≤ f y) (hlam0 : 0 ≤ lam) (hlam : f x₀ - m < lam * δ) (x : X) :
    (∀ y, f x + lam * g x ≤ f y + lam * g y) ↔
      g x = 0 ∧ ∀ y, g y = 0 → f x ≤ f y := by
  constructor
  · intro hmin
    have hgx : g x = 0 := penalty_minimizer_feasible hx₀ hgap hlow hlam0 hlam hmin
    refine ⟨hgx, fun y hgy ↦ ?_⟩
    have h := hmin y
    rw [hgx, hgy, mul_zero, add_zero, add_zero] at h
    exact h
  · rintro ⟨hgx, hopt⟩ y
    rw [hgx, mul_zero, add_zero]
    by_cases hgy : g y = 0
    · rw [hgy, mul_zero, add_zero]
      exact hopt y hgy
    · have hfx : f x ≤ f x₀ := hopt x₀ hx₀
      have hg : δ ≤ g y := hgap y hgy
      have hf : m ≤ f y := hlow y hgy
      have hmul : lam * δ ≤ lam * g y := mul_le_mul_of_nonneg_left hg hlam0
      linarith

end ExactPenalty

/-! ### 5. One-hot assignment (permutation) matrices and sharp penalty gap -/

section Assignment

variable {α : Type u}

/-- The one-hot binary assignment matrix of a permutation `π : Equiv.Perm α`, placing `true` at
entry `(i, j)` precisely when `π j = i` (item `i` assigned to slot `j`). -/
def permOneHot [DecidableEq α] (π : Equiv.Perm α) : Matrix α α Bool :=
  Matrix.of fun i j ↦ decide (π j = i)

@[simp]
theorem permOneHot_apply [DecidableEq α] (π : Equiv.Perm α) (i j : α) :
    permOneHot π i j = decide (π j = i) := by
  rfl

theorem boolBit_permOneHot [DecidableEq α] {R : Type v} [Zero R] [One R] (π : Equiv.Perm α)
    (i j : α) : (boolBit (permOneHot π i j) : R) = if π j = i then 1 else 0 := by
  by_cases h : π j = i <;> simp [h]

/-- `permOneHot` is injective: distinct permutations determine distinct binary matrices. -/
theorem permOneHot_injective [DecidableEq α] : Function.Injective (permOneHot (α := α)) := by
  intro π₁ π₂ h
  ext j
  have h1 : permOneHot π₁ (π₁ j) j = true := by simp
  rw [h] at h1
  exact (of_decide_eq_true h1).symm

/-- Two-way one-hot assignment constraint on a binary matrix `z : Matrix α α Bool`: every column
and every row contains exactly one `true` entry. -/
def IsAssignmentMatrix [Fintype α] (z : Matrix α α Bool) : Prop :=
  (∀ j, ∑ i, (boolBit (z i j) : ℕ) = 1) ∧ ∀ i, ∑ j, (boolBit (z i j) : ℕ) = 1

/-- Every permutation one-hot matrix satisfies `IsAssignmentMatrix`. -/
theorem isAssignmentMatrix_permOneHot [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    IsAssignmentMatrix (permOneHot π) := by
  constructor
  · intro j
    rw [Finset.sum_eq_single (π j)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i
    rw [Finset.sum_eq_single (π.symm i)]
    · simp
    · intro j _ hj
      have : π j ≠ i := fun h ↦ hj ((Equiv.eq_symm_apply π).mpr h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma existsUnique_true_of_sum_eq_one [Fintype α] {f : α → Bool}
    (h : ∑ x, (boolBit (f x) : ℕ) = 1) : ∃! x, f x = true := by
  classical
  have hcard : (Finset.univ.filter fun x ↦ f x = true).card = 1 := by
    rw [Finset.card_filter]
    convert h using 2 with x
    cases f x <;> rfl
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  refine ⟨a, ?_, fun y hy ↦ ?_⟩
  · have : a ∈ Finset.univ.filter (fun x ↦ f x = true) := ha ▸ Finset.mem_singleton_self a
    exact (Finset.mem_filter.mp this).2
  · have : y ∈ Finset.univ.filter (fun x ↦ f x = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    rw [ha] at this
    exact Finset.mem_singleton.mp this

/-- A binary matrix satisfies `IsAssignmentMatrix` if and only if it is the one-hot matrix of a
unique permutation `π : Equiv.Perm α`. -/
theorem isAssignmentMatrix_iff_existsUnique_perm [Fintype α] [DecidableEq α]
    (z : Matrix α α Bool) :
    IsAssignmentMatrix z ↔ ∃! π : Equiv.Perm α, z = permOneHot π := by
  constructor
  · rintro ⟨hcol, hrow⟩
    have hcu : ∀ j, ∃! i, z i j = true := fun j ↦ existsUnique_true_of_sum_eq_one (hcol j)
    have hru : ∀ i, ∃! j, z i j = true := fun i ↦ existsUnique_true_of_sum_eq_one (hrow i)
    let toF : α → α := fun j ↦ (hcu j).choose
    let invF : α → α := fun i ↦ (hru i).choose
    have hto : ∀ j, z (toF j) j = true := fun j ↦ (hcu j).choose_spec.1
    have hinv : ∀ i, z i (invF i) = true := fun i ↦ (hru i).choose_spec.1
    let π : Equiv.Perm α :=
      { toFun := toF
        invFun := invF
        left_inv := fun j ↦ ((hru (toF j)).choose_spec.2 j (hto j)).symm
        right_inv := fun i ↦ ((hcu (invF i)).choose_spec.2 i (hinv i)).symm }
    have hz : z = permOneHot π := by
      ext i j
      by_cases h : z i j = true
      · have hi : π j = i := ((hcu j).choose_spec.2 i h).symm
        simp [h, hi]
      · have hne : π j ≠ i := fun heq ↦ h (heq ▸ hto j)
        cases hzij : z i j
        · simp [hne]
        · exact absurd hzij h
    exact ⟨π, hz, fun π' hπ' ↦ permOneHot_injective (hπ'.symm.trans hz)⟩
  · rintro ⟨π, rfl, _⟩
    exact isAssignmentMatrix_permOneHot π

/-- Explicit bijection between permutations of `α` and valid binary assignment matrices on `α`. -/
noncomputable def permEquivAssignmentMatrix [Fintype α] [DecidableEq α] :
    Equiv.Perm α ≃ {z : Matrix α α Bool // IsAssignmentMatrix z} :=
  Equiv.ofBijective
    (fun π ↦ ⟨permOneHot π, isAssignmentMatrix_permOneHot π⟩)
    ⟨fun _ _ h ↦ permOneHot_injective (Subtype.ext_iff.mp h), fun ⟨z, hz⟩ ↦ by
      obtain ⟨π, rfl, _⟩ := (isAssignmentMatrix_iff_existsUnique_perm z).mp hz
      exact ⟨π, rfl⟩⟩

/-- Two-way quadratic assignment penalty
`∑ j, (∑ i, z_{i,j} - 1)^2 + ∑ i, (∑ j, z_{i,j} - 1)^2` enforcing one-hot columns and rows. -/
def assignmentPenalty [Fintype α] (z : Matrix α α Bool) : ℝ :=
  (∑ j, ((∑ i, (boolBit (z i j) : ℝ)) - 1) ^ 2) +
    ∑ i, ((∑ j, (boolBit (z i j) : ℝ)) - 1) ^ 2

/-- Column-sum plus row-sum decomposition of `assignmentPenalty z`. -/
theorem assignmentPenalty_eq_col_add_row [Fintype α] (z : Matrix α α Bool) :
    assignmentPenalty z =
      (∑ j, ((∑ i, (boolBit (z i j) : ℝ)) - 1) ^ 2) +
        ∑ i, ((∑ j, (boolBit (z i j) : ℝ)) - 1) ^ 2 := by
  rfl

/-- The quadratic assignment penalty is everywhere nonnegative. -/
theorem assignmentPenalty_nonneg [Fintype α] (z : Matrix α α Bool) :
    0 ≤ assignmentPenalty z :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma nat_sum_eq_one_iff_real_sub_one_sq {s : ℕ} :
    ((s : ℝ) - 1) ^ 2 = 0 ↔ s = 1 := by
  rw [sq_eq_zero_iff, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- The quadratic assignment penalty vanishes if and only if `z` is a valid assignment matrix. -/
theorem assignmentPenalty_eq_zero_iff [Fintype α] (z : Matrix α α Bool) :
    assignmentPenalty z = 0 ↔ IsAssignmentMatrix z := by
  unfold assignmentPenalty IsAssignmentMatrix
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  have hcol : ∀ j : α,
      ((∑ i, (boolBit (z i j) : ℝ)) - 1) ^ 2 = 0 ↔ ∑ i, (boolBit (z i j) : ℕ) = 1 := by
    intro j
    simp_rw [← cast_boolBit_nat (R := ℝ), ← Nat.cast_sum]
    exact nat_sum_eq_one_iff_real_sub_one_sq
  have hrow : ∀ i : α,
      ((∑ j, (boolBit (z i j) : ℝ)) - 1) ^ 2 = 0 ↔ ∑ j, (boolBit (z i j) : ℕ) = 1 := by
    intro i
    simp_rw [← cast_boolBit_nat (R := ℝ), ← Nat.cast_sum]
    exact nat_sum_eq_one_iff_real_sub_one_sq
  simp [hcol, hrow]

@[simp]
theorem assignmentPenalty_permOneHot [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    assignmentPenalty (permOneHot π) = 0 :=
  (assignmentPenalty_eq_zero_iff _).mpr (isAssignmentMatrix_permOneHot π)

private lemma nat_sum_sq_sub_one_ge_two_of_sum_eq [Fintype α] {r : α → ℕ}
    (hsum : ∑ i, r i = Fintype.card α) (hne : ¬∀ i, r i = 1) :
    2 ≤ ∑ i, ((r i : ℤ) ^ 2 - 2 * (r i : ℤ) + 1) := by
  classical
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  have hex2 : ∃ i₁ ≠ i₀, r i₁ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsplit : ∑ i : α, r i = r i₀ + ∑ i ∈ Finset.univ.erase i₀, r i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, r i = Fintype.card α - 1 := by
      calc
        ∑ i ∈ Finset.univ.erase i₀, r i = ∑ _i ∈ Finset.univ.erase i₀, 1 :=
          Finset.sum_congr rfl fun i hi ↦ hall i (Finset.ne_of_mem_erase hi)
        _ = (Finset.univ.erase i₀).card := by simp
        _ = Fintype.card α - 1 := Finset.card_erase_of_mem (Finset.mem_univ i₀)
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨i₀⟩
    omega
  obtain ⟨i₁, h10, hi₁⟩ := hex2
  have hterm : ∀ k : ℕ, 0 ≤ (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 := fun k ↦ by
    have : (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 = ((k : ℤ) - 1) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hone : ∀ k : ℕ, k ≠ 1 → 1 ≤ (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 := fun k hk ↦ by
    have hne1 : (k : ℤ) - 1 ≠ 0 := by omega
    have hsq : 1 ≤ ((k : ℤ) - 1) ^ 2 := by
      have habs : 1 ≤ |(k : ℤ) - 1| := Int.one_le_abs hne1
      nlinarith [sq_abs ((k : ℤ) - 1)]
    linarith
  have hsub : ({i₀, i₁} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  calc
    (2 : ℤ) = 1 + 1 := rfl
    _ ≤ ((r i₀ : ℤ) ^ 2 - 2 * r i₀ + 1) + ((r i₁ : ℤ) ^ 2 - 2 * r i₁ + 1) :=
      add_le_add (hone _ hi₀) (hone _ hi₁)
    _ = ∑ i ∈ ({i₀, i₁} : Finset α), ((r i : ℤ) ^ 2 - 2 * r i + 1) := by
      rw [Finset.sum_pair h10.symm]
    _ ≤ ∑ i : α, ((r i : ℤ) ^ 2 - 2 * r i + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hterm (r i)

/-- **Sharp infeasible assignment penalty gap**: every binary matrix `z` failing the two-way
one-hot assignment constraint incurs penalty `assignmentPenalty z ≥ 2`. -/
theorem two_le_assignmentPenalty_of_not [Fintype α] {z : Matrix α α Bool}
    (hz : ¬IsAssignmentMatrix z) : 2 ≤ assignmentPenalty z := by
  let c : α → ℕ := fun j ↦ ∑ i, (boolBit (z i j) : ℕ)
  let r : α → ℕ := fun i ↦ ∑ j, (boolBit (z i j) : ℕ)
  let penZ : (α → ℕ) → ℤ := fun f ↦ ∑ x, ((f x : ℤ) - 1) ^ 2
  have hcast : assignmentPenalty z = ((penZ c + penZ r : ℤ) : ℝ) := by
    unfold assignmentPenalty penZ c r
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by
        congr 2; exact Finset.sum_congr rfl fun i _ ↦ by cases z i j <;> simp
    · refine Finset.sum_congr rfl fun i _ ↦ by
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ by cases z i j <;> simp
  suffices hZ : (2 : ℤ) ≤ penZ c + penZ r by
    rw [hcast]
    exact_mod_cast hZ
  have hnonneg : ∀ f : α → ℕ, 0 ≤ penZ f := fun f ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hone : ∀ f : α → ℕ, (¬∀ x, f x = 1) → 1 ≤ penZ f := by
    intro f hf
    push Not at hf
    obtain ⟨x₀, hx₀⟩ := hf
    have h1 : (1 : ℤ) ≤ ((f x₀ : ℤ) - 1) ^ 2 := by
      have habs : (1 : ℤ) ≤ |(f x₀ : ℤ) - 1| := Int.one_le_abs (by omega)
      nlinarith [sq_abs ((f x₀ : ℤ) - 1)]
    exact le_trans h1 (Finset.single_le_sum (fun x _ ↦ sq_nonneg ((f x : ℤ) - 1))
      (Finset.mem_univ x₀))
  have htot : ∑ j, c j = ∑ i, r i := Finset.sum_comm
  by_cases hc : ∀ j, c j = 1
  · have hr : ¬∀ i, r i = 1 := fun hr ↦ hz ⟨hc, hr⟩
    have hrsum : ∑ i, r i = Fintype.card α := by
      rw [← htot]
      simp [hc]
    have h2 := nat_sum_sq_sub_one_ge_two_of_sum_eq hrsum hr
    have heq : penZ r = ∑ i, ((r i : ℤ) ^ 2 - 2 * (r i : ℤ) + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hnonneg c, heq]
  · by_cases hr : ∀ i, r i = 1
    · have hcsum : ∑ j, c j = Fintype.card α := by
        rw [htot]
        simp [hr]
      have h2 := nat_sum_sq_sub_one_ge_two_of_sum_eq hcsum hc
      have heq : penZ c = ∑ j, ((c j : ℤ) ^ 2 - 2 * (c j : ℤ) + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [hnonneg r, heq]
    · linarith [hone c hc, hone r hr]

/-- Canonical QUBO representation of `assignmentPenalty` on variables `α × α` (`(i, j)` encoding
entry `z i j`), with zero-diagonal quadratic matrix pairing distinct entries in the same row or
same column. -/
def assignmentPenaltyQUBO (α : Type u) [Fintype α] [DecidableEq α] : QUBO (α × α) ℝ where
  quad := Matrix.of fun u v ↦
    (if u.2 = v.2 ∧ u.1 ≠ v.1 then (1 : ℝ) else 0) +
      if u.1 = v.1 ∧ u.2 ≠ v.2 then (1 : ℝ) else 0
  lin _ := -2
  const := 2 * (Fintype.card α : ℝ)

@[simp]
theorem assignmentPenaltyQUBO_quad_apply [Fintype α] [DecidableEq α] (u v : α × α) :
    (assignmentPenaltyQUBO α).quad u v =
      (if u.2 = v.2 ∧ u.1 ≠ v.1 then (1 : ℝ) else 0) +
        if u.1 = v.1 ∧ u.2 ≠ v.2 then (1 : ℝ) else 0 := by
  rfl

private lemma expand_oneHot_sq [Fintype α] [DecidableEq α] (f : α → Bool) :
    ((∑ x, (boolBit (f x) : ℝ)) - 1) ^ 2 =
      (∑ x, ∑ y, (if x ≠ y then (1 : ℝ) else 0) * boolBit (f x) * boolBit (f y)) -
        (∑ x, boolBit (f x)) + 1 := by
  have hsq :
      (∑ x, (boolBit (f x) : ℝ)) ^ 2 =
        (∑ x, ∑ y, (if x ≠ y then (1 : ℝ) else 0) * boolBit (f x) * boolBit (f y)) +
          ∑ x, boolBit (f x) := by
    rw [sq, Finset.sum_mul_sum]
    have hrow : ∀ x : α,
        ∑ y, (boolBit (f x) : ℝ) * boolBit (f y) =
          (∑ y, (if x ≠ y then (1 : ℝ) else 0) * boolBit (f x) * boolBit (f y)) +
            boolBit (f x) := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), boolBit_mul_self, add_comm]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      simp [hne]
    simp_rw [hrow, Finset.sum_add_distrib]
  linarith [show ((∑ x, (boolBit (f x) : ℝ)) - 1) ^ 2 =
    (∑ x, (boolBit (f x) : ℝ)) ^ 2 - 2 * (∑ x, (boolBit (f x) : ℝ)) + 1 by ring]

/-- Evaluating `assignmentPenaltyQUBO α` on `Function.uncurry z` equals `assignmentPenalty z`. -/
@[simp]
theorem eval_assignmentPenaltyQUBO [Fintype α] [DecidableEq α] (z : Matrix α α Bool) :
    (assignmentPenaltyQUBO α).eval (Function.uncurry z) = assignmentPenalty z := by
  unfold assignmentPenalty assignmentPenaltyQUBO QUBO.eval
  have hunc : ∀ a b : α, Function.uncurry z (a, b) = z a b := fun _ _ ↦ rfl
  simp only [Matrix.of_apply, Fintype.sum_prod_type, hunc]
  have hcol :
      ∑ j : α, ((∑ i : α, (boolBit (z i j) : ℝ)) - 1) ^ 2 =
        (∑ i, ∑ j, ∑ i', ∑ j',
            (if j = j' ∧ i ≠ i' then (1 : ℝ) else 0) * boolBit (z i j) * boolBit (z i' j')) -
          (∑ i, ∑ j, (boolBit (z i j) : ℝ)) + Fintype.card α := by
    simp_rw [expand_oneHot_sq (fun i ↦ z i _), Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ j : α, ∑ i : α, ∑ i' : α,
            (if i ≠ i' then (1 : ℝ) else 0) * boolBit (z i j) * boolBit (z i' j) =
          ∑ i : α, ∑ j : α, ∑ i' : α, ∑ j' : α,
            (if j = j' ∧ i ≠ i' then (1 : ℝ) else 0) * boolBit (z i j) * boolBit (z i' j') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : ∑ j : α, ∑ i : α, (boolBit (z i j) : ℝ) = ∑ i, ∑ j, boolBit (z i j) :=
      Finset.sum_comm
    have h3 : ∑ _j : α, (1 : ℝ) = Fintype.card α := by simp
    rw [h1, h2, h3]
  have hrow :
      ∑ i : α, ((∑ j : α, (boolBit (z i j) : ℝ)) - 1) ^ 2 =
        (∑ i, ∑ j, ∑ i', ∑ j',
            (if i = i' ∧ j ≠ j' then (1 : ℝ) else 0) * boolBit (z i j) * boolBit (z i' j')) -
          (∑ i, ∑ j, (boolBit (z i j) : ℝ)) + Fintype.card α := by
    simp_rw [expand_oneHot_sq (fun j ↦ z _ j), Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ i : α, ∑ j : α, ∑ j' : α,
            (if j ≠ j' then (1 : ℝ) else 0) * boolBit (z i j) * boolBit (z i j') =
          ∑ i : α, ∑ j : α, ∑ i' : α, ∑ j' : α,
            (if i = i' ∧ j ≠ j' then (1 : ℝ) else 0) * boolBit (z i j) * boolBit (z i' j') := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h3 : ∑ _i : α, (1 : ℝ) = Fintype.card α := by simp
    rw [h1, h3]
  rw [hcol, hrow]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hlin :
      ∑ i : α, ∑ j : α, (-2 : ℝ) * boolBit (z i j) =
        -(2 * ∑ i : α, ∑ j : α, (boolBit (z i j) : ℝ)) := by
    simp_rw [show ∀ x : ℝ, (-2 : ℝ) * x = -(2 * x) from fun x ↦ by ring, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  rw [hlin]
  ring

end Assignment

/-! ### 6. Diagonal quantum optimization Hamiltonians and ground-state principle -/

section DiagHamiltonian

variable {X : Type u} [DecidableEq X]

/-- The diagonal complex Hamiltonian matrix `diag(E)` associated with a real classical energy
landscape `E : X → ℝ`, acting on `EuclideanSpace ℂ X`. -/
def diagHamiltonian (E : X → ℝ) : Matrix X X ℂ :=
  Matrix.diagonal fun x ↦ (E x : ℂ)

@[simp]
theorem diagHamiltonian_apply_same (E : X → ℝ) (x : X) :
    diagHamiltonian E x x = (E x : ℂ) := by
  simp [diagHamiltonian]

theorem diagHamiltonian_apply_ne (E : X → ℝ) {x y : X} (hxy : x ≠ y) :
    diagHamiltonian E x y = 0 := by
  simp [diagHamiltonian, hxy]

/-- Every diagonal Hamiltonian associated with a real energy landscape is Hermitian. -/
theorem isHermitian_diagHamiltonian (E : X → ℝ) : (diagHamiltonian E).IsHermitian := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [diagHamiltonian]
  · simp [diagHamiltonian, hxy, Ne.symm hxy]

variable [Fintype X]

private lemma toEuclideanLin_ofLp_apply (M : Matrix X X ℂ) (v : EuclideanSpace ℂ X) (x : X) :
    (M.toEuclideanLin v).ofLp x = ∑ y : X, M x y * v.ofLp y := by
  rfl

/-- Action of `diagHamiltonian E` on a computational basis state `EuclideanSpace.single x 1`. -/
theorem diagHamiltonian_toEuclideanLin_single (E : X → ℝ) (x : X) :
    (diagHamiltonian E).toEuclideanLin (EuclideanSpace.single x 1) =
      (E x : ℂ) • EuclideanSpace.single x 1 := by
  ext y
  rw [toEuclideanLin_ofLp_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [diagHamiltonian]
  · simp [diagHamiltonian, hyx]

/-- Expectation value of `diagHamiltonian E` on any state vector `ψ : EuclideanSpace ℂ X`:
`⟪ψ, H ψ⟫_ℂ = ∑ x, ‖ψ_x‖² E(x)`. -/
theorem inner_diagHamiltonian (E : X → ℝ) (ψ : EuclideanSpace ℂ X) :
    ⟪ψ, (diagHamiltonian E).toEuclideanLin ψ⟫_ℂ =
      ∑ x : X, ((‖ψ.ofLp x‖ ^ 2 * E x : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have happ : ((diagHamiltonian E).toEuclideanLin ψ).ofLp x = (E x : ℂ) * ψ.ofLp x := by
    rw [toEuclideanLin_ofLp_apply, Finset.sum_eq_single x]
    · simp [diagHamiltonian]
    · intro y _ hyx; simp [diagHamiltonian, hyx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [happ, RCLike.inner_apply, mul_assoc, Complex.mul_conj', Complex.ofReal_mul,
    Complex.ofReal_pow, mul_comm]

/-- Real part of the expectation value of `diagHamiltonian E`: `Re ⟪ψ, H ψ⟫_ℂ = ∑ x, ‖ψ_x‖² E(x)`.
-/
theorem re_inner_diagHamiltonian (E : X → ℝ) (ψ : EuclideanSpace ℂ X) :
    RCLike.re ⟪ψ, (diagHamiltonian E).toEuclideanLin ψ⟫_ℂ =
      ∑ x : X, ‖ψ.ofLp x‖ ^ 2 * E x := by
  change (⟪ψ, (diagHamiltonian E).toEuclideanLin ψ⟫_ℂ).re = _
  rw [inner_diagHamiltonian, Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Complex.ofReal_re _

/-- Rayleigh quotient of `diagHamiltonian E` at a computational basis state equals `E x`. -/
@[simp]
theorem rayleighQuot_diagHamiltonian_single (E : X → ℝ) (x : X) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_diagHamiltonian E)
        (EuclideanSpace.single x 1) = E x := by
  have hnorm : ‖(EuclideanSpace.single x 1 : EuclideanSpace ℂ X)‖ = 1 := by
    simp [PiLp.norm_single]
  rw [PaperLib.Matrix.IsHermitian.rayleighQuot_of_norm_eq_one _ hnorm,
    re_inner_diagHamiltonian, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Ground energy of a diagonal optimization Hamiltonian**: the minimum eigenvalue of
`diagHamiltonian E` equals the classical minimum `min_{x ∈ X} E(x)`. -/
theorem minEigenval_diagHamiltonian [Nonempty X] (E : X → ℝ) :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_diagHamiltonian E) =
      Finset.univ.inf' Finset.univ_nonempty E := by
  set E₀ := Finset.univ.inf' Finset.univ_nonempty E
  apply le_antisymm
  · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty E
    have hne : (EuclideanSpace.single x₀ 1 : EuclideanSpace ℂ X) ≠ 0 := by
      intro h
      have := congr_fun (congr_arg WithLp.ofLp h) x₀
      simp at this
    calc
      PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_diagHamiltonian E)
        ≤ PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_diagHamiltonian E)
            (EuclideanSpace.single x₀ 1) :=
          PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot _ hne
      _ = E x₀ := rayleighQuot_diagHamiltonian_single E x₀
      _ = E₀ := hx₀.symm
  · obtain ⟨v, hv1, _, hvq⟩ :=
      PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval
        (isHermitian_diagHamiltonian E)
    rw [← hvq, PaperLib.Matrix.IsHermitian.rayleighQuot_of_norm_eq_one _ hv1,
      re_inner_diagHamiltonian]
    have hsum : ∑ x : X, ‖v.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hv1, one_pow]
    calc
      E₀ = 1 * E₀ := (one_mul E₀).symm
      _ = (∑ x : X, ‖v.ofLp x‖ ^ 2) * E₀ := by rw [hsum]
      _ = ∑ x : X, ‖v.ofLp x‖ ^ 2 * E₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ x : X, ‖v.ofLp x‖ ^ 2 * E x :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le E (Finset.mem_univ x)) (sq_nonneg _)

/-- **Ground-state support characterization**: a nonzero quantum state `ψ` attains the ground energy
of `diagHamiltonian E` if and only if its support in the computational basis consists exclusively of
classical global minimizers of `E`. -/
theorem rayleighQuot_diagHamiltonian_eq_minEigenval_iff [Nonempty X] (E : X → ℝ)
    {ψ : EuclideanSpace ℂ X} (hψ : ψ ≠ 0) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_diagHamiltonian E) ψ =
        PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_diagHamiltonian E) ↔
      ∀ x : X, ψ.ofLp x ≠ 0 → E x = Finset.univ.inf' Finset.univ_nonempty E := by
  set E₀ := Finset.univ.inf' Finset.univ_nonempty E
  have hnorm2 : 0 < ‖ψ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hψ) 2
  have hdiff :
      RCLike.re ⟪ψ, (diagHamiltonian E).toEuclideanLin ψ⟫_ℂ - E₀ * ‖ψ‖ ^ 2 =
        ∑ x : X, ‖ψ.ofLp x‖ ^ 2 * (E x - E₀) := by
    rw [re_inner_diagHamiltonian, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [minEigenval_diagHamiltonian, PaperLib.Matrix.IsHermitian.rayleighQuot_def,
    div_eq_iff (ne_of_gt hnorm2), ← sub_eq_zero, hdiff,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Finset.inf'_le E (Finset.mem_univ x)))]
  refine forall_congr' fun x ↦ ?_
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact or_iff_not_imp_left

/-- Diagonal quantum Hamiltonian of a real QUBO objective on `EuclideanSpace ℂ (ι → Bool)`. -/
def QUBO.hamiltonian {ι : Type u} [Fintype ι] (Q : QUBO ι ℝ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  diagHamiltonian Q.eval

/-- Diagonal quantum Ising Hamiltonian of a real Ising model on `EuclideanSpace ℂ (ι → Bool)`. -/
def IsingForm.hamiltonian {ι : Type u} [Fintype ι] (M : IsingForm ι ℝ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  diagHamiltonian M.eval

/-- `M.hamiltonian` is the diagonal matrix of the Ising energy landscape `M.eval`. -/
theorem IsingForm.hamiltonian_eq_diagHamiltonian {ι : Type u} [Fintype ι] (M : IsingForm ι ℝ) :
    M.hamiltonian = diagHamiltonian M.eval := by
  rfl

/-- Every real Ising form induces a Hermitian diagonal Hamiltonian. -/
theorem IsingForm.isHermitian_hamiltonian {ι : Type u} [Fintype ι] (M : IsingForm ι ℝ) :
    M.hamiltonian.IsHermitian :=
  isHermitian_diagHamiltonian M.eval

/-- The Ising Hamiltonian of `Q.toIsing` equals `Q.hamiltonian` identically as a matrix. -/
@[simp]
theorem QUBO.hamiltonian_toIsing {ι : Type u} [Fintype ι] [DecidableEq ι] (Q : QUBO ι ℝ) :
    Q.toIsing.hamiltonian = Q.hamiltonian := by
  ext z z'
  by_cases h : z = z'
  · subst h; simp [IsingForm.hamiltonian, QUBO.hamiltonian]
  · simp [IsingForm.hamiltonian, QUBO.hamiltonian, diagHamiltonian_apply_ne _ h]

/-- The ground energy of the Ising Hamiltonian `Q.toIsing.hamiltonian` equals the minimum QUBO
objective value over all binary assignments `z : ι → Bool`. -/
theorem minEigenval_ising_eq_inf_qubo {ι : Type u} [Fintype ι] [DecidableEq ι] (Q : QUBO ι ℝ) :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_diagHamiltonian Q.toIsing.eval) =
      Finset.univ.inf' Finset.univ_nonempty Q.eval := by
  rw [minEigenval_diagHamiltonian]
  congr 1
  ext z
  exact Q.eval_toIsing z

/-! ### Private non-vacuity sanity checks -/

private theorem nonvacuity_qubo_ising_fin_two :
    ∃ Q : QUBO (Fin 2) ℝ,
      Q.toIsing.couplingGraph.Adj 0 1 ∧
      PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_diagHamiltonian Q.toIsing.eval) =
        -1 := by
  refine ⟨⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0, fun _ ↦ -1, 0⟩, ?_, ?_⟩
  · simp [QUBO.couplingGraph_toIsing, QUBO.couplingGraph_adj]
  · rw [minEigenval_ising_eq_inf_qubo]
    apply le_antisymm
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ fun i : Fin 2 ↦ i == 0)) ?_
      simp [QUBO.eval, Fin.sum_univ_two]
    · refine Finset.le_inf' _ _ fun z _ ↦ ?_
      simp only [QUBO.eval, Fin.sum_univ_two, Matrix.of_apply]
      cases z 0 <;> cases z 1 <;> norm_num

end DiagHamiltonian

end PaperLib.Optimization
