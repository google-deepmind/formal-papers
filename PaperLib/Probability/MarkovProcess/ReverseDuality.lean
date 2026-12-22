module

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Reverse Markov Duality, Generator Hamiltonians, and Irreducible CTMC Ergodicity

Reverse operator duality for continuous-time Markov processes on finite state spaces,
time-reversed generator correspondences, invariant subspaces of generator Hamiltonians, and
standard Lean axioms irreducibility-based ergodicity for finite-state continuous-time Markov chains:

1. **Reverse Markov duality and measure evolution**: `ProbabilityTheory.IsReverseDualOperator`
   ($R W = Q^{\mathsf{T}} R$), `ProbabilityTheory.IsReverseDualFamily`, transpose symmetry, bridge
   to conventional duality `ProbabilityTheory.IsDualOperator` under time reversal via
   `Matrix.reversedGenerator`, power and matrix-exponential transfer, general reverse-dual measure
   evolution `ProbabilityTheory.vecMul_exp_smul_eq_of_isReverseDualOperator`, reversible
   intertwining `ProbabilityTheory.intertwine_of_isReversibleMeasure_of_isReverseDualOperator`, and
   reversible measure evolution `ProbabilityTheory.vecMul_exp_smul_eq_of_isReversibleMeasure`.
2. **Generator Hamiltonians and invariant subspaces**: `Matrix.generatorHamiltonian`
   ($H = -W^{\mathsf{T}}$), stationarity as zero-eigenvector condition, reverse duality and
   intertwining in Hamiltonian form, and finite-dimensional `H`-invariant subspaces spanned by
   dual measure families (`Module.finrank_span_le`).
3. **Irreducible finite-state CTMC ergodicity**: uniformization primitivity
   `Matrix.IsMarkovGenerator.isPrimitive_uniformizedChain_of_isIrreducible` from
   `Matrix.offDiagPart` irreducibility, Perron–Frobenius existence and uniqueness of a strictly
   positive stationary distribution
   `Matrix.IsMarkovGenerator.existsUnique_stationary_isProbDist_of_isIrreducible`, continuous-time
   total-variation and pointwise convergence to equilibrium, and asymptotic convergence along
   reverse-dual measure families.

## Main declarations

* `ProbabilityTheory.IsReverseDualOperator`, `ProbabilityTheory.IsReverseDualFamily`,
  `ProbabilityTheory.isReverseDualOperator_transpose_iff`,
  `ProbabilityTheory.isReverseDualOperator_iff_isDualOperator_transpose`,
  `ProbabilityTheory.IsReverseDualOperator.pow`, `ProbabilityTheory.IsReverseDualOperator.exp_smul`,
  `ProbabilityTheory.IsReverseDualFamily.exp_smul`.
* `Matrix.reversedGenerator`, `Matrix.isMarkovGenerator_reversedGenerator`,
  `ProbabilityTheory.isReverseDualOperator_iff_isDualOperator_reversedGenerator`.
* `ProbabilityTheory.vecMul_eq_sum_of_isReverseDualOperator`,
  `ProbabilityTheory.vecMul_exp_smul_eq_of_isReverseDualOperator`,
  `ProbabilityTheory.intertwine_of_isReversibleMeasure_of_isReverseDualOperator`,
  `ProbabilityTheory.IsReversibleMeasure.exp_smul`,
  `ProbabilityTheory.vecMul_exp_smul_eq_of_isIntertwined`,
  `ProbabilityTheory.vecMul_exp_smul_eq_of_isReversibleMeasure`.
* `Matrix.generatorHamiltonian`, `Matrix.generatorHamiltonian_mulVec_eq_zero_iff`,
  `ProbabilityTheory.isReverseDualOperator_iff_generatorHamiltonian`,
  `ProbabilityTheory.intertwine_iff_generatorHamiltonian`,
  `Matrix.exp_neg_smul_generatorHamiltonian`,
  `Matrix.generatorHamiltonian_mulVec_mem_span_of_intertwine`,
  `Matrix.exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_intertwine`.
* `Matrix.IsMarkovGenerator.isPrimitive_uniformizedChain_of_isIrreducible`,
  `Matrix.IsMarkovGenerator.exists_pos_stationary_isProbDist_of_isIrreducible`,
  `Matrix.IsMarkovGenerator.eq_of_vecMul_eq_zero_of_isIrreducible`,
  `Matrix.IsMarkovGenerator.existsUnique_stationary_isProbDist_of_isIrreducible`,
  `Matrix.IsMarkovGenerator.pos_of_isStationary_isProbDist_of_isIrreducible`,
  `Matrix.IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_isIrreducible`,
  `Matrix.IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_isIrreducible`,
  `Matrix.IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_isIrreducible`,
  `ProbabilityTheory.IsReversibleMeasure.vecMul_eq_zero`,
  `ProbabilityTheory.tendsto_vecMul_exp_smul_of_isReversibleMeasure_of_tendsto`,
  `ProbabilityTheory.tendsto_vecMul_exp_smul_of_isIrreducible_of_isReversibleMeasure`.

## References

* Gunter M. Schütz, *A reverse duality for the ASEP with open boundaries*, arXiv:2211.02844
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix
open scoped Matrix Topology

/-! ### 1. Reverse duality, time-reversed generators, and measure evolution -/

namespace ProbabilityTheory

section ReverseDualityCore

variable {R X Y Time : Type*}

/-- An operator `Q : Matrix X X R` is reverse dual to `W : Matrix Y Y R` with respect to a duality
matrix `Rmat : Matrix X Y R` if `Rmat * W = Qᵀ * Rmat`. -/
def IsReverseDualOperator [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R] (Q : Matrix X X R)
    (W : Matrix Y Y R) (Rmat : Matrix X Y R) : Prop :=
  Rmat * W = Qᵀ * Rmat

/-- Unfolding equivalence for `ProbabilityTheory.IsReverseDualOperator`. -/
@[simp, grind =]
lemma isReverseDualOperator_iff [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R]
    (Q : Matrix X X R) (W : Matrix Y Y R) (Rmat : Matrix X Y R) :
    IsReverseDualOperator Q W Rmat ↔ Rmat * W = Qᵀ * Rmat := Iff.rfl

/-- Over a commutative semiring, reverse duality is mutual upon transposing the duality matrix. -/
theorem isReverseDualOperator_transpose_iff [Fintype X] [Fintype Y] [CommSemiring R]
    (Q : Matrix X X R) (W : Matrix Y Y R) (Rmat : Matrix X Y R) :
    IsReverseDualOperator W Q Rmatᵀ ↔ IsReverseDualOperator Q W Rmat := by
  rw [isReverseDualOperator_iff, isReverseDualOperator_iff]
  constructor <;> intro h <;>
    simpa [Matrix.transpose_mul] using (congrArg Matrix.transpose h).symm

/-- Reverse duality between `Q` and `W` via `Rmat` coincides with conventional duality between
`Qᵀ` and `Wᵀ` via `Rmat`. -/
theorem isReverseDualOperator_iff_isDualOperator_transpose [Fintype X] [Fintype Y]
    [CommSemiring R] (Q : Matrix X X R) (W : Matrix Y Y R) (Rmat : Matrix X Y R) :
    IsReverseDualOperator Q W Rmat ↔ IsDualOperator Qᵀ Wᵀ Rmat := by
  rw [isReverseDualOperator_iff, isDualOperator_iff, Matrix.transpose_transpose, eq_comm]

/-- A time-indexed family `P_Q : Time → Matrix X X R` is reverse dual to
`P_W : Time → Matrix Y Y R` with respect to `Rmat` if `IsReverseDualOperator (P_Q t) (P_W t) Rmat`
holds for every `t : Time`. -/
def IsReverseDualFamily [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R]
    (P_Q : Time → Matrix X X R) (P_W : Time → Matrix Y Y R) (Rmat : Matrix X Y R) : Prop :=
  ∀ t, IsReverseDualOperator (P_Q t) (P_W t) Rmat

/-- Unfolding equivalence for `ProbabilityTheory.IsReverseDualFamily`. -/
@[simp, grind =]
lemma isReverseDualFamily_iff [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R]
    (P_Q : Time → Matrix X X R) (P_W : Time → Matrix Y Y R) (Rmat : Matrix X Y R) :
    IsReverseDualFamily P_Q P_W Rmat ↔ ∀ t, IsReverseDualOperator (P_Q t) (P_W t) Rmat := Iff.rfl

/-- Reverse duality passes to all natural-number matrix powers. -/
theorem IsReverseDualOperator.pow [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [CommSemiring R] {Q : Matrix X X R} {W : Matrix Y Y R} {Rmat : Matrix X Y R}
    (hR : IsReverseDualOperator Q W Rmat) (n : ℕ) :
    IsReverseDualOperator (Q ^ n) (W ^ n) Rmat := by
  induction n with
  | zero => simp [isReverseDualOperator_iff]
  | succ n ih =>
    rw [isReverseDualOperator_iff, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hR,
      ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← pow_succ']

/-- Scaling both reverse-dual generators by the same scalar preserves reverse duality. -/
theorem IsReverseDualOperator.smul [Fintype X] [Fintype Y] [CommSemiring R]
    {Q : Matrix X X R} {W : Matrix Y Y R} {Rmat : Matrix X Y R}
    (hR : IsReverseDualOperator Q W Rmat) (c : R) :
    IsReverseDualOperator (c • Q) (c • W) Rmat := by
  rw [isReverseDualOperator_iff, Matrix.mul_smul, hR, Matrix.transpose_smul, Matrix.smul_mul]

/-- If `Q` is reverse dual to `W` with respect to `Rmat`, then `exp (t • Q)` is reverse dual to
`exp (t • W)` with respect to `Rmat` for every `t : ℝ`. -/
theorem IsReverseDualOperator.exp_smul [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {Rmat : Matrix X Y ℝ}
    (hR : IsReverseDualOperator Q W Rmat) (t : ℝ) :
    IsReverseDualOperator (NormedSpace.exp (t • Q)) (NormedSpace.exp (t • W)) Rmat := by
  rw [isReverseDualOperator_iff]
  let mulLeftR : Matrix Y Y ℝ →+ Matrix X Y ℝ :=
    ⟨⟨fun A ↦ Rmat * A, Matrix.mul_zero Rmat⟩, fun A B ↦ Matrix.mul_add Rmat A B⟩
  let mulRightR : Matrix X X ℝ →+ Matrix X Y ℝ :=
    ⟨⟨fun B ↦ B * Rmat, Matrix.zero_mul Rmat⟩, fun A B ↦ Matrix.add_mul A B Rmat⟩
  have hcontL : Continuous mulLeftR := continuous_pi fun x ↦ continuous_pi fun y ↦
    continuous_finsetSum univ fun k _ ↦ continuous_const.mul (continuous_apply_apply k y)
  have hcontR : Continuous mulRightR := continuous_pi fun x ↦ continuous_pi fun y ↦
    continuous_finsetSum univ fun k _ ↦ (continuous_apply_apply x k).mul continuous_const
  have hL : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (Rmat * (t • W) ^ n)))
      (Rmat * NormedSpace.exp (t • W)) := by
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • W)).map mulLeftR hcontL).congr_fun
      fun n ↦ ?_
    change _ = Rmat * ((n.factorial : ℝ)⁻¹ • (t • W) ^ n)
    rw [Matrix.mul_smul]
  have hRsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (((t • Q)ᵀ) ^ n * Rmat)))
      ((NormedSpace.exp (t • Q))ᵀ * Rmat) := by
    rw [← Matrix.exp_transpose]
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)ᵀ).map mulRightR hcontR).congr_fun
      fun n ↦ ?_
    change _ = ((n.factorial : ℝ)⁻¹ • ((t • Q)ᵀ) ^ n) * Rmat
    rw [Matrix.smul_mul]
  refine hL.unique (hRsum.congr_fun fun n ↦ ?_)
  have hpow := (hR.smul t).pow n
  rw [isReverseDualOperator_iff, Matrix.transpose_pow] at hpow
  rw [hpow]

/-- Continuous-time semigroup form of reverse duality. -/
theorem IsReverseDualFamily.exp_smul [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {Rmat : Matrix X Y ℝ}
    (hR : IsReverseDualOperator Q W Rmat) :
    IsReverseDualFamily (fun t : ℝ ↦ NormedSpace.exp (t • Q))
      (fun t : ℝ ↦ NormedSpace.exp (t • W)) Rmat :=
  fun t ↦ hR.exp_smul t

/-- Row-wise reverse-dual evolution over an arbitrary commutative semiring:
`(Rmat x) ᵥ* P_W = ∑ x', P_Q x' x • Rmat x'`. -/
theorem vecMul_eq_sum_of_isReverseDualOperator [Fintype X] [Fintype Y] [CommSemiring R]
    {P_Q : Matrix X X R} {P_W : Matrix Y Y R} {Rmat : Matrix X Y R}
    (hR : IsReverseDualOperator P_Q P_W Rmat) (x : X) :
    (Rmat x) ᵥ* P_W = ∑ x' : X, P_Q x' x • Rmat x' := by
  ext y
  have hent := congr_fun (congr_fun hR x) y
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hent
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using hent

/-- **Continuous-time reverse duality evolution for measure families**: if `Q` is reverse dual to
`W` with respect to `Rmat`, then starting from row `Rmat x` the time-`t` evolved distribution
under `W` is the linear combination `∑ x', (exp (t • Q)) x' x • Rmat x'`. -/
theorem vecMul_exp_smul_eq_of_isReverseDualOperator [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {Rmat : Matrix X Y ℝ}
    (hR : IsReverseDualOperator Q W Rmat) (x : X) (t : ℝ) :
    (Rmat x) ᵥ* NormedSpace.exp (t • W) = ∑ x' : X, NormedSpace.exp (t • Q) x' x • Rmat x' :=
  vecMul_eq_sum_of_isReverseDualOperator (hR.exp_smul t) x

/-- If `Q` has reversible measure `π` with nowhere-vanishing weights and is reverse dual to `W`
with respect to `(x, y) ↦ π x * μ x y`, then `μ` intertwines `W` and `Q`: `μ * W = Q * μ`. -/
theorem intertwine_of_isReversibleMeasure_of_isReverseDualOperator [Fintype X] [Fintype Y]
    [Field R] {Q : Matrix X X R} {W : Matrix Y Y R} {π : X → R} {μ : Matrix X Y R}
    (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hR : IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y)) :
    μ * W = Q * μ := by
  ext x y
  have hent := congr_fun (congr_fun hR x) y
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply] at hent
  have hleft : ∑ y' : Y, (π x * μ x y') * W y' y = π x * (μ * W) x y := by
    simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  have hright : ∑ x' : X, Q x' x * (π x' * μ x' y) = π x * (Q * μ) x y := by
    calc
      ∑ x' : X, Q x' x * (π x' * μ x' y)
          = ∑ x' : X, (π x' * Q x' x) * μ x' y := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_; ring
      _ = ∑ x' : X, (π x * Q x x') * μ x' y := by
            refine Finset.sum_congr rfl fun x' _ ↦ by rw [hrev x' x]
      _ = π x * ∑ x' : X, Q x x' * μ x' y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ ↦ by ring
      _ = π x * (Q * μ) x y := rfl
  rw [hleft, hright] at hent
  exact mul_left_cancel₀ (hπ x) hent

/-- Reversibility of a measure `π` for a generator `Q` transfers to `NormedSpace.exp (t • Q)`. -/
theorem IsReversibleMeasure.exp_smul [Fintype X] [DecidableEq X] {Q : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure Q π) (t : ℝ) :
    IsReversibleMeasure (NormedSpace.exp (t • Q)) π := by
  rw [isReversibleMeasure_iff_isSymm_diagonal_mul]
  open scoped Matrix.Norms.Operator in
  let hsym : (Matrix.diagonal π * Q).IsSymm :=
    (isReversibleMeasure_iff_isSymm_diagonal_mul Q π).mp hrev
  have hQpow (n : ℕ) : IsReversibleMeasure ((t • Q) ^ n) π := by
    have hst : IsReversibleMeasure (t • Q) π := fun x y ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination t * hrev x y
    exact hst.pow n
  let diagL : Matrix X X ℝ →+ Matrix X X ℝ :=
    ⟨⟨fun A ↦ Matrix.diagonal π * A, Matrix.mul_zero _⟩, fun _ _ ↦ Matrix.mul_add _ _ _⟩
  have hcont : Continuous diagL := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_finsetSum univ fun k _ ↦ continuous_const.mul (continuous_apply_apply k j)
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (Matrix.diagonal π * (t • Q) ^ n)))
      (Matrix.diagonal π * NormedSpace.exp (t • Q)) := by
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map diagL hcont).congr_fun
      fun n ↦ ?_
    change _ = Matrix.diagonal π * ((n.factorial : ℝ)⁻¹ • (t • Q) ^ n)
    rw [Matrix.mul_smul]
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  have hi : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (Matrix.diagonal π * (t • Q) ^ n) i j)
      ((Matrix.diagonal π * NormedSpace.exp (t • Q)) i j) := by
    let ev : Matrix X X ℝ →+ ℝ := ⟨⟨fun A ↦ A i j, rfl⟩, fun _ _ ↦ rfl⟩
    exact (hsum.map ev (continuous_apply_apply i j)).congr_fun fun _ ↦ rfl
  have hj : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (Matrix.diagonal π * (t • Q) ^ n) j i)
      ((Matrix.diagonal π * NormedSpace.exp (t • Q)) j i) := by
    let ev : Matrix X X ℝ →+ ℝ := ⟨⟨fun A ↦ A j i, rfl⟩, fun _ _ ↦ rfl⟩
    exact (hsum.map ev (continuous_apply_apply j i)).congr_fun fun _ ↦ rfl
  refine hj.unique (hi.congr_fun fun n ↦ ?_)
  have hn := (isReversibleMeasure_iff_isSymm_diagonal_mul ((t • Q) ^ n) π).mp (hQpow n)
  rw [hn.apply i j]

/-- Intertwining `μ * W = Q * μ` yields time-`t` measure evolution
`(μ x) ᵥ* exp (t • W) = ∑ x', (exp (t • Q)) x x' • μ x'`. -/
theorem vecMul_exp_smul_eq_of_isIntertwined [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {μ : Matrix X Y ℝ} (hInt : μ * W = Q * μ)
    (x : X) (t : ℝ) :
    (μ x) ᵥ* NormedSpace.exp (t • W) = ∑ x' : X, NormedSpace.exp (t • Q) x x' • μ x' := by
  have hpow (n : ℕ) : μ * (t • W) ^ n = (t • Q) ^ n * μ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsc : μ * (t • W) = (t • Q) * μ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hInt]
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hsc, ← Matrix.mul_assoc, ← pow_succ]
  let mulL : Matrix Y Y ℝ →+ Matrix X Y ℝ :=
    ⟨⟨fun A ↦ μ * A, Matrix.mul_zero μ⟩, fun _ _ ↦ Matrix.mul_add μ _ _⟩
  let mulR : Matrix X X ℝ →+ Matrix X Y ℝ :=
    ⟨⟨fun B ↦ B * μ, Matrix.zero_mul μ⟩, fun _ _ ↦ Matrix.add_mul _ _ μ⟩
  have hcontL : Continuous mulL := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_finsetSum univ fun k _ ↦ continuous_const.mul (continuous_apply_apply k j)
  have hcontR : Continuous mulR := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_finsetSum univ fun k _ ↦ (continuous_apply_apply i k).mul continuous_const
  have hsL : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (μ * (t • W) ^ n))
      (μ * NormedSpace.exp (t • W)) := by
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • W)).map mulL hcontL).congr_fun
      fun n ↦ ?_
    change _ = μ * ((n.factorial : ℝ)⁻¹ • (t • W) ^ n)
    rw [Matrix.mul_smul]
  have hsR : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((t • Q) ^ n * μ))
      (NormedSpace.exp (t • Q) * μ) := by
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map mulR hcontR).congr_fun
      fun n ↦ ?_
    change _ = ((n.factorial : ℝ)⁻¹ • (t • Q) ^ n) * μ
    rw [Matrix.smul_mul]
  have hmat : μ * NormedSpace.exp (t • W) = NormedSpace.exp (t • Q) * μ :=
    hsL.unique (hsR.congr_fun fun n ↦ by rw [hpow n])
  ext y
  have hent := congr_fun (congr_fun hmat x) y
  simp only [Matrix.mul_apply] at hent
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using hent

/-- **Continuous-time reverse duality evolution under reversibility**: if `Q` has a
nowhere-vanishing reversible measure `π` and is reverse dual to `W` with respect to
`(x, y) ↦ π x * μ x y`, then `(μ x) ᵥ* exp (t • W) = ∑ x', (exp (t • Q)) x x' • μ x'`. -/
theorem vecMul_exp_smul_eq_of_isReversibleMeasure [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {π : X → ℝ} {μ : Matrix X Y ℝ}
    (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hR : IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y)) (x : X) (t : ℝ) :
    (μ x) ᵥ* NormedSpace.exp (t • W) = ∑ x' : X, NormedSpace.exp (t • Q) x x' • μ x' :=
  vecMul_exp_smul_eq_of_isIntertwined
    (intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrev hπ hR) x t

end ReverseDualityCore

end ProbabilityTheory

/-! ### 2. Time-reversed generators and quantum Hamiltonians -/

namespace Matrix

section ReversedGenerator

variable {S R : Type*}

/-- The time-reversed generator associated with `W` and positive weights `π`:
entry `(i, j)` is `(π i)⁻¹ * W j i * π j`. -/
def reversedGenerator [Inv R] [Mul R] (W : Matrix S S R) (π : S → R) : Matrix S S R :=
  Matrix.of fun i j ↦ (π i)⁻¹ * W j i * π j

/-- Definitional expansion of `Matrix.reversedGenerator`. -/
lemma reversedGenerator_def [Inv R] [Mul R] (W : Matrix S S R) (π : S → R) :
    W.reversedGenerator π = Matrix.of fun i j ↦ (π i)⁻¹ * W j i * π j := rfl

/-- Entrywise evaluation of `Matrix.reversedGenerator`. -/
@[simp, grind =]
lemma reversedGenerator_apply [Inv R] [Mul R] (W : Matrix S S R) (π : S → R) (i j : S) :
    W.reversedGenerator π i j = (π i)⁻¹ * W j i * π j := rfl

/-- Diagonal-conjugation identity `W.reversedGenerator π = diag (π⁻¹) * Wᵀ * diag π`. -/
theorem reversedGenerator_eq_diagonal_mul [Fintype S] [DecidableEq S] [Semiring R] [Inv R]
    (W : Matrix S S R) (π : S → R) :
    W.reversedGenerator π = Matrix.diagonal (fun i ↦ (π i)⁻¹) * Wᵀ * Matrix.diagonal π := by
  ext i j
  simp [reversedGenerator_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The time-reversed matrix of a Markov generator with respect to a strictly positive stationary
weight vector is again a Markov generator. -/
theorem isMarkovGenerator_reversedGenerator [Fintype S] {W : Matrix S S ℝ}
    (hW : W.IsMarkovGenerator) {π : S → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_stat : π ᵥ* W = 0) :
    (W.reversedGenerator π).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [reversedGenerator_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hπ_pos i).le) (hW.offDiag hij.symm))
      (hπ_pos j).le
  · simp only [reversedGenerator_apply]
    calc
      ∑ j : S, (π i)⁻¹ * W j i * π j
          = (π i)⁻¹ * ∑ j : S, π j * W j i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (π i)⁻¹ * (π ᵥ* W) i := rfl
      _ = 0 := by rw [hπ_stat, Pi.zero_apply, mul_zero]

end ReversedGenerator

end Matrix

namespace ProbabilityTheory

/-- Over a field, reverse duality between `Q` and `W` via `Rmat` coincides with conventional
duality between the time-reversed generators `W.reversedGenerator π_W` and `Q.reversedGenerator π_Q`
with respect to `(y, x) ↦ (π_W y)⁻¹ * Rmat x y * (π_Q x)⁻¹`. -/
theorem isReverseDualOperator_iff_isDualOperator_reversedGenerator {R X Y : Type*}
    [Fintype X] [Fintype Y] [Field R] {Q : Matrix X X R} {W : Matrix Y Y R}
    {Rmat : Matrix X Y R} {π_Q : X → R} {π_W : Y → R}
    (hπQ : ∀ x, π_Q x ≠ 0) (hπW : ∀ y, π_W y ≠ 0) :
    IsReverseDualOperator Q W Rmat ↔
      IsDualOperator (W.reversedGenerator π_W) (Q.reversedGenerator π_Q)
        (Matrix.of fun y x ↦ (π_W y)⁻¹ * Rmat x y * (π_Q x)⁻¹) := by
  rw [isReverseDualOperator_iff, isDualOperator_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  constructor
  · intro h y x
    have hent := h x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hent
    simp only [Matrix.mul_apply, Matrix.reversedGenerator_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    calc
      ∑ y' : Y, ((π_W y)⁻¹ * W y' y * π_W y') * ((π_W y')⁻¹ * Rmat x y' * (π_Q x)⁻¹)
          = (π_W y)⁻¹ * (∑ y' : Y, Rmat x y' * W y' y) * (π_Q x)⁻¹ := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              calc
                ((π_W y)⁻¹ * W y' y * π_W y') * ((π_W y')⁻¹ * Rmat x y' * (π_Q x)⁻¹)
                    = (π_W y)⁻¹ * (Rmat x y' * W y' y) * (π_Q x)⁻¹ * (π_W y' * (π_W y')⁻¹) := by
                        ring
                _ = (π_W y)⁻¹ * (Rmat x y' * W y' y) * (π_Q x)⁻¹ := by
                        rw [mul_inv_cancel₀ (hπW y'), mul_one]
      _ = (π_W y)⁻¹ * (∑ x' : X, Q x' x * Rmat x' y) * (π_Q x)⁻¹ := by rw [hent]
      _ = ∑ x' : X, ((π_W y)⁻¹ * Rmat x' y * (π_Q x')⁻¹) * ((π_Q x)⁻¹ * Q x' x * π_Q x') := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              calc
                (π_W y)⁻¹ * (Q x' x * Rmat x' y) * (π_Q x)⁻¹
                    = (π_W y)⁻¹ * (Q x' x * Rmat x' y) * (π_Q x)⁻¹ * ((π_Q x')⁻¹ * π_Q x') := by
                        rw [inv_mul_cancel₀ (hπQ x'), mul_one]
                _ = ((π_W y)⁻¹ * Rmat x' y * (π_Q x')⁻¹) * ((π_Q x)⁻¹ * Q x' x * π_Q x') := by
                        ring
  · intro h x y
    have hent := h y x
    simp only [Matrix.mul_apply, Matrix.reversedGenerator_apply, Matrix.transpose_apply,
      Matrix.of_apply] at hent
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hL :
        ∑ y' : Y, ((π_W y)⁻¹ * W y' y * π_W y') * ((π_W y')⁻¹ * Rmat x y' * (π_Q x)⁻¹) =
          (π_W y)⁻¹ * (∑ y' : Y, Rmat x y' * W y' y) * (π_Q x)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      calc
        ((π_W y)⁻¹ * W y' y * π_W y') * ((π_W y')⁻¹ * Rmat x y' * (π_Q x)⁻¹)
            = (π_W y)⁻¹ * (Rmat x y' * W y' y) * (π_Q x)⁻¹ * (π_W y' * (π_W y')⁻¹) := by ring
        _ = (π_W y)⁻¹ * (Rmat x y' * W y' y) * (π_Q x)⁻¹ := by
              rw [mul_inv_cancel₀ (hπW y'), mul_one]
    have hR :
        ∑ x' : X, ((π_W y)⁻¹ * Rmat x' y * (π_Q x')⁻¹) * ((π_Q x)⁻¹ * Q x' x * π_Q x') =
          (π_W y)⁻¹ * (∑ x' : X, Q x' x * Rmat x' y) * (π_Q x)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      calc
        ((π_W y)⁻¹ * Rmat x' y * (π_Q x')⁻¹) * ((π_Q x)⁻¹ * Q x' x * π_Q x')
            = (π_W y)⁻¹ * (Q x' x * Rmat x' y) * (π_Q x)⁻¹ * ((π_Q x')⁻¹ * π_Q x') := by ring
        _ = (π_W y)⁻¹ * (Q x' x * Rmat x' y) * (π_Q x)⁻¹ := by
              rw [inv_mul_cancel₀ (hπQ x'), mul_one]
    rw [hL, hR] at hent
    exact mul_left_cancel₀ (inv_ne_zero (hπW y)) (mul_right_cancel₀ (inv_ne_zero (hπQ x)) hent)

end ProbabilityTheory

namespace Matrix

section Hamiltonian

variable {S R X Y : Type*}

/-- Quantum spin-chain Hamiltonian `H = -Wᵀ` associated with a Markov generator `W`. -/
def generatorHamiltonian [Neg R] (W : Matrix S S R) : Matrix S S R := -Wᵀ

/-- Definitional expansion of `Matrix.generatorHamiltonian`. -/
lemma generatorHamiltonian_def [Neg R] (W : Matrix S S R) :
    W.generatorHamiltonian = -Wᵀ := rfl

/-- Entrywise evaluation of `Matrix.generatorHamiltonian`. -/
@[simp, grind =]
lemma generatorHamiltonian_apply [Neg R] (W : Matrix S S R) (i j : S) :
    W.generatorHamiltonian i j = -W j i := rfl

/-- Stationarity `π ᵥ* W = 0` holds if and only if `π` is a zero right-eigenvector of
`W.generatorHamiltonian`. -/
theorem generatorHamiltonian_mulVec_eq_zero_iff [Fintype S] [CommRing R] (W : Matrix S S R)
    (π : S → R) : W.generatorHamiltonian *ᵥ π = 0 ↔ π ᵥ* W = 0 := by
  rw [generatorHamiltonian_def, Matrix.neg_mulVec, neg_eq_zero, Matrix.mulVec_transpose]

/-- Exponential identity `NormedSpace.exp (-t • W.generatorHamiltonian) = (exp (t • W))ᵀ`. -/
theorem exp_neg_smul_generatorHamiltonian [Fintype S] [DecidableEq S] (W : Matrix S S ℝ) (t : ℝ) :
    NormedSpace.exp (-t • W.generatorHamiltonian) = (NormedSpace.exp (t • W))ᵀ := by
  rw [generatorHamiltonian_def, smul_neg, neg_smul, neg_neg, ← Matrix.transpose_smul,
    Matrix.exp_transpose]

/-- If `μ * W = Q * μ`, then the span of the rows of `μ` is invariant under
`W.generatorHamiltonian`. -/
theorem generatorHamiltonian_mulVec_mem_span_of_intertwine [Fintype X] [Fintype Y]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {μ : Matrix X Y ℝ} (hInt : μ * W = Q * μ)
    {v : Y → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range fun x : X ↦ μ x)) :
    W.generatorHamiltonian *ᵥ v ∈ Submodule.span ℝ (Set.range fun x : X ↦ μ x) := by
  have hrow (x : X) :
      W.generatorHamiltonian *ᵥ μ x = -∑ x' : X, Q x x' • μ x' := by
    rw [generatorHamiltonian_def, Matrix.neg_mulVec, Matrix.mulVec_transpose]
    congr 1
    ext y
    have hent := congr_fun (congr_fun hInt x) y
    simp only [Matrix.mul_apply] at hent
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using hent
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    rw [hrow x]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun x' _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x', rfl⟩))
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c u _ ih =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c ih

/-- Forward semigroup evolution `exp (-t • W.generatorHamiltonian)` preserves the span of an
intertwining measure family `μ`, whose dimension is at most
`(Set.range fun x : X ↦ μ x).toFinset.card` and at most `Fintype.card X`. -/
theorem exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_intertwine [Fintype X] [Fintype Y]
    [DecidableEq Y] {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {μ : Matrix X Y ℝ}
    (hInt : μ * W = Q * μ) (t : ℝ) {v : Y → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun x : X ↦ μ x)) :
    NormedSpace.exp (-t • W.generatorHamiltonian) *ᵥ v ∈
        Submodule.span ℝ (Set.range fun x : X ↦ μ x) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : X ↦ μ x)) ≤
        (Set.range fun x : X ↦ μ x).toFinset.card ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : X ↦ μ x)) ≤ Fintype.card X := by
  classical
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : X ↦ μ x)) ≤
      (Set.range fun x : X ↦ μ x).toFinset.card :=
    finrank_span_le_card (Set.range fun x : X ↦ μ x)
  refine ⟨?_, hcard, hcard.trans ((Set.toFinset_card _).trans_le (Fintype.card_range_le _))⟩
  have hrow (x : X) :
      NormedSpace.exp (-t • W.generatorHamiltonian) *ᵥ μ x =
        ∑ x' : X, NormedSpace.exp (t • Q) x x' • μ x' := by
    rw [exp_neg_smul_generatorHamiltonian, Matrix.mulVec_transpose]
    exact ProbabilityTheory.vecMul_exp_smul_eq_of_isIntertwined hInt x t
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    rw [hrow x]
    exact Submodule.sum_mem _ fun x' _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x', rfl⟩)
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c u _ ih =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c ih

end Hamiltonian

end Matrix

namespace ProbabilityTheory

/-- Hamiltonian reformulation of reverse duality: `IsReverseDualOperator Q W Rmat` holds if and
only if `W.generatorHamiltonian * Rmatᵀ = Rmatᵀ * (Q.generatorHamiltonian)ᵀ`. -/
theorem isReverseDualOperator_iff_generatorHamiltonian {R X Y : Type*} [Fintype X] [Fintype Y]
    [CommRing R] (Q : Matrix X X R) (W : Matrix Y Y R) (Rmat : Matrix X Y R) :
    IsReverseDualOperator Q W Rmat ↔
      W.generatorHamiltonian * Rmatᵀ = Rmatᵀ * (Q.generatorHamiltonian)ᵀ := by
  rw [isReverseDualOperator_iff, Matrix.generatorHamiltonian_def, Matrix.generatorHamiltonian_def,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_inj]
  constructor <;> intro h <;>
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h

/-- Hamiltonian reformulation of intertwining: `Smat * W = Q * Smat` holds if and only if
`W.generatorHamiltonian * Smatᵀ = Smatᵀ * Q.generatorHamiltonian`. -/
theorem intertwine_iff_generatorHamiltonian {R X Y : Type*} [Fintype X] [Fintype Y]
    [CommRing R] (Q : Matrix X X R) (W : Matrix Y Y R) (Smat : Matrix X Y R) :
    Smat * W = Q * Smat ↔ W.generatorHamiltonian * Smatᵀ = Smatᵀ * Q.generatorHamiltonian := by
  rw [Matrix.generatorHamiltonian_def, Matrix.generatorHamiltonian_def, Matrix.neg_mul,
    Matrix.mul_neg, neg_inj]
  constructor <;> intro h <;>
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h

end ProbabilityTheory

/-! ### 3. Irreducible finite-state CTMC ergodicity -/

namespace Matrix

section IrreducibleErgodicity

open ProbabilityTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma entry_le_pow_of_nonneg {A B : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hle : ∀ i j, A i j ≤ B i j) (m : ℕ) (i j : S) : (A ^ m) i j ≤ (B ^ m) i j := by
  have hB (a b : S) : 0 ≤ B a b := (hA a b).trans (hle a b)
  induction m generalizing i j with
  | zero => simp [pow_zero]
  | succ m ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul (ih i k) (hle k j) (hA k j)
      (Matrix.pow_apply_nonneg hB m i k)

/-- For any Markov generator `Q` whose off-diagonal matrix `Q.offDiagPart` is irreducible,
uniformizing at any clock rate `Λ` strictly dominating every departure rate yields a primitive
transition matrix. -/
theorem IsMarkovGenerator.isPrimitive_uniformizedChain_of_isIrreducible {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {Λ : ℝ}
    (hΛ : ∀ i, departureRate Q i < Λ) : (uniformizedChain Q Λ).IsPrimitive := by
  by_cases hE : IsEmpty S
  · exact ⟨fun i ↦ (IsEmpty.false i).elim, 1, Nat.one_pos, fun i ↦ (IsEmpty.false i).elim⟩
  have : Nonempty S := not_isEmpty_iff.mp hE
  obtain ⟨i₀⟩ := ‹Nonempty S›
  have hΛpos : 0 < Λ := (departureRate_nonneg hQ.isMetzler i₀).trans_lt (hΛ i₀)
  have hPsto := isStochasticMatrix_uniformizedChain hQ hΛpos (fun i ↦ (hΛ i).le)
  have hdiag_pos (i : S) : 0 < Q.uniformizedChain Λ i i := by
    rw [uniformizedChain_diag, hQ.diag_eq_neg_departureRate i]
    have hlt : Λ⁻¹ * departureRate Q i < 1 := by
      calc Λ⁻¹ * departureRate Q i = departureRate Q i / Λ := by ring
        _ < 1 := (div_lt_one hΛpos).mpr (hΛ i)
    linarith
  let dmin : ℝ := univ.inf' univ_nonempty fun i : S ↦ Q.uniformizedChain Λ i i
  have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hdiag_pos i
  let c : ℝ := min Λ⁻¹ dmin
  have hc_pos : 0 < c := lt_min (inv_pos.mpr hΛpos) hdmin_pos
  have hc_le_inv : c ≤ Λ⁻¹ := min_le_left _ _
  have hc_le_diag (i : S) : c ≤ Q.uniformizedChain Λ i i :=
    (min_le_right _ _).trans (Finset.inf'_le (fun j : S ↦ Q.uniformizedChain Λ j j) (mem_univ i))
  have honeA : (1 + Q.offDiagPart).IsPrimitive := hIrr.isPrimitive_one_add
  obtain ⟨-, k, hkpos, hk⟩ := honeA
  have hc_nonneg (i j : S) : 0 ≤ (c • (1 + Q.offDiagPart)) i j := by
    rw [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg hc_pos.le (add_nonneg ?_ (hIrr.nonneg i j))
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hc_le (i j : S) : (c • (1 + Q.offDiagPart)) i j ≤ Q.uniformizedChain Λ i j := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      simpa using hc_le_diag i
    · rw [Matrix.one_apply_ne hij, zero_add, offDiagPart_apply_of_ne Q hij,
        uniformizedChain_of_ne Q Λ hij]
      exact mul_le_mul_of_nonneg_right hc_le_inv (hQ.offDiag hij)
  refine ⟨hPsto.nonneg, k, hkpos, fun i j ↦ ?_⟩
  have hpow := entry_le_pow_of_nonneg hc_nonneg hc_le k i j
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul] at hpow
  exact (mul_pos (pow_pos hc_pos k) (hk i j)).trans_le hpow

/-- Existence of a strictly positive stationary probability distribution for any irreducible
finite-state Markov generator on a nonempty state space. -/
theorem IsMarkovGenerator.exists_pos_stationary_isProbDist_of_isIrreducible [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    ∃ π : S → ℝ, IsProbDist π ∧ (∀ i, 0 < π i) ∧ π ᵥ* Q = 0 := by
  let Λ : ℝ := Q.maxDepartureRate + 1
  have hΛpos : 0 < Λ := by linarith [maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hΛlt (i : S) : departureRate Q i < Λ := by
    linarith [departureRate_le_maxDepartureRate Q i]
  have hPsto := isStochasticMatrix_uniformizedChain hQ hΛpos (fun i ↦ (hΛlt i).le)
  have hPprim := hQ.isPrimitive_uniformizedChain_of_isIrreducible hIrr hΛlt
  have hPT_irr : (uniformizedChain Q Λ)ᵀ.IsIrreducible := hPprim.isIrreducible.transpose
  obtain ⟨r, -, v, hv_pos, hv⟩ := hPT_irr.exists_mulVec_eq_smul
  have hv_vec : v ᵥ* uniformizedChain Q Λ = r • v := by
    simpa [Matrix.mulVec_transpose] using hv
  have hsum_pos : 0 < ∑ i : S, v i :=
    Finset.sum_pos (fun i _ ↦ hv_pos i) Finset.univ_nonempty
  have hr_eq : r = 1 := by
    have hsum1 : ∑ j : S, (v ᵥ* uniformizedChain Q Λ) j = ∑ i : S, v i := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      calc
        ∑ i : S, ∑ j : S, v i * uniformizedChain Q Λ i j =
            ∑ i : S, v i * ∑ j : S, uniformizedChain Q Λ i j :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i : S, v i := by simp [hPsto.row_sum]
    have hsum2 : ∑ j : S, (v ᵥ* uniformizedChain Q Λ) j = r * ∑ i : S, v i := by
      rw [hv_vec]
      simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_right_cancel₀ hsum_pos.ne' (by rw [← hsum2, hsum1, one_mul])
  let c : ℝ := (∑ i : S, v i)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hsum_pos
  let π : S → ℝ := c • v
  have hπ_pos (i : S) : 0 < π i := mul_pos hc_pos (hv_pos i)
  have hπ_prob : IsProbDist π :=
    ⟨fun i ↦ (hπ_pos i).le, by
      simp [π, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, c, inv_mul_cancel₀ hsum_pos.ne']⟩
  have hπ_stat : π ᵥ* uniformizedChain Q Λ = π := by
    dsimp only [π]
    rw [Matrix.smul_vecMul, hv_vec, hr_eq, one_smul]
  refine ⟨π, hπ_prob, hπ_pos, ?_⟩
  exact (isStationaryMeasure_uniformizedChain_iff Q hΛpos.ne' π).mp
    ((isStationaryMeasure_iff (uniformizedChain Q Λ) π).mpr hπ_stat)

/-- Two total-mass-`1` stationary vectors of a Markov generator with irreducible off-diagonal part
must coincide. -/
theorem IsMarkovGenerator.eq_of_vecMul_eq_zero_of_isIrreducible {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {π₁ π₂ : S → ℝ}
    (hπ₁ : π₁ ᵥ* Q = 0) (hπ₂ : π₂ ᵥ* Q = 0) (hs₁ : ∑ i : S, π₁ i = 1) (hs₂ : ∑ i : S, π₂ i = 1) :
    π₁ = π₂ := by
  by_cases hE : IsEmpty S
  · exact funext isEmptyElim
  have : Nonempty S := not_isEmpty_iff.mp hE
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛpos : 0 < Λ := by linarith [maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hΛlt (i : S) : departureRate Q i < Λ := by
    linarith [departureRate_le_maxDepartureRate Q i]
  set P : Matrix S S ℝ := uniformizedChain Q Λ
  have hPT_irr : Pᵀ.IsIrreducible :=
    (hQ.isPrimitive_uniformizedChain_of_isIrreducible hIrr hΛlt).isIrreducible.transpose
  obtain ⟨π₀, hπ₀_prob, hπ₀_pos, hπ₀_stat⟩ :=
    hQ.exists_pos_stationary_isProbDist_of_isIrreducible hIrr
  have hmul₀ : Pᵀ *ᵥ π₀ = (1 : ℝ) • π₀ := by
    rw [one_smul, Matrix.mulVec_transpose]
    exact (isStationaryMeasure_iff P π₀).mp
      ((isStationaryMeasure_uniformizedChain_iff Q hΛpos.ne' π₀).mpr hπ₀_stat)
  have hscale {π : S → ℝ} (hπ : π ᵥ* Q = 0) (hs : ∑ i : S, π i = 1) : π = π₀ := by
    have hmul : Pᵀ *ᵥ π = (1 : ℝ) • π := by
      rw [one_smul, Matrix.mulVec_transpose]
      exact (isStationaryMeasure_iff P π).mp
        ((isStationaryMeasure_uniformizedChain_iff Q hΛpos.ne' π).mpr hπ)
    obtain ⟨c, hc⟩ := hPT_irr.exists_eq_smul_of_mulVec_eq_smul hπ₀_pos hmul₀ hmul
    have hc1 : c = 1 := by
      have hsum : ∑ i : S, π i = c * ∑ i : S, π₀ i := by
        simp [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hs, hπ₀_prob.sum_eq_one, mul_one] at hsum
      exact hsum.symm
    rw [hc, hc1, one_smul]
  exact (hscale hπ₁ hs₁).trans (hscale hπ₂ hs₂).symm

/-- Existence and uniqueness of the stationary probability distribution for an irreducible
finite-state Markov generator on a nonempty state space. -/
theorem IsMarkovGenerator.existsUnique_stationary_isProbDist_of_isIrreducible [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    ∃! π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0 := by
  obtain ⟨π, hπ_prob, -, hπ_stat⟩ := hQ.exists_pos_stationary_isProbDist_of_isIrreducible hIrr
  exact ⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨hπ'_prob, hπ'_stat⟩ ↦
    hQ.eq_of_vecMul_eq_zero_of_isIrreducible hIrr hπ'_stat hπ_stat
      hπ'_prob.sum_eq_one hπ_prob.sum_eq_one⟩

/-- Any stationary probability distribution of an irreducible finite-state Markov generator is
strictly positive at every state. -/
theorem IsMarkovGenerator.pos_of_isStationary_isProbDist_of_isIrreducible [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0) (i : S) : 0 < π i := by
  obtain ⟨π₀, hπ₀_prob, hπ₀_pos, hπ₀_stat⟩ :=
    hQ.exists_pos_stationary_isProbDist_of_isIrreducible hIrr
  rw [hQ.eq_of_vecMul_eq_zero_of_isIrreducible hIrr hπ_stat hπ₀_stat
    hπ_prob.sum_eq_one hπ₀_prob.sum_eq_one]
  exact hπ₀_pos i

private lemma tendsto_ctmcMaxTvDist_of_isIrreducible_nonempty [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π) :
    Tendsto (Q.ctmcMaxTvDist π) atTop (𝓝 0) := by
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛpos : 0 < Λ := by linarith [maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hΛlt (i : S) : departureRate Q i < Λ := by
    linarith [departureRate_le_maxDepartureRate Q i]
  exact tendsto_ctmcMaxTvDist_of_isPrimitive hQ hΛpos (fun i ↦ (hΛlt i).le)
    (hQ.isPrimitive_uniformizedChain_of_isIrreducible hIrr hΛlt) hπ hπ_prob

/-- Worst-case continuous-time total-variation convergence to the stationary distribution for any
Markov generator whose off-diagonal part is irreducible. -/
theorem IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_isIrreducible {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π) :
    Tendsto (Q.ctmcMaxTvDist π) atTop (𝓝 0) := by
  by_cases hE : IsEmpty S
  · have hzero : Q.ctmcMaxTvDist π = fun _ ↦ (0 : ℝ) := funext fun t ↦
      le_antisymm (ctmcMaxTvDist_le_of_forall le_rfl fun _ hν ↦
        (IsEmpty.false hν.nonempty.some).elim) (ctmcMaxTvDist_nonneg Q π t)
    rw [hzero]
    exact tendsto_const_nhds
  exact @tendsto_ctmcMaxTvDist_of_isIrreducible_nonempty S _ _ (not_isEmpty_iff.mp hE) Q hQ hIrr
    π hπ hπ_prob

/-- Total-variation convergence `tvDistVec (μ ᵥ* exp (t • Q)) π → 0` for any initial probability
distribution `μ` under an irreducible Markov generator `Q`. -/
theorem IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_isIrreducible {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun t : ℝ ↦ tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hQ.tendsto_ctmcMaxTvDist_of_isIrreducible hIrr hπ hπ_prob)
    (fun _ ↦ tvDistVec_nonneg _ _)
    (fun t ↦ tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hμ)

/-- Entrywise law convergence `(μ ᵥ* exp (t • Q)) x → π x` as `t → ∞` for any initial
probability distribution `μ` and state `x` under an irreducible Markov generator `Q`. -/
theorem IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_isIrreducible {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π) {μ : S → ℝ} (hμ : IsProbDist μ) (x : S) :
    Tendsto (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • Q)) x) atTop (𝓝 (π x)) := by
  rw [Metric.tendsto_atTop]
  have htv := Metric.tendsto_atTop.mp
    (hQ.tendsto_tvDistVec_vecMul_exp_smul_of_isIrreducible hIrr hπ hπ_prob hμ)
  intro ε hε
  obtain ⟨T, hT⟩ := htv (ε / 2) (half_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hle : |(μ ᵥ* NormedSpace.exp (t • Q)) x - π x| ≤
      2 * tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π := by
    rw [tvDistVec_apply]
    have hsum : |(μ ᵥ* NormedSpace.exp (t • Q)) x - π x| ≤
        ∑ y : S, |(μ ᵥ* NormedSpace.exp (t • Q)) y - π y| :=
      Finset.single_le_sum (f := fun y : S ↦ |(μ ᵥ* NormedSpace.exp (t • Q)) y - π y|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    linarith
  have htv_lt : tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (tvDistVec_nonneg _ _)] using hT t ht
  rw [Real.dist_eq]
  linarith

end IrreducibleErgodicity

end Matrix

namespace ProbabilityTheory

section AsymptoticReverseDuality

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Every reversible measure for a finite-state Markov generator `Q` is stationary: `π ᵥ* Q = 0`. -/
theorem IsReversibleMeasure.vecMul_eq_zero {Q : Matrix X X ℝ} (hQ : Q.IsMarkovGenerator)
    {π : X → ℝ} (hrev : IsReversibleMeasure Q π) : π ᵥ* Q = 0 := by
  ext y
  calc
    (π ᵥ* Q) y = ∑ x : X, π x * Q x y := rfl
    _ = ∑ x : X, π y * Q y x := Finset.sum_congr rfl fun x _ ↦ hrev x y
    _ = π y * ∑ x : X, Q y x := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hQ.row_sum y, mul_zero]

/-- Filter convergence along reversible reverse duality: if `NormedSpace.exp (t • Q) x x' → π x'`
for every `x' : X` along a filter `l`, then `(μ x) ᵥ* NormedSpace.exp (t • W)` converges
componentwise to `∑ x', π x' • μ x'`. -/
theorem tendsto_vecMul_exp_smul_of_isReversibleMeasure_of_tendsto [DecidableEq X] [DecidableEq Y]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {π : X → ℝ} {μ : Matrix X Y ℝ} {l : Filter ℝ}
    (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, π x ≠ 0)
    (hR : IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y)) (x : X)
    (hlim : ∀ x', Tendsto (fun t ↦ NormedSpace.exp (t • Q) x x') l (𝓝 (π x'))) (y : Y) :
    Tendsto (fun t ↦ ((μ x) ᵥ* NormedSpace.exp (t • W)) y) l
      (𝓝 ((∑ x' : X, π x' • μ x') y)) := by
  have heq : (fun t ↦ ((μ x) ᵥ* NormedSpace.exp (t • W)) y) =
      fun t ↦ ∑ x' : X, NormedSpace.exp (t • Q) x x' * μ x' y := funext fun t ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congr_fun (vecMul_exp_smul_eq_of_isReversibleMeasure hrev hπ hR x t) y
  rw [heq]
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    tendsto_finsetSum univ fun x' _ ↦ (hlim x').mul tendsto_const_nhds

/-- Ergodic stationary limit via reversible reverse duality: if `Q` is an irreducible finite-state
Markov generator reversible with respect to a probability distribution `π` and reverse dual to `W`
with respect to `(x, y) ↦ π x * μ x y`, then `(μ x) ᵥ* exp (t • W)` converges componentwise as
`t → ∞` to the `π`-stationary mixture `∑ x', π x' • μ x'`. -/
theorem tendsto_vecMul_exp_smul_of_isIrreducible_of_isReversibleMeasure [Nonempty X]
    [DecidableEq X] [DecidableEq Y] {Q : Matrix X X ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) {W : Matrix Y Y ℝ} {π : X → ℝ} (hπ_prob : IsProbDist π)
    (hrev : IsReversibleMeasure Q π) {μ : Matrix X Y ℝ}
    (hR : IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y)) (x : X) (y : Y) :
    Tendsto (fun t : ℝ ↦ ((μ x) ᵥ* NormedSpace.exp (t • W)) y) atTop
      (𝓝 ((∑ x' : X, π x' • μ x') y)) := by
  have hstat : π ᵥ* Q = 0 := hrev.vecMul_eq_zero hQ
  have hπ_pos : ∀ x', 0 < π x' :=
    hQ.pos_of_isStationary_isProbDist_of_isIrreducible hIrr hπ_prob hstat
  refine tendsto_vecMul_exp_smul_of_isReversibleMeasure_of_tendsto hrev
    (fun x' ↦ (hπ_pos x').ne') hR x (fun x' ↦ ?_) y
  have hpt := hQ.tendsto_vecMul_exp_smul_apply_of_isIrreducible hIrr hstat hπ_prob
    (isProbDist_pi_single x) x'
  refine hpt.congr fun t ↦ ?_
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

end AsymptoticReverseDuality

end ProbabilityTheory

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `Fin 2` -/

namespace Matrix

/-- Positive witness: `Matrix.flipGeneratorFinTwo.offDiagPart` is irreducible. -/
theorem isIrreducible_offDiagPart_flipGeneratorFinTwo :
    flipGeneratorFinTwo.offDiagPart.IsIrreducible := by
  have hnn : ∀ i j : Fin 2, 0 ≤ flipGeneratorFinTwo.offDiagPart i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [flipGeneratorFinTwo_apply]
  refine (isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine ⟨2, by norm_num, ?_⟩
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, flipGeneratorFinTwo_apply]
  · exact ⟨1, by norm_num, by simp [flipGeneratorFinTwo_apply]⟩
  · exact ⟨1, by norm_num, by simp [flipGeneratorFinTwo_apply]⟩
  · refine ⟨2, by norm_num, ?_⟩
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, flipGeneratorFinTwo_apply]

/-- Sharpness witness for irreducibility: `0 : Matrix (Fin 2) (Fin 2) ℝ` is a Markov generator
whose off-diagonal part fails irreducibility and which admits distinct stationary probability
distributions `Pi.single 0 1 ≠ Pi.single 1 1`. -/
theorem exists_isMarkovGenerator_not_isIrreducible_two_stationary_fin_two :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsMarkovGenerator ∧ ¬ Q.offDiagPart.IsIrreducible ∧
      ∃ π₁ π₂ : Fin 2 → ℝ, ProbabilityTheory.IsProbDist π₁ ∧ ProbabilityTheory.IsProbDist π₂ ∧
        π₁ ᵥ* Q = 0 ∧ π₂ ᵥ* Q = 0 ∧ π₁ ≠ π₂ := by
  refine ⟨0, isMarkovGenerator_zero, fun hIrr ↦ ?_, Pi.single 0 1, Pi.single 1 1,
    ProbabilityTheory.isProbDist_pi_single 0, ProbabilityTheory.isProbDist_pi_single 1,
    by simp, by simp, fun h ↦ ?_⟩
  · obtain ⟨k, hk, hpos⟩ := (isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr 0 1
    have h0 : ((0 : Matrix (Fin 2) (Fin 2) ℝ).offDiagPart ^ k) 0 1 = 0 := by
      have hoff0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).offDiagPart = 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hoff0, zero_pow hk.ne']; rfl
    linarith
  · have h0 := congr_fun h 0
    norm_num [Pi.single_apply] at h0

end Matrix

namespace ProbabilityTheory

/-- Positive witness: `Matrix.flipGeneratorFinTwo` is reverse dual to itself via `1`. -/
theorem isReverseDualOperator_flipGeneratorFinTwo :
    IsReverseDualOperator Matrix.flipGeneratorFinTwo Matrix.flipGeneratorFinTwo 1 := by
  rw [isReverseDualOperator_iff, Matrix.one_mul, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.flipGeneratorFinTwo_apply]

/-- Asymptotic positive witness: combining `Matrix.flipGeneratorFinTwo` with its uniform
reversible distribution `(1 / 2, 1 / 2)` yields convergence to the uniform stationary mixture. -/
theorem tendsto_flipGeneratorFinTwo_reverse_duality_witness (x y : Fin 2) :
    Tendsto (fun t : ℝ ↦
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) x ᵥ* NormedSpace.exp (t • Matrix.flipGeneratorFinTwo)) y)
      atTop (𝓝 ((∑ x' : Fin 2, (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x' •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) x') y)) := by
  have hrev : IsReversibleMeasure Matrix.flipGeneratorFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipGeneratorFinTwo_apply]
  have hprob : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hR : IsReverseDualOperator Matrix.flipGeneratorFinTwo Matrix.flipGeneratorFinTwo
      (Matrix.of fun i j : Fin 2 ↦ (1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    rw [isReverseDualOperator_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.flipGeneratorFinTwo_apply]
  exact tendsto_vecMul_exp_smul_of_isIrreducible_of_isReversibleMeasure
    Matrix.isMarkovGenerator_flipGeneratorFinTwo
    Matrix.isIrreducible_offDiagPart_flipGeneratorFinTwo hprob hrev hR x y

/-- Negative witness: `Matrix.flipGeneratorFinTwo` and `0` fail reverse duality via `1`. -/
theorem exists_not_isReverseDualOperator_fin_two :
    ∃ (Q W Rmat : Matrix (Fin 2) (Fin 2) ℝ), ¬ IsReverseDualOperator Q W Rmat := by
  refine ⟨Matrix.flipGeneratorFinTwo, 0, 1, fun h ↦ ?_⟩
  rw [isReverseDualOperator_iff, Matrix.mul_zero, Matrix.mul_one] at h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [Matrix.flipGeneratorFinTwo_apply] at h01

end ProbabilityTheory
