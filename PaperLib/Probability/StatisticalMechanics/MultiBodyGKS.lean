module

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Data.Finset.SymmDiff

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Multi-Body Ferromagnetic Ising Models and Griffiths–Kelly–Sherman Inequalities

Finite-volume multi-body Ising spin systems on Boolean configuration spaces `V → Bool` with
arbitrary hypergraph couplings `J : Finset V → ℝ`, Walsh–Fourier spin-product character algebra,
the Griffiths–Kelly–Sherman (GKS) first and second correlation inequalities, directional cumulant
derivatives of Gibbs expectations, and coupling monotonicity for observables with nonnegative
spin-product expansions:

- Multi-body Hamiltonian `multiBodyIsingHamiltonian`, unnormalized Boltzmann weight
  `multiBodyIsingWeight`, partition function `multiBodyIsingPartition`, Gibbs expectation
  `multiBodyIsingExpect`, and covariance `multiBodyIsingCov`.
- Spin-product character multiplication `isingSpinProd_mul_isingSpinProd`, coordinatewise Boolean
  equivalence and XOR character laws (`isingSpinProd_beq`, `isingSpinProd_not_xor`,
  `isingSpinProd_xor`), and Walsh–Fourier orthogonality `sum_isingSpinProd_univ` on `V → Bool`.
- First Griffiths–Kelly–Sherman inequality (`multiBodyIsingExpect_isingSpinProd_nonneg`,
  `multiBodyIsingExpect_nonneg_of_nonneg_spinExpansion`) via the convex multiplicative cone of
  nonnegative spin-product polynomials and exponential power-series limits.
- Second Griffiths–Kelly–Sherman inequality (`multiBodyIsingCov_isingSpinProd_nonneg`,
  `multiBodyIsingCov_nonneg_of_nonneg_spinExpansion`) via Ginibre's duplicated-system group
  reindexing.
- Directional derivative of multi-body Gibbs expectations along affine coupling rays
  (`hasDerivAt_multiBodyIsingExpect_line`) and coupling monotonicity
  (`multiBodyIsingExpect_mono_of_nonneg_spinExpansion`,
  `multiBodyIsingExpect_isingSpinProd_mono`).
- Non-vacuity and sharpness benchmarks on `Fin 4` (genuine four-body ferromagnetic plaquette plus
  external field) and `Fin 2` (antiferromagnetic pair counterexample).

All declarations are proved under standard Lean axioms.

## Main declarations
- `ProbabilityTheory.multiBodyIsingHamiltonian`, `ProbabilityTheory.multiBodyIsingWeight`,
  `ProbabilityTheory.multiBodyIsingPartition`, `ProbabilityTheory.multiBodyIsingExpect`,
  `ProbabilityTheory.multiBodyIsingCov`.
- `ProbabilityTheory.isingSpinProd_mul_isingSpinProd`, `ProbabilityTheory.isingSpinProd_beq`,
  `ProbabilityTheory.isingSpinProd_not_xor`, `ProbabilityTheory.isingSpinProd_xor`,
  `ProbabilityTheory.sum_isingSpinProd_univ`.
- `ProbabilityTheory.multiBodyIsingExpect_isingSpinProd_nonneg`,
  `ProbabilityTheory.multiBodyIsingExpect_nonneg_of_nonneg_spinExpansion`,
  `ProbabilityTheory.multiBodyIsingCov_isingSpinProd_nonneg`,
  `ProbabilityTheory.multiBodyIsingCov_nonneg_of_nonneg_spinExpansion`.
- `ProbabilityTheory.hasDerivAt_multiBodyIsingWeight_line`,
  `ProbabilityTheory.hasDerivAt_multiBodyIsingPartition_line`,
  `ProbabilityTheory.hasDerivAt_multiBodyIsingExpect_line`,
  `ProbabilityTheory.multiBodyIsingExpect_mono_of_nonneg_spinExpansion`,
  `ProbabilityTheory.multiBodyIsingExpect_isingSpinProd_mono`.
- `ProbabilityTheory.exists_fin4_multiBody_gks_strict_pos`,
  `ProbabilityTheory.exists_fin2_antiferromagnetic_multiBody_gks_neg`.

## References

* Yuanchen Zhao, Dong E. Liu, *Extracting Error Thresholds through the Framework of Approximate
  Quantum Error Correction Condition*, arXiv:2312.16991 (2023) (source licensed under CC0 1.0).
-/

public section

namespace ProbabilityTheory

open Finset Filter

section MultiBodyDefs

/-- Multi-body Ising Hamiltonian $H_J(\omega) = -\sum_{A \subseteq V} J_A \sigma_A(\omega)$ for
hypergraph couplings $J : \mathrm{Finset}\,V \to \mathbb{R}$. -/
noncomputable def multiBodyIsingHamiltonian {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (ω : V → Bool) : ℝ :=
  -∑ A : Finset V, J A * isingSpinProd A ω

/-- Definitional unfolding of `multiBodyIsingHamiltonian`. -/
theorem multiBodyIsingHamiltonian_def {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (ω : V → Bool) :
    multiBodyIsingHamiltonian J ω = -∑ A : Finset V, J A * isingSpinProd A ω := by rfl

/-- At zero coupling $J = 0$, the multi-body Ising Hamiltonian vanishes identically. -/
@[simp, grind =] theorem multiBodyIsingHamiltonian_zero {V : Type*} [Fintype V] (ω : V → Bool) :
    multiBodyIsingHamiltonian (0 : Finset V → ℝ) ω = 0 := by
  simp [multiBodyIsingHamiltonian_def]

/-- Unnormalized multi-body Ising Boltzmann weight $w_J(\omega) = \exp(-H_J(\omega))$. -/
noncomputable def multiBodyIsingWeight {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (ω : V → Bool) : ℝ :=
  Real.exp (-multiBodyIsingHamiltonian J ω)

/-- Definitional unfolding of `multiBodyIsingWeight`. -/
theorem multiBodyIsingWeight_def {V : Type*} [Fintype V] (J : Finset V → ℝ) (ω : V → Bool) :
    multiBodyIsingWeight J ω = Real.exp (-multiBodyIsingHamiltonian J ω) := by rfl

/-- Explicit exponential-sum representation
$w_J(\omega) = \exp(\sum_{A \subseteq V} J_A \sigma_A(\omega))$. -/
theorem multiBodyIsingWeight_eq_exp_sum {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (ω : V → Bool) :
    multiBodyIsingWeight J ω = Real.exp (∑ A : Finset V, J A * isingSpinProd A ω) := by
  rw [multiBodyIsingWeight_def, multiBodyIsingHamiltonian_def, neg_neg]

/-- Every multi-body Ising Boltzmann weight is strictly positive. -/
theorem multiBodyIsingWeight_pos {V : Type*} [Fintype V] (J : Finset V → ℝ) (ω : V → Bool) :
    0 < multiBodyIsingWeight J ω := by
  rw [multiBodyIsingWeight_def]
  exact Real.exp_pos _

/-- Every multi-body Ising Boltzmann weight is nonnegative. -/
theorem multiBodyIsingWeight_nonneg {V : Type*} [Fintype V] (J : Finset V → ℝ) (ω : V → Bool) :
    0 ≤ multiBodyIsingWeight J ω :=
  (multiBodyIsingWeight_pos J ω).le

/-- At zero coupling $J = 0$, every Boltzmann weight equals $1$. -/
@[simp, grind =] theorem multiBodyIsingWeight_zero {V : Type*} [Fintype V] (ω : V → Bool) :
    multiBodyIsingWeight (0 : Finset V → ℝ) ω = 1 := by
  simp [multiBodyIsingWeight_def]

/-- Finite-volume multi-body Ising partition function
$Z_J = \sum_{\omega \in \{0, 1\}^V} w_J(\omega)$. -/
noncomputable def multiBodyIsingPartition {V : Type*} [Fintype V] (J : Finset V → ℝ) : ℝ :=
  @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (multiBodyIsingWeight J)

/-- Definitional unfolding of `multiBodyIsingPartition`. -/
theorem multiBodyIsingPartition_def {V : Type*} [Fintype V] (J : Finset V → ℝ) :
    multiBodyIsingPartition J =
      @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (multiBodyIsingWeight J) := by rfl

/-- Finite-sum representation of `multiBodyIsingPartition` under `[DecidableEq V]`. -/
theorem multiBodyIsingPartition_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (J : Finset V → ℝ) :
    multiBodyIsingPartition J = ∑ ω : V → Bool, multiBodyIsingWeight J ω := by
  rw [multiBodyIsingPartition_def]
  congr 1; congr 1
  exact Subsingleton.elim _ _

/-- Representation of `multiBodyIsingPartition` as an unconditional `tsum` over `V → Bool`. -/
theorem multiBodyIsingPartition_eq_tsum {V : Type*} [Fintype V] (J : Finset V → ℝ) :
    multiBodyIsingPartition J = ∑' ω : V → Bool, multiBodyIsingWeight J ω := by
  classical
  rw [multiBodyIsingPartition_eq_sum, tsum_fintype]

/-- The multi-body Ising partition function is strictly positive on every finite vertex type. -/
theorem multiBodyIsingPartition_pos {V : Type*} [Fintype V] (J : Finset V → ℝ) :
    0 < multiBodyIsingPartition J := by
  classical
  rw [multiBodyIsingPartition_eq_sum]
  exact Finset.sum_pos (fun ω _ ↦ multiBodyIsingWeight_pos J ω) Finset.univ_nonempty

/-- The multi-body Ising partition function is nonzero on every finite vertex type. -/
theorem multiBodyIsingPartition_ne_zero {V : Type*} [Fintype V] (J : Finset V → ℝ) :
    multiBodyIsingPartition J ≠ 0 :=
  (multiBodyIsingPartition_pos J).ne'

/-- At zero coupling $J = 0$, the partition function equals $2^{|V|}$. -/
@[simp, grind =] theorem multiBodyIsingPartition_zero {V : Type*} [Fintype V] :
    multiBodyIsingPartition (0 : Finset V → ℝ) = (2 : ℝ) ^ Fintype.card V := by
  classical
  rw [multiBodyIsingPartition_eq_sum]
  simp only [multiBodyIsingWeight_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-- Finite-volume multi-body Ising Gibbs expectation
$\langle f \rangle_J = Z_J^{-1} \sum_{\omega \in \{0, 1\}^V} w_J(\omega) f(\omega)$. -/
noncomputable def multiBodyIsingExpect {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f : (V → Bool) → ℝ) : ℝ :=
  (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    fun ω ↦ multiBodyIsingWeight J ω * f ω) / multiBodyIsingPartition J

/-- Definitional unfolding of `multiBodyIsingExpect`. -/
theorem multiBodyIsingExpect_def {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f : (V → Bool) → ℝ) :
    multiBodyIsingExpect J f =
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        fun ω ↦ multiBodyIsingWeight J ω * f ω) / multiBodyIsingPartition J := by rfl

/-- Ratio-of-sums representation of `multiBodyIsingExpect` under `[DecidableEq V]`. -/
theorem multiBodyIsingExpect_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (J : Finset V → ℝ)
    (f : (V → Bool) → ℝ) :
    multiBodyIsingExpect J f =
      (∑ ω : V → Bool, multiBodyIsingWeight J ω * f ω) / multiBodyIsingPartition J := by
  rw [multiBodyIsingExpect_def]
  congr 2; congr 1
  exact Subsingleton.elim _ _

/-- Representation of `multiBodyIsingExpect` via an unconditional `tsum` over `V → Bool`. -/
theorem multiBodyIsingExpect_eq_tsum {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f : (V → Bool) → ℝ) :
    multiBodyIsingExpect J f =
      (∑' ω : V → Bool, multiBodyIsingWeight J ω * f ω) / multiBodyIsingPartition J := by
  classical
  rw [multiBodyIsingExpect_eq_sum, tsum_fintype]

/-- Gibbs expectation of a constant observable equals that constant. -/
@[simp] theorem multiBodyIsingExpect_const {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (c : ℝ) :
    multiBodyIsingExpect J (fun _ ↦ c) = c := by
  classical
  rw [multiBodyIsingExpect_eq_sum, ← Finset.sum_mul, ← multiBodyIsingPartition_eq_sum,
    mul_div_cancel_left₀ c (multiBodyIsingPartition_ne_zero J)]

/-- Additivity of multi-body Ising Gibbs expectation. -/
theorem multiBodyIsingExpect_add {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f g : (V → Bool) → ℝ) :
    multiBodyIsingExpect J (fun ω ↦ f ω + g ω) =
      multiBodyIsingExpect J f + multiBodyIsingExpect J g := by
  classical
  simp only [multiBodyIsingExpect_eq_sum, mul_add, Finset.sum_add_distrib, add_div]

/-- Subtraction linearity of multi-body Ising Gibbs expectation. -/
theorem multiBodyIsingExpect_sub {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f g : (V → Bool) → ℝ) :
    multiBodyIsingExpect J (fun ω ↦ f ω - g ω) =
      multiBodyIsingExpect J f - multiBodyIsingExpect J g := by
  classical
  simp only [multiBodyIsingExpect_eq_sum, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Scalar homogeneity of multi-body Ising Gibbs expectation. -/
theorem multiBodyIsingExpect_smul {V : Type*} [Fintype V] (J : Finset V → ℝ) (c : ℝ)
    (f : (V → Bool) → ℝ) :
    multiBodyIsingExpect J (fun ω ↦ c * f ω) = c * multiBodyIsingExpect J f := by
  classical
  rw [multiBodyIsingExpect_eq_sum, multiBodyIsingExpect_eq_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-sum linearity of multi-body Ising Gibbs expectation. -/
theorem multiBodyIsingExpect_sum {V ι : Type*} [Fintype V] (J : Finset V → ℝ) (s : Finset ι)
    (f : ι → (V → Bool) → ℝ) :
    multiBodyIsingExpect J (fun ω ↦ ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, multiBodyIsingExpect J (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [multiBodyIsingExpect_add, ih]

/-- Nonnegativity of multi-body Ising Gibbs expectation for pointwise nonnegative observables. -/
theorem multiBodyIsingExpect_nonneg {V : Type*} [Fintype V] (J : Finset V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ multiBodyIsingExpect J f := by
  classical
  rw [multiBodyIsingExpect_eq_sum]
  exact div_nonneg
    (Finset.sum_nonneg fun ω _ ↦ mul_nonneg (multiBodyIsingWeight_nonneg J ω) (hf ω))
    (multiBodyIsingPartition_pos J).le

/-- Pointwise order monotonicity of multi-body Ising Gibbs expectation. -/
theorem multiBodyIsingExpect_mono {V : Type*} [Fintype V] (J : Finset V → ℝ)
    {f g : (V → Bool) → ℝ} (hfg : f ≤ g) :
    multiBodyIsingExpect J f ≤ multiBodyIsingExpect J g := by
  rw [← sub_nonneg, ← multiBodyIsingExpect_sub]
  exact multiBodyIsingExpect_nonneg J fun ω ↦ sub_nonneg.mpr (hfg ω)

/-- Multi-body Ising Gibbs covariance
$\mathrm{Cov}_J(f, g) = \langle f g \rangle_J - \langle f \rangle_J \langle g \rangle_J$. -/
noncomputable def multiBodyIsingCov {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f g : (V → Bool) → ℝ) : ℝ :=
  multiBodyIsingExpect J (fun ω ↦ f ω * g ω) - multiBodyIsingExpect J f * multiBodyIsingExpect J g

/-- Definitional unfolding of `multiBodyIsingCov`. -/
theorem multiBodyIsingCov_def {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f g : (V → Bool) → ℝ) :
    multiBodyIsingCov J f g =
      multiBodyIsingExpect J (fun ω ↦ f ω * g ω) -
        multiBodyIsingExpect J f * multiBodyIsingExpect J g := by rfl

/-- Symmetry of multi-body Ising Gibbs covariance. -/
theorem multiBodyIsingCov_comm {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f g : (V → Bool) → ℝ) :
    multiBodyIsingCov J f g = multiBodyIsingCov J g f := by
  simp only [multiBodyIsingCov_def, mul_comm]

/-- Covariance with a constant observable on the left vanishes. -/
@[simp] theorem multiBodyIsingCov_const_left {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (c : ℝ) (g : (V → Bool) → ℝ) :
    multiBodyIsingCov J (fun _ ↦ c) g = 0 := by
  rw [multiBodyIsingCov_def, multiBodyIsingExpect_smul, multiBodyIsingExpect_const, sub_self]

/-- Covariance with a constant observable on the right vanishes. -/
@[simp] theorem multiBodyIsingCov_const_right {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f : (V → Bool) → ℝ) (c : ℝ) :
    multiBodyIsingCov J f (fun _ ↦ c) = 0 := by
  rw [multiBodyIsingCov_comm, multiBodyIsingCov_const_left]

/-- Left additivity of multi-body Ising Gibbs covariance. -/
theorem multiBodyIsingCov_add_left {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f₁ f₂ g : (V → Bool) → ℝ) :
    multiBodyIsingCov J (fun ω ↦ f₁ ω + f₂ ω) g =
      multiBodyIsingCov J f₁ g + multiBodyIsingCov J f₂ g := by
  simp only [multiBodyIsingCov_def, add_mul, multiBodyIsingExpect_add]
  ring

/-- Left scalar homogeneity of multi-body Ising Gibbs covariance. -/
theorem multiBodyIsingCov_smul_left {V : Type*} [Fintype V] (J : Finset V → ℝ) (c : ℝ)
    (f g : (V → Bool) → ℝ) :
    multiBodyIsingCov J (fun ω ↦ c * f ω) g = c * multiBodyIsingCov J f g := by
  simp only [multiBodyIsingCov_def, mul_assoc, multiBodyIsingExpect_smul]
  ring

/-- Left finite-sum linearity of multi-body Ising Gibbs covariance. -/
theorem multiBodyIsingCov_sum_left {V ι : Type*} [Fintype V] (J : Finset V → ℝ) (s : Finset ι)
    (f : ι → (V → Bool) → ℝ) (g : (V → Bool) → ℝ) :
    multiBodyIsingCov J (fun ω ↦ ∑ i ∈ s, f i ω) g =
      ∑ i ∈ s, multiBodyIsingCov J (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [multiBodyIsingCov_add_left, ih]

/-- Variance nonnegativity $\mathrm{Cov}_J(f, f) \ge 0$. -/
theorem multiBodyIsingCov_self_nonneg {V : Type*} [Fintype V] (J : Finset V → ℝ)
    (f : (V → Bool) → ℝ) :
    0 ≤ multiBodyIsingCov J f f := by
  let μ := multiBodyIsingExpect J f
  have hvar : multiBodyIsingCov J f f = multiBodyIsingExpect J (fun ω ↦ (f ω - μ) ^ 2) := by
    have hexp :
        (fun ω : V → Bool ↦ (f ω - μ) ^ 2) =
          fun ω ↦ (f ω * f ω - 2 * (μ * f ω)) + μ ^ 2 := by
      ext ω; ring
    rw [hexp, multiBodyIsingExpect_add, multiBodyIsingExpect_sub, multiBodyIsingExpect_smul,
      multiBodyIsingExpect_smul, multiBodyIsingExpect_const, multiBodyIsingCov_def]
    dsimp only [μ]
    ring
  rw [hvar]
  exact multiBodyIsingExpect_nonneg J fun ω ↦ sq_nonneg (f ω - μ)

end MultiBodyDefs

section SpinAlgebraAndWalsh

/-- Boolean equality (`==`) represents Ising spin multiplication in $\{-1, +1\}$. -/
@[simp] theorem isingSpin_beq (a b : Bool) :
    isingSpin (a == b) = isingSpin a * isingSpin b := by
  cases a <;> cases b <;> norm_num

/-- Negated Boolean XOR represents Ising spin multiplication in $\{-1, +1\}$. -/
theorem isingSpin_not_xor (a b : Bool) :
    isingSpin (!(Bool.xor a b)) = isingSpin a * isingSpin b := by
  cases a <;> cases b <;> norm_num

/-- Boolean XOR negates the product of Ising spins: $s(a \oplus b) = -s(a) s(b)$. -/
@[simp] theorem isingSpin_xor (a b : Bool) :
    isingSpin (Bool.xor a b) = -(isingSpin a * isingSpin b) := by
  cases a <;> cases b <;> norm_num

/-- Multiplicative algebra of multi-spin observables:
$\sigma_A(\omega) \sigma_B(\omega) = \sigma_{A \triangle B}(\omega)$. -/
theorem isingSpinProd_mul_isingSpinProd {V : Type*} [DecidableEq V] (A B : Finset V)
    (ω : V → Bool) :
    isingSpinProd A ω * isingSpinProd B ω = isingSpinProd (symmDiff A B) ω := by
  simp only [isingSpinProd_def]
  have hA : Disjoint (A \ B) (A ∩ B) := disjoint_sdiff_inter A B
  have hB : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact disjoint_sdiff_inter B A
  have hAB : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hA_eq : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB_eq : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  rw [Finset.symmDiff_def, Finset.prod_union hAB]
  conv_lhs =>
    rw [hA_eq]; rw [Finset.prod_union hA]
    rhs; rw [hB_eq]; rw [Finset.prod_union hB]
  have hsq : (∏ i ∈ A ∩ B, isingSpin (ω i)) * (∏ i ∈ A ∩ B, isingSpin (ω i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← sq, isingSpin_sq]
  linear_combination (∏ i ∈ A \ B, isingSpin (ω i)) * (∏ i ∈ B \ A, isingSpin (ω i)) * hsq

/-- Character homomorphism property of `isingSpinProd` under coordinatewise Boolean equivalence
`(ω v == τ v)`. -/
theorem isingSpinProd_beq {V : Type*} (A : Finset V) (ω τ : V → Bool) :
    isingSpinProd A (fun v ↦ ω v == τ v) = isingSpinProd A ω * isingSpinProd A τ := by
  simp only [isingSpinProd_def, isingSpin_beq, Finset.prod_mul_distrib]

/-- Character homomorphism property of `isingSpinProd` under coordinatewise negated XOR
`!(Bool.xor (ω v) (τ v))`. -/
theorem isingSpinProd_not_xor {V : Type*} (A : Finset V) (ω τ : V → Bool) :
    isingSpinProd A (fun v ↦ !(Bool.xor (ω v) (τ v))) =
      isingSpinProd A ω * isingSpinProd A τ := by
  simp only [isingSpinProd_def, isingSpin_not_xor, Finset.prod_mul_distrib]

/-- Under coordinatewise Boolean XOR, `isingSpinProd A` factors with parity sign $(-1)^{|A|}$. -/
theorem isingSpinProd_xor {V : Type*} (A : Finset V) (ω τ : V → Bool) :
    isingSpinProd A (fun v ↦ Bool.xor (ω v) (τ v)) =
      (-1 : ℝ) ^ A.card * (isingSpinProd A ω * isingSpinProd A τ) := by
  simp only [isingSpinProd_def, isingSpin_xor]
  simp_rw [show ∀ v : V, -(isingSpin (ω v) * isingSpin (τ v)) =
      (-1 : ℝ) * (isingSpin (ω v) * isingSpin (τ v)) from fun _ ↦ by ring,
    Finset.prod_mul_distrib, Finset.prod_const]

/-- Walsh–Fourier character orthogonality on the Boolean hypercube `V → Bool`:
$\sum_{\omega \in \{0, 1\}^V} \sigma_A(\omega) = 2^{|V|} \mathbf{1}_{A = \emptyset}$. -/
theorem sum_isingSpinProd_univ {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    (∑ ω : V → Bool, isingSpinProd A ω) =
      if A = ∅ then (2 : ℝ) ^ Fintype.card V else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp only [isingSpinProd_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hA h).elim]
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hA
    let τ : (V → Bool) → (V → Bool) := fun ω ↦ Function.update ω v (!ω v)
    have hτ : Function.Involutive τ := fun ω ↦ by
      ext x; by_cases hx : x = v <;> simp [τ, hx]
    have hflip : ∀ ω : V → Bool, isingSpinProd A (τ ω) = -isingSpinProd A ω := fun ω ↦ by
      simp only [isingSpinProd_def]
      rw [← Finset.mul_prod_erase _ _ hv, ← Finset.mul_prod_erase _ _ hv]
      have hrest :
          (∏ x ∈ A.erase v, isingSpin (τ ω x)) = ∏ x ∈ A.erase v, isingSpin (ω x) :=
        Finset.prod_congr rfl fun x hx ↦ by simp [τ, (Finset.mem_erase.mp hx).1]
      rw [hrest]; simp [τ]
    have hsum : (∑ ω : V → Bool, isingSpinProd A (τ ω)) = ∑ ω : V → Bool, isingSpinProd A ω :=
      Equiv.sum_comp hτ.toPerm (isingSpinProd A)
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum
    linarith

/-- At zero coupling $J = 0$, the Gibbs expectation of $\sigma_A$ equals $1$ if $A = \emptyset$
and $0$ otherwise. -/
theorem multiBodyIsingExpect_zero_isingSpinProd {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) :
    multiBodyIsingExpect (0 : Finset V → ℝ) (isingSpinProd A) = if A = ∅ then 1 else 0 := by
  rw [multiBodyIsingExpect_eq_sum, multiBodyIsingPartition_zero]
  simp only [multiBodyIsingWeight_zero, one_mul, sum_isingSpinProd_univ]
  split_ifs
  · exact div_self (by positivity)
  · exact zero_div _

end SpinAlgebraAndWalsh

section GKS

private lemma isingSpinProd_sq_one {V : Type*} (A : Finset V) (ω : V → Bool) :
    isingSpinProd A ω ^ 2 = 1 := by
  simp only [isingSpinProd_def, ← Finset.prod_pow, isingSpin_sq, Finset.prod_const_one]

private lemma abs_isingSpinProd_one {V : Type*} (A : Finset V) (ω : V → Bool) :
    |isingSpinProd A ω| = 1 := by
  simp only [isingSpinProd_def, Finset.abs_prod, abs_isingSpin, Finset.prod_const_one]

private def spinBeqPerm {V : Type*} (ω : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun τ v := ω v == τ v
  invFun τ v := ω v == τ v
  left_inv τ := funext fun v ↦ by dsimp only; cases ω v <;> cases τ v <;> rfl
  right_inv τ := funext fun v ↦ by dsimp only; cases ω v <;> cases τ v <;> rfl

private def IsNonnegSpinPoly {V : Type*} [Fintype V] (f : (V → Bool) → ℝ) : Prop :=
  ∃ c : Finset V → ℝ, (∀ S, 0 ≤ c S) ∧ ∀ ω, f ω = ∑ S : Finset V, c S * isingSpinProd S ω

private lemma isNonnegSpinPoly_const {V : Type*} [Fintype V] {r : ℝ} (hr : 0 ≤ r) :
    IsNonnegSpinPoly (fun _ : V → Bool ↦ r) := by
  classical
  exact ⟨fun S ↦ if S = ∅ then r else 0,
    fun _ ↦ by dsimp only; split_ifs; exacts [hr, le_rfl],
    fun _ ↦ by simp [isingSpinProd_empty]⟩

private lemma isNonnegSpinPoly_isingSpinProd {V : Type*} [Fintype V] (A : Finset V) :
    IsNonnegSpinPoly (isingSpinProd A) := by
  classical
  exact ⟨fun S ↦ if S = A then 1 else 0,
    fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    fun _ ↦ by simp⟩

private lemma isNonnegSpinPoly_add {V : Type*} [Fintype V] {f g : (V → Bool) → ℝ}
    (hf : IsNonnegSpinPoly f) (hg : IsNonnegSpinPoly g) :
    IsNonnegSpinPoly (fun ω ↦ f ω + g ω) := by
  rcases hf with ⟨c₁, hc₁, hf⟩; rcases hg with ⟨c₂, hc₂, hg⟩
  exact ⟨fun S ↦ c₁ S + c₂ S, fun S ↦ add_nonneg (hc₁ S) (hc₂ S),
    fun ω ↦ by simp only [hf ω, hg ω, add_mul, Finset.sum_add_distrib]⟩

private lemma isNonnegSpinPoly_smul {V : Type*} [Fintype V] {r : ℝ} (hr : 0 ≤ r)
    {f : (V → Bool) → ℝ} (hf : IsNonnegSpinPoly f) :
    IsNonnegSpinPoly (fun ω ↦ r * f ω) := by
  rcases hf with ⟨c, hc, hf⟩
  exact ⟨fun S ↦ r * c S, fun S ↦ mul_nonneg hr (hc S),
    fun ω ↦ by simp only [hf ω, Finset.mul_sum, mul_assoc]⟩

private lemma isNonnegSpinPoly_mul {V : Type*} [Fintype V] {f g : (V → Bool) → ℝ}
    (hf : IsNonnegSpinPoly f) (hg : IsNonnegSpinPoly g) :
    IsNonnegSpinPoly (fun ω ↦ f ω * g ω) := by
  classical
  rcases hf with ⟨c₁, hc₁, hf⟩; rcases hg with ⟨c₂, hc₂, hg⟩
  refine ⟨fun U ↦ ∑ S : Finset V, ∑ T : Finset V, if symmDiff S T = U then c₁ S * c₂ T else 0,
    fun U ↦ Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun T _ ↦ by
      split_ifs; exacts [mul_nonneg (hc₁ S) (hc₂ T), le_rfl], fun ω ↦ ?_⟩
  dsimp only
  rw [hf ω, hg ω, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    (∑ S : Finset V, ∑ T : Finset V, c₁ S * isingSpinProd S ω * (c₂ T * isingSpinProd T ω))
      = ∑ S : Finset V, ∑ T : Finset V,
          ∑ U : Finset V, (if symmDiff S T = U then c₁ S * c₂ T else 0) * isingSpinProd U ω :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            ← isingSpinProd_mul_isingSpinProd]
          ring
    _ = ∑ U : Finset V,
          (∑ S : Finset V, ∑ T : Finset V, if symmDiff S T = U then c₁ S * c₂ T else 0) *
            isingSpinProd U ω := by
        trans (∑ S : Finset V, ∑ U : Finset V, ∑ T : Finset V,
            (if symmDiff S T = U then c₁ S * c₂ T else 0) * isingSpinProd U ω)
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.sum_mul]

private lemma isNonnegSpinPoly_sum {V ι : Type*} [Fintype V] (s : Finset ι)
    {f : ι → (V → Bool) → ℝ} (hf : ∀ i ∈ s, IsNonnegSpinPoly (f i)) :
    IsNonnegSpinPoly (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isNonnegSpinPoly_const (V := V) le_rfl
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using
      isNonnegSpinPoly_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isNonnegSpinPoly_pow {V : Type*} [Fintype V] {f : (V → Bool) → ℝ}
    (hf : IsNonnegSpinPoly f) : ∀ n : ℕ, IsNonnegSpinPoly (fun ω ↦ f ω ^ n)
  | 0 => by simpa only [pow_zero] using isNonnegSpinPoly_const (V := V) zero_le_one
  | n + 1 => by simpa only [pow_succ] using isNonnegSpinPoly_mul (isNonnegSpinPoly_pow hf n) hf

private lemma sum_mul_exp_nonneg_of_isNonnegSpinPoly {V : Type*} [Fintype V] [DecidableEq V]
    {f g : (V → Bool) → ℝ} (hf : IsNonnegSpinPoly f) (hg : IsNonnegSpinPoly g) :
    0 ≤ ∑ ω : V → Bool, f ω * Real.exp (g ω) := by
  have hpart : ∀ N : ℕ,
      0 ≤ ∑ ω : V → Bool, f ω * ∑ n ∈ Finset.range N, g ω ^ n / (n.factorial : ℝ) := by
    intro N
    rcases isNonnegSpinPoly_mul hf (isNonnegSpinPoly_sum (Finset.range N) fun n _ ↦ by
      have hinv : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹ := by positivity
      simpa only [div_eq_inv_mul] using isNonnegSpinPoly_smul hinv (isNonnegSpinPoly_pow hg n))
      with ⟨c, hc, hrepr⟩
    simp_rw [div_eq_inv_mul]
    rw [Finset.sum_congr rfl fun ω _ ↦ hrepr ω, Finset.sum_comm]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    rw [← Finset.mul_sum, sum_isingSpinProd_univ]
    refine mul_nonneg (hc S) ?_
    split_ifs
    · positivity
    · exact le_rfl
  have htend :
      Tendsto (fun N : ℕ ↦
          ∑ ω : V → Bool, f ω * ∑ n ∈ Finset.range N, g ω ^ n / (n.factorial : ℝ))
        atTop (nhds (∑ ω : V → Bool, f ω * Real.exp (g ω))) :=
    tendsto_finsetSum Finset.univ fun ω _ ↦ by
      have hexp : HasSum (fun n : ℕ ↦ g ω ^ n / (n.factorial : ℝ)) (Real.exp (g ω)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (g ω)
      exact hexp.tendsto_sum_nat.const_mul (f ω)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hpart)

/-- **Griffiths–Kelly–Sherman first inequality (GKS I)**: for nonnegative multi-body couplings
$J_B \ge 0$, every multi-spin Gibbs expectation $\langle \sigma_A \rangle_J$ is nonnegative. -/
theorem multiBodyIsingExpect_isingSpinProd_nonneg {V : Type*} [Fintype V]
    {J : Finset V → ℝ} (hJ : ∀ B, 0 ≤ J B) (A : Finset V) :
    0 ≤ multiBodyIsingExpect J (isingSpinProd A) := by
  classical
  rw [multiBodyIsingExpect_eq_sum]
  refine div_nonneg ?_ (multiBodyIsingPartition_pos J).le
  have hsum :
      (∑ ω : V → Bool, multiBodyIsingWeight J ω * isingSpinProd A ω) =
        ∑ ω : V → Bool, isingSpinProd A ω *
          Real.exp (∑ B : Finset V, J B * isingSpinProd B ω) :=
    Finset.sum_congr rfl fun ω _ ↦ by rw [multiBodyIsingWeight_eq_exp_sum, mul_comm]
  rw [hsum]
  exact sum_mul_exp_nonneg_of_isNonnegSpinPoly (isNonnegSpinPoly_isingSpinProd A)
    ⟨J, hJ, fun _ ↦ rfl⟩

/-- **GKS I for nonnegative spin-product expansions**: for nonnegative couplings $J_B \ge 0$ and
nonnegative coefficients $c_A \ge 0$, $\langle \sum_A c_A \sigma_A \rangle_J \ge 0$. -/
theorem multiBodyIsingExpect_nonneg_of_nonneg_spinExpansion {V : Type*} [Fintype V]
    {J : Finset V → ℝ} (hJ : ∀ B, 0 ≤ J B) {c : Finset V → ℝ} (hc : ∀ A, 0 ≤ c A) :
    0 ≤ multiBodyIsingExpect J (fun ω ↦ ∑ A : Finset V, c A * isingSpinProd A ω) := by
  rw [multiBodyIsingExpect_sum]
  refine Finset.sum_nonneg fun A _ ↦ ?_
  rw [multiBodyIsingExpect_smul]
  exact mul_nonneg (hc A) (multiBodyIsingExpect_isingSpinProd_nonneg hJ A)

/-- **Griffiths–Kelly–Sherman second inequality (GKS II)**: for nonnegative multi-body couplings
$J_C \ge 0$, any two multi-spin observables $\sigma_A$ and $\sigma_B$ have nonnegative Gibbs
covariance $\mathrm{Cov}_J(\sigma_A, \sigma_B) \ge 0$. -/
theorem multiBodyIsingCov_isingSpinProd_nonneg {V : Type*} [Fintype V]
    {J : Finset V → ℝ} (hJ : ∀ C, 0 ≤ J C) (A B : Finset V) :
    0 ≤ multiBodyIsingCov J (isingSpinProd A) (isingSpinProd B) := by
  classical
  rw [multiBodyIsingCov_def]
  have hZ : 0 < multiBodyIsingPartition J := multiBodyIsingPartition_pos J
  have hdouble :
      multiBodyIsingExpect J (fun ω ↦ isingSpinProd A ω * isingSpinProd B ω) -
          multiBodyIsingExpect J (isingSpinProd A) * multiBodyIsingExpect J (isingSpinProd B) =
        (∑ ω : V → Bool, ∑ ω' : V → Bool,
            multiBodyIsingWeight J ω * multiBodyIsingWeight J ω' *
              (isingSpinProd A ω * (isingSpinProd B ω - isingSpinProd B ω'))) /
          (multiBodyIsingPartition J * multiBodyIsingPartition J) := by
    rw [multiBodyIsingExpect_eq_sum, multiBodyIsingExpect_eq_sum, multiBodyIsingExpect_eq_sum]
    have hnum₁ :
        (∑ ω : V → Bool, multiBodyIsingWeight J ω * (isingSpinProd A ω * isingSpinProd B ω)) *
            multiBodyIsingPartition J =
          ∑ ω : V → Bool, ∑ ω' : V → Bool,
            multiBodyIsingWeight J ω * multiBodyIsingWeight J ω' *
              (isingSpinProd A ω * isingSpinProd B ω) := by
      rw [multiBodyIsingPartition_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω' _ ↦ by ring
    have hnum₂ :
        (∑ ω : V → Bool, multiBodyIsingWeight J ω * isingSpinProd A ω) *
            (∑ ω' : V → Bool, multiBodyIsingWeight J ω' * isingSpinProd B ω') =
          ∑ ω : V → Bool, ∑ ω' : V → Bool,
            multiBodyIsingWeight J ω * multiBodyIsingWeight J ω' *
              (isingSpinProd A ω * isingSpinProd B ω') := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω' _ ↦ by ring
    have hdiv :
        (∑ ω : V → Bool, multiBodyIsingWeight J ω * (isingSpinProd A ω * isingSpinProd B ω)) /
            multiBodyIsingPartition J =
          ((∑ ω : V → Bool, multiBodyIsingWeight J ω * (isingSpinProd A ω * isingSpinProd B ω)) *
              multiBodyIsingPartition J) /
            (multiBodyIsingPartition J * multiBodyIsingPartition J) := by
      rw [mul_div_mul_right _ _ hZ.ne']
    rw [hdiv, div_mul_div_comm, ← sub_div, hnum₁, hnum₂, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω' _ ↦ by ring
  rw [hdouble]
  refine div_nonneg ?_ (mul_pos hZ hZ).le
  have hginibre :
      (∑ ω : V → Bool, ∑ ω' : V → Bool,
          multiBodyIsingWeight J ω * multiBodyIsingWeight J ω' *
            (isingSpinProd A ω * (isingSpinProd B ω - isingSpinProd B ω'))) =
        ∑ τ : V → Bool, (1 - isingSpinProd B τ) *
          ∑ ω : V → Bool,
            multiBodyIsingWeight (fun C ↦ J C * (1 + isingSpinProd C τ)) ω *
              isingSpinProd (symmDiff A B) ω := by
    trans (∑ ω : V → Bool, ∑ τ : V → Bool,
        (1 - isingSpinProd B τ) *
          (multiBodyIsingWeight (fun C ↦ J C * (1 + isingSpinProd C τ)) ω *
            isingSpinProd (symmDiff A B) ω))
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Equiv.sum_comp (spinBeqPerm ω)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      change multiBodyIsingWeight J ω * multiBodyIsingWeight J (fun v ↦ ω v == τ v) *
          (isingSpinProd A ω * (isingSpinProd B ω - isingSpinProd B (fun v ↦ ω v == τ v))) = _
      have hw :
          multiBodyIsingWeight J ω * multiBodyIsingWeight J (fun v ↦ ω v == τ v) =
            multiBodyIsingWeight (fun C ↦ J C * (1 + isingSpinProd C τ)) ω := by
        simp only [multiBodyIsingWeight_eq_exp_sum, ← Real.exp_add, isingSpinProd_beq]
        congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun C _ ↦ by ring
      rw [hw, isingSpinProd_beq]
      have hprod :
          isingSpinProd A ω * (isingSpinProd B ω - isingSpinProd B ω * isingSpinProd B τ) =
            (1 - isingSpinProd B τ) * (isingSpinProd A ω * isingSpinProd B ω) := by ring
      rw [hprod, isingSpinProd_mul_isingSpinProd]
      ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [Finset.mul_sum]
  rw [hginibre]
  refine Finset.sum_nonneg fun τ _ ↦ ?_
  have h1B : 0 ≤ 1 - isingSpinProd B τ := by
    have habs := abs_isingSpinProd_one B τ
    linarith [le_abs_self (isingSpinProd B τ)]
  refine mul_nonneg h1B ?_
  have hJτ : ∀ C : Finset V, 0 ≤ J C * (1 + isingSpinProd C τ) := fun C ↦ by
    have habs := abs_isingSpinProd_one C τ
    exact mul_nonneg (hJ C) (by linarith [neg_abs_le (isingSpinProd C τ)])
  have hgks1 := multiBodyIsingExpect_isingSpinProd_nonneg hJτ (symmDiff A B)
  rw [multiBodyIsingExpect_eq_sum] at hgks1
  have hpos := multiBodyIsingPartition_pos (fun C ↦ J C * (1 + isingSpinProd C τ))
  exact ((div_nonneg_iff.mp hgks1).resolve_right fun ⟨_, hle⟩ ↦ (not_lt_of_ge hle hpos).elim).1

/-- **GKS II for nonnegative spin-product expansions**: for nonnegative couplings $J_C \ge 0$ and
observables with nonnegative Walsh–Fourier coefficients $a_A, b_B \ge 0$, their Gibbs covariance
is nonnegative. -/
theorem multiBodyIsingCov_nonneg_of_nonneg_spinExpansion {V : Type*} [Fintype V]
    {J : Finset V → ℝ} (hJ : ∀ C, 0 ≤ J C)
    {a b : Finset V → ℝ} (ha : ∀ A, 0 ≤ a A) (hb : ∀ B, 0 ≤ b B) :
    0 ≤ multiBodyIsingCov J (fun ω ↦ ∑ A : Finset V, a A * isingSpinProd A ω)
      (fun ω ↦ ∑ B : Finset V, b B * isingSpinProd B ω) := by
  rw [multiBodyIsingCov_sum_left]
  refine Finset.sum_nonneg fun A _ ↦ ?_
  rw [multiBodyIsingCov_smul_left, multiBodyIsingCov_comm, multiBodyIsingCov_sum_left]
  refine mul_nonneg (ha A) (Finset.sum_nonneg fun B _ ↦ ?_)
  rw [multiBodyIsingCov_smul_left, multiBodyIsingCov_comm]
  exact mul_nonneg (hb B) (multiBodyIsingCov_isingSpinProd_nonneg hJ A B)

end GKS

section DirectionalDerivAndMonotonicity

/-- Directional derivative of the unnormalized Boltzmann weight along the affine coupling ray
$s \mapsto J + s K$. -/
theorem hasDerivAt_multiBodyIsingWeight_line {V : Type*} [Fintype V]
    (J K : Finset V → ℝ) (ω : V → Bool) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multiBodyIsingWeight (fun B ↦ J B + s * K B) ω)
      (multiBodyIsingWeight (fun C ↦ J C + t * K C) ω *
        ∑ B : Finset V, K B * isingSpinProd B ω) t := by
  have hlin :
      HasDerivAt (fun s : ℝ ↦ ∑ B : Finset V, (J B + s * K B) * isingSpinProd B ω)
        (∑ B : Finset V, K B * isingSpinProd B ω) t := by
    refine (HasDerivAt.fun_sum fun B (_ : B ∈ Finset.univ) ↦
      (((hasDerivAt_id' t).mul_const (K B)).const_add (J B)).mul_const
        (isingSpinProd B ω)).congr_deriv ?_
    simp only [one_mul]
  have hexp := hlin.exp
  simp_rw [← multiBodyIsingWeight_eq_exp_sum] at hexp
  exact hexp

private lemma sum_weight_mul_spinLinear_div {V : Type*} [Fintype V] [DecidableEq V]
    (J K : Finset V → ℝ) (f : (V → Bool) → ℝ) :
    (∑ ω : V → Bool,
        (multiBodyIsingWeight J ω * ∑ B : Finset V, K B * isingSpinProd B ω) * f ω) /
      multiBodyIsingPartition J =
    ∑ B : Finset V, K B * multiBodyIsingExpect J (fun ω ↦ f ω * isingSpinProd B ω) := by
  have hswap :
      (∑ ω : V → Bool,
          (multiBodyIsingWeight J ω * ∑ B : Finset V, K B * isingSpinProd B ω) * f ω) =
        ∑ B : Finset V, K B *
          ∑ ω : V → Bool, multiBodyIsingWeight J ω * (f ω * isingSpinProd B ω) := by
    trans (∑ ω : V → Bool, ∑ B : Finset V,
        K B * (multiBodyIsingWeight J ω * (f ω * isingSpinProd B ω)))
    · exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun B _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun B _ ↦ by rw [Finset.mul_sum]
  rw [hswap, Finset.sum_div]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [mul_div_assoc, ← multiBodyIsingExpect_eq_sum]

/-- Directional derivative of the multi-body partition function along $s \mapsto J + s K$:
$Z'_{J + t K} = Z_{J + t K} \sum_{B \subseteq V} K_B \langle \sigma_B \rangle_{J + t K}$. -/
theorem hasDerivAt_multiBodyIsingPartition_line {V : Type*} [Fintype V]
    (J K : Finset V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multiBodyIsingPartition (fun B ↦ J B + s * K B))
      (multiBodyIsingPartition (fun C ↦ J C + t * K C) *
        ∑ B : Finset V,
          K B * multiBodyIsingExpect (fun C ↦ J C + t * K C) (isingSpinProd B)) t := by
  classical
  let Jt : Finset V → ℝ := fun C ↦ J C + t * K C
  rw [show (fun s : ℝ ↦ multiBodyIsingPartition (fun B ↦ J B + s * K B)) =
      fun s : ℝ ↦ ∑ ω : V → Bool, multiBodyIsingWeight (fun B ↦ J B + s * K B) ω from
    funext fun _ ↦ multiBodyIsingPartition_eq_sum _]
  refine (HasDerivAt.fun_sum fun ω (_ : ω ∈ Finset.univ) ↦
    hasDerivAt_multiBodyIsingWeight_line J K ω t).congr_deriv ?_
  have h1 := sum_weight_mul_spinLinear_div Jt K (fun _ ↦ 1)
  simp only [mul_one, one_mul] at h1
  have hZne : multiBodyIsingPartition Jt ≠ 0 := multiBodyIsingPartition_ne_zero Jt
  exact (div_eq_iff hZne).mp h1 |>.trans (mul_comm _ _)

/-- Directional derivative of a multi-body Gibbs expectation along the affine coupling ray
$s \mapsto J + s K$:
$\frac{d}{ds}\big|_{s = t} \langle f \rangle_{J + s K} =
\sum_{B \subseteq V} K_B \,\mathrm{Cov}_{J + t K}(f, \sigma_B)$. -/
theorem hasDerivAt_multiBodyIsingExpect_line {V : Type*} [Fintype V]
    (J K : Finset V → ℝ) (f : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multiBodyIsingExpect (fun B ↦ J B + s * K B) f)
      (∑ B : Finset V,
        K B * multiBodyIsingCov (fun C ↦ J C + t * K C) f (isingSpinProd B)) t := by
  classical
  let Jt : Finset V → ℝ := fun C ↦ J C + t * K C
  rw [show (fun s : ℝ ↦ multiBodyIsingExpect (fun B ↦ J B + s * K B) f) =
      fun s : ℝ ↦
        (∑ ω : V → Bool, multiBodyIsingWeight (fun B ↦ J B + s * K B) ω * f ω) /
          multiBodyIsingPartition (fun B ↦ J B + s * K B) from
    funext fun _ ↦ multiBodyIsingExpect_eq_sum _ f]
  have hnum :
      HasDerivAt
        (fun s : ℝ ↦ ∑ ω : V → Bool, multiBodyIsingWeight (fun B ↦ J B + s * K B) ω * f ω)
        (∑ ω : V → Bool,
          (multiBodyIsingWeight Jt ω * ∑ B : Finset V, K B * isingSpinProd B ω) * f ω) t :=
    HasDerivAt.fun_sum fun ω (_ : ω ∈ Finset.univ) ↦
      (hasDerivAt_multiBodyIsingWeight_line J K ω t).mul_const (f ω)
  have hden := hasDerivAt_multiBodyIsingPartition_line J K t
  have hZne : multiBodyIsingPartition Jt ≠ 0 := multiBodyIsingPartition_ne_zero Jt
  refine (hnum.div hden hZne).congr_deriv ?_
  have hsplit :
      ((∑ ω : V → Bool,
            (multiBodyIsingWeight Jt ω * ∑ B : Finset V, K B * isingSpinProd B ω) * f ω) *
          multiBodyIsingPartition Jt -
        (∑ ω : V → Bool, multiBodyIsingWeight Jt ω * f ω) *
          (multiBodyIsingPartition Jt *
            ∑ B : Finset V, K B * multiBodyIsingExpect Jt (isingSpinProd B))) /
        multiBodyIsingPartition Jt ^ 2 =
      (∑ ω : V → Bool,
          (multiBodyIsingWeight Jt ω * ∑ B : Finset V, K B * isingSpinProd B ω) * f ω) /
        multiBodyIsingPartition Jt -
      multiBodyIsingExpect Jt f *
        ∑ B : Finset V, K B * multiBodyIsingExpect Jt (isingSpinProd B) := by
    rw [multiBodyIsingExpect_eq_sum]
    field_simp [hZne]
  change ((∑ ω : V → Bool,
            (multiBodyIsingWeight Jt ω * ∑ B : Finset V, K B * isingSpinProd B ω) * f ω) *
          multiBodyIsingPartition Jt -
        (∑ ω : V → Bool, multiBodyIsingWeight Jt ω * f ω) *
          (multiBodyIsingPartition Jt *
            ∑ B : Finset V, K B * multiBodyIsingExpect Jt (isingSpinProd B))) /
        multiBodyIsingPartition Jt ^ 2 =
      ∑ B : Finset V, K B * multiBodyIsingCov Jt f (isingSpinProd B)
  rw [hsplit, sum_weight_mul_spinLinear_div Jt K f, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [multiBodyIsingCov_def]; ring

/-- **Multi-body GKS coupling monotonicity**: for $0 \le J_1 \le J_2$ and any observable
$f(\omega) = \sum_{A \subseteq V} c_A \sigma_A(\omega)$ with nonnegative Walsh–Fourier
coefficients $c_A \ge 0$, $\langle f \rangle_{J_1} \le \langle f \rangle_{J_2}$. -/
theorem multiBodyIsingExpect_mono_of_nonneg_spinExpansion {V : Type*} [Fintype V]
    {J₁ J₂ : Finset V → ℝ} (hJ₁ : ∀ B, 0 ≤ J₁ B) (hJ : ∀ B, J₁ B ≤ J₂ B)
    {c : Finset V → ℝ} (hc : ∀ A, 0 ≤ c A) :
    multiBodyIsingExpect J₁ (fun ω ↦ ∑ A : Finset V, c A * isingSpinProd A ω) ≤
      multiBodyIsingExpect J₂ (fun ω ↦ ∑ A : Finset V, c A * isingSpinProd A ω) := by
  let f : (V → Bool) → ℝ := fun ω ↦ ∑ A : Finset V, c A * isingSpinProd A ω
  let K : Finset V → ℝ := fun B ↦ J₂ B - J₁ B
  let Φ : ℝ → ℝ := fun s ↦ multiBodyIsingExpect (fun B ↦ J₁ B + s * K B) f
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (∑ B : Finset V, K B * multiBodyIsingCov (fun C ↦ J₁ C + t * K C) f (isingSpinProd B)) t :=
    fun t ↦ hasDerivAt_multiBodyIsingExpect_line J₁ K f t
  have hΦ_diff : Differentiable ℝ Φ := fun t ↦ (hΦ_deriv t).differentiableAt
  have hmono : MonotoneOn Φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hΦ_diff.continuous.continuousOn
      hΦ_diff.differentiableOn fun t ht ↦ ?_
    have ht₀ : 0 ≤ t := (Set.mem_Icc.mp (interior_subset ht)).1
    rw [(hΦ_deriv t).deriv]
    refine Finset.sum_nonneg fun B _ ↦ ?_
    have hKB : 0 ≤ K B := sub_nonneg.mpr (hJ B)
    have hJt : ∀ C, 0 ≤ J₁ C + t * K C := fun C ↦
      add_nonneg (hJ₁ C) (mul_nonneg ht₀ (sub_nonneg.mpr (hJ C)))
    refine mul_nonneg hKB ?_
    dsimp only [f]
    rw [multiBodyIsingCov_sum_left]
    refine Finset.sum_nonneg fun A _ ↦ ?_
    rw [multiBodyIsingCov_smul_left]
    exact mul_nonneg (hc A) (multiBodyIsingCov_isingSpinProd_nonneg hJt A B)
  have h01 : Φ 0 ≤ Φ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : (fun B ↦ J₁ B + (0 : ℝ) * K B) = J₁ := funext fun B ↦ by simp
  have h1 : (fun B ↦ J₁ B + (1 : ℝ) * K B) = J₂ := funext fun B ↦ by simp [K]
  dsimp only [Φ] at h01
  rwa [h0, h1] at h01

/-- Coupling monotonicity for individual multi-spin observables: for $0 \le J_1 \le J_2$ and every
$A \subseteq V$, $\langle \sigma_A \rangle_{J_1} \le \langle \sigma_A \rangle_{J_2}$. -/
theorem multiBodyIsingExpect_isingSpinProd_mono {V : Type*} [Fintype V]
    {J₁ J₂ : Finset V → ℝ} (hJ₁ : ∀ B, 0 ≤ J₁ B) (hJ : ∀ B, J₁ B ≤ J₂ B) (A : Finset V) :
    multiBodyIsingExpect J₁ (isingSpinProd A) ≤ multiBodyIsingExpect J₂ (isingSpinProd A) := by
  classical
  have hexp :
      isingSpinProd A = fun ω : V → Bool ↦
        ∑ S : Finset V, (if S = A then (1 : ℝ) else 0) * isingSpinProd S ω := by
    ext ω; simp
  rw [hexp]
  exact multiBodyIsingExpect_mono_of_nonneg_spinExpansion hJ₁ hJ fun S ↦ by
    split_ifs <;> norm_num

end DirectionalDerivAndMonotonicity

section Benchmarks

private lemma exp_mul_isingSpinProd {V : Type*} (u : ℝ) (A : Finset V) (ω : V → Bool) :
    Real.exp (u * isingSpinProd A ω) = Real.cosh u + Real.sinh u * isingSpinProd A ω := by
  rcases sq_eq_one_iff.mp (isingSpinProd_sq_one A ω) with h | h
  · rw [h, mul_one, mul_one, Real.cosh_add_sinh]
  · rw [h, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Genuine four-body ferromagnetic plaquette plus external field on `Fin 4` exhibiting strictly
positive multi-spin expectation and strictly positive covariance in GKS I and GKS II. -/
theorem exists_fin4_multiBody_gks_strict_pos :
    ∃ J : Finset (Fin 4) → ℝ,
      (∀ B, 0 ≤ J B) ∧
        0 < J ({0, 1, 2, 3} : Finset (Fin 4)) ∧
        0 < multiBodyIsingExpect J (isingSpinProd ({1, 2, 3} : Finset (Fin 4))) ∧
        0 < multiBodyIsingCov J (isingSpinProd ({0} : Finset (Fin 4)))
          (isingSpinProd ({1, 2, 3} : Finset (Fin 4))) := by
  let P : Finset (Fin 4) := {0, 1, 2, 3}
  let S₀ : Finset (Fin 4) := {0}
  let S₁₂₃ : Finset (Fin 4) := {1, 2, 3}
  let J : Finset (Fin 4) → ℝ := fun B ↦ if B = P then 1 else if B = S₀ then 1 else 0
  have hPS₀ : P ≠ S₀ := by decide
  have hweight : ∀ ω : Fin 4 → Bool,
      multiBodyIsingWeight J ω =
        Real.cosh 1 ^ 2 +
          Real.cosh 1 * Real.sinh 1 * isingSpinProd P ω +
          Real.cosh 1 * Real.sinh 1 * isingSpinProd S₀ ω +
          Real.sinh 1 ^ 2 * isingSpinProd S₁₂₃ ω := by
    intro ω
    have hsum :
        (∑ B : Finset (Fin 4), J B * isingSpinProd B ω) =
          1 * isingSpinProd P ω + 1 * isingSpinProd S₀ ω := by
      have hsplit :
          (∑ B : Finset (Fin 4), J B * isingSpinProd B ω) =
            (∑ B : Finset (Fin 4), if B = P then isingSpinProd B ω else 0) +
              ∑ B : Finset (Fin 4), if B = S₀ then isingSpinProd B ω else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        dsimp only [J]
        by_cases hBP : B = P
        · subst hBP; simp [hPS₀]
        · by_cases hBS : B = S₀
          · subst hBS; simp [hPS₀.symm]
          · simp [hBP, hBS]
      rw [hsplit]
      simp
    rw [multiBodyIsingWeight_eq_exp_sum, hsum, Real.exp_add, exp_mul_isingSpinProd,
      exp_mul_isingSpinProd]
    have hmul : isingSpinProd P ω * isingSpinProd S₀ ω = isingSpinProd S₁₂₃ ω := by
      rw [isingSpinProd_mul_isingSpinProd]
      have hsd : symmDiff P S₀ = S₁₂₃ := by decide
      rw [hsd]
    linear_combination Real.sinh 1 ^ 2 * hmul
  have hZ : multiBodyIsingPartition J = 16 * Real.cosh 1 ^ 2 := by
    rw [multiBodyIsingPartition_eq_sum]
    simp_rw [hweight, Finset.sum_add_distrib, ← Finset.mul_sum, sum_isingSpinProd_univ]
    have hPne : P ≠ ∅ := by decide
    have hS₀ne : S₀ ≠ ∅ := by decide
    have hS₁₂₃ne : S₁₂₃ ≠ ∅ := by decide
    simp only [hPne, hS₀ne, hS₁₂₃ne, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hexp_eval : ∀ A : Finset (Fin 4),
      multiBodyIsingExpect J (isingSpinProd A) =
        ((if A = ∅ then Real.cosh 1 ^ 2 else 0) +
          (if P = A then Real.cosh 1 * Real.sinh 1 else 0) +
          (if S₀ = A then Real.cosh 1 * Real.sinh 1 else 0) +
          (if S₁₂₃ = A then Real.sinh 1 ^ 2 else 0)) / Real.cosh 1 ^ 2 := by
    intro A
    rw [multiBodyIsingExpect_eq_sum, hZ]
    have hnum :
        (∑ ω : Fin 4 → Bool, multiBodyIsingWeight J ω * isingSpinProd A ω) =
          16 * ((if A = ∅ then Real.cosh 1 ^ 2 else 0) +
            (if P = A then Real.cosh 1 * Real.sinh 1 else 0) +
            (if S₀ = A then Real.cosh 1 * Real.sinh 1 else 0) +
            (if S₁₂₃ = A then Real.sinh 1 ^ 2 else 0)) := by
      have hterm : ∀ ω : Fin 4 → Bool,
          multiBodyIsingWeight J ω * isingSpinProd A ω =
            Real.cosh 1 ^ 2 * isingSpinProd A ω +
              Real.cosh 1 * Real.sinh 1 * isingSpinProd (symmDiff P A) ω +
              Real.cosh 1 * Real.sinh 1 * isingSpinProd (symmDiff S₀ A) ω +
              Real.sinh 1 ^ 2 * isingSpinProd (symmDiff S₁₂₃ A) ω := fun ω ↦ by
        rw [hweight ω]
        simp only [add_mul, mul_assoc, isingSpinProd_mul_isingSpinProd]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_isingSpinProd_univ,
        Finset.symmDiff_eq_empty, Fintype.card_fin]
      split_ifs <;> ring
    rw [hnum, mul_div_mul_left _ _ (by norm_num : (16 : ℝ) ≠ 0)]
  have hcpos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hspos : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  refine ⟨J, fun B ↦ by dsimp only [J]; split_ifs <;> norm_num, by simp [J, P], ?_, ?_⟩
  · change 0 < multiBodyIsingExpect J (isingSpinProd S₁₂₃)
    rw [hexp_eval S₁₂₃]
    have h1 : S₁₂₃ ≠ ∅ := by decide
    have h2 : P ≠ S₁₂₃ := by decide
    have h3 : S₀ ≠ S₁₂₃ := by decide
    simp only [h1, h2, h3, ↓reduceIte, zero_add]
    positivity
  · change 0 < multiBodyIsingCov J (isingSpinProd S₀) (isingSpinProd S₁₂₃)
    rw [multiBodyIsingCov_def]
    have hprod :
        (fun ω : Fin 4 → Bool ↦ isingSpinProd S₀ ω * isingSpinProd S₁₂₃ ω) = isingSpinProd P := by
      ext ω; rw [isingSpinProd_mul_isingSpinProd]
      have hsd : symmDiff S₀ S₁₂₃ = P := by decide
      rw [hsd]
    rw [hprod, hexp_eval P, hexp_eval S₀, hexp_eval S₁₂₃]
    have hP0 : P ≠ ∅ := by decide
    have hS00 : S₀ ≠ ∅ := by decide
    have hS1230 : S₁₂₃ ≠ ∅ := by decide
    have hPS123 : P ≠ S₁₂₃ := by decide
    have hS0S123 : S₀ ≠ S₁₂₃ := by decide
    simp only [hP0, hS00, hS1230, hPS₀, hPS₀.symm, hPS123, hPS123.symm, hS0S123, hS0S123.symm,
      ↓reduceIte, zero_add, add_zero]
    have hcov_eq :
        Real.cosh 1 * Real.sinh 1 / Real.cosh 1 ^ 2 -
          Real.cosh 1 * Real.sinh 1 / Real.cosh 1 ^ 2 * (Real.sinh 1 ^ 2 / Real.cosh 1 ^ 2) =
        Real.sinh 1 / Real.cosh 1 ^ 3 := by
      rw [show Real.sinh 1 ^ 2 = Real.cosh 1 ^ 2 - 1 by linarith [Real.cosh_sq_sub_sinh_sq 1]]
      field_simp [hcpos.ne']
      ring
    rw [hcov_eq]
    positivity

/-- Antiferromagnetic pair counterexample on `Fin 2` ($J_{\{0, 1\}} = -1 < 0$) showing that both
GKS I and GKS II fail when the ferromagnetic nonnegativity hypothesis $0 \le J$ is omitted. -/
theorem exists_fin2_antiferromagnetic_multiBody_gks_neg :
    ∃ J : Finset (Fin 2) → ℝ,
      J ({0, 1} : Finset (Fin 2)) = -1 ∧
        multiBodyIsingExpect J (isingSpinProd ({0, 1} : Finset (Fin 2))) < 0 ∧
        multiBodyIsingCov J (isingSpinProd ({0} : Finset (Fin 2)))
          (isingSpinProd ({1} : Finset (Fin 2))) < 0 := by
  let P : Finset (Fin 2) := {0, 1}
  let J : Finset (Fin 2) → ℝ := fun B ↦ if B = P then -1 else 0
  have hweight : ∀ ω : Fin 2 → Bool,
      multiBodyIsingWeight J ω = Real.cosh 1 - Real.sinh 1 * isingSpinProd P ω := by
    intro ω
    have hsum : (∑ B : Finset (Fin 2), J B * isingSpinProd B ω) = (-1) * isingSpinProd P ω := by
      simp [J]
    rw [multiBodyIsingWeight_eq_exp_sum, hsum, exp_mul_isingSpinProd, Real.cosh_neg,
      Real.sinh_neg]
    ring
  have hZ : multiBodyIsingPartition J = 4 * Real.cosh 1 := by
    rw [multiBodyIsingPartition_eq_sum]
    simp_rw [hweight, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isingSpinProd_univ]
    have hPne : P ≠ ∅ := by decide
    simp only [hPne, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hexp_eval : ∀ A : Finset (Fin 2),
      multiBodyIsingExpect J (isingSpinProd A) =
        ((if A = ∅ then Real.cosh 1 else 0) -
          (if symmDiff P A = ∅ then Real.sinh 1 else 0)) / Real.cosh 1 := by
    intro A
    rw [multiBodyIsingExpect_eq_sum, hZ]
    have hnum :
        (∑ ω : Fin 2 → Bool, multiBodyIsingWeight J ω * isingSpinProd A ω) =
          4 * ((if A = ∅ then Real.cosh 1 else 0) -
            (if symmDiff P A = ∅ then Real.sinh 1 else 0)) := by
      have hterm : ∀ ω : Fin 2 → Bool,
          multiBodyIsingWeight J ω * isingSpinProd A ω =
            Real.cosh 1 * isingSpinProd A ω -
              Real.sinh 1 * isingSpinProd (symmDiff P A) ω := fun ω ↦ by
        rw [hweight ω, sub_mul, mul_assoc, isingSpinProd_mul_isingSpinProd]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_isingSpinProd_univ,
        Fintype.card_fin]
      split_ifs <;> ring
    rw [hnum, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have hcpos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hspos : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hexpP : multiBodyIsingExpect J (isingSpinProd P) = -Real.sinh 1 / Real.cosh 1 := by
    rw [hexp_eval P]
    have hP0 : P ≠ ∅ := by decide
    simp [hP0, neg_div]
  have hneg : -Real.sinh 1 / Real.cosh 1 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hspos) hcpos
  refine ⟨J, by simp [J, P], hexpP ▸ hneg, ?_⟩
  rw [multiBodyIsingCov_def]
  have hprod :
      (fun ω : Fin 2 → Bool ↦
        isingSpinProd ({0} : Finset (Fin 2)) ω * isingSpinProd ({1} : Finset (Fin 2)) ω) =
      isingSpinProd P := by
    ext ω
    rw [isingSpinProd_mul_isingSpinProd]
    have hsd : symmDiff ({0} : Finset (Fin 2)) {1} = P := by decide
    rw [hsd]
  have hexp0 : multiBodyIsingExpect J (isingSpinProd ({0} : Finset (Fin 2))) = 0 := by
    rw [hexp_eval {0}]
    have h1 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    have h2 : symmDiff P {0} ≠ ∅ := by decide
    simp [h1, h2]
  rw [hprod, hexpP, hexp0, zero_mul, sub_zero]
  exact hneg

end Benchmarks

end ProbabilityTheory
