module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Ferromagnetic Ising Models, Hubbard–Stratonovich Linearization, and Nishimori Identities

Finite-volume Ising spin systems on Boolean configuration spaces `V → Bool`, ferromagnetic
log-supermodularity and FKG/Holley correlation inequalities, zero-field spin-flip symmetry,
log-partition cumulant derivatives and positive-semidefinite susceptibility, the uniform Rademacher
moment generating function and multidimensional Hubbard–Stratonovich Gaussian decoupling identity,
and the Nishimori Bayes-tilt logistic moment identities.

## Main declarations
- `ProbabilityTheory.isingSpin`, `ProbabilityTheory.isingSpinProd`,
  `ProbabilityTheory.IsFerromagnetic`, `ProbabilityTheory.isingHamiltonian`,
  `ProbabilityTheory.isingBoltzmannWeight`, `ProbabilityTheory.isingPartition`,
  `ProbabilityTheory.isingPressure`, `ProbabilityTheory.isingGibbsMeasure`,
  `ProbabilityTheory.isingExpect`, `ProbabilityTheory.isingSpinCov`.
- `ProbabilityTheory.holleyDominates_isingBoltzmannWeight`,
  `ProbabilityTheory.isLogSupermodular_isingBoltzmannWeight`,
  `ProbabilityTheory.isingExpect_mul_ge_of_monotone`,
  `ProbabilityTheory.isingSpinCov_singleton_nonneg`,
  `ProbabilityTheory.isingExpect_mono_field`,
  `ProbabilityTheory.map_flipConfig_isingGibbsMeasure_zero`,
  `ProbabilityTheory.isingExpect_isingSpinProd_zero_eq_zero_of_odd`.
- `ProbabilityTheory.contDiff_isingPressure_line`,
  `ProbabilityTheory.deriv_isingPressure_line_zero`,
  `ProbabilityTheory.deriv_deriv_isingPressure_line_zero`,
  `ProbabilityTheory.deriv_deriv_isingPressure_line_zero_eq_variance`,
  `ProbabilityTheory.posSemidef_isingSpinCov_matrix`,
  `ProbabilityTheory.convexOn_isingPressure`.
- `ProbabilityTheory.integral_exp_sum_isingSpin_bernoulliHomMeasure`,
  `ProbabilityTheory.hubbard_stratonovich_pointwise`,
  `ProbabilityTheory.hubbard_stratonovich_partition`.
- `ProbabilityTheory.logOddsShift`, `ProbabilityTheory.SatisfiesNishimori`,
  `ProbabilityTheory.satisfiesNishimori_iff_rnDeriv`,
  `ProbabilityTheory.satisfiesNishimori_gaussianReal`,
  `ProbabilityTheory.SatisfiesNishimori.integral_exp_neg`,
  `ProbabilityTheory.SatisfiesNishimori.first_moment_sigmoid`,
  `ProbabilityTheory.SatisfiesNishimori.second_moment_sigmoid`,
  `ProbabilityTheory.SatisfiesNishimori.centered_first_moment_sigmoid`,
  `ProbabilityTheory.SatisfiesNishimori.centered_second_moment_sigmoid`.

## References

* H. Akın, *Gibbs measures of an Ising model with competing interactions on the triangular
  chandelier-lattice*, arXiv:1801.00781 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

section IsingDefs

/-- Ising spin encoding $s : \mathrm{Bool} \to \{-1, +1\} \subseteq \mathbb{R}$ sending `true` to
$+1$ and `false` to $-1$. -/
def isingSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of the Ising spin encoding `isingSpin`. -/
theorem isingSpin_def (b : Bool) : isingSpin b = if b then 1 else -1 := rfl

/-- The Ising spin of `true` is $+1$. -/
@[simp, grind =] theorem isingSpin_true : isingSpin true = 1 := rfl

/-- The Ising spin of `false` is $-1$. -/
@[simp, grind =] theorem isingSpin_false : isingSpin false = -1 := rfl

/-- Boolean negation flips the sign of `isingSpin`. -/
@[simp, grind =] theorem isingSpin_not (b : Bool) : isingSpin (!b) = -isingSpin b := by
  cases b <;> norm_num

/-- Every Ising spin squares to $1$. -/
@[simp, grind =] theorem isingSpin_sq (b : Bool) : isingSpin b ^ 2 = 1 := by cases b <;> norm_num

/-- Every Ising spin has unit absolute value $|s(b)| = 1$. -/
theorem abs_isingSpin (b : Bool) : |isingSpin b| = 1 := by cases b <;> norm_num

/-- The Ising spin map $s : \mathrm{Bool} \to \mathbb{R}$ is monotone nondecreasing. -/
theorem monotone_isingSpin : Monotone isingSpin := fun a b hab ↦ by
  cases a <;> cases b
  · exact le_rfl
  · norm_num
  · exact (not_le_of_gt Bool.false_lt_true hab).elim
  · exact le_rfl

/-- Lattice modularity of the Ising spin map: $s(a \sqcup b) + s(a \sqcap b) = s(a) + s(b)$. -/
theorem isingSpin_sup_add_inf (a b : Bool) :
    isingSpin (a ⊔ b) + isingSpin (a ⊓ b) = isingSpin a + isingSpin b := by
  cases a <;> cases b <;> norm_num

/-- Two-variable supermodularity of products of Ising spins. -/
theorem isingSpin_supermodular (a₁ a₂ b₁ b₂ : Bool) :
    isingSpin a₁ * isingSpin b₁ + isingSpin a₂ * isingSpin b₂ ≤
      isingSpin (a₁ ⊔ a₂) * isingSpin (b₁ ⊔ b₂) + isingSpin (a₁ ⊓ a₂) * isingSpin (b₁ ⊓ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num

/-- Coordinate evaluation of `isingSpin` along a flipped configuration negates the spin. -/
@[grind =] theorem isingSpin_flipConfig {V : Type*} (ω : V → Bool) (i : V) :
    isingSpin (flipConfig ω i) = -isingSpin (ω i) := by simp

/-- Multi-spin observable $\sigma_A(\omega) = \prod_{i \in A} s(\omega_i)$ over $A \subseteq V$. -/
def isingSpinProd {V : Type*} (A : Finset V) (ω : V → Bool) : ℝ := ∏ i ∈ A, isingSpin (ω i)

/-- Definitional unfolding of the multi-spin observable `isingSpinProd`. -/
theorem isingSpinProd_def {V : Type*} (A : Finset V) (ω : V → Bool) :
    isingSpinProd A ω = ∏ i ∈ A, isingSpin (ω i) := rfl

/-- The empty multi-spin product $\sigma_\emptyset(\omega)$ equals $1$. -/
@[simp, grind =] theorem isingSpinProd_empty {V : Type*} (ω : V → Bool) :
    isingSpinProd (∅ : Finset V) ω = 1 := rfl

/-- The singleton multi-spin product $\sigma_{\{i\}}(\omega)$ equals $s(\omega_i)$. -/
@[simp, grind =] theorem isingSpinProd_singleton {V : Type*} (i : V) (ω : V → Bool) :
    isingSpinProd ({i} : Finset V) ω = isingSpin (ω i) := Finset.prod_singleton _ _

/-- Under global spin-flip `flipConfig`, $\sigma_A$ transforms with parity $(-1)^{|A|}$. -/
theorem isingSpinProd_flipConfig {V : Type*} (A : Finset V) (ω : V → Bool) :
    isingSpinProd A (flipConfig ω) = (-1 : ℝ) ^ A.card * isingSpinProd A ω := by
  simp only [isingSpinProd, isingSpin_flipConfig]
  simp_rw [show ∀ i : V, -isingSpin (ω i) = (-1 : ℝ) * isingSpin (ω i) from fun _ ↦ by ring,
    Finset.prod_mul_distrib, Finset.prod_const]

/-- A coupling matrix $J \in \mathbb{R}^{V \times V}$ is ferromagnetic if $J_{i, j} \ge 0$ for all
off-diagonal pairs $i \ne j$. -/
def IsFerromagnetic {V : Type*} (J : Matrix V V ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ J i j

/-- Definitional unfolding of `IsFerromagnetic`. -/
theorem isFerromagnetic_def {V : Type*} (J : Matrix V V ℝ) :
    IsFerromagnetic J = (∀ i j, i ≠ j → 0 ≤ J i j) := rfl

/-- Characterization of `IsFerromagnetic J` by nonnegativity of all off-diagonal couplings. -/
@[simp, grind =] theorem isFerromagnetic_iff {V : Type*} {J : Matrix V V ℝ} :
    IsFerromagnetic J ↔ ∀ i j, i ≠ j → 0 ≤ J i j := Iff.rfl

/-- Nontrivial positive witness for `IsFerromagnetic` on `Fin 2`. -/
theorem exists_nontrivial_isFerromagnetic :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (J : Matrix V V ℝ),
      (∃ i j, i ≠ j ∧ 0 < J i j) ∧ IsFerromagnetic J := by
  refine ⟨Fin 2, inferInstance, inferInstance, Matrix.of (fun _ _ ↦ (1 : ℝ)),
    ⟨0, 1, by decide, ?_⟩, fun _ _ _ ↦ ?_⟩ <;> simp

/-- Nontrivial negative witness for `IsFerromagnetic` on `Fin 2`. -/
theorem exists_nontrivial_not_isFerromagnetic :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (J : Matrix V V ℝ),
      ¬ IsFerromagnetic J := by
  refine ⟨Fin 2, inferInstance, inferInstance, Matrix.of (fun i j ↦ if i = j then 0 else -1), ?_⟩
  intro h; have h01 := h 0 1 (by decide); norm_num at h01

/-- Finite-volume Ising Hamiltonian
$H_{J, h}(\omega) = -\frac{1}{2}\sum_{i, j \in V} J_{i, j} s(\omega_i) s(\omega_j) -
\sum_{i \in V} h_i s(\omega_i)$. -/
noncomputable def isingHamiltonian {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
    ∑ i : V, h i * isingSpin (ω i)

/-- Definitional unfolding of the finite-volume Ising Hamiltonian `isingHamiltonian`. -/
theorem isingHamiltonian_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : isingHamiltonian J h ω =
      -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
        ∑ i : V, h i * isingSpin (ω i) := rfl

/-- Unnormalized Ising Boltzmann weight $w_{\beta, J, h}(\omega) = \exp(-\beta H_{J, h}(\omega))$.
-/
noncomputable def isingBoltzmannWeight {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (ω : V → Bool) : ℝ := Real.exp (-β * isingHamiltonian J h ω)

/-- Definitional unfolding of the Ising Boltzmann weight `isingBoltzmannWeight`. -/
theorem isingBoltzmannWeight_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : isingBoltzmannWeight β J h ω = Real.exp (-β * isingHamiltonian J h ω) := rfl

/-- Every Ising Boltzmann weight is strictly positive. -/
theorem isingBoltzmannWeight_pos {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : 0 < isingBoltzmannWeight β J h ω := Real.exp_pos _

/-- Finite-volume Ising partition function
$Z_V(\beta, J, h) = \sum_{\omega \in \{0, 1\}^V} \exp(-\beta H_{J, h}(\omega))$. -/
noncomputable def isingPartition {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : ℝ :=
  @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (isingBoltzmannWeight β J h)

/-- Definitional unfolding of the finite-volume Ising partition function `isingPartition`. -/
theorem isingPartition_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPartition β J h =
      @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (isingBoltzmannWeight β J h) := rfl

/-- Representation of `isingPartition` as an unconditional `tsum` over `V → Bool`. -/
theorem isingPartition_eq_tsum {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPartition β J h = ∑' ω : V → Bool, isingBoltzmannWeight β J h ω := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool); exact (tsum_fintype _).symm


/-- The finite-volume Ising partition function is unconditionally strictly positive for every finite
vertex type `V` (since `V → Bool` is always inhabited). -/
theorem isingPartition_pos {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    0 < isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact Finset.sum_pos (fun ω _ ↦ isingBoltzmannWeight_pos β J h ω) Finset.univ_nonempty

/-- Finite-volume Ising log-partition pressure $\Psi_V(\beta, J, h) = \log Z_V(\beta, J, h)$. -/
noncomputable def isingPressure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : ℝ := Real.log (isingPartition β J h)

/-- Definitional unfolding of the finite-volume Ising pressure `isingPressure`. -/
theorem isingPressure_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPressure β J h = Real.log (isingPartition β J h) := rfl

/-- Finite-volume Ising Boltzmann–Gibbs probability measure $\mu_{\beta, J, h}$ on `V → Bool`,
defined via `latticeGibbsMeasure` of `isingBoltzmannWeight`. -/
noncomputable def isingGibbsMeasure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : Measure (V → Bool) :=
  @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _ (isingBoltzmannWeight β J h)

/-- Definitional unfolding of the finite-volume Ising Gibbs measure `isingGibbsMeasure`. -/
theorem isingGibbsMeasure_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGibbsMeasure β J h =
      @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _
        (isingBoltzmannWeight β J h) := rfl

/-- The finite-volume Ising Gibbs measure is a probability measure for all parameters. -/
instance instIsProbabilityMeasureIsingGibbsMeasure {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) : IsProbabilityMeasure (isingGibbsMeasure β J h) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact isProbabilityMeasure_latticeGibbsMeasure
    (fun ω ↦ (isingBoltzmannWeight_pos β J h ω).le) (isingPartition_pos β J h)

/-- Real singleton mass $\mu_{\beta, J, h}(\{\omega\}) = w_{\beta, J, h}(\omega) / Z_V(\beta, J, h)$
of a spin configuration $\omega$. -/
@[simp, grind =] theorem isingGibbsMeasure_real_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    (isingGibbsMeasure β J h).real {ω} =
      isingBoltzmannWeight β J h ω / isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  classical change (latticeGibbsMeasure (isingBoltzmannWeight β J h)).real {ω} = _
  rw [latticeGibbsMeasure_real_apply (fun η ↦ (isingBoltzmannWeight_pos β J h η).le)]
  simp [isingPartition_def]

/-- `ℝ≥0∞`-valued singleton mass of $\omega$ under `isingGibbsMeasure β J h`. -/
@[simp, grind =] theorem isingGibbsMeasure_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    isingGibbsMeasure β J h {ω} =
      ENNReal.ofReal (isingBoltzmannWeight β J h ω / isingPartition β J h) := by
  have hreal := isingGibbsMeasure_real_singleton β J h ω
  rw [measureReal_def] at hreal; rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Expectation $\langle f \rangle_{\beta, J, h} = \int f\,d\mu_{\beta, J, h}$ of an observable
$f : (V \to \mathrm{Bool}) \to \mathbb{R}$ under the Ising Gibbs measure. -/
noncomputable def isingExpect {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : ℝ := ∫ ω, f ω ∂isingGibbsMeasure β J h

/-- Definitional unfolding of the Ising Gibbs expectation `isingExpect`. -/
theorem isingExpect_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : isingExpect β J h f = ∫ ω, f ω ∂isingGibbsMeasure β J h := rfl

/-- Unconditional `tsum` expansion of the Ising Gibbs expectation. -/
theorem isingExpect_eq_tsum {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : isingExpect β J h f =
      (∑' ω : V → Bool, isingBoltzmannWeight β J h ω * f ω) / isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  change ∫ ω, f ω ∂latticeGibbsMeasure (isingBoltzmannWeight β J h) = _
  rw [integral_latticeGibbsMeasure (fun ω ↦ (isingBoltzmannWeight_pos β J h ω).le), tsum_fintype]
  rfl

/-- Explicit finite-sum formula for `isingExpect` over `Fintype.ofFinite (V → Bool)`. -/
theorem isingExpect_eq_sum {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (f : (V → Bool) → ℝ) : isingExpect β J h f =
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (fun ω ↦ isingBoltzmannWeight β J h ω * f ω)) / isingPartition β J h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [isingExpect_eq_tsum, tsum_fintype]

/-- Multi-spin covariance $\mathrm{Cov}_{\beta, J, h}(A, B) =
\langle \sigma_A \sigma_B \rangle_{\beta, J, h} -
\langle \sigma_A \rangle_{\beta, J, h}\langle \sigma_B \rangle_{\beta, J, h}$. -/
noncomputable def isingSpinCov {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (A B : Finset V) : ℝ :=
  isingExpect β J h (fun ω ↦ isingSpinProd A ω * isingSpinProd B ω) -
    isingExpect β J h (isingSpinProd A) * isingExpect β J h (isingSpinProd B)

/-- Definitional unfolding of the multi-spin covariance `isingSpinCov`. -/
theorem isingSpinCov_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (A B : Finset V) : isingSpinCov β J h A B =
      isingExpect β J h (fun ω ↦ isingSpinProd A ω * isingSpinProd B ω) -
        isingExpect β J h (isingSpinProd A) * isingExpect β J h (isingSpinProd B) := rfl

/-- Multi-spin covariance is symmetric in its two subset arguments. -/
theorem isingSpinCov_comm {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (A B : Finset V) : isingSpinCov β J h A B = isingSpinCov β J h B A := by
  simp only [isingSpinCov_def, mul_comm (isingExpect β J h (isingSpinProd A))]
  congr 2 with ω; ring

end IsingDefs

section IsingCorrelationAndSymmetry

/-- **Holley domination for ferromagnetic Ising Boltzmann weights**: if $\beta \ge 0$, $J$ is
ferromagnetic, and $h \le h'$ coordinatewise, then $w_{\beta, J, h} \preceq_{\mathrm{H}}
w_{\beta, J, h'}$. -/
theorem holleyDominates_isingBoltzmannWeight {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) {h h' : V → ℝ} (hh : h ≤ h') :
    HolleyDominates (isingBoltzmannWeight β J h) (isingBoltzmannWeight β J h') := by
  refine ⟨fun ω ↦ (isingBoltzmannWeight_pos β J h ω).le,
    fun ω ↦ (isingBoltzmannWeight_pos β J h' ω).le, fun ω η ↦ ?_⟩
  simp only [isingBoltzmannWeight_def, ← Real.exp_add, Real.exp_le_exp, isingHamiltonian_def]
  have hquad : 0 ≤ ∑ i : V, ∑ j : V, J i j *
      (isingSpin ((ω ⊔ η) i) * isingSpin ((ω ⊔ η) j) +
        isingSpin ((ω ⊓ η) i) * isingSpin ((ω ⊓ η) j) -
        (isingSpin (ω i) * isingSpin (ω j) + isingSpin (η i) * isingSpin (η j))) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hsq : ∀ b : Bool, isingSpin b * isingSpin b = 1 := fun b ↦ by cases b <;> norm_num
      simp only [Pi.sup_apply, Pi.inf_apply, hsq]; ring_nf; exact le_rfl
    · simp only [Pi.sup_apply, Pi.inf_apply]
      exact mul_nonneg (hJ i j hij)
        (sub_nonneg.mpr (isingSpin_supermodular (ω i) (η i) (ω j) (η j)))
  have hlin : 0 ≤ ∑ i : V, (h' i * isingSpin ((ω ⊔ η) i) + h i * isingSpin ((ω ⊓ η) i) -
      (h i * isingSpin (ω i) + h' i * isingSpin (η i))) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hmod := isingSpin_sup_add_inf (ω i) (η i)
    have hmono : isingSpin (η i) ≤ isingSpin ((ω ⊔ η) i) :=
      monotone_isingSpin ((le_sup_right : η ≤ ω ⊔ η) i)
    have hsub_eq : isingSpin ((ω ⊓ η) i) - isingSpin (ω i) =
        isingSpin (η i) - isingSpin ((ω ⊔ η) i) := by
      simp only [Pi.sup_apply, Pi.inf_apply]; linarith
    rw [show h' i * isingSpin ((ω ⊔ η) i) + h i * isingSpin ((ω ⊓ η) i) -
          (h i * isingSpin (ω i) + h' i * isingSpin (η i)) =
        (h' i - h i) * (isingSpin ((ω ⊔ η) i) - isingSpin (η i)) by
      linear_combination h i * hsub_eq]
    exact mul_nonneg (sub_nonneg.mpr (hh i)) (sub_nonneg.mpr hmono)
  have hexp_diff :
      (-β * (-(1 / 2 : ℝ) *
            (∑ i : V, ∑ j : V, J i j * isingSpin ((ω ⊔ η) i) * isingSpin ((ω ⊔ η) j)) -
          ∑ i : V, h' i * isingSpin ((ω ⊔ η) i)) +
        -β * (-(1 / 2 : ℝ) *
            (∑ i : V, ∑ j : V, J i j * isingSpin ((ω ⊓ η) i) * isingSpin ((ω ⊓ η) j)) -
          ∑ i : V, h i * isingSpin ((ω ⊓ η) i))) -
      (-β * (-(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
          ∑ i : V, h i * isingSpin (ω i)) +
        -β * (-(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (η i) * isingSpin (η j)) -
          ∑ i : V, h' i * isingSpin (η i))) =
      (β / 2) * (∑ i : V, ∑ j : V, J i j *
        (isingSpin ((ω ⊔ η) i) * isingSpin ((ω ⊔ η) j) +
          isingSpin ((ω ⊓ η) i) * isingSpin ((ω ⊓ η) j) -
          (isingSpin (ω i) * isingSpin (ω j) + isingSpin (η i) * isingSpin (η j)))) +
      β * ∑ i : V, (h' i * isingSpin ((ω ⊔ η) i) + h i * isingSpin ((ω ⊓ η) i) -
        (h i * isingSpin (ω i) + h' i * isingSpin (η i))) := by
    simp_rw [mul_sub, mul_add, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  linarith [add_nonneg (mul_nonneg (by linarith : 0 ≤ β / 2) hquad) (mul_nonneg hβ hlin)]

/-- **Ferromagnetic log-supermodularity**: when $\beta \ge 0$ and $J$ is ferromagnetic, the Ising
Boltzmann weight $w_{\beta, J, h}$ is log-supermodular on `V → Bool` for every external field $h$.
-/
theorem isLogSupermodular_isingBoltzmannWeight {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ) :
    IsLogSupermodular (isingBoltzmannWeight β J h) :=
  isLogSupermodular_iff_holleyDominates.mpr (holleyDominates_isingBoltzmannWeight hβ hJ le_rfl)

/-- **Ferromagnetic Ising FKG inequality**: if $\beta \ge 0$ and $J$ is ferromagnetic, any two
monotone nondecreasing observables $f, g : (V \to \mathrm{Bool}) \to \mathbb{R}$ are positively
correlated under $\mu_{\beta, J, h}$. -/
theorem isingExpect_mul_ge_of_monotone {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ) {f g : (V → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    isingExpect β J h f * isingExpect β J h g ≤ isingExpect β J h (fun ω ↦ f ω * g ω) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact fkg_integral_latticeGibbsMeasure (isLogSupermodular_isingBoltzmannWeight hβ hJ h)
    (isingPartition_pos β J h) hf hg

/-- Pairwise single-site spin covariances $\mathrm{Cov}_{\beta, J, h}(\{i\}, \{j\})$ are
nonnegative in any ferromagnetic Ising model with $\beta \ge 0$. -/
theorem isingSpinCov_singleton_nonneg {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ) (i j : V) :
    0 ≤ isingSpinCov β J h {i} {j} := by
  have hmono : ∀ k : V, Monotone (isingSpinProd ({k} : Finset V)) := fun k ω η hωη ↦ by
    simp only [isingSpinProd_singleton]; exact monotone_isingSpin (hωη k)
  rw [isingSpinCov_def, sub_nonneg]
  exact isingExpect_mul_ge_of_monotone hβ hJ h (hmono i) (hmono j)

/-- **Holley external-field monotonicity**: in a ferromagnetic Ising model with $\beta \ge 0$,
increasing $h \le h'$ coordinatewise increases $\langle f \rangle_{\beta, J, h}$ for every monotone
nondecreasing observable $f$. -/
theorem isingExpect_mono_field {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) {h h' : V → ℝ} (hh : h ≤ h')
    {f : (V → Bool) → ℝ} (hf : Monotone f) :
    isingExpect β J h f ≤ isingExpect β J h' f := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact holley_integral_latticeGibbsMeasure (holleyDominates_isingBoltzmannWeight hβ hJ hh)
    (isingPartition_pos β J h) (isingPartition_pos β J h') hf

/-- At zero external field $h = 0$, the Ising Hamiltonian is invariant under global spin-flip:
$H_{J, 0}(\bar{\omega}) = H_{J, 0}(\omega)$. -/
theorem isingHamiltonian_zero_flipConfig {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (ω : V → Bool) : isingHamiltonian J 0 (flipConfig ω) = isingHamiltonian J 0 ω := by
  simp only [isingHamiltonian_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
    isingSpin_flipConfig]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At zero external field $h = 0$, the Ising Boltzmann weight is invariant under `flipConfig`. -/
theorem isingBoltzmannWeight_zero_flipConfig {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) :
    isingBoltzmannWeight β J 0 (flipConfig ω) = isingBoltzmannWeight β J 0 ω := by
  rw [isingBoltzmannWeight_def, isingHamiltonian_zero_flipConfig, ← isingBoltzmannWeight_def]

/-- Zero-field $\mathbb{Z}_2$ spin-flip symmetry on singleton `ℝ≥0∞` masses:
$\mu_{\beta, J, 0}(\{\bar{\omega}\}) = \mu_{\beta, J, 0}(\{\omega\})$. -/
theorem isingGibbsMeasure_zero_flipConfig_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (ω : V → Bool) :
    isingGibbsMeasure β J 0 {flipConfig ω} = isingGibbsMeasure β J 0 {ω} := by
  rw [isingGibbsMeasure_singleton, isingGibbsMeasure_singleton,
    isingBoltzmannWeight_zero_flipConfig]

/-- Zero-field $\mathbb{Z}_2$ spin-flip symmetry on real singleton probabilities. -/
theorem isingGibbsMeasure_real_zero_flipConfig_singleton {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (ω : V → Bool) :
    (isingGibbsMeasure β J 0).real {flipConfig ω} = (isingGibbsMeasure β J 0).real {ω} := by
  rw [isingGibbsMeasure_real_singleton, isingGibbsMeasure_real_singleton,
    isingBoltzmannWeight_zero_flipConfig]

/-- Pushing `isingGibbsMeasure β J 0` forward along `flipConfig` leaves the measure invariant. -/
theorem map_flipConfig_isingGibbsMeasure_zero {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) :
    (isingGibbsMeasure β J 0).map flipConfig = isingGibbsMeasure β J 0 := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let e : (V → Bool) ≃ (V → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  ext s hs; rw [Measure.map_apply measurable_flipConfig hs]
  have hs_sum (t : Set (V → Bool)) : isingGibbsMeasure β J 0 t =
      ∑ ω : V → Bool, t.indicator (fun η ↦ isingGibbsMeasure β J 0 {η}) ω := by
    have ht : t = ⋃ ω ∈ t.toFinset, ({ω} : Set (V → Bool)) := by ext ω; simp
    nth_rw 1 [ht]
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun ω _ ↦ measurableSet_singleton ω),
      ← Finset.sum_indicator_subset _ t.toFinset.subset_univ]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ t <;> simp [hω]
  rw [hs_sum (flipConfig ⁻¹' s), hs_sum s, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hpre : flipConfig ω ∈ flipConfig ⁻¹' s ↔ ω ∈ s := by
    rw [Set.mem_preimage, flipConfig_flipConfig]
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem (hpre.mpr hω), Set.indicator_of_mem hω,
      isingGibbsMeasure_zero_flipConfig_singleton]
  · rw [Set.indicator_of_notMem (mt hpre.mp hω), Set.indicator_of_notMem hω]

/-- **Odd-spin vanishing at zero external field**: if $|A|$ is odd, then
$\langle \sigma_A \rangle_{\beta, J, 0} = 0$ for all $\beta \in \mathbb{R}$ and $J$. -/
theorem isingExpect_isingSpinProd_zero_eq_zero_of_odd {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) {A : Finset V} (hA : Odd A.card) :
    isingExpect β J 0 (isingSpinProd A) = 0 := by
  have hmap : isingExpect β J 0 (isingSpinProd A) =
      ∫ ω, isingSpinProd A (flipConfig ω) ∂isingGibbsMeasure β J 0 := by
    rw [isingExpect_def, ← integral_map measurable_flipConfig.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable, map_flipConfig_isingGibbsMeasure_zero]
  have hflip : (fun ω : V → Bool ↦ isingSpinProd A (flipConfig ω)) =
      fun ω ↦ -isingSpinProd A ω := by
    ext ω; rw [isingSpinProd_flipConfig, hA.neg_one_pow, neg_one_mul]
  rw [hflip, integral_neg, ← isingExpect_def] at hmap; linarith

end IsingCorrelationAndSymmetry

section IsingCumulantsAndConvexity

private lemma isingBoltzmannWeight_line {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) (t : ℝ) (ω : V → Bool) : isingBoltzmannWeight β J (h + t • v) ω =
      isingBoltzmannWeight β J h ω * Real.exp (t * (β * ∑ i : V, v i * isingSpin (ω i))) := by
  simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ← Real.exp_add]
  congr 1; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring

private lemma hasDerivAt_isingBoltzmannWeight_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) (ω : V → Bool) :
    HasDerivAt (fun s : ℝ ↦ isingBoltzmannWeight β J (h + s • v) ω)
      (isingBoltzmannWeight β J (h + t • v) ω * (β * ∑ i : V, v i * isingSpin (ω i))) t := by
  set L : ℝ := β * ∑ i : V, v i * isingSpin (ω i)
  rw [funext fun s ↦ isingBoltzmannWeight_line β J h v s ω]
  refine (((hasDerivAt_id t).mul_const L).exp.const_mul
    (isingBoltzmannWeight β J h ω)).congr_deriv ?_
  rw [isingBoltzmannWeight_line]; simp only [id_eq, one_mul, L]; ring

private lemma hasDerivAt_isingPartition_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingPartition β J (h + s • v))
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool))) fun ω ↦
        isingBoltzmannWeight β J (h + t • v) ω * (β * ∑ i : V, v i * isingSpin (ω i))) t := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact HasDerivAt.fun_sum fun ω _ ↦ hasDerivAt_isingBoltzmannWeight_line β J h v t ω

private lemma hasDerivAt_isingPressure_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingPressure β J (h + s • v))
      (β * isingExpect β J (h + t • v) (fun ω ↦ ∑ i : V, v i * isingSpin (ω i))) t := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  refine ((hasDerivAt_isingPartition_line β J h v t).log
    (isingPartition_pos β J (h + t • v)).ne').congr_deriv ?_
  rw [isingExpect_eq_sum, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma hasDerivAt_isingExpect_line {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (f : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingExpect β J (h + s • v) f)
      (β * (isingExpect β J (h + t • v) (fun ω ↦ f ω * ∑ i : V, v i * isingSpin (ω i)) -
        isingExpect β J (h + t • v) f *
          isingExpect β J (h + t • v) (fun ω ↦ ∑ i : V, v i * isingSpin (ω i)))) t := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [funext fun s ↦ isingExpect_eq_sum β J (h + s • v) f]
  have hd_num : HasDerivAt
      (fun s : ℝ ↦ ∑ ω : V → Bool, isingBoltzmannWeight β J (h + s • v) ω * f ω)
      (∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (β * ∑ i : V, v i * isingSpin (ω i)) * f ω) t :=
    HasDerivAt.fun_sum fun ω _ ↦
      (hasDerivAt_isingBoltzmannWeight_line β J h v t ω).mul_const (f ω)
  have hZpos := isingPartition_pos β J (h + t • v)
  refine (hd_num.div (hasDerivAt_isingPartition_line β J h v t) hZpos.ne').congr_deriv ?_
  rw [isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum]
  have hZ : isingPartition β J (h + t • v) ≠ 0 := hZpos.ne'
  have h1 : (∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (β * ∑ i : V, v i * isingSpin (ω i)) * f ω) =
      β * ∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (f ω * ∑ i : V, v i * isingSpin (ω i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (β * ∑ i : V, v i * isingSpin (ω i))) =
      β * ∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        ∑ i : V, v i * isingSpin (ω i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; field_simp [hZ]

private lemma isingExpect_linear_spin {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : isingExpect β J h (fun ω ↦ ∑ i : V, v i * isingSpin (ω i)) =
      ∑ i : V, v i * isingExpect β J h (isingSpinProd {i}) := by
  simp only [isingExpect_def, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [isingSpinProd_singleton, integral_const_mul]

private lemma isingExpect_centered_sq_expand {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) :
    isingExpect β J h (fun ω ↦
        (∑ i : V, v i * (isingSpin (ω i) - isingExpect β J h (isingSpinProd {i}))) ^ 2) =
      isingExpect β J h (fun ω ↦ (∑ i : V, v i * isingSpin (ω i)) ^ 2) -
        isingExpect β J h (fun ω ↦ ∑ i : V, v i * isingSpin (ω i)) ^ 2 := by
  set m : V → ℝ := fun i ↦ isingExpect β J h (isingSpinProd {i})
  set L : (V → Bool) → ℝ := fun ω ↦ ∑ i : V, v i * isingSpin (ω i)
  set c : ℝ := ∑ i : V, v i * m i
  have hL_expect : isingExpect β J h L = c := isingExpect_linear_spin β J h v
  have hsub : (fun ω : V → Bool ↦ (∑ i : V, v i * (isingSpin (ω i) - m i)) ^ 2) =
      fun ω ↦ (L ω ^ 2 - 2 * c * L ω) + c ^ 2 := by
    ext ω; rw [show (∑ i : V, v i * (isingSpin (ω i) - m i)) = L ω - c by
      simp only [L, c, mul_sub, Finset.sum_sub_distrib]]; ring
  rw [hsub, isingExpect_def, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, ← isingExpect_def, hL_expect]; ring

private lemma isingSpinCov_quad_eq_variance {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : (∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J h {i} {j}) =
      isingExpect β J h (fun ω ↦
        (∑ i : V, v i * (isingSpin (ω i) - isingExpect β J h (isingSpinProd {i}))) ^ 2) := by
  rw [isingExpect_centered_sq_expand, isingExpect_linear_spin]
  set m : V → ℝ := fun i ↦ isingExpect β J h (isingSpinProd {i})
  set L : (V → Bool) → ℝ := fun ω ↦ ∑ i : V, v i * isingSpin (ω i)
  have hL2 : isingExpect β J h (fun ω ↦ L ω ^ 2) =
      ∑ i : V, ∑ j : V, v i * v j *
        isingExpect β J h (fun ω ↦ isingSpinProd {i} ω * isingSpinProd {j} ω) := by
    have hexp : (fun ω : V → Bool ↦ L ω ^ 2) =
        fun ω ↦ ∑ i : V, ∑ j : V, v i * v j * (isingSpin (ω i) * isingSpin (ω j)) := by
      ext ω; simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, isingExpect_def, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [isingSpinProd_singleton, integral_const_mul, isingExpect_def]
  have hc2 : (∑ i : V, v i * m i) ^ 2 = ∑ i : V, ∑ j : V, v i * v j * (m i * m j) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL2, hc2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [isingSpinCov_def, m]; ring

/-- Along any external-field line $t \mapsto h + t v$, the Ising log-partition pressure
$\psi(t) = \Psi_V(\beta, J, h + t v)$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_isingPressure_line {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ isingPressure β J (h + t • v)) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hZ : ContDiff ℝ ⊤ (fun t : ℝ ↦ isingPartition β J (h + t • v)) := by
    have hfun : (fun t : ℝ ↦ isingPartition β J (h + t • v)) =
        fun t ↦ ∑ ω : V → Bool, isingBoltzmannWeight β J h ω *
          Real.exp (t * (β * ∑ i : V, v i * isingSpin (ω i))) :=
      funext fun t ↦ Finset.sum_congr rfl fun ω _ ↦ isingBoltzmannWeight_line β J h v t ω
    rw [hfun]; exact ContDiff.sum fun _ _ ↦ by fun_prop
  exact hZ.log fun t ↦ (isingPartition_pos β J (h + t • v)).ne'

/-- First directional log-partition cumulant identity:
$\left.\frac{d}{dt}\Psi_V(\beta, J, h + t v)\right|_{t=0} =
\beta \sum_{i \in V} v_i \langle \sigma_{\{i\}} \rangle_{\beta, J, h}$. -/
theorem deriv_isingPressure_line_zero {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : deriv (fun t : ℝ ↦ isingPressure β J (h + t • v)) 0 =
      β * ∑ i : V, v i * isingExpect β J h (isingSpinProd {i}) := by
  rw [(hasDerivAt_isingPressure_line β J h v 0).deriv, zero_smul, add_zero,
    isingExpect_linear_spin]

private lemma hasDerivAt_deriv_isingPressure_line {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h v : V → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ isingPressure β J (h + s • v)))
      (β ^ 2 * ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J (h + t • v) {i} {j}) t := by
  set L : (V → Bool) → ℝ := fun ω ↦ ∑ i : V, v i * isingSpin (ω i)
  rw [funext fun s ↦ (hasDerivAt_isingPressure_line β J h v s).deriv]
  refine ((hasDerivAt_isingExpect_line β J h v L t).const_mul β).congr_deriv ?_
  have hcov := (isingSpinCov_quad_eq_variance β J (h + t • v) v).trans
    (isingExpect_centered_sq_expand β J (h + t • v) v)
  rw [show (fun ω : V → Bool ↦ L ω * L ω) = fun ω ↦ L ω ^ 2 from funext fun _ ↦ (sq _).symm]
  calc
    β * (β * (isingExpect β J (h + t • v) (fun ω ↦ L ω ^ 2) -
        isingExpect β J (h + t • v) L * isingExpect β J (h + t • v) L))
      = β ^ 2 * (isingExpect β J (h + t • v) (fun ω ↦ L ω ^ 2) -
          isingExpect β J (h + t • v) L ^ 2) := by ring
    _ = β ^ 2 * ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J (h + t • v) {i} {j} := by
      rw [← hcov]

/-- Second directional log-partition cumulant identity in covariance form:
$\left.\frac{d^2}{dt^2}\Psi_V(\beta, J, h + t v)\right|_{t=0} =
\beta^2 \sum_{i \in V}\sum_{j \in V} v_i v_j\,\mathrm{Cov}_{\beta, J, h}(\{i\}, \{j\})$. -/
theorem deriv_deriv_isingPressure_line_zero {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h v : V → ℝ) : deriv (deriv (fun t : ℝ ↦ isingPressure β J (h + t • v))) 0 =
      β ^ 2 * ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J h {i} {j} := by
  rw [(hasDerivAt_deriv_isingPressure_line β J h v 0).deriv, zero_smul, add_zero]

/-- Second directional log-partition cumulant identity in centered variance form:
$\left.\frac{d^2}{dt^2}\Psi_V(\beta, J, h + t v)\right|_{t=0} =
\beta^2 \bigl\langle (\sum_{i \in V} v_i (s(\omega_i) -
\langle \sigma_{\{i\}} \rangle_{\beta, J, h}))^2 \bigr\rangle_{\beta, J, h}$. -/
theorem deriv_deriv_isingPressure_line_zero_eq_variance {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h v : V → ℝ) :
    deriv (deriv (fun t : ℝ ↦ isingPressure β J (h + t • v))) 0 =
      β ^ 2 * isingExpect β J h (fun ω ↦
        (∑ i : V, v i * (isingSpin (ω i) - isingExpect β J h (isingSpinProd {i}))) ^ 2) := by
  rw [deriv_deriv_isingPressure_line_zero, isingSpinCov_quad_eq_variance]

/-- Nonnegativity of the second directional derivative of the Ising log-partition pressure. -/
theorem deriv_deriv_isingPressure_line_zero_nonneg {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h v : V → ℝ) :
    0 ≤ deriv (deriv (fun t : ℝ ↦ isingPressure β J (h + t • v))) 0 := by
  rw [deriv_deriv_isingPressure_line_zero_eq_variance]
  exact mul_nonneg (sq_nonneg β) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Positive-semidefiniteness of the Ising susceptibility / spin covariance matrix**: for all
$\beta \in \mathbb{R}$, $J \in \mathbb{R}^{V \times V}$, and $h \in \mathbb{R}^V$, the matrix
$(\mathrm{Cov}_{\beta, J, h}(\{i\}, \{j\}))_{i, j \in V}$ is symmetric positive-semidefinite. -/
theorem posSemidef_isingSpinCov_matrix {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : (Matrix.of fun i j : V ↦ isingSpinCov β J h {i} {j}).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [isingSpinCov_comm])
    fun v ↦ ?_
  have hquad : dotProduct (star v)
      (mulVec (Matrix.of fun i j : V ↦ isingSpinCov β J h {i} {j}) v) =
      ∑ i : V, ∑ j : V, v i * v j * isingSpinCov β J h {i} {j} := by
    simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad, isingSpinCov_quad_eq_variance]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Convexity of the Ising log-partition pressure** $h \mapsto \Psi_V(\beta, J, h)$ on
$\mathbb{R}^V$ for arbitrary couplings $J$ and inverse temperature $\beta$. -/
theorem convexOn_isingPressure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    ConvexOn ℝ Set.univ (isingPressure β J) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ isingPressure β J (h₁ + t • (h₂ - h₁))
  have hconv : ConvexOn ℝ Set.univ φ := convexOn_univ_of_deriv2_nonneg
    (fun t ↦ (hasDerivAt_isingPressure_line β J h₁ (h₂ - h₁) t).differentiableAt)
    (fun t ↦ (hasDerivAt_deriv_isingPressure_line β J h₁ (h₂ - h₁) t).differentiableAt)
    (fun t ↦ by
      change 0 ≤ deriv (deriv φ) t
      rw [(hasDerivAt_deriv_isingPressure_line β J h₁ (h₂ - h₁) t).deriv,
        isingSpinCov_quad_eq_variance]
      exact mul_nonneg (sq_nonneg β) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hseg := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have hcomb : h₁ + (a • (0 : ℝ) + b • (1 : ℝ)) • (h₂ - h₁) = a • h₁ + b • h₂ := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zero, zero_add,
      mul_one]; rw [eq_sub_of_add_eq hab]; ring
  simpa only [φ, hcomb, zero_smul, add_zero, one_smul, add_sub_cancel] using hseg

end IsingCumulantsAndConvexity

section HubbardStratonovich

/-- **Decoupled Rademacher moment generating function**: under the uniform coin-tossing measure
`bernoulliHomMeasure V (1/2)` on `V → Bool`,
$\int \exp(\sum_{i \in V} u_i s(\omega_i))\,d\nu_V(\omega) = \prod_{i \in V} \cosh(u_i)$. -/
theorem integral_exp_sum_isingSpin_bernoulliHomMeasure {V : Type*} [Fintype V] (u : V → ℝ) :
    ∫ ω : V → Bool, Real.exp (∑ i : V, u i * isingSpin (ω i))
        ∂bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩ =
      ∏ i : V, Real.cosh (u i) := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i (b : Bool) ↦ Real.exp (u i * isingSpin b))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, measureReal_def]
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, ENNReal.coe_toReal, Real.cosh_eq]
  norm_num; ring

private lemma hubbard_stratonovich_integrand_factor {V M : Type*} [Fintype V] [Fintype M]
    (c : M → ℝ) (a : M → V → ℝ) (h : V → ℝ) (ω : V → Bool) (z : M → ℝ) :
    Real.exp (∑ i : V, (h i + ∑ m : M, √(c m) * z m * a m i) * isingSpin (ω i)) =
      Real.exp (∑ i : V, h i * isingSpin (ω i)) *
        ∏ m : M, Real.exp ((√(c m) * ∑ i : V, a m i * isingSpin (ω i)) * z m) := by
  rw [← Real.exp_sum, ← Real.exp_add]; congr 1
  simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul univ _ (isingSpin (ω i)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Multidimensional Hubbard–Stratonovich Gaussian decoupling identity (pointwise)**: for
nonnegative weights $c_m \ge 0$, coupling vectors $a^{(m)} \in \mathbb{R}^V$, external field
$h \in \mathbb{R}^V$, and spin configuration $\omega \in \{0, 1\}^V$, the positive-semidefinite
quadratic Boltzmann weight linearizes as a standard product Gaussian expectation over
$\gamma_M = \bigotimes_{m \in M} \mathcal{N}(0, 1)$. -/
theorem hubbard_stratonovich_pointwise {V M : Type*} [Fintype V] [Fintype M]
    {c : M → ℝ} (hc : ∀ m, 0 ≤ c m) (a : M → V → ℝ) (h : V → ℝ) (ω : V → Bool) :
    Real.exp ((1 / 2 : ℝ) * (∑ m : M, c m * (∑ i : V, a m i * isingSpin (ω i)) ^ 2) +
        ∑ i : V, h i * isingSpin (ω i)) =
      ∫ z : M → ℝ,
        Real.exp (∑ i : V, (h i + ∑ m : M, √(c m) * z m * a m i) * isingSpin (ω i))
        ∂Measure.pi (fun _ : M ↦ gaussianReal 0 1) := by
  simp_rw [hubbard_stratonovich_integrand_factor c a h ω, integral_const_mul,
    integral_fintype_prod_eq_prod
      (f := fun m (x : ℝ) ↦ Real.exp ((√(c m) * ∑ i : V, a m i * isingSpin (ω i)) * x)),
    TauCeti.Probability.integral_exp_mul_gaussianReal, zero_mul, zero_add, NNReal.coe_one, one_mul,
    ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hsq : ∀ m : M, (√(c m) * ∑ i : V, a m i * isingSpin (ω i)) ^ 2 / 2 =
      (1 / 2 : ℝ) * (c m * (∑ i : V, a m i * isingSpin (ω i)) ^ 2) := fun m ↦ by
    rw [mul_pow, Real.sq_sqrt (hc m)]; ring
  simp_rw [hsq, ← Finset.mul_sum]; ring

/-- **Multidimensional Hubbard–Stratonovich partition identity**: averaging the quadratic spin
weight over the uniform coin-tossing measure `bernoulliHomMeasure V (1/2)` equals the standard
product Gaussian expectation of
$\prod_{i \in V} \cosh(h_i + \sum_{m \in M} \sqrt{c_m}\,z_m a_i^{(m)})$. -/
theorem hubbard_stratonovich_partition {V M : Type*} [Fintype V] [Fintype M]
    {c : M → ℝ} (hc : ∀ m, 0 ≤ c m) (a : M → V → ℝ) (h : V → ℝ) :
    ∫ ω : V → Bool,
        Real.exp ((1 / 2 : ℝ) * (∑ m : M, c m * (∑ i : V, a m i * isingSpin (ω i)) ^ 2) +
          ∑ i : V, h i * isingSpin (ω i))
        ∂bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩ =
      ∫ z : M → ℝ,
        (∏ i : V, Real.cosh (h i + ∑ m : M, √(c m) * z m * a m i))
        ∂Measure.pi (fun _ : M ↦ gaussianReal 0 1) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let ν := bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩
  let γ := Measure.pi (fun _ : M ↦ gaussianReal 0 1)
  have hint (ω : V → Bool) : Integrable (fun z : M → ℝ ↦
      Real.exp (∑ i : V, (h i + ∑ m : M, √(c m) * z m * a m i) * isingSpin (ω i))) γ := by
    simp_rw [hubbard_stratonovich_integrand_factor c a h ω]
    exact (Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal _).const_mul _
  calc
    ∫ ω : V → Bool,
        Real.exp ((1 / 2 : ℝ) * (∑ m : M, c m * (∑ i : V, a m i * isingSpin (ω i)) ^ 2) +
          ∑ i : V, h i * isingSpin (ω i)) ∂ν
      = ∑ ω : V → Bool, ν.real {ω} *
          ∫ z : M → ℝ,
            Real.exp (∑ i : V, (h i + ∑ m : M, √(c m) * z m * a m i) * isingSpin (ω i)) ∂γ := by
          rw [integral_fintype Integrable.of_finite]
          exact Finset.sum_congr rfl fun ω _ ↦ by
            rw [smul_eq_mul, hubbard_stratonovich_pointwise hc a h ω]
    _ = ∫ z : M → ℝ,
          (∑ ω : V → Bool, ν.real {ω} *
            Real.exp (∑ i : V, (h i + ∑ m : M, √(c m) * z m * a m i) * isingSpin (ω i))) ∂γ := by
          simp_rw [← integral_const_mul]
          exact (integral_finsetSum Finset.univ fun ω _ ↦ (hint ω).const_mul _).symm
    _ = ∫ z : M → ℝ,
          (∏ i : V, Real.cosh (h i + ∑ m : M, √(c m) * z m * a m i)) ∂γ := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
          rw [← integral_exp_sum_isingSpin_bernoulliHomMeasure
              (fun i ↦ h i + ∑ m : M, √(c m) * z m * a m i),
            integral_fintype Integrable.of_finite]
          simp [ν, smul_eq_mul]

end HubbardStratonovich

section NishimoriIdentities

/-- Log-odds shift $\lambda_p = \log\frac{p}{1 - p}$ associated with a prior weight
$p \in \mathbb{R}$. -/
noncomputable def logOddsShift (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- Definitional unfolding of the log-odds shift `logOddsShift`. -/
theorem logOddsShift_def (p : ℝ) : logOddsShift p = Real.log (p / (1 - p)) := rfl

/-- A prior weight $p \in \mathbb{R}$ and Borel measures $P_1, P_2$ on $\mathbb{R}$ satisfy the
Nishimori Bayes-tilt condition if $0 < p < 1$, both $P_1$ and $P_2$ are probability measures, and
$P_2$ has density $\frac{p}{1 - p} e^{-x}$ with respect to $P_1$. -/
def SatisfiesNishimori (p : ℝ) (P₁ P₂ : Measure ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
    P₂ = P₁.withDensity (fun x ↦ ENNReal.ofReal ((p / (1 - p)) * Real.exp (-x)))

/-- Definitional unfolding of `SatisfiesNishimori`. -/
theorem satisfiesNishimori_def (p : ℝ) (P₁ P₂ : Measure ℝ) :
    SatisfiesNishimori p P₁ P₂ =
      (0 < p ∧ p < 1 ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
        P₂ = P₁.withDensity (fun x ↦ ENNReal.ofReal ((p / (1 - p)) * Real.exp (-x)))) := rfl

/-- Characterization of `SatisfiesNishimori p P₁ P₂` by prior range, probability measures, and the
exponential Bayes-tilt density relation. -/
@[simp, grind =] theorem satisfiesNishimori_iff {p : ℝ} {P₁ P₂ : Measure ℝ} :
    SatisfiesNishimori p P₁ P₂ ↔
      0 < p ∧ p < 1 ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
        P₂ = P₁.withDensity (fun x ↦ ENNReal.ofReal ((p / (1 - p)) * Real.exp (-x))) := Iff.rfl

/-- Radon–Nikodym characterization of `SatisfiesNishimori`: $(p, P_1, P_2)$ satisfies the Nishimori
condition if and only if $0 < p < 1$, $P_1, P_2$ are probability measures, $P_2 \ll P_1$, and
$\frac{dP_2}{dP_1}(x) = \frac{p}{1 - p} e^{-x}$ holds $P_1$-almost everywhere. -/
theorem satisfiesNishimori_iff_rnDeriv {p : ℝ} {P₁ P₂ : Measure ℝ} :
    SatisfiesNishimori p P₁ P₂ ↔
      0 < p ∧ p < 1 ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
        P₂ ≪ P₁ ∧ P₂.rnDeriv P₁ =ᵐ[P₁]
          fun x ↦ ENNReal.ofReal ((p / (1 - p)) * Real.exp (-x)) := by
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((p / (1 - p)) * Real.exp (-x))) := by
    fun_prop
  refine ⟨fun ⟨hp₀, hp₁, hP₁, hP₂, hP₂eq⟩ ↦ ?_, fun ⟨hp₀, hp₁, hP₁, hP₂, hac, hrn⟩ ↦ ?_⟩
  · refine ⟨hp₀, hp₁, hP₁, hP₂, hP₂eq ▸ withDensity_absolutelyContinuous _ _, ?_⟩
    rw [hP₂eq]; exact Measure.rnDeriv_withDensity P₁ hm
  · refine ⟨hp₀, hp₁, hP₁, hP₂, ?_⟩
    rw [← Measure.withDensity_rnDeriv_eq P₂ P₁ hac]; exact withDensity_congr_ae hrn

/-- **Shifted-Gaussian Nishimori realization**: for every $p \in (0, 1)$ and $v \ge 0$, the shifted
Gaussian pair $P_1 = \mathcal{N}(\lambda_p + v/2, v)$ and $P_2 = \mathcal{N}(\lambda_p - v/2, v)$
satisfies the Nishimori condition $(p, P_1, P_2)$. -/
theorem satisfiesNishimori_gaussianReal {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (v : ℝ≥0) :
    SatisfiesNishimori p
      (gaussianReal (logOddsShift p + (v : ℝ) / 2) v)
      (gaussianReal (logOddsShift p - (v : ℝ) / 2) v) := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp₁
  have hratio_pos : 0 < p / (1 - p) := div_pos hp₀ h1mp
  have hexp_lam : Real.exp (logOddsShift p) = p / (1 - p) := Real.exp_log hratio_pos
  refine ⟨hp₀, hp₁, inferInstance, inferInstance, ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [NNReal.coe_zero, zero_div, add_zero, sub_zero, gaussianReal_zero_var,
      dirac_withDensity]
    have h1 : (p / (1 - p)) * Real.exp (-logOddsShift p) = 1 := by
      rw [Real.exp_neg, hexp_lam, mul_inv_cancel₀ hratio_pos.ne']
    rw [h1, ENNReal.ofReal_one, one_smul]
  · rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1; simp only [gaussianPDFReal]
    have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
    have hexp_eq :
        Real.exp (-(x - (logOddsShift p + (v : ℝ) / 2)) ^ 2 / (2 * (v : ℝ))) *
            (p / (1 - p) * Real.exp (-x)) =
          Real.exp (-(x - (logOddsShift p - (v : ℝ) / 2)) ^ 2 / (2 * (v : ℝ))) := by
      rw [← hexp_lam, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hv_ne]; ring
    rw [← hexp_eq]; ring

/-- **Exponential normalization identity**: whenever $(p, P_1, P_2)$ satisfies the Nishimori
condition, $\int_{\mathbb{R}} e^{-x}\,dP_1(x) = \frac{1 - p}{p}$. -/
theorem SatisfiesNishimori.integral_exp_neg {p : ℝ} {P₁ P₂ : Measure ℝ}
    (h : SatisfiesNishimori p P₁ P₂) : ∫ x, Real.exp (-x) ∂P₁ = (1 - p) / p := by
  rcases h with ⟨hp₀, hp₁, _, hP₂, hP₂eq⟩
  have h1mp : 0 < 1 - p := sub_pos.mpr hp₁
  have hratio_pos : 0 < p / (1 - p) := div_pos hp₀ h1mp
  have huniv : P₂ Set.univ = 1 := hP₂.measure_univ
  rw [hP₂eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  simp_rw [ENNReal.ofReal_mul hratio_pos.le] at huniv
  rw [lintegral_const_mul _ (by fun_prop)] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop)]
  have htoReal := congrArg ENNReal.toReal huniv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio_pos.le, ENNReal.toReal_one] at htoReal
  have hp_ne : p ≠ 0 := hp₀.ne'
  have h1mp_ne : 1 - p ≠ 0 := h1mp.ne'
  field_simp [hp_ne, h1mp_ne] at htoReal ⊢; linarith

/-- Negative witness: the unshifted identical Gaussian pair
$(1/2, \mathcal{N}(1/2, 1), \mathcal{N}(1/2, 1))$ violates the Nishimori condition. -/
theorem not_satisfiesNishimori_gaussianReal_half :
    ¬ SatisfiesNishimori (1 / 2) (gaussianReal (1 / 2) 1) (gaussianReal (1 / 2) 1) := by
  intro h
  have hhalf := satisfiesNishimori_gaussianReal (p := 1 / 2) (by norm_num) (by norm_num) 1
  rw [show logOddsShift (1 / 2) = 0 by norm_num [logOddsShift], zero_add, zero_sub] at hhalf
  have hP₂ : gaussianReal (1 / 2) 1 = gaussianReal (-(1 / 2 : ℝ)) 1 := by
    simpa using h.2.2.2.2.trans hhalf.2.2.2.2.symm
  have hmean : ∫ x, x ∂gaussianReal (1 / 2) 1 = ∫ x, x ∂gaussianReal (-(1 / 2 : ℝ)) 1 := by
    rw [hP₂]
  simp only [integral_id_gaussianReal] at hmean; norm_num at hmean

/-- Negative witness: $(p, \delta_0, \delta_0)$ violates the Nishimori condition whenever
$p \ne 1 / 2$. -/
theorem not_satisfiesNishimori_dirac_zero {p : ℝ} (hp : p ≠ 1 / 2) :
    ¬ SatisfiesNishimori p (Measure.dirac 0) (Measure.dirac 0) := by
  intro h; have hexp := h.integral_exp_neg
  rw [integral_dirac, neg_zero, Real.exp_zero] at hexp
  have hp_ne : p ≠ 0 := h.1.ne'
  field_simp [hp_ne] at hexp; apply hp; linarith

/-- Positive witness for `SatisfiesNishimori` at $p = 1/2$ on `Measure ℝ`. -/
theorem exists_satisfiesNishimori_half :
    ∃ P₁ P₂ : Measure ℝ, SatisfiesNishimori (1 / 2) P₁ P₂ :=
  ⟨gaussianReal (logOddsShift (1 / 2) + (1 : ℝ≥0) / 2) 1,
    gaussianReal (logOddsShift (1 / 2) - (1 : ℝ≥0) / 2) 1,
    satisfiesNishimori_gaussianReal (by norm_num) (by norm_num) 1⟩

/-- Negative witness for `SatisfiesNishimori` at $p = 1/2$ on `Measure ℝ`. -/
theorem exists_not_satisfiesNishimori_half :
    ∃ P₁ P₂ : Measure ℝ, ¬ SatisfiesNishimori (1 / 2) P₁ P₂ :=
  ⟨gaussianReal (1 / 2) 1, gaussianReal (1 / 2) 1, not_satisfiesNishimori_gaussianReal_half⟩

/-- Master Nishimori Bayes-tilt identity for bounded measurable test functions $g : \mathbb{R} \to
\mathbb{R}$:
$p \int g(x)\sigma(x)\,dP_1(x) + (1 - p) \int g(x)\sigma(x)\,dP_2(x) = p \int g(x)\,dP_1(x)$. -/
theorem SatisfiesNishimori.integral_mul_sigmoid {p : ℝ} {P₁ P₂ : Measure ℝ}
    (h : SatisfiesNishimori p P₁ P₂) {g : ℝ → ℝ} (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) :
    p * ∫ x, g x * Real.sigmoid x ∂P₁ + (1 - p) * ∫ x, g x * Real.sigmoid x ∂P₂ =
      p * ∫ x, g x ∂P₁ := by
  rcases h with ⟨hp₀, hp₁, hP₁, _, hP₂eq⟩; rcases hbdd with ⟨C, hC⟩
  have h1mp : 0 < 1 - p := sub_pos.mpr hp₁
  have hratio_pos : 0 < p / (1 - p) := div_pos hp₀ h1mp
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((p / (1 - p)) * Real.exp (-x))
  have hw_meas : Measurable w := by fun_prop
  have hw_lt : ∀ᵐ x ∂P₁, w x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [hP₂eq, integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  have htoReal (x : ℝ) : (w x).toReal • (g x * Real.sigmoid x) =
      (p / (1 - p)) * (g x * (Real.sigmoid x * Real.exp (-x))) := by
    simp only [w, smul_eq_mul,
      ENNReal.toReal_ofReal (mul_nonneg hratio_pos.le (Real.exp_pos _).le)]; ring
  simp_rw [htoReal, integral_const_mul]
  have h1mp_ne : 1 - p ≠ 0 := h1mp.ne'
  rw [show (1 - p) * (p / (1 - p) * ∫ x, g x * (Real.sigmoid x * Real.exp (-x)) ∂P₁) =
      p * ∫ x, g x * (Real.sigmoid x * Real.exp (-x)) ∂P₁ by field_simp [h1mp_ne], ← mul_add]
  have hsig_meas : Measurable Real.sigmoid := continuous_sigmoid.measurable
  have hint1 : Integrable (fun x ↦ g x * Real.sigmoid x) P₁ :=
    Integrable.of_bound (hg.mul hsig_meas).aestronglyMeasurable (max C 0) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sigmoid_pos x)]
      exact (mul_le_mul ((hC x).trans (le_max_left _ _)) (Real.sigmoid_le_one x)
        (Real.sigmoid_nonneg x) (le_max_right _ _)).trans_eq (mul_one _))
  have hint2 : Integrable (fun x ↦ g x * (Real.sigmoid x * Real.exp (-x))) P₁ := by
    simp_rw [Real.sigmoid_mul_rexp_neg]
    exact Integrable.of_bound (hg.mul (hsig_meas.comp measurable_neg)).aestronglyMeasurable
      (max C 0) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sigmoid_pos (-x))]
        exact (mul_le_mul ((hC x).trans (le_max_left _ _)) (Real.sigmoid_le_one (-x))
          (Real.sigmoid_nonneg (-x)) (le_max_right _ _)).trans_eq (mul_one _))
  rw [← integral_add hint1 hint2]
  congr 2 with x; rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]; ring

private lemma integrable_sigmoid_of_isProbabilityMeasure (P : Measure ℝ) [IsProbabilityMeasure P] :
    Integrable Real.sigmoid P :=
  Integrable.of_bound continuous_sigmoid.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos x)]; exact Real.sigmoid_le_one x)

private lemma integrable_sigmoid_sq_of_isProbabilityMeasure (P : Measure ℝ)
    [IsProbabilityMeasure P] : Integrable (fun x ↦ Real.sigmoid x ^ 2) P :=
  Integrable.of_bound (continuous_sigmoid.pow 2).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sigmoid_pos x, Real.sigmoid_le_one x])

/-- **Nishimori uncentered first-moment cavity identity**:
$p \int \sigma(x)\,dP_1(x) + (1 - p) \int \sigma(x)\,dP_2(x) = p$. -/
theorem SatisfiesNishimori.first_moment_sigmoid {p : ℝ} {P₁ P₂ : Measure ℝ}
    (h : SatisfiesNishimori p P₁ P₂) :
    p * ∫ x, Real.sigmoid x ∂P₁ + (1 - p) * ∫ x, Real.sigmoid x ∂P₂ = p := by
  let _ : IsProbabilityMeasure P₁ := h.2.2.1
  simpa [one_mul] using
    h.integral_mul_sigmoid (g := fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩

/-- **Nishimori uncentered second-moment cavity identity**:
$p \int \sigma(x)^2\,dP_1(x) + (1 - p) \int \sigma(x)^2\,dP_2(x) = p \int \sigma(x)\,dP_1(x)$. -/
theorem SatisfiesNishimori.second_moment_sigmoid {p : ℝ} {P₁ P₂ : Measure ℝ}
    (h : SatisfiesNishimori p P₁ P₂) :
    p * ∫ x, Real.sigmoid x ^ 2 ∂P₁ + (1 - p) * ∫ x, Real.sigmoid x ^ 2 ∂P₂ =
      p * ∫ x, Real.sigmoid x ∂P₁ := by
  simpa only [sq] using h.integral_mul_sigmoid continuous_sigmoid.measurable
    ⟨1, fun x ↦ by rw [abs_of_pos (Real.sigmoid_pos x)]; exact Real.sigmoid_le_one x⟩

/-- **Nishimori centered first-moment cavity identity**:
$p \int (\sigma(x) - p)\,dP_1(x) + (1 - p) \int (\sigma(x) - p)\,dP_2(x) = 0$. -/
theorem SatisfiesNishimori.centered_first_moment_sigmoid {p : ℝ} {P₁ P₂ : Measure ℝ}
    (h : SatisfiesNishimori p P₁ P₂) :
    p * ∫ x, (Real.sigmoid x - p) ∂P₁ + (1 - p) * ∫ x, (Real.sigmoid x - p) ∂P₂ = 0 := by
  let _ : IsProbabilityMeasure P₁ := h.2.2.1
  let _ : IsProbabilityMeasure P₂ := h.2.2.2.1
  rw [integral_sub (integrable_sigmoid_of_isProbabilityMeasure P₁) (integrable_const p),
    integral_sub (integrable_sigmoid_of_isProbabilityMeasure P₂) (integrable_const p),
    integral_const, integral_const]
  simp only [probReal_univ, one_smul]; linarith [h.first_moment_sigmoid]

/-- **Nishimori centered second-moment cavity identity**:
$p \int (\sigma(x) - p)^2\,dP_1(x) + (1 - p) \int (\sigma(x) - p)^2\,dP_2(x) =
p \int (\sigma(x) - p)\,dP_1(x)$. -/
theorem SatisfiesNishimori.centered_second_moment_sigmoid {p : ℝ} {P₁ P₂ : Measure ℝ}
    (h : SatisfiesNishimori p P₁ P₂) :
    p * ∫ x, (Real.sigmoid x - p) ^ 2 ∂P₁ + (1 - p) * ∫ x, (Real.sigmoid x - p) ^ 2 ∂P₂ =
      p * ∫ x, (Real.sigmoid x - p) ∂P₁ := by
  let _ : IsProbabilityMeasure P₁ := h.2.2.1
  let _ : IsProbabilityMeasure P₂ := h.2.2.2.1
  have hexp (Q : Measure ℝ) [IsProbabilityMeasure Q] :
      ∫ x, (Real.sigmoid x - p) ^ 2 ∂Q =
        ∫ x, Real.sigmoid x ^ 2 ∂Q - 2 * p * ∫ x, Real.sigmoid x ∂Q + p ^ 2 := by
    have hfun : (fun x : ℝ ↦ (Real.sigmoid x - p) ^ 2) =
        fun x ↦ (Real.sigmoid x ^ 2 - 2 * p * Real.sigmoid x) + p ^ 2 := by ext x; ring
    have hs2 := integrable_sigmoid_sq_of_isProbabilityMeasure Q
    have hs1 := (integrable_sigmoid_of_isProbabilityMeasure Q).const_mul (2 * p)
    rw [hfun, integral_add (f := fun x ↦ Real.sigmoid x ^ 2 - 2 * p * Real.sigmoid x)
        (g := fun _ ↦ p ^ 2) (hs2.sub hs1) (integrable_const (p ^ 2)),
      integral_sub (f := fun x ↦ Real.sigmoid x ^ 2)
        (g := fun x ↦ 2 * p * Real.sigmoid x) hs2 hs1,
      integral_const_mul, integral_const]
    simp [probReal_univ]
  rw [hexp P₁, hexp P₂,
    integral_sub (integrable_sigmoid_of_isProbabilityMeasure P₁) (integrable_const p),
    integral_const]
  simp only [probReal_univ, one_smul]
  have h1 := congrArg (2 * p * ·) h.first_moment_sigmoid
  linarith [h.second_moment_sigmoid]

end NishimoriIdentities

end ProbabilityTheory
