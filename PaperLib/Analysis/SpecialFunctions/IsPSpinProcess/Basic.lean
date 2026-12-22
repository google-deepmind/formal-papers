module

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.SpecialFunctions.Arcosh
import PaperLib.InformationTheory.QuantumEntropy.Gibbs

/-!
# Centered Gaussian $p$-Spin Processes, Classical REM, and Quantum QREM Pressures

Foundational textbook objects for classical and quantum $p$-spin glass models on the Ising
hypercube $\mathcal{Q}_N = \{-1, 1\}^N$ and their Random Energy Model (REM) and Quantum Random
Energy Model (QREM) thermodynamic limits:

1. **Ising hypercube configurations, single-spin flips, and normalized overlap**:
   `SpinConfig`, `spinFlip`, `hammingDist_spinFlip_self`, `eq_spinFlip_iff_hammingDist_eq_one`,
   `overlap`, `one_sub_overlap_eq_two_div_hammingDist`, `overlap_mem_Icc`.
2. **Centered Gaussian $p$-spin processes and pure $p$-spin interactions**:
   `IsPSpinProcess`, `IsPSpinProcess.variance_eq`, `IsPSpinProcess.cov_mem_Icc`,
   `purePSpinCouplingIndices`, `purePSpinEnergy`.
3. **Classical finite-volume pressure and Derrida's REM limit**:
   `classicalPartition`, `classicalPressure`, `betaCrit`, `remPressure`,
   `continuous_remPressure`.
4. **Transverse magnetic field Hamiltonian, quantum pressure, and QREM phase boundary**:
   `transverseField`, `isHermitian_transverseField`, `quantumPSpinHamiltonian`,
   `isHermitian_quantumPSpinHamiltonian`, `quantumPartition`, `quantumPressure`,
   `quantumPressure_zero_gamma`, `qremPressure`, `gammaCrit`, `qremPressure_eq_ln_cosh_iff`.

All results are established under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Anouar Kouraich, Chokri Manai, Simone Warzel, *The Quantum Random Energy Model is the Limit of
  Quantum $ p $-Spin Glasses*, arXiv:2505.02458 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory.PSpin

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Topology

noncomputable section

/-! ### Section 1: Ising Configurations, Spin Flips, and Normalized Overlap -/

/-- The Ising configuration space $\mathcal{Q}_N \cong \{-1, 1\}^N$ of $N$ spin-$1/2$ sites,
represented canonically as `Fin N → Bool`. -/
abbrev SpinConfig (N : ℕ) : Type := Fin N → Bool

/-- Single-site spin-flip operator $F_j \sigma$ negating the $j$-th spin coordinate of $\sigma$. -/
def spinFlip {N : ℕ} (j : Fin N) (σ : SpinConfig N) : SpinConfig N :=
  Function.update σ j (!σ j)

/-- Definitional unfolding of `spinFlip`. -/
theorem spinFlip_def {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    spinFlip j σ = Function.update σ j (!σ j) := by rfl

/-- Evaluating a single-site spin flip at the flipped coordinate negates that spin. -/
@[simp] theorem spinFlip_apply_self {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    spinFlip j σ j = !σ j := by
  simp [spinFlip_def]

/-- Evaluating a single-site spin flip at any other coordinate leaves that spin unchanged. -/
@[simp] theorem spinFlip_apply_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (σ : SpinConfig N) :
    spinFlip j σ i = σ i := by
  simp [spinFlip_def, hij]

/-- Single-site spin flips are involutive. -/
@[simp] theorem spinFlip_involutive {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    spinFlip j (spinFlip j σ) = σ := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Flipping a single spin moves a configuration by Hamming distance $1$. -/
theorem hammingDist_spinFlip_self {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    hammingDist (spinFlip j σ) σ = 1 := by
  have hfilter : Finset.univ.filter (fun i : Fin N ↦ spinFlip j σ i ≠ σ i) = {j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hammingDist, hfilter, card_singleton]

/-- Two Ising configurations have Hamming distance $1$ if and only if they differ by a single-site
spin flip. -/
theorem eq_spinFlip_iff_hammingDist_eq_one {N : ℕ} (σ τ : SpinConfig N) :
    (∃ j : Fin N, τ = spinFlip j σ) ↔ hammingDist σ τ = 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [hammingDist_comm]
    exact hammingDist_spinFlip_self j σ
  · intro h
    rw [hammingDist, Finset.card_eq_one] at h
    obtain ⟨j, hj⟩ := h
    refine ⟨j, ?_⟩
    ext i
    have hi : i ∈ Finset.univ.filter (fun k : Fin N ↦ σ k ≠ τ k) ↔ i = j := by
      rw [hj, mem_singleton]
    simp only [mem_filter, mem_univ, true_and] at hi
    by_cases hij : i = j
    · subst hij
      have hne : σ i ≠ τ i := hi.mpr rfl
      cases h1 : σ i <;> cases h2 : τ i <;> simp_all
    · have heq : ¬(σ i ≠ τ i) := fun hne ↦ hij (hi.mp hne)
      push Not at heq
      simp [hij, heq]

/-- Normalized spin overlap $r_N(\sigma, \tau) = \frac{1}{N} \sum_{j=1}^N \sigma_j \tau_j$. -/
def overlap (N : ℕ) (σ τ : SpinConfig N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, isingSpin (σ j) * isingSpin (τ j)

/-- Definitional unfolding of `overlap`. -/
theorem overlap_def (N : ℕ) (σ τ : SpinConfig N) :
    overlap N σ τ = (N : ℝ)⁻¹ * ∑ j : Fin N, isingSpin (σ j) * isingSpin (τ j) := by rfl

/-- The normalized spin overlap is symmetric. -/
theorem overlap_comm (N : ℕ) (σ τ : SpinConfig N) : overlap N σ τ = overlap N τ σ := by
  simp only [overlap_def, mul_comm]

/-- Self-overlap equals $1$ for every positive volume $N > 0$. -/
theorem overlap_self {N : ℕ} (hN : 0 < N) (σ : SpinConfig N) : overlap N σ σ = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [overlap_def]
  have hsum : ∑ j : Fin N, isingSpin (σ j) * isingSpin (σ j) = (N : ℝ) := by
    have hterm : ∀ j : Fin N, isingSpin (σ j) * isingSpin (σ j) = 1 := fun j ↦ by
      cases σ j <;> norm_num
    simp [hterm]
  rw [hsum, inv_mul_cancel₀ hN0]

/-- Exact identity relating normalized overlap and Hamming distance:
$1 - r_N(\sigma, \tau) = \frac{2}{N} \mathrm{dist}(\sigma, \tau)$ for $N > 0$. -/
theorem one_sub_overlap_eq_two_div_hammingDist {N : ℕ} (hN : 0 < N) (σ τ : SpinConfig N) :
    1 - overlap N σ τ = 2 * (hammingDist σ τ : ℝ) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ j : Fin N, (1 - isingSpin (σ j) * isingSpin (τ j)) =
      2 * (hammingDist σ τ : ℝ) := by
    rw [hammingDist, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases σ j <;> cases τ j <;> norm_num
  rw [overlap_def]
  have hN1 : (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
  calc 1 - (N : ℝ)⁻¹ * ∑ j : Fin N, isingSpin (σ j) * isingSpin (τ j)
      = (N : ℝ)⁻¹ * ((N : ℝ) - ∑ j : Fin N, isingSpin (σ j) * isingSpin (τ j)) := by
          field_simp [hN0]
    _ = (N : ℝ)⁻¹ * ∑ j : Fin N, (1 - isingSpin (σ j) * isingSpin (τ j)) := by
          rw [hN1, ← Finset.sum_sub_distrib]
    _ = 2 * (hammingDist σ τ : ℝ) / (N : ℝ) := by
          rw [hsum]; ring

/-- Normalized overlap expressed in terms of Hamming distance:
$r_N(\sigma, \tau) = 1 - \frac{2}{N} \mathrm{dist}(\sigma, \tau)$ for $N > 0$. -/
theorem overlap_eq_one_sub_two_div_hammingDist {N : ℕ} (hN : 0 < N) (σ τ : SpinConfig N) :
    overlap N σ τ = 1 - 2 * (hammingDist σ τ : ℝ) / (N : ℝ) := by
  linarith [one_sub_overlap_eq_two_div_hammingDist hN σ τ]

/-- For $N > 0$, the normalized spin overlap lies in $[-1, 1]$. -/
theorem overlap_mem_Icc {N : ℕ} (hN : 0 < N) (σ τ : SpinConfig N) :
    overlap N σ τ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdist_nat : hammingDist σ τ ≤ N := by
    simpa using (hammingDist_le_card_fintype (x := σ) (y := τ))
  have hdist : (hammingDist σ τ : ℝ) ≤ N := Nat.cast_le.mpr hdist_nat
  rw [overlap_eq_one_sub_two_div_hammingDist hN]
  constructor
  · have h1 : 2 * (hammingDist σ τ : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hN0]; linarith
    linarith
  · rw [sub_le_self_iff]; positivity

/-! ### Section 2: Centered Gaussian $p$-Spin Energy Landscapes -/

/-- Dependent-dimension family of centered Gaussian $p$-spin processes
$U_{p,N} : \mathcal{Q}_N \to \Omega \to \mathbb{R}$ indexed by $p, N \in \mathbb{N}$ with
normalized overlap covariance functions $c_{p,N} : \mathbb{R} \to \mathbb{R}$ satisfying
$\mathbb{E}[U_{p,N}(\sigma) U_{p,N}(\tau)] = N c_{p,N}(r_N(\sigma, \tau))$,
$c_{p,N}([-1, 1]) \subseteq [-1, 1]$, and uniform convergence $c_{p,N}(x) \to x^p$ on $[-1, 1]$
as $N \to \infty$. -/
structure IsPSpinProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ) (c : ℕ → ℕ → ℝ → ℝ) : Prop where
  /-- For every $p \ge 2$ and $N \ge 1$, $U_{p,N}$ is a Gaussian process on $\mathcal{Q}_N$. -/
  isGaussianProcess : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → IsGaussianProcess (U p N) P
  /-- Centeredness: $\mathbb{E}[U_{p,N}(\sigma)] = 0$. -/
  mean_zero : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → ∀ σ : SpinConfig N, ∫ ω, U p N σ ω ∂P = 0
  /-- Covariance structure:
  $\mathbb{E}[U_{p,N}(\sigma) U_{p,N}(\tau)] = N c_{p,N}(r_N(\sigma, \tau))$. -/
  cov_eq : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → ∀ σ τ : SpinConfig N,
    ∫ ω, U p N σ ω * U p N τ ω ∂P = (N : ℝ) * c p N (overlap N σ τ)
  /-- Range bound: $c_{p,N}([-1, 1]) \subseteq [-1, 1]$. -/
  mapsTo_Icc : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N →
    Set.MapsTo (c p N) (Set.Icc (-1) 1) (Set.Icc (-1) 1)
  /-- Uniform convergence $\lim_{N \to \infty} \sup_{x \in [-1, 1]} |c_{p,N}(x) - x^p| = 0$. -/
  tendstoUniformlyOn : ∀ p : ℕ, 2 ≤ p →
    TendstoUniformlyOn (fun N x ↦ c p N x) (fun x ↦ x ^ p) atTop (Set.Icc (-1) 1)

/-- Second moment (variance) of a centered Gaussian $p$-spin process at any configuration $\sigma$:
$\mathbb{E}[U_{p,N}(\sigma)^2] = N c_{p,N}(1)$. -/
theorem IsPSpinProcess.variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (σ : SpinConfig N) :
    ∫ ω, U p N σ ω ^ 2 ∂P = (N : ℝ) * c p N 1 := by
  have hcov := hU.cov_eq p hp N hN σ σ
  rw [overlap_self (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)] at hcov
  simpa [sq] using hcov

/-- For any two configurations $\sigma, \tau \in \mathcal{Q}_N$, the normalized covariance
$c_{p,N}(r_N(\sigma, \tau))$ lies in $[-1, 1]$. -/
theorem IsPSpinProcess.cov_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (σ τ : SpinConfig N) :
    c p N (overlap N σ τ) ∈ Set.Icc (-1 : ℝ) 1 :=
  hU.mapsTo_Icc p hp N hN (overlap_mem_Icc (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) σ τ)

/-- Strictly increasing $p$-tuples of spin indices $1 \le j_1 < \dots < j_p \le N$. -/
abbrev purePSpinCouplingIndices (p N : ℕ) : Type :=
  {J : Fin p → Fin N // StrictMono J}

/-- Explicit pure $p$-spin interaction energy
$$U_p(\sigma) = \sqrt{\frac{p!}{N^{p-1}}} \sum_{1 \le j_1 < \dots < j_p \le N}
g_{j_1,\dots,j_p} \sigma_{j_1} \cdots \sigma_{j_p}$$
given coupling variables $g_J(\omega)$. -/
def purePSpinEnergy {Ω : Type*} (p N : ℕ) (g : purePSpinCouplingIndices p N → Ω → ℝ)
    (σ : SpinConfig N) (ω : Ω) : ℝ :=
  Real.sqrt ((p.factorial : ℝ) / (N : ℝ) ^ (p - 1)) *
    ∑ J : purePSpinCouplingIndices p N, g J ω * ∏ k : Fin p, isingSpin (σ (J.val k))

/-- Definitional unfolding of `purePSpinEnergy`. -/
theorem purePSpinEnergy_def {Ω : Type*} (p N : ℕ) (g : purePSpinCouplingIndices p N → Ω → ℝ)
    (σ : SpinConfig N) (ω : Ω) :
    purePSpinEnergy p N g σ ω =
      Real.sqrt ((p.factorial : ℝ) / (N : ℝ) ^ (p - 1)) *
        ∑ J : purePSpinCouplingIndices p N, g J ω * ∏ k : Fin p, isingSpin (σ (J.val k)) := by rfl

/-! ### Section 3: Classical Pressure and Limiting REM Pressure -/

/-- Classical normalized partition function
$Z_N^{\mathrm{cl}}(\beta) = \frac{1}{2^N} \sum_{\sigma \in \mathcal{Q}_N}
\exp(-\beta U(\sigma))$. -/
def classicalPartition (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β * U σ)

/-- Definitional unfolding of `classicalPartition`. -/
theorem classicalPartition_def (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    classicalPartition N U β =
      ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β * U σ) := by rfl

/-- The classical normalized partition function is strictly positive. -/
theorem classicalPartition_pos (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    0 < classicalPartition N U β := by
  rw [classicalPartition_def]
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) N))
    (Finset.sum_pos (fun σ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Classical finite-volume pressure
$\Phi_N(\beta, 0) = \frac{1}{N} \ln \left(\frac{1}{2^N} \sum_{\sigma \in \mathcal{Q}_N}
\exp(-\beta U(\sigma))\right)$. -/
def classicalPressure (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (classicalPartition N U β)

/-- Definitional unfolding of `classicalPressure`. -/
theorem classicalPressure_def (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    classicalPressure N U β = (N : ℝ)⁻¹ * Real.log (classicalPartition N U β) := by rfl

/-- At infinite temperature ($\beta = 0$), the classical normalized pressure vanishes. -/
@[simp] theorem classicalPressure_zero_beta (N : ℕ) (U : SpinConfig N → ℝ) :
    classicalPressure N U 0 = 0 := by
  have hcard : Fintype.card (SpinConfig N) = 2 ^ N := by simp
  rw [classicalPressure_def, classicalPartition_def]
  simp [hcard]

/-- Critical inverse temperature $\beta_c = \sqrt{2 \ln 2}$ of the random energy model. -/
def betaCrit : ℝ := Real.sqrt (2 * Real.log 2)

/-- Definitional unfolding of `betaCrit`. -/
theorem betaCrit_def : betaCrit = Real.sqrt (2 * Real.log 2) := by rfl

/-- Positivity of the REM critical inverse temperature $\beta_c > 0$. -/
theorem betaCrit_pos : 0 < betaCrit :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- Square of the REM critical inverse temperature: $\beta_c^2 = 2 \ln 2$. -/
theorem betaCrit_sq : betaCrit ^ 2 = 2 * Real.log 2 :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

/-- Limiting quenched pressure of Derrida's classical random energy model:
$\Phi_\infty(\beta, 0) = \frac{1}{2} \beta^2$ for $\beta \le \beta_c$ and
$\beta \beta_c - \frac{1}{2} \beta_c^2$ for $\beta > \beta_c$. -/
def remPressure (β : ℝ) : ℝ :=
  if β ≤ betaCrit then (1 / 2 : ℝ) * β ^ 2 else β * betaCrit - (1 / 2 : ℝ) * betaCrit ^ 2

/-- Definitional unfolding of `remPressure`. -/
theorem remPressure_def (β : ℝ) :
    remPressure β =
      if β ≤ betaCrit then (1 / 2 : ℝ) * β ^ 2 else β * betaCrit - (1 / 2 : ℝ) * betaCrit ^ 2 := by
  rfl

/-- High-temperature branch of the REM pressure: $\Phi_\infty(\beta, 0) = \frac{1}{2}\beta^2$ for
$\beta \le \beta_c$. -/
theorem remPressure_of_le {β : ℝ} (hβ : β ≤ betaCrit) :
    remPressure β = (1 / 2 : ℝ) * β ^ 2 := by
  simp [remPressure_def, hβ]

/-- Low-temperature frozen branch of the REM pressure:
$\Phi_\infty(\beta, 0) = \beta \beta_c - \frac{1}{2}\beta_c^2$ for $\beta > \beta_c$. -/
theorem remPressure_of_gt {β : ℝ} (hβ : betaCrit < β) :
    remPressure β = β * betaCrit - (1 / 2 : ℝ) * betaCrit ^ 2 := by
  simp [remPressure_def, not_le.mpr hβ]

/-- The REM pressure vanishes at $\beta = 0$. -/
@[simp] theorem remPressure_zero : remPressure 0 = 0 := by
  rw [remPressure_of_le betaCrit_pos.le]; norm_num

/-- At the critical inverse temperature, $\Phi_\infty(\beta_c, 0) = \ln 2$. -/
theorem remPressure_betaCrit : remPressure betaCrit = Real.log 2 := by
  rw [remPressure_of_le le_rfl, betaCrit_sq]; ring

/-- Nonnegativity of the REM pressure for $\beta \ge 0$. -/
theorem remPressure_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ remPressure β := by
  by_cases h : β ≤ betaCrit
  · rw [remPressure_of_le h]; positivity
  · push Not at h
    rw [remPressure_of_gt h]
    nlinarith [betaCrit_pos]

/-- The classical REM limiting pressure is continuous on $\mathbb{R}$. -/
theorem continuous_remPressure : Continuous remPressure := by
  refine Continuous.if_le (hf := continuous_id) (hg := continuous_const)
    (by fun_prop) (by fun_prop) fun β hβ ↦ ?_
  rw [hβ]; ring

/-! ### Section 4: Transverse Field Hamiltonian, Quantum Pressure, and QREM Pressure -/

/-- Transverse magnetic field operator $T$ on $\ell^2(\mathcal{Q}_N)$:
$T_{\sigma, \sigma'} = 1$ if $\mathrm{dist}(\sigma, \sigma') = 1$ and $0$ otherwise. -/
def transverseField (N : ℕ) : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  Matrix.of fun σ σ' ↦ if hammingDist σ σ' = 1 then 1 else 0

/-- Definitional unfolding of `transverseField`. -/
theorem transverseField_def (N : ℕ) :
    transverseField N = Matrix.of fun σ σ' ↦ if hammingDist σ σ' = 1 then 1 else 0 := by rfl

/-- Matrix entry evaluation for `transverseField`. -/
theorem transverseField_apply (N : ℕ) (σ σ' : SpinConfig N) :
    transverseField N σ σ' = if hammingDist σ σ' = 1 then 1 else 0 := by rfl

/-- The transverse magnetic field operator $T$ is Hermitian. -/
theorem isHermitian_transverseField (N : ℕ) : (transverseField N).IsHermitian := by
  ext σ σ'
  simp only [conjTranspose_apply, transverseField_apply, hammingDist_comm]
  split_ifs <;> simp

/-- Quantum $p$-spin glass Hamiltonian $H_N = U - \Gamma T$ on $\ell^2(\mathcal{Q}_N)$, where $U$
acts diagonally and $\Gamma \ge 0$ is the transverse field strength. -/
def quantumPSpinHamiltonian (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  Matrix.diagonal (fun σ ↦ (U σ : ℂ)) - Γ • transverseField N

/-- Definitional unfolding of `quantumPSpinHamiltonian`. -/
theorem quantumPSpinHamiltonian_def (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    quantumPSpinHamiltonian N U Γ =
      Matrix.diagonal (fun σ ↦ (U σ : ℂ)) - Γ • transverseField N := by rfl

/-- The quantum $p$-spin glass Hamiltonian $H_N = U - \Gamma T$ is Hermitian. -/
theorem isHermitian_quantumPSpinHamiltonian (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    (quantumPSpinHamiltonian N U Γ).IsHermitian := by
  rw [quantumPSpinHamiltonian_def]
  have hdiag : (Matrix.diagonal (fun σ : SpinConfig N ↦ (U σ : ℂ))).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro σ; exact Complex.conj_ofReal (U σ)
  exact hdiag.sub ((isHermitian_transverseField N).smul (IsSelfAdjoint.all Γ))

/-- Quantum normalized partition function
$Z_N(\beta, \Gamma) = \frac{1}{2^N} \mathrm{Re}\,\mathrm{Tr} \exp(-\beta H_N)$. -/
def quantumPartition (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ *
    Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N U Γ))).trace

/-- Definitional unfolding of `quantumPartition`. -/
theorem quantumPartition_def (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) :
    quantumPartition N U β Γ =
      ((2 : ℝ) ^ N)⁻¹ *
        Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N U Γ))).trace := by rfl

/-- The quantum normalized partition function is strictly positive. -/
theorem quantumPartition_pos (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) :
    0 < quantumPartition N U β Γ := by
  have hK : (-(β • quantumPSpinHamiltonian N U Γ)).IsHermitian :=
    ((isHermitian_quantumPSpinHamiltonian N U Γ).smul (IsSelfAdjoint.all β)).neg
  rw [quantumPartition_def]
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) N)) hK.re_trace_exp_pos

/-- Quantum finite-volume pressure
$\Phi_N(\beta, \Gamma) = \frac{1}{N} \ln \left(\frac{1}{2^N}
\mathrm{Re}\,\mathrm{Tr} \exp(-\beta H_N)\right)$. -/
def quantumPressure (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (quantumPartition N U β Γ)

/-- Definitional unfolding of `quantumPressure`. -/
theorem quantumPressure_def (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) :
    quantumPressure N U β Γ = (N : ℝ)⁻¹ * Real.log (quantumPartition N U β Γ) := by rfl

/-- At infinite temperature ($\beta = 0$), the quantum normalized pressure vanishes. -/
@[simp] theorem quantumPressure_zero_beta (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    quantumPressure N U 0 Γ = 0 := by
  have hcard : Fintype.card (SpinConfig N) = 2 ^ N := by simp
  have h0 : -((0 : ℝ) • quantumPSpinHamiltonian N U Γ) = 0 := by simp
  rw [quantumPressure_def, quantumPartition_def, h0, NormedSpace.exp_zero, Matrix.trace_one,
    hcard, Nat.cast_pow, Nat.cast_ofNat, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.ofReal_re, inv_mul_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)),
    Real.log_one, mul_zero]

private lemma exp_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun i ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i ↦ (Real.exp (d i) : ℂ)) := by
  set A : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hA : A.IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; exact Complex.conj_ofReal (d i)
  rw [← hA.cfc_exp]
  ext i j
  let B : Matrix Unit Unit ℂ := algebraMap ℝ (Matrix Unit Unit ℂ) (d j)
  have hB : B.IsHermitian := by ext ⟨⟩ ⟨⟩; exact Complex.conj_ofReal (d j)
  let V : Matrix ι Unit ℂ := Matrix.of fun k _ ↦ if k = j then 1 else 0
  have hAV : A * V = V * B := by
    ext k ⟨⟩
    simp only [A, B, V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton]
    have hB0 : (algebraMap ℝ (Matrix Unit Unit ℂ)) (d j) () () = (d j : ℂ) := rfl
    rw [hB0]
    by_cases hkj : k = j <;> simp [hkj]
  have hcfc := congrFun (congrFun (hA.cfc_mul_eq_mul_cfc hB hAV Real.exp) i) ()
  have hcfcB : cfc Real.exp B = algebraMap ℝ (Matrix Unit Unit ℂ) (Real.exp (d j)) :=
    cfc_algebraMap ..
  rw [hcfcB] at hcfc
  have hB1 : (algebraMap ℝ (Matrix Unit Unit ℂ) (Real.exp (d j))) () () = (Real.exp (d j) : ℂ) :=
    rfl
  simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, V, Matrix.of_apply,
    hB1] at hcfc
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ite_mul, one_mul, zero_mul] at hcfc
  rw [hcfc, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

/-- At zero transverse field ($\Gamma = 0$), the quantum pressure reduces identically to the
classical pressure $\Phi_N(\beta, 0)$. -/
theorem quantumPressure_zero_gamma (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    quantumPressure N U β 0 = classicalPressure N U β := by
  rw [quantumPressure_def, classicalPressure_def]
  congr 1
  rw [quantumPartition_def, classicalPartition_def]
  congr 1
  have hmat : -(β • quantumPSpinHamiltonian N U 0) =
      Matrix.diagonal (fun σ : SpinConfig N ↦ ((-β * U σ : ℝ) : ℂ)) := by
    ext σ σ'
    simp only [quantumPSpinHamiltonian_def, zero_smul, sub_zero,
      Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, diagonal_apply]
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  rw [hmat, exp_diagonal_real, Matrix.trace_diagonal]
  congr 1
  change (Complex.reCLM (∑ σ : SpinConfig N, (Real.exp (-β * U σ) : ℂ))) = _
  rw [map_sum Complex.reCLM]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact Complex.ofReal_re _

/-- Limiting quenched pressure of the quantum random energy model:
$\Phi_\infty(\beta, \Gamma) = \max \{ \Phi_\infty(\beta, 0), \ln \cosh(\beta \Gamma) \}$. -/
def qremPressure (β Γ : ℝ) : ℝ :=
  max (remPressure β) (Real.log (Real.cosh (β * Γ)))

/-- Definitional unfolding of `qremPressure`. -/
theorem qremPressure_def (β Γ : ℝ) :
    qremPressure β Γ = max (remPressure β) (Real.log (Real.cosh (β * Γ))) := by rfl

/-- At zero transverse field ($\Gamma = 0$), the QREM pressure reduces to the classical REM
pressure. -/
@[simp] theorem qremPressure_zero_gamma (β : ℝ) :
    qremPressure β 0 = remPressure β := by
  rw [qremPressure_def, mul_zero, Real.cosh_zero, Real.log_one]
  exact max_eq_left (by
    by_cases hβ : 0 ≤ β
    · exact remPressure_nonneg hβ
    · push Not at hβ
      rw [remPressure_of_le (le_trans hβ.le betaCrit_pos.le)]
      positivity)

/-- Critical transverse field strength
$\Gamma_c(\beta) = \beta^{-1} \mathrm{arcosh}(\exp(\Phi_\infty(\beta, 0)))$ for $\beta > 0$. -/
def gammaCrit (β : ℝ) : ℝ :=
  β⁻¹ * Real.arcosh (Real.exp (remPressure β))

/-- Definitional unfolding of `gammaCrit`. -/
theorem gammaCrit_def (β : ℝ) :
    gammaCrit β = β⁻¹ * Real.arcosh (Real.exp (remPressure β)) := by rfl

/-- First-order quantum phase transition threshold: for $\beta > 0$ and $\Gamma \ge 0$,
$\Phi_\infty(\beta, \Gamma) = \ln \cosh(\beta \Gamma)$ if and only if $\Gamma \ge \Gamma_c(\beta)$.
-/
theorem qremPressure_eq_ln_cosh_iff {β Γ : ℝ} (hβ : 0 < β) (hΓ : 0 ≤ Γ) :
    qremPressure β Γ = Real.log (Real.cosh (β * Γ)) ↔ gammaCrit β ≤ Γ := by
  rw [qremPressure_def, max_eq_right_iff, gammaCrit_def, inv_mul_le_iff₀ hβ,
    Real.le_log_iff_exp_le (Real.cosh_pos _)]
  have hexp : 1 ≤ Real.exp (remPressure β) :=
    Real.one_le_exp (remPressure_nonneg hβ.le)
  have hcosh : 1 ≤ Real.cosh (β * Γ) := Real.one_le_cosh _
  rw [← Real.arcosh_le_arcosh (zero_lt_one.trans_le hexp) (zero_lt_one.trans_le hcosh),
    Real.arcosh_cosh (mul_nonneg hβ.le hΓ)]

end

end ProbabilityTheory.PSpin
