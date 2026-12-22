module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Positive Operator-Valued Measures, Quantum Ensembles, and Accessible Information

For finite-dimensional Hilbert spaces `EuclideanSpace 𝕜 d` and matrix algebras `Matrix d d 𝕜` over
`[RCLike 𝕜]` (`ℝ` or `ℂ`), this module develops under standard Lean axioms rank-one outer products
(`Matrix.ketBra`), finite Positive Operator-Valued Measures (`Matrix.IsFinitePOVM`), quantum state
ensembles (`Matrix.IsQuantumEnsemble`), Born outcome probabilities (`Matrix.bornProb`), ensemble
average states (`Matrix.ensembleAvgState`), classical-quantum Shannon mutual information and
accessible information (`Matrix.ensembleMutualInfo`, `Matrix.accessibleInfo`, and base-2 forms),
Davies' spectral rank-one refinement (`Matrix.exists_rankOne_isFinitePOVM_le_ensembleMutualInfo`,
`Matrix.accessibleInfoLog2_le_of_rankOne_bound`), closed-form evaluations for identical-state and
uniform orthonormal pure-state ensembles, and concrete qubit witnesses.

## Main declarations

- `Matrix.ketBra`, `Matrix.ketBra_apply`, `Matrix.ketBra_zero`, `Matrix.ketBra_smul`,
  `Matrix.ketBra_smul_real`, `Matrix.ketBra_smul_unit`, `Matrix.isHermitian_ketBra`,
  `Matrix.posSemidef_ketBra`, `Matrix.trace_ketBra`, `Matrix.isDensityMatrix_ketBra`,
  `Matrix.trace_mul_ketBra`, `Matrix.re_trace_mul_ketBra`, `Matrix.trace_ketBra_mul_ketBra`.
- `Matrix.IsFinitePOVM`, `Matrix.isFinitePOVM_reindex`, `Matrix.isFinitePOVM_unique_one`,
  `Matrix.isFinitePOVM_orthonormalBasis`, `Matrix.exists_rankOne_sum_eq_of_posSemidef`,
  `Matrix.IsQuantumEnsemble`, `Matrix.isQuantumEnsemble_uniform_pure`, `Matrix.bornProb`,
  `Matrix.bornProb_nonneg`, `Matrix.bornProb_ketBra_ketBra`, `Matrix.sum_bornProb_eq_one`,
  `Matrix.bornProb_le_one`, `Matrix.ensembleAvgState`,
  `Matrix.IsQuantumEnsemble.isDensityMatrix_ensembleAvgState`, `Matrix.bornProb_ensembleAvgState`.
- `Matrix.ensembleMutualInfo`, `Matrix.ensembleMutualInfoLog2`,
  `Matrix.ensembleMutualInfo_reindex`, `Matrix.ensembleMutualInfoLog2_reindex`,
  `Matrix.ensembleMutualInfo_eq_prior_sub_cond`,
  `Matrix.ensembleMutualInfo_eq_prior_sub_cond_ite`, `Matrix.ensembleMutualInfo_nonneg`,
  `Matrix.ensembleMutualInfoLog2_nonneg`, `Matrix.ensembleMutualInfo_le_prior_entropy`,
  `Matrix.ensembleMutualInfo_le_log_card`, `Matrix.ensembleMutualInfoLog2_le_logb_card`.
- `Matrix.accessibleInfoSet`, `Matrix.accessibleInfo`, `Matrix.accessibleInfoLog2`,
  `Matrix.accessibleInfoSet_nonempty`, `Matrix.IsQuantumEnsemble.accessibleInfoSet_bddAbove`,
  `Matrix.ensembleMutualInfo_le_accessibleInfo`,
  `Matrix.ensembleMutualInfoLog2_le_accessibleInfoLog2`, `Matrix.accessibleInfo_le_iff`,
  `Matrix.accessibleInfoLog2_le_iff`, `Matrix.accessibleInfo_eq_of_isFinitePOVM_of_le`,
  `Matrix.accessibleInfoLog2_eq_of_isFinitePOVM_of_le`.
- `Matrix.exists_rankOne_isFinitePOVM_le_ensembleMutualInfo`,
  `Matrix.exists_rankOne_isFinitePOVM_le_ensembleMutualInfoLog2`,
  `Matrix.accessibleInfo_le_of_rankOne_bound`, `Matrix.accessibleInfoLog2_le_of_rankOne_bound`,
  `Matrix.accessibleInfoLog2_const_eq_zero`, `Matrix.accessibleInfoLog2_orthonormalBasis`,
  `Matrix.exists_qubit_orthogonal_accessibleInfoLog2_eq_one`,
  `Matrix.exists_qubit_const_accessibleInfoLog2_eq_zero`.

## References

* Alvan Arulandu, *Resolving the Edge of a Quantum Pyramid*, arXiv:2606.14698 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Section 1: Rank-One Outer Products (`ketBra`) -/

section KetBra
variable {d 𝕜 : Type*} [RCLike 𝕜]

/-- The rank-one Hermitian outer product `|ψ⟩⟨ψ|` associated to `ψ : EuclideanSpace 𝕜 d`, with
`(i, j)`-entry `ψ_i * conj(ψ_j)`. -/
def ketBra (ψ : EuclideanSpace 𝕜 d) : Matrix d d 𝕜 := Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)

theorem ketBra_def (ψ : EuclideanSpace 𝕜 d) :
    ketBra ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by rfl

@[simp, grind =] theorem ketBra_apply (ψ : EuclideanSpace 𝕜 d) (i j : d) :
    ketBra ψ i j = ψ.ofLp i * star (ψ.ofLp j) := by simp [ketBra_def, vecMulVec_apply]

@[simp, grind =] theorem ketBra_zero : ketBra (0 : EuclideanSpace 𝕜 d) = 0 := by ext i j; simp

/-- Scaling `ψ` by `c : 𝕜` scales `ketBra ψ` by `‖c‖ ^ 2`. -/
theorem ketBra_smul (c : 𝕜) (ψ : EuclideanSpace 𝕜 d) :
    ketBra (c • ψ) = (‖c‖ ^ 2 : ℝ) • ketBra ψ := by
  ext i j
  simp only [ketBra_apply, PiLp.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul]
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
  rw [← hc]; ring

/-- Scaling `ψ` by a real scalar `c : ℝ` scales `ketBra ψ` by `c ^ 2`. -/
theorem ketBra_smul_real (c : ℝ) (ψ : EuclideanSpace 𝕜 d) :
    ketBra (c • ψ) = c ^ 2 • ketBra ψ := by
  have hc : (c • ψ) = ((c : 𝕜) • ψ) := by ext i; simp [RCLike.real_smul_eq_coe_mul]
  rw [hc, ketBra_smul, RCLike.norm_ofReal, sq_abs]

/-- Phase invariance: scaling `ψ` by `ω` with `‖ω‖ = 1` leaves `ketBra ψ` unchanged. -/
theorem ketBra_smul_unit {ω : 𝕜} (hω : ‖ω‖ = 1) (ψ : EuclideanSpace 𝕜 d) :
    ketBra (ω • ψ) = ketBra ψ := by rw [ketBra_smul, hω, one_pow, one_smul]

/-- Every rank-one outer product `ketBra ψ` is Hermitian. -/
theorem isHermitian_ketBra (ψ : EuclideanSpace 𝕜 d) : (ketBra ψ).IsHermitian := by
  ext i j; simp [conjTranspose_apply, mul_comm]

/-- Every rank-one outer product `ketBra ψ` is positive semidefinite. -/
theorem posSemidef_ketBra (ψ : EuclideanSpace 𝕜 d) : (ketBra ψ).PosSemidef := by
  refine ⟨isHermitian_ketBra ψ, fun x ↦ ?_⟩
  let s : 𝕜 := x.sum fun j xj ↦ star (ψ.ofLp j) * xj
  have hs : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ketBra ψ i j * xj) = star s * s := by
    simp only [s, Finsupp.sum, ketBra_apply, star_sum, star_mul, star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs]; exact star_mul_self_nonneg s

variable [Fintype d]

/-- The trace of `ketBra ψ` equals `‖ψ‖ ^ 2` cast into `𝕜`. -/
theorem trace_ketBra (ψ : EuclideanSpace 𝕜 d) : (ketBra ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag, ketBra_apply]
  have hterm : ∀ i : d, ψ.ofLp i * star (ψ.ofLp i) = ((‖ψ.ofLp i‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
    rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
  simp_rw [hterm, ← RCLike.ofReal_sum, EuclideanSpace.norm_sq_eq]

/-- For a unit vector `ψ` (`‖ψ‖ = 1`), `ketBra ψ` is a quantum density matrix. -/
theorem isDensityMatrix_ketBra {ψ : EuclideanSpace 𝕜 d} (hψ : ‖ψ‖ = 1) :
    (ketBra ψ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_ketBra ψ,
    by rw [trace_ketBra, hψ, one_pow, RCLike.ofReal_one]⟩

/-- Trace-quadratic-form identity `Tr(A |ψ⟩⟨ψ|) = ⟨ψ, A ψ⟩` for an arbitrary square matrix `A`. -/
theorem trace_mul_ketBra (A : Matrix d d 𝕜) (ψ : EuclideanSpace 𝕜 d) :
    (A * ketBra ψ).trace = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketBra_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Real-part trace-quadratic-form identity `re Tr(A |ψ⟩⟨ψ|) = re (star ψ ⬝ᵥ (A *ᵥ ψ))`. -/
theorem re_trace_mul_ketBra (A : Matrix d d 𝕜) (ψ : EuclideanSpace 𝕜 d) :
    RCLike.re (A * ketBra ψ).trace = RCLike.re (star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)) := by
  rw [trace_mul_ketBra]

/-- Overlap trace formula `Tr(|ψ⟩⟨ψ| |φ⟩⟨φ|) = ‖⟪ψ, φ⟫_𝕜‖ ^ 2`. -/
theorem trace_ketBra_mul_ketBra (ψ φ : EuclideanSpace 𝕜 d) :
    (ketBra ψ * ketBra φ).trace = ((‖⟪ψ, φ⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [trace_mul_ketBra]
  have hmv : ketBra ψ *ᵥ φ.ofLp = fun i ↦ ψ.ofLp i * ⟪ψ, φ⟫_𝕜 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ketBra_apply, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.star_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmv]; simp only [dotProduct, Pi.star_apply]
  have hsum : (∑ i : d, star (φ.ofLp i) * (ψ.ofLp i * ⟪ψ, φ⟫_𝕜)) = ⟪φ, ψ⟫_𝕜 * ⟪ψ, φ⟫_𝕜 := by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum, ← inner_conj_symm ψ φ, RCLike.mul_conj, RCLike.norm_conj]; norm_cast

end KetBra

/-! ### Section 2: POVMs, Quantum Ensembles, Born Probabilities, and Spectral Rank-One Sums -/

section POVMBasic
variable {κ κ' d 𝕜 : Type*} [Fintype κ] [DecidableEq d] [RCLike 𝕜]

/-- A finite family `M : κ → Matrix d d 𝕜` is a *Positive Operator-Valued Measure* (POVM) if every
effect operator `M k` is positive semidefinite and `∑ k, M k = 1`. -/
def IsFinitePOVM (M : κ → Matrix d d 𝕜) : Prop := (∀ k, (M k).PosSemidef) ∧ ∑ k, M k = 1

theorem isFinitePOVM_def (M : κ → Matrix d d 𝕜) :
    IsFinitePOVM M = ((∀ k, (M k).PosSemidef) ∧ ∑ k, M k = 1) := by rfl

@[simp, grind =] theorem isFinitePOVM_iff {M : κ → Matrix d d 𝕜} :
    IsFinitePOVM M ↔ (∀ k, (M k).PosSemidef) ∧ ∑ k, M k = 1 := by rfl

theorem IsFinitePOVM.posSemidef {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) (k : κ) :
    (M k).PosSemidef := hM.1 k

theorem IsFinitePOVM.isHermitian {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) (k : κ) :
    (M k).IsHermitian := (hM.1 k).isHermitian

theorem IsFinitePOVM.sum_eq_one {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) : ∑ k, M k = 1 := hM.2

variable [Fintype κ'] in
/-- Reindexing a POVM along a bijection `e : κ' ≃ κ` preserves `IsFinitePOVM`. -/
theorem IsFinitePOVM.reindex {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) (e : κ' ≃ κ) :
    IsFinitePOVM (fun k' ↦ M (e k')) := ⟨fun k' ↦ hM.1 (e k'), by rw [Equiv.sum_comp e M, hM.2]⟩

variable [Fintype κ'] in
/-- Equivalence characterization of `IsFinitePOVM` under outcome reindexing `e : κ' ≃ κ`. -/
theorem isFinitePOVM_reindex (e : κ' ≃ κ) {M : κ → Matrix d d 𝕜} :
    IsFinitePOVM (fun k' ↦ M (e k')) ↔ IsFinitePOVM M :=
  ⟨fun h ↦ by convert h.reindex e.symm; simp, fun h ↦ h.reindex e⟩

/-- The trivial single-outcome measurement `fun _ : Fin 1 ↦ 1` is a POVM. -/
theorem isFinitePOVM_unique_one : IsFinitePOVM (fun _ : Fin 1 ↦ (1 : Matrix d d 𝕜)) :=
  ⟨fun _ ↦ PosSemidef.one, by simp⟩

variable [Fintype d] in
/-- Projecting onto an orthonormal basis `b : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 d)` defines a
rank-one projective POVM `fun k ↦ ketBra (b k)`. -/
theorem isFinitePOVM_orthonormalBasis (b : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 d)) :
    IsFinitePOVM (fun k ↦ ketBra (b k)) := by
  refine ⟨fun k ↦ posSemidef_ketBra (b k), ?_⟩
  ext i j; simp only [Matrix.sum_apply, ketBra_apply, Matrix.one_apply]
  have hei : ∀ k : κ, (b k).ofLp i = ⟪EuclideanSpace.single i (1 : 𝕜), b k⟫_𝕜 := fun k ↦ by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hej : ∀ k : κ, star ((b k).ofLp j) = ⟪b k, EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 := fun k ↦ by
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.star_def]
  simp_rw [hei, hej]
  rw [b.sum_inner_mul_inner, EuclideanSpace.inner_single_left, map_one, one_mul]; simp

end POVMBasic

section EnsembleAndBorn
variable {ι κ d 𝕜 : Type*} [RCLike 𝕜]

/-- Spectral rank-one decomposition: every positive semidefinite matrix `E : Matrix d d 𝕜` is the
sum `∑ r : d, ketBra (w r)` of `|d|` rank-one outer products. -/
theorem exists_rankOne_sum_eq_of_posSemidef [Fintype d] {E : Matrix d d 𝕜} (hE : E.PosSemidef) :
    ∃ w : d → EuclideanSpace 𝕜 d, E = ∑ r : d, ketBra (w r) := by
  classical
  refine ⟨fun r ↦ Real.sqrt (hE.1.eigenvalues r) • hE.1.eigenvectorBasis r, ?_⟩
  ext i j; rw [Matrix.sum_apply, hE.1.apply_eq_sum_eigenvalues i j]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ketBra_smul_real, Matrix.smul_apply, ketBra_apply, Real.sq_sqrt (hE.eigenvalues_nonneg r),
    RCLike.real_smul_eq_coe_mul, hE.1.eigenvectorUnitary_apply i r,
    hE.1.eigenvectorUnitary_apply j r, mul_assoc]

/-- The ensemble average quantum state `∑ j, π j • ρ j`. -/
def ensembleAvgState [Fintype ι] (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) : Matrix d d 𝕜 :=
  ∑ j, π j • ρ j

theorem ensembleAvgState_def [Fintype ι] (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) :
    ensembleAvgState π ρ = ∑ j, π j • ρ j := by rfl

@[simp, grind =] theorem ensembleAvgState_apply [Fintype ι] (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜)
    (a b : d) : ensembleAvgState π ρ a b = ∑ j, π j • ρ j a b := by
  simp [ensembleAvgState_def, Matrix.sum_apply]

variable [Fintype d]

/-- The Born-rule outcome functional `re Tr(ρ E)` pairing a state `ρ` with an effect `E`. -/
def bornProb (ρ E : Matrix d d 𝕜) : ℝ := RCLike.re (ρ * E).trace

theorem bornProb_def (ρ E : Matrix d d 𝕜) : bornProb ρ E = RCLike.re (ρ * E).trace := by rfl

@[simp, grind =] theorem bornProb_apply (ρ E : Matrix d d 𝕜) :
    bornProb ρ E = RCLike.re (ρ * E).trace := by rfl

/-- Born outcome probabilities against `ketBra ψ` equal `re (star ψ ⬝ᵥ (ρ *ᵥ ψ))`. -/
theorem bornProb_ketBra (ρ : Matrix d d 𝕜) (ψ : EuclideanSpace 𝕜 d) :
    bornProb ρ (ketBra ψ) = RCLike.re (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)) := re_trace_mul_ketBra ρ ψ

/-- Born transition probability between rank-one outer products:
`bornProb (ketBra ψ) (ketBra φ) = ‖⟪ψ, φ⟫_𝕜‖ ^ 2`. -/
theorem bornProb_ketBra_ketBra (ψ φ : EuclideanSpace 𝕜 d) :
    bornProb (ketBra ψ) (ketBra φ) = ‖⟪ψ, φ⟫_𝕜‖ ^ 2 := by
  rw [bornProb_def, trace_ketBra_mul_ketBra, RCLike.ofReal_re]

/-- For positive semidefinite matrices `ρ` and `E`, `bornProb ρ E` is nonnegative. -/
theorem bornProb_nonneg {ρ E : Matrix d d 𝕜} (hρ : ρ.PosSemidef) (hE : E.PosSemidef) :
    0 ≤ bornProb ρ E := by
  obtain ⟨w, rfl⟩ := exists_rankOne_sum_eq_of_posSemidef hE
  rw [bornProb_def, Matrix.mul_sum, trace_sum, map_sum]
  exact Finset.sum_nonneg fun r _ ↦ by
    rw [re_trace_mul_ketBra]; exact hρ.re_dotProduct_nonneg (w r).ofLp

variable [Fintype κ] [DecidableEq d] in
/-- Completeness of Born probabilities: `∑ k, bornProb ρ (M k) = 1` for a density matrix `ρ` and
POVM `M`. -/
theorem sum_bornProb_eq_one {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix)
    {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) : ∑ k, bornProb ρ (M k) = 1 := by
  simp_rw [bornProb_def, ← map_sum, ← trace_sum, ← Matrix.mul_sum, hM.sum_eq_one, mul_one,
    hρ.re_trace]

variable [Fintype κ] [DecidableEq d] in
/-- Every Born outcome probability of a density matrix `ρ` under a POVM `M` is at most `1`. -/
theorem bornProb_le_one {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix)
    {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) (k : κ) : bornProb ρ (M k) ≤ 1 := by
  rw [← sum_bornProb_eq_one hρ hM]
  exact Finset.single_le_sum (fun k' _ ↦ bornProb_nonneg hρ.posSemidef (hM.posSemidef k'))
    (Finset.mem_univ k)

variable [Fintype ι]

/-- A pair `(π, ρ)` of prior weights `π : ι → ℝ` and states `ρ : ι → Matrix d d 𝕜` is a *quantum
state ensemble* if `π` is a probability distribution and every `ρ j` is a density matrix. -/
def IsQuantumEnsemble (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) : Prop :=
  (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ ∀ j, (ρ j).IsDensityMatrix

theorem isQuantumEnsemble_def (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) :
    IsQuantumEnsemble π ρ = ((∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ ∀ j, (ρ j).IsDensityMatrix) := by rfl

@[simp, grind =] theorem isQuantumEnsemble_iff {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜} :
    IsQuantumEnsemble π ρ ↔ (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ ∀ j, (ρ j).IsDensityMatrix := by rfl

theorem IsQuantumEnsemble.prob_nonneg {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (h : IsQuantumEnsemble π ρ) (j : ι) : 0 ≤ π j := h.1 j

theorem IsQuantumEnsemble.sum_prob_eq_one {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (h : IsQuantumEnsemble π ρ) : ∑ j, π j = 1 := h.2.1

theorem IsQuantumEnsemble.isDensityMatrix {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (h : IsQuantumEnsemble π ρ) (j : ι) : (ρ j).IsDensityMatrix := h.2.2 j

/-- The index set `ι` of a quantum state ensemble is nonempty (`∑ j, π j = 1 ≠ 0`). -/
theorem IsQuantumEnsemble.nonempty_index {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (h : IsQuantumEnsemble π ρ) : Nonempty ι := by
  by_contra hemp; rw [not_nonempty_iff] at hemp; have hsum := h.sum_prob_eq_one; simp at hsum

/-- A uniform ensemble of unit pure states `ketBra (ψ j)` (`‖ψ j‖ = 1`) on a nonempty finite index
type `ι` is a quantum state ensemble. -/
theorem isQuantumEnsemble_uniform_pure [Nonempty ι] {ψ : ι → EuclideanSpace 𝕜 d}
    (hψ : ∀ j, ‖ψ j‖ = 1) :
    IsQuantumEnsemble (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (fun j ↦ ketBra (ψ j)) :=
  ⟨fun _ ↦ by positivity, by simp [Finset.sum_const, nsmul_eq_mul],
    fun j ↦ isDensityMatrix_ketBra (hψ j)⟩

/-- The average state `ensembleAvgState π ρ` of a quantum state ensemble is a density matrix. -/
theorem IsQuantumEnsemble.isDensityMatrix_ensembleAvgState {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (h : IsQuantumEnsemble π ρ) : (ensembleAvgState π ρ).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posSemidef_sum Finset.univ fun j _ ↦
    ((h.isDensityMatrix j).posSemidef).smul (h.prob_nonneg j), ?_⟩
  rw [ensembleAvgState_def, trace_sum]
  have hterm : ∀ j : ι, (π j • ρ j).trace = ((π j : ℝ) : 𝕜) := fun j ↦ by
    rw [trace_smul, (h.isDensityMatrix j).trace, RCLike.real_smul_eq_coe_mul, mul_one]
  simp_rw [hterm, ← RCLike.ofReal_sum, h.sum_prob_eq_one, RCLike.ofReal_one]

/-- Linearity of Born probabilities across the ensemble average state:
`bornProb (ensembleAvgState π ρ) E = ∑ j, π j * bornProb (ρ j) E`. -/
theorem bornProb_ensembleAvgState (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) (E : Matrix d d 𝕜) :
    bornProb (ensembleAvgState π ρ) E = ∑ j, π j * bornProb (ρ j) E := by
  simp only [bornProb_def, ensembleAvgState_def, Matrix.sum_mul, Matrix.smul_mul, trace_sum,
    trace_smul, map_sum, RCLike.real_smul_eq_coe_mul, RCLike.mul_re, RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero]

end EnsembleAndBorn

/-! ### Section 3: Classical-Quantum Mutual Information and Accessible Information -/

section MutualInfo

variable {ι κ κ' d 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype d] [RCLike 𝕜]

/-- Classical-quantum Shannon mutual information (in nats, using `Real.negMulLog x = -x * log x`)
between the preparation index `j : ι` of `(π, ρ)` and the measurement outcome `k : κ` of `M`. -/
def ensembleMutualInfo (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) (M : κ → Matrix d d 𝕜) : ℝ :=
  (∑ j, Real.negMulLog (π j)) + (∑ k, Real.negMulLog (∑ j, π j * bornProb (ρ j) (M k))) -
    ∑ j, ∑ k, Real.negMulLog (π j * bornProb (ρ j) (M k))

theorem ensembleMutualInfo_def (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) (M : κ → Matrix d d 𝕜) :
    ensembleMutualInfo π ρ M = (∑ j, Real.negMulLog (π j)) +
      (∑ k, Real.negMulLog (∑ j, π j * bornProb (ρ j) (M k))) -
      ∑ j, ∑ k, Real.negMulLog (π j * bornProb (ρ j) (M k)) := by rfl

/-- Classical-quantum Shannon mutual information in bits (base-2 logarithm). -/
def ensembleMutualInfoLog2 (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) (M : κ → Matrix d d 𝕜) : ℝ :=
  ensembleMutualInfo π ρ M / Real.log 2

theorem ensembleMutualInfoLog2_def (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) (M : κ → Matrix d d 𝕜) :
    ensembleMutualInfoLog2 π ρ M = ensembleMutualInfo π ρ M / Real.log 2 := by rfl

variable [Fintype κ'] in
/-- Outcome-reindexing invariance of `ensembleMutualInfo` along `e : κ' ≃ κ`. -/
theorem ensembleMutualInfo_reindex (e : κ' ≃ κ) (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜)
    (M : κ → Matrix d d 𝕜) :
    ensembleMutualInfo π ρ (fun k' ↦ M (e k')) = ensembleMutualInfo π ρ M := by
  simp only [ensembleMutualInfo_def]
  have h1 : (∑ k' : κ', Real.negMulLog (∑ j, π j * bornProb (ρ j) (M (e k')))) =
      ∑ k : κ, Real.negMulLog (∑ j, π j * bornProb (ρ j) (M k)) :=
    Equiv.sum_comp e fun k ↦ Real.negMulLog (∑ j, π j * bornProb (ρ j) (M k))
  have h2 : (∑ j : ι, ∑ k' : κ', Real.negMulLog (π j * bornProb (ρ j) (M (e k')))) =
      ∑ j : ι, ∑ k : κ, Real.negMulLog (π j * bornProb (ρ j) (M k)) :=
    Finset.sum_congr rfl fun j _ ↦
      Equiv.sum_comp e fun k ↦ Real.negMulLog (π j * bornProb (ρ j) (M k))
  rw [h1, h2]

variable [Fintype κ'] in
/-- Outcome-reindexing invariance of `ensembleMutualInfoLog2` along `e : κ' ≃ κ`. -/
theorem ensembleMutualInfoLog2_reindex (e : κ' ≃ κ) (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜)
    (M : κ → Matrix d d 𝕜) :
    ensembleMutualInfoLog2 π ρ (fun k' ↦ M (e k')) = ensembleMutualInfoLog2 π ρ M := by
  rw [ensembleMutualInfoLog2_def, ensembleMutualInfoLog2_def, ensembleMutualInfo_reindex]

private lemma mul_div_cancel_of_nonneg_sum {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (j : ι) :
    (∑ i, a i) * (a j / ∑ i, a i) = a j := by
  by_cases hsum : ∑ i, a i = 0
  · have haj : a j = 0 := le_antisymm
      ((Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ j)).trans_eq hsum) (ha j)
    simp [hsum, haj]
  · exact mul_div_cancel₀ (a j) hsum

private lemma negMulLog_sum_sub_sum_negMulLog {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) :
    Real.negMulLog (∑ j, a j) - ∑ j, Real.negMulLog (a j) =
      -((∑ i, a i) * ∑ j, Real.negMulLog (a j / ∑ i, a i)) := by
  set q : ℝ := ∑ i, a i
  by_cases hq : q = 0
  · have ha0 : ∀ j, a j = 0 := fun j ↦ le_antisymm
      ((Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ j)).trans_eq hq) (ha j)
    simp [hq, ha0]
  · have hterm : ∀ j, Real.negMulLog (a j) =
        (a j / q) * Real.negMulLog q + q * Real.negMulLog (a j / q) := fun j ↦ by
      conv_lhs => rw [← mul_div_cancel₀ (a j) hq]
      exact Real.negMulLog_mul q (a j / q)
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      show (∑ j, a j) = q from rfl, div_self hq, one_mul, ← Finset.mul_sum]
    ring

private lemma sum_negMulLog_le_log_card {π : ι → ℝ} (hπ₀ : ∀ j, 0 ≤ π j) (hπ₁ : ∑ j, π j = 1) :
    ∑ j, Real.negMulLog (π j) ≤ Real.log (Fintype.card ι) := by
  have hne : Nonempty ι := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hπ₁
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nonneg : ∀ _ ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _ ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum
    (fun j _ ↦ Set.mem_Ici.mpr (hπ₀ j))
  simp only [smul_eq_mul, ← Finset.mul_sum, hπ₁, mul_one] at hjensen
  calc
    (∑ j, Real.negMulLog (π j)) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, Real.negMulLog (π j)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
    _ ≤ (Fintype.card ι : ℝ) * Real.negMulLog ((Fintype.card ι : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hjensen hcard_pos.le
    _ = Real.log (Fintype.card ι) := by
      rw [Real.negMulLog, Real.log_inv]; field_simp [hcard_pos.ne']

variable [DecidableEq d]

/-- Conditional-entropy decomposition of `ensembleMutualInfo`:
`I(X; Y) = H(π) - ∑_k q_k H(P_{·|k})` where `q_k = ∑_j π_j Tr(ρ_j M_k)` (with `q_k = 0` terms
vanishing automatically by `0 * _ = 0`). -/
theorem ensembleMutualInfo_eq_prior_sub_cond {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ensembleMutualInfo π ρ M = (∑ j, Real.negMulLog (π j)) -
      ∑ k, (∑ i, π i * bornProb (ρ i) (M k)) *
        ∑ j, Real.negMulLog (π j * bornProb (ρ j) (M k) / ∑ i, π i * bornProb (ρ i) (M k)) := by
  rw [ensembleMutualInfo_def, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k ↦ Real.negMulLog (π j * bornProb (ρ j) (M k))), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  have hk : ∀ k : κ, Real.negMulLog (∑ j, π j * bornProb (ρ j) (M k)) -
        ∑ j, Real.negMulLog (π j * bornProb (ρ j) (M k)) =
      -((∑ i, π i * bornProb (ρ i) (M k)) * ∑ j,
        Real.negMulLog (π j * bornProb (ρ j) (M k) / ∑ i, π i * bornProb (ρ i) (M k))) := fun k ↦
    negMulLog_sum_sub_sum_negMulLog fun j ↦ mul_nonneg (hens.prob_nonneg j)
      (bornProb_nonneg (hens.isDensityMatrix j).posSemidef (hM.posSemidef k))
  simp_rw [hk, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Conditional-entropy decomposition of `ensembleMutualInfo` with explicit `q_k = 0` guard. -/
theorem ensembleMutualInfo_eq_prior_sub_cond_ite {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ensembleMutualInfo π ρ M = (∑ j, Real.negMulLog (π j)) -
      ∑ k, if (∑ i, π i * bornProb (ρ i) (M k)) = 0 then 0
        else (∑ i, π i * bornProb (ρ i) (M k)) * ∑ j,
          Real.negMulLog (π j * bornProb (ρ j) (M k) / ∑ i, π i * bornProb (ρ i) (M k)) := by
  rw [ensembleMutualInfo_eq_prior_sub_cond hens hM]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hq; · rw [hq, zero_mul]
  · rfl

/-- Nonnegativity of classical-quantum Shannon mutual information `0 ≤ ensembleMutualInfo π ρ M`,
proved via Jensen's inequality for `Real.concaveOn_negMulLog`. -/
theorem ensembleMutualInfo_nonneg {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    0 ≤ ensembleMutualInfo π ρ M := by
  rw [ensembleMutualInfo_eq_prior_sub_cond hens hM, sub_nonneg]
  set P : ι → κ → ℝ := fun j k ↦ π j * bornProb (ρ j) (M k)
  set q : κ → ℝ := fun k ↦ ∑ i, P i k
  have hP_nonneg : ∀ j k, 0 ≤ P j k := fun j k ↦ mul_nonneg (hens.prob_nonneg j)
    (bornProb_nonneg (hens.isDensityMatrix j).posSemidef (hM.posSemidef k))
  have hq_nonneg : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ q k := fun k _ ↦
    Finset.sum_nonneg fun i _ ↦ hP_nonneg i k
  have hP_sum : ∀ j, ∑ k, P j k = π j := fun j ↦ by
    simp only [P, ← Finset.mul_sum, sum_bornProb_eq_one (hens.isDensityMatrix j) hM, mul_one]
  have hq_sum : ∑ k ∈ (Finset.univ : Finset κ), q k = 1 := by
    simp only [q]; rw [Finset.sum_comm]; simp_rw [hP_sum]; exact hens.sum_prob_eq_one
  calc
    (∑ k, q k * ∑ j, Real.negMulLog (P j k / q k)) =
        ∑ j, ∑ k, q k * Real.negMulLog (P j k / q k) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ j, Real.negMulLog (π j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hjensen := Real.concaveOn_negMulLog.le_map_sum hq_nonneg hq_sum
        (fun k _ ↦ Set.mem_Ici.mpr (div_nonneg (hP_nonneg j k) (hq_nonneg k (Finset.mem_univ k))))
      simp only [smul_eq_mul] at hjensen
      refine hjensen.trans_eq ?_; congr 1
      have hcancel : ∀ k : κ, q k * (P j k / q k) = P j k := fun k ↦
        mul_div_cancel_of_nonneg_sum (fun i ↦ hP_nonneg i k) j
      simp_rw [hcancel, hP_sum j]

/-- Nonnegativity of base-2 classical-quantum mutual information. -/
theorem ensembleMutualInfoLog2_nonneg {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    0 ≤ ensembleMutualInfoLog2 π ρ M :=
  div_nonneg (ensembleMutualInfo_nonneg hens hM) (Real.log_nonneg (by norm_num))

/-- Classical-quantum mutual information is bounded above by the prior Shannon entropy `H(π)`. -/
theorem ensembleMutualInfo_le_prior_entropy {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ensembleMutualInfo π ρ M ≤ ∑ j, Real.negMulLog (π j) := by
  rw [ensembleMutualInfo_eq_prior_sub_cond hens hM, sub_le_self_iff]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  set qk : ℝ := ∑ i, π i * bornProb (ρ i) (M k)
  have hP : ∀ j, 0 ≤ π j * bornProb (ρ j) (M k) := fun j ↦ mul_nonneg (hens.prob_nonneg j)
    (bornProb_nonneg (hens.isDensityMatrix j).posSemidef (hM.posSemidef k))
  by_cases hqk : qk = 0; · simp [hqk]
  · have hqk_pos : 0 < qk := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hP i) (Ne.symm hqk)
    refine mul_nonneg hqk_pos.le (Finset.sum_nonneg fun j _ ↦ ?_)
    exact Real.negMulLog_nonneg (div_nonneg (hP j) hqk_pos.le)
      ((div_le_one hqk_pos).mpr (Finset.single_le_sum (fun i _ ↦ hP i) (Finset.mem_univ j)))

/-- Classical-quantum mutual information (in nats) is bounded above by `log (Fintype.card ι)`. -/
theorem ensembleMutualInfo_le_log_card {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ensembleMutualInfo π ρ M ≤ Real.log (Fintype.card ι) :=
  (ensembleMutualInfo_le_prior_entropy hens hM).trans
    (sum_negMulLog_le_log_card hens.prob_nonneg hens.sum_prob_eq_one)

/-- Base-2 classical-quantum mutual information is bounded above by `log₂ (Fintype.card ι)`. -/
theorem ensembleMutualInfoLog2_le_logb_card {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ensembleMutualInfoLog2 π ρ M ≤ Real.logb 2 (Fintype.card ι) := by
  rw [ensembleMutualInfoLog2_def, Real.logb]
  exact div_le_div_of_nonneg_right (ensembleMutualInfo_le_log_card hens hM)
    (Real.log_nonneg (by norm_num))

end MutualInfo

section AccessibleInfo
variable {ι κ d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The trivial single-outcome POVM `fun _ : Fin 1 ↦ 1` yields zero mutual information. -/
theorem ensembleMutualInfo_unique_one {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) :
    ensembleMutualInfo π ρ (fun _ : Fin 1 ↦ (1 : Matrix d d 𝕜)) = 0 := by
  have htr : ∀ j, RCLike.re (ρ j).trace = 1 := fun j ↦ (hens.isDensityMatrix j).re_trace
  simp [ensembleMutualInfo_def, htr, hens.sum_prob_eq_one]

/-- The trivial single-outcome POVM `fun _ : Fin 1 ↦ 1` yields zero base-2 mutual information. -/
theorem ensembleMutualInfoLog2_unique_one {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) :
    ensembleMutualInfoLog2 π ρ (fun _ : Fin 1 ↦ (1 : Matrix d d 𝕜)) = 0 := by
  rw [ensembleMutualInfoLog2_def, ensembleMutualInfo_unique_one hens, zero_div]

/-- The set of natural-log mutual information values `{I(X; Y_M)}` attainable over all finite
outcome cardinalities `n : ℕ` and POVMs `M : Fin n → Matrix d d 𝕜`. -/
def accessibleInfoSet (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) : Set ℝ :=
  {v : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix d d 𝕜), IsFinitePOVM M ∧ v = ensembleMutualInfo π ρ M}

theorem accessibleInfoSet_def (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) :
    accessibleInfoSet π ρ = {v : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix d d 𝕜),
      IsFinitePOVM M ∧ v = ensembleMutualInfo π ρ M} := by rfl

@[simp, grind =] theorem mem_accessibleInfoSet_iff {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜} {v : ℝ} :
    v ∈ accessibleInfoSet π ρ ↔
      ∃ (n : ℕ) (M : Fin n → Matrix d d 𝕜), IsFinitePOVM M ∧ v = ensembleMutualInfo π ρ M := by rfl

/-- The *accessible information* (in nats) of `(π, ρ)`, defined as the supremum of
`ensembleMutualInfo π ρ M` over all `n : ℕ` and POVMs `M : Fin n → Matrix d d 𝕜`. -/
def accessibleInfo (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) : ℝ := sSup (accessibleInfoSet π ρ)

theorem accessibleInfo_def (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) :
    accessibleInfo π ρ = sSup {v : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix d d 𝕜),
      IsFinitePOVM M ∧ v = ensembleMutualInfo π ρ M} := by rfl

/-- The *accessible information* in bits (base-2 logarithm) of `(π, ρ)`. -/
def accessibleInfoLog2 (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) : ℝ := accessibleInfo π ρ / Real.log 2

theorem accessibleInfoLog2_def (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) :
    accessibleInfoLog2 π ρ = accessibleInfo π ρ / Real.log 2 := by rfl

/-- `accessibleInfoSet π ρ` is nonempty, witnessed by `n = 1` and `M = fun _ ↦ 1`. -/
theorem accessibleInfoSet_nonempty (π : ι → ℝ) (ρ : ι → Matrix d d 𝕜) :
    (accessibleInfoSet π ρ).Nonempty :=
  ⟨ensembleMutualInfo π ρ (fun _ : Fin 1 ↦ (1 : Matrix d d 𝕜)), 1, fun _ ↦ 1,
    isFinitePOVM_unique_one, rfl⟩

/-- For a quantum ensemble `(π, ρ)`, `accessibleInfoSet π ρ` is bounded above by `H(π)`. -/
theorem IsQuantumEnsemble.accessibleInfoSet_bddAbove {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) : BddAbove (accessibleInfoSet π ρ) := by
  refine ⟨∑ j, Real.negMulLog (π j), ?_⟩
  rintro v ⟨n, M, hM, rfl⟩; exact ensembleMutualInfo_le_prior_entropy hens hM

variable [Fintype κ] in
/-- Every POVM `M : κ → Matrix d d 𝕜` indexed by an arbitrary `[Fintype κ]` (in any universe) has
`ensembleMutualInfo π ρ M ≤ accessibleInfo π ρ`. -/
theorem ensembleMutualInfo_le_accessibleInfo {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ensembleMutualInfo π ρ M ≤ accessibleInfo π ρ := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  exact le_csSup hens.accessibleInfoSet_bddAbove
    ⟨Fintype.card κ, fun k ↦ M (e k), hM.reindex e, (ensembleMutualInfo_reindex e π ρ M).symm⟩

variable [Fintype κ] in
/-- Base-2 mutual information under any finite POVM `M : κ → Matrix d d 𝕜` is bounded above by
`accessibleInfoLog2 π ρ`. -/
theorem ensembleMutualInfoLog2_le_accessibleInfoLog2 {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ensembleMutualInfoLog2 π ρ M ≤ accessibleInfoLog2 π ρ := by
  rw [ensembleMutualInfoLog2_def, accessibleInfoLog2_def]
  exact div_le_div_of_nonneg_right (ensembleMutualInfo_le_accessibleInfo hens hM)
    (Real.log_nonneg (by norm_num))

/-- Accessible information (in nats) of a quantum state ensemble is nonnegative. -/
theorem accessibleInfo_nonneg {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜} (hens : IsQuantumEnsemble π ρ) :
    0 ≤ accessibleInfo π ρ := by
  rw [← ensembleMutualInfo_unique_one hens]
  exact ensembleMutualInfo_le_accessibleInfo hens isFinitePOVM_unique_one

/-- Base-2 accessible information of a quantum state ensemble is nonnegative. -/
theorem accessibleInfoLog2_nonneg {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) : 0 ≤ accessibleInfoLog2 π ρ :=
  div_nonneg (accessibleInfo_nonneg hens) (Real.log_nonneg (by norm_num))

/-- Accessible information is bounded above by `B` iff every `Fin n`-indexed POVM has mutual
information at most `B`. -/
theorem accessibleInfo_le_iff {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {B : ℝ} :
    accessibleInfo π ρ ≤ B ↔
      ∀ (n : ℕ) (M : Fin n → Matrix d d 𝕜), IsFinitePOVM M → ensembleMutualInfo π ρ M ≤ B := by
  rw [accessibleInfo,
    csSup_le_iff hens.accessibleInfoSet_bddAbove (accessibleInfoSet_nonempty π ρ)]
  constructor
  · exact fun h n M hM ↦ h (ensembleMutualInfo π ρ M) ⟨n, M, hM, rfl⟩
  · rintro h _ ⟨n, M, hM, rfl⟩; exact h n M hM

/-- Base-2 accessible information is at most `B` iff every `Fin n`-indexed POVM has base-2 mutual
information at most `B`. -/
theorem accessibleInfoLog2_le_iff {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {B : ℝ} :
    accessibleInfoLog2 π ρ ≤ B ↔
      ∀ (n : ℕ) (M : Fin n → Matrix d d 𝕜), IsFinitePOVM M → ensembleMutualInfoLog2 π ρ M ≤ B := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [accessibleInfoLog2_def, div_le_iff₀ hlog2, accessibleInfo_le_iff hens]
  refine forall_congr' fun n ↦ forall_congr' fun M ↦ imp_congr_right fun _ ↦ ?_
  rw [ensembleMutualInfoLog2_def, div_le_iff₀ hlog2]

/-- Accessible information (in nats) is bounded above by the prior Shannon entropy `H(π)`. -/
theorem accessibleInfo_le_prior_entropy {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) : accessibleInfo π ρ ≤ ∑ j, Real.negMulLog (π j) :=
  (accessibleInfo_le_iff hens).mpr fun _ _ hM ↦ ensembleMutualInfo_le_prior_entropy hens hM

/-- Accessible information (in nats) is bounded above by `log (Fintype.card ι)`. -/
theorem accessibleInfo_le_log_card {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) : accessibleInfo π ρ ≤ Real.log (Fintype.card ι) :=
  (accessibleInfo_le_prior_entropy hens).trans
    (sum_negMulLog_le_log_card hens.prob_nonneg hens.sum_prob_eq_one)

/-- Base-2 accessible information is bounded above by `log₂ (Fintype.card ι)`. -/
theorem accessibleInfoLog2_le_logb_card {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) : accessibleInfoLog2 π ρ ≤ Real.logb 2 (Fintype.card ι) := by
  rw [accessibleInfoLog2_def, Real.logb]
  exact div_le_div_of_nonneg_right (accessibleInfo_le_log_card hens)
    (Real.log_nonneg (by norm_num))

variable [Fintype κ] in
/-- Optimality criterion for `accessibleInfo`: if `M₀` attains `B` and every finite POVM has
mutual information at most `B`, then `accessibleInfo π ρ = B`. -/
theorem accessibleInfo_eq_of_isFinitePOVM_of_le {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M₀ : κ → Matrix d d 𝕜} (hM₀ : IsFinitePOVM M₀) {B : ℝ}
    (hatt : ensembleMutualInfo π ρ M₀ = B)
    (hle : ∀ (n : ℕ) (M : Fin n → Matrix d d 𝕜), IsFinitePOVM M → ensembleMutualInfo π ρ M ≤ B) :
    accessibleInfo π ρ = B :=
  le_antisymm ((accessibleInfo_le_iff hens).mpr hle)
    (hatt ▸ ensembleMutualInfo_le_accessibleInfo hens hM₀)

variable [Fintype κ] in
/-- Optimality criterion for `accessibleInfoLog2`: if `M₀` attains `B` and every finite POVM has
base-2 mutual information at most `B`, then `accessibleInfoLog2 π ρ = B`. -/
theorem accessibleInfoLog2_eq_of_isFinitePOVM_of_le {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M₀ : κ → Matrix d d 𝕜} (hM₀ : IsFinitePOVM M₀) {B : ℝ}
    (hatt : ensembleMutualInfoLog2 π ρ M₀ = B)
    (hle : ∀ (n : ℕ) (M : Fin n → Matrix d d 𝕜),
      IsFinitePOVM M → ensembleMutualInfoLog2 π ρ M ≤ B) :
    accessibleInfoLog2 π ρ = B :=
  le_antisymm ((accessibleInfoLog2_le_iff hens).mpr hle)
    (hatt ▸ ensembleMutualInfoLog2_le_accessibleInfoLog2 hens hM₀)

end AccessibleInfo

/-! ### Section 4: Davies' Spectral Rank-One Refinement and Closed-Form Evaluations -/

section DaviesRefinementAndClosedForms

private lemma sum_cond_negMulLog_le_of_sum {d : Type*} [Fintype d] {p q : d → ℝ}
    (hp : ∀ r, 0 ≤ p r) (hpq : ∀ r, p r ≤ q r) :
    ∑ r, q r * Real.negMulLog (p r / q r) ≤
      (∑ r, q r) * Real.negMulLog ((∑ r, p r) / ∑ r, q r) := by
  have hq : ∀ r, 0 ≤ q r := fun r ↦ (hp r).trans (hpq r)
  set Q : ℝ := ∑ r, q r
  by_cases hQ : Q = 0
  · have hq0 : ∀ r, q r = 0 := fun r ↦
      le_antisymm ((Finset.single_le_sum (fun s _ ↦ hq s) (Finset.mem_univ r)).trans_eq hQ) (hq r)
    simp [Q, hQ, hq0]
  · have hQ_pos : 0 < Q := lt_of_le_of_ne (Finset.sum_nonneg fun r _ ↦ hq r) (Ne.symm hQ)
    have hw_nonneg : ∀ r ∈ (Finset.univ : Finset d), 0 ≤ q r / Q :=
      fun r _ ↦ div_nonneg (hq r) hQ_pos.le
    have hw_sum : ∑ r ∈ (Finset.univ : Finset d), q r / Q = 1 := by
      rw [← Finset.sum_div, show (∑ r, q r) = Q from rfl, div_self hQ]
    have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum
      (fun r _ ↦ Set.mem_Ici.mpr (div_nonneg (hp r) (hq r)))
    simp only [smul_eq_mul] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hQ_pos.le
    rw [Finset.mul_sum] at hmul
    have hLHS : (∑ r : d, Q * (q r / Q * Real.negMulLog (p r / q r))) =
        ∑ r : d, q r * Real.negMulLog (p r / q r) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hQ]
    have hRHS : (∑ r : d, q r / Q * (p r / q r)) = (∑ r : d, p r) / Q := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hqr : q r = 0
      · have hpr : p r = 0 := le_antisymm ((hpq r).trans_eq hqr) (hp r); simp [hqr, hpr]
      · rw [div_mul_div_comm, mul_comm (q r), mul_div_mul_right _ _ hqr]
    rwa [hLHS, hRHS] at hmul

section DaviesCore
variable {ι κ d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

variable [Fintype κ] in
/-- **Davies' spectral rank-one refinement theorem** (in nats): every finite POVM
`M : κ → Matrix d d 𝕜` admits a spectral refinement `w : κ × d → EuclideanSpace 𝕜 d` into rank-one
effects `ketBra (w (k, r))` summing back to `M k` on each fiber `k` and having at least as much
classical-quantum mutual information as `M`. -/
theorem exists_rankOne_isFinitePOVM_le_ensembleMutualInfo {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ∃ w : κ × d → EuclideanSpace 𝕜 d,
      IsFinitePOVM (fun p : κ × d ↦ ketBra (w p)) ∧ (∀ k, M k = ∑ r : d, ketBra (w (k, r))) ∧
      ensembleMutualInfo π ρ M ≤ ensembleMutualInfo π ρ (fun p : κ × d ↦ ketBra (w p)) := by
  choose w_fiber hw_fiber using fun k ↦ exists_rankOne_sum_eq_of_posSemidef (hM.posSemidef k)
  let w : κ × d → EuclideanSpace 𝕜 d := fun p ↦ w_fiber p.1 p.2
  have hM' : IsFinitePOVM (fun p : κ × d ↦ ketBra (w p)) := by
    refine ⟨fun p ↦ posSemidef_ketBra (w p), ?_⟩
    rw [Fintype.sum_prod_type]
    have hfib_sum : ∀ k, (∑ r : d, ketBra (w (k, r))) = M k := fun k ↦ (hw_fiber k).symm
    simp_rw [hfib_sum]; exact hM.sum_eq_one
  refine ⟨w, hM', hw_fiber, ?_⟩
  rw [ensembleMutualInfo_eq_prior_sub_cond hens hM,
    ensembleMutualInfo_eq_prior_sub_cond hens hM', sub_le_sub_iff_left, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set p : ι → d → ℝ := fun j r ↦ π j * bornProb (ρ j) (ketBra (w (k, r)))
  set q' : d → ℝ := fun r ↦ ∑ i, p i r
  have hp_nonneg : ∀ j r, 0 ≤ p j r := fun j r ↦ mul_nonneg (hens.prob_nonneg j)
    (bornProb_nonneg (hens.isDensityMatrix j).posSemidef (posSemidef_ketBra (w (k, r))))
  have hP_eq : ∀ j, π j * bornProb (ρ j) (M k) = ∑ r, p j r := fun j ↦ by
    rw [hw_fiber k, bornProb_def, Matrix.mul_sum, trace_sum, map_sum, Finset.mul_sum]; rfl
  have hq_eq : (∑ i, π i * bornProb (ρ i) (M k)) = ∑ r, q' r := by
    simp_rw [hP_eq]; exact Finset.sum_comm
  simp_rw [hq_eq, hP_eq]
  calc
    (∑ r, q' r * ∑ j, Real.negMulLog (p j r / q' r)) =
        ∑ j, ∑ r, q' r * Real.negMulLog (p j r / q' r) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ j, (∑ r, q' r) * Real.negMulLog ((∑ r, p j r) / ∑ r, q' r) :=
      Finset.sum_le_sum fun j _ ↦ sum_cond_negMulLog_le_of_sum (hp_nonneg j) fun r ↦
        Finset.single_le_sum (fun i _ ↦ hp_nonneg i r) (Finset.mem_univ j)
    _ = (∑ r, q' r) * ∑ j, Real.negMulLog ((∑ r, p j r) / ∑ r, q' r) := by rw [Finset.mul_sum]

variable [Fintype κ] in
/-- **Davies' spectral rank-one refinement theorem** (in bits, base-2 logarithm). -/
theorem exists_rankOne_isFinitePOVM_le_ensembleMutualInfoLog2 {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M) :
    ∃ w : κ × d → EuclideanSpace 𝕜 d,
      IsFinitePOVM (fun p : κ × d ↦ ketBra (w p)) ∧ (∀ k, M k = ∑ r : d, ketBra (w (k, r))) ∧
      ensembleMutualInfoLog2 π ρ M ≤
        ensembleMutualInfoLog2 π ρ (fun p : κ × d ↦ ketBra (w p)) := by
  obtain ⟨w, hM', hfib, hle⟩ := exists_rankOne_isFinitePOVM_le_ensembleMutualInfo hens hM
  exact ⟨w, hM', hfib, div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))⟩

/-- Reduction of upper bounds on `accessibleInfo` to finite rank-one resolutions of the identity
`∑ l : Fin n, ketBra (w l) = 1`. -/
theorem accessibleInfo_le_of_rankOne_bound {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {B : ℝ}
    (hB : ∀ (n : ℕ) (w : Fin n → EuclideanSpace 𝕜 d),
      (∑ l, ketBra (w l) = 1) → ensembleMutualInfo π ρ (fun l ↦ ketBra (w l)) ≤ B) :
    accessibleInfo π ρ ≤ B := by
  rw [accessibleInfo_le_iff hens]; intro m M hM
  obtain ⟨w₀, hM', _, hle⟩ := exists_rankOne_isFinitePOVM_le_ensembleMutualInfo hens hM
  let e : Fin (Fintype.card (Fin m × d)) ≃ Fin m × d := (Fintype.equivFin (Fin m × d)).symm
  have hsum : ∑ l : Fin (Fintype.card (Fin m × d)), ketBra (w₀ (e l)) = 1 := by
    rw [Equiv.sum_comp e fun p ↦ ketBra (w₀ p), hM'.sum_eq_one]
  calc
    ensembleMutualInfo π ρ M ≤ ensembleMutualInfo π ρ (fun p ↦ ketBra (w₀ p)) := hle
    _ = ensembleMutualInfo π ρ (fun l ↦ ketBra (w₀ (e l))) :=
      (ensembleMutualInfo_reindex e π ρ (fun p ↦ ketBra (w₀ p))).symm
    _ ≤ B := hB (Fintype.card (Fin m × d)) (fun l ↦ w₀ (e l)) hsum

/-- Reduction of upper bounds on `accessibleInfoLog2` to finite rank-one decompositions of the
identity `∑ l : Fin n, ketBra (w l) = 1`. -/
theorem accessibleInfoLog2_le_of_rankOne_bound {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {B : ℝ}
    (hB : ∀ (n : ℕ) (w : Fin n → EuclideanSpace 𝕜 d),
      (∑ l, ketBra (w l) = 1) → ensembleMutualInfoLog2 π ρ (fun l ↦ ketBra (w l)) ≤ B) :
    accessibleInfoLog2 π ρ ≤ B := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [accessibleInfoLog2_def, div_le_iff₀ hlog2]
  refine accessibleInfo_le_of_rankOne_bound hens fun n w hw ↦ ?_
  have h := hB n w hw; rwa [ensembleMutualInfoLog2_def, div_le_iff₀ hlog2] at h

variable [Fintype κ] in
/-- When all states in a quantum ensemble are identical (`∀ j, ρ j = σ`), the mutual information
with any POVM vanishes. -/
theorem ensembleMutualInfo_const_eq_zero {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) {M : κ → Matrix d d 𝕜} (hM : IsFinitePOVM M)
    (hconst : ∃ σ, ∀ j, ρ j = σ) : ensembleMutualInfo π ρ M = 0 := by
  obtain ⟨σ, hσ⟩ := hconst; obtain ⟨j₀⟩ := hens.nonempty_index
  have hσ_dens : σ.IsDensityMatrix := hσ j₀ ▸ hens.isDensityMatrix j₀
  have hsum_bp : ∑ k, bornProb σ (M k) = 1 := sum_bornProb_eq_one hσ_dens hM
  simp_rw [ensembleMutualInfo_def, hσ]
  have hq : ∀ k, (∑ j, π j * bornProb σ (M k)) = bornProb σ (M k) := fun k ↦ by
    rw [← Finset.sum_mul, hens.sum_prob_eq_one, one_mul]
  have hjoint : (∑ j, ∑ k, Real.negMulLog (π j * bornProb σ (M k))) =
      (∑ j, Real.negMulLog (π j)) + ∑ k, Real.negMulLog (bornProb σ (M k)) := by
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hsum_bp, one_mul]
    rw [← Finset.sum_mul, hens.sum_prob_eq_one, one_mul]
  simp_rw [hq, hjoint, sub_self]

/-- When all states in a quantum ensemble are identical, `accessibleInfo` equals `0`. -/
theorem accessibleInfo_const_eq_zero {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) (hconst : ∃ σ, ∀ j, ρ j = σ) : accessibleInfo π ρ = 0 :=
  accessibleInfo_eq_of_isFinitePOVM_of_le hens isFinitePOVM_unique_one
    (ensembleMutualInfo_unique_one hens)
    fun _ _ hM ↦ (ensembleMutualInfo_const_eq_zero hens hM hconst).le

/-- When all states in a quantum ensemble are identical, `accessibleInfoLog2` equals `0`. -/
theorem accessibleInfoLog2_const_eq_zero {π : ι → ℝ} {ρ : ι → Matrix d d 𝕜}
    (hens : IsQuantumEnsemble π ρ) (hconst : ∃ σ, ∀ j, ρ j = σ) : accessibleInfoLog2 π ρ = 0 := by
  rw [accessibleInfoLog2_def, accessibleInfo_const_eq_zero hens hconst, zero_div]

end DaviesCore

section OrthonormalClosedForm
variable {d 𝕜 : Type*} [Fintype d] [Nonempty d] [RCLike 𝕜]

/-- Measuring a uniform orthonormal pure-state ensemble `(fun _ ↦ |d|⁻¹, fun j ↦ ketBra (b j))` in
its matching projective POVM `fun k ↦ ketBra (b k)` achieves `log (Fintype.card d)` nats. -/
theorem ensembleMutualInfo_orthonormalBasis (b : OrthonormalBasis d 𝕜 (EuclideanSpace 𝕜 d)) :
    ensembleMutualInfo (fun _ : d ↦ (Fintype.card d : ℝ)⁻¹) (fun j ↦ ketBra (b j))
      (fun k ↦ ketBra (b k)) = Real.log (Fintype.card d) := by
  classical
  have hbp : ∀ j k : d, bornProb (ketBra (b j)) (ketBra (b k)) = if j = k then 1 else 0 :=
    fun j k ↦ by
      rw [bornProb_ketBra_ketBra, orthonormal_iff_ite.mp b.orthonormal j k]; split_ifs <;> simp
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [ensembleMutualInfo_def, hbp, mul_ite, mul_one, mul_zero]
  have hmarg : ∀ k : d,
      (∑ j : d, if j = k then (Fintype.card d : ℝ)⁻¹ else 0) = (Fintype.card d : ℝ)⁻¹ :=
    fun _ ↦ by simp
  have hdiag : ∀ j : d,
      (∑ k : d, Real.negMulLog (if j = k then (Fintype.card d : ℝ)⁻¹ else 0)) =
        Real.negMulLog ((Fintype.card d : ℝ)⁻¹) := fun j ↦ by
    have hite : ∀ k : d, Real.negMulLog (if j = k then (Fintype.card d : ℝ)⁻¹ else 0) =
        if k = j then Real.negMulLog ((Fintype.card d : ℝ)⁻¹) else 0 := fun k ↦ by
      by_cases hjk : j = k; · simp [hjk]
      · simp [hjk, Ne.symm hjk]
    simp_rw [hite]; simp
  simp_rw [hmarg, hdiag, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.negMulLog, Real.log_inv]
  field_simp [hcard]

/-- Base-2 mutual information of a uniform orthonormal pure-state ensemble under its matching
projective POVM equals `log₂ (Fintype.card d)`. -/
theorem ensembleMutualInfoLog2_orthonormalBasis (b : OrthonormalBasis d 𝕜 (EuclideanSpace 𝕜 d)) :
    ensembleMutualInfoLog2 (fun _ : d ↦ (Fintype.card d : ℝ)⁻¹) (fun j ↦ ketBra (b j))
      (fun k ↦ ketBra (b k)) = Real.logb 2 (Fintype.card d) := by
  rw [ensembleMutualInfoLog2_def, ensembleMutualInfo_orthonormalBasis b, Real.logb]

variable [DecidableEq d]

/-- Accessible information (in nats) of a uniform orthonormal pure-state ensemble equals
`log (Fintype.card d)`. -/
theorem accessibleInfo_orthonormalBasis (b : OrthonormalBasis d 𝕜 (EuclideanSpace 𝕜 d)) :
    accessibleInfo (fun _ : d ↦ (Fintype.card d : ℝ)⁻¹) (fun j ↦ ketBra (b j)) =
      Real.log (Fintype.card d) := by
  have hens : IsQuantumEnsemble (fun _ : d ↦ (Fintype.card d : ℝ)⁻¹) (fun j ↦ ketBra (b j)) :=
    isQuantumEnsemble_uniform_pure fun j ↦ b.orthonormal.1 j
  exact accessibleInfo_eq_of_isFinitePOVM_of_le hens (isFinitePOVM_orthonormalBasis b)
    (ensembleMutualInfo_orthonormalBasis b) fun _ _ hM ↦ ensembleMutualInfo_le_log_card hens hM

/-- Base-2 accessible information of a uniform orthonormal pure-state ensemble equals
`log₂ (Fintype.card d)`. -/
theorem accessibleInfoLog2_orthonormalBasis (b : OrthonormalBasis d 𝕜 (EuclideanSpace 𝕜 d)) :
    accessibleInfoLog2 (fun _ : d ↦ (Fintype.card d : ℝ)⁻¹) (fun j ↦ ketBra (b j)) =
      Real.logb 2 (Fintype.card d) := by
  rw [accessibleInfoLog2_def, accessibleInfo_orthonormalBasis b, Real.logb]

end OrthonormalClosedForm

end DaviesRefinementAndClosedForms

/-! ### Section 5: Concrete Qubit Witnesses -/

section Witnesses

/-- Concrete qubit witness (`d = Fin 2`, `𝕜 = ℂ`): a uniform orthogonal pure-state ensemble with
distinct states attaining `accessibleInfoLog2 = 1` bit. -/
theorem exists_qubit_orthogonal_accessibleInfoLog2_eq_one :
    ∃ (π : Fin 2 → ℝ) (ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsQuantumEnsemble π ρ ∧ ρ 0 ≠ ρ 1 ∧ accessibleInfoLog2 π ρ = 1 := by
  let b : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  refine ⟨fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹, fun j ↦ ketBra (b j),
    isQuantumEnsemble_uniform_pure fun j ↦ b.orthonormal.1 j, ?_, ?_⟩
  · intro h01
    have h01' : ketBra (b 0) = ketBra (b 1) := h01
    have hbp : bornProb (ketBra (b 0)) (ketBra (b 0)) =
        bornProb (ketBra (b 1)) (ketBra (b 0)) := by rw [h01']
    rw [bornProb_ketBra_ketBra, bornProb_ketBra_ketBra, orthonormal_iff_ite.mp b.orthonormal 0 0,
      orthonormal_iff_ite.mp b.orthonormal 1 0] at hbp
    norm_num at hbp
  · rw [accessibleInfoLog2_orthonormalBasis b]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard, Real.logb_self_eq_one (by norm_num)]

/-- Concrete qubit witness (`d = Fin 2`, `𝕜 = ℂ`): a uniform pure-state ensemble with identical
states having `accessibleInfoLog2 = 0` bits. -/
theorem exists_qubit_const_accessibleInfoLog2_eq_zero :
    ∃ (π : Fin 2 → ℝ) (ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsQuantumEnsemble π ρ ∧ ρ 0 = ρ 1 ∧ accessibleInfoLog2 π ρ = 0 := by
  let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have hψ₀ : ‖ψ₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  refine ⟨fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹, fun _ ↦ ketBra ψ₀,
    isQuantumEnsemble_uniform_pure fun _ ↦ hψ₀, rfl, ?_⟩
  exact accessibleInfoLog2_const_eq_zero (isQuantumEnsemble_uniform_pure fun _ ↦ hψ₀)
    ⟨ketBra ψ₀, fun _ ↦ rfl⟩

end Witnesses

end Matrix
