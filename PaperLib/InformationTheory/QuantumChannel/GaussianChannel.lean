module

public import PaperLib.InformationTheory.QuantumChannel.GaussianState

/-!
# Bosonic Continuous-Variable Gaussian Quantum Channels and Superchannels

This module formalizes finite-mode continuous-variable bosonic Gaussian quantum channels and
Gaussian superchannels via their phase-space linear transformations, additive noise matrices, and
displacements, following Caruso, Eisert, Giovannetti, and Holevo (2008), *New J. Phys.* 10,
083030, Serafini (2017), *Quantum Continuous Variables*, CRC Press, and Xu (2021), *Phys. Lett. A*
387, 127028.

## Main declarations

* `QuantumInformation.GaussianChannel`: bosonic Gaussian channels $\phi(K, M, \mathbf{d})$ on mode
  index type `μ` with symmetric noise matrix $M$ satisfying complete positivity
  $M + i\Omega_\mu - i K \Omega_\mu K^{\mathrm{T}} \ge 0$.
* `QuantumInformation.GaussianChannel.apply`, `QuantumInformation.GaussianChannel.charFun_apply`,
  `QuantumInformation.GaussianChannel.ext_apply`: action on `GaussianState μ`, characteristic
  function transformation law, and faithful action extensionality across Gaussian states.
* `QuantumInformation.GaussianChannel.id`, `QuantumInformation.GaussianChannel.comp`,
  `QuantumInformation.GaussianChannel.const`, `QuantumInformation.GaussianChannel.attenuator`,
  `QuantumInformation.GaussianChannel.pureLossy`, `QuantumInformation.GaussianChannel.prod`,
  `QuantumInformation.GaussianChannel.tensorId`: identity, composition, replacer/constant,
  single-mode thermal attenuator and pure lossy, tensor product, and partial tensor-with-identity
  Gaussian channels.
* `QuantumInformation.GaussianSuperchannel`, `QuantumInformation.GaussianSuperchannel.apply`,
  `QuantumInformation.GaussianSuperchannel.apply_eq_comp`: bosonic Gaussian superchannels
  $\Phi(A, E, Y, \boldsymbol{\nu})$, symplectic orthogonality of $E$, pre-processing and
  post-processing Gaussian channels, and Xu's channel-composition factorization theorem.

## References

* Ruifen Ma, Yanjing Sun, Xiaofei Qi, *Several kinds of Gaussian quantum channels related to
  Einstein-Podolsky-Rosen steering*, arXiv:2511.05003 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuantumInformation

section PrivateHelpers

private lemma isSymm_conj {ι κ : Type*} [Fintype κ]
    (K : Matrix ι κ ℝ) {M : Matrix κ κ ℝ} (hM : M.IsSymm) :
    (K * M * Kᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, hM.eq, Matrix.mul_assoc]

private lemma transpose_conj_sympForm {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    (K : Matrix (μ × Fin 2) (ν × Fin 2) ℝ) :
    (K * sympForm ν * Kᵀ)ᵀ = -(K * sympForm ν * Kᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    sympForm_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma skew_sympForm_sub_conj {μ : Type*} [Fintype μ] [DecidableEq μ]
    (K : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    (sympForm μ - K * sympForm μ * Kᵀ)ᵀ = -(sympForm μ - K * sympForm μ * Kᵀ) := by
  rw [Matrix.transpose_sub, sympForm_transpose, transpose_conj_sympForm]
  abel

private lemma mulVec_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadForm_add_ofReal {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ (A + B).map Complex.ofReal *ᵥ w =
      star w ⬝ᵥ A.map Complex.ofReal *ᵥ w + star w ⬝ᵥ B.map Complex.ofReal *ᵥ w := by
  have h : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
    ext i j
    simp
  rw [h, Matrix.add_mulVec, dotProduct_add]

private lemma quadForm_smul_ofReal {ι : Type*} [Fintype ι]
    (c : ℝ) (A : Matrix ι ι ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ (c • A).map Complex.ofReal *ᵥ w =
      (c : ℂ) * (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w) := by
  have h : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
    ext i j
    simp
  rw [h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma submatrix_equiv_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M N : Matrix κ κ ℝ) (e : ι ≃ κ) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun k ↦ M (e i) k * N k (e j)

private lemma sympForm_sum_eq {μ ν : Type*} [DecidableEq μ] [DecidableEq ν] :
    sympForm (μ ⊕ ν) =
      (Matrix.fromBlocks (sympForm μ) 0 0 (sympForm ν)).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp

private lemma submatrix_fromBlocks_mulVec {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (B : Matrix (ν × Fin 2) (ν × Fin 2) ℝ)
    (vA : μ × Fin 2 → ℝ) (vB : ν × Fin 2 → ℝ) :
    (Matrix.fromBlocks A 0 0 B).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) *ᵥ
      (Sum.elim vA vB ∘ bipartitePhaseEquiv μ ν) =
      Sum.elim (A *ᵥ vA) (B *ᵥ vB) ∘ bipartitePhaseEquiv μ ν := by
  ext ⟨i | j, a⟩
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]

private lemma posSemidef_fromBlocks_submatrix {μ ν : Type*} [Finite μ] [Finite ν]
    {MA DA : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    {MB DB : Matrix (ν × Fin 2) (ν × Fin 2) ℝ}
    (hMA : MA.IsSymm) (hDA : DAᵀ = -DA)
    (hMB : MB.IsSymm) (hDB : DBᵀ = -DB)
    (hA : (MA.map Complex.ofReal + Complex.I • DA.map Complex.ofReal).PosSemidef)
    (hB : (MB.map Complex.ofReal + Complex.I • DB.map Complex.ofReal).PosSemidef) :
    (((Matrix.fromBlocks MA 0 0 MB).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)).map Complex.ofReal +
      Complex.I • ((Matrix.fromBlocks DA 0 0 DB).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)).map Complex.ofReal).PosSemidef := by
  classical
  cases nonempty_fintype μ
  cases nonempty_fintype ν
  have hleA := (posSemidef_ofReal_add_I_smul_iff hMA hDA).mp hA
  have hleB := (posSemidef_ofReal_add_I_smul_iff hMB hDB).mp hB
  have hSymm : ((Matrix.fromBlocks MA 0 0 MB).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
      hMA.eq, hMB.eq, Matrix.transpose_zero]
  have hSkew : ((Matrix.fromBlocks DA 0 0 DB).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν))ᵀ =
      -((Matrix.fromBlocks DA 0 0 DB).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)) := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩
    · simpa using congrArg (fun X ↦ X (i, a) (j, b)) hDA
    · simp
    · simp
    · simpa using congrArg (fun X ↦ X (i, a) (j, b)) hDB
  rw [posSemidef_ofReal_add_I_smul_iff hSymm hSkew]
  intro w
  let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
  let wB : ν × Fin 2 → ℂ := fun q ↦ w (Sum.inr q.1, q.2)
  have hre : (star w ⬝ᵥ ((Matrix.fromBlocks MA 0 0 MB).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)).map Complex.ofReal *ᵥ w).re =
      (star wA ⬝ᵥ MA.map Complex.ofReal *ᵥ wA).re +
        (star wB ⬝ᵥ MB.map Complex.ofReal *ᵥ wB).re := by
    rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
    simp [wA, wB, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Finset.sum_add_distrib]
    ring
  have him : star w ⬝ᵥ ((Matrix.fromBlocks DA 0 0 DB).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)).map Complex.ofReal *ᵥ w =
      star wA ⬝ᵥ DA.map Complex.ofReal *ᵥ wA +
        star wB ⬝ᵥ DB.map Complex.ofReal *ᵥ wB := by
    rw [dotProduct_mulVec_skew_complex hSkew, dotProduct_mulVec_skew_complex hDA,
      dotProduct_mulVec_skew_complex hDB]
    have hs : (fun i ↦ (w i).re) ⬝ᵥ ((Matrix.fromBlocks DA 0 0 DB).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)) *ᵥ (fun i ↦ (w i).im) =
        (fun i ↦ (wA i).re) ⬝ᵥ DA *ᵥ (fun i ↦ (wA i).im) +
          (fun i ↦ (wB i).re) ⬝ᵥ DB *ᵥ (fun i ↦ (wB i).im) := by
      simp [wA, wB, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Finset.sum_add_distrib]
      ring
    rw [hs]
    push_cast
    ring
  rw [hre, him]
  exact (norm_add_le _ _).trans (add_le_add (hleA wA) (hleB wB))

end PrivateHelpers

section GaussianChannels

/-- Multi-mode continuous-variable bosonic Gaussian quantum channel $\phi(K, M, \mathbf{d})$ on
mode index type `μ`, sending covariance matrices by $\Gamma \mapsto K \Gamma K^{\mathrm{T}} + M$
and mean vectors by $\mathbf{m} \mapsto K\mathbf{m} + \mathbf{d}$, where $M$ is symmetric and
satisfies the complete positivity inequality $M + i\Omega_\mu - i K \Omega_\mu K^{\mathrm{T}} \ge
0$. -/
@[ext]
structure GaussianChannel (μ : Type*) [Fintype μ] [DecidableEq μ] where
  /-- Phase-space linear transformation matrix $K$. -/
  lin : Matrix (μ × Fin 2) (μ × Fin 2) ℝ
  /-- Additive Gaussian noise matrix $M$. -/
  noise : Matrix (μ × Fin 2) (μ × Fin 2) ℝ
  /-- Phase-space displacement vector $\mathbf{d}$. -/
  disp : μ × Fin 2 → ℝ
  /-- Symmetry $M = M^{\mathrm{T}}$. -/
  isSymm : noise.IsSymm
  /-- Complete positivity condition $M + i\Omega_\mu - i K \Omega_\mu K^{\mathrm{T}} \ge 0$. -/
  completePos :
    (noise.map Complex.ofReal +
      Complex.I • (sympForm μ - lin * sympForm μ * linᵀ).map Complex.ofReal).PosSemidef

/-- The additive noise matrix $M$ of any bosonic Gaussian channel is positive semidefinite. -/
theorem GaussianChannel.noise_posSemidef {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) : φ.noise.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨φ.isSymm, fun x ↦ ?_⟩
  simp only [star_trivial]
  let w : μ × Fin 2 → ℂ := fun i ↦ Complex.ofReal (x i)
  have hcp := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
    (skew_sympForm_sub_conj φ.lin)).mp φ.completePos w
  have hre : (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re = x ⬝ᵥ φ.noise *ᵥ x := by
    rw [re_dotProduct_mulVec_ofReal]
    have hre_w : (fun i ↦ (w i).re) = x := by ext i; simp [w]
    have him_w : (fun i ↦ (w i).im) = 0 := by ext i; simp [w]
    rw [hre_w, him_w, Matrix.mulVec_zero, dotProduct_zero, add_zero]
  exact (norm_nonneg _).trans (hre ▸ hcp)

/-- Action of a bosonic Gaussian channel $\phi(K, M, \mathbf{d})$ on a Gaussian state
$\rho(\Gamma, \mathbf{m})$, producing $\rho(K\Gamma K^{\mathrm{T}} + M, K\mathbf{m} +
\mathbf{d})$. -/
def GaussianChannel.apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ρ : GaussianState μ) : GaussianState μ where
  cov := φ.lin * ρ.cov * φ.linᵀ + φ.noise
  mean := φ.lin *ᵥ ρ.mean + φ.disp
  isSymm := (isSymm_conj φ.lin ρ.isSymm).add φ.isSymm
  uncertainty := by
    rw [posSemidef_ofReal_add_I_smul_iff ((isSymm_conj φ.lin ρ.isSymm).add φ.isSymm)
      (sympForm_transpose μ)]
    have hρ := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose μ)).mp ρ.uncertainty
    have hφ := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
      (skew_sympForm_sub_conj φ.lin)).mp φ.completePos
    intro w
    have hsplit : sympForm μ =
        φ.lin * sympForm μ * φ.linᵀ + (sympForm μ - φ.lin * sympForm μ * φ.linᵀ) :=
      (add_sub_cancel _ _).symm
    have hquad_symp : star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w =
        star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w) +
        star w ⬝ᵥ (sympForm μ - φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ w := by
      conv_lhs => rw [hsplit]
      rw [quadForm_add_ofReal, quadForm_mul_transpose]
    have hquad_cov : (star w ⬝ᵥ (φ.lin * ρ.cov * φ.linᵀ + φ.noise).map Complex.ofReal *ᵥ w).re =
        (star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w)).re +
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
      rw [quadForm_add_ofReal, Complex.add_re, quadForm_mul_transpose]
    rw [hquad_symp, hquad_cov]
    exact (norm_add_le _ _).trans (add_le_add (hρ _) (hφ w))

@[simp] theorem GaussianChannel.apply_cov {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ρ : GaussianState μ) :
    (φ.apply ρ).cov = φ.lin * ρ.cov * φ.linᵀ + φ.noise := by rfl

@[simp] theorem GaussianChannel.apply_mean {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ρ : GaussianState μ) :
    (φ.apply ρ).mean = φ.lin *ᵥ ρ.mean + φ.disp := by rfl

/-- Under a Gaussian channel $\phi(K, M, \mathbf{d})$, the characteristic function transforms as
$\chi_{\phi(\rho)}(\mathbf{z}) = \chi_\rho(K^{\mathrm{T}}\mathbf{z}) \exp(-\frac{1}{4}
\mathbf{z}^{\mathrm{T}} M \mathbf{z} + i\mathbf{d}^{\mathrm{T}}\mathbf{z})$. -/
@[simp] theorem GaussianChannel.charFun_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ρ : GaussianState μ) (z : μ × Fin 2 → ℝ) :
    (φ.apply ρ).charFun z =
      ρ.charFun (φ.linᵀ *ᵥ z) * gaussianCharFun φ.noise φ.disp z := by
  simp only [GaussianState.charFun_def, gaussianCharFun_def, apply_cov, apply_mean,
    ← Complex.exp_add]
  congr 1
  have hcov : z ⬝ᵥ (φ.lin * ρ.cov * φ.linᵀ + φ.noise) *ᵥ z =
      (φ.linᵀ *ᵥ z) ⬝ᵥ ρ.cov *ᵥ (φ.linᵀ *ᵥ z) + z ⬝ᵥ φ.noise *ᵥ z := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_comm z, mulVec_dotProduct_eq, dotProduct_comm]
  have hmean : (φ.lin *ᵥ ρ.mean + φ.disp) ⬝ᵥ z =
      ρ.mean ⬝ᵥ (φ.linᵀ *ᵥ z) + φ.disp ⬝ᵥ z := by
    rw [add_dotProduct, mulVec_dotProduct_eq]
  rw [hcov, hmean]
  push_cast
  ring

/-- Two bosonic Gaussian channels agree if and only if they have the same action on all Gaussian
states. -/
theorem GaussianChannel.ext_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ₁ φ₂ : GaussianChannel μ} :
    (∀ ρ : GaussianState μ, φ₁.apply ρ = φ₂.apply ρ) ↔ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  have hvac := h (GaussianState.vacuum μ)
  have hdisp : φ₁.disp = φ₂.disp := by
    simpa only [apply_mean, GaussianState.vacuum_mean, Matrix.mulVec_zero, zero_add] using
      congrArg GaussianState.mean hvac
  have hlin : φ₁.lin = φ₂.lin := by
    ext p q
    have hm := congrArg (fun σ ↦ σ.mean p) (h (GaussianState.displacedVacuum μ (Pi.single q 1)))
    simpa only [apply_mean, GaussianState.displacedVacuum_mean, hdisp, Pi.add_apply, add_left_inj,
      Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hm
  have hnoise : φ₁.noise = φ₂.noise := by
    have hc := congrArg GaussianState.cov hvac
    simp only [apply_cov, GaussianState.vacuum_cov, hlin, Matrix.mul_one] at hc
    exact add_left_cancel hc
  exact GaussianChannel.ext hlin hnoise hdisp

end GaussianChannels

section ChannelOperations

/-- Identity bosonic Gaussian channel $\mathrm{id}_\mu = \phi(I, 0, \mathbf{0})$. -/
def GaussianChannel.id (μ : Type*) [Fintype μ] [DecidableEq μ] : GaussianChannel μ where
  lin := 1
  noise := 0
  disp := 0
  isSymm := Matrix.isSymm_zero
  completePos := by
    have hz : ((0 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ).map Complex.ofReal +
        Complex.I • (sympForm μ - 1 * sympForm μ * (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)ᵀ).map
          Complex.ofReal) = 0 := by
      rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self]
      ext i j; simp
    exact hz ▸ Matrix.PosSemidef.zero

@[simp] theorem GaussianChannel.id_lin (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianChannel.id μ).lin = 1 := by rfl

@[simp] theorem GaussianChannel.id_noise (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianChannel.id μ).noise = 0 := by rfl

@[simp] theorem GaussianChannel.id_disp (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianChannel.id μ).disp = 0 := by rfl

@[simp] theorem GaussianChannel.id_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) : (GaussianChannel.id μ).apply ρ = ρ := by ext <;> simp

/-- A Gaussian channel fixes every Gaussian state if and only if it is the identity channel. -/
theorem GaussianChannel.forall_apply_eq_self_iff {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} :
    (∀ ρ : GaussianState μ, φ.apply ρ = ρ) ↔ φ = GaussianChannel.id μ := by
  rw [← GaussianChannel.ext_apply]; simp

/-- Sequential composition $\psi \circ \phi$ of two bosonic Gaussian channels on `μ`. -/
def GaussianChannel.comp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ φ : GaussianChannel μ) : GaussianChannel μ where
  lin := ψ.lin * φ.lin
  noise := ψ.lin * φ.noise * ψ.linᵀ + ψ.noise
  disp := ψ.lin *ᵥ φ.disp + ψ.disp
  isSymm := (isSymm_conj ψ.lin φ.isSymm).add ψ.isSymm
  completePos := by
    rw [posSemidef_ofReal_add_I_smul_iff ((isSymm_conj ψ.lin φ.isSymm).add ψ.isSymm)
      (skew_sympForm_sub_conj (ψ.lin * φ.lin))]
    have hψ := (posSemidef_ofReal_add_I_smul_iff ψ.isSymm
      (skew_sympForm_sub_conj ψ.lin)).mp ψ.completePos
    have hφ := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
      (skew_sympForm_sub_conj φ.lin)).mp φ.completePos
    intro w
    have htele : sympForm μ - (ψ.lin * φ.lin) * sympForm μ * (ψ.lin * φ.lin)ᵀ =
        ψ.lin * (sympForm μ - φ.lin * sympForm μ * φ.linᵀ) * ψ.linᵀ +
          (sympForm μ - ψ.lin * sympForm μ * ψ.linᵀ) := by
      rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]; abel
    have hquad_symp :
        star w ⬝ᵥ (sympForm μ - (ψ.lin * φ.lin) * sympForm μ * (ψ.lin * φ.lin)ᵀ).map
            Complex.ofReal *ᵥ w =
        star (ψ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
            (sympForm μ - φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ
            (ψ.linᵀ.map Complex.ofReal *ᵥ w) +
          star w ⬝ᵥ (sympForm μ - ψ.lin * sympForm μ * ψ.linᵀ).map Complex.ofReal *ᵥ w := by
      rw [htele, quadForm_add_ofReal, quadForm_mul_transpose]
    have hquad_noise :
        (star w ⬝ᵥ (ψ.lin * φ.noise * ψ.linᵀ + ψ.noise).map Complex.ofReal *ᵥ w).re =
        (star (ψ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ
          (ψ.linᵀ.map Complex.ofReal *ᵥ w)).re +
        (star w ⬝ᵥ ψ.noise.map Complex.ofReal *ᵥ w).re := by
      rw [quadForm_add_ofReal, Complex.add_re, quadForm_mul_transpose]
    rw [hquad_symp, hquad_noise]
    exact (norm_add_le _ _).trans (add_le_add (hφ _) (hψ w))

@[simp] theorem GaussianChannel.comp_lin {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ φ : GaussianChannel μ) : (ψ.comp φ).lin = ψ.lin * φ.lin := by rfl

@[simp] theorem GaussianChannel.comp_noise {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ φ : GaussianChannel μ) :
    (ψ.comp φ).noise = ψ.lin * φ.noise * ψ.linᵀ + ψ.noise := by rfl

@[simp] theorem GaussianChannel.comp_disp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ φ : GaussianChannel μ) : (ψ.comp φ).disp = ψ.lin *ᵥ φ.disp + ψ.disp := by rfl

@[simp] theorem GaussianChannel.comp_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ φ : GaussianChannel μ) (ρ : GaussianState μ) :
    (ψ.comp φ).apply ρ = ψ.apply (φ.apply ρ) := by
  ext
  · simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc, add_assoc]
  · simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

@[simp] theorem GaussianChannel.id_comp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) : (GaussianChannel.id μ).comp φ = φ := by
  rw [← GaussianChannel.ext_apply]; intro ρ; simp

@[simp] theorem GaussianChannel.comp_id {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) : φ.comp (GaussianChannel.id μ) = φ := by
  rw [← GaussianChannel.ext_apply]; intro ρ; simp

theorem GaussianChannel.comp_assoc {μ : Type*} [Fintype μ] [DecidableEq μ]
    (χ ψ φ : GaussianChannel μ) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  rw [← GaussianChannel.ext_apply]; intro ρ; simp

/-- Constant (replacer) Gaussian channel preparing a fixed Gaussian state $\rho_0$. -/
def GaussianChannel.const {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ₀ : GaussianState μ) : GaussianChannel μ where
  lin := 0
  noise := ρ₀.cov
  disp := ρ₀.mean
  isSymm := ρ₀.isSymm
  completePos := by simpa only [Matrix.zero_mul, sub_zero] using ρ₀.uncertainty

@[simp] theorem GaussianChannel.const_lin {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ₀ : GaussianState μ) : (GaussianChannel.const ρ₀).lin = 0 := by rfl

@[simp] theorem GaussianChannel.const_noise {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ₀ : GaussianState μ) : (GaussianChannel.const ρ₀).noise = ρ₀.cov := by rfl

@[simp] theorem GaussianChannel.const_disp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ₀ : GaussianState μ) : (GaussianChannel.const ρ₀).disp = ρ₀.mean := by rfl

@[simp] theorem GaussianChannel.const_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ₀ ρ : GaussianState μ) : (GaussianChannel.const ρ₀).apply ρ = ρ₀ := by ext <;> simp

/-- A Gaussian channel maps every Gaussian state to $\rho_0$ if and only if it is the constant
channel `GaussianChannel.const ρ₀`. -/
theorem GaussianChannel.forall_apply_eq_iff {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} {ρ₀ : GaussianState μ} :
    (∀ ρ : GaussianState μ, φ.apply ρ = ρ₀) ↔ φ = GaussianChannel.const ρ₀ := by
  rw [← GaussianChannel.ext_apply]; simp

/-- Single-mode phase-insensitive thermal attenuator channel with beam-splitter angle $\theta$,
thermal noise parameter $N_{\mathrm{th}} \ge 1$, and displacement $\mathbf{d}$, having
$K = (\cos\theta) I_2$ and $M = (N_{\mathrm{th}} \sin^2\theta) I_2$. -/
noncomputable def GaussianChannel.attenuator (θ nth : ℝ) (d : Fin 1 × Fin 2 → ℝ)
    (hnth : 1 ≤ nth) : GaussianChannel (Fin 1) where
  lin := Real.cos θ • 1
  noise := (nth * Real.sin θ ^ 2) • 1
  disp := d
  isSymm := Matrix.isSymm_one.smul (nth * Real.sin θ ^ 2)
  completePos := by
    rw [posSemidef_ofReal_add_I_smul_iff (Matrix.isSymm_one.smul (nth * Real.sin θ ^ 2))
      (skew_sympForm_sub_conj (Real.cos θ • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)))]
    have hunc := (GaussianState.vacuum (Fin 1)).uncertainty
    rw [GaussianState.vacuum_cov] at hunc
    have hvac := (posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_one
      (sympForm_transpose (Fin 1))).mp hunc
    intro w
    have hsymp : sympForm (Fin 1) -
        (Real.cos θ • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)) * sympForm (Fin 1) *
          (Real.cos θ • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ))ᵀ =
        Real.sin θ ^ 2 • sympForm (Fin 1) := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(sympForm (Fin 1) p q) * Real.cos_sq_add_sin_sq θ
    have hre1 : 0 ≤ (star w ⬝ᵥ
        (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ).map Complex.ofReal *ᵥ w).re :=
      (norm_nonneg _).trans (hvac w)
    have hsin_nn : 0 ≤ Real.sin θ ^ 2 := sq_nonneg (Real.sin θ)
    have hcoef : Real.sin θ ^ 2 ≤ nth * Real.sin θ ^ 2 := le_mul_of_one_le_left hsin_nn hnth
    rw [hsymp, quadForm_smul_ofReal, quadForm_smul_ofReal, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hsin_nn, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left (hvac w) hsin_nn).trans
      (mul_le_mul_of_nonneg_right hcoef hre1)

@[simp] theorem GaussianChannel.attenuator_lin (θ nth : ℝ) (d : Fin 1 × Fin 2 → ℝ)
    (hnth : 1 ≤ nth) : (GaussianChannel.attenuator θ nth d hnth).lin = Real.cos θ • 1 := by rfl

@[simp] theorem GaussianChannel.attenuator_noise (θ nth : ℝ) (d : Fin 1 × Fin 2 → ℝ)
    (hnth : 1 ≤ nth) :
    (GaussianChannel.attenuator θ nth d hnth).noise = (nth * Real.sin θ ^ 2) • 1 := by rfl

@[simp] theorem GaussianChannel.attenuator_disp (θ nth : ℝ) (d : Fin 1 × Fin 2 → ℝ)
    (hnth : 1 ≤ nth) : (GaussianChannel.attenuator θ nth d hnth).disp = d := by rfl

/-- Quantum-limited pure lossy single-mode Gaussian channel ($N_{\mathrm{th}} = 1$), with
$K = (\cos\theta) I_2$ and $M = (\sin^2\theta) I_2$. -/
noncomputable def GaussianChannel.pureLossy (θ : ℝ) (d : Fin 1 × Fin 2 → ℝ) :
    GaussianChannel (Fin 1) :=
  GaussianChannel.attenuator θ 1 d le_rfl

theorem GaussianChannel.pureLossy_def (θ : ℝ) (d : Fin 1 × Fin 2 → ℝ) :
    GaussianChannel.pureLossy θ d = GaussianChannel.attenuator θ 1 d le_rfl := by rfl

@[simp] theorem GaussianChannel.pureLossy_lin (θ : ℝ) (d : Fin 1 × Fin 2 → ℝ) :
    (GaussianChannel.pureLossy θ d).lin = Real.cos θ • 1 := by simp [pureLossy_def]

@[simp] theorem GaussianChannel.pureLossy_noise (θ : ℝ) (d : Fin 1 × Fin 2 → ℝ) :
    (GaussianChannel.pureLossy θ d).noise = Real.sin θ ^ 2 • 1 := by simp [pureLossy_def]

@[simp] theorem GaussianChannel.pureLossy_disp (θ : ℝ) (d : Fin 1 × Fin 2 → ℝ) :
    (GaussianChannel.pureLossy θ d).disp = d := by simp [pureLossy_def]

end ChannelOperations

section BipartiteChannels

/-- Tensor product $\phi_A \otimes \phi_B$ of two bosonic Gaussian channels on mode sets `μ` and
`ν`. -/
def GaussianChannel.prod {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φA : GaussianChannel μ) (φB : GaussianChannel ν) : GaussianChannel (μ ⊕ ν) where
  lin := (Matrix.fromBlocks φA.lin 0 0 φB.lin).submatrix
    (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)
  noise := (Matrix.fromBlocks φA.noise 0 0 φB.noise).submatrix
    (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)
  disp := Sum.elim φA.disp φB.disp ∘ bipartitePhaseEquiv μ ν
  isSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
      φA.isSymm.eq, φB.isSymm.eq, Matrix.transpose_zero]
  completePos := by
    have hdef : sympForm (μ ⊕ ν) -
        ((Matrix.fromBlocks φA.lin 0 0 φB.lin).submatrix
          (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)) * sympForm (μ ⊕ ν) *
        ((Matrix.fromBlocks φA.lin 0 0 φB.lin).submatrix
          (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν))ᵀ =
        (Matrix.fromBlocks (sympForm μ - φA.lin * sympForm μ * φA.linᵀ) 0 0
          (sympForm ν - φB.lin * sympForm ν * φB.linᵀ)).submatrix
          (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
      rw [sympForm_sum_eq (μ := μ) (ν := ν), Matrix.transpose_submatrix, submatrix_equiv_mul,
        submatrix_equiv_mul]
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [hdef]
    exact posSemidef_fromBlocks_submatrix φA.isSymm (skew_sympForm_sub_conj φA.lin)
      φB.isSymm (skew_sympForm_sub_conj φB.lin) φA.completePos φB.completePos

@[simp] theorem GaussianChannel.prod_lin {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (φA : GaussianChannel μ) (φB : GaussianChannel ν) :
    (φA.prod φB).lin = (Matrix.fromBlocks φA.lin 0 0 φB.lin).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by rfl

@[simp] theorem GaussianChannel.prod_noise {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (φA : GaussianChannel μ) (φB : GaussianChannel ν) :
    (φA.prod φB).noise = (Matrix.fromBlocks φA.noise 0 0 φB.noise).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by rfl

@[simp] theorem GaussianChannel.prod_disp {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (φA : GaussianChannel μ) (φB : GaussianChannel ν) :
    (φA.prod φB).disp = Sum.elim φA.disp φB.disp ∘ bipartitePhaseEquiv μ ν := by rfl

@[simp] theorem GaussianChannel.prod_apply_prod {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (φA : GaussianChannel μ) (φB : GaussianChannel ν)
    (ρA : GaussianState μ) (ρB : GaussianState ν) :
    (φA.prod φB).apply (ρA.prod ρB) = (φA.apply ρA).prod (φB.apply ρB) := by
  ext p q
  · simp only [apply_cov, prod_lin, prod_noise, GaussianState.prod_cov, Matrix.transpose_submatrix,
      submatrix_equiv_mul]
    rcases p with ⟨i | i, a⟩ <;> rcases q with ⟨j | j, b⟩ <;>
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  · simp only [apply_mean, prod_lin, prod_disp, GaussianState.prod_mean,
      submatrix_fromBlocks_mulVec]
    rcases p with ⟨i | i, a⟩ <;> simp

@[simp] theorem GaussianChannel.prod_comp {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ψA φA : GaussianChannel μ) (ψB φB : GaussianChannel ν) :
    (ψA.prod ψB).comp (φA.prod φB) = (ψA.comp φA).prod (ψB.comp φB) := by
  ext p q
  · simp only [comp_lin, prod_lin, submatrix_equiv_mul]
    rcases p with ⟨i | i, a⟩ <;> rcases q with ⟨j | j, b⟩ <;> simp [Matrix.fromBlocks_multiply]
  · simp only [comp_noise, prod_lin, prod_noise, Matrix.transpose_submatrix, submatrix_equiv_mul]
    rcases p with ⟨i | i, a⟩ <;> rcases q with ⟨j | j, b⟩ <;>
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  · simp only [comp_disp, prod_lin, prod_disp, submatrix_fromBlocks_mulVec]
    rcases p with ⟨i | i, a⟩ <;> simp

@[simp] theorem GaussianChannel.prod_id_id (μ ν : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] :
    (GaussianChannel.id μ).prod (GaussianChannel.id ν) = GaussianChannel.id (μ ⊕ ν) := by
  ext p q
  · rcases p with ⟨i | i, a⟩ <;> rcases q with ⟨j | j, b⟩ <;>
      simp [Matrix.one_apply, Prod.mk.injEq]
  · rcases p with ⟨i | i, a⟩ <;> rcases q with ⟨j | j, b⟩ <;> simp
  · rcases p with ⟨i | i, a⟩ <;> simp

/-- Partial tensor product $\phi \otimes \mathrm{id}_\nu$ of a Gaussian channel on `μ` with the
identity channel on `ν`. -/
def GaussianChannel.tensorId {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    GaussianChannel (μ ⊕ ν) :=
  φ.prod (GaussianChannel.id ν)

theorem GaussianChannel.tensorId_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    φ.tensorId ν = φ.prod (GaussianChannel.id ν) := by rfl

@[simp] theorem GaussianChannel.tensorId_lin {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    (φ.tensorId ν).lin = (Matrix.fromBlocks φ.lin 0 0 1).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by simp [tensorId_def]

@[simp] theorem GaussianChannel.tensorId_noise {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    (φ.tensorId ν).noise = (Matrix.fromBlocks φ.noise 0 0 0).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by simp [tensorId_def]

@[simp] theorem GaussianChannel.tensorId_disp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    (φ.tensorId ν).disp = Sum.elim φ.disp 0 ∘ bipartitePhaseEquiv μ ν := by simp [tensorId_def]

@[simp] theorem GaussianChannel.tensorId_apply_prod {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (φ : GaussianChannel μ)
    (ρA : GaussianState μ) (ρB : GaussianState ν) :
    (φ.tensorId ν).apply (ρA.prod ρB) = (φ.apply ρA).prod ρB := by simp [tensorId_def]

@[simp] theorem GaussianChannel.tensorId_comp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ φ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    (ψ.tensorId ν).comp (φ.tensorId ν) = (ψ.comp φ).tensorId ν := by
  rw [tensorId_def, tensorId_def, tensorId_def, prod_comp, id_comp]

@[simp] theorem GaussianChannel.id_tensorId (μ ν : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] :
    (GaussianChannel.id μ).tensorId ν = GaussianChannel.id (μ ⊕ ν) := by
  rw [tensorId_def, prod_id_id]

end BipartiteChannels

section GaussianSuperchannels

/-- Bosonic Gaussian superchannel $\Phi(A, E, Y, \boldsymbol{\nu})$ on mode set `μ` (Xu 2021),
parameterized by post-processing linear map $A$, orthogonal symplectic pre-processing parameter
$E$ ($E E^{\mathrm{T}} = I$), symmetric noise matrix $Y$, and displacement $\boldsymbol{\nu}$
satisfying $Y + i\Omega_\mu - i A \Omega_\mu A^{\mathrm{T}} \ge 0$ and
$i(\Omega_\mu - E \Omega_\mu E^{\mathrm{T}}) \ge 0$. -/
@[ext]
structure GaussianSuperchannel (μ : Type*) [Fintype μ] [DecidableEq μ] where
  /-- Post-processing linear transformation matrix $A$. -/
  matA : Matrix (μ × Fin 2) (μ × Fin 2) ℝ
  /-- Orthogonal symplectic parameter matrix $E$. -/
  matE : Matrix (μ × Fin 2) (μ × Fin 2) ℝ
  /-- Additive noise matrix $Y$. -/
  matY : Matrix (μ × Fin 2) (μ × Fin 2) ℝ
  /-- Post-processing displacement vector $\boldsymbol{\nu}$. -/
  disp : μ × Fin 2 → ℝ
  /-- Symmetry $Y = Y^{\mathrm{T}}$. -/
  isSymmY : matY.IsSymm
  /-- Orthogonality $E E^{\mathrm{T}} = I$. -/
  orthogE : matE * matEᵀ = 1
  /-- Complete positivity condition $Y + i\Omega_\mu - i A \Omega_\mu A^{\mathrm{T}} \ge 0$. -/
  condA :
    (matY.map Complex.ofReal +
      Complex.I • (sympForm μ - matA * sympForm μ * matAᵀ).map Complex.ofReal).PosSemidef
  /-- Symplectic positivity condition $i(\Omega_\mu - E \Omega_\mu E^{\mathrm{T}}) \ge 0$. -/
  condE : (Complex.I • (sympForm μ - matE * sympForm μ * matEᵀ).map Complex.ofReal).PosSemidef

/-- The positivity condition $i(\Omega_\mu - E \Omega_\mu E^{\mathrm{T}}) \ge 0$ forces $E$ to be
symplectic: $E \Omega_\mu E^{\mathrm{T}} = \Omega_\mu$. -/
theorem GaussianSuperchannel.matE_symp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.matE * sympForm μ * Φ.matEᵀ = sympForm μ :=
  (sub_eq_zero.mp (eq_zero_of_I_smul_posSemidef (skew_sympForm_sub_conj Φ.matE) Φ.condE)).symm

/-- Left orthogonality $E^{\mathrm{T}} E = I$ of the superchannel matrix $E$. -/
theorem GaussianSuperchannel.matE_transpose_mul_self {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.matEᵀ * Φ.matE = 1 :=
  mul_eq_one_comm.mp Φ.orthogE

/-- The transpose $E^{\mathrm{T}}$ of the orthogonal symplectic matrix $E$ is also symplectic:
$E^{\mathrm{T}} \Omega_\mu E = \Omega_\mu$. -/
theorem GaussianSuperchannel.matE_transpose_symp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.matEᵀ * sympForm μ * Φ.matE = sympForm μ := by
  calc Φ.matEᵀ * sympForm μ * Φ.matE
      = Φ.matEᵀ * (Φ.matE * sympForm μ * Φ.matEᵀ) * Φ.matE := by rw [Φ.matE_symp]
    _ = (Φ.matEᵀ * Φ.matE) * sympForm μ * (Φ.matEᵀ * Φ.matE) := by simp only [Matrix.mul_assoc]
    _ = sympForm μ := by rw [Φ.matE_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]

private lemma preLin_symp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) :
    (timeRev μ * Φ.matEᵀ * timeRev μ) * sympForm μ * (timeRev μ * Φ.matEᵀ * timeRev μ)ᵀ =
      sympForm μ := by
  have htr : (timeRev μ * Φ.matEᵀ * timeRev μ)ᵀ = timeRev μ * Φ.matE * timeRev μ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      timeRev_transpose, Matrix.mul_assoc]
  rw [htr]
  calc (timeRev μ * Φ.matEᵀ * timeRev μ) * sympForm μ * (timeRev μ * Φ.matE * timeRev μ)
      = timeRev μ * (Φ.matEᵀ * (timeRev μ * sympForm μ * timeRev μ) * Φ.matE) * timeRev μ := by
          simp only [Matrix.mul_assoc]
    _ = -(timeRev μ * (Φ.matEᵀ * sympForm μ * Φ.matE) * timeRev μ) := by
          rw [timeRev_mul_sympForm_mul_timeRev]; simp [Matrix.mul_assoc]
    _ = -(timeRev μ * sympForm μ * timeRev μ) := by rw [Φ.matE_transpose_symp]
    _ = sympForm μ := by rw [timeRev_mul_sympForm_mul_timeRev, neg_neg]

/-- Unitary pre-processing Gaussian channel $\phi_{\mathrm{pre}} = \phi(\Sigma_\mu E^{\mathrm{T}}
\Sigma_\mu, 0, \mathbf{0})$ associated with a Gaussian superchannel $\Phi$. -/
def GaussianSuperchannel.preChannel {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : GaussianChannel μ where
  lin := timeRev μ * Φ.matEᵀ * timeRev μ
  noise := 0
  disp := 0
  isSymm := Matrix.isSymm_zero
  completePos := by
    rw [preLin_symp Φ, sub_self]
    have hz : ((0 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ).map Complex.ofReal +
        Complex.I • (0 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ).map Complex.ofReal) = 0 := by
      ext i j; simp
    exact hz ▸ Matrix.PosSemidef.zero

@[simp] theorem GaussianSuperchannel.preChannel_lin {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.preChannel.lin = timeRev μ * Φ.matEᵀ * timeRev μ := by rfl

@[simp] theorem GaussianSuperchannel.preChannel_noise {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.preChannel.noise = 0 := by rfl

@[simp] theorem GaussianSuperchannel.preChannel_disp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.preChannel.disp = 0 := by rfl

/-- Post-processing Gaussian channel $\phi_{\mathrm{post}} = \phi(A, Y, \boldsymbol{\nu})$
associated with a Gaussian superchannel $\Phi$. -/
def GaussianSuperchannel.postChannel {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : GaussianChannel μ where
  lin := Φ.matA
  noise := Φ.matY
  disp := Φ.disp
  isSymm := Φ.isSymmY
  completePos := Φ.condA

@[simp] theorem GaussianSuperchannel.postChannel_lin {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.postChannel.lin = Φ.matA := by rfl

@[simp] theorem GaussianSuperchannel.postChannel_noise {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.postChannel.noise = Φ.matY := by rfl

@[simp] theorem GaussianSuperchannel.postChannel_disp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) : Φ.postChannel.disp = Φ.disp := by rfl

/-- Action of a bosonic Gaussian superchannel $\Phi(A, E, Y, \boldsymbol{\nu})$ on a Gaussian
channel $\phi(K, M, \mathbf{d})$, yielding the transformed channel with linear map
$A K \Sigma_\mu E^{\mathrm{T}} \Sigma_\mu$, noise $A M A^{\mathrm{T}} + Y$, and displacement
$A\mathbf{d} + \boldsymbol{\nu}$. -/
def GaussianSuperchannel.apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) (φ : GaussianChannel μ) : GaussianChannel μ where
  lin := Φ.matA * φ.lin * timeRev μ * Φ.matEᵀ * timeRev μ
  noise := Φ.matA * φ.noise * Φ.matAᵀ + Φ.matY
  disp := Φ.matA *ᵥ φ.disp + Φ.disp
  isSymm := (isSymm_conj Φ.matA φ.isSymm).add Φ.isSymmY
  completePos := by
    simpa [Matrix.mul_assoc] using (Φ.postChannel.comp (φ.comp Φ.preChannel)).completePos

@[simp] theorem GaussianSuperchannel.apply_lin {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) (φ : GaussianChannel μ) :
    (Φ.apply φ).lin = Φ.matA * φ.lin * timeRev μ * Φ.matEᵀ * timeRev μ := by rfl

@[simp] theorem GaussianSuperchannel.apply_noise {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) (φ : GaussianChannel μ) :
    (Φ.apply φ).noise = Φ.matA * φ.noise * Φ.matAᵀ + Φ.matY := by rfl

@[simp] theorem GaussianSuperchannel.apply_disp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) (φ : GaussianChannel μ) :
    (Φ.apply φ).disp = Φ.matA *ᵥ φ.disp + Φ.disp := by rfl

/-- **Xu's factorization theorem for bosonic Gaussian superchannels**: the action of any Gaussian
superchannel $\Phi$ on a Gaussian channel $\phi$ decomposes as sequential channel composition
$\Phi(\phi) = \phi_{\mathrm{post}} \circ \phi \circ \phi_{\mathrm{pre}}$. -/
theorem GaussianSuperchannel.apply_eq_comp {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : GaussianSuperchannel μ) (φ : GaussianChannel μ) :
    Φ.apply φ = Φ.postChannel.comp (φ.comp Φ.preChannel) := by
  ext <;> simp [Matrix.mul_assoc]

/-- Identity bosonic Gaussian superchannel $\mathrm{Id}_\mu = \Phi(I, I, 0, \mathbf{0})$. -/
def GaussianSuperchannel.id (μ : Type*) [Fintype μ] [DecidableEq μ] :
    GaussianSuperchannel μ where
  matA := 1
  matE := 1
  matY := 0
  disp := 0
  isSymmY := Matrix.isSymm_zero
  orthogE := by simp
  condA := by
    have hz : ((0 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ).map Complex.ofReal +
        Complex.I • (sympForm μ - 1 * sympForm μ * (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)ᵀ).map
          Complex.ofReal) = 0 := by
      rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self]
      ext i j; simp
    exact hz ▸ Matrix.PosSemidef.zero
  condE := by
    have hz : (Complex.I •
        (sympForm μ - 1 * sympForm μ * (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)ᵀ).map
          Complex.ofReal) = 0 := by
      rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self]
      ext i j; simp
    exact hz ▸ Matrix.PosSemidef.zero

@[simp] theorem GaussianSuperchannel.id_matA (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianSuperchannel.id μ).matA = 1 := by rfl

@[simp] theorem GaussianSuperchannel.id_matE (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianSuperchannel.id μ).matE = 1 := by rfl

@[simp] theorem GaussianSuperchannel.id_matY (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianSuperchannel.id μ).matY = 0 := by rfl

@[simp] theorem GaussianSuperchannel.id_disp (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianSuperchannel.id μ).disp = 0 := by rfl

@[simp] theorem GaussianSuperchannel.id_preChannel (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianSuperchannel.id μ).preChannel = GaussianChannel.id μ := by ext <;> simp

@[simp] theorem GaussianSuperchannel.id_postChannel (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianSuperchannel.id μ).postChannel = GaussianChannel.id μ := by ext <;> simp

@[simp] theorem GaussianSuperchannel.id_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) : (GaussianSuperchannel.id μ).apply φ = φ := by
  rw [apply_eq_comp]; simp

end GaussianSuperchannels

end QuantumInformation
