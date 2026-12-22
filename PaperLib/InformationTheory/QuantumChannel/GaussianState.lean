module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bosonic Continuous-Variable Gaussian Quantum States

This module formalizes finite-mode continuous-variable bosonic Gaussian quantum states via their
phase-space covariance matrices and displacement vectors, following Serafini (2017), *Quantum
Continuous Variables*, CRC Press, Weedbrook et al. (2012), *Rev. Mod. Phys.* 84, 621–669, and
Braunstein and van Loock (2005), *Rev. Mod. Phys.* 77, 513–577.

## Main declarations

* `QuantumInformation.omegaBlock`, `QuantumInformation.sigmaBlock`: single-mode $2 \times 2$
  symplectic matrix $\Omega = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and time-reversal
  reflection $\Sigma = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$.
* `QuantumInformation.sympForm`, `QuantumInformation.timeRev`: multi-mode symplectic form
  $\Omega_\mu = \bigoplus_{k \in \mu} \Omega$ and time-reversal matrix
  $\Sigma_\mu = \bigoplus_{k \in \mu} \Sigma$ on phase space $\mu \times \mathrm{Fin}\, 2$.
* `QuantumInformation.posSemidef_ofReal_add_I_smul_iff`: for real symmetric $A$ and real
  skew-symmetric $B$, $A + i B \ge 0$ if and only if
  $\|\mathbf{w}^{\dagger} B \mathbf{w}\| \le \mathrm{Re}(\mathbf{w}^{\dagger} A \mathbf{w})$
  for all complex vectors $\mathbf{w}$.
* `QuantumInformation.GaussianState`: continuous-variable Gaussian states $\rho(\Gamma, \mathbf{d})$
  with real symmetric covariance matrix $\Gamma$ satisfying the Robertson–Schrödinger uncertainty
  relation $\Gamma + i\Omega_\mu \ge 0$.
* `QuantumInformation.GaussianState.charFun`, `QuantumInformation.GaussianState.cov_posDef`:
  characteristic function $\chi_\rho(z) = \exp(-\frac{1}{4} z^{\mathrm{T}}\Gamma z +
  i\mathbf{d}^{\mathrm{T}} z)$ and strict positive definiteness $\Gamma > 0$.
* `QuantumInformation.GaussianState.vacuum`, `QuantumInformation.GaussianState.displacedVacuum`,
  `QuantumInformation.GaussianState.prod`, `QuantumInformation.GaussianState.swap`,
  `QuantumInformation.GaussianState.twoModeSqueezed`: vacuum, coherent/displaced vacuum, bipartite
  product, party-swapped, and two-mode squeezed Gaussian states.

## References

* Ruifen Ma, Yanjing Sun, Xiaofei Qi, *Several kinds of Gaussian quantum channels related to
  Einstein-Podolsky-Rosen steering*, arXiv:2511.05003 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuantumInformation

section SymplecticForms

/-- Single-mode $2 \times 2$ symplectic matrix
$\Omega = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def omegaBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Single-mode $2 \times 2$ time-reversal reflection matrix
$\Sigma = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def sigmaBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

theorem omegaBlock_def :
    omegaBlock =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

@[simp]
theorem omegaBlock_apply (i j : Fin 2) :
    omegaBlock i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

theorem sigmaBlock_def :
    sigmaBlock =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rfl

@[simp]
theorem sigmaBlock_apply (i j : Fin 2) :
    sigmaBlock i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rfl

@[simp]
theorem omegaBlock_transpose : omegaBlockᵀ = -omegaBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem omegaBlock_mul_self : omegaBlock * omegaBlock = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem sigmaBlock_transpose : sigmaBlockᵀ = sigmaBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem sigmaBlock_mul_self : sigmaBlock * sigmaBlock = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem sigmaBlock_mul_omegaBlock_mul_sigmaBlock :
    sigmaBlock * omegaBlock * sigmaBlock = -omegaBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Standard symplectic matrix $\Omega_\mu = \bigoplus_{k \in \mu} \Omega$ on phase space
$\mu \times \mathrm{Fin}\, 2$. -/
def sympForm (μ : Type*) [DecidableEq μ] : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then omegaBlock p.2 q.2 else 0

/-- Time-reversal reflection matrix $\Sigma_\mu = \bigoplus_{k \in \mu} \Sigma$ on phase space
$\mu \times \mathrm{Fin}\, 2$. -/
def timeRev (μ : Type*) [DecidableEq μ] : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then sigmaBlock p.2 q.2 else 0

theorem sympForm_def (μ : Type*) [DecidableEq μ] :
    sympForm μ = Matrix.of fun p q ↦ if p.1 = q.1 then omegaBlock p.2 q.2 else 0 := by
  rfl

@[simp]
theorem sympForm_apply (μ : Type*) [DecidableEq μ] (p q : μ × Fin 2) :
    sympForm μ p q = if p.1 = q.1 then omegaBlock p.2 q.2 else 0 := by
  rfl

theorem timeRev_def (μ : Type*) [DecidableEq μ] :
    timeRev μ = Matrix.of fun p q ↦ if p.1 = q.1 then sigmaBlock p.2 q.2 else 0 := by
  rfl

@[simp]
theorem timeRev_apply (μ : Type*) [DecidableEq μ] (p q : μ × Fin 2) :
    timeRev μ p q = if p.1 = q.1 then sigmaBlock p.2 q.2 else 0 := by
  rfl

private lemma blockDiag2_mul {μ : Type*} [Fintype μ] [DecidableEq μ]
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.of fun p q : μ × Fin 2 ↦ if p.1 = q.1 then A p.2 q.2 else 0) *
      (Matrix.of fun p q : μ × Fin 2 ↦ if p.1 = q.1 then B p.2 q.2 else 0) =
      Matrix.of fun p q : μ × Fin 2 ↦ if p.1 = q.1 then (A * B) p.2 q.2 else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hs : ∀ x : μ,
        (∑ c : Fin 2, (if i = x then A a c else 0) * (if x = i then B c b else 0)) =
        if x = i then (A * B) a b else 0 := by
      intro x
      by_cases hx : x = i
      · subst hx; simp [Matrix.mul_apply]
      · simp [hx, Ne.symm hx]
    simp_rw [hs]
    simp
  · have hs : ∀ x : μ,
        (∑ c : Fin 2, (if i = x then A a c else 0) * (if x = j then B c b else 0)) = 0 := by
      intro x
      by_cases hx : i = x
      · subst hx; simp [hij]
      · simp [hx]
    simp_rw [hs]
    simp [hij]

@[simp]
theorem sympForm_transpose (μ : Type*) [DecidableEq μ] :
    (sympForm μ)ᵀ = -sympForm μ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    have h1 := congr_fun₂ omegaBlock_transpose a b
    simpa [sympForm_apply] using h1
  · simp [sympForm_apply, h, Ne.symm h]

@[simp]
theorem sympForm_mul_self (μ : Type*) [Fintype μ] [DecidableEq μ] :
    sympForm μ * sympForm μ = -1 := by
  rw [sympForm_def, blockDiag2_mul, omegaBlock_mul_self]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; fin_cases a <;> fin_cases b <;> simp
  · simp [h]

@[simp]
theorem timeRev_transpose (μ : Type*) [DecidableEq μ] :
    (timeRev μ)ᵀ = timeRev μ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    have h1 := congr_fun₂ sigmaBlock_transpose a b
    simpa [timeRev_apply] using h1
  · simp [timeRev_apply, h, Ne.symm h]

@[simp]
theorem timeRev_mul_self (μ : Type*) [Fintype μ] [DecidableEq μ] :
    timeRev μ * timeRev μ = 1 := by
  rw [timeRev_def, blockDiag2_mul, sigmaBlock_mul_self]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; fin_cases a <;> fin_cases b <;> simp
  · simp [h]

/-- Conjugating the symplectic form $\Omega_\mu$ by time reversal $\Sigma_\mu$ negates it:
$\Sigma_\mu \Omega_\mu \Sigma_\mu = -\Omega_\mu$. -/
@[simp]
theorem timeRev_mul_sympForm_mul_timeRev (μ : Type*) [Fintype μ] [DecidableEq μ] :
    timeRev μ * sympForm μ * timeRev μ = -sympForm μ := by
  rw [timeRev_def, sympForm_def, blockDiag2_mul, blockDiag2_mul,
    sigmaBlock_mul_omegaBlock_mul_sigmaBlock]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j <;> simp [h]

/-- Canonical equivalence splitting bipartite phase space `(μ ⊕ ν) × Fin 2` into
`(μ × Fin 2) ⊕ (ν × Fin 2)`. -/
def bipartitePhaseEquiv (μ ν : Type*) :
    (μ ⊕ ν) × Fin 2 ≃ μ × Fin 2 ⊕ ν × Fin 2 :=
  Equiv.sumProdDistrib μ ν (Fin 2)

theorem bipartitePhaseEquiv_def (μ ν : Type*) :
    bipartitePhaseEquiv μ ν = Equiv.sumProdDistrib μ ν (Fin 2) := by
  rfl

@[simp]
theorem bipartitePhaseEquiv_inl (μ ν : Type*) (i : μ) (a : Fin 2) :
    bipartitePhaseEquiv μ ν (Sum.inl i, a) = Sum.inl (i, a) := by
  rfl

@[simp]
theorem bipartitePhaseEquiv_inr (μ ν : Type*) (j : ν) (a : Fin 2) :
    bipartitePhaseEquiv μ ν (Sum.inr j, a) = Sum.inr (j, a) := by
  rfl

@[simp]
theorem bipartitePhaseEquiv_symm_inl (μ ν : Type*) (p : μ × Fin 2) :
    (bipartitePhaseEquiv μ ν).symm (Sum.inl p) = (Sum.inl p.1, p.2) := by
  rfl

@[simp]
theorem bipartitePhaseEquiv_symm_inr (μ ν : Type*) (q : ν × Fin 2) :
    (bipartitePhaseEquiv μ ν).symm (Sum.inr q) = (Sum.inr q.1, q.2) := by
  rfl

end SymplecticForms

section HermitianHelpers

private lemma real_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (x y : ι → ℝ) : x ⬝ᵥ B *ᵥ y = y ⬝ᵥ Bᵀ *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma real_dotProduct_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private lemma real_dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    u ⬝ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  have hle : u i * u i ≤ u ⬝ᵥ u :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (h ▸ hle) (mul_self_nonneg (u i)))

private lemma real_dotProduct_self_pos {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  by_contra hle
  push Not at hle
  exact hu ((real_dotProduct_self_eq_zero_iff u).mp
    (le_antisymm hle (real_dotProduct_self_nonneg u)))

/-- For real symmetric $A$ and real skew-symmetric $B$, $A + i B$ is Hermitian. -/
theorem isHermitian_ofReal_add_I_smul_skew {ι : Type*}
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : Bᵀ = -B) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).IsHermitian := by
  ext i j
  have h1 : A j i = A i j := hA.apply i j
  have h2 : B j i = -B i j := congr_fun₂ hB i j
  apply Complex.ext
  · simp [h1]
  · simp [h2]

private lemma star_dotProduct_mulVec_ofReal_eq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ A.map Complex.ofReal *ᵥ w =
      ∑ i : ι, ∑ j : ι, conj (w i) * (Complex.ofReal (A i j) * w j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rfl

/-- Real part of a complex sesquilinear form $\mathbf{w}^{\dagger} A \mathbf{w}$ for a real
matrix $A$. -/
theorem re_dotProduct_mulVec_ofReal {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (w : ι → ℂ) :
    (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re =
      (fun i ↦ (w i).re) ⬝ᵥ A *ᵥ (fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ A *ᵥ (fun i ↦ (w i).im) := by
  rw [star_dotProduct_mulVec_ofReal_eq, Complex.re_sum]
  simp_rw [Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Imaginary part of $\mathbf{w}^{\dagger} A \mathbf{w}$ vanishes for real symmetric $A$. -/
theorem im_dotProduct_mulVec_ofReal_symm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (w : ι → ℂ) :
    (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).im = 0 := by
  set x : ι → ℝ := fun i ↦ (w i).re
  set y : ι → ℝ := fun i ↦ (w i).im
  have hxy : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    have h1 := real_dotProduct_mulVec_comm A x y
    rwa [hA.eq] at h1
  have hdiff : (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).im = x ⬝ᵥ A *ᵥ y - y ⬝ᵥ A *ᵥ x := by
    rw [star_dotProduct_mulVec_ofReal_eq, Complex.im_sum]
    simp_rw [Complex.im_sum]
    simp only [x, y, dotProduct, Matrix.mulVec, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hdiff, hxy, sub_self]

/-- Real quadratic form of a skew-symmetric matrix vanishes identically. -/
theorem dotProduct_mulVec_skew_self {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (x : ι → ℝ) :
    x ⬝ᵥ B *ᵥ x = 0 := by
  have h1 : x ⬝ᵥ B *ᵥ x = x ⬝ᵥ Bᵀ *ᵥ x := real_dotProduct_mulVec_comm B x x
  rw [hB, Matrix.neg_mulVec, dotProduct_neg] at h1
  linarith

/-- Complex sesquilinear form of a real skew-symmetric matrix $B$ equals
$2i\, (\mathrm{Re}\,\mathbf{w})^{\mathrm{T}} B (\mathrm{Im}\,\mathbf{w})$. -/
theorem dotProduct_mulVec_skew_complex {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (w : ι → ℂ) :
    star w ⬝ᵥ B.map Complex.ofReal *ᵥ w =
      ((2 * ((fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)) : ℝ) : ℂ) * Complex.I := by
  set x : ι → ℝ := fun i ↦ (w i).re
  set y : ι → ℝ := fun i ↦ (w i).im
  have hxx : x ⬝ᵥ B *ᵥ x = 0 := dotProduct_mulVec_skew_self hB x
  have hyy : y ⬝ᵥ B *ᵥ y = 0 := dotProduct_mulVec_skew_self hB y
  have hyx : y ⬝ᵥ B *ᵥ x = -(x ⬝ᵥ B *ᵥ y) := by
    have h1 : y ⬝ᵥ B *ᵥ x = x ⬝ᵥ Bᵀ *ᵥ y := real_dotProduct_mulVec_comm B y x
    rwa [hB, Matrix.neg_mulVec, dotProduct_neg] at h1
  apply Complex.ext
  · have hre : (star w ⬝ᵥ B.map Complex.ofReal *ᵥ w).re = x ⬝ᵥ B *ᵥ x + y ⬝ᵥ B *ᵥ y :=
      re_dotProduct_mulVec_ofReal B w
    rw [hre, hxx, hyy]
    simp
  · have him : (star w ⬝ᵥ B.map Complex.ofReal *ᵥ w).im = x ⬝ᵥ B *ᵥ y - y ⬝ᵥ B *ᵥ x := by
      rw [star_dotProduct_mulVec_ofReal_eq, Complex.im_sum]
      simp_rw [Complex.im_sum]
      simp only [x, y, dotProduct, Matrix.mulVec, Finset.mul_sum, sub_eq_add_neg,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him, hyx]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring

/-- **Quadratic-form characterization of $A + i B \ge 0$**: for real symmetric $A$ and real
skew-symmetric $B$, $A + i B$ is positive semidefinite if and only if
$\|\mathbf{w}^{\dagger} B \mathbf{w}\| \le \mathrm{Re}(\mathbf{w}^{\dagger} A \mathbf{w})$
for all $\mathbf{w}$. -/
theorem posSemidef_ofReal_add_I_smul_iff {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : Bᵀ = -B) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).PosSemidef ↔
      ∀ w : ι → ℂ, ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re := by
  have hHerm := isHermitian_ofReal_add_I_smul_skew hA hB
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hexpand : ∀ z : ι → ℂ,
      star z ⬝ᵥ (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) *ᵥ z =
      star z ⬝ᵥ A.map Complex.ofReal *ᵥ z +
        Complex.I * (star z ⬝ᵥ B.map Complex.ofReal *ᵥ z) := by
    intro z
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨fun ⟨_, hpos⟩ w ↦ ?_, fun hle ↦ ⟨hHerm, fun w ↦ ?_⟩⟩
  · set a : ℝ := (fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)
    have hq : star w ⬝ᵥ B.map Complex.ofReal *ᵥ w = ((2 * a : ℝ) : ℂ) * Complex.I :=
      dotProduct_mulVec_skew_complex hB w
    have hnorm : ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ = 2 * |a| := by
      rw [hq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, Nat.abs_ofNat]
    rw [hnorm]
    have h1_re : 0 ≤ (star w ⬝ᵥ
        (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) *ᵥ w).re :=
      (Complex.le_def.mp (hpos w)).1
    have h2_re : 0 ≤ (star (star w) ⬝ᵥ
        (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) *ᵥ star w).re :=
      (Complex.le_def.mp (hpos (star w))).1
    have hre_star : (star (star w) ⬝ᵥ A.map Complex.ofReal *ᵥ star w).re =
        (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re := by
      rw [re_dotProduct_mulVec_ofReal A, re_dotProduct_mulVec_ofReal A]
      simp [dotProduct, Matrix.mulVec]
    have hq_star : star (star w) ⬝ᵥ B.map Complex.ofReal *ᵥ star w =
        ((-(2 * a) : ℝ) : ℂ) * Complex.I := by
      rw [dotProduct_mulVec_skew_complex hB (star w)]
      have hxy : (fun i ↦ (star w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (star w i).im) = -a := by
        have hr : (fun i ↦ (star w i).re) = fun i ↦ (w i).re := by ext i; simp
        have hi : (fun i ↦ (star w i).im) = -(fun i ↦ (w i).im) := by ext i; simp
        rw [hr, hi, Matrix.mulVec_neg, dotProduct_neg]
      rw [hxy]
      push_cast
      ring
    rw [hexpand w, hq, Complex.add_re] at h1_re
    rw [hexpand (star w), hq_star, Complex.add_re, hre_star] at h2_re
    have hi1 : (Complex.I * (((2 * a : ℝ) : ℂ) * Complex.I)).re = -(2 * a) := by
      simp [Complex.mul_re]
    have hi2 : (Complex.I * (((-(2 * a) : ℝ) : ℂ) * Complex.I)).re = 2 * a := by
      simp [Complex.mul_re]
    rw [hi1] at h1_re
    rw [hi2] at h2_re
    rcases abs_choice a with ha | ha <;> rw [ha] <;> linarith
  · set a : ℝ := (fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)
    have hq : star w ⬝ᵥ B.map Complex.ofReal *ᵥ w = ((2 * a : ℝ) : ℂ) * Complex.I :=
      dotProduct_mulVec_skew_complex hB w
    have hnorm : ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ = 2 * |a| := by
      rw [hq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, Nat.abs_ofNat]
    have hle' := hle w
    rw [hnorm] at hle'
    have himA := im_dotProduct_mulVec_ofReal_symm hA w
    have hi1 : (Complex.I * (((2 * a : ℝ) : ℂ) * Complex.I)).re = -(2 * a) := by
      simp [Complex.mul_re]
    rw [Complex.le_def, hexpand w, hq]
    refine ⟨?_, ?_⟩
    · rw [Complex.add_re, hi1]
      have ha : 2 * a ≤ 2 * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) (by norm_num)
      have hle2 : 2 * a ≤ (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re := le_trans ha hle'
      simp only [Complex.zero_re]
      linarith only [hle2]
    · simp [himA, Complex.mul_im]

/-- Congruence identity $\mathbf{w}^{\dagger} (K M K^{\mathrm{T}}) \mathbf{w} =
(K^{\mathrm{T}} \mathbf{w})^{\dagger} M (K^{\mathrm{T}} \mathbf{w})$ for real matrices. -/
theorem quadForm_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (M : Matrix κ κ ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ (K * M * Kᵀ).map Complex.ofReal *ᵥ w =
      star (Kᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ M.map Complex.ofReal *ᵥ
        (Kᵀ.map Complex.ofReal *ᵥ w) := by
  have hmap : (K * M * Kᵀ).map Complex.ofReal =
      K.map Complex.ofReal * (M.map Complex.ofReal * Kᵀ.map Complex.ofReal) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  change star w ⬝ᵥ (K * M * Kᵀ).map Complex.ofReal *ᵥ w = _
  rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
  congr 1
  ext k
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- A pure imaginary skew-symmetric matrix $i B$ ($B^{\mathrm{T}} = -B$) is positive semidefinite
if and only if $B = 0$. -/
theorem eq_zero_of_I_smul_posSemidef {ι : Type*} [Finite ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B)
    (hpos : (Complex.I • B.map Complex.ofReal).PosSemidef) : B = 0 := by
  classical
  cases nonempty_fintype ι
  have h0 : ((0 : Matrix ι ι ℝ).map Complex.ofReal +
      Complex.I • B.map Complex.ofReal).PosSemidef := by
    have hz : (0 : Matrix ι ι ℝ).map Complex.ofReal = 0 := by ext i j; simp
    simpa [hz] using hpos
  have hle := (posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_zero hB).mp h0
  ext i j
  let w : ι → ℂ := fun k ↦
    Complex.ofReal (if k = i then (1 : ℝ) else 0) +
      Complex.ofReal (if k = j then (1 : ℝ) else 0) * Complex.I
  have hw := hle w
  have hre0 : (star w ⬝ᵥ (0 : Matrix ι ι ℝ).map Complex.ofReal *ᵥ w).re = 0 := by
    rw [re_dotProduct_mulVec_ofReal]; simp
  rw [hre0, norm_le_zero_iff, dotProduct_mulVec_skew_complex hB] at hw
  have him : ((((2 * ((fun k ↦ (w k).re) ⬝ᵥ B *ᵥ (fun k ↦ (w k).im)) : ℝ) : ℂ) *
      Complex.I)).im = 0 := by
    rw [hw]; simp
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero] at him
  have hre_eq : (fun k ↦ (w k).re) = fun k ↦ if k = i then (1 : ℝ) else 0 := by
    ext k; simp [w]
  have him_eq : (fun k ↦ (w k).im) = fun k ↦ if k = j then (1 : ℝ) else 0 := by
    ext k; simp [w]
  have hval : (fun k ↦ (w k).re) ⬝ᵥ B *ᵥ (fun k ↦ (w k).im) = B i j := by
    rw [hre_eq, him_eq]
    simp [dotProduct, Matrix.mulVec]
  rw [hval] at him
  simp only [Matrix.zero_apply]
  linarith

/-- Reindexing a real matrix by an equivalence preserves the real part of its complex sesquilinear
form. -/
theorem re_dotProduct_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ κ ℝ) (e : ι ≃ κ) (w : ι → ℂ) :
    (star w ⬝ᵥ (A.submatrix e e).map Complex.ofReal *ᵥ w).re =
      (star (w ∘ e.symm) ⬝ᵥ A.map Complex.ofReal *ᵥ (w ∘ e.symm)).re := by
  rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply,
    Finset.mul_sum]
  congr 1
  · rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    simp
  · rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    simp

end HermitianHelpers

section GaussianStates

/-- Characteristic function of a Gaussian state with covariance matrix `Γ` and displacement `d`:
$\chi_\rho(z) = \exp(-\frac{1}{4} z^{\mathrm{T}}\Gamma z + i\mathbf{d}^{\mathrm{T}}z)$. -/
noncomputable def gaussianCharFun {μ : Type*} [Fintype μ]
    (Γ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (d z : μ × Fin 2 → ℝ) : ℂ :=
  Complex.exp (((-(1 / 4 : ℝ) * (z ⬝ᵥ Γ *ᵥ z) : ℝ) : ℂ) + ((d ⬝ᵥ z : ℝ) : ℂ) * Complex.I)

theorem gaussianCharFun_def {μ : Type*} [Fintype μ]
    (Γ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (d z : μ × Fin 2 → ℝ) :
    gaussianCharFun Γ d z =
      Complex.exp (((-(1 / 4 : ℝ) * (z ⬝ᵥ Γ *ᵥ z) : ℝ) : ℂ) +
        ((d ⬝ᵥ z : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Multi-mode continuous-variable bosonic Gaussian quantum state $\rho(\Gamma, \mathbf{d})$ on
mode index type `μ`, characterized by its symmetric covariance matrix $\Gamma$ and mean
displacement vector $\mathbf{d}$ satisfying the Robertson–Schrödinger uncertainty relation
$\Gamma + i\Omega_\mu \ge 0$. -/
@[ext]
structure GaussianState (μ : Type*) [Fintype μ] [DecidableEq μ] where
  /-- Phase-space covariance matrix $\Gamma$. -/
  cov : Matrix (μ × Fin 2) (μ × Fin 2) ℝ
  /-- Mean displacement vector $\mathbf{d}$. -/
  mean : μ × Fin 2 → ℝ
  /-- Symmetry $\Gamma = \Gamma^{\mathrm{T}}$. -/
  isSymm : cov.IsSymm
  /-- Robertson–Schrödinger uncertainty relation $\Gamma + i\Omega_\mu \ge 0$. -/
  uncertainty : (cov.map Complex.ofReal + Complex.I • (sympForm μ).map Complex.ofReal).PosSemidef

/-- Characteristic function $\chi_\rho(z) = \mathrm{tr}(\rho W(z))$ of a Gaussian state. -/
noncomputable def GaussianState.charFun {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) (z : μ × Fin 2 → ℝ) : ℂ :=
  gaussianCharFun ρ.cov ρ.mean z

theorem GaussianState.charFun_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) (z : μ × Fin 2 → ℝ) :
    ρ.charFun z = gaussianCharFun ρ.cov ρ.mean z := by
  rfl

@[simp]
theorem GaussianState.charFun_zero {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) : ρ.charFun 0 = 1 := by
  simp [GaussianState.charFun, gaussianCharFun]

@[simp]
theorem GaussianState.charFun_neg {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) (z : μ × Fin 2 → ℝ) :
    ρ.charFun (-z) = star (ρ.charFun z) := by
  simp only [GaussianState.charFun, gaussianCharFun, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  have h1 : (-z) ⬝ᵥ ρ.cov *ᵥ (-z) = z ⬝ᵥ ρ.cov *ᵥ z := by
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have h2 : ρ.mean ⬝ᵥ (-z) = -(ρ.mean ⬝ᵥ z) := dotProduct_neg _ _
  rw [h1, h2]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Every Gaussian covariance matrix $\Gamma$ is strictly positive definite ($\Gamma > 0$). -/
theorem GaussianState.cov_posDef {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) : ρ.cov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨ρ.isSymm, fun x hx ↦ ?_⟩
  have hle := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose μ)).mp ρ.uncertainty
  set y : μ × Fin 2 → ℝ := sympForm μ *ᵥ x
  have hxy : x ⬝ᵥ sympForm μ *ᵥ y = -(x ⬝ᵥ x) := by
    change x ⬝ᵥ sympForm μ *ᵥ (sympForm μ *ᵥ x) = -(x ⬝ᵥ x)
    rw [Matrix.mulVec_mulVec, sympForm_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
      dotProduct_neg]
  have hquad : ∀ t : ℝ, 0 ≤ x ⬝ᵥ ρ.cov *ᵥ x + 2 * (x ⬝ᵥ x) * t +
      (y ⬝ᵥ ρ.cov *ᵥ y) * t ^ 2 := by
    intro t
    let w : μ × Fin 2 → ℂ := fun i ↦ ((x i : ℝ) : ℂ) + ((t * y i : ℝ) : ℂ) * Complex.I
    have hre_w : (fun i ↦ (w i).re) = x := by ext i; simp [w]
    have him_w : (fun i ↦ (w i).im) = t • y := by ext i; simp [w]
    have hre := re_dotProduct_mulVec_ofReal ρ.cov w
    rw [hre_w, him_w, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at hre
    have hskew := dotProduct_mulVec_skew_complex (sympForm_transpose μ) w
    rw [hre_w, him_w, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hxy] at hskew
    have hnorm : ‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖ = 2 * |t| * (x ⬝ᵥ x) := by
      rw [hskew]
      have hxx_nn : 0 ≤ x ⬝ᵥ x := real_dotProduct_self_nonneg x
      have habs : |t * -(x ⬝ᵥ x)| = |t| * (x ⬝ᵥ x) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hxx_nn]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        Nat.abs_ofNat, habs, mul_assoc]
    have hwt := hle w
    rw [hnorm, hre] at hwt
    have h1 : -(2 * (x ⬝ᵥ x) * t) ≤ 2 * |t| * (x ⬝ᵥ x) := by
      nlinarith [neg_le_abs t, real_dotProduct_self_nonneg x]
    linarith
  set a : ℝ := x ⬝ᵥ ρ.cov *ᵥ x
  set b : ℝ := x ⬝ᵥ x
  set c : ℝ := y ⬝ᵥ ρ.cov *ᵥ y
  have hb_pos : 0 < b := real_dotProduct_self_pos hx
  have hc_nn : 0 ≤ c := by
    by_contra hc_lt
    push Not at hc_lt
    have hnc_pos : 0 < -c := neg_pos.mpr hc_lt
    set t0 : ℝ := Real.sqrt ((|a| + 1) / (-c))
    have ht0_sq : t0 ^ 2 = (|a| + 1) / (-c) :=
      Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hnc_pos))
    have hsum : 0 ≤ 2 * a + 2 * c * t0 ^ 2 := by
      have hp := hquad t0
      have hn := hquad (-t0)
      linarith
    have hcalc : c * t0 ^ 2 = -(|a| + 1) := by
      rw [ht0_sq]
      have hc_ne : -c ≠ 0 := ne_of_gt hnc_pos
      calc c * ((|a| + 1) / -c) = -((-c) * ((|a| + 1) / -c)) := by ring
        _ = -(|a| + 1) := by rw [mul_div_cancel₀ _ hc_ne]
    linarith [le_abs_self a]
  have hq := hquad (-b / (c + 1))
  have hc1_pos : 0 < c + 1 := by linarith
  have hid : a + 2 * b * (-b / (c + 1)) + c * (-b / (c + 1)) ^ 2 =
      a - b ^ 2 * (c + 2) / (c + 1) ^ 2 := by
    field_simp
    ring
  rw [hid] at hq
  have hpos_term : 0 < b ^ 2 * (c + 2) / (c + 1) ^ 2 := by positivity
  change 0 < a
  linarith

/-- Every Gaussian covariance matrix $\Gamma$ is positive semidefinite ($\Gamma \ge 0$). -/
theorem GaussianState.cov_posSemidef {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) : ρ.cov.PosSemidef :=
  ρ.cov_posDef.posSemidef

/-- The characteristic function of any Gaussian state is bounded in norm by $1$. -/
theorem GaussianState.norm_charFun_le_one {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) (z : μ × Fin 2 → ℝ) : ‖ρ.charFun z‖ ≤ 1 := by
  rw [GaussianState.charFun, gaussianCharFun, Complex.norm_exp]
  have hq : 0 ≤ z ⬝ᵥ ρ.cov *ᵥ z := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.cov_posSemidef).2 z
    simpa only [star_trivial] using h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]
  rw [Real.exp_le_one_iff]
  linarith

/-- Coherent / displaced vacuum state $\rho(I_{2N}, \mathbf{d})$ on mode set `μ`. -/
def GaussianState.displacedVacuum (μ : Type*) [Fintype μ] [DecidableEq μ]
    (d : μ × Fin 2 → ℝ) : GaussianState μ where
  cov := 1
  mean := d
  isSymm := Matrix.isSymm_one
  uncertainty := by
    rw [posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_one (sympForm_transpose μ)]
    intro w
    have hq := dotProduct_mulVec_skew_complex (sympForm_transpose μ) w
    set x : μ × Fin 2 → ℝ := fun i ↦ (w i).re
    set y : μ × Fin 2 → ℝ := fun i ↦ (w i).im
    have hre : (star w ⬝ᵥ (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ).map Complex.ofReal *ᵥ w).re =
        x ⬝ᵥ x + y ⬝ᵥ y := by
      rw [re_dotProduct_mulVec_ofReal 1 w]
      simp [x, y]
    have hjy : (sympForm μ *ᵥ y) ⬝ᵥ (sympForm μ *ᵥ y) = y ⬝ᵥ y := by
      rw [real_dotProduct_mulVec_comm, sympForm_transpose, Matrix.neg_mulVec, dotProduct_neg,
        Matrix.mulVec_mulVec, sympForm_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
        dotProduct_neg, neg_neg]
    have hcs : 2 * |x ⬝ᵥ sympForm μ *ᵥ y| ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
      have hpos : 0 ≤ (x - sympForm μ *ᵥ y) ⬝ᵥ (x - sympForm μ *ᵥ y) :=
        real_dotProduct_self_nonneg _
      have hneg : 0 ≤ (x + sympForm μ *ᵥ y) ⬝ᵥ (x + sympForm μ *ᵥ y) :=
        real_dotProduct_self_nonneg _
      have hexp1 : (x - sympForm μ *ᵥ y) ⬝ᵥ (x - sympForm μ *ᵥ y) =
          x ⬝ᵥ x + y ⬝ᵥ y - 2 * (x ⬝ᵥ sympForm μ *ᵥ y) := by
        simp only [sub_dotProduct, dotProduct_sub, hjy]
        rw [dotProduct_comm (sympForm μ *ᵥ y) x]
        ring
      have hexp2 : (x + sympForm μ *ᵥ y) ⬝ᵥ (x + sympForm μ *ᵥ y) =
          x ⬝ᵥ x + y ⬝ᵥ y + 2 * (x ⬝ᵥ sympForm μ *ᵥ y) := by
        simp only [add_dotProduct, dotProduct_add, hjy]
        rw [dotProduct_comm (sympForm μ *ᵥ y) x]
        ring
      rcases abs_choice (x ⬝ᵥ sympForm μ *ᵥ y) with ha | ha <;> rw [ha] <;> linarith
    rw [hre, hq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, Nat.abs_ofNat]
    exact hcs

@[simp]
theorem GaussianState.displacedVacuum_cov (μ : Type*) [Fintype μ] [DecidableEq μ]
    (d : μ × Fin 2 → ℝ) : (GaussianState.displacedVacuum μ d).cov = 1 := by
  rfl

@[simp]
theorem GaussianState.displacedVacuum_mean (μ : Type*) [Fintype μ] [DecidableEq μ]
    (d : μ × Fin 2 → ℝ) : (GaussianState.displacedVacuum μ d).mean = d := by
  rfl

/-- Multi-mode vacuum state $\rho(I_{2N}, 0)$ on mode set `μ`. -/
def GaussianState.vacuum (μ : Type*) [Fintype μ] [DecidableEq μ] : GaussianState μ :=
  GaussianState.displacedVacuum μ 0

theorem GaussianState.vacuum_def (μ : Type*) [Fintype μ] [DecidableEq μ] :
    GaussianState.vacuum μ = GaussianState.displacedVacuum μ 0 := by
  rfl

@[simp]
theorem GaussianState.vacuum_cov (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianState.vacuum μ).cov = 1 := by
  rfl

@[simp]
theorem GaussianState.vacuum_mean (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianState.vacuum μ).mean = 0 := by
  rfl

/-- Tensor product state $\rho_A \otimes \rho_B$ of two Gaussian states on mode sets `μ` and `ν`. -/
def GaussianState.prod {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρA : GaussianState μ) (ρB : GaussianState ν) : GaussianState (μ ⊕ ν) where
  cov := (Matrix.fromBlocks ρA.cov 0 0 ρB.cov).submatrix
    (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)
  mean := Sum.elim ρA.mean ρB.mean ∘ bipartitePhaseEquiv μ ν
  isSymm := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩
    · simpa [bipartitePhaseEquiv] using ρA.isSymm.apply (i, a) (j, b)
    · simp [bipartitePhaseEquiv]
    · simp [bipartitePhaseEquiv]
    · simpa [bipartitePhaseEquiv] using ρB.isSymm.apply (i, a) (j, b)
  uncertainty := by
    have hA := (posSemidef_ofReal_add_I_smul_iff ρA.isSymm (sympForm_transpose μ)).mp
      ρA.uncertainty
    have hB := (posSemidef_ofReal_add_I_smul_iff ρB.isSymm (sympForm_transpose ν)).mp
      ρB.uncertainty
    have hSymm : ((Matrix.fromBlocks ρA.cov 0 0 ρB.cov).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)).IsSymm := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩
      · simpa [bipartitePhaseEquiv] using ρA.isSymm.apply (i, a) (j, b)
      · simp [bipartitePhaseEquiv]
      · simp [bipartitePhaseEquiv]
      · simpa [bipartitePhaseEquiv] using ρB.isSymm.apply (i, a) (j, b)
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (sympForm_transpose (μ ⊕ ν))]
    intro w
    let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
    let wB : ν × Fin 2 → ℂ := fun p ↦ w (Sum.inr p.1, p.2)
    have hre : (star w ⬝ᵥ ((Matrix.fromBlocks ρA.cov 0 0 ρB.cov).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)).map Complex.ofReal *ᵥ w).re =
        (star wA ⬝ᵥ ρA.cov.map Complex.ofReal *ᵥ wA).re +
        (star wB ⬝ᵥ ρB.cov.map Complex.ofReal *ᵥ wB).re := by
      rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
      simp [wA, wB, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Finset.sum_add_distrib]
      ring
    have him : star w ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ w =
        star wA ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ wA +
        star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB := by
      rw [dotProduct_mulVec_skew_complex (sympForm_transpose _),
        dotProduct_mulVec_skew_complex (sympForm_transpose _),
        dotProduct_mulVec_skew_complex (sympForm_transpose _)]
      have hs : (fun i ↦ (w i).re) ⬝ᵥ sympForm (μ ⊕ ν) *ᵥ (fun i ↦ (w i).im) =
          (fun i ↦ (wA i).re) ⬝ᵥ sympForm μ *ᵥ (fun i ↦ (wA i).im) +
          (fun i ↦ (wB i).re) ⬝ᵥ sympForm ν *ᵥ (fun i ↦ (wB i).im) := by
        simp [wA, wB, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
          Finset.sum_add_distrib]
        ring
      rw [hs]
      push_cast
      ring
    rw [hre, him]
    exact (norm_add_le _ _).trans (add_le_add (hA wA) (hB wB))

@[simp]
theorem GaussianState.prod_cov {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρA : GaussianState μ) (ρB : GaussianState ν) :
    (ρA.prod ρB).cov = (Matrix.fromBlocks ρA.cov 0 0 ρB.cov).submatrix
      (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
  rfl

@[simp]
theorem GaussianState.prod_mean {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρA : GaussianState μ) (ρB : GaussianState ν) :
    (ρA.prod ρB).mean = Sum.elim ρA.mean ρB.mean ∘ bipartitePhaseEquiv μ ν := by
  rfl

/-- Swap the two subsystems of a bipartite Gaussian state on `μ ⊕ ν`. -/
def GaussianState.swap {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (ρ : GaussianState (μ ⊕ ν)) : GaussianState (ν ⊕ μ) where
  cov := ρ.cov.submatrix (Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _))
    (Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _))
  mean := ρ.mean ∘ Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _)
  isSymm := by
    ext p q
    exact ρ.isSymm.apply _ _
  uncertainty := by
    let e : (ν ⊕ μ) × Fin 2 ≃ (μ ⊕ ν) × Fin 2 :=
      Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _)
    have hSymm : (ρ.cov.submatrix e e).IsSymm := by ext p q; exact ρ.isSymm.apply _ _
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (sympForm_transpose (ν ⊕ μ))]
    have h0 := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm
      (sympForm_transpose (μ ⊕ ν))).mp ρ.uncertainty
    intro w
    have hre : (star w ⬝ᵥ (ρ.cov.submatrix e e).map Complex.ofReal *ᵥ w).re =
        (star (w ∘ e.symm) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ (w ∘ e.symm)).re :=
      re_dotProduct_submatrix_equiv ρ.cov e w
    have him : star w ⬝ᵥ (sympForm (ν ⊕ μ)).map Complex.ofReal *ᵥ w =
        star (w ∘ e.symm) ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ (w ∘ e.symm) := by
      rw [dotProduct_mulVec_skew_complex (sympForm_transpose _),
        dotProduct_mulVec_skew_complex (sympForm_transpose _)]
      congr 2
      simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
      congr 1
      refine (Equiv.sum_comp e.symm
        (fun x ↦ (w x).re * ∑ y, sympForm (ν ⊕ μ) x y * (w y).im)).symm.trans ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      refine (Equiv.sum_comp e.symm
        (fun y ↦ sympForm (ν ⊕ μ) (e.symm x) y * (w y).im)).symm.trans ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      rcases x with ⟨i | i, a⟩ <;> rcases y with ⟨j | j, b⟩ <;> simp [e, sympForm_apply]
    rw [hre, him]
    exact h0 (w ∘ e.symm)

@[simp]
theorem GaussianState.swap_cov {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.swap.cov = ρ.cov.submatrix (Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _))
      (Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _)) := by
  rfl

@[simp]
theorem GaussianState.swap_mean {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.swap.mean = ρ.mean ∘ Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _) := by
  rfl

@[simp]
theorem GaussianState.swap_swap {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (ρ : GaussianState (μ ⊕ ν)) :
    ρ.swap.swap = ρ := by
  ext p q
  · rcases p with ⟨i | i, a⟩ <;> rcases q with ⟨j | j, b⟩ <;> rfl
  · rcases p with ⟨i | i, a⟩ <;> rfl

private lemma sum_ite_fst_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (c : ℝ) (f : α → ℝ) :
    (∑ x : α, (if a = x then c else 0) * f x) = c * f a := by
  have hs : (∑ x : α, (if a = x then c else 0) * f x) =
      ∑ x : α, if a = x then c * f x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases h : a = x <;> simp [h]
  rw [hs]
  simp

/-- Multi-pair two-mode squeezed Gaussian pure state $|\psi_r\rangle\langle\psi_r| =
(|\varphi_r\rangle\langle\varphi_r|)^{\otimes \mu}$ on `μ ⊕ μ` with squeezing parameter
$r \in \mathbb{R}$. -/
noncomputable def GaussianState.twoModeSqueezed (μ : Type*) [Fintype μ] [DecidableEq μ]
    (r : ℝ) : GaussianState (μ ⊕ μ) where
  cov := (Matrix.fromBlocks (Real.cosh (2 * r) • (1 : Matrix (μ × Fin 2) _ ℝ))
      (Real.sinh (2 * r) • timeRev μ) (Real.sinh (2 * r) • timeRev μ)
      (Real.cosh (2 * r) • (1 : Matrix (μ × Fin 2) _ ℝ))).submatrix
    (bipartitePhaseEquiv μ μ) (bipartitePhaseEquiv μ μ)
  mean := 0
  isSymm := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases a <;> fin_cases b <;>
      simp [bipartitePhaseEquiv, Matrix.one_apply, eq_comm]
  uncertainty := by
    let Γ := (Matrix.fromBlocks (Real.cosh (2 * r) • (1 : Matrix (μ × Fin 2) _ ℝ))
        (Real.sinh (2 * r) • timeRev μ) (Real.sinh (2 * r) • timeRev μ)
        (Real.cosh (2 * r) • (1 : Matrix (μ × Fin 2) _ ℝ))).submatrix
      (bipartitePhaseEquiv μ μ) (bipartitePhaseEquiv μ μ)
    have hSymm : Γ.IsSymm := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases a <;> fin_cases b <;>
        simp [Γ, bipartitePhaseEquiv, Matrix.one_apply, eq_comm]
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (sympForm_transpose (μ ⊕ μ))]
    intro w
    set c : ℝ := Real.cosh r
    set s : ℝ := Real.sinh r
    have hc2 : Real.cosh (2 * r) = c ^ 2 + s ^ 2 := by
      have h1 := Real.cosh_two_mul r
      have h2 := Real.cosh_sq_sub_sinh_sq r
      linarith
    have hs2 : Real.sinh (2 * r) = 2 * c * s := by
      rw [Real.sinh_two_mul r]; ring
    have hmode : ∀ k : μ,
        2 * |(w (Sum.inl k, 0)).re * (w (Sum.inl k, 1)).im -
          (w (Sum.inl k, 1)).re * (w (Sum.inl k, 0)).im +
          ((w (Sum.inr k, 0)).re * (w (Sum.inr k, 1)).im -
          (w (Sum.inr k, 1)).re * (w (Sum.inr k, 0)).im)| ≤
        (c ^ 2 + s ^ 2) * ((w (Sum.inl k, 0)).re ^ 2 + (w (Sum.inl k, 0)).im ^ 2 +
          (w (Sum.inl k, 1)).re ^ 2 + (w (Sum.inl k, 1)).im ^ 2 +
          (w (Sum.inr k, 0)).re ^ 2 + (w (Sum.inr k, 0)).im ^ 2 +
          (w (Sum.inr k, 1)).re ^ 2 + (w (Sum.inr k, 1)).im ^ 2) +
        2 * (2 * c * s) * ((w (Sum.inl k, 0)).re * (w (Sum.inr k, 0)).re +
          (w (Sum.inl k, 0)).im * (w (Sum.inr k, 0)).im -
          ((w (Sum.inl k, 1)).re * (w (Sum.inr k, 1)).re +
          (w (Sum.inl k, 1)).im * (w (Sum.inr k, 1)).im)) := by
      intro k
      set x0 := (w (Sum.inl k, 0)).re
      set y0 := (w (Sum.inl k, 0)).im
      set x1 := (w (Sum.inl k, 1)).re
      set y1 := (w (Sum.inl k, 1)).im
      set u0 := (w (Sum.inr k, 0)).re
      set v0 := (w (Sum.inr k, 0)).im
      set u1 := (w (Sum.inr k, 1)).re
      set v1 := (w (Sum.inr k, 1)).im
      have hid1 : (c ^ 2 + s ^ 2) * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 +
          u0 ^ 2 + v0 ^ 2 + u1 ^ 2 + v1 ^ 2) +
          2 * (2 * c * s) * (x0 * u0 + y0 * v0 - (x1 * u1 + y1 * v1)) +
          2 * (c ^ 2 - s ^ 2) * (x0 * y1 - x1 * y0 + (u0 * v1 - u1 * v0)) =
          (c * x0 + s * u0 + c * y1 - s * v1) ^ 2 +
          (c * y0 + s * v0 - c * x1 + s * u1) ^ 2 +
          (s * x0 + c * u0 - s * y1 + c * v1) ^ 2 +
          (s * y0 + c * v0 + s * x1 - c * u1) ^ 2 := by ring
      have hid2 : (c ^ 2 + s ^ 2) * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 +
          u0 ^ 2 + v0 ^ 2 + u1 ^ 2 + v1 ^ 2) +
          2 * (2 * c * s) * (x0 * u0 + y0 * v0 - (x1 * u1 + y1 * v1)) -
          2 * (c ^ 2 - s ^ 2) * (x0 * y1 - x1 * y0 + (u0 * v1 - u1 * v0)) =
          (c * x0 + s * u0 - c * y1 + s * v1) ^ 2 +
          (c * y0 + s * v0 + c * x1 - s * u1) ^ 2 +
          (s * x0 + c * u0 + s * y1 - c * v1) ^ 2 +
          (s * y0 + c * v0 - s * x1 + c * u1) ^ 2 := by ring
      have hcs1 : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
      rw [hcs1, mul_one] at hid1 hid2
      rcases abs_choice (x0 * y1 - x1 * y0 + (u0 * v1 - u1 * v0)) with h | h <;> rw [h]
      · have hpos : 0 ≤ (c * x0 + s * u0 - c * y1 + s * v1) ^ 2 +
            (c * y0 + s * v0 + c * x1 - s * u1) ^ 2 +
            (s * x0 + c * u0 + s * y1 - c * v1) ^ 2 +
            (s * y0 + c * v0 - s * x1 + c * u1) ^ 2 := by positivity
        linarith only [hid2, hpos]
      · have hpos : 0 ≤ (c * x0 + s * u0 + c * y1 - s * v1) ^ 2 +
            (c * y0 + s * v0 - c * x1 + s * u1) ^ 2 +
            (s * x0 + c * u0 - s * y1 + c * v1) ^ 2 +
            (s * y0 + c * v0 + s * x1 - c * u1) ^ 2 := by positivity
        linarith only [hid1, hpos]
    have hnorm : ‖star w ⬝ᵥ (sympForm (μ ⊕ μ)).map Complex.ofReal *ᵥ w‖ =
        2 * |(fun i ↦ (w i).re) ⬝ᵥ sympForm (μ ⊕ μ) *ᵥ (fun i ↦ (w i).im)| := by
      rw [dotProduct_mulVec_skew_complex (sympForm_transpose (μ ⊕ μ)), norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
    have hmul_symp : ∀ u : (μ ⊕ μ) × Fin 2 → ℝ, ∀ p : (μ ⊕ μ) × Fin 2,
        (sympForm (μ ⊕ μ) *ᵥ u) p =
          if p.2 = 0 then u (p.1, 1) else -u (p.1, 0) := by
      intro u ⟨p1, p2⟩
      revert p2
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [Fin.isValue, ↓reduceIte, sympForm_apply, omegaBlock_apply, Fin.sum_univ_two,
          and_true, and_false, zero_ne_one, ite_self, zero_mul, zero_add]
        exact sum_ite_fst_eq p1 1 (fun x ↦ u (x, 1)) |>.trans (one_mul _)
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, sympForm_apply, omegaBlock_apply,
          Fin.sum_univ_two, and_true, and_false, ite_self, zero_mul, add_zero]
        exact sum_ite_fst_eq p1 (-1) (fun x ↦ u (x, 0)) |>.trans (neg_one_mul _)
    have hsum_skew : (fun i ↦ (w i).re) ⬝ᵥ sympForm (μ ⊕ μ) *ᵥ (fun i ↦ (w i).im) =
        ∑ k : μ, ((w (Sum.inl k, 0)).re * (w (Sum.inl k, 1)).im -
          (w (Sum.inl k, 1)).re * (w (Sum.inl k, 0)).im +
          ((w (Sum.inr k, 0)).re * (w (Sum.inr k, 1)).im -
          (w (Sum.inr k, 1)).re * (w (Sum.inr k, 0)).im)) := by
      rw [dotProduct]
      simp_rw [hmul_symp]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
      ring
    have hmul_Γ : ∀ u : (μ ⊕ μ) × Fin 2 → ℝ, ∀ k : μ,
        (Γ *ᵥ u) (Sum.inl k, 0) = (c ^ 2 + s ^ 2) * u (Sum.inl k, 0) +
          (2 * c * s) * u (Sum.inr k, 0) ∧
        (Γ *ᵥ u) (Sum.inl k, 1) = (c ^ 2 + s ^ 2) * u (Sum.inl k, 1) -
          (2 * c * s) * u (Sum.inr k, 1) ∧
        (Γ *ᵥ u) (Sum.inr k, 0) = (2 * c * s) * u (Sum.inl k, 0) +
          (c ^ 2 + s ^ 2) * u (Sum.inr k, 0) ∧
        (Γ *ᵥ u) (Sum.inr k, 1) = -(2 * c * s) * u (Sum.inl k, 1) +
          (c ^ 2 + s ^ 2) * u (Sum.inr k, 1) := by
      intro u k
      have hentry : ∀ p q : (μ ⊕ μ) × Fin 2, Γ p q = match p, q with
          | (Sum.inl i, a), (Sum.inl j, b) => if i = j ∧ a = b then c ^ 2 + s ^ 2 else 0
          | (Sum.inl i, a), (Sum.inr j, b) =>
              if i = j then (2 * c * s) * sigmaBlock a b else 0
          | (Sum.inr i, a), (Sum.inl j, b) =>
              if i = j then (2 * c * s) * sigmaBlock a b else 0
          | (Sum.inr i, a), (Sum.inr j, b) => if i = j ∧ a = b then c ^ 2 + s ^ 2 else 0 := by
        rintro ⟨i | i, a⟩ ⟨j | j, b⟩ <;>
          simp [Γ, hc2, hs2, Matrix.one_apply, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [Matrix.mulVec, dotProduct]
        simp_rw [hentry]
        rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
        simp only [Fin.sum_univ_two, Fin.isValue, sigmaBlock_apply, and_self, and_false,
          and_true, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero, mul_neg,
          neg_mul, sub_eq_add_neg, zero_mul, add_zero, zero_add, Finset.sum_add_distrib,
          sum_ite_fst_eq]
    have hsum_re : (star w ⬝ᵥ Γ.map Complex.ofReal *ᵥ w).re =
        ∑ k : μ, ((c ^ 2 + s ^ 2) * ((w (Sum.inl k, 0)).re ^ 2 + (w (Sum.inl k, 0)).im ^ 2 +
          (w (Sum.inl k, 1)).re ^ 2 + (w (Sum.inl k, 1)).im ^ 2 +
          (w (Sum.inr k, 0)).re ^ 2 + (w (Sum.inr k, 0)).im ^ 2 +
          (w (Sum.inr k, 1)).re ^ 2 + (w (Sum.inr k, 1)).im ^ 2) +
        2 * (2 * c * s) * ((w (Sum.inl k, 0)).re * (w (Sum.inr k, 0)).re +
          (w (Sum.inl k, 0)).im * (w (Sum.inr k, 0)).im -
          ((w (Sum.inl k, 1)).re * (w (Sum.inr k, 1)).re +
          (w (Sum.inl k, 1)).im * (w (Sum.inr k, 1)).im))) := by
      rw [re_dotProduct_mulVec_ofReal]
      simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hmul_Γ (fun i ↦ (w i).re) k
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hmul_Γ (fun i ↦ (w i).im) k
      rw [hr1, hr2, hr3, hr4, hi1, hi2, hi3, hi4]
      ring
    rw [hnorm, hsum_skew, hsum_re]
    calc 2 * |∑ k : μ, _|
        ≤ 2 * ∑ k : μ, |(w (Sum.inl k, 0)).re * (w (Sum.inl k, 1)).im -
            (w (Sum.inl k, 1)).re * (w (Sum.inl k, 0)).im +
            ((w (Sum.inr k, 0)).re * (w (Sum.inr k, 1)).im -
            (w (Sum.inr k, 1)).re * (w (Sum.inr k, 0)).im)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : μ, 2 * |(w (Sum.inl k, 0)).re * (w (Sum.inl k, 1)).im -
            (w (Sum.inl k, 1)).re * (w (Sum.inl k, 0)).im +
            ((w (Sum.inr k, 0)).re * (w (Sum.inr k, 1)).im -
            (w (Sum.inr k, 1)).re * (w (Sum.inr k, 0)).im)| := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hmode k

@[simp]
theorem GaussianState.twoModeSqueezed_cov (μ : Type*) [Fintype μ] [DecidableEq μ] (r : ℝ) :
    (GaussianState.twoModeSqueezed μ r).cov =
      (Matrix.fromBlocks (Real.cosh (2 * r) • (1 : Matrix (μ × Fin 2) _ ℝ))
        (Real.sinh (2 * r) • timeRev μ) (Real.sinh (2 * r) • timeRev μ)
        (Real.cosh (2 * r) • (1 : Matrix (μ × Fin 2) _ ℝ))).submatrix
      (bipartitePhaseEquiv μ μ) (bipartitePhaseEquiv μ μ) := by
  rfl

@[simp]
theorem GaussianState.twoModeSqueezed_mean (μ : Type*) [Fintype μ] [DecidableEq μ] (r : ℝ) :
    (GaussianState.twoModeSqueezed μ r).mean = 0 := by
  rfl

end GaussianStates

end QuantumInformation
