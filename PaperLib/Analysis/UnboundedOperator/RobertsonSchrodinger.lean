/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

import Mathlib.Data.Matrix.Basic

/-!
# Unbounded Robertson–Schrödinger Uncertainty Inequality and Operator Correlation

General operator-theoretic formulation of quantum moments, commutator scale, the
Robertson–Schrödinger and Heisenberg uncertainty inequalities, and the correlation/cosine
uncertainty bound for formally self-adjoint (and self-adjoint) unbounded partial linear operators
`A B : H →ₗ.[ℂ] H` over an arbitrary complex inner product space `H`.

## Main declarations

* `LinearPMap.opExpectation`, `LinearPMap.opCenteredApply`, `LinearPMap.opVariance`,
  `LinearPMap.opStd`: real expectation $\langle A \rangle_\psi$, centered deviation vector
  $\Delta_\psi A\,\psi$, operator variance $(\Delta_\psi A)^2$, and dispersion $\Delta_\psi A$.
* `LinearPMap.opCovariance`, `LinearPMap.commutatorApply`, `LinearPMap.commutatorScale`,
  `LinearPMap.opCovariance_eq_anticommutator`, `LinearPMap.norm_sq_inner_opCenteredApply_eq`:
  symmetrized operator covariance, commutator action and scale, anticommutator bridge, and complex
  deviation inner-product decomposition.
* `LinearPMap.robertson_schrodinger_uncertainty`,
  `LinearPMap.robertson_schrodinger_uncertainty_of_isSelfAdjoint`,
  `LinearPMap.heisenberg_variance_uncertainty`, `LinearPMap.heisenberg_uncertainty`:
  unbounded Robertson–Schrödinger and Heisenberg uncertainty inequalities.
* `LinearPMap.opCorrelation`, `LinearPMap.abs_opCorrelation_le_one`,
  `LinearPMap.opCorrelation_mem_Icc`, `LinearPMap.robertson_schrodinger_cosine`:
  operator correlation $\rho_\psi(A, B) \in [-1, 1]$ and cosine Robertson–Schrödinger inequality.
* `LinearPMap.exists_robertson_schrodinger_eq_with_nonzero_cov_fin_two`,
  `LinearPMap.exists_not_robertson_schrodinger_of_not_isFormalAdjoint`:
  nontrivial equality and hypothesis-sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Dong-Xiao Zhang, Hu Lou, Jun-Jie Zhang, Jun Zhu, Deyu Meng, *Neural Uncertainty Principle: A
  Unified View of Adversarial Fragility and LLM Hallucination*, arXiv:2603.19562 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### 1. Expectation, Dispersion, and Symmetrized Covariance -/

section Moments

/-- The real quantum expectation value $\langle A \rangle_\psi = \mathrm{Re}\langle \psi,
A\psi \rangle_{\mathbb{C}}$ of a partial linear operator $A : H \to_{\mathbb{C}} H$ at
$\psi \in D(A)$. -/
def opExpectation (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) : ℝ :=
  (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re

lemma opExpectation_def (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    A.opExpectation ψ hψ = (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).re := by
  rfl

/-- For a formally self-adjoint operator $A$, $\langle \psi, A\psi \rangle_{\mathbb{C}}$ is real
and equals `A.opExpectation ψ hψ`. -/
theorem coe_opExpectation_eq_inner_of_isFormalAdjoint {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (ψ : H) (hψ : ψ ∈ A.domain) :
    (A.opExpectation ψ hψ : ℂ) = ⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ := by
  have him : (⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ).im = 0 := hA.im_inner_self_apply ⟨ψ, hψ⟩
  apply Complex.ext
  · simp [opExpectation_def]
  · simp [him]

/-- Real-linear expectation of $A + r B$ on $D(A) \cap D(B)$ for $r \in \mathbb{R}$. -/
theorem opExpectation_add_real_smul (A B : H →ₗ.[ℂ] H) (r : ℝ) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    (A + (r : ℂ) • B).opExpectation ψ ⟨hψA, hψB⟩ =
      A.opExpectation ψ hψA + r * B.opExpectation ψ hψB := by
  let hdom : ψ ∈ (A + (r : ℂ) • B).domain := ⟨hψA, hψB⟩
  change (A + (r : ℂ) • B).opExpectation ψ hdom =
    A.opExpectation ψ hψA + r * B.opExpectation ψ hψB
  rw [opExpectation_def, opExpectation_def, opExpectation_def]
  change (⟪ψ, A ⟨ψ, hψA⟩ + (r : ℂ) • B ⟨ψ, hψB⟩⟫_ℂ).re =
    (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re + r * (⟪ψ, B ⟨ψ, hψB⟩⟫_ℂ).re
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- The centered deviation vector $\Delta_\psi A\,\psi = A\psi - \langle A \rangle_\psi \psi$. -/
def opCenteredApply (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) : H :=
  A ⟨ψ, hψ⟩ - (A.opExpectation ψ hψ : ℂ) • ψ

lemma opCenteredApply_def (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    A.opCenteredApply ψ hψ = A ⟨ψ, hψ⟩ - (A.opExpectation ψ hψ : ℂ) • ψ := by
  rfl

/-- Real-linearity of the centered deviation vector $\Delta_\psi (A + r B)\,\psi =
\Delta_\psi A\,\psi + r\,\Delta_\psi B\,\psi$ on $D(A) \cap D(B)$ for $r \in \mathbb{R}$. -/
theorem opCenteredApply_add_real_smul (A B : H →ₗ.[ℂ] H) (r : ℝ) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    (A + (r : ℂ) • B).opCenteredApply ψ ⟨hψA, hψB⟩ =
      A.opCenteredApply ψ hψA + (r : ℂ) • B.opCenteredApply ψ hψB := by
  let hdom : ψ ∈ (A + (r : ℂ) • B).domain := ⟨hψA, hψB⟩
  have hexp : (A + (r : ℂ) • B).opExpectation ψ hdom =
      A.opExpectation ψ hψA + r * B.opExpectation ψ hψB :=
    opExpectation_add_real_smul A B r ψ hψA hψB
  change (A + (r : ℂ) • B).opCenteredApply ψ hdom =
    A.opCenteredApply ψ hψA + (r : ℂ) • B.opCenteredApply ψ hψB
  rw [opCenteredApply_def, opCenteredApply_def, opCenteredApply_def, hexp]
  change A ⟨ψ, hψA⟩ + (r : ℂ) • B ⟨ψ, hψB⟩ -
      (((A.opExpectation ψ hψA + r * B.opExpectation ψ hψB : ℝ) : ℂ)) • ψ =
    (A ⟨ψ, hψA⟩ - (A.opExpectation ψ hψA : ℂ) • ψ) +
      (r : ℂ) • (B ⟨ψ, hψB⟩ - (B.opExpectation ψ hψB : ℂ) • ψ)
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  module

/-- The operator variance $(\Delta_\psi A)^2 = \|\Delta_\psi A\,\psi\|^2$. -/
def opVariance (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) : ℝ :=
  ‖A.opCenteredApply ψ hψ‖ ^ 2

lemma opVariance_def (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    A.opVariance ψ hψ = ‖A.opCenteredApply ψ hψ‖ ^ 2 := by
  rfl

/-- Nonnegativity of operator variance $(\Delta_\psi A)^2 \ge 0$. -/
theorem opVariance_nonneg (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    0 ≤ A.opVariance ψ hψ :=
  sq_nonneg _

/-- The operator dispersion (standard deviation) $\Delta_\psi A = \|\Delta_\psi A\,\psi\|$. -/
def opStd (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) : ℝ :=
  ‖A.opCenteredApply ψ hψ‖

lemma opStd_def (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    A.opStd ψ hψ = ‖A.opCenteredApply ψ hψ‖ := by
  rfl

/-- Nonnegativity of operator dispersion $\Delta_\psi A \ge 0$. -/
theorem opStd_nonneg (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    0 ≤ A.opStd ψ hψ :=
  norm_nonneg _

/-- The square of the operator dispersion equals the operator variance. -/
@[simp]
theorem opStd_sq (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    A.opStd ψ hψ ^ 2 = A.opVariance ψ hψ := by
  rfl

/-- The square root of the operator variance equals the operator dispersion. -/
@[simp]
theorem sqrt_opVariance (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    Real.sqrt (A.opVariance ψ hψ) = A.opStd ψ hψ := by
  rw [opVariance_def, opStd_def, Real.sqrt_sq (norm_nonneg _)]

/-- Uncentered second-moment identity $(\Delta_\psi A)^2 = \|A\psi\|^2 - \langle A \rangle_\psi^2$
for a formally self-adjoint operator in a normalized state. -/
theorem opVariance_eq_norm_sq_sub_sq_of_isFormalAdjoint {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {ψ : H} (hnorm : ‖ψ‖ = 1) (hψ : ψ ∈ A.domain) :
    A.opVariance ψ hψ = ‖A ⟨ψ, hψ⟩‖ ^ 2 - A.opExpectation ψ hψ ^ 2 := by
  rw [opVariance_def, opCenteredApply_def, norm_sub_sq (𝕜 := ℂ)]
  have hre : RCLike.re ⟪A ⟨ψ, hψ⟩, (A.opExpectation ψ hψ : ℂ) • ψ⟫_ℂ =
      A.opExpectation ψ hψ ^ 2 := by
    rw [RCLike.re_to_complex, inner_smul_right, ← inner_conj_symm (A ⟨ψ, hψ⟩) ψ,
      ← coe_opExpectation_eq_inner_of_isFormalAdjoint hA ψ hψ, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hnorm_smul : ‖(A.opExpectation ψ hψ : ℂ) • ψ‖ ^ 2 = A.opExpectation ψ hψ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm, mul_one, sq_abs]
  rw [hre, hnorm_smul]
  ring

/-- The symmetrized operator covariance $\mathrm{Cov}_\psi(A, B) = \mathrm{Re}\langle \Delta_\psi
A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}$. -/
def opCovariance (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) : ℝ :=
  (⟪A.opCenteredApply ψ hψA, B.opCenteredApply ψ hψB⟫_ℂ).re

lemma opCovariance_def (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.opCovariance B ψ hψA hψB = (⟪A.opCenteredApply ψ hψA, B.opCenteredApply ψ hψB⟫_ℂ).re := by
  rfl

/-- Symmetry of operator covariance $\mathrm{Cov}_\psi(A, B) = \mathrm{Cov}_\psi(B, A)$. -/
theorem opCovariance_comm (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.opCovariance B ψ hψA hψB = B.opCovariance A ψ hψB hψA := by
  rw [opCovariance_def, opCovariance_def, ← inner_conj_symm (B.opCenteredApply ψ hψB),
    Complex.conj_re]

/-- Self-covariance equals operator variance $\mathrm{Cov}_\psi(A, A) = (\Delta_\psi A)^2$. -/
@[simp]
theorem opCovariance_self (A : H →ₗ.[ℂ] H) (ψ : H) (hψ : ψ ∈ A.domain) :
    A.opCovariance A ψ hψ hψ = A.opVariance ψ hψ := by
  rw [opCovariance_def, opVariance_def, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Cauchy–Schwarz bound for operator covariance: $|\mathrm{Cov}_\psi(A, B)| \le
\Delta_\psi A \, \Delta_\psi B$. -/
theorem abs_opCovariance_le_opStd_mul (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    |A.opCovariance B ψ hψA hψB| ≤ A.opStd ψ hψA * B.opStd ψ hψB := by
  rw [opCovariance_def, opStd_def, opStd_def]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- Squared Cauchy–Schwarz bound $\mathrm{Cov}_\psi(A, B)^2 \le (\Delta_\psi A)^2
(\Delta_\psi B)^2$. -/
theorem opCovariance_sq_le_opVariance_mul (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.opCovariance B ψ hψA hψB ^ 2 ≤ A.opVariance ψ hψA * B.opVariance ψ hψB := by
  rw [← sq_abs, opVariance_def, opVariance_def, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_opCovariance_le_opStd_mul A B ψ hψA hψB) 2

end Moments

/-! ### 2. Commutator Action, Anticommutator Bridge, and Robertson–Schrödinger Inequality -/

section RobertsonSchrodinger

/-- The commutator action $[A, B]\psi = A(B\psi) - B(A\psi)$ for $\psi \in D(AB) \cap D(BA)$. -/
def commutatorApply (A B : H →ₗ.[ℂ] H) (ψ : H) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) : H :=
  A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩

lemma commutatorApply_def (A B : H →ₗ.[ℂ] H) (ψ : H) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.commutatorApply B ψ hAB hBA = A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩ := by
  rfl

/-- The commutator scale
$\kappa_\psi(A, B) = \frac{1}{2} \|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|$. -/
def commutatorScale (A B : H →ₗ.[ℂ] H) (ψ : H) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) : ℝ :=
  (1 / 2 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖

lemma commutatorScale_def (A B : H →ₗ.[ℂ] H) (ψ : H) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.commutatorScale B ψ hAB hBA = (1 / 2 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ := by
  rfl

/-- Nonnegativity of the commutator scale $\kappa_\psi(A, B) \ge 0$. -/
theorem commutatorScale_nonneg (A B : H →ₗ.[ℂ] H) (ψ : H) {hψA : ψ ∈ A.domain}
    {hψB : ψ ∈ B.domain} (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    0 ≤ A.commutatorScale B ψ hAB hBA := by
  rw [commutatorScale_def]
  positivity

/-- Expansion of the complex deviation inner product
$\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}} =
\langle A\psi, B\psi \rangle_{\mathbb{C}} - \langle A \rangle_\psi \langle B \rangle_\psi$
in a normalized state. -/
theorem inner_opCenteredApply_eq {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    ⟪A.opCenteredApply ψ hψA, B.opCenteredApply ψ hψB⟫_ℂ =
      ⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ -
        ((A.opExpectation ψ hψA * B.opExpectation ψ hψB : ℝ) : ℂ) := by
  have h1 : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hAinner : ⟪A ⟨ψ, hψA⟩, ψ⟫_ℂ = (A.opExpectation ψ hψA : ℂ) := by
    rw [← inner_conj_symm (A ⟨ψ, hψA⟩) ψ,
      ← coe_opExpectation_eq_inner_of_isFormalAdjoint hA ψ hψA, Complex.conj_ofReal]
  have hBinner : ⟪ψ, B ⟨ψ, hψB⟩⟫_ℂ = (B.opExpectation ψ hψB : ℂ) :=
    (coe_opExpectation_eq_inner_of_isFormalAdjoint hB ψ hψB).symm
  rw [opCenteredApply_def, opCenteredApply_def, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, h1, hAinner, hBinner,
    Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Symmetrized anticommutator formula for operator covariance: when $A, B$ are formally
self-adjoint, $\|\psi\| = 1$, and $\psi \in D(AB) \cap D(BA)$,
$\mathrm{Cov}_\psi(A, B) = \frac{1}{2}\mathrm{Re}\langle \psi, (AB + BA)\psi \rangle_{\mathbb{C}}
- \langle A \rangle_\psi \langle B \rangle_\psi$. -/
theorem opCovariance_eq_anticommutator {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.opCovariance B ψ hψA hψB =
      (1 / 2 : ℝ) * (⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ + B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ).re -
        A.opExpectation ψ hψA * B.opExpectation ψ hψB := by
  have hinner := inner_opCenteredApply_eq hA hB hnorm hψA hψB
  have hAB' : ⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩⟫_ℂ = ⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ :=
    (hA ⟨ψ, hψA⟩ ⟨B ⟨ψ, hψB⟩, hAB⟩).symm
  have hBA' : ⟪ψ, B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ = starRingEnd ℂ (⟪A ⟨ψ, hψA⟩, B ⟨ψ, hψB⟩⟫_ℂ) := by
    rw [← hB ⟨ψ, hψB⟩ ⟨A ⟨ψ, hψA⟩, hBA⟩, inner_conj_symm]
  rw [opCovariance_def, hinner, Complex.sub_re, Complex.ofReal_re, inner_add_right, hAB', hBA',
    Complex.add_re, Complex.conj_re]
  ring

/-- The commutator expectation $\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$ of two formally
self-adjoint operators has zero real part. -/
theorem re_inner_commutatorApply_eq_zero {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) (ψ : H) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    (⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ).re = 0 := by
  rw [commutatorApply_def, inner_sub_right, ← hA ⟨ψ, hψA⟩ ⟨B ⟨ψ, hψB⟩, hAB⟩,
    ← hB ⟨ψ, hψB⟩ ⟨A ⟨ψ, hψA⟩, hBA⟩, Complex.sub_re, ← inner_conj_symm (B ⟨ψ, hψB⟩),
    Complex.conj_re, sub_self]

/-- The imaginary part of $\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}$
equals $\frac{1}{2}\mathrm{Im}\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$. -/
theorem im_inner_opCenteredApply_eq_half_commutator {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    (⟪A.opCenteredApply ψ hψA, B.opCenteredApply ψ hψB⟫_ℂ).im =
      (1 / 2 : ℝ) * (⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ).im := by
  rw [inner_opCenteredApply_eq hA hB hnorm hψA hψB, Complex.sub_im, Complex.ofReal_im, sub_zero,
    commutatorApply_def, inner_sub_right, ← hA ⟨ψ, hψA⟩ ⟨B ⟨ψ, hψB⟩, hAB⟩,
    ← hB ⟨ψ, hψB⟩ ⟨A ⟨ψ, hψA⟩, hBA⟩, Complex.sub_im, ← inner_conj_symm (B ⟨ψ, hψB⟩),
    Complex.conj_im]
  ring

/-- Squared modulus decomposition of the deviation inner product:
$\|\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}\|^2 =
\mathrm{Cov}_\psi(A, B)^2 + \frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2$. -/
theorem norm_sq_inner_opCenteredApply_eq {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    ‖⟪A.opCenteredApply ψ hψA, B.opCenteredApply ψ hψB⟫_ℂ‖ ^ 2 =
      A.opCovariance B ψ hψA hψB ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 := by
  have hcomm_norm : ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 =
      (⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_inner_commutatorApply_eq_zero hA hB ψ hAB hBA]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, opCovariance_def,
    im_inner_opCenteredApply_eq_half_commutator hA hB hnorm hAB hBA, hcomm_norm]
  ring

/-- Robertson–Schrödinger uncertainty inequality for formally self-adjoint unbounded
operators $A, B : H \to_{\mathbb{C}} H$:
$(\Delta_\psi A)^2 (\Delta_\psi B)^2 \ge
\frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2 + \mathrm{Cov}_\psi(A, B)^2$. -/
theorem robertson_schrodinger_uncertainty {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.opCovariance B ψ hψA hψB ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 ≤
      A.opVariance ψ hψA * B.opVariance ψ hψB := by
  rw [← norm_sq_inner_opCenteredApply_eq hA hB hnorm hAB hBA, opVariance_def, opVariance_def,
    ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Robertson–Schrödinger uncertainty inequality for self-adjoint unbounded operators
`IsSelfAdjoint A` and `IsSelfAdjoint B` on a complex Hilbert space. -/
theorem robertson_schrodinger_uncertainty_of_isSelfAdjoint [CompleteSpace H]
    {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ψ : H} (hnorm : ‖ψ‖ = 1) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.opCovariance B ψ hψA hψB ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 ≤
      A.opVariance ψ hψA * B.opVariance ψ hψB :=
  robertson_schrodinger_uncertainty hA.isFormalAdjoint hB.isFormalAdjoint hnorm hAB hBA

/-- Heisenberg variance uncertainty inequality for formally self-adjoint unbounded operators:
$\frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2 \le
(\Delta_\psi A)^2 (\Delta_\psi B)^2$. -/
theorem heisenberg_variance_uncertainty {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    (1 / 4 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 ≤
      A.opVariance ψ hψA * B.opVariance ψ hψB := by
  linarith [robertson_schrodinger_uncertainty hA hB hnorm hAB hBA,
    sq_nonneg (A.opCovariance B ψ hψA hψB)]

/-- Heisenberg dispersion uncertainty inequality:
$\kappa_\psi(A, B) = \frac{1}{2}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\| \le
\Delta_\psi A \, \Delta_\psi B$. -/
theorem heisenberg_uncertainty {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.commutatorScale B ψ hAB hBA ≤ A.opStd ψ hψA * B.opStd ψ hψB := by
  have hsq : A.commutatorScale B ψ hAB hBA ^ 2 ≤ (A.opStd ψ hψA * B.opStd ψ hψB) ^ 2 := by
    rw [commutatorScale_def, mul_pow, mul_pow, opStd_sq, opStd_sq]
    norm_num
    exact heisenberg_variance_uncertainty hA hB hnorm hAB hBA
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (opStd_nonneg _ _ _) (opStd_nonneg _ _ _))
    hsq

end RobertsonSchrodinger

/-! ### 3. Operator Correlation and Cosine Uncertainty Form -/

section Correlation

/-- The operator correlation coefficient $\rho_\psi(A, B) = \frac{\mathrm{Cov}_\psi(A, B)}
{\Delta_\psi A \, \Delta_\psi B}$ (equal to $0$ when either dispersion vanishes). -/
def opCorrelation (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) : ℝ :=
  A.opCovariance B ψ hψA hψB / (A.opStd ψ hψA * B.opStd ψ hψB)

lemma opCorrelation_def (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.opCorrelation B ψ hψA hψB =
      A.opCovariance B ψ hψA hψB / (A.opStd ψ hψA * B.opStd ψ hψB) := by
  rfl

/-- Cauchy–Schwarz correlation bound $|\rho_\psi(A, B)| \le 1$. -/
theorem abs_opCorrelation_le_one (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    |A.opCorrelation B ψ hψA hψB| ≤ 1 := by
  rw [opCorrelation_def, abs_div]
  have hden : 0 ≤ A.opStd ψ hψA * B.opStd ψ hψB :=
    mul_nonneg (opStd_nonneg _ _ _) (opStd_nonneg _ _ _)
  rw [abs_of_nonneg hden]
  rcases eq_or_lt_of_le hden with h0 | hpos
  · simp [← h0]
  · exact (div_le_one hpos).mpr (abs_opCovariance_le_opStd_mul A B ψ hψA hψB)

/-- Membership of the operator correlation coefficient in $[-1, 1]$. -/
theorem opCorrelation_mem_Icc (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.opCorrelation B ψ hψA hψB ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_opCorrelation_le_one A B ψ hψA hψB)

/-- Cosine Robertson–Schrödinger inequality: when $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$,
$(\Delta_\psi A)^2 (\Delta_\psi B)^2 (1 - \rho_\psi(A, B)^2) \ge
\frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2$. -/
theorem robertson_schrodinger_cosine {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain)
    (hA_pos : 0 < A.opStd ψ hψA) (hB_pos : 0 < B.opStd ψ hψB) :
    (1 / 4 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 ≤
      A.opVariance ψ hψA * B.opVariance ψ hψB * (1 - A.opCorrelation B ψ hψA hψB ^ 2) := by
  have hden : A.opStd ψ hψA * B.opStd ψ hψB ≠ 0 := mul_ne_zero hA_pos.ne' hB_pos.ne'
  have hcov : A.opCovariance B ψ hψA hψB =
      A.opCorrelation B ψ hψA hψB * (A.opStd ψ hψA * B.opStd ψ hψB) := by
    rw [opCorrelation_def, div_mul_cancel₀ _ hden]
  have hrs := robertson_schrodinger_uncertainty hA hB hnorm hAB hBA
  rw [hcov, mul_pow, mul_pow, opStd_sq, opStd_sq] at hrs
  nlinarith

end Correlation

/-! ### 4. Concrete Equality and Hypothesis-Sharpness Witnesses -/

section Witnesses

private noncomputable def qubitOpFromMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin M).toPMap ⊤

private lemma qubitOpFromMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℂ (Fin 2)) (hx : x ∈ (qubitOpFromMatrix M).domain) (i : Fin 2) :
    ((qubitOpFromMatrix M) ⟨x, hx⟩) i = ∑ j : Fin 2, M i j * x j := by
  simp [qubitOpFromMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma isFormalAdjoint_qubitOpFromMatrix {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) :
    (qubitOpFromMatrix M).IsFormalAdjoint (qubitOpFromMatrix M) := by
  intro x y
  have hx : ∀ i : Fin 2, ((qubitOpFromMatrix M) x) i = ∑ j : Fin 2, M i j * x.val j :=
    qubitOpFromMatrix_apply M x.val x.property
  have hy : ∀ i : Fin 2, ((qubitOpFromMatrix M) y) i = ∑ j : Fin 2, M i j * y.val j :=
    qubitOpFromMatrix_apply M y.val y.property
  simp only [PiLp.inner_apply, hx, hy, RCLike.inner_apply, starRingEnd_apply,
    Fin.sum_univ_two, star_add, star_mul]
  have h00 : star (M 0 0) = M 0 0 := hM.apply 0 0
  have h01 : star (M 1 0) = M 0 1 := hM.apply 0 1
  have h10 : star (M 0 1) = M 1 0 := hM.apply 1 0
  have h11 : star (M 1 1) = M 1 1 := hM.apply 1 1
  rw [h00, h01, h10, h11]
  ring

/-- Concrete nontrivial witness on `EuclideanSpace ℂ (Fin 2)` with nonzero covariance
$\mathrm{Cov}_\psi(A, B) = 1$, strictly positive commutator scale $\kappa_\psi(A, B) = 1$, and
exact equality in the Robertson–Schrödinger uncertainty inequality while strictly exceeding the
covariance-free Heisenberg product. -/
theorem exists_robertson_schrodinger_eq_with_nonzero_cov_fin_two :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
      (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain),
      A.IsFormalAdjoint A ∧ B.IsFormalAdjoint B ∧ ‖ψ‖ = 1 ∧
        0 < A.opStd ψ hψA ∧ 0 < B.opStd ψ hψB ∧
        A.opCovariance B ψ hψA hψB ≠ 0 ∧
        0 < A.commutatorScale B ψ hAB hBA ∧
        A.opVariance ψ hψA * B.opVariance ψ hψB =
          A.opCovariance B ψ hψA hψB ^ 2 +
            (1 / 4 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 := by
  let MA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  let MB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 0 | 0, 1 => 1 - Complex.I | 1, 0 => 1 + Complex.I | 1, 1 => 0
  have hMA : MA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MA]
  have hMB : MB.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MB, ← sub_eq_add_neg]
  let A := qubitOpFromMatrix MA
  let B := qubitOpFromMatrix MB
  let ψ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have hψA : ψ ∈ A.domain := Submodule.mem_top
  have hψB : ψ ∈ B.domain := Submodule.mem_top
  have hAB : B ⟨ψ, hψB⟩ ∈ A.domain := Submodule.mem_top
  have hBA : A ⟨ψ, hψA⟩ ∈ B.domain := Submodule.mem_top
  have hnorm : ‖ψ‖ = 1 := by simp [ψ]
  have hA_val : A ⟨ψ, hψA⟩ = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    ext i; rw [qubitOpFromMatrix_apply]; fin_cases i <;> simp [ψ, MA]
  have hB_val : B ⟨ψ, hψB⟩ = EuclideanSpace.single (1 : Fin 2) (1 + Complex.I) := by
    ext i; rw [qubitOpFromMatrix_apply]; fin_cases i <;> simp [ψ, MB]
  have hAB_val : A ⟨B ⟨ψ, hψB⟩, hAB⟩ = EuclideanSpace.single (0 : Fin 2) (1 + Complex.I) := by
    ext i; rw [qubitOpFromMatrix_apply, hB_val]; fin_cases i <;> simp [MA]
  have hBA_val : B ⟨A ⟨ψ, hψA⟩, hBA⟩ = EuclideanSpace.single (0 : Fin 2) (1 - Complex.I) := by
    ext i; rw [qubitOpFromMatrix_apply, hA_val]; fin_cases i <;> simp [MB]
  have hExpA : A.opExpectation ψ hψA = 0 := by
    rw [opExpectation_def, hA_val]; simp [PiLp.inner_apply, ψ]
  have hExpB : B.opExpectation ψ hψB = 0 := by
    rw [opExpectation_def, hB_val]; simp [PiLp.inner_apply, ψ]
  have hVarA : A.opVariance ψ hψA = 1 := by
    rw [opVariance_def, opCenteredApply_def, hExpA, Complex.ofReal_zero, zero_smul, sub_zero,
      hA_val]; simp
  have hVarB : B.opVariance ψ hψB = 2 := by
    rw [opVariance_def, opCenteredApply_def, hExpB, Complex.ofReal_zero, zero_smul, sub_zero,
      hB_val]; simp [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hCov : A.opCovariance B ψ hψA hψB = 1 := by
    rw [opCovariance_def, opCenteredApply_def, opCenteredApply_def, hExpA, hExpB,
      Complex.ofReal_zero, zero_smul, sub_zero, sub_zero, hA_val, hB_val]
    simp [PiLp.inner_apply]
  have hComm : ⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ = 2 * Complex.I := by
    rw [commutatorApply_def, hAB_val, hBA_val, inner_sub_right]; simp [PiLp.inner_apply, ψ]; ring
  have hCommNorm : ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ = 2 := by
    rw [hComm, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  refine ⟨A, B, ψ, hψA, hψB, hAB, hBA, isFormalAdjoint_qubitOpFromMatrix hMA,
    isFormalAdjoint_qubitOpFromMatrix hMB, hnorm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sqrt_opVariance, hVarA, Real.sqrt_one]; norm_num
  · rw [← sqrt_opVariance, hVarB]; positivity
  · rw [hCov]; norm_num
  · rw [commutatorScale_def, hCommNorm]; norm_num
  · rw [hVarA, hVarB, hCov, hCommNorm]; norm_num

/-- Sharpness witness: dropping formal self-adjointness allows the Robertson–Schrödinger
inequality to fail on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_not_robertson_schrodinger_of_not_isFormalAdjoint :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
      (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain),
      A.IsFormalAdjoint A ∧ ¬ B.IsFormalAdjoint B ∧ ‖ψ‖ = 1 ∧
        A.opVariance ψ hψA * B.opVariance ψ hψB <
          A.opCovariance B ψ hψA hψB ^ 2 +
            (1 / 4 : ℝ) * ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 := by
  let MA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  let MB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0
  have hMA : MA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MA]
  let A := qubitOpFromMatrix MA
  let B := qubitOpFromMatrix MB
  let ψ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hψA : ψ ∈ A.domain := Submodule.mem_top
  have hψB : ψ ∈ B.domain := Submodule.mem_top
  have he1B : e1 ∈ B.domain := Submodule.mem_top
  have hAB : B ⟨ψ, hψB⟩ ∈ A.domain := Submodule.mem_top
  have hBA : A ⟨ψ, hψA⟩ ∈ B.domain := Submodule.mem_top
  have hnorm : ‖ψ‖ = 1 := by simp [ψ]
  have hA_val : A ⟨ψ, hψA⟩ = e1 := by
    ext i; rw [qubitOpFromMatrix_apply]; fin_cases i <;> simp [ψ, e1, MA]
  have hB_val : B ⟨ψ, hψB⟩ = 0 := by
    ext i; rw [qubitOpFromMatrix_apply]; fin_cases i <;> simp [ψ, MB]
  have hBe1_val : B ⟨e1, he1B⟩ = ψ := by
    ext i; rw [qubitOpFromMatrix_apply]; fin_cases i <;> simp [ψ, e1, MB]
  have hAB_val : A ⟨B ⟨ψ, hψB⟩, hAB⟩ = 0 := by
    ext i; rw [qubitOpFromMatrix_apply, hB_val]; fin_cases i <;> simp [MA]
  have hBA_val : B ⟨A ⟨ψ, hψA⟩, hBA⟩ = ψ := by
    ext i; rw [qubitOpFromMatrix_apply, hA_val]; fin_cases i <;> simp [ψ, e1, MB]
  have hB_not : ¬ B.IsFormalAdjoint B := by
    intro hsymm
    have h := hsymm ⟨ψ, hψB⟩ ⟨e1, he1B⟩
    rw [hB_val, hBe1_val, inner_zero_left, inner_self_eq_norm_sq_to_K, hnorm] at h
    simp at h
  have hExpB : B.opExpectation ψ hψB = 0 := by
    rw [opExpectation_def, hB_val, inner_zero_right, Complex.zero_re]
  have hVarB : B.opVariance ψ hψB = 0 := by
    rw [opVariance_def, opCenteredApply_def, hExpB, Complex.ofReal_zero, zero_smul, sub_zero,
      hB_val, norm_zero, sq, mul_zero]
  have hCov : A.opCovariance B ψ hψA hψB = 0 := by
    have hcb : B.opCenteredApply ψ hψB = 0 := by
      rw [opCenteredApply_def, hExpB, Complex.ofReal_zero, zero_smul, sub_zero, hB_val]
    rw [opCovariance_def, hcb, inner_zero_right, Complex.zero_re]
  have hComm : ⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ = -1 := by
    rw [commutatorApply_def, hAB_val, hBA_val, zero_sub, inner_neg_right,
      inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hCommNorm : ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ = 1 := by
    rw [hComm, norm_neg, norm_one]
  refine ⟨A, B, ψ, hψA, hψB, hAB, hBA, isFormalAdjoint_qubitOpFromMatrix hMA, hB_not, hnorm, ?_⟩
  rw [hVarB, mul_zero, hCov, hCommNorm]
  norm_num

end Witnesses

end LinearPMap

end
