module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Quantum Covariance Calculus, Deviation Decomposition, and Robertson–Schrödinger Uncertainty

This module develops the operator calculus of symmetrized quantum covariance, the decomposition of
inner products of shifted deviation vectors into real covariance and imaginary commutator parts,
the Robertson–Schrödinger and Robertson–Heisenberg uncertainty relations (including their
canonical commutation relation specializations), and the resulting quantum Cauchy–Schwarz
covariance inequalities and variance sum identities:
1. Symmetry of anticommutators of symmetric operators, pure imaginarity of commutator expectation
   inner products, symmetry and bundled $\mathbb{R}$-bilinearity of quantum covariance
   (`covarianceBilin`), vanishing of covariance with the identity operator and shift invariance
   under real identity multiples in normalized states, reduction of quantum covariance for
   commuting observables and uncentered second-moment self-covariance, and the decomposition of the
   deviation inner product $\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}$
   into its real part $\mathrm{Cov}_\psi(A, B)$ and imaginary part
   $\frac{1}{2}\mathrm{Im}\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$.
2. The Robertson–Schrödinger uncertainty inequality
   $\mathrm{Cov}_\psi(A, B)^2 + \frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2 \le
   \mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)$, the Robertson–Heisenberg variance and
   standard-deviation uncertainty bounds, and their canonical commutation relation (CCR)
   specializations when $[A, B]\psi = ic\psi$ for $c \in \mathbb{R}$.
3. The quantum Cauchy–Schwarz covariance bounds, reduction of the Robertson–Schrödinger left-hand
   side for commuting observables, vanishing of covariance with zero-variance (sharp) observables,
   the two-observable variance sum and difference identities
   $\mathrm{Var}_\psi(A \pm B) = \mathrm{Var}_\psi(A) + \mathrm{Var}_\psi(B) \pm
   2\,\mathrm{Cov}_\psi(A, B)$, and variance additivity for uncorrelated observables.

## Main declarations

- `QuantumInformation.isSymmetric_anticommutatorOp`: the anticommutator $\{A, B\}$ of two symmetric
  operators is symmetric.
- `QuantumInformation.re_inner_commutatorOp_eq_zero`,
  `QuantumInformation.norm_sq_inner_commutatorOp_eq_im_sq`: for symmetric operators $A$ and $B$,
  $\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$ has zero real part and squared modulus equal to
  the square of its imaginary part.
- `QuantumInformation.covariance_comm`, `QuantumInformation.covariance_self`: symmetry
  $\mathrm{Cov}_\psi(A, B) = \mathrm{Cov}_\psi(B, A)$ and self-covariance identity
  $\mathrm{Cov}_\psi(A, A) = \mathrm{Var}_\psi(A)$ for a symmetric observable in a normalized state.
- `QuantumInformation.covariance_add_left`, `QuantumInformation.covariance_add_right`,
  `QuantumInformation.covariance_sub_left`, `QuantumInformation.covariance_sub_right`,
  `QuantumInformation.covariance_neg_left`, `QuantumInformation.covariance_neg_right`,
  `QuantumInformation.covariance_real_smul_left`, `QuantumInformation.covariance_real_smul_right`,
  `QuantumInformation.covariance_smul_left`, `QuantumInformation.covariance_smul_right`,
  `QuantumInformation.covarianceBilin`: $\mathbb{R}$-bilinearity of quantum covariance in both
  operator arguments and its bundled $\mathbb{R}$-bilinear form.
- `QuantumInformation.IsNormalizedState.covariance_id_right`,
  `QuantumInformation.IsNormalizedState.covariance_id_left`,
  `QuantumInformation.IsNormalizedState.covariance_add_ofReal_smul_id_left`,
  `QuantumInformation.IsNormalizedState.covariance_add_ofReal_smul_id_right`,
  `QuantumInformation.IsNormalizedState.covariance_add_smul_id_left`,
  `QuantumInformation.IsNormalizedState.covariance_add_smul_id_right`: vanishing of quantum
  covariance with the identity operator $\mathrm{id}_H$ and shift invariance under real scalar
  multiples of $\mathrm{id}_H$ in any normalized state.
- `QuantumInformation.covariance_eq_expectationValue_comp_sub_mul_of_commutatorOp_eq_zero`,
  `QuantumInformation.covariance_self_eq_expectationValue_comp_self_sub_sq`: product-expectation
  formula for the covariance of commuting operators and unconditional uncentered second-moment
  formula for self-covariance.
- `QuantumInformation.inner_deviationOp_add_swap`, `QuantumInformation.inner_deviationOp_sub_swap`,
  `QuantumInformation.re_inner_deviationOp_eq_covariance`,
  `QuantumInformation.im_inner_deviationOp_eq_half_im_commutatorOp`,
  `QuantumInformation.norm_sq_inner_deviationOp_eq`: decomposition of the deviation inner product
  $\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}$ and its squared modulus
  into covariance and commutator terms.
- `QuantumInformation.robertson_schrodinger_uncertainty`: the Robertson–Schrödinger uncertainty
  inequality.
- `QuantumInformation.heisenberg_variance_uncertainty`,
  `QuantumInformation.heisenberg_stdDev_uncertainty`: the Robertson–Heisenberg variance and
  standard-deviation uncertainty inequalities.
- `QuantumInformation.robertson_schrodinger_uncertainty_of_commutatorOp_eq_smul`,
  `QuantumInformation.heisenberg_stdDev_uncertainty_of_commutatorOp_eq_smul`: canonical commutation
  relation (CCR) specializations of the Robertson–Schrödinger and Robertson–Heisenberg uncertainty
  inequalities.
- `QuantumInformation.covariance_sq_le_variance_mul_variance`,
  `QuantumInformation.abs_covariance_le_stdDev_mul_stdDev`,
  `QuantumInformation.robertson_schrodinger_lhs_eq_covariance_sq_of_commute`: quantum
  Cauchy–Schwarz covariance bounds and commuting observable reduction.
- `QuantumInformation.covariance_eq_zero_of_variance_eq_zero_left`,
  `QuantumInformation.covariance_eq_zero_of_variance_eq_zero_right`: vanishing of covariance when
  either observable has zero variance.
- `QuantumInformation.variance_add_eq_add_two_mul_covariance`,
  `QuantumInformation.variance_sub_eq_sub_two_mul_covariance`,
  `QuantumInformation.variance_add_eq_add_of_covariance_eq_zero`,
  `QuantumInformation.variance_sub_eq_add_of_covariance_eq_zero`: variance identities for the sum
  and difference of two symmetric observables in a normalized state, including orthogonal variance
  additivity when $\mathrm{Cov}_\psi(A, B) = 0$.

## References

* A. D. Parks, J. E. Gray, *Variance Control in Weak Value Measurement Pointers*,
  arXiv:1104.3639 (2011) (source licensed under CC-PDDC).
-/

@[expose] public section

section QuantumCovariance

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Let $H$ be a complex inner product space and let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators. Then their anticommutator $\{A, B\} = A \circ B + B \circ A$ is symmetric. -/
lemma isSymmetric_anticommutatorOp {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (anticommutatorOp A B).IsSymmetric := by
  intro x y
  simp only [anticommutatorOp_apply, inner_add_left, inner_add_right]
  rw [hA (B x) y, hB x (A y), hB (A x) y, hA x (B y), add_comm]

/-- Let $H$ be a complex inner product space and let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators. For every vector $\psi \in H$, the commutator expectation inner product
$\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$ has zero real part. -/
lemma re_inner_commutatorOp_eq_zero {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    (⟪ψ, commutatorOp A B ψ⟫_ℂ).re = 0 := by
  simp only [commutatorOp_apply, inner_sub_right]
  rw [← hA ψ (B ψ), ← hB ψ (A ψ), Complex.sub_re, ← inner_conj_symm (B ψ), Complex.conj_re,
    sub_self]

/-- Let $H$ be a complex inner product space and let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators. For every vector $\psi \in H$, the squared modulus of the commutator expectation
inner product $\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$ equals the square of its imaginary
part:
$\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2 =
(\mathrm{Im}\langle \psi, [A, B]\psi \rangle_{\mathbb{C}})^2$. -/
lemma norm_sq_inner_commutatorOp_eq_im_sq {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 = (⟪ψ, commutatorOp A B ψ⟫_ℂ).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_inner_commutatorOp_eq_zero hA hB ψ]
  ring

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be linear
operators, and let $\psi \in H$. The symmetrized quantum covariance is symmetric in its operator
arguments: $\mathrm{Cov}_\psi(A, B) = \mathrm{Cov}_\psi(B, A)$. -/
lemma covariance_comm (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance A B ψ = covariance B A ψ := by
  rw [covariance_apply, covariance_apply, anticommutatorOp_comm A B,
    mul_comm (expectationValue A ψ)]

/-- Let $H$ be a complex inner product space, let $A_1, A_2, B : H \to_{\mathbb{C}} H$ be linear
operators, and let $\psi \in H$. Quantum covariance is additive in its first operator argument:
$\mathrm{Cov}_\psi(A_1 + A_2, B) = \mathrm{Cov}_\psi(A_1, B) + \mathrm{Cov}_\psi(A_2, B)$. -/
lemma covariance_add_left (A₁ A₂ B : H →ₗ[ℂ] H) (ψ : H) :
    covariance (A₁ + A₂) B ψ = covariance A₁ B ψ + covariance A₂ B ψ := by
  rw [covariance_apply, covariance_apply, covariance_apply, anticommutatorOp_add_left,
    expectationValue_add, expectationValue_add]
  ring

/-- Let $H$ be a complex inner product space, let $A, B_1, B_2 : H \to_{\mathbb{C}} H$ be linear
operators, and let $\psi \in H$. Quantum covariance is additive in its second operator argument:
$\mathrm{Cov}_\psi(A, B_1 + B_2) = \mathrm{Cov}_\psi(A, B_1) + \mathrm{Cov}_\psi(A, B_2)$. -/
lemma covariance_add_right (A B₁ B₂ : H →ₗ[ℂ] H) (ψ : H) :
    covariance A (B₁ + B₂) ψ = covariance A B₁ ψ + covariance A B₂ ψ := by
  rw [covariance_comm A (B₁ + B₂), covariance_add_left, covariance_comm B₁ A,
    covariance_comm B₂ A]

/-- Let $H$ be a complex inner product space, let $A_1, A_2, B : H \to_{\mathbb{C}} H$ be linear
operators, and let $\psi \in H$. Quantum covariance preserves subtraction in its first operator
argument:
$\mathrm{Cov}_\psi(A_1 - A_2, B) = \mathrm{Cov}_\psi(A_1, B) - \mathrm{Cov}_\psi(A_2, B)$. -/
lemma covariance_sub_left (A₁ A₂ B : H →ₗ[ℂ] H) (ψ : H) :
    covariance (A₁ - A₂) B ψ = covariance A₁ B ψ - covariance A₂ B ψ := by
  rw [covariance_apply, covariance_apply, covariance_apply, anticommutatorOp_sub_left,
    expectationValue_sub, expectationValue_sub]
  ring

/-- Let $H$ be a complex inner product space, let $A, B_1, B_2 : H \to_{\mathbb{C}} H$ be linear
operators, and let $\psi \in H$. Quantum covariance preserves subtraction in its second operator
argument:
$\mathrm{Cov}_\psi(A, B_1 - B_2) = \mathrm{Cov}_\psi(A, B_1) - \mathrm{Cov}_\psi(A, B_2)$. -/
lemma covariance_sub_right (A B₁ B₂ : H →ₗ[ℂ] H) (ψ : H) :
    covariance A (B₁ - B₂) ψ = covariance A B₁ ψ - covariance A B₂ ψ := by
  rw [covariance_comm A (B₁ - B₂), covariance_sub_left, covariance_comm B₁ A,
    covariance_comm B₂ A]

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be linear
operators, and let $\psi \in H$. Negating the first operator negates the quantum covariance:
$\mathrm{Cov}_\psi(-A, B) = -\mathrm{Cov}_\psi(A, B)$. -/
lemma covariance_neg_left (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance (-A) B ψ = -covariance A B ψ := by
  rw [covariance_apply, covariance_apply, anticommutatorOp_neg_left, expectationValue_neg,
    expectationValue_neg]
  ring

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be linear
operators, and let $\psi \in H$. Negating the second operator negates the quantum covariance:
$\mathrm{Cov}_\psi(A, -B) = -\mathrm{Cov}_\psi(A, B)$. -/
lemma covariance_neg_right (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance A (-B) ψ = -covariance A B ψ := by
  rw [covariance_comm A (-B), covariance_neg_left, covariance_comm B A]

/-- Let $H$ be a complex inner product space, let $r \in \mathbb{R}$, let
$A, B : H \to_{\mathbb{C}} H$ be linear operators, and let $\psi \in H$. Complex-coerced real
scalar multiplication in the first operator argument scales the quantum covariance by $r$:
$\mathrm{Cov}_\psi(rA, B) = r\,\mathrm{Cov}_\psi(A, B)$. -/
lemma covariance_real_smul_left (r : ℝ) (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance ((r : ℂ) • A) B ψ = r * covariance A B ψ := by
  rw [covariance_apply, covariance_apply, anticommutatorOp_smul_left, expectationValue_real_smul,
    expectationValue_real_smul]
  ring

/-- Let $H$ be a complex inner product space, let $r \in \mathbb{R}$, let
$A, B : H \to_{\mathbb{C}} H$ be linear operators, and let $\psi \in H$. Complex-coerced real
scalar multiplication in the second operator argument scales the quantum covariance by $r$:
$\mathrm{Cov}_\psi(A, rB) = r\,\mathrm{Cov}_\psi(A, B)$. -/
lemma covariance_real_smul_right (r : ℝ) (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance A ((r : ℂ) • B) ψ = r * covariance A B ψ := by
  rw [covariance_comm A ((r : ℂ) • B), covariance_real_smul_left, covariance_comm B A]

/-- Real scalar multiplication in the first operator argument scales the quantum covariance:
$\mathrm{Cov}_\psi(r \cdot A, B) = r\,\mathrm{Cov}_\psi(A, B)$ for $r \in \mathbb{R}$. -/
lemma covariance_smul_left (r : ℝ) (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance (r • A) B ψ = r * covariance A B ψ := by
  rw [← Complex.coe_smul, covariance_real_smul_left]

/-- Real scalar multiplication in the second operator argument scales the quantum covariance:
$\mathrm{Cov}_\psi(A, r \cdot B) = r\,\mathrm{Cov}_\psi(A, B)$ for $r \in \mathbb{R}$. -/
lemma covariance_smul_right (r : ℝ) (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance A (r • B) ψ = r * covariance A B ψ := by
  rw [← Complex.coe_smul, covariance_real_smul_right]

/-- The symmetrized quantum observable covariance $(A, B) \mapsto \mathrm{Cov}_\psi(A, B)$ in a
state $\psi \in H$, bundled as an $\mathbb{R}$-bilinear form on $H \to_{\mathbb{C}} H$. -/
noncomputable def covarianceBilin (ψ : H) :
    (H →ₗ[ℂ] H) →ₗ[ℝ] (H →ₗ[ℂ] H) →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun := fun B ↦ covariance A B ψ
      map_add' := fun B₁ B₂ ↦ covariance_add_right A B₁ B₂ ψ
      map_smul' := fun r B ↦ by rw [RingHom.id_apply, smul_eq_mul, covariance_smul_right] }
  map_add' A₁ A₂ := by
    ext B
    exact covariance_add_left A₁ A₂ B ψ
  map_smul' r A := by
    ext B
    exact covariance_smul_left r A B ψ

/-- Evaluating `covarianceBilin ψ` on $A$ and $B$ returns `covariance A B ψ`. -/
@[simp, grind =]
lemma covarianceBilin_apply (ψ : H) (A B : H →ₗ[ℂ] H) :
    covarianceBilin ψ A B = covariance A B ψ :=
  rfl

/-- Let $H$ be a complex inner product space, let $\psi \in H$ be a normalized quantum state
($\|\psi\| = 1$), and let $A : H \to_{\mathbb{C}} H$ be a linear operator. Then the quantum
covariance of $A$ with the identity operator $\mathrm{id}_H$ on the right vanishes:
$\mathrm{Cov}_\psi(A, \mathrm{id}_H) = 0$. -/
lemma IsNormalizedState.covariance_id_right {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) :
    covariance A LinearMap.id ψ = 0 := by
  rw [covariance_apply, anticommutatorOp_id_right, two_smul, expectationValue_add,
    hψ.expectationValue_id]
  ring

/-- Let $H$ be a complex inner product space, let $\psi \in H$ be a normalized quantum state
($\|\psi\| = 1$), and let $A : H \to_{\mathbb{C}} H$ be a linear operator. Then the quantum
covariance of the identity operator $\mathrm{id}_H$ on the left with $A$ vanishes:
$\mathrm{Cov}_\psi(\mathrm{id}_H, A) = 0$. -/
lemma IsNormalizedState.covariance_id_left {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) :
    covariance LinearMap.id A ψ = 0 := by
  rw [covariance_comm, hψ.covariance_id_right A]

/-- Let $H$ be a complex inner product space, let $\psi \in H$ be a normalized quantum state
($\|\psi\| = 1$), let $A, B : H \to_{\mathbb{C}} H$ be linear operators, and let $c \in \mathbb{R}$.
Shifting the first operator by $(c : \mathbb{C}) \cdot \mathrm{id}_H$ leaves the quantum covariance
invariant: $\mathrm{Cov}_\psi(A + c\,\mathrm{id}_H, B) = \mathrm{Cov}_\psi(A, B)$. -/
lemma IsNormalizedState.covariance_add_ofReal_smul_id_left {ψ : H} (hψ : IsNormalizedState ψ)
    (A B : H →ₗ[ℂ] H) (c : ℝ) :
    covariance (A + (c : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) B ψ = covariance A B ψ := by
  rw [covariance_add_left, covariance_real_smul_left, hψ.covariance_id_left B, mul_zero, add_zero]

/-- Let $H$ be a complex inner product space, let $\psi \in H$ be a normalized quantum state
($\|\psi\| = 1$), let $A, B : H \to_{\mathbb{C}} H$ be linear operators, and let $c \in \mathbb{R}$.
Shifting the second operator by $(c : \mathbb{C}) \cdot \mathrm{id}_H$ leaves the quantum
covariance invariant: $\mathrm{Cov}_\psi(A, B + c\,\mathrm{id}_H) = \mathrm{Cov}_\psi(A, B)$. -/
lemma IsNormalizedState.covariance_add_ofReal_smul_id_right {ψ : H} (hψ : IsNormalizedState ψ)
    (A B : H →ₗ[ℂ] H) (c : ℝ) :
    covariance A (B + (c : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = covariance A B ψ := by
  rw [covariance_add_right, covariance_real_smul_right, hψ.covariance_id_right A, mul_zero,
    add_zero]

/-- Let $H$ be a complex inner product space, let $\psi \in H$ be a normalized quantum state
($\|\psi\| = 1$), let $A, B : H \to_{\mathbb{C}} H$ be linear operators, and let $c \in \mathbb{R}$.
Shifting the first operator by the real scalar multiple $c \cdot \mathrm{id}_H$ leaves the quantum
covariance invariant:
$\mathrm{Cov}_\psi(A + c \cdot \mathrm{id}_H, B) = \mathrm{Cov}_\psi(A, B)$. -/
lemma IsNormalizedState.covariance_add_smul_id_left {ψ : H} (hψ : IsNormalizedState ψ)
    (A B : H →ₗ[ℂ] H) (c : ℝ) :
    covariance (A + c • (LinearMap.id : H →ₗ[ℂ] H)) B ψ = covariance A B ψ := by
  rw [← Complex.coe_smul, hψ.covariance_add_ofReal_smul_id_left]

/-- Let $H$ be a complex inner product space, let $\psi \in H$ be a normalized quantum state
($\|\psi\| = 1$), let $A, B : H \to_{\mathbb{C}} H$ be linear operators, and let $c \in \mathbb{R}$.
Shifting the second operator by the real scalar multiple $c \cdot \mathrm{id}_H$ leaves the quantum
covariance invariant:
$\mathrm{Cov}_\psi(A, B + c \cdot \mathrm{id}_H) = \mathrm{Cov}_\psi(A, B)$. -/
lemma IsNormalizedState.covariance_add_smul_id_right {ψ : H} (hψ : IsNormalizedState ψ)
    (A B : H →ₗ[ℂ] H) (c : ℝ) :
    covariance A (B + c • (LinearMap.id : H →ₗ[ℂ] H)) ψ = covariance A B ψ := by
  rw [← Complex.coe_smul, hψ.covariance_add_ofReal_smul_id_right]

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be commuting
linear operators ($[A, B] = 0$), and let $\psi \in H$. Then the symmetrized quantum covariance
reduces to the product-expectation covariance:
$\mathrm{Cov}_\psi(A, B) =
\langle A \circ B \rangle_\psi - \langle A \rangle_\psi \langle B \rangle_\psi$. -/
lemma covariance_eq_expectationValue_comp_sub_mul_of_commutatorOp_eq_zero {A B : H →ₗ[ℂ] H}
    (hcomm : commutatorOp A B = 0) (ψ : H) :
    covariance A B ψ =
      expectationValue (A ∘ₗ B) ψ - expectationValue A ψ * expectationValue B ψ := by
  have hba : B ∘ₗ A = A ∘ₗ B := ((commutatorOp_eq_zero_iff A B).mp hcomm).symm
  have hanti : anticommutatorOp A B = A ∘ₗ B + A ∘ₗ B := by
    rw [anticommutatorOp_def, hba]
  rw [covariance_apply, hanti, expectationValue_add]
  ring

/-- Let $H$ be a complex inner product space, let $A : H \to_{\mathbb{C}} H$ be a linear operator,
and let $\psi \in H$. Then the self-covariance equals the uncentered second moment minus the
squared expectation value:
$\mathrm{Cov}_\psi(A, A) = \langle A \circ A \rangle_\psi - \langle A \rangle_\psi^2$. -/
lemma covariance_self_eq_expectationValue_comp_self_sub_sq (A : H →ₗ[ℂ] H) (ψ : H) :
    covariance A A ψ = expectationValue (A ∘ₗ A) ψ - expectationValue A ψ ^ 2 := by
  rw [covariance_eq_expectationValue_comp_sub_mul_of_commutatorOp_eq_zero (commutatorOp_self A),
    sq]

/-- Let $H$ be a complex inner product space and let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators. For every vector $\psi \in H$, the symmetric sum of their deviation inner
products equals the expectation inner product of the anticommutator of their deviation operators:
$\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}} +
\langle \Delta_\psi B\,\psi, \Delta_\psi A\,\psi \rangle_{\mathbb{C}} =
\langle \psi, \{\Delta_\psi A, \Delta_\psi B\}\psi \rangle_{\mathbb{C}}$. -/
lemma inner_deviationOp_add_swap {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ + ⟪deviationOp B ψ ψ, deviationOp A ψ ψ⟫_ℂ =
      ⟪ψ, anticommutatorOp (deviationOp A ψ) (deviationOp B ψ) ψ⟫_ℂ := by
  simp only [anticommutatorOp_apply, inner_add_right]
  rw [isSymmetric_deviationOp hA ψ ψ (deviationOp B ψ ψ),
    isSymmetric_deviationOp hB ψ ψ (deviationOp A ψ ψ)]

/-- Let $H$ be a complex inner product space and let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators. For every vector $\psi \in H$, the antisymmetric difference of their deviation
inner products equals the expectation inner product of their commutator:
$\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}} -
\langle \Delta_\psi B\,\psi, \Delta_\psi A\,\psi \rangle_{\mathbb{C}} =
\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$. -/
lemma inner_deviationOp_sub_swap {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ - ⟪deviationOp B ψ ψ, deviationOp A ψ ψ⟫_ℂ =
      ⟪ψ, commutatorOp A B ψ⟫_ℂ := by
  rw [← commutatorOp_deviationOp A B ψ]
  simp only [commutatorOp_apply, inner_sub_right]
  rw [isSymmetric_deviationOp hA ψ ψ (deviationOp B ψ ψ),
    isSymmetric_deviationOp hB ψ ψ (deviationOp A ψ ψ)]

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$). Then the
real part of the deviation inner product
$\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}$ equals the quantum
covariance $\mathrm{Cov}_\psi(A, B)$. -/
lemma re_inner_deviationOp_eq_covariance {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ).re = covariance A B ψ := by
  have hsum := congrArg Complex.re (inner_deviationOp_add_swap hA hB ψ)
  rw [Complex.add_re, ← inner_conj_symm (deviationOp B ψ ψ), Complex.conj_re,
    ← expectationValue_apply] at hsum
  have hanti : expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ =
      2 * covariance A B ψ := by
    rw [deviationOp_def A ψ, deviationOp_def B ψ, anticommutatorOp_sub_left,
      anticommutatorOp_sub_right, anticommutatorOp_sub_right, anticommutatorOp_smul_right,
      anticommutatorOp_id_right, anticommutatorOp_smul_left, anticommutatorOp_id_left,
      anticommutatorOp_smul_right, anticommutatorOp_id_right, two_smul, two_smul, two_smul,
      smul_add, smul_add, smul_add, smul_smul, expectationValue_sub, expectationValue_sub,
      expectationValue_sub, expectationValue_add, expectationValue_add, expectationValue_add,
      expectationValue_real_smul, expectationValue_real_smul, ← Complex.ofReal_mul,
      hψ.expectationValue_ofReal_smul_id, covariance_apply]
    ring
  linarith [hsum, hanti]

/-- Let $H$ be a complex inner product space, let $A : H \to_{\mathbb{C}} H$ be a symmetric linear
operator, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$). Then the
self-covariance $\mathrm{Cov}_\psi(A, A)$ equals the variance $\mathrm{Var}_\psi(A)$. -/
lemma covariance_self {A : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) :
    covariance A A ψ = variance A ψ := by
  rw [covariance_self_eq_expectationValue_comp_self_sub_sq,
    hψ.variance_eq_expectationValue_comp_self_sub_sq hA]

/-- Let $H$ be a complex inner product space and let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators. For every vector $\psi \in H$, the imaginary part of the deviation inner product
$\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}$ equals half the imaginary
part of the commutator expectation inner product
$\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$. -/
lemma im_inner_deviationOp_eq_half_im_commutatorOp {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    (⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ).im =
      (1 / 2 : ℝ) * (⟪ψ, commutatorOp A B ψ⟫_ℂ).im := by
  have hsub := congrArg Complex.im (inner_deviationOp_sub_swap hA hB ψ)
  rw [Complex.sub_im, ← inner_conj_symm (deviationOp B ψ ψ), Complex.conj_im] at hsub
  linarith [hsub]

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$). Then the
squared modulus of the deviation inner product decomposes into the squared covariance plus
one-fourth the squared modulus of the commutator expectation inner product:
$\|\langle \Delta_\psi A\,\psi, \Delta_\psi B\,\psi \rangle_{\mathbb{C}}\|^2 =
\mathrm{Cov}_\psi(A, B)^2 + \frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2$. -/
lemma norm_sq_inner_deviationOp_eq {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ‖⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ‖ ^ 2 =
      covariance A B ψ ^ 2 + (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_inner_deviationOp_eq_covariance hψ hA hB,
    im_inner_deviationOp_eq_half_im_commutatorOp hA hB ψ,
    norm_sq_inner_commutatorOp_eq_im_sq hA hB ψ]
  ring

end QuantumInformation

end QuantumCovariance

section RobertsonSchrodingerUncertainty

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Robertson–Schrödinger Uncertainty Inequality**: let $H$ be a complex inner product space,
let $A, B : H \to_{\mathbb{C}} H$ be symmetric linear operators, and let $\psi \in H$ be a
normalized quantum state ($\|\psi\| = 1$). Then the product of the variances of $A$ and $B$ in the
state $\psi$ is bounded below by the squared quantum covariance plus one-fourth the squared
modulus of the commutator expectation inner product:
$\mathrm{Cov}_\psi(A, B)^2 + \frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2 \le
\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)$. -/
theorem robertson_schrodinger_uncertainty {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    covariance A B ψ ^ 2 + (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ≤
      variance A ψ * variance B ψ := by
  rw [← norm_sq_inner_deviationOp_eq hψ hA hB, variance_apply, variance_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- **Robertson–Heisenberg Variance Uncertainty Inequality**: let $H$ be a complex inner product
space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric linear operators, and let $\psi \in H$. Then
one-fourth the squared modulus of the commutator expectation inner product is bounded above by the
product of the variances of $A$ and $B$:
$\frac{1}{4}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|^2 \le
\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)$. -/
theorem heisenberg_variance_uncertainty {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ≤
      variance A ψ * variance B ψ := by
  calc (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2
    _ = (⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ).im ^ 2 := by
        rw [norm_sq_inner_commutatorOp_eq_im_sq hA hB ψ,
          im_inner_deviationOp_eq_half_im_commutatorOp hA hB ψ]
        ring
    _ ≤ ‖⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg (⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ).re]
    _ ≤ (‖deviationOp A ψ ψ‖ * ‖deviationOp B ψ ψ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = variance A ψ * variance B ψ := by rw [mul_pow, variance_apply, variance_apply]

/-- **Robertson–Heisenberg Standard-Deviation Uncertainty Inequality**: let $H$ be a complex inner
product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric linear operators, and let
$\psi \in H$. Then half the modulus of the commutator expectation inner product is bounded above
by the product of the standard deviations of $A$ and $B$:
$\frac{1}{2}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\| \le
\sigma_\psi(A)\,\sigma_\psi(B)$. -/
theorem heisenberg_stdDev_uncertainty {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ≤
      stdDev A ψ * stdDev B ψ := by
  have hsq : ((1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖) ^ 2 ≤
      (stdDev A ψ * stdDev B ψ) ^ 2 := by
    calc ((1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖) ^ 2
      _ = (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 := by ring
      _ ≤ variance A ψ * variance B ψ := heisenberg_variance_uncertainty hA hB
      _ = (stdDev A ψ * stdDev B ψ) ^ 2 := by rw [mul_pow, stdDev_sq, stdDev_sq]
  have hnonneg : 0 ≤ stdDev A ψ * stdDev B ψ :=
    mul_nonneg (stdDev_nonneg A ψ) (stdDev_nonneg B ψ)
  exact le_of_pow_le_pow_left₀ two_ne_zero hnonneg hsq

private lemma norm_inner_commutatorOp_eq_abs_of_eq_smul {A B : H →ₗ[ℂ] H} {ψ : H} {c : ℝ}
    (hψ : IsNormalizedState ψ)
    (hcomm : commutatorOp A B ψ = ((c : ℂ) * Complex.I) • ψ) :
    ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ = |c| := by
  rw [hcomm, inner_smul_right, hψ.inner_self_eq_one, mul_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

/-- **Canonical Commutation Relation (CCR) Robertson–Schrödinger Inequality**: let $H$ be a
complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric linear operators, let
$\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$), and let $c \in \mathbb{R}$. If
$[A, B]\psi = ic\psi$, then
$\mathrm{Cov}_\psi(A, B)^2 + \frac{c^2}{4} \le \mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)$. -/
theorem robertson_schrodinger_uncertainty_of_commutatorOp_eq_smul {A B : H →ₗ[ℂ] H} {ψ : H}
    {c : ℝ} (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : commutatorOp A B ψ = ((c : ℂ) * Complex.I) • ψ) :
    covariance A B ψ ^ 2 + c ^ 2 / 4 ≤ variance A ψ * variance B ψ := by
  have hrs := robertson_schrodinger_uncertainty hψ hA hB
  rw [norm_inner_commutatorOp_eq_abs_of_eq_smul hψ hcomm, sq_abs] at hrs
  linarith

/-- **Canonical Commutation Relation (CCR) Robertson–Heisenberg Inequality**: let $H$ be a
complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric linear operators, let
$\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$), and let $c \in \mathbb{R}$. If
$[A, B]\psi = ic\psi$, then
$\frac{|c|}{2} \le \sigma_\psi(A)\,\sigma_\psi(B)$. -/
theorem heisenberg_stdDev_uncertainty_of_commutatorOp_eq_smul {A B : H →ₗ[ℂ] H} {ψ : H}
    {c : ℝ} (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : commutatorOp A B ψ = ((c : ℂ) * Complex.I) • ψ) :
    |c| / 2 ≤ stdDev A ψ * stdDev B ψ := by
  have hstd := heisenberg_stdDev_uncertainty (ψ := ψ) hA hB
  rw [norm_inner_commutatorOp_eq_abs_of_eq_smul hψ hcomm] at hstd
  linarith

end QuantumInformation

end RobertsonSchrodingerUncertainty

section CovarianceBounds

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Quantum Cauchy–Schwarz Variance Inequality**: let $H$ be a complex inner product space, let
$A, B : H \to_{\mathbb{C}} H$ be symmetric linear operators, and let $\psi \in H$ be a normalized
quantum state ($\|\psi\| = 1$). Then the squared quantum covariance is bounded above by the
product of the variances of $A$ and $B$:
$\mathrm{Cov}_\psi(A, B)^2 \le \mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)$. -/
theorem covariance_sq_le_variance_mul_variance {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    covariance A B ψ ^ 2 ≤ variance A ψ * variance B ψ := by
  have hrs := robertson_schrodinger_uncertainty hψ hA hB
  have hcomm : 0 ≤ (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 := by positivity
  linarith

/-- **Quantum Cauchy–Schwarz Standard-Deviation Inequality**: let $H$ be a complex inner product
space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric linear operators, and let $\psi \in H$ be a
normalized quantum state ($\|\psi\| = 1$). Then the absolute quantum covariance is bounded above
by the product of the standard deviations of $A$ and $B$:
$|\mathrm{Cov}_\psi(A, B)| \le \sigma_\psi(A)\,\sigma_\psi(B)$. -/
theorem abs_covariance_le_stdDev_mul_stdDev {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    |covariance A B ψ| ≤ stdDev A ψ * stdDev B ψ := by
  have hsq : |covariance A B ψ| ^ 2 ≤ (stdDev A ψ * stdDev B ψ) ^ 2 := by
    rw [sq_abs, mul_pow, stdDev_sq, stdDev_sq]
    exact covariance_sq_le_variance_mul_variance hψ hA hB
  have hnonneg : 0 ≤ stdDev A ψ * stdDev B ψ :=
    mul_nonneg (stdDev_nonneg A ψ) (stdDev_nonneg B ψ)
  exact le_of_pow_le_pow_left₀ two_ne_zero hnonneg hsq

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be commuting
linear operators ($[A, B] = 0$), and let $\psi \in H$. Then the Robertson–Schrödinger left-hand
side reduces to the squared quantum covariance $\mathrm{Cov}_\psi(A, B)^2$. -/
lemma robertson_schrodinger_lhs_eq_covariance_sq_of_commute {A B : H →ₗ[ℂ] H}
    (hcomm : commutatorOp A B = 0) (ψ : H) :
    covariance A B ψ ^ 2 + (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 =
      covariance A B ψ ^ 2 := by
  simp [hcomm]

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$). If $A$ has
zero variance in $\psi$ ($\mathrm{Var}_\psi(A) = 0$), then the quantum covariance
$\mathrm{Cov}_\psi(A, B)$ vanishes. -/
lemma covariance_eq_zero_of_variance_eq_zero_left {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hvar : variance A ψ = 0) :
    covariance A B ψ = 0 := by
  have hle := covariance_sq_le_variance_mul_variance hψ hA hB
  rw [hvar, zero_mul] at hle
  have hsq : covariance A B ψ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$). If $B$ has
zero variance in $\psi$ ($\mathrm{Var}_\psi(B) = 0$), then the quantum covariance
$\mathrm{Cov}_\psi(A, B)$ vanishes. -/
lemma covariance_eq_zero_of_variance_eq_zero_right {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hvar : variance B ψ = 0) :
    covariance A B ψ = 0 := by
  rw [covariance_comm, covariance_eq_zero_of_variance_eq_zero_left hψ hB hA hvar]

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$). Then the
variance of the sum $A + B$ expands as the sum of the individual variances plus twice the quantum
covariance:
$\mathrm{Var}_\psi(A + B) =
\mathrm{Var}_\psi(A) + \mathrm{Var}_\psi(B) + 2\,\mathrm{Cov}_\psi(A, B)$. -/
theorem variance_add_eq_add_two_mul_covariance {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    variance (A + B) ψ = variance A ψ + variance B ψ + 2 * covariance A B ψ := by
  rw [← covariance_self hψ (hA.add hB), covariance_add_left, covariance_add_right,
    covariance_add_right, covariance_self hψ hA, covariance_self hψ hB, covariance_comm B A]
  ring

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$). Then the
variance of the difference $A - B$ expands as the sum of the individual variances minus twice the
quantum covariance:
$\mathrm{Var}_\psi(A - B) =
\mathrm{Var}_\psi(A) + \mathrm{Var}_\psi(B) - 2\,\mathrm{Cov}_\psi(A, B)$. -/
theorem variance_sub_eq_sub_two_mul_covariance {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    variance (A - B) ψ = variance A ψ + variance B ψ - 2 * covariance A B ψ := by
  rw [← covariance_self hψ (hA.sub hB), covariance_sub_left, covariance_sub_right,
    covariance_sub_right, covariance_self hψ hA, covariance_self hψ hB, covariance_comm B A]
  ring

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$) in which $A$
and $B$ have zero quantum covariance ($\mathrm{Cov}_\psi(A, B) = 0$). Then the variance of the sum
$A + B$ equals the sum of the individual variances:
$\mathrm{Var}_\psi(A + B) = \mathrm{Var}_\psi(A) + \mathrm{Var}_\psi(B)$. -/
theorem variance_add_eq_add_of_covariance_eq_zero {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcov : covariance A B ψ = 0) :
    variance (A + B) ψ = variance A ψ + variance B ψ := by
  rw [variance_add_eq_add_two_mul_covariance hψ hA hB, hcov, mul_zero, add_zero]

/-- Let $H$ be a complex inner product space, let $A, B : H \to_{\mathbb{C}} H$ be symmetric
linear operators, and let $\psi \in H$ be a normalized quantum state ($\|\psi\| = 1$) in which $A$
and $B$ have zero quantum covariance ($\mathrm{Cov}_\psi(A, B) = 0$). Then the variance of the
difference $A - B$ equals the sum of the individual variances:
$\mathrm{Var}_\psi(A - B) = \mathrm{Var}_\psi(A) + \mathrm{Var}_\psi(B)$. -/
theorem variance_sub_eq_add_of_covariance_eq_zero {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcov : covariance A B ψ = 0) :
    variance (A - B) ψ = variance A ψ + variance B ψ := by
  rw [variance_sub_eq_sub_two_mul_covariance hψ hA hB, hcov, mul_zero, sub_zero]

end QuantumInformation

end CovarianceBounds
