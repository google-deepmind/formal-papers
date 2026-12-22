module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs

/-!
# Quantum States, Commutator–Anticommutator Algebra, Expectation Calculus, and Variance

This module establishes the fundamental algebraic, spectral, and statistical properties of
normalized quantum state vectors, linear operator commutators and anticommutators, quantum
expectation values, shifted deviation operators, and observable variance and standard deviation.

## Main declarations

- `QuantumInformation.IsNormalizedState.norm_eq_one`,
  `QuantumInformation.IsNormalizedState.norm_sq_eq_one`,
  `QuantumInformation.IsNormalizedState.ne_zero`,
  `QuantumInformation.isNormalizedState_smul_inv_norm`,
  `QuantumInformation.exists_isNormalizedState_of_nontrivial`,
  `QuantumInformation.IsNormalizedState.inner_self_eq_one`,
  `QuantumInformation.isNormalizedState_iff_inner_self_eq_one`,
  `QuantumInformation.IsNormalizedState.re_inner_self_eq_one`,
  `QuantumInformation.isNormalizedState_iff_re_inner_self_eq_one`,
  `QuantumInformation.isNormalizedState_tfae`,
  `QuantumInformation.IsNormalizedState.map_linearIsometry`,
  `QuantumInformation.IsNormalizedState.map_linearIsometryEquiv`,
  `_root_.LinearIsometry.isNormalizedState_iff`, `_root_.LinearIsometryEquiv.isNormalizedState_iff`:
  norm, non-vacuity on nontrivial normed spaces, `[RCLike 𝕜]` inner-product, radial normalization,
  and semilinear isometric invariance characterizations of `IsNormalizedState`.
- `QuantumInformation.anticommutatorOp_comm`, `QuantumInformation.anticommutatorOp_self`,
  `QuantumInformation.anticommutatorOp_id_left`, `QuantumInformation.anticommutatorOp_id_right`,
  `QuantumInformation.commutatorOp_self`, `QuantumInformation.commutatorOp_skew`,
  `QuantumInformation.commutatorOp_eq_zero_iff`,
  `QuantumInformation.commutatorOp_eq_zero_iff_commute`, `QuantumInformation.commutatorOp_jacobi`,
  `QuantumInformation.commutatorOp_comp_right`, `QuantumInformation.commutatorOp_comp_left`,
  `QuantumInformation.two_smul_comp_eq_anticommutatorOp_add_commutatorOp`,
  `QuantumInformation.anticommutatorOp_sub_commutatorOp_eq_two_smul_comp`: Lie-algebraic,
  `Commute` bridge, derivation, and Jordan-algebraic identities for linear operator commutators and
  anticommutators.
- `QuantumInformation.expectationValue_id`,
  `QuantumInformation.IsNormalizedState.expectationValue_id`,
  `QuantumInformation.expectationValue_smul_id`,
  `QuantumInformation.expectationValue_ofReal_smul_id`,
  `QuantumInformation.IsNormalizedState.expectationValue_smul_id`,
  `QuantumInformation.IsNormalizedState.expectationValue_ofReal_smul_id`,
  `QuantumInformation.expectationValue_add`, `QuantumInformation.expectationValue_sub`,
  `QuantumInformation.expectationValue_neg`, `QuantumInformation.expectationValue_real_smul`,
  `QuantumInformation.expectationValue_smul`, `QuantumInformation.expectationValueLinearMap`,
  `QuantumInformation.im_complexExpectation_eq_zero_of_isSymmetric`,
  `QuantumInformation.coe_expectationValue_of_isSymmetric`,
  `QuantumInformation.isSymmetric_deviationOp`, `QuantumInformation.commutatorOp_deviationOp`,
  `QuantumInformation.IsNormalizedState.deviationOp_id`, `QuantumInformation.deviationOp_smul`,
  `QuantumInformation.deviationOpLinearMap`,
  `QuantumInformation.IsNormalizedState.deviationOp_add_ofReal_smul_id`,
  `QuantumInformation.IsNormalizedState.expectationValue_deviationOp`,
  `QuantumInformation.IsNormalizedState.deviationOp_deviationOp`: expectation and deviation
  calculus with bundled $\mathbb{R}$-linear maps.
- `QuantumInformation.variance_nonneg`, `QuantumInformation.stdDev_nonneg`,
  `QuantumInformation.stdDev_sq`, `QuantumInformation.sqrt_variance`,
  `QuantumInformation.variance_eq_zero_iff_stdDev_eq_zero`, `QuantumInformation.stdDev_eq_zero_iff`,
  `QuantumInformation.variance_eq_zero_iff`, `QuantumInformation.variance_eq_zero_tfae`,
  `QuantumInformation.IsNormalizedState.variance_eq_zero_iff_exists_real_smul`,
  `QuantumInformation.IsNormalizedState.variance_eq_zero_tfae`,
  `QuantumInformation.IsNormalizedState.variance_eq_zero_iff_exists_smul`,
  `QuantumInformation.IsNormalizedState.variance_eq_zero_tfae_of_isSymmetric`,
  `QuantumInformation.IsNormalizedState.variance_id`,
  `QuantumInformation.IsNormalizedState.stdDev_id`,
  `QuantumInformation.inner_deviationOp_self_eq_variance`,
  `QuantumInformation.IsNormalizedState.variance_eq_expectationValue_comp_self_sub_sq`,
  `QuantumInformation.variance_neg`, `QuantumInformation.stdDev_neg`,
  `QuantumInformation.variance_real_smul`, `QuantumInformation.stdDev_real_smul`,
  `QuantumInformation.variance_smul`, `QuantumInformation.stdDev_smul`,
  `QuantumInformation.IsNormalizedState.variance_add_ofReal_smul_id`,
  `QuantumInformation.IsNormalizedState.stdDev_add_ofReal_smul_id`,
  `QuantumInformation.IsNormalizedState.variance_ofReal_smul_id`,
  `QuantumInformation.IsNormalizedState.stdDev_ofReal_smul_id`: positivity, square-root bridge,
  sharp-state eigenvector characterizations, identity vanishing, uncentered second-moment identity,
  shift invariance, and scaling laws of quantum observable variance and standard deviation.

## References

* A. D. Parks, J. E. Gray, *Variance Control in Weak Value Measurement Pointers*,
  arXiv:1104.3639 (2011) (source licensed under CC-PDDC).
-/

@[expose] public section

section SeminormedNorm

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H]

/-- The norm of a normalized state $\psi \in H$ equals $1$. -/
lemma IsNormalizedState.norm_eq_one {ψ : H} (hψ : IsNormalizedState ψ) : ‖ψ‖ = 1 :=
  (isNormalizedState_iff ψ).mp hψ

/-- The squared norm of a normalized state $\psi \in H$ equals $1$. -/
lemma IsNormalizedState.norm_sq_eq_one {ψ : H} (hψ : IsNormalizedState ψ) : ‖ψ‖ ^ 2 = 1 := by
  rw [hψ.norm_eq_one, one_pow]

/-- Every normalized state $\psi \in H$ is nonzero. -/
lemma IsNormalizedState.ne_zero {ψ : H} (hψ : IsNormalizedState ψ) : ψ ≠ 0 := by
  intro h0
  have hnorm : ‖ψ‖ = 0 := by rw [h0, norm_zero]
  linarith [hψ.norm_eq_one]

end QuantumInformation

end SeminormedNorm

section NormalizedStateIsometry

namespace QuantumInformation

variable {H H' : Type*} [SeminormedAddCommGroup H] [SeminormedAddCommGroup H']

/-- Semilinear isometries preserve and reflect `IsNormalizedState`. -/
lemma _root_.LinearIsometry.isNormalizedState_iff {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ₁₂ : R₁ →+* R₂} [Module R₁ H] [Module R₂ H'] (f : H →ₛₗᵢ[σ₁₂] H') (ψ : H) :
    IsNormalizedState (f ψ) ↔ IsNormalizedState ψ := by
  simp only [QuantumInformation.isNormalizedState_iff, f.norm_map]

/-- Semilinear isometric equivalences preserve and reflect `IsNormalizedState`. -/
lemma _root_.LinearIsometryEquiv.isNormalizedState_iff {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [Module R₁ H] [Module R₂ H'] (e : H ≃ₛₗᵢ[σ₁₂] H') (ψ : H) :
    IsNormalizedState (e ψ) ↔ IsNormalizedState ψ := by
  simp only [QuantumInformation.isNormalizedState_iff, e.norm_map]

/-- Every semilinear isometry preserves normalized states. -/
lemma IsNormalizedState.map_linearIsometry {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ₁₂ : R₁ →+* R₂} [Module R₁ H] [Module R₂ H'] {ψ : H} (hψ : IsNormalizedState ψ)
    (f : H →ₛₗᵢ[σ₁₂] H') : IsNormalizedState (f ψ) :=
  (f.isNormalizedState_iff ψ).mpr hψ

/-- Every semilinear isometric equivalence preserves normalized states. -/
lemma IsNormalizedState.map_linearIsometryEquiv {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [Module R₁ H] [Module R₂ H'] {ψ : H} (hψ : IsNormalizedState ψ)
    (e : H ≃ₛₗᵢ[σ₁₂] H') : IsNormalizedState (e ψ) :=
  (e.isNormalizedState_iff ψ).mpr hψ

end QuantumInformation

end NormalizedStateIsometry

section NormalizedStateInner

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 H]

/-- In an inner product space over an `RCLike` scalar field $\mathbb{K}$, the inner product of a
normalized state $\psi \in H$ with itself equals $1$. -/
lemma IsNormalizedState.inner_self_eq_one {ψ : H} (hψ : IsNormalizedState ψ) : ⟪ψ, ψ⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hψ.norm_eq_one]
  simp

/-- A vector $\psi$ in an inner product space over an `RCLike` scalar field $\mathbb{K}$ is a
normalized state if and only if its inner product with itself equals $1$. -/
lemma isNormalizedState_iff_inner_self_eq_one (ψ : H) :
    IsNormalizedState ψ ↔ ⟪ψ, ψ⟫_𝕜 = 1 := by
  refine ⟨IsNormalizedState.inner_self_eq_one, fun h ↦ ?_⟩
  rw [isNormalizedState_iff, @norm_eq_sqrt_re_inner 𝕜, h]
  simp

/-- In an inner product space over an `RCLike` scalar field $\mathbb{K}$, the real part of the
inner product of a normalized state $\psi \in H$ with itself equals $1$. -/
lemma IsNormalizedState.re_inner_self_eq_one {ψ : H} (hψ : IsNormalizedState ψ) :
    RCLike.re ⟪ψ, ψ⟫_𝕜 = 1 := by
  rw [hψ.inner_self_eq_one, RCLike.one_re]

/-- A vector $\psi$ in an inner product space over an `RCLike` scalar field $\mathbb{K}$ is a
normalized state if and only if the real part of its inner product with itself equals $1$. -/
lemma isNormalizedState_iff_re_inner_self_eq_one (ψ : H) :
    IsNormalizedState ψ ↔ RCLike.re ⟪ψ, ψ⟫_𝕜 = 1 := by
  refine ⟨IsNormalizedState.re_inner_self_eq_one, fun h ↦ ?_⟩
  rw [isNormalizedState_iff, @norm_eq_sqrt_re_inner 𝕜, h, Real.sqrt_one]

/-- For a vector $\psi$ in an inner product space over an `RCLike` scalar field $\mathbb{K}$, the
following are equivalent:
(1) $\psi$ is a normalized state ($\|\psi\| = 1$);
(2) $\langle \psi, \psi \rangle_{\mathbb{K}} = 1$;
(3) $\mathrm{Re}\langle \psi, \psi \rangle_{\mathbb{K}} = 1$. -/
theorem isNormalizedState_tfae (ψ : H) :
    List.TFAE [IsNormalizedState ψ, ⟪ψ, ψ⟫_𝕜 = 1, RCLike.re ⟪ψ, ψ⟫_𝕜 = 1] := by
  tfae_have 1 ↔ 2 := isNormalizedState_iff_inner_self_eq_one ψ
  tfae_have 1 ↔ 3 := isNormalizedState_iff_re_inner_self_eq_one ψ
  tfae_finish

end QuantumInformation

end NormalizedStateInner

section NormedRadialNormalization

namespace QuantumInformation

/-- In a normed space over $\mathbb{R}$, rescaling any nonzero vector $\psi \ne 0$ by the inverse
of its norm produces a normalized state $\|\psi\|^{-1} \cdot \psi$. -/
lemma isNormalizedState_smul_inv_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ψ : H} (hψ : ψ ≠ 0) :
    IsNormalizedState (‖ψ‖⁻¹ • ψ) := by
  rw [isNormalizedState_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ)]

/-- Every nontrivial normed space over $\mathbb{R}$ admits a normalized state. -/
theorem exists_isNormalizedState_of_nontrivial (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Nontrivial H] :
    ∃ ψ : H, IsNormalizedState ψ := by
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
  exact ⟨‖ψ‖⁻¹ • ψ, isNormalizedState_smul_inv_norm hψ⟩

end QuantumInformation

end NormedRadialNormalization

section CommutatorSemiringAlgebra

namespace QuantumInformation

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Symmetry of the linear operator anticommutator: $\{A, B\} = \{B, A\}$. -/
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]

/-- The anticommutator of a linear operator with itself equals $2 \cdot (A \circ A)$. -/
lemma anticommutatorOp_self (A : V →ₗ[R] V) :
    anticommutatorOp A A = 2 • (A ∘ₗ A) := by
  ext v
  simp [anticommutatorOp_apply, two_smul]

/-- Left additivity of the linear operator anticommutator:
$\{A + B, C\} = \{A, C\} + \{B, C\}$. -/
lemma anticommutatorOp_add_left (A B C : V →ₗ[R] V) :
    anticommutatorOp (A + B) C = anticommutatorOp A C + anticommutatorOp B C := by
  ext v
  simp only [anticommutatorOp_apply, LinearMap.add_apply, map_add]
  abel

/-- Right additivity of the linear operator anticommutator:
$\{A, B + C\} = \{A, B\} + \{A, C\}$. -/
lemma anticommutatorOp_add_right (A B C : V →ₗ[R] V) :
    anticommutatorOp A (B + C) = anticommutatorOp A B + anticommutatorOp A C := by
  ext v
  simp only [anticommutatorOp_apply, LinearMap.add_apply, map_add]
  abel

/-- Left scalar linearity of the linear operator anticommutator for any compatible commuting scalar
action: $\{c \cdot A, B\} = c \cdot \{A, B\}$. -/
lemma anticommutatorOp_smul_left {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    anticommutatorOp (c • A) B = c • anticommutatorOp A B := by
  rw [anticommutatorOp_def, anticommutatorOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_add]

/-- Right scalar linearity of the linear operator anticommutator for any compatible commuting
scalar action: $\{A, c \cdot B\} = c \cdot \{A, B\}$. -/
lemma anticommutatorOp_smul_right {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    anticommutatorOp A (c • B) = c • anticommutatorOp A B := by
  rw [anticommutatorOp_def, anticommutatorOp_def, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_add]

/-- The anticommutator of the identity operator on the left with $A$ equals $2 \cdot A$. -/
@[simp]
lemma anticommutatorOp_id_left (A : V →ₗ[R] V) :
    anticommutatorOp (LinearMap.id : V →ₗ[R] V) A = 2 • A := by
  ext v
  simp [anticommutatorOp_apply, two_smul]

/-- The anticommutator of $A$ with the identity operator on the right equals $2 \cdot A$. -/
@[simp]
lemma anticommutatorOp_id_right (A : V →ₗ[R] V) :
    anticommutatorOp A (LinearMap.id : V →ₗ[R] V) = 2 • A := by
  ext v
  simp [anticommutatorOp_apply, two_smul]

end QuantumInformation

end CommutatorSemiringAlgebra

section CommutatorRingAlgebra

namespace QuantumInformation

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Every linear operator commutes with itself: $[A, A] = 0$. -/
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]

/-- Skew-symmetry of the linear operator commutator: $[A, B] = -[B, A]$. -/
lemma commutatorOp_skew (A B : V →ₗ[R] V) : commutatorOp A B = -commutatorOp B A := by
  rw [commutatorOp_def, commutatorOp_def, neg_sub]

/-- Left additivity of the linear operator commutator: $[A + B, C] = [A, C] + [B, C]$. -/
lemma commutatorOp_add_left (A B C : V →ₗ[R] V) :
    commutatorOp (A + B) C = commutatorOp A C + commutatorOp B C := by
  ext v
  simp only [commutatorOp_apply, LinearMap.add_apply, map_add]
  abel

/-- Right additivity of the linear operator commutator: $[A, B + C] = [A, B] + [A, C]$. -/
lemma commutatorOp_add_right (A B C : V →ₗ[R] V) :
    commutatorOp A (B + C) = commutatorOp A B + commutatorOp A C := by
  ext v
  simp only [commutatorOp_apply, LinearMap.add_apply, map_add]
  abel

/-- Left subtraction linearity of the linear operator commutator:
$[A - B, C] = [A, C] - [B, C]$. -/
lemma commutatorOp_sub_left (A B C : V →ₗ[R] V) :
    commutatorOp (A - B) C = commutatorOp A C - commutatorOp B C := by
  ext v
  simp only [commutatorOp_apply, LinearMap.sub_apply, map_sub]
  abel

/-- Right subtraction linearity of the linear operator commutator:
$[A, B - C] = [A, B] - [A, C]$. -/
lemma commutatorOp_sub_right (A B C : V →ₗ[R] V) :
    commutatorOp A (B - C) = commutatorOp A B - commutatorOp A C := by
  ext v
  simp only [commutatorOp_apply, LinearMap.sub_apply, map_sub]
  abel

/-- Left negation linearity of the linear operator commutator: $[-A, B] = -[A, B]$. -/
@[simp]
lemma commutatorOp_neg_left (A B : V →ₗ[R] V) :
    commutatorOp (-A) B = -commutatorOp A B := by
  ext v
  simp only [commutatorOp_apply, LinearMap.neg_apply, map_neg]
  abel

/-- Right negation linearity of the linear operator commutator: $[A, -B] = -[A, B]$. -/
@[simp]
lemma commutatorOp_neg_right (A B : V →ₗ[R] V) :
    commutatorOp A (-B) = -commutatorOp A B := by
  ext v
  simp only [commutatorOp_apply, LinearMap.neg_apply, map_neg]
  abel

/-- Left scalar linearity of the linear operator commutator for any compatible commuting scalar
action: $[c \cdot A, B] = c \cdot [A, B]$. -/
lemma commutatorOp_smul_left {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    commutatorOp (c • A) B = c • commutatorOp A B := by
  rw [commutatorOp_def, commutatorOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

/-- Right scalar linearity of the linear operator commutator for any compatible commuting scalar
action: $[A, c \cdot B] = c \cdot [A, B]$. -/
lemma commutatorOp_smul_right {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    commutatorOp A (c • B) = c • commutatorOp A B := by
  rw [commutatorOp_def, commutatorOp_def, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]

/-- The identity operator commutes on the left with every linear endomorphism:
$[\mathrm{id}_V, A] = 0$. -/
@[simp]
lemma commutatorOp_id_left (A : V →ₗ[R] V) :
    commutatorOp (LinearMap.id : V →ₗ[R] V) A = 0 := by
  ext v
  simp [commutatorOp_apply]

/-- The identity operator commutes on the right with every linear endomorphism:
$[A, \mathrm{id}_V] = 0$. -/
@[simp]
lemma commutatorOp_id_right (A : V →ₗ[R] V) :
    commutatorOp A (LinearMap.id : V →ₗ[R] V) = 0 := by
  ext v
  simp [commutatorOp_apply]

/-- Two linear operators have vanishing commutator if and only if they commute under
composition. -/
lemma commutatorOp_eq_zero_iff (A B : V →ₗ[R] V) :
    commutatorOp A B = 0 ↔ A ∘ₗ B = B ∘ₗ A := by
  rw [commutatorOp_def, sub_eq_zero]

/-- Two linear endomorphisms have zero commutator if and only if they commute in
`Module.End R V`. -/
lemma commutatorOp_eq_zero_iff_commute (A B : V →ₗ[R] V) :
    commutatorOp A B = 0 ↔ Commute A B := by
  rw [commutatorOp_eq_lie, commute_iff_lie_eq]

/-- The Jacobi identity for the linear operator commutator:
$[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0$. -/
lemma commutatorOp_jacobi (A B C : V →ₗ[R] V) :
    commutatorOp A (commutatorOp B C) + commutatorOp B (commutatorOp C A) +
      commutatorOp C (commutatorOp A B) = 0 := by
  ext v
  simp only [LinearMap.add_apply, commutatorOp_apply, map_sub, LinearMap.zero_apply]
  abel

/-- Right Leibniz (derivation) identity for the linear operator commutator:
$[A, B \circ C] = [A, B] \circ C + B \circ [A, C]$. -/
lemma commutatorOp_comp_right (A B C : V →ₗ[R] V) :
    commutatorOp A (B ∘ₗ C) =
      (commutatorOp A B) ∘ₗ C + B ∘ₗ (commutatorOp A C) := by
  ext v
  simp only [commutatorOp_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  abel

/-- Left Leibniz (derivation) identity for the linear operator commutator:
$[A \circ B, C] = A \circ [B, C] + [A, C] \circ B$. -/
lemma commutatorOp_comp_left (A B C : V →ₗ[R] V) :
    commutatorOp (A ∘ₗ B) C =
      A ∘ₗ (commutatorOp B C) + (commutatorOp A C) ∘ₗ B := by
  ext v
  simp only [commutatorOp_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  abel

/-- Left subtraction linearity of the linear operator anticommutator:
$\{A - B, C\} = \{A, C\} - \{B, C\}$. -/
lemma anticommutatorOp_sub_left (A B C : V →ₗ[R] V) :
    anticommutatorOp (A - B) C = anticommutatorOp A C - anticommutatorOp B C := by
  ext v
  simp only [anticommutatorOp_apply, LinearMap.sub_apply, map_sub]
  abel

/-- Right subtraction linearity of the linear operator anticommutator:
$\{A, B - C\} = \{A, B\} - \{A, C\}$. -/
lemma anticommutatorOp_sub_right (A B C : V →ₗ[R] V) :
    anticommutatorOp A (B - C) = anticommutatorOp A B - anticommutatorOp A C := by
  ext v
  simp only [anticommutatorOp_apply, LinearMap.sub_apply, map_sub]
  abel

/-- Left negation linearity of the linear operator anticommutator:
$\{-A, B\} = -\{A, B\}$. -/
@[simp]
lemma anticommutatorOp_neg_left (A B : V →ₗ[R] V) :
    anticommutatorOp (-A) B = -anticommutatorOp A B := by
  ext v
  simp only [anticommutatorOp_apply, LinearMap.neg_apply, map_neg]
  abel

/-- Right negation linearity of the linear operator anticommutator:
$\{A, -B\} = -\{A, B\}$. -/
@[simp]
lemma anticommutatorOp_neg_right (A B : V →ₗ[R] V) :
    anticommutatorOp A (-B) = -anticommutatorOp A B := by
  ext v
  simp only [anticommutatorOp_apply, LinearMap.neg_apply, map_neg]
  abel

/-- Decomposition of twice the operator product into anticommutator plus commutator:
$2 \cdot (A \circ B) = \{A, B\} + [A, B]$. -/
lemma two_smul_comp_eq_anticommutatorOp_add_commutatorOp (A B : V →ₗ[R] V) :
    2 • (A ∘ₗ B) = anticommutatorOp A B + commutatorOp A B := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.add_apply, anticommutatorOp_apply,
    commutatorOp_apply, two_smul]
  abel

/-- The difference between the anticommutator and commutator of two linear operators equals twice
their reversed composition: $\{A, B\} - [A, B] = 2 \cdot (B \circ A)$. -/
lemma anticommutatorOp_sub_commutatorOp_eq_two_smul_comp (A B : V →ₗ[R] V) :
    anticommutatorOp A B - commutatorOp A B = 2 • (B ∘ₗ A) := by
  rw [two_smul]
  ext v
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    anticommutatorOp_apply, commutatorOp_apply]
  abel

end QuantumInformation

end CommutatorRingAlgebra

section ExpectationDeviation

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The expectation value of a complex scalar multiple $c \cdot \mathrm{id}_H$ of the identity
operator in a state $\psi \in H$ equals $(\mathrm{Re}\, c) \|\psi\|^2$. -/
lemma expectationValue_smul_id (c : ℂ) (ψ : H) :
    expectationValue (c • (LinearMap.id : H →ₗ[ℂ] H)) ψ = c.re * ‖ψ‖ ^ 2 := by
  rw [expectationValue_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right]
  have h : ⟪ψ, ψ⟫_ℂ = (‖ψ‖ ^ 2 : ℝ) := by
    simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The expectation value of the identity operator in a state $\psi \in H$ equals $\|\psi\|^2$. -/
lemma expectationValue_id (ψ : H) :
    expectationValue (LinearMap.id : H →ₗ[ℂ] H) ψ = ‖ψ‖ ^ 2 := by
  simpa using expectationValue_smul_id 1 ψ

/-- For a normalized state $\psi \in H$, the expectation value of the identity operator equals
$1$. -/
lemma IsNormalizedState.expectationValue_id {ψ : H} (hψ : IsNormalizedState ψ) :
    expectationValue (LinearMap.id : H →ₗ[ℂ] H) ψ = 1 := by
  rw [QuantumInformation.expectationValue_id, hψ.norm_sq_eq_one]

/-- The expectation value of a real scalar multiple $r \cdot \mathrm{id}_H$ of the identity
operator in a state $\psi \in H$ equals $r \|\psi\|^2$. -/
lemma expectationValue_ofReal_smul_id (r : ℝ) (ψ : H) :
    expectationValue ((r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = r * ‖ψ‖ ^ 2 := by
  rw [expectationValue_smul_id, Complex.ofReal_re]

/-- In a normalized state $\psi \in H$, the expectation value of $c \cdot \mathrm{id}_H$ equals
$\mathrm{Re}\, c$. -/
lemma IsNormalizedState.expectationValue_smul_id {ψ : H} (hψ : IsNormalizedState ψ) (c : ℂ) :
    expectationValue (c • (LinearMap.id : H →ₗ[ℂ] H)) ψ = c.re := by
  rw [QuantumInformation.expectationValue_smul_id, hψ.norm_sq_eq_one, mul_one]

/-- In a normalized state $\psi \in H$, the expectation value of $r \cdot \mathrm{id}_H$ for
$r \in \mathbb{R}$ equals $r$. -/
lemma IsNormalizedState.expectationValue_ofReal_smul_id {ψ : H} (hψ : IsNormalizedState ψ)
    (r : ℝ) : expectationValue ((r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = r := by
  rw [hψ.expectationValue_smul_id, Complex.ofReal_re]

/-- Expectation values are additive in the linear operator:
$\langle A + B \rangle_\psi = \langle A \rangle_\psi + \langle B \rangle_\psi$. -/
lemma expectationValue_add (A B : H →ₗ[ℂ] H) (ψ : H) :
    expectationValue (A + B) ψ = expectationValue A ψ + expectationValue B ψ := by
  simp only [expectationValue_apply, LinearMap.add_apply, inner_add_right, Complex.add_re]

/-- Expectation values preserve subtraction in the linear operator:
$\langle A - B \rangle_\psi = \langle A \rangle_\psi - \langle B \rangle_\psi$. -/
lemma expectationValue_sub (A B : H →ₗ[ℂ] H) (ψ : H) :
    expectationValue (A - B) ψ = expectationValue A ψ - expectationValue B ψ := by
  simp only [expectationValue_apply, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]

/-- Expectation values preserve negation in the linear operator:
$\langle -A \rangle_\psi = -\langle A \rangle_\psi$. -/
lemma expectationValue_neg (A : H →ₗ[ℂ] H) (ψ : H) :
    expectationValue (-A) ψ = -expectationValue A ψ := by
  simp only [expectationValue_apply, LinearMap.neg_apply, inner_neg_right, Complex.neg_re]

/-- Expectation values are $\mathbb{R}$-homogeneous under complex-coerced real scalar
multiplication: $\langle r \cdot A \rangle_\psi = r \langle A \rangle_\psi$ for
$r \in \mathbb{R}$. -/
lemma expectationValue_real_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    expectationValue ((r : ℂ) • A) ψ = r * expectationValue A ψ := by
  rw [expectationValue_apply, LinearMap.smul_apply, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, expectationValue_apply]

/-- Expectation values are $\mathbb{R}$-homogeneous in the linear operator:
$\langle r \cdot A \rangle_\psi = r \langle A \rangle_\psi$ for $r \in \mathbb{R}$. -/
lemma expectationValue_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    expectationValue (r • A) ψ = r * expectationValue A ψ := by
  rw [← Complex.coe_smul, expectationValue_real_smul]

/-- The real quantum expectation value $A \mapsto \langle A \rangle_\psi$ in a state $\psi \in H$,
bundled as an $\mathbb{R}$-linear functional on $H \to_{\mathbb{C}} H$. -/
def expectationValueLinearMap (ψ : H) : (H →ₗ[ℂ] H) →ₗ[ℝ] ℝ where
  toFun A := expectationValue A ψ
  map_add' A B := expectationValue_add A B ψ
  map_smul' r A := by rw [RingHom.id_apply, smul_eq_mul, expectationValue_smul]

/-- Evaluating `expectationValueLinearMap ψ` on $A$ returns `expectationValue A ψ`. -/
@[simp, grind =]
lemma expectationValueLinearMap_apply (ψ : H) (A : H →ₗ[ℂ] H) :
    expectationValueLinearMap ψ A = expectationValue A ψ :=
  rfl

/-- For a symmetric (Hermitian) linear operator $A$, the complex expectation value
$\langle \psi, A\psi \rangle_{\mathbb{C}}$ has vanishing imaginary part. -/
lemma im_complexExpectation_eq_zero_of_isSymmetric {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (ψ : H) : (complexExpectation A ψ).im = 0 := by
  have h := congrArg Complex.im (hA.coe_re_inner_self_apply ψ)
  simpa [complexExpectation_apply] using h.symm

/-- For a symmetric (Hermitian) operator $A$, the inner product
$\langle \psi, A\psi \rangle_{\mathbb{C}}$ is real and coincides with `expectationValue A ψ`. -/
lemma coe_expectationValue_of_isSymmetric {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψ : H) :
    (expectationValue A ψ : ℂ) = ⟪ψ, A ψ⟫_ℂ := by
  rw [expectationValue_apply]
  exact hA.coe_re_inner_self_apply ψ

/-- If $A$ is a symmetric (Hermitian) linear operator, then its shifted deviation operator
$\Delta_\psi A$ is also symmetric for any state $\psi \in H$. -/
lemma isSymmetric_deviationOp {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψ : H) :
    (deviationOp A ψ).IsSymmetric := by
  rw [deviationOp_def]
  exact hA.sub (LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal _))

/-- Shifting two operators $A$ and $B$ by scalar multiples of the identity leaves their commutator
unchanged: $[\Delta_\psi A, \Delta_\psi B] = [A, B]$. -/
@[simp]
lemma commutatorOp_deviationOp (A B : H →ₗ[ℂ] H) (ψ : H) :
    commutatorOp (deviationOp A ψ) (deviationOp B ψ) = commutatorOp A B := by
  ext φ
  simp only [commutatorOp_apply, deviationOp_apply, map_sub, map_smul]
  rw [smul_sub, smul_sub, smul_comm]
  abel

/-- In a normalized state $\psi \in H$, the deviation operator of the identity vanishes:
$\Delta_\psi(\mathrm{id}_H) = 0$. -/
lemma IsNormalizedState.deviationOp_id {ψ : H} (hψ : IsNormalizedState ψ) :
    deviationOp (LinearMap.id : H →ₗ[ℂ] H) ψ = 0 := by
  rw [deviationOp_def, hψ.expectationValue_id, Complex.ofReal_one, one_smul, sub_self]

/-- Additivity of the deviation operator:
$\Delta_\psi(A + B) = \Delta_\psi A + \Delta_\psi B$. -/
lemma deviationOp_add (A B : H →ₗ[ℂ] H) (ψ : H) :
    deviationOp (A + B) ψ = deviationOp A ψ + deviationOp B ψ := by
  ext φ
  simp only [deviationOp_apply, LinearMap.add_apply, expectationValue_add, Complex.ofReal_add,
    add_smul]
  abel

/-- Subtraction linearity of the deviation operator:
$\Delta_\psi(A - B) = \Delta_\psi A - \Delta_\psi B$. -/
lemma deviationOp_sub (A B : H →ₗ[ℂ] H) (ψ : H) :
    deviationOp (A - B) ψ = deviationOp A ψ - deviationOp B ψ := by
  ext φ
  simp only [deviationOp_apply, LinearMap.sub_apply, expectationValue_sub, Complex.ofReal_sub,
    sub_smul]
  abel

/-- Negation linearity of the deviation operator:
$\Delta_\psi(-A) = -\Delta_\psi A$. -/
@[simp]
lemma deviationOp_neg (A : H →ₗ[ℂ] H) (ψ : H) :
    deviationOp (-A) ψ = -deviationOp A ψ := by
  ext φ
  simp only [deviationOp_apply, LinearMap.neg_apply, expectationValue_neg, Complex.ofReal_neg,
    neg_smul]
  abel

/-- Real scalar homogeneity of the deviation operator under complex-coerced real scalars:
$\Delta_\psi(r \cdot A) = r \cdot \Delta_\psi A$ for $r \in \mathbb{R}$. -/
lemma deviationOp_real_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    deviationOp ((r : ℂ) • A) ψ = (r : ℂ) • deviationOp A ψ := by
  ext φ
  simp only [deviationOp_apply, LinearMap.smul_apply, expectationValue_real_smul,
    Complex.ofReal_mul, smul_sub, mul_smul]

/-- Real scalar homogeneity of the deviation operator:
$\Delta_\psi(r \cdot A) = r \cdot \Delta_\psi A$ for $r \in \mathbb{R}$. -/
lemma deviationOp_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    deviationOp (r • A) ψ = r • deviationOp A ψ := by
  rw [← Complex.coe_smul, deviationOp_real_smul, Complex.coe_smul]

/-- The shifted deviation operator map $A \mapsto \Delta_\psi A$ relative to a state $\psi \in H$,
bundled as an $\mathbb{R}$-linear endomorphism of $H \to_{\mathbb{C}} H$. -/
def deviationOpLinearMap (ψ : H) : (H →ₗ[ℂ] H) →ₗ[ℝ] (H →ₗ[ℂ] H) where
  toFun A := deviationOp A ψ
  map_add' A B := deviationOp_add A B ψ
  map_smul' r A := by simp [deviationOp_smul]

/-- Evaluating `deviationOpLinearMap ψ` on $A$ returns `deviationOp A ψ`. -/
@[simp, grind =]
lemma deviationOpLinearMap_apply (ψ : H) (A : H →ₗ[ℂ] H) :
    deviationOpLinearMap ψ A = deviationOp A ψ :=
  rfl

/-- In a normalized state $\psi \in H$, shifting an operator $A$ by a real scalar multiple of the
identity leaves its deviation operator invariant:
$\Delta_\psi(A + r \cdot \mathrm{id}_H) = \Delta_\psi A$. -/
lemma IsNormalizedState.deviationOp_add_ofReal_smul_id {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) (r : ℝ) :
    deviationOp (A + (r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = deviationOp A ψ := by
  rw [deviationOp_add, deviationOp_real_smul, hψ.deviationOp_id, smul_zero, add_zero]

/-- In a normalized state $\psi \in H$, the expectation value of the deviation operator
$\Delta_\psi A$ equals $0$. -/
lemma IsNormalizedState.expectationValue_deviationOp {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) :
    expectationValue (deviationOp A ψ) ψ = 0 := by
  rw [deviationOp_def, expectationValue_sub, hψ.expectationValue_ofReal_smul_id, sub_self]

/-- In a normalized state $\psi \in H$, the shifted deviation operator $\Delta_\psi$ is
idempotent: $\Delta_\psi(\Delta_\psi A) = \Delta_\psi A$. -/
lemma IsNormalizedState.deviationOp_deviationOp {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) :
    deviationOp (deviationOp A ψ) ψ = deviationOp A ψ := by
  rw [deviationOp_def, hψ.expectationValue_deviationOp, Complex.ofReal_zero, zero_smul, sub_zero]

end QuantumInformation

end ExpectationDeviation

section VarianceIdentities

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The variance of any linear operator $A$ in any state $\psi \in H$ is non-negative:
$0 \le \mathrm{Var}_\psi(A)$. -/
lemma variance_nonneg (A : H →ₗ[ℂ] H) (ψ : H) : 0 ≤ variance A ψ := by
  rw [variance_apply]
  exact sq_nonneg _

/-- The standard deviation of any linear operator $A$ in any state $\psi \in H$ is non-negative:
$0 \le \sigma_\psi(A)$. -/
lemma stdDev_nonneg (A : H →ₗ[ℂ] H) (ψ : H) : 0 ≤ stdDev A ψ := by
  rw [stdDev_apply]
  exact norm_nonneg _

/-- The squared standard deviation equals the variance:
$\sigma_\psi(A)^2 = \mathrm{Var}_\psi(A)$. -/
lemma stdDev_sq (A : H →ₗ[ℂ] H) (ψ : H) : stdDev A ψ ^ 2 = variance A ψ := by
  rw [stdDev_apply, variance_apply]

/-- The real square root of the quantum observable variance equals the standard deviation:
$\sqrt{\mathrm{Var}_\psi(A)} = \sigma_\psi(A)$. -/
lemma sqrt_variance (A : H →ₗ[ℂ] H) (ψ : H) : √(variance A ψ) = stdDev A ψ := by
  rw [← stdDev_sq]
  exact Real.sqrt_sq (stdDev_nonneg A ψ)

/-- For any linear operator $A : H \to_{\mathbb{C}} H$ and any vector $\psi \in H$, the variance
$\mathrm{Var}_\psi(A)$ vanishes if and only if the standard deviation $\sigma_\psi(A)$ vanishes. -/
lemma variance_eq_zero_iff_stdDev_eq_zero (A : H →ₗ[ℂ] H) (ψ : H) :
    variance A ψ = 0 ↔ stdDev A ψ = 0 := by
  rw [← stdDev_sq, sq_eq_zero_iff]

/-- In any normalized state $\psi \in H$, the variance of the identity operator vanishes:
$\mathrm{Var}_\psi(\mathrm{id}_H) = 0$. -/
lemma IsNormalizedState.variance_id {ψ : H} (hψ : IsNormalizedState ψ) :
    variance (LinearMap.id : H →ₗ[ℂ] H) ψ = 0 := by
  rw [variance_apply, hψ.deviationOp_id]
  simp

/-- In any normalized state $\psi \in H$, the standard deviation of the identity operator vanishes:
$\sigma_\psi(\mathrm{id}_H) = 0$. -/
lemma IsNormalizedState.stdDev_id {ψ : H} (hψ : IsNormalizedState ψ) :
    stdDev (LinearMap.id : H →ₗ[ℂ] H) ψ = 0 := by
  rw [stdDev_apply, hψ.deviationOp_id, LinearMap.zero_apply, norm_zero]

/-- For a symmetric operator $A$ in a state $\psi \in H$, the complex inner product of $\psi$ with
$(\Delta_\psi A)^2\psi$ equals the complex coercion of the variance $\mathrm{Var}_\psi(A)$. -/
lemma inner_deviationOp_self_eq_variance {A : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (ψ : H) :
    ⟪ψ, (deviationOp A ψ ∘ₗ deviationOp A ψ) ψ⟫_ℂ = (variance A ψ : ℂ) := by
  have hdev : (deviationOp A ψ).IsSymmetric := isSymmetric_deviationOp hA ψ
  rw [LinearMap.comp_apply, ← hdev ψ (deviationOp A ψ ψ), variance_apply,
    inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_pow]

/-- **Uncentered Second-Moment Identity for Quantum Variance**: for any symmetric (Hermitian)
linear operator $A : H \to_{\mathbb{C}} H$ and any normalized state $\psi \in H$,
$\mathrm{Var}_\psi(A) = \langle A \circ A \rangle_\psi - \langle A \rangle_\psi^2$. -/
theorem IsNormalizedState.variance_eq_expectationValue_comp_self_sub_sq {A : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) :
    variance A ψ = expectationValue (A ∘ₗ A) ψ - expectationValue A ψ ^ 2 := by
  have hinner := congrArg Complex.re (inner_deviationOp_self_eq_variance hA ψ)
  rw [Complex.ofReal_re] at hinner
  rw [← hinner]
  simp only [LinearMap.comp_apply, deviationOp_apply, map_sub, map_smul, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hψ1 : (⟪ψ, ψ⟫_ℂ).re = 1 := by
    rw [hψ.inner_self_eq_one, Complex.one_re]
  rw [hψ1]
  simp only [expectationValue_apply, LinearMap.comp_apply]
  ring

/-- Negating a linear operator leaves its quantum variance invariant:
$\mathrm{Var}_\psi(-A) = \mathrm{Var}_\psi(A)$. -/
lemma variance_neg (A : H →ₗ[ℂ] H) (ψ : H) :
    variance (-A) ψ = variance A ψ := by
  rw [variance_apply, deviationOp_neg, LinearMap.neg_apply, norm_neg, ← variance_apply]

/-- Negating a linear operator leaves its quantum standard deviation invariant:
$\sigma_\psi(-A) = \sigma_\psi(A)$. -/
lemma stdDev_neg (A : H →ₗ[ℂ] H) (ψ : H) :
    stdDev (-A) ψ = stdDev A ψ := by
  rw [stdDev_apply, deviationOp_neg, LinearMap.neg_apply, norm_neg, ← stdDev_apply]

/-- Quadratic homogeneity of quantum variance under complex-coerced real scalar multiplication:
$\mathrm{Var}_\psi(r \cdot A) = r^2 \mathrm{Var}_\psi(A)$ for $r \in \mathbb{R}$. -/
lemma variance_real_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    variance ((r : ℂ) • A) ψ = r ^ 2 * variance A ψ := by
  rw [variance_apply, deviationOp_real_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← variance_apply]

/-- Absolute-value homogeneity of quantum standard deviation under complex-coerced real scalar
multiplication: $\sigma_\psi(r \cdot A) = |r| \sigma_\psi(A)$ for $r \in \mathbb{R}$. -/
lemma stdDev_real_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    stdDev ((r : ℂ) • A) ψ = |r| * stdDev A ψ := by
  rw [stdDev_apply, deviationOp_real_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, ← stdDev_apply]

/-- Quadratic homogeneity of quantum variance under real scalar multiplication:
$\mathrm{Var}_\psi(r \cdot A) = r^2 \mathrm{Var}_\psi(A)$ for $r \in \mathbb{R}$. -/
lemma variance_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    variance (r • A) ψ = r ^ 2 * variance A ψ := by
  rw [← Complex.coe_smul, variance_real_smul]

/-- Absolute-value homogeneity of quantum standard deviation under real scalar multiplication:
$\sigma_\psi(r \cdot A) = |r| \sigma_\psi(A)$ for $r \in \mathbb{R}$. -/
lemma stdDev_smul (r : ℝ) (A : H →ₗ[ℂ] H) (ψ : H) :
    stdDev (r • A) ψ = |r| * stdDev A ψ := by
  rw [← Complex.coe_smul, stdDev_real_smul]

/-- In a normalized state $\psi \in H$, shifting an operator $A$ by a real scalar multiple of the
identity leaves its variance invariant:
$\mathrm{Var}_\psi(A + r \cdot \mathrm{id}_H) = \mathrm{Var}_\psi(A)$. -/
lemma IsNormalizedState.variance_add_ofReal_smul_id {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) (r : ℝ) :
    variance (A + (r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = variance A ψ := by
  rw [variance_apply, hψ.deviationOp_add_ofReal_smul_id, ← variance_apply]

/-- In a normalized state $\psi \in H$, shifting an operator $A$ by a real scalar multiple of the
identity leaves its standard deviation invariant:
$\sigma_\psi(A + r \cdot \mathrm{id}_H) = \sigma_\psi(A)$. -/
lemma IsNormalizedState.stdDev_add_ofReal_smul_id {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) (r : ℝ) :
    stdDev (A + (r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = stdDev A ψ := by
  rw [stdDev_apply, hψ.deviationOp_add_ofReal_smul_id, ← stdDev_apply]

/-- In any normalized state $\psi \in H$, the variance of a real scalar multiple
$r \cdot \mathrm{id}_H$ of the identity operator vanishes:
$\mathrm{Var}_\psi(r \cdot \mathrm{id}_H) = 0$. -/
lemma IsNormalizedState.variance_ofReal_smul_id {ψ : H} (hψ : IsNormalizedState ψ) (r : ℝ) :
    variance ((r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = 0 := by
  rw [variance_real_smul, hψ.variance_id, mul_zero]

/-- In any normalized state $\psi \in H$, the standard deviation of a real scalar multiple
$r \cdot \mathrm{id}_H$ of the identity operator vanishes:
$\sigma_\psi(r \cdot \mathrm{id}_H) = 0$. -/
lemma IsNormalizedState.stdDev_ofReal_smul_id {ψ : H} (hψ : IsNormalizedState ψ) (r : ℝ) :
    stdDev ((r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) ψ = 0 := by
  rw [stdDev_real_smul, hψ.stdDev_id, mul_zero]

end QuantumInformation

end VarianceIdentities

section NormedSharpStates

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- In a normed complex inner product space $H$, the standard deviation $\sigma_\psi(A)$ vanishes
if and only if $A\psi = \langle A \rangle_\psi \psi$. -/
lemma stdDev_eq_zero_iff (A : H →ₗ[ℂ] H) (ψ : H) :
    stdDev A ψ = 0 ↔ A ψ = (expectationValue A ψ : ℂ) • ψ := by
  rw [stdDev_apply, norm_eq_zero, deviationOp_apply, sub_eq_zero]

/-- In a normed complex inner product space $H$, the variance $\mathrm{Var}_\psi(A)$ vanishes if
and only if $A\psi = \langle A \rangle_\psi \psi$. -/
lemma variance_eq_zero_iff (A : H →ₗ[ℂ] H) (ψ : H) :
    variance A ψ = 0 ↔ A ψ = (expectationValue A ψ : ℂ) • ψ := by
  rw [variance_eq_zero_iff_stdDev_eq_zero, stdDev_eq_zero_iff]

/-- In a normed complex inner product space $H$, for any linear operator $A : H \to_{\mathbb{C}} H$
and any vector $\psi \in H$, the following are equivalent:
(1) $\mathrm{Var}_\psi(A) = 0$;
(2) $\sigma_\psi(A) = 0$;
(3) $A\psi = \langle A \rangle_\psi \psi$. -/
theorem variance_eq_zero_tfae (A : H →ₗ[ℂ] H) (ψ : H) :
    List.TFAE [variance A ψ = 0, stdDev A ψ = 0, A ψ = (expectationValue A ψ : ℂ) • ψ] := by
  tfae_have 1 ↔ 2 := variance_eq_zero_iff_stdDev_eq_zero A ψ
  tfae_have 2 ↔ 3 := stdDev_eq_zero_iff A ψ
  tfae_finish

/-- In a normed complex inner product space $H$, for any normalized state $\psi \in H$ and any
linear operator $A : H \to_{\mathbb{C}} H$, the variance $\mathrm{Var}_\psi(A)$ vanishes if and
only if $\psi$ is an eigenvector of $A$ with a real eigenvalue $r \in \mathbb{R}$. -/
theorem IsNormalizedState.variance_eq_zero_iff_exists_real_smul {ψ : H}
    (hψ : IsNormalizedState ψ) (A : H →ₗ[ℂ] H) :
    variance A ψ = 0 ↔ ∃ r : ℝ, A ψ = (r : ℂ) • ψ := by
  rw [variance_eq_zero_iff]
  refine ⟨fun h ↦ ⟨expectationValue A ψ, h⟩, ?_⟩
  rintro ⟨r, hr⟩
  have hexp : expectationValue A ψ = r := by
    rw [expectationValue_apply, hr, inner_smul_right, hψ.inner_self_eq_one, mul_one,
      Complex.ofReal_re]
  rw [hexp, hr]

/-- In a normed complex inner product space $H$, for any normalized state $\psi \in H$ and any
linear operator $A : H \to_{\mathbb{C}} H$, the following are equivalent:
(1) $\mathrm{Var}_\psi(A) = 0$;
(2) $\sigma_\psi(A) = 0$;
(3) $A\psi = \langle A \rangle_\psi \psi$;
(4) there exists a real scalar $r \in \mathbb{R}$ such that $A\psi = r\psi$. -/
theorem IsNormalizedState.variance_eq_zero_tfae {ψ : H} (hψ : IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) :
    List.TFAE [variance A ψ = 0, stdDev A ψ = 0, A ψ = (expectationValue A ψ : ℂ) • ψ,
      ∃ r : ℝ, A ψ = (r : ℂ) • ψ] := by
  tfae_have 1 ↔ 2 := variance_eq_zero_iff_stdDev_eq_zero A ψ
  tfae_have 2 ↔ 3 := stdDev_eq_zero_iff A ψ
  tfae_have 1 ↔ 4 := hψ.variance_eq_zero_iff_exists_real_smul A
  tfae_finish

/-- In a normed complex inner product space $H$, for any normalized state $\psi \in H$ and any
symmetric linear operator $A : H \to_{\mathbb{C}} H$, the variance $\mathrm{Var}_\psi(A)$ vanishes
if and only if $\psi$ is an eigenvector of $A$. -/
theorem IsNormalizedState.variance_eq_zero_iff_exists_smul {ψ : H} (hψ : IsNormalizedState ψ)
    {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    variance A ψ = 0 ↔ ∃ μ : ℂ, A ψ = μ • ψ := by
  rw [variance_eq_zero_iff]
  refine ⟨fun h ↦ ⟨(expectationValue A ψ : ℂ), h⟩, ?_⟩
  rintro ⟨μ, hμ⟩
  have hreal : (expectationValue A ψ : ℂ) = μ := by
    calc (expectationValue A ψ : ℂ)
      _ = ⟪ψ, A ψ⟫_ℂ := coe_expectationValue_of_isSymmetric hA ψ
      _ = ⟪ψ, μ • ψ⟫_ℂ := by rw [hμ]
      _ = μ * ⟪ψ, ψ⟫_ℂ := inner_smul_right ψ ψ μ
      _ = μ := by rw [hψ.inner_self_eq_one, mul_one]
  rw [hreal, hμ]

/-- In a normed complex inner product space $H$, for any normalized state $\psi \in H$ and any
symmetric linear operator $A : H \to_{\mathbb{C}} H$, the following are equivalent:
(1) $\mathrm{Var}_\psi(A) = 0$;
(2) $\sigma_\psi(A) = 0$;
(3) $A\psi = \langle A \rangle_\psi \psi$;
(4) there exists a real scalar $r \in \mathbb{R}$ such that $A\psi = r\psi$;
(5) there exists a complex scalar $\mu \in \mathbb{C}$ such that $A\psi = \mu\psi$. -/
theorem IsNormalizedState.variance_eq_zero_tfae_of_isSymmetric {ψ : H} (hψ : IsNormalizedState ψ)
    {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    List.TFAE [variance A ψ = 0, stdDev A ψ = 0, A ψ = (expectationValue A ψ : ℂ) • ψ,
      ∃ r : ℝ, A ψ = (r : ℂ) • ψ, ∃ μ : ℂ, A ψ = μ • ψ] := by
  tfae_have 1 ↔ 2 := variance_eq_zero_iff_stdDev_eq_zero A ψ
  tfae_have 2 ↔ 3 := stdDev_eq_zero_iff A ψ
  tfae_have 1 ↔ 4 := hψ.variance_eq_zero_iff_exists_real_smul A
  tfae_have 1 ↔ 5 := hψ.variance_eq_zero_iff_exists_smul hA
  tfae_finish

end QuantumInformation

end NormedSharpStates
