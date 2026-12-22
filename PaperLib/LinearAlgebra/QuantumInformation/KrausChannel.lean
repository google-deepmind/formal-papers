module

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement

/-!
# Kraus Operator-Sum Quantum Channels and Pure-State Extreme Points

This module develops finite-dimensional Hilbert-space Kraus operator-sum superoperators
(`krausLinear`, `krausApply`), trace-preserving quantum channels (`IsTracePreservingKraus`),
positivity, trace preservation, and density-operator preservation under Kraus channels, action on
rank-one pure-state operators, convex combinations of trace-preserving Kraus channels, and the
pure-state rank-one extreme-point theorem (`eq_smul_of_sum_rankOne_eq_rankOne` and
`IsTracePreservingKraus.apply_eq_smul_of_krausApply_rankOne`), together with non-vacuity and
sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `QuantumInformation.krausLinear`, `QuantumInformation.krausLinear_def`,
  `QuantumInformation.krausLinear_apply`: rectangular Kraus operator-sum linear superoperator
  $\Phi_L(\rho) = \sum_{s \in \iota} L_s \rho L_s^\dagger$ on $(H \to_{\mathbb{C}} H) \to
  (K \to_{\mathbb{C}} K)$.
- `QuantumInformation.krausApply`, `QuantumInformation.krausApply_def`,
  `QuantumInformation.krausApply_apply`, `QuantumInformation.krausApply_add`,
  `QuantumInformation.krausApply_smul`: endomorphism Kraus operator-sum map
  $\Phi_K(\rho) = \sum_{i \in \iota} K_i \rho K_i^\dagger$ and its algebraic evaluation API.
- `QuantumInformation.IsTracePreservingKraus`, `QuantumInformation.isTracePreservingKraus_iff`,
  `QuantumInformation.IsTracePreservingKraus.sum_adjoint_mul_eq_one`,
  `QuantumInformation.exists_isTracePreservingKraus`,
  `QuantumInformation.exists_not_isTracePreservingKraus`: trace-preservation predicate
  $\sum_{i \in \iota} K_i^\dagger K_i = 1$ with positive and negative separation witnesses on
  `EuclideanSpace ℂ (Fin 2)`.
- `QuantumInformation.krausApply_isPositive`,
  `QuantumInformation.IsTracePreservingKraus.trace_krausApply`,
  `QuantumInformation.IsTracePreservingKraus.isDensityOperator_krausApply`,
  `QuantumInformation.krausApply_rankOne`,
  `QuantumInformation.IsTracePreservingKraus.convexCombo`: complete positivity, trace preservation,
  density-operator preservation, rank-one outer-product action, and convex combinations of
  trace-preserving Kraus channels.
- `QuantumInformation.eq_smul_of_sum_rankOne_eq_rankOne`,
  `QuantumInformation.IsTracePreservingKraus.apply_eq_smul_of_krausApply_rankOne`: rank-one
  decomposition rigidity and the pure-state extreme-point theorem for trace-preserving Kraus
  channels.

## References

* Hüseyin Talha Şenyaşa, Gokhan Torun, *Golden states in resource theory of superposition*,
  arXiv:2111.05690 (2021) (source licensed under CC BY 4.0).
-/

public section

section KrausChannels

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

section RectangularKraus

variable {ι H K : Type*} [Fintype ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Rectangular Kraus operator-sum linear superoperator
$\Phi_L(\rho) = \sum_{s \in \iota} L_s \circ \rho \circ L_s^\dagger$ associated with a finite
family of Kraus operators $L : \iota \to (H \to_{\mathbb{C}} K)$ between finite-dimensional
complex inner product spaces. -/
@[expose] noncomputable def krausLinear (L : ι → (H →ₗ[ℂ] K)) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (K →ₗ[ℂ] K) where
  toFun ρ := ∑ s, L s ∘ₗ ρ ∘ₗ (L s).adjoint
  map_add' _ _ := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext x
    simp [Finset.smul_sum]

/-- Definitional expansion of `krausLinear`. -/
lemma krausLinear_def (L : ι → (H →ₗ[ℂ] K)) :
    krausLinear L =
      { toFun := fun ρ ↦ ∑ s, L s ∘ₗ ρ ∘ₗ (L s).adjoint
        map_add' := fun _ _ ↦ by ext x; simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext x; simp [Finset.smul_sum] } :=
  rfl

/-- Evaluation of `krausLinear` on an operator $\rho : H \to_{\mathbb{C}} H$. -/
@[simp, grind =]
lemma krausLinear_apply (L : ι → (H →ₗ[ℂ] K)) (ρ : H →ₗ[ℂ] H) :
    krausLinear L ρ = ∑ s, L s ∘ₗ ρ ∘ₗ (L s).adjoint :=
  rfl

end RectangularKraus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma smul_sqrt_adjoint_mul_smul_sqrt (p : ℝ) (hp : 0 ≤ p) (A B : H →ₗ[ℂ] H) :
    ((Real.sqrt p : ℂ) • A) * B * LinearMap.adjoint ((Real.sqrt p : ℂ) • A) =
      p • (A * B * LinearMap.adjoint A) := by
  rw [map_smulₛₗ, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hp, Complex.coe_smul]

private lemma adjoint_smul_sqrt_mul_smul_sqrt (p : ℝ) (hp : 0 ≤ p) (A : H →ₗ[ℂ] H) :
    LinearMap.adjoint ((Real.sqrt p : ℂ) • A) * ((Real.sqrt p : ℂ) • A) =
      p • (LinearMap.adjoint A * A) := by
  rw [map_smulₛₗ, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hp, Complex.coe_smul]

/-- Kraus operator-sum map $\Phi_K(\rho) = \sum_{i \in \iota} K_i \rho K_i^\dagger$ associated
with a finite family of Kraus operators $K : \iota \to (H \to_{\mathbb{C}} H)$ on a
finite-dimensional complex inner product space $H$. -/
@[expose] noncomputable def krausApply {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    (ρ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  krausLinear K ρ

/-- Operator-level definitional expansion of `krausApply`:
$\Phi_K(\rho) = \sum_{i \in \iota} K_i \rho K_i^\dagger$. -/
lemma krausApply_def {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    (ρ : H →ₗ[ℂ] H) :
    krausApply K ρ = ∑ i : ι, K i * ρ * LinearMap.adjoint (K i) :=
  rfl

/-- Pointwise vector evaluation of the Kraus operator-sum map `krausApply`. -/
@[simp, grind =]
lemma krausApply_apply {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    (ρ : H →ₗ[ℂ] H) (x : H) :
    krausApply K ρ x = ∑ i : ι, K i (ρ (LinearMap.adjoint (K i) x)) := by
  simp [krausApply_def]

/-- Additivity of the Kraus operator-sum map `krausApply` in the input operator $\rho$. -/
lemma krausApply_add {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    (ρ₁ ρ₂ : H →ₗ[ℂ] H) :
    krausApply K (ρ₁ + ρ₂) = krausApply K ρ₁ + krausApply K ρ₂ :=
  (krausLinear K).map_add ρ₁ ρ₂

/-- Complex scalar homogeneity of the Kraus operator-sum map `krausApply` in the input operator
$\rho$. -/
lemma krausApply_smul {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    (c : ℂ) (ρ : H →ₗ[ℂ] H) :
    krausApply K (c • ρ) = c • krausApply K ρ :=
  (krausLinear K).map_smul c ρ

/-- Real scalar homogeneity of the Kraus operator-sum map `krausApply` in the input operator
$\rho$. -/
lemma krausApply_real_smul {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    (r : ℝ) (ρ : H →ₗ[ℂ] H) :
    krausApply K (r • ρ) = r • krausApply K ρ := by
  rw [← Complex.coe_smul, krausApply_smul, Complex.coe_smul]

/-- Evaluation of the Kraus operator-sum map `krausApply` at the zero operator $0$. -/
@[simp]
lemma krausApply_zero {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H)) :
    krausApply K (0 : H →ₗ[ℂ] H) = 0 :=
  (krausLinear K).map_zero

/-- Trace-preservation (completeness) condition $\sum_{i \in \iota} K_i^\dagger K_i = \mathrm{id}_H$
for a finite family of Kraus operators $K : \iota \to (H \to_{\mathbb{C}} H)$. -/
@[expose] def IsTracePreservingKraus {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H)) : Prop :=
  ∑ i : ι, LinearMap.adjoint (K i) * K i = 1

/-- Unfolding characterization of `IsTracePreservingKraus`:
$\sum_{i \in \iota} K_i^\dagger K_i = \mathrm{id}_H$. -/
@[simp, grind =]
lemma isTracePreservingKraus_iff {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H)) :
    IsTracePreservingKraus K ↔ ∑ i : ι, LinearMap.adjoint (K i) * K i = 1 :=
  Iff.rfl

/-- For a trace-preserving Kraus family $K$,
$\sum_{i \in \iota} K_i^\dagger K_i = \mathrm{id}_H$. -/
lemma IsTracePreservingKraus.sum_adjoint_mul_eq_one {ι : Type*} [Fintype ι]
    {K : ι → (H →ₗ[ℂ] H)} (hK : IsTracePreservingKraus K) :
    ∑ i : ι, LinearMap.adjoint (K i) * K i = 1 :=
  hK

/-- On a nontrivial finite-dimensional complex inner product space $H$, the zero Kraus family
$0 : \iota \to (H \to_{\mathbb{C}} H)$ is not trace-preserving. -/
lemma not_isTracePreservingKraus_zero [Nontrivial H] (ι : Type*) [Fintype ι] :
    ¬ IsTracePreservingKraus (0 : ι → (H →ₗ[ℂ] H)) := by
  rw [isTracePreservingKraus_iff]
  simp [zero_ne_one]

/-- Complete positivity (positivity preservation): for any finite Kraus operator family
$K : \iota \to (H \to_{\mathbb{C}} H)$ and any positive operator $\rho : H \to_{\mathbb{C}} H$,
the operator $\Phi_K(\rho) = \sum_{i \in \iota} K_i \rho K_i^\dagger$ is positive. -/
theorem krausApply_isPositive {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) :
    (krausApply K ρ).IsPositive := by
  rw [krausApply_def]
  exact LinearMap.isPositive_sum Finset.univ fun i _ ↦ hρ.conj_adjoint (K i)

/-- Trace preservation: if $K : \iota \to (H \to_{\mathbb{C}} H)$ is a trace-preserving Kraus
family, then $\mathrm{Tr}(\Phi_K(\rho)) = \mathrm{Tr}(\rho)$ for every linear operator
$\rho : H \to_{\mathbb{C}} H$. -/
theorem IsTracePreservingKraus.trace_krausApply {ι : Type*} [Fintype ι]
    {K : ι → (H →ₗ[ℂ] H)} (hK : IsTracePreservingKraus K) (ρ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (krausApply K ρ) = LinearMap.trace ℂ H ρ := by
  rw [krausApply_def, map_sum]
  have hterm : ∀ i : ι,
      LinearMap.trace ℂ H (K i * ρ * LinearMap.adjoint (K i)) =
        LinearMap.trace ℂ H ((LinearMap.adjoint (K i) * K i) * ρ) := fun i ↦ by
    rw [LinearMap.trace_mul_comm, ← mul_assoc]
  simp_rw [hterm]
  rw [← map_sum, ← Finset.sum_mul, hK.sum_adjoint_mul_eq_one, one_mul]

/-- Density-operator preservation: if $K : \iota \to (H \to_{\mathbb{C}} H)$ is a
trace-preserving Kraus family and $\rho : H \to_{\mathbb{C}} H$ is a density operator, then
$\Phi_K(\rho)$ is a density operator. -/
theorem IsTracePreservingKraus.isDensityOperator_krausApply {ι : Type*} [Fintype ι]
    {K : ι → (H →ₗ[ℂ] H)} (hK : IsTracePreservingKraus K)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (krausApply K ρ) :=
  (isDensityOperator_iff _).mpr
    ⟨krausApply_isPositive K hρ.isPositive, hK.trace_krausApply ρ ▸ hρ.trace_eq_one⟩

/-- Action of a Kraus operator-sum map on a rank-one outer product $|\psi\rangle\langle\psi|$:
$\Phi_K(|\psi\rangle\langle\psi|) = \sum_{i \in \iota} |K_i\psi\rangle\langle K_i\psi|$. -/
theorem krausApply_rankOne {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H)) (ψ : H) :
    krausApply K (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) =
      ∑ i : ι, (InnerProductSpace.rankOne ℂ (K i ψ) (K i ψ) : H →ₗ[ℂ] H) := by
  rw [krausApply_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext z
  simp [LinearMap.adjoint_inner_right]

/-- A trace-preserving Kraus channel maps every pure-state rank-one operator
$|\psi\rangle\langle\psi|$ ($\|\psi\| = 1$) to a density operator. -/
theorem IsTracePreservingKraus.isDensityOperator_krausApply_rankOne {ι : Type*} [Fintype ι]
    {K : ι → (H →ₗ[ℂ] H)} (hK : IsTracePreservingKraus K) {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsDensityOperator (krausApply K (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) :=
  hK.isDensityOperator_krausApply (isDensityOperator_rankOne hψ)

/-- For any trace-preserving Kraus family $K : \iota \to (H \to_{\mathbb{C}} H)$ and unit vector
$\psi \in H$ ($\|\psi\| = 1$), the post-measurement norms satisfy
$\sum_{i \in \iota} \|K_i\psi\|^2 = 1$. -/
theorem IsTracePreservingKraus.sum_norm_sq_apply_eq_one {ι : Type*} [Fintype ι]
    {K : ι → (H →ₗ[ℂ] H)} (hK : IsTracePreservingKraus K) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ∑ i : ι, ‖K i ψ‖ ^ 2 = 1 := by
  have htr : LinearMap.trace ℂ H
      (krausApply K (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) = 1 := by
    rw [hK.trace_krausApply, trace_rankOne_self_eq_norm_sq, hψ, Complex.ofReal_one, one_pow]
  rw [krausApply_rankOne, map_sum] at htr
  simp_rw [trace_rankOne_self_eq_norm_sq] at htr
  exact_mod_cast htr

/-- Action of a convex combination of Kraus operator families on $\rho$: for nonnegative weights
$p : \alpha \to \mathbb{R}$, the rescaled Kraus family
`fun q : (a : α) × ι a ↦ (Real.sqrt (p q.1) : ℂ) • K q.1 q.2` satisfies
$\Phi_{\tilde{K}}(\rho) = \sum_{a \in \alpha} p(a)\,\Phi_{K_a}(\rho)$. -/
theorem krausApply_convexCombo {α : Type*} [Fintype α] {ι : α → Type*}
    [∀ a, Fintype (ι a)] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (K : ∀ a, ι a → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    krausApply (fun q : (a : α) × ι a ↦ (Real.sqrt (p q.1) : ℂ) • K q.1 q.2) ρ =
      ∑ a : α, p a • krausApply (K a) ρ := by
  rw [krausApply_def, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [smul_sqrt_adjoint_mul_smul_sqrt (p a) (hp a)]
  rw [← Finset.smul_sum, ← krausApply_def]

/-- Convex combinations of trace-preserving Kraus channels: if each $K_a$ is trace-preserving and
$p : \alpha \to \mathbb{R}$ is a probability weight ($p(a) \ge 0$ and $\sum_a p(a) = 1$), then
`fun q : (a : α) × ι a ↦ (Real.sqrt (p q.1) : ℂ) • K q.1 q.2` is trace-preserving and acts
on every $\rho$ as $\sum_a p(a)\,\Phi_{K_a}(\rho)$. -/
theorem IsTracePreservingKraus.convexCombo {α : Type*} [Fintype α] {ι : α → Type*}
    [∀ a, Fintype (ι a)] {K : ∀ a, ι a → (H →ₗ[ℂ] H)}
    (hK : ∀ a, IsTracePreservingKraus (K a)) {p : α → ℝ}
    (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1) :
    IsTracePreservingKraus
        (fun q : (a : α) × ι a ↦ (Real.sqrt (p q.1) : ℂ) • K q.1 q.2) ∧
      ∀ ρ : H →ₗ[ℂ] H,
        krausApply (fun q : (a : α) × ι a ↦ (Real.sqrt (p q.1) : ℂ) • K q.1 q.2) ρ =
          ∑ a : α, p a • krausApply (K a) ρ := by
  refine ⟨?_, fun ρ ↦ krausApply_convexCombo hp_nonneg K ρ⟩
  rw [isTracePreservingKraus_iff, Fintype.sum_sigma]
  have hterm : ∀ a : α,
      (∑ i : ι a, LinearMap.adjoint ((Real.sqrt (p a) : ℂ) • K a i) *
        ((Real.sqrt (p a) : ℂ) • K a i)) = p a • (1 : H →ₗ[ℂ] H) := fun a ↦ by
    simp_rw [adjoint_smul_sqrt_mul_smul_sqrt (p a) (hp_nonneg a)]
    rw [← Finset.smul_sum, (hK a).sum_adjoint_mul_eq_one]
  simp_rw [hterm, ← Finset.sum_smul, hp_sum, one_smul]

/-- **Rank-One Decomposition Rigidity**: if a finite sum
$\sum_{i \in \iota} |\varphi_i\rangle\langle\varphi_i|$ of rank-one outer products equals a
pure-state rank-one projector $|\psi\rangle\langle\psi|$ ($\|\psi\| = 1$), then every $\varphi_i$
is a scalar multiple $c_i \psi$ with $|c_i|^2 = \|\varphi_i\|^2$, and
$\sum_{i \in \iota} \|\varphi_i\|^2 = 1$. -/
theorem eq_smul_of_sum_rankOne_eq_rankOne {ι : Type*} [Fintype ι] (φ : ι → H)
    {ψ : H} (hψ : ‖ψ‖ = 1)
    (hsum : (∑ i : ι, (InnerProductSpace.rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H)) =
      InnerProductSpace.rankOne ℂ ψ ψ) :
    (∀ i : ι, ∃ c : ℂ, φ i = c • ψ ∧ ‖c‖ ^ 2 = ‖φ i‖ ^ 2) ∧
      ∑ i : ι, ‖φ i‖ ^ 2 = 1 := by
  have htr : LinearMap.trace ℂ H
      (∑ i : ι, (InnerProductSpace.rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H)) =
      LinearMap.trace ℂ H (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) :=
    congrArg (LinearMap.trace ℂ H) hsum
  rw [map_sum] at htr
  simp_rw [trace_rankOne_self_eq_norm_sq] at htr
  rw [hψ, Complex.ofReal_one, one_pow] at htr
  have hsum_norm : ∑ i : ι, ‖φ i‖ ^ 2 = 1 := by
    exact_mod_cast htr
  let P : H →ₗ[ℂ] H := 1 - (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
  have hψ_orth : ∀ x : H, ⟪ψ, P x⟫_ℂ = 0 := fun x ↦ by
    simp [P, inner_sub_right, inner_smul_right, hψ]
  have htr_P : ∀ x : H,
      LinearMap.trace ℂ H (P * (InnerProductSpace.rankOne ℂ x x : H →ₗ[ℂ] H)) =
        (‖P x‖ : ℂ) ^ 2 := fun x ↦ by
    rw [trace_mul_rankOne_self]
    have hPx : ⟪P x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by
      calc
        ⟪P x, P x⟫_ℂ = ⟪x - ⟪ψ, x⟫_ℂ • ψ, P x⟫_ℂ := by simp [P]
        _ = ⟪x, P x⟫_ℂ - starRingEnd ℂ ⟪ψ, x⟫_ℂ * ⟪ψ, P x⟫_ℂ := by
          simp [inner_sub_left, inner_smul_left]
        _ = ⟪x, P x⟫_ℂ := by rw [hψ_orth x, mul_zero, sub_zero]
    rw [← hPx, inner_self_eq_norm_sq_to_K]
    rfl
  have hPψ : P ψ = 0 := by
    simp [P, hψ]
  have htr_sum :
      LinearMap.trace ℂ H
        (P * ∑ i : ι, (InnerProductSpace.rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H)) =
        LinearMap.trace ℂ H (P * (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) :=
    congrArg (fun T : H →ₗ[ℂ] H ↦ LinearMap.trace ℂ H (P * T)) hsum
  rw [Finset.mul_sum, map_sum] at htr_sum
  simp_rw [htr_P] at htr_sum
  rw [hPψ, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero] at htr_sum
  have hsum_P_zero : ∑ i : ι, ‖P (φ i)‖ ^ 2 = 0 := by
    exact_mod_cast htr_sum
  have hP_zero : ∀ i : ι, P (φ i) = 0 := fun i ↦ by
    have hsq : ‖P (φ i)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum_P_zero i
        (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨fun i ↦ ⟨⟪ψ, φ i⟫_ℂ, ?_, ?_⟩, hsum_norm⟩
  · exact sub_eq_zero.mp (by simpa [P] using hP_zero i)
  · have hi : φ i = ⟪ψ, φ i⟫_ℂ • ψ := sub_eq_zero.mp (by simpa [P] using hP_zero i)
    calc
      ‖⟪ψ, φ i⟫_ℂ‖ ^ 2 = (‖⟪ψ, φ i⟫_ℂ‖ * ‖ψ‖) ^ 2 := by
        rw [hψ, mul_one]
      _ = ‖⟪ψ, φ i⟫_ℂ • ψ‖ ^ 2 := by rw [norm_smul]
      _ = ‖φ i‖ ^ 2 := by rw [← hi]

/-- **Pure-State Rank-One Extreme-Point Theorem**: if a trace-preserving Kraus channel
$K : \iota \to (H \to_{\mathbb{C}} H)$ maps a pure state $|\psi\rangle\langle\psi|$
($\|\psi\| = 1$) to a pure state $|\varphi\rangle\langle\varphi|$ ($\|\varphi\| = 1$), then
for every $i \in \iota$ there exists $c_i \in \mathbb{C}$ such that $K_i\psi = c_i\varphi$ and
$|c_i|^2 = \|K_i\psi\|^2$, and $\sum_{i \in \iota} \|K_i\psi\|^2 = 1$. -/
theorem IsTracePreservingKraus.apply_eq_smul_of_krausApply_rankOne {ι : Type*} [Fintype ι]
    {K : ι → (H →ₗ[ℂ] H)} (hK : IsTracePreservingKraus K) {ψ φ : H}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hkraus : krausApply K (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) =
      InnerProductSpace.rankOne ℂ φ φ) :
    (∀ i : ι, ∃ c : ℂ, K i ψ = c • φ ∧ ‖c‖ ^ 2 = ‖K i ψ‖ ^ 2) ∧
      ∑ i : ι, ‖K i ψ‖ ^ 2 = 1 := by
  rw [krausApply_rankOne] at hkraus
  exact ⟨(eq_smul_of_sum_rankOne_eq_rankOne (fun i ↦ K i ψ) hφ hkraus).1,
    hK.sum_norm_sq_apply_eq_one hψ⟩

end QuantumInformation

end KrausChannels

section KrausChannelWitnesses

open scoped InnerProductSpace

namespace QuantumInformation

/-- Non-vacuity witness: on the nontrivial $2$-dimensional Hilbert space $\mathbb{C}^2$ with
index type `Bool`, there exists a trace-preserving Kraus operator family. -/
theorem exists_isTracePreservingKraus :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (K : ι → (H →ₗ[ℂ] H)),
      IsTracePreservingKraus K := by
  let H := EuclideanSpace ℂ (Fin 2)
  let K : Bool → (H →ₗ[ℂ] H) :=
    fun _ ↦ (Real.sqrt 2 : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
    Bool, inferInstance, inferInstance, K, ?_⟩
  rw [isTracePreservingKraus_iff, Fintype.sum_bool]
  have hhalf : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  simp only [K, map_smulₛₗ, LinearMap.adjoint_one, mul_smul_comm, smul_smul, hconj, hhalf,
    mul_one, ← add_smul]
  norm_num

/-- Non-tautology (sharpness) witness: on the nontrivial $2$-dimensional Hilbert space
$\mathbb{C}^2$ with index type `Bool`, there exists a Kraus operator family that is not
trace-preserving. -/
theorem exists_not_isTracePreservingKraus :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (K : ι → (H →ₗ[ℂ] H)),
      ¬ IsTracePreservingKraus K :=
  ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    Bool, inferInstance, inferInstance, 0, not_isTracePreservingKraus_zero Bool⟩

end QuantumInformation

end KrausChannelWitnesses
