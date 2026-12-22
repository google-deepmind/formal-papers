module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Linarith

/-!
# Bipartite Tensor-Product Separability in Hilbert Spaces

This module formalizes bipartite tensor-product decompositions, pure product vectors, separable and
non-separable normalized quantum states, prime-dimension indivisibility, and vacuum-mode invariance
in complex inner product spaces under standard Lean axioms.

## Main declarations

- `QuantumInformation.IsProductVector`: predicate characterizing pure tensors `ψ₁ ⊗ₜ[ℂ] ψ₂` in a
  complex tensor product `H₁ ⊗[ℂ] H₂`.
- `QuantumInformation.IsBipartiteDecomposition`: nontrivial bipartite Hilbert-space tensor-product
  decomposition `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H` requiring `1 < Module.rank ℂ H₁`, `1 < Module.rank ℂ H₂`,
  and preservation of the tensor-product inner product on pure tensors.
- `QuantumInformation.IsBipartiteDecomposition.norm_tmul`,
  `QuantumInformation.IsBipartiteDecomposition.finrank_bounds`,
  `QuantumInformation.IsBipartiteDecomposition.rank_lt_of_finite`: norm multiplicativity on pure
  tensors and strict factor-dimension bounds on finite-dimensional spaces.
- `QuantumInformation.IsSeparableQuantumState`, `QuantumInformation.IsNonSeparableQuantumState`,
  `QuantumInformation.IsIntrinsicallyNonSeparableState`: separability and non-separability of a
  normalized quantum state relative to a fixed bipartite decomposition, and intrinsic
  non-separability across all bipartite decompositions.
- `QuantumInformation.not_isBipartiteDecomposition_of_prime_finrank`,
  `QuantumInformation.IsNormalizedState.isNonSeparableQuantumState_of_prime_finrank`,
  `QuantumInformation.IsNormalizedState.isIntrinsicallyNonSeparableState_of_prime_finrank`:
  indivisibility of prime-dimensional complex inner product spaces and intrinsic non-separability
  of every normalized state therein.
- `QuantumInformation.not_isBipartiteDecomposition_vacuum_right`,
  `QuantumInformation.not_isBipartiteDecomposition_vacuum_left`,
  `QuantumInformation.IsNormalizedState.isNonSeparableQuantumState_vacuum_right`,
  `QuantumInformation.IsNormalizedState.isNonSeparableQuantumState_vacuum_left`,
  `QuantumInformation.nonempty_linearEquiv_tensor_vacuum_right`,
  `QuantumInformation.nonempty_linearEquiv_tensor_vacuum_left`,
  `QuantumInformation.rank_tensor_vacuum_right`, `QuantumInformation.rank_tensor_vacuum_left`:
  invariance of non-separability, linear equivalence class, and cardinal rank under tensoring with
  a one-dimensional vacuum mode.
- `QuantumInformation.exists_isBipartiteDecomposition`,
  `QuantumInformation.exists_isSeparableQuantumState`,
  `QuantumInformation.exists_isNonSeparableQuantumState`,
  `QuantumInformation.exists_isIntrinsicallyNonSeparableState`,
  `QuantumInformation.exists_not_isIntrinsicallyNonSeparableState`: non-vacuity and separation
  witnesses constructed on two-qubit and single-qubit Euclidean spaces.

## References

* Liam P. McGuinness, *Genuine certifiable randomness from a black-box*, arXiv:2603.00401 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace TensorProduct

namespace QuantumInformation

universe u

section ProductVectors

variable {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁] [AddCommGroup H₂] [Module ℂ H₂]

/-- A vector $\Psi \in H_1 \otimes_{\mathbb{C}} H_2$ is a pure product vector if it can be written
in the form $\psi_1 \otimes \psi_2$ for some $\psi_1 \in H_1$ and $\psi_2 \in H_2$. -/
def IsProductVector (Ψ : H₁ ⊗[ℂ] H₂) : Prop :=
  ∃ (ψ₁ : H₁) (ψ₂ : H₂), Ψ = ψ₁ ⊗ₜ[ℂ] ψ₂

/-- Definitional expansion of `IsProductVector`. -/
theorem isProductVector_def (Ψ : H₁ ⊗[ℂ] H₂) :
    IsProductVector Ψ = (∃ (ψ₁ : H₁) (ψ₂ : H₂), Ψ = ψ₁ ⊗ₜ[ℂ] ψ₂) := by
  rfl

/-- Characterization of `IsProductVector` as an existential over pure tensors. -/
@[simp, grind =]
theorem isProductVector_iff (Ψ : H₁ ⊗[ℂ] H₂) :
    IsProductVector Ψ ↔ ∃ (ψ₁ : H₁) (ψ₂ : H₂), Ψ = ψ₁ ⊗ₜ[ℂ] ψ₂ := by
  rfl

/-- Every pure tensor $\psi_1 \otimes \psi_2$ is a product vector. -/
theorem isProductVector_tmul (ψ₁ : H₁) (ψ₂ : H₂) :
    IsProductVector (ψ₁ ⊗ₜ[ℂ] ψ₂) :=
  ⟨ψ₁, ψ₂, rfl⟩

end ProductVectors

section BipartiteDecompositions

variable {H₁ H₂ H : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A $\mathbb{C}$-linear equivalence $e : H_1 \otimes_{\mathbb{C}} H_2 \simeq_{\mathbb{C}} H$
between complex inner product spaces is a nontrivial bipartite Hilbert-space tensor-product
decomposition of $H$ if both factor spaces have complex cardinal rank strictly greater than $1$
and $e$ preserves the tensor-product inner product on pure tensors. -/
def IsBipartiteDecomposition (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) : Prop :=
  1 < Module.rank ℂ H₁ ∧ 1 < Module.rank ℂ H₂ ∧
    ∀ (u₁ u₂ : H₁) (v₁ v₂ : H₂),
      ⟪e (u₁ ⊗ₜ[ℂ] v₁), e (u₂ ⊗ₜ[ℂ] v₂)⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ

/-- Definitional expansion of `IsBipartiteDecomposition`. -/
theorem isBipartiteDecomposition_def (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) :
    IsBipartiteDecomposition e =
      (1 < Module.rank ℂ H₁ ∧ 1 < Module.rank ℂ H₂ ∧
        ∀ (u₁ u₂ : H₁) (v₁ v₂ : H₂),
          ⟪e (u₁ ⊗ₜ[ℂ] v₁), e (u₂ ⊗ₜ[ℂ] v₂)⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ) := by
  rfl

/-- Characterization of `IsBipartiteDecomposition`. -/
@[simp, grind =]
theorem isBipartiteDecomposition_iff (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) :
    IsBipartiteDecomposition e ↔
      1 < Module.rank ℂ H₁ ∧ 1 < Module.rank ℂ H₂ ∧
        ∀ (u₁ u₂ : H₁) (v₁ v₂ : H₂),
          ⟪e (u₁ ⊗ₜ[ℂ] v₁), e (u₂ ⊗ₜ[ℂ] v₂)⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rfl

/-- A bipartite Hilbert-space tensor decomposition preserves norms on pure tensors:
$\|e(\psi_1 \otimes \psi_2)\| = \|\psi_1\| \cdot \|\psi_2\|$. -/
theorem IsBipartiteDecomposition.norm_tmul
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) (ψ₁ : H₁) (ψ₂ : H₂) :
    ‖e (ψ₁ ⊗ₜ[ℂ] ψ₂)‖ = ‖ψ₁‖ * ‖ψ₂‖ := by
  have hsq : ‖e (ψ₁ ⊗ₜ[ℂ] ψ₂)‖ ^ 2 = (‖ψ₁‖ * ‖ψ₂‖) ^ 2 := by
    have hc := he.2.2 ψ₁ ψ₁ ψ₂ ψ₂
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hc
    have hre : ‖e (ψ₁ ⊗ₜ[ℂ] ψ₂)‖ ^ 2 = ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 := by exact_mod_cast hc
    linarith [hre, mul_pow ‖ψ₁‖ ‖ψ₂‖ 2]
  nlinarith [norm_nonneg (e (ψ₁ ⊗ₜ[ℂ] ψ₂)), mul_nonneg (norm_nonneg ψ₁) (norm_nonneg ψ₂)]

private lemma exists_ne_zero_of_one_lt_rank {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hr : 1 < Module.rank ℂ V) : ∃ v : V, v ≠ 0 := by
  by_contra hall
  push Not at hall
  have : Subsingleton V := ⟨fun x y ↦ by rw [hall x, hall y]⟩
  have hzero : Module.rank ℂ V = 0 := rank_subsingleton' ℂ V
  rw [hzero] at hr
  exact not_lt_of_ge zero_le_one hr

private lemma IsBipartiteDecomposition.nontrivial_target
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) : Nontrivial H := by
  rcases exists_ne_zero_of_one_lt_rank he.1 with ⟨v₁, hv₁⟩
  rcases exists_ne_zero_of_one_lt_rank he.2.1 with ⟨v₂, hv₂⟩
  refine ⟨⟨e (v₁ ⊗ₜ[ℂ] v₂), 0, ?_⟩⟩
  intro h0
  have hnorm : ‖e (v₁ ⊗ₜ[ℂ] v₂)‖ = 0 := by rw [h0, norm_zero]
  rw [he.norm_tmul v₁ v₂] at hnorm
  rcases mul_eq_zero.mp hnorm with h1 | h2
  · exact hv₁ (norm_eq_zero.mp h1)
  · exact hv₂ (norm_eq_zero.mp h2)

private lemma IsBipartiteDecomposition.finite_left [Module.Finite ℂ H]
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) : Module.Finite ℂ H₁ := by
  rcases exists_ne_zero_of_one_lt_rank he.2.1 with ⟨v₂, hv₂⟩
  let f : H₁ →ₗ[ℂ] H := e.toLinearMap.comp ((TensorProduct.mk ℂ H₁ H₂).flip v₂)
  refine Module.Finite.of_injective f ?_
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hnorm : ‖e (u ⊗ₜ[ℂ] v₂)‖ = 0 := by simpa [f] using congr_arg norm hu
  rw [he.norm_tmul u v₂] at hnorm
  exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_right (norm_ne_zero_iff.mpr hv₂))

private lemma IsBipartiteDecomposition.finite_right [Module.Finite ℂ H]
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) : Module.Finite ℂ H₂ := by
  rcases exists_ne_zero_of_one_lt_rank he.1 with ⟨v₁, hv₁⟩
  let g : H₂ →ₗ[ℂ] H := e.toLinearMap.comp (TensorProduct.mk ℂ H₁ H₂ v₁)
  refine Module.Finite.of_injective g ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hnorm : ‖e (v₁ ⊗ₜ[ℂ] v)‖ = 0 := by simpa [g] using congr_arg norm hv
  rw [he.norm_tmul v₁ v] at hnorm
  exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left (norm_ne_zero_iff.mpr hv₁))

/-- On any finite-dimensional complex inner product space $H$, every bipartite tensor-product
decomposition $e : H_1 \otimes_{\mathbb{C}} H_2 \simeq_{\mathbb{C}} H$ satisfies
$1 < \dim_{\mathbb{C}} H_i < \dim_{\mathbb{C}} H$ for both factors $i = 1, 2$. -/
theorem IsBipartiteDecomposition.finrank_bounds [Module.Finite ℂ H]
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) :
    1 < Module.finrank ℂ H₁ ∧ Module.finrank ℂ H₁ < Module.finrank ℂ H ∧
      1 < Module.finrank ℂ H₂ ∧ Module.finrank ℂ H₂ < Module.finrank ℂ H := by
  have : Nontrivial H := he.nontrivial_target
  rcases he with ⟨hr₁, hr₂, _⟩
  have hmul : Module.finrank ℂ H = Module.finrank ℂ H₁ * Module.finrank ℂ H₂ := by
    rw [← e.finrank_eq, Module.finrank_tensorProduct]
  have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
  have hne₁_0 : Module.finrank ℂ H₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have hne₂_0 : Module.finrank ℂ H₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hne₁_1 : Module.finrank ℂ H₁ ≠ 1 :=
    fun h1 ↦ hr₁.ne' (Module.rank_eq_one_iff_finrank_eq_one.mpr h1)
  have hne₂_1 : Module.finrank ℂ H₂ ≠ 1 :=
    fun h1 ↦ hr₂.ne' (Module.rank_eq_one_iff_finrank_eq_one.mpr h1)
  have hd₁ : 1 < Module.finrank ℂ H₁ := by omega
  have hd₂ : 1 < Module.finrank ℂ H₂ := by omega
  exact ⟨hd₁, by nlinarith, hd₂, by nlinarith⟩

end BipartiteDecompositions

/-- On any finite-dimensional complex inner product space $H$, every bipartite tensor-product
decomposition $e : H_1 \otimes_{\mathbb{C}} H_2 \simeq_{\mathbb{C}} H$ yields strict cardinal rank
bounds $\mathrm{rank}_{\mathbb{C}}(H_1) < \mathrm{rank}_{\mathbb{C}}(H)$ and
$\mathrm{rank}_{\mathbb{C}}(H_2) < \mathrm{rank}_{\mathbb{C}}(H)$. -/
theorem IsBipartiteDecomposition.rank_lt_of_finite {H₁ H₂ H : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Module.Finite ℂ H]
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} (he : IsBipartiteDecomposition e) :
    Module.rank ℂ H₁ < Module.rank ℂ H ∧ Module.rank ℂ H₂ < Module.rank ℂ H := by
  have : Module.Finite ℂ H₁ := he.finite_left
  have : Module.Finite ℂ H₂ := he.finite_right
  rcases he.finrank_bounds with ⟨_, h₁lt, _, h₂lt⟩
  rw [← Module.finrank_eq_rank (R := ℂ) (M := H₁),
    ← Module.finrank_eq_rank (R := ℂ) (M := H₂),
    ← Module.finrank_eq_rank (R := ℂ) (M := H)]
  exact ⟨Nat.cast_lt.mpr h₁lt, Nat.cast_lt.mpr h₂lt⟩

section SeparableStates

variable {H₁ H₂ H : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Relative to a fixed linear equivalence $e : H_1 \otimes_{\mathbb{C}} H_2 \simeq_{\mathbb{C}} H$,
a vector $\psi \in H$ is a separable quantum state if $\psi$ is normalized, $e$ is a nontrivial
bipartite Hilbert-space decomposition, and $\psi = e(\psi_1 \otimes \psi_2)$ for normalized states
$\psi_1 \in H_1$ and $\psi_2 \in H_2$. -/
def IsSeparableQuantumState (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) : Prop :=
  IsNormalizedState ψ ∧ IsBipartiteDecomposition e ∧
    ∃ (ψ₁ : H₁) (ψ₂ : H₂),
      IsNormalizedState ψ₁ ∧ IsNormalizedState ψ₂ ∧ e (ψ₁ ⊗ₜ[ℂ] ψ₂) = ψ

/-- Definitional expansion of `IsSeparableQuantumState`. -/
theorem isSeparableQuantumState_def (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsSeparableQuantumState e ψ =
      (IsNormalizedState ψ ∧ IsBipartiteDecomposition e ∧
        ∃ (ψ₁ : H₁) (ψ₂ : H₂),
          IsNormalizedState ψ₁ ∧ IsNormalizedState ψ₂ ∧ e (ψ₁ ⊗ₜ[ℂ] ψ₂) = ψ) := by
  rfl

/-- Characterization of `IsSeparableQuantumState`. -/
@[simp, grind =]
theorem isSeparableQuantumState_iff (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsSeparableQuantumState e ψ ↔
      IsNormalizedState ψ ∧ IsBipartiteDecomposition e ∧
        ∃ (ψ₁ : H₁) (ψ₂ : H₂),
          IsNormalizedState ψ₁ ∧ IsNormalizedState ψ₂ ∧ e (ψ₁ ⊗ₜ[ℂ] ψ₂) = ψ := by
  rfl

/-- Pulling back a separable quantum state along the inverse equivalence $e^{-1}$ yields a pure
product vector in $H_1 \otimes_{\mathbb{C}} H_2$. -/
theorem IsSeparableQuantumState.isProductVector_symm
    {e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H} {ψ : H} (hsep : IsSeparableQuantumState e ψ) :
    IsProductVector (e.symm ψ) := by
  rcases hsep with ⟨_, _, ψ₁, ψ₂, _, _, rfl⟩
  exact ⟨ψ₁, ψ₂, e.symm_apply_apply _⟩

/-- Relative to a fixed linear equivalence $e : H_1 \otimes_{\mathbb{C}} H_2 \simeq_{\mathbb{C}} H$,
a vector $\psi \in H$ is a non-separable quantum state if it is normalized and not separable with
respect to $e$. -/
def IsNonSeparableQuantumState (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) : Prop :=
  IsNormalizedState ψ ∧ ¬ IsSeparableQuantumState e ψ

/-- Definitional expansion of `IsNonSeparableQuantumState`. -/
theorem isNonSeparableQuantumState_def (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsNonSeparableQuantumState e ψ =
      (IsNormalizedState ψ ∧ ¬ IsSeparableQuantumState e ψ) := by
  rfl

/-- Characterization of `IsNonSeparableQuantumState`. -/
@[simp, grind =]
theorem isNonSeparableQuantumState_iff (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H) :
    IsNonSeparableQuantumState e ψ ↔
      IsNormalizedState ψ ∧ ¬ IsSeparableQuantumState e ψ := by
  rfl

end SeparableStates

section IntrinsicNonSeparability

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A vector $\psi \in H$ is an intrinsically non-separable quantum state if it is normalized and
fails to be separable with respect to every nontrivial bipartite Hilbert-space tensor-product
decomposition of $H$. -/
def IsIntrinsicallyNonSeparableState (ψ : H) : Prop :=
  IsNormalizedState ψ ∧
    ∀ {H₁ H₂ : Type u}
      [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
      (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H),
      IsBipartiteDecomposition e → ¬ IsSeparableQuantumState e ψ

/-- Definitional expansion of `IsIntrinsicallyNonSeparableState`. -/
theorem isIntrinsicallyNonSeparableState_def (ψ : H) :
    IsIntrinsicallyNonSeparableState ψ =
      (IsNormalizedState ψ ∧
        ∀ {H₁ H₂ : Type u}
          [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
          [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
          (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H),
          IsBipartiteDecomposition e → ¬ IsSeparableQuantumState e ψ) := by
  rfl

/-- Characterization of `IsIntrinsicallyNonSeparableState`. -/
@[simp, grind =]
theorem isIntrinsicallyNonSeparableState_iff (ψ : H) :
    IsIntrinsicallyNonSeparableState ψ ↔
      IsNormalizedState ψ ∧
        ∀ {H₁ H₂ : Type u}
          [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
          [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
          (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H),
          IsBipartiteDecomposition e → ¬ IsSeparableQuantumState e ψ := by
  rfl

end IntrinsicNonSeparability

section PrimeAndVacuum

/-- No complex inner product space $H$ of prime dimension $\dim_{\mathbb{C}} H$ admits a nontrivial
bipartite Hilbert-space tensor-product decomposition $e : H_1 \otimes_{\mathbb{C}} H_2
\simeq_{\mathbb{C}} H$. -/
theorem not_isBipartiteDecomposition_of_prime_finrank {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp : Nat.Prime (Module.finrank ℂ H)) (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) :
    ¬ IsBipartiteDecomposition e := by
  rintro ⟨hr₁, hr₂, _⟩
  have hmul : Module.finrank ℂ H = Module.finrank ℂ H₁ * Module.finrank ℂ H₂ := by
    rw [← e.finrank_eq, Module.finrank_tensorProduct]
  have hpos : 0 < Module.finrank ℂ H := hp.pos
  have hne₁_0 : Module.finrank ℂ H₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have hne₂_0 : Module.finrank ℂ H₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hne₁_1 : Module.finrank ℂ H₁ ≠ 1 :=
    fun h1 ↦ hr₁.ne' (Module.rank_eq_one_iff_finrank_eq_one.mpr h1)
  have hne₂_1 : Module.finrank ℂ H₂ ≠ 1 :=
    fun h1 ↦ hr₂.ne' (Module.rank_eq_one_iff_finrank_eq_one.mpr h1)
  have hd₁ : 1 < Module.finrank ℂ H₁ := by omega
  have hd₂ : 1 < Module.finrank ℂ H₂ := by omega
  rcases hp.eq_one_or_self_of_dvd (Module.finrank ℂ H₁) ⟨Module.finrank ℂ H₂, hmul⟩ with h1 | hself
  · omega
  · nlinarith

/-- In a complex inner product space $H$ of prime dimension, every normalized state is non-separable
with respect to every candidate linear equivalence
$e : H_1 \otimes_{\mathbb{C}} H_2 \simeq_{\mathbb{C}} H$. -/
theorem IsNormalizedState.isNonSeparableQuantumState_of_prime_finrank {H₁ H₂ H : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp : Nat.Prime (Module.finrank ℂ H)) (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H)
    {ψ : H} (hψ : IsNormalizedState ψ) :
    IsNonSeparableQuantumState e ψ :=
  ⟨hψ, fun hsep ↦ not_isBipartiteDecomposition_of_prime_finrank hp e hsep.2.1⟩

/-- In a complex inner product space $H$ of prime dimension, every normalized state is intrinsically
non-separable across all bipartite Hilbert-space tensor-product decompositions. -/
theorem IsNormalizedState.isIntrinsicallyNonSeparableState_of_prime_finrank {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hp : Nat.Prime (Module.finrank ℂ H)) {ψ : H} (hψ : IsNormalizedState ψ) :
    IsIntrinsicallyNonSeparableState ψ :=
  ⟨hψ, fun e he _ ↦ not_isBipartiteDecomposition_of_prime_finrank hp e he⟩

/-- Tensoring on the right with a one-dimensional vacuum mode space $V$
($\mathrm{rank}_{\mathbb{C}}(V) = 1$) never defines a nontrivial bipartite decomposition. -/
theorem not_isBipartiteDecomposition_vacuum_right {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (hV : Module.rank ℂ V = 1) (e : H ⊗[ℂ] V ≃ₗ[ℂ] W) :
    ¬ IsBipartiteDecomposition e :=
  fun ⟨_, hr₂, _⟩ ↦ hr₂.ne' hV

/-- Tensoring on the left with a one-dimensional vacuum mode space $V$
($\mathrm{rank}_{\mathbb{C}}(V) = 1$) never defines a nontrivial bipartite decomposition. -/
theorem not_isBipartiteDecomposition_vacuum_left {V H W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (hV : Module.rank ℂ V = 1) (e : V ⊗[ℂ] H ≃ₗ[ℂ] W) :
    ¬ IsBipartiteDecomposition e :=
  fun ⟨hr₁, _, _⟩ ↦ hr₁.ne' hV

/-- Tensoring on the right with a one-dimensional vacuum mode space $V$ never turns a normalized
state into a separable quantum state. -/
theorem IsNormalizedState.isNonSeparableQuantumState_vacuum_right {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (hV : Module.rank ℂ V = 1) (e : H ⊗[ℂ] V ≃ₗ[ℂ] W)
    {ψ : W} (hψ : IsNormalizedState ψ) :
    IsNonSeparableQuantumState e ψ :=
  ⟨hψ, fun hsep ↦ not_isBipartiteDecomposition_vacuum_right hV e hsep.2.1⟩

/-- Tensoring on the left with a one-dimensional vacuum mode space $V$ never turns a normalized
state into a separable quantum state. -/
theorem IsNormalizedState.isNonSeparableQuantumState_vacuum_left {V H W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (hV : Module.rank ℂ V = 1) (e : V ⊗[ℂ] H ≃ₗ[ℂ] W)
    {ψ : W} (hψ : IsNormalizedState ψ) :
    IsNonSeparableQuantumState e ψ :=
  ⟨hψ, fun hsep ↦ not_isBipartiteDecomposition_vacuum_left hV e hsep.2.1⟩

/-- Tensoring any complex vector space $H$ on the right with a one-dimensional vacuum mode space
$V$ ($\mathrm{rank}_{\mathbb{C}}(V) = 1$) produces a space linearly isomorphic to $H$. -/
theorem nonempty_linearEquiv_tensor_vacuum_right (H V : Type*)
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (hV : Module.rank ℂ V = 1) :
    Nonempty ((H ⊗[ℂ] V) ≃ₗ[ℂ] H) := by
  rcases Module.nonempty_linearEquiv_iff_rank_eq_one.mpr hV with ⟨eV⟩
  exact ⟨(TensorProduct.congr (LinearEquiv.refl ℂ H) eV.symm).trans (TensorProduct.rid ℂ H)⟩

/-- Tensoring a one-dimensional vacuum mode space $V$ ($\mathrm{rank}_{\mathbb{C}}(V) = 1$) on the
left with any complex vector space $H$ produces a space linearly isomorphic to $H$. -/
theorem nonempty_linearEquiv_tensor_vacuum_left (V H : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    (hV : Module.rank ℂ V = 1) :
    Nonempty ((V ⊗[ℂ] H) ≃ₗ[ℂ] H) := by
  rcases Module.nonempty_linearEquiv_iff_rank_eq_one.mpr hV with ⟨eV⟩
  exact ⟨(TensorProduct.congr eV.symm (LinearEquiv.refl ℂ H)).trans (TensorProduct.lid ℂ H)⟩

/-- Tensoring a complex vector space $H$ on the right with a one-dimensional vacuum mode space $V$
preserves the cardinal dimension $\mathrm{rank}_{\mathbb{C}}$. -/
theorem rank_tensor_vacuum_right (H V : Type u) [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (hV : Module.rank ℂ V = 1) :
    Module.rank ℂ (H ⊗[ℂ] V) = Module.rank ℂ H := by
  rw [rank_tensorProduct', hV, mul_one]

/-- Tensoring a one-dimensional vacuum mode space $V$ on the left with a complex vector space $H$
preserves the cardinal dimension $\mathrm{rank}_{\mathbb{C}}$. -/
theorem rank_tensor_vacuum_left (V H : Type u) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] (hV : Module.rank ℂ V = 1) :
    Module.rank ℂ (V ⊗[ℂ] H) = Module.rank ℂ H := by
  rw [rank_tensorProduct', hV, one_mul]

end PrimeAndVacuum

section Witnesses

private noncomputable def twoQubitTensorMap :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ u.ofLp p.1 * v.ofLp p.2)
          map_add' := fun v₁ v₂ ↦ by ext p; simp [mul_add]
          map_smul' := fun c v ↦ by ext p; simp [mul_left_comm] }
      map_add' := fun u₁ u₂ ↦ by ext v p; simp [add_mul]
      map_smul' := fun c u ↦ by ext v p; simp [mul_assoc] }

private noncomputable def twoQubitTensorInv :
    EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun w :=
    ∑ p : Fin 2 × Fin 2,
      w.ofLp p • (EuclideanSpace.single p.1 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single p.2 (1 : ℂ))
  map_add' w₁ w₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

private lemma euclidean_fin_two_eq_sum (u : EuclideanSpace ℂ (Fin 2)) :
    u = ∑ i : Fin 2, u.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  fin_cases j <;> simp

private lemma twoQubitTensorInv_tmul (u v : EuclideanSpace ℂ (Fin 2)) :
    twoQubitTensorInv (twoQubitTensorMap (u ⊗ₜ[ℂ] v)) = u ⊗ₜ[ℂ] v := by
  have h1 :
      twoQubitTensorInv (twoQubitTensorMap (u ⊗ₜ[ℂ] v)) =
        (∑ i : Fin 2, u.ofLp i • EuclideanSpace.single i (1 : ℂ)) ⊗ₜ[ℂ]
          (∑ j : Fin 2, v.ofLp j • EuclideanSpace.single j (1 : ℂ)) := by
    simp only [twoQubitTensorInv, twoQubitTensorMap, TensorProduct.lift.tmul, LinearMap.coe_mk,
      AddHom.coe_mk, Fintype.sum_prod_type, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.smul_tmul', smul_smul, mul_comm]
  rw [h1, ← euclidean_fin_two_eq_sum u, ← euclidean_fin_two_eq_sum v]

private noncomputable def twoQubitTensorEquiv :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  LinearEquiv.ofLinearMap twoQubitTensorMap twoQubitTensorInv
    (by
      ext w p
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [twoQubitTensorInv, twoQubitTensorMap, Fintype.sum_prod_type, Fin.sum_univ_two])
    (by
      apply TensorProduct.ext'
      intro u v
      exact twoQubitTensorInv_tmul u v)

private lemma twoQubitTensorEquiv_tmul_ofLp (u v : EuclideanSpace ℂ (Fin 2))
    (p : Fin 2 × Fin 2) :
    (twoQubitTensorEquiv (u ⊗ₜ[ℂ] v)).ofLp p = u.ofLp p.1 * v.ofLp p.2 :=
  rfl

private lemma isBipartiteDecomposition_twoQubitTensorEquiv :
    IsBipartiteDecomposition twoQubitTensorEquiv := by
  have hrank : 1 < Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨hrank, hrank, fun u₁ u₂ v₁ v₂ ↦ ?_⟩
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    twoQubitTensorEquiv_tmul_ofLp, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma isSeparableQuantumState_twoQubit_single :
    IsSeparableQuantumState twoQubitTensorEquiv
      (EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ)) := by
  refine ⟨by simp, isBipartiteDecomposition_twoQubitTensorEquiv,
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
    isNormalizedState_single_one_fin_two, isNormalizedState_single_one_fin_two, ?_⟩
  ext p
  rw [twoQubitTensorEquiv_tmul_ofLp]
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

private noncomputable def bellState : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) +
      EuclideanSpace.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ))

private lemma isNormalizedState_bellState : IsNormalizedState bellState := by
  rw [isNormalizedState_iff, bellState, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have horth :
      ⟪EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ),
        EuclideanSpace.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)⟫_ℂ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have hsum_sq :
      ‖EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) +
        EuclideanSpace.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)‖ ^ 2 = 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hsq : ‖EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) +
        EuclideanSpace.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)‖ ^ 2 =
        ‖EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ)‖ ^ 2 +
          ‖EuclideanSpace.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)‖ ^ 2 := by
      simpa only [sq] using hpyth
    rw [hsq]
    norm_num
  have hsum_norm :
      ‖EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) +
        EuclideanSpace.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
  rw [hsum_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

private lemma not_isSeparableQuantumState_bellState :
    ¬ IsSeparableQuantumState twoQubitTensorEquiv bellState := by
  rintro ⟨_, _, u, v, _, _, heq⟩
  have h00 : u.ofLp 0 * v.ofLp 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ w.ofLp (0, 0)) heq
    simpa [twoQubitTensorEquiv_tmul_ofLp, bellState] using h
  have h11 : u.ofLp 1 * v.ofLp 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ w.ofLp (1, 1)) heq
    simpa [twoQubitTensorEquiv_tmul_ofLp, bellState] using h
  have h01 : u.ofLp 0 * v.ofLp 1 = 0 := by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ w.ofLp (0, 1)) heq
    simpa [twoQubitTensorEquiv_tmul_ofLp, bellState] using h
  have hprod : (u.ofLp 0 * v.ofLp 0) * (u.ofLp 1 * v.ofLp 1) = 0 := by
    calc
      (u.ofLp 0 * v.ofLp 0) * (u.ofLp 1 * v.ofLp 1)
          = (u.ofLp 0 * v.ofLp 1) * (u.ofLp 1 * v.ofLp 0) := by ring
      _ = 0 := by rw [h01, zero_mul]
  rw [h00, h11] at hprod
  have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact mul_ne_zero hne hne hprod

/-- Non-vacuity witness: there exists a nontrivial bipartite Hilbert-space tensor-product
decomposition of a complex inner product space. -/
theorem exists_isBipartiteDecomposition :
    ∃ (H₁ H₂ H : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁)
      (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℂ H₂)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H), IsBipartiteDecomposition e :=
  ⟨EuclideanSpace ℂ (Fin 2), EuclideanSpace ℂ (Fin 2), EuclideanSpace ℂ (Fin 2 × Fin 2),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    twoQubitTensorEquiv, isBipartiteDecomposition_twoQubitTensorEquiv⟩

/-- Positive non-vacuity witness: there exists a separable quantum state with respect to a
nontrivial bipartite Hilbert-space tensor-product decomposition. -/
theorem exists_isSeparableQuantumState :
    ∃ (H₁ H₂ H : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁)
      (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℂ H₂)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H), IsSeparableQuantumState e ψ :=
  ⟨EuclideanSpace ℂ (Fin 2), EuclideanSpace ℂ (Fin 2), EuclideanSpace ℂ (Fin 2 × Fin 2),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    twoQubitTensorEquiv, EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ),
    isSeparableQuantumState_twoQubit_single⟩

/-- Negative separation witness: there exists a normalized quantum state that is non-separable
with respect to a nontrivial bipartite Hilbert-space tensor-product decomposition (witnessed by
the two-qubit Bell state). -/
theorem exists_isNonSeparableQuantumState :
    ∃ (H₁ H₂ H : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁)
      (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℂ H₂)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] H) (ψ : H), IsNonSeparableQuantumState e ψ :=
  ⟨EuclideanSpace ℂ (Fin 2), EuclideanSpace ℂ (Fin 2), EuclideanSpace ℂ (Fin 2 × Fin 2),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    twoQubitTensorEquiv, bellState,
    ⟨isNormalizedState_bellState, not_isSeparableQuantumState_bellState⟩⟩

/-- Positive witness for `IsIntrinsicallyNonSeparableState`: every normalized state in a
two-dimensional qubit Hilbert space is intrinsically non-separable. -/
theorem exists_isIntrinsicallyNonSeparableState :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (ψ : H),
      IsIntrinsicallyNonSeparableState ψ := by
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance,
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ), ?_⟩
  have hp : Nat.Prime (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.prime_two
  exact isNormalizedState_single_one_fin_two.isIntrinsicallyNonSeparableState_of_prime_finrank hp

/-- Negative witness for `IsIntrinsicallyNonSeparableState`: a two-qubit computational basis state
is not intrinsically non-separable. -/
theorem exists_not_isIntrinsicallyNonSeparableState :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (ψ : H),
      IsNormalizedState ψ ∧ ¬ IsIntrinsicallyNonSeparableState ψ := by
  refine ⟨EuclideanSpace ℂ (Fin 2 × Fin 2), inferInstance, inferInstance,
    EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ), by simp, ?_⟩
  intro h
  exact h.2 twoQubitTensorEquiv isBipartiteDecomposition_twoQubitTensorEquiv
    isSeparableQuantumState_twoQubit_single

end Witnesses

end QuantumInformation
