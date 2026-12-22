/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Symmetric Fock Weak-Mixing Engine

This module develops the Hilbert-space and symmetric Fock-space spectral criterion for absence of
nonzero invariant vectors in completed tensor products and symmetric Fock spaces.

## Main declarations

* `PaperLib.SymmetricFock.HasNoFiniteDimInvariantSubspace`,
  `PaperLib.SymmetricFock.hasNoFiniteDimInvariantSubspace_iff`,
  `PaperLib.SymmetricFock.HasNoFiniteDimInvariantSubspace.prod`: unitary group actions with no
  nonzero finite-dimensional invariant subspaces, and stability under product actions on
  `WithLp 2 (H × K)`.
* `PaperLib.SymmetricFock.completionTensorCongr`,
  `PaperLib.SymmetricFock.eq_zero_of_invariant_completion_tensorProduct`: if a unitary
  representation $U$ on $H$ has no nonzero finite-dimensional invariant subspaces and $V$ is any
  unitary representation on $K$, then $\overline{H \otimes_{\mathbb{C}} K}$ has no nonzero
  $(U_g \otimes V_g)$-invariant vectors.
* `PaperLib.SymmetricFock.TensorPow.succCompletionEquiv`,
  `PaperLib.SymmetricFock.TensorPow.unitaryPow`,
  `PaperLib.SymmetricFock.TensorPow.unitaryPow_apply_eq_mapPow`,
  `PaperLib.SymmetricFock.TensorPow.eq_zero_of_invariant_unitaryPow`: completed tensor-power
  unitary second quantization wrapping `SymmetricFock.TensorPow.mapPow`, and absence of nonzero
  invariant vectors for $n \ge 1$.
* `PaperLib.SymmetricFock.coe_symEquiv`, `PaperLib.SymmetricFock.symEquiv_zero`,
  `PaperLib.SymmetricFock.eq_zero_of_invariant_symSector`,
  `PaperLib.SymmetricFock.mem_span_vacuum_of_invariant_symFock`,
  `PaperLib.SymmetricFock.mem_span_vacuum_of_invariant_symFock_prod`: bridge lemmas for
  `SymmetricFock.symEquiv` and `SymmetricFock.secondQuantUnitary` showing that invariant vectors
  on positive symmetric sectors vanish and invariant vectors in `SymFock` (and diagonal doubles)
  lie in the vacuum line `ℂ • vacuum`.
* `PaperLib.SymmetricFock.exists_nontrivial_hasNoFiniteDimInvariantSubspace`,
  `PaperLib.SymmetricFock.exists_nontrivial_not_hasNoFiniteDimInvariantSubspace`: `[Nontrivial]`
  witnesses separating presence and absence of finite-dimensional invariant subspaces.

## References

* Nachi Avraham-Re'em, Emmanuel Roy, *Ergodicity and weak mixing for group-indexed infinitely
  divisible stationary processes*, arXiv:2601.17988 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Module Module.End Set Submodule UniformSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace PaperLib.SymmetricFock

open _root_.SymmetricFock hiding TensorPow

universe u v

/-! ### 1. Finite-Dimensional Invariant Subspaces and Tensor Products -/

section InvariantSubspace

/-- Predicate expressing that a unitary action `U : G → (H ≃ₗᵢ[ℂ] H)` has no nonzero
finite-dimensional invariant subspaces. -/
@[expose]
def HasNoFiniteDimInvariantSubspace {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : G → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ W : Submodule ℂ H, FiniteDimensional ℂ W →
    (∀ g, ∀ w ∈ W, U g w ∈ W) → W = ⊥

/-- Logical characterization of `HasNoFiniteDimInvariantSubspace`. -/
theorem hasNoFiniteDimInvariantSubspace_iff {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : G → (H ≃ₗᵢ[ℂ] H)) :
    HasNoFiniteDimInvariantSubspace U ↔
      ∀ W : Submodule ℂ H, FiniteDimensional ℂ W →
        (∀ g, ∀ w ∈ W, U g w ∈ W) → W = ⊥ :=
  Iff.rfl

/-- Product unitary actions on `WithLp 2 (H × K)` preserve the absence of nonzero
finite-dimensional invariant subspaces. -/
theorem HasNoFiniteDimInvariantSubspace.prod {G H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {U : G → (H ≃ₗᵢ[ℂ] H)} {V : G → (K ≃ₗᵢ[ℂ] K)}
    (hU : HasNoFiniteDimInvariantSubspace U)
    (hV : HasNoFiniteDimInvariantSubspace V) :
    HasNoFiniteDimInvariantSubspace (fun g ↦ (U g).withLpProdCongr 2 (V g)) := by
  intro W hW_fin hW_inv
  let π₁ : W →ₗ[ℂ] H := ⟨⟨fun w ↦ w.val.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let π₂ : W →ₗ[ℂ] K := ⟨⟨fun w ↦ w.val.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hbot₁ : LinearMap.range π₁ = ⊥ :=
    hU _ inferInstance fun g _ ⟨w, hw⟩ ↦
      ⟨⟨(U g).withLpProdCongr 2 (V g) w.val, hW_inv g w.val w.property⟩, hw ▸ rfl⟩
  have hbot₂ : LinearMap.range π₂ = ⊥ :=
    hV _ inferInstance fun g _ ⟨w, hw⟩ ↦
      ⟨⟨(U g).withLpProdCongr 2 (V g) w.val, hW_inv g w.val w.property⟩, hw ▸ rfl⟩
  rw [eq_bot_iff]
  intro x hx
  have h1 : x.fst = 0 := by
    have : x.fst ∈ LinearMap.range π₁ := ⟨⟨x, hx⟩, rfl⟩
    rwa [hbot₁, Submodule.mem_bot] at this
  have h2 : x.snd = 0 := by
    have : x.snd ∈ LinearMap.range π₂ := ⟨⟨x, hx⟩, rfl⟩
    rwa [hbot₂, Submodule.mem_bot] at this
  rw [Submodule.mem_bot]
  exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)

end InvariantSubspace

section CompletionTensorProduct

open scoped lp

/-- Canonical unitary lift of `u ⊗ v` to `Completion (H ⊗[ℂ] K)`. -/
def completionTensorCongr {H K H' K' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] (u : H ≃ₗᵢ[ℂ] H') (v : K ≃ₗᵢ[ℂ] K') :
    Completion (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (H' ⊗[ℂ] K') :=
  let F : Completion (H ⊗[ℂ] K) →ₗᵢ[ℂ] Completion (H' ⊗[ℂ] K') :=
    ((Completion.toComplₗᵢ : (H' ⊗[ℂ] K') →ₗᵢ[ℂ] _).comp
      (TensorProduct.congrIsometry u v).toLinearIsometry).fromCompletion
  let G : Completion (H' ⊗[ℂ] K') →ₗᵢ[ℂ] Completion (H ⊗[ℂ] K) :=
    ((Completion.toComplₗᵢ : (H ⊗[ℂ] K) →ₗᵢ[ℂ] _).comp
      (TensorProduct.congrIsometry u v).symm.toLinearIsometry).fromCompletion
  LinearIsometryEquiv.ofLinearIsometry F G
    (by
      ext z; refine Completion.induction_on z
        (isClosed_eq (F.continuous.comp G.continuous) continuous_id) fun x ↦ ?_
      change F (G (x : Completion (H' ⊗[ℂ] K'))) = _
      rw [LinearIsometry.fromCompletion_apply_coe]
      change F (((TensorProduct.congrIsometry u v).symm x : H ⊗[ℂ] K) :
        Completion (H ⊗[ℂ] K)) = _
      rw [LinearIsometry.fromCompletion_apply_coe]
      exact congrArg (Completion.coe' : (H' ⊗[ℂ] K') → _)
        ((TensorProduct.congrIsometry u v).apply_symm_apply x))
    (by
      ext z; refine Completion.induction_on z
        (isClosed_eq (G.continuous.comp F.continuous) continuous_id) fun x ↦ ?_
      change G (F (x : Completion (H ⊗[ℂ] K))) = _
      rw [LinearIsometry.fromCompletion_apply_coe]
      change G (((TensorProduct.congrIsometry u v) x : H' ⊗[ℂ] K') :
        Completion (H' ⊗[ℂ] K')) = _
      rw [LinearIsometry.fromCompletion_apply_coe]
      exact congrArg (Completion.coe' : (H ⊗[ℂ] K) → _)
        ((TensorProduct.congrIsometry u v).symm_apply_apply x))

@[simp, grind =]
theorem completionTensorCongr_coe {H K H' K' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] (u : H ≃ₗᵢ[ℂ] H') (v : K ≃ₗᵢ[ℂ] K')
    (x : H ⊗[ℂ] K) :
    completionTensorCongr u v (x : Completion (H ⊗[ℂ] K)) =
      ((TensorProduct.congrIsometry u v x : H' ⊗[ℂ] K') :
        Completion (H' ⊗[ℂ] K')) := by
  exact LinearIsometry.fromCompletion_apply_coe _ x

@[simp, grind =]
theorem completionTensorCongr_symm {H K H' K' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] (u : H ≃ₗᵢ[ℂ] H') (v : K ≃ₗᵢ[ℂ] K') :
    (completionTensorCongr u v).symm = completionTensorCongr u.symm v.symm := by
  ext z
  refine Completion.induction_on z
    (isClosed_eq (completionTensorCongr u v).symm.continuous
      (completionTensorCongr u.symm v.symm).continuous) fun x ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, completionTensorCongr_coe,
    completionTensorCongr_coe]
  congr 1; symm
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      simp only [TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (u.apply_symm_apply a) (v.apply_symm_apply b)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem inner_completion_coe_tmul_eq {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (ψ : Completion (H ⊗[ℂ] K)) (k : K) :
    ∃ v : H, ∀ u : H,
      ⟪v, u⟫_ℂ = ⟪ψ, ((u ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ := by
  let L : H →L[ℂ] Completion (H ⊗[ℂ] K) :=
    Completion.toComplL.comp ((TensorProduct.mkL ℂ H K).flip k)
  let φ : H →L[ℂ] ℂ :=
    { toFun := fun u ↦ ⟪ψ, L u⟫_ℂ
      map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right]
      cont := continuous_const.inner L.continuous }
  refine ⟨(InnerProductSpace.toDual ℂ H).symm φ, fun u ↦ ?_⟩
  change ⟪(InnerProductSpace.toDual ℂ H).symm φ, u⟫_ℂ = φ u
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ)]; simp

private theorem parseval_completion_hilbertBasis {H K ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (e : HilbertBasis ι ℂ K)
    (ψ : Completion (H ⊗[ℂ] K)) (v : ι → H) (hv : ∀ j u,
      ⟪v j, u⟫_ℂ = ⟪ψ, ((u ⊗ₜ[ℂ] e j : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ) :
    Summable (fun j ↦ ‖v j‖ ^ 2) ∧ ∑' j, ‖v j‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  classical
  have hfin : ∀ s : Finset ι, ∑ j ∈ s, ‖v j‖ ^ 2 ≤ ‖ψ‖ ^ 2 := fun s ↦ by
    let ξ : H ⊗[ℂ] K := ∑ j ∈ s, v j ⊗ₜ[ℂ] e j
    have hnormξ : ‖(ξ : Completion (H ⊗[ℂ] K))‖ ^ 2 = ∑ j ∈ s, ‖v j‖ ^ 2 := by
      rw [Completion.norm_coe, ← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow,
        ← inner_self_eq_norm_sq_to_K ξ]
      simp only [ξ, sum_inner, inner_sum, TensorProduct.inner_tmul]
      rw [Finset.sum_congr rfl fun i hi ↦ ?_]
      · push_cast; rfl
      rw [Finset.sum_eq_single i]
      · rw [orthonormal_iff_ite.mp e.orthonormal i i]
        simp [inner_self_eq_norm_sq_to_K]
      · intro j _ hji
        rw [orthonormal_iff_ite.mp e.orthonormal j i,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji, mul_zero]
      · intro hi'; exact absurd hi hi'
    have hinner_eq : ⟪ψ, (ξ : Completion (H ⊗[ℂ] K))⟫_ℂ =
        ∑ j ∈ s, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
      have hcoe : (ξ : Completion (H ⊗[ℂ] K)) =
          ∑ j ∈ s, ((v j ⊗ₜ[ℂ] e j : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K)) := by
        change (Completion.toComplₗᵢ : H ⊗[ℂ] K →ₗᵢ[ℂ] _) ξ = _
        simp only [ξ, map_sum]; rfl
      rw [hcoe, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hv j (v j), inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h1 : ‖⟪ψ, (ξ : Completion (H ⊗[ℂ] K))⟫_ℂ‖ ≤
        ‖ψ‖ * ‖(ξ : Completion (H ⊗[ℂ] K))‖ := norm_inner_le_norm _ _
    rw [hinner_eq, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    by_cases hsum0 : ∑ j ∈ s, ‖v j‖ ^ 2 = 0
    · rw [hsum0]; exact sq_nonneg _
    · rw [← hnormξ] at h1
      have hpos : 0 < ‖(ξ : Completion (H ⊗[ℂ] K))‖ := by
        by_contra hle
        have h0 : ‖(ξ : Completion (H ⊗[ℂ] K))‖ = 0 :=
          le_antisymm (not_lt.mp hle) (norm_nonneg _)
        rw [h0, sq, zero_mul] at hnormξ; exact hsum0 hnormξ.symm
      rw [← hnormξ]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by nlinarith [norm_nonneg ψ, norm_nonneg (ξ : Completion (H ⊗[ℂ] K))]) 2
  exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩

private theorem eq_zero_of_forall_inner_tmul_hilbertBasis {H K ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (e : HilbertBasis ι ℂ K)
    {ψ : Completion (H ⊗[ℂ] K)} (hψ : ∀ u : H, ∀ j : ι,
      ⟪ψ, ((u ⊗ₜ[ℂ] e j : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ = 0) :
    ψ = 0 := by
  have hsub : ∀ u : H, ∀ k : K,
      ⟪ψ, ((u ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ = 0 := fun u k ↦ by
    let L : K →L[ℂ] Completion (H ⊗[ℂ] K) :=
      Completion.toComplL.comp (TensorProduct.mkL ℂ H K u)
    let φ : K →L[ℂ] ℂ :=
      { toFun := fun y ↦ ⟪ψ, L y⟫_ℂ
        map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
        map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right]
        cont := continuous_const.inner L.continuous }
    have hsum := ((e.hasSum_repr k).mapL φ).tsum_eq
    rw [show (∑' j, φ (e.repr k j • e j)) = 0 from by
      simp [map_smul, show ∀ j, φ (e j) = 0 from hψ u]] at hsum
    exact hsum.symm
  have htens : ∀ x : H ⊗[ℂ] K, ⟪ψ, (x : Completion (H ⊗[ℂ] K))⟫_ℂ = 0 := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul u k => exact hsub u k
    | add x y hx hy => simp [Completion.coe_add, inner_add_right, hx, hy]
  exact inner_self_eq_zero.mp (Completion.induction_on (p := fun y ↦ ⟪ψ, y⟫_ℂ = 0) ψ
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) htens)

/-- **Key Tensor-Product Theorem**: if a unitary representation `U : G → (H ≃ₗᵢ[ℂ] H)`
has no nonzero finite-dimensional invariant subspaces and `V : G → (K ≃ₗᵢ[ℂ] K)` is any
unitary representation, then `UniformSpace.Completion (H ⊗[ℂ] K)` has no nonzero vectors
invariant under all `U g ⊗ V g`. -/
theorem eq_zero_of_invariant_completion_tensorProduct {G : Type*} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (H ≃ₗᵢ[ℂ] H)) (hU : HasNoFiniteDimInvariantSubspace U)
    (V : G → (K ≃ₗᵢ[ℂ] K)) {ψ : Completion (H ⊗[ℂ] K)}
    (hψ : ∀ g, completionTensorCongr (U g) (V g) ψ = ψ) : ψ = 0 := by
  classical
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis ℂ K
  choose v hv using fun j ↦ inner_completion_coe_tmul_eq ψ (e j)
  obtain ⟨hsum, _⟩ := parseval_completion_hilbertBasis e ψ v hv
  have hv_mem : Memℓp v 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  let vℓ : ℓ²(ι, H) := ⟨v, hv_mem⟩
  have hS_bound : ∀ u : H, Summable (fun j ↦ ‖⟪v j, u⟫_ℂ • v j‖) ∧
      ∑' j, ‖⟪v j, u⟫_ℂ • v j‖ ≤ ‖vℓ‖ ^ 2 * ‖u‖ := fun u ↦ by
    have hcu_mem : Memℓp (fun j ↦ ⟪v j, u⟫_ℂ) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        (hsum.mul_right (‖u‖ ^ 2))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (v j) u) 2
    let cu : ℓ²(ι, ℂ) := ⟨fun j ↦ ⟪v j, u⟫_ℂ, hcu_mem⟩
    have hcu_sq : ‖cu‖ ^ 2 = ∑' j, ‖cu j‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) cu
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hn
    have hvℓ_sq : ‖vℓ‖ ^ 2 = ∑' j, ‖vℓ j‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) vℓ
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hn
    have hcu_norm : ‖cu‖ ≤ ‖vℓ‖ * ‖u‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [hcu_sq, mul_pow, hvℓ_sq, ← tsum_mul_right]
      have hsum_cu : Summable (fun j ↦ ‖cu j‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp cu)
      refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_cu (hsum.mul_right (‖u‖ ^ 2))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (v j) u) 2
    have hconj : Real.HolderConjugate (2 : ℝ≥0∞).toReal (2 : ℝ≥0∞).toReal := by
      simpa using Real.HolderConjugate.two_two
    refine ⟨(lp.summable_mul hconj (lp.toNorm cu) (lp.toNorm vℓ)).congr
      fun j ↦ by simp [cu, vℓ, norm_smul], ?_⟩
    have hle := lp.tsum_mul_le_mul_norm' hconj (lp.toNorm cu) (lp.toNorm vℓ)
    calc
      ∑' j, ‖⟪v j, u⟫_ℂ • v j‖ = ∑' j, ‖(lp.toNorm cu) j * (lp.toNorm vℓ) j‖ :=
        tsum_congr fun j ↦ by simp [cu, vℓ, norm_smul]
      _ ≤ ‖lp.toNorm cu‖ * ‖lp.toNorm vℓ‖ := by simpa [Real.norm_eq_abs] using hle
      _ = ‖cu‖ * ‖vℓ‖ := by simp [lp.norm_toNorm]
      _ ≤ (‖vℓ‖ * ‖u‖) * ‖vℓ‖ := mul_le_mul_of_nonneg_right hcu_norm (norm_nonneg _)
      _ = ‖vℓ‖ ^ 2 * ‖u‖ := by ring
  let S : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun u ↦ ∑' j, ⟪v j, u⟫_ℂ • v j
      map_add' := fun u₁ u₂ ↦ by
        simp only [inner_add_right, add_smul]
        exact (Summable.of_norm (hS_bound u₁).1).tsum_add
          (Summable.of_norm (hS_bound u₂).1)
      map_smul' := fun c u ↦ by
        simp only [inner_smul_right, mul_smul, RingHom.id_apply]; exact tsum_const_smul'' c }
    (‖vℓ‖ ^ 2) fun u ↦ (norm_tsum_le_tsum_norm (hS_bound u).1).trans (hS_bound u).2
  let finSumOp : Finset ι → H →L[ℂ] H := fun s ↦
    ∑ j ∈ s, ((ContinuousLinearMap.id ℂ ℂ).smulRight (v j)).comp (innerSL ℂ (v j))
  have hS_compact : IsCompactOperator S := by
    refine isCompactOperator_of_tendsto (F := finSumOp) (l := atTop) ?_ (.of_forall fun s ↦
      (compactOperator (RingHom.id ℂ) H H).sum_mem fun j _ ↦
        show (((ContinuousLinearMap.id ℂ ℂ).smulRight (v j)).comp (innerSL ℂ (v j))) ∈
            compactOperator (RingHom.id ℂ) H H from
          (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (v j))).clm_comp
            ((ContinuousLinearMap.id ℂ ℂ).smulRight (v j)))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε / 2) (by positivity)
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hdiff : ∀ u : H,
        ‖(finSumOp s - S) u‖ ≤ (∑' j, ‖v j‖ ^ 2 - ∑ j ∈ s, ‖v j‖ ^ 2) * ‖u‖ := fun u ↦ by
      have hsum_u := Summable.of_norm (hS_bound u).1
      have hsub : (finSumOp s - S) u = -∑' j : {j // j ∉ s}, ⟪v j, u⟫_ℂ • v j := by
        simp only [sub_apply, finSumOp, sum_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply]
        change (∑ j ∈ s, ⟪v j, u⟫_ℂ • v j) - (∑' j, ⟪v j, u⟫_ℂ • v j) = _
        rw [← hsum_u.sum_add_tsum_subtype_compl s]; abel
      rw [hsub, norm_neg]
      have h1 : ∀ j : {j // j ∉ s}, ‖⟪v j, u⟫_ℂ • v j‖ ≤ ‖v j‖ ^ 2 * ‖u‖ := fun j ↦ by
        rw [norm_smul, show ‖v j‖ ^ 2 * ‖u‖ = (‖v j‖ * ‖u‖) * ‖v j‖ by ring]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      refine (norm_tsum_le_tsum_norm ((hS_bound u).1.subtype _)).trans <|
        (Summable.tsum_le_tsum h1 ((hS_bound u).1.subtype _)
          ((hsum.subtype _).mul_right ‖u‖)).trans ?_
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right
        (by have := hsum.sum_add_tsum_subtype_compl s; linarith) (norm_nonneg u)
    have hle_sum : ∑ j ∈ s, ‖v j‖ ^ 2 ≤ ∑' j, ‖v j‖ ^ 2 :=
      hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hop : ‖finSumOp s - S‖ ≤ ∑' j, ‖v j‖ ^ 2 - ∑ j ∈ s, ‖v j‖ ^ 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr hle_sum) hdiff
    have hdist := hs₀ s hs
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_sum)] at hdist
    rw [dist_eq_norm]; linarith
  have hS_normal : IsStarNormal S := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    fun x y ↦ ((Summable.of_norm (hS_bound x).1).hasSum.mapL ((innerSL ℂ).flip y)).unique
      (((Summable.of_norm (hS_bound y).1).hasSum.mapL (innerSL ℂ x)).congr_fun fun j ↦ by
        change ⟪⟪v j, x⟫_ℂ • v j, y⟫_ℂ = ⟪x, ⟪v j, y⟫_ℂ • v j⟫_ℂ
        rw [inner_smul_left, inner_smul_right, ← inner_conj_symm x (v j), mul_comm])).isStarNormal
  have hS_comm : ∀ g : G, ∀ x : H, S (U g x) = U g (S x) := fun g x ↦ by
    refine ext_inner_right ℂ fun y ↦ ?_
    have hV_rep : ∀ a : H, ∃ w : K, ∀ k : K,
        ⟪w, k⟫_ℂ = ⟪ψ, ((a ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ := fun a ↦ by
      let L : K →L[ℂ] Completion (H ⊗[ℂ] K) :=
        Completion.toComplL.comp (TensorProduct.mkL ℂ H K a)
      let φa : K →L[ℂ] ℂ :=
        { toFun := fun k ↦ ⟪ψ, L k⟫_ℂ
          map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
          map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right]
          cont := continuous_const.inner L.continuous }
      refine ⟨(InnerProductSpace.toDual ℂ K).symm φa, fun k ↦ ?_⟩
      change ⟪(InnerProductSpace.toDual ℂ K).symm φa, k⟫_ℂ = φa k
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ)]; simp
    obtain ⟨wx, hwx⟩ := hV_rep x
    obtain ⟨wy, hwy⟩ := hV_rep ((U g).symm y)
    obtain ⟨wUx, hwUx⟩ := hV_rep (U g x)
    obtain ⟨wy', hwy'⟩ := hV_rep y
    have hinner_id : ∀ a : H, ∀ k : K,
        ⟪ψ, ((U g a ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ =
          ⟪ψ, ((a ⊗ₜ[ℂ] (V g).symm k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ := fun a k ↦ by
      calc
        ⟪ψ, ((U g a ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ
          = ⟪completionTensorCongr (U g) (V g) ψ,
              completionTensorCongr (U g) (V g)
                ((a ⊗ₜ[ℂ] (V g).symm k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ := by
            rw [hψ g, completionTensorCongr_coe, TensorProduct.congrIsometry_apply]; simp
        _ = ⟪ψ, ((a ⊗ₜ[ℂ] (V g).symm k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ :=
            (completionTensorCongr (U g) (V g)).inner_map_map _ _
    have hwx_eq : wUx = V g wx := ext_inner_right ℂ fun k ↦ by
      rw [hwUx k, hinner_id x k, ← hwx ((V g).symm k)]
      simpa using ((V g).inner_map_map wx ((V g).symm k)).symm
    have hwy_eq : wy' = V g wy := ext_inner_right ℂ fun k ↦ by
      rw [hwy' k]
      have hid := hinner_id ((U g).symm y) k
      simp only [LinearIsometryEquiv.apply_symm_apply] at hid
      rw [hid, ← hwy ((V g).symm k)]
      simpa using ((V g).inner_map_map wy ((V g).symm k)).symm
    have hS_repr : ∀ (a b : H) (wa wb : K),
        (∀ k, ⟪wa, k⟫_ℂ = ⟪ψ, ((a ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ) →
        (∀ k, ⟪wb, k⟫_ℂ = ⟪ψ, ((b ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))⟫_ℂ) →
        ⟪S a, b⟫_ℂ = ⟪wb, wa⟫_ℂ := fun a b wa wb hwa hwb ↦ by
      have hx := ((Summable.of_norm (hS_bound a).1).hasSum.mapL ((innerSL ℂ).flip b)).tsum_eq
      change (∑' j, ⟪⟪v j, a⟫_ℂ • v j, b⟫_ℂ) = ⟪S a, b⟫_ℂ at hx
      rw [← hx]
      refine (tsum_congr fun j ↦ ?_).trans (e.tsum_inner_mul_inner wb wa)
      rw [inner_smul_left, hv j a, hv j b, ← hwa (e j), ← hwb (e j), inner_conj_symm (e j) wa,
        mul_comm]
    calc
      ⟪S (U g x), y⟫_ℂ = ⟪wy', wUx⟫_ℂ := hS_repr (U g x) y wUx wy' hwUx hwy'
      _ = ⟪V g wy, V g wx⟫_ℂ := by rw [hwx_eq, hwy_eq]
      _ = ⟪wy, wx⟫_ℂ := (V g).inner_map_map wy wx
      _ = ⟪S x, (U g).symm y⟫_ℂ := (hS_repr x ((U g).symm y) wx wy hwx hwy).symm
      _ = ⟪U g (S x), U g ((U g).symm y)⟫_ℂ := ((U g).inner_map_map _ _).symm
      _ = ⟪U g (S x), y⟫_ℂ := by simp
  have hS_zero : S = 0 := by
    have hEmpty : IsEmpty (ContinuousLinearMap.NonzeroEigenvalue S) := ⟨fun μ ↦ by
      have hfin : FiniteDimensional ℂ (eigenspace (S : Module.End ℂ H) μ.val) :=
        ContinuousLinearMap.finiteDimensional_eigenspace_nonzeroEigenvalue hS_compact μ
      have hbot : eigenspace (S : Module.End ℂ H) μ.val = ⊥ :=
        hU _ hfin fun g w hw ↦ by
          rw [mem_eigenspace_iff] at hw ⊢
          change S (U g w) = μ.val • U g w
          rw [hS_comm g w, show S w = μ.val • w from hw, map_smul]
      have hnontriv : Nontrivial (eigenspace (S : Module.End ℂ H) μ.val) :=
        ContinuousLinearMap.nontrivial_eigenspace_nonzeroEigenvalue S μ
      exact (Submodule.nontrivial_iff_ne_bot.mp hnontriv) hbot⟩
    have hker_orth : (LinearMap.ker (S : H →ₗ[ℂ] H))ᗮ = ⊥ := by
      have hcl : (⊥ : Submodule ℂ H).topologicalClosure = ⊥ :=
        le_antisymm (Submodule.topologicalClosure_minimal (s := (⊥ : Submodule ℂ H))
          le_rfl (by simp)) bot_le
      rw [← ContinuousLinearMap.topologicalClosure_iSup_eigenspace_nonzeroEigenvalue
        hS_normal hS_compact, iSup_of_empty, hcl]
    have : CompleteSpace (LinearMap.ker (S : H →ₗ[ℂ] H)) :=
      (ContinuousLinearMap.isClosed_ker S).completeSpace_coe
    have hker_top : LinearMap.ker (S : H →ₗ[ℂ] H) = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp hker_orth
    ext x
    exact LinearMap.mem_ker.mp
      (hker_top.symm ▸ Submodule.mem_top : x ∈ LinearMap.ker (S : H →ₗ[ℂ] H))
  refine eq_zero_of_forall_inner_tmul_hilbertBasis e fun u j ↦ ?_
  have hj0 : v j = 0 := by
    have hts : (∑' i, ⟪⟪v i, v j⟫_ℂ • v i, v j⟫_ℂ) = 0 := by
      have hx := ((Summable.of_norm (hS_bound (v j)).1).hasSum.mapL ((innerSL ℂ).flip (v j)))
      change (∑' i, ((innerSL ℂ).flip (v j)) (⟪v i, v j⟫_ℂ • v i)) = 0
      rw [hx.tsum_eq]; change ⟪S (v j), v j⟫_ℂ = 0; rw [hS_zero]; simp
    have hts_eq : (∑' i, ⟪⟪v i, v j⟫_ℂ • v i, v j⟫_ℂ) =
        ∑' i, ((‖⟪v i, v j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := tsum_congr fun i ↦ by
      rw [inner_smul_left, mul_comm, Complex.mul_conj']; norm_cast
    rw [hts_eq] at hts
    have hsum_sq : Summable (fun i ↦ ‖⟪v i, v j⟫_ℂ‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2)
        (hsum.mul_right (‖v j‖ ^ 2))
    have hre0 : ∑' i, ‖⟪v i, v j⟫_ℂ‖ ^ 2 = 0 := by
      have := congrArg Complex.re hts
      rwa [← Complex.ofReal_tsum, Complex.ofReal_re] at this
    have hj_term : ‖⟪v j, v j⟫_ℂ‖ ^ 2 = 0 := le_antisymm
      ((hsum_sq.le_tsum j fun _ _ ↦ sq_nonneg _).trans_eq hre0) (sq_nonneg _)
    rwa [sq_eq_zero_iff, norm_eq_zero, inner_self_eq_zero] at hj_term
  rw [← hv j u, hj0, inner_zero_left]

end CompletionTensorProduct

/-! ### 2. Unitary Second Quantization and Invariant Vectors in `SymFock` -/

section SecondQuantization

/-- Canonical unitary equivalence identifying `Completion (H ⊗[ℂ] TensorPow H n)` with
`TensorPow H (n + 1)` via `TensorPow.succIncl n`. -/
def TensorPow.succCompletionEquiv {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) :
    Completion (H ⊗[ℂ] TensorPow H n) ≃ₗᵢ[ℂ] TensorPow H (n + 1) :=
  let F : Completion (H ⊗[ℂ] TensorPow H n) →ₗᵢ[ℂ] TensorPow H (n + 1) :=
    (TensorPow.succIncl (H := H) n).fromCompletion
  LinearIsometryEquiv.ofSurjective F <| by
    have hsub : Set.range (TensorPow.succIncl (H := H) n) ⊆ Set.range F := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x : Completion (H ⊗[ℂ] TensorPow H n)), LinearIsometry.fromCompletion_apply_coe _ x⟩
    refine Set.range_eq_univ.mp (Set.univ_subset_iff.mp ?_)
    rw [← (TensorPow.denseRange_succIncl (H := H) n).closure_range,
      ← F.isometry.isClosedEmbedding.isClosed_range.closure_eq]
    exact closure_mono hsub

@[simp, grind =]
theorem TensorPow.succCompletionEquiv_coe {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (x : H ⊗[ℂ] TensorPow H n) :
    TensorPow.succCompletionEquiv n (x : Completion (H ⊗[ℂ] TensorPow H n)) =
      TensorPow.succIncl n x := by
  exact LinearIsometry.fromCompletion_apply_coe _ x

private theorem mapPow_id {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) :
    _root_.SymmetricFock.TensorPow.mapPow (ContinuousLinearMap.id ℂ H) n =
      ContinuousLinearMap.id ℂ (TensorPow H n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      refine ContinuousLinearMap.ext fun z ↦
        (TensorPow.denseRange_succIncl (H := H) m).induction_on z
          (isClosed_eq (_root_.SymmetricFock.TensorPow.mapPow _ (m + 1)).continuous
            continuous_id) fun x ↦ ?_
      change _root_.SymmetricFock.TensorPow.mapPow (ContinuousLinearMap.id ℂ H) (m + 1)
          (TensorPow.succIncl m x) = TensorPow.succIncl m x
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
          rw [_root_.SymmetricFock.TensorPow.mapPow_succ_tmul, ContinuousLinearMap.id_apply, ih,
            ContinuousLinearMap.id_apply]
      | add x y hx hy =>
          rw [map_add, map_add, hx, hy]

private theorem mapPow_comp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (S T : H →L[ℂ] H) :
    _root_.SymmetricFock.TensorPow.mapPow (S ∘L T) n =
      _root_.SymmetricFock.TensorPow.mapPow S n ∘L
        _root_.SymmetricFock.TensorPow.mapPow T n := by
  induction n with
  | zero => ext ψ; rfl
  | succ m ih =>
      refine ContinuousLinearMap.ext fun z ↦
        (TensorPow.denseRange_succIncl (H := H) m).induction_on z
          (isClosed_eq (_root_.SymmetricFock.TensorPow.mapPow (S ∘L T) (m + 1)).continuous
            ((_root_.SymmetricFock.TensorPow.mapPow S (m + 1)).comp
              (_root_.SymmetricFock.TensorPow.mapPow T (m + 1))).continuous) fun x ↦ ?_
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
          simp only [ContinuousLinearMap.comp_apply,
            _root_.SymmetricFock.TensorPow.mapPow_succ_tmul]
          rw [ih, ContinuousLinearMap.comp_apply]
      | add x y hx hy =>
          simp only [map_add] at hx hy ⊢
          rw [hx, hy]

/-- Unitary action of `u : H ≃ₗᵢ[ℂ] H` on the $n$-fold completed tensor power
`TensorPow H n`, wrapping `SymmetricFock.TensorPow.mapPow`. -/
def TensorPow.unitaryPow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H ≃ₗᵢ[ℂ] H) (n : ℕ) : TensorPow H n ≃ₗᵢ[ℂ] TensorPow H n := by
  let S := _root_.SymmetricFock.TensorPow.mapPow u.toContinuousLinearEquiv.toContinuousLinearMap n
  let T :=
    _root_.SymmetricFock.TensorPow.mapPow u.symm.toContinuousLinearEquiv.toContinuousLinearMap n
  have hnorm : ∀ v : H ≃ₗᵢ[ℂ] H,
      ‖_root_.SymmetricFock.TensorPow.mapPow
        v.toContinuousLinearEquiv.toContinuousLinearMap n‖ ≤ 1 := fun v ↦
    (_root_.SymmetricFock.TensorPow.norm_mapPow_le _ n).trans
      ((pow_le_pow_left₀ (norm_nonneg _)
        v.toLinearIsometry.norm_toContinuousLinearMap_le n).trans_eq (one_pow n))
  have hinv : ∀ (v w : H ≃ₗᵢ[ℂ] H), (∀ x, v (w x) = x) → ∀ ψ : TensorPow H n,
      _root_.SymmetricFock.TensorPow.mapPow v.toContinuousLinearEquiv.toContinuousLinearMap n
        (_root_.SymmetricFock.TensorPow.mapPow w.toContinuousLinearEquiv.toContinuousLinearMap n
          ψ) = ψ := fun v w hvw ψ ↦ by
    have hc := mapPow_comp n v.toContinuousLinearEquiv.toContinuousLinearMap
      w.toContinuousLinearEquiv.toContinuousLinearMap
    have hid : v.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        w.toContinuousLinearEquiv.toContinuousLinearMap = ContinuousLinearMap.id ℂ H := by
      ext x; exact hvw x
    simpa [hid, mapPow_id] using DFunLike.congr_fun hc.symm ψ
  have hleft := hinv u.symm u u.symm_apply_apply
  exact
    { toFun := S, invFun := T, map_add' := map_add S, map_smul' := map_smul S,
      left_inv := hleft, right_inv := hinv u u.symm u.apply_symm_apply,
      norm_map' := fun ψ ↦ le_antisymm
        ((S.le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg ψ) (hnorm u)))
        ((congrArg norm (hleft ψ).symm).trans_le
          ((T.le_opNorm (S ψ)).trans (mul_le_of_le_one_left (norm_nonneg _) (hnorm u.symm)))) }

/-- Pointwise identification of `TensorPow.unitaryPow u n` with
`SymmetricFock.TensorPow.mapPow`. -/
theorem TensorPow.unitaryPow_apply_eq_mapPow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H ≃ₗᵢ[ℂ] H) (n : ℕ) (ψ : TensorPow H n) :
    TensorPow.unitaryPow u n ψ =
      _root_.SymmetricFock.TensorPow.mapPow
        u.toContinuousLinearEquiv.toContinuousLinearMap n ψ := by
  rfl

@[simp, grind =]
theorem TensorPow.unitaryPow_zero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H ≃ₗᵢ[ℂ] H) (ψ : TensorPow H 0) :
    TensorPow.unitaryPow u 0 ψ = ψ := by
  rfl

@[simp, grind =]
theorem TensorPow.unitaryPow_succ_incl {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H ≃ₗᵢ[ℂ] H) (n : ℕ) (x : H ⊗[ℂ] TensorPow H n) :
    TensorPow.unitaryPow u (n + 1) (TensorPow.succIncl n x) =
      TensorPow.succIncl n (TensorProduct.congrIsometry u (TensorPow.unitaryPow u n) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [TensorPow.unitaryPow_apply_eq_mapPow, _root_.SymmetricFock.TensorPow.mapPow_succ_tmul,
        TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
      rfl
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]

@[simp, grind =]
theorem TensorPow.unitaryPow_purePow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H ≃ₗᵢ[ℂ] H) (n : ℕ) (f : H) :
    TensorPow.unitaryPow u n (TensorPow.purePow n f) = TensorPow.purePow n (u f) := by
  exact _root_.SymmetricFock.TensorPow.mapPow_purePow
    u.toContinuousLinearEquiv.toContinuousLinearMap n f

@[simp, grind =]
theorem TensorPow.unitaryPow_symm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H ≃ₗᵢ[ℂ] H) (n : ℕ) :
    (TensorPow.unitaryPow u n).symm = TensorPow.unitaryPow u.symm n := by
  ext ψ; rfl

private theorem succCompletionEquiv_unitaryPow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H ≃ₗᵢ[ℂ] H) (m : ℕ)
    (ψ' : Completion (H ⊗[ℂ] TensorPow H m)) :
    TensorPow.succCompletionEquiv m
        (completionTensorCongr u (TensorPow.unitaryPow u m) ψ') =
      TensorPow.unitaryPow u (m + 1) (TensorPow.succCompletionEquiv m ψ') := by
  refine Completion.induction_on ψ'
    (isClosed_eq
      ((TensorPow.succCompletionEquiv m).continuous.comp
        (completionTensorCongr u (TensorPow.unitaryPow u m)).continuous)
      ((TensorPow.unitaryPow u (m + 1)).continuous.comp
        (TensorPow.succCompletionEquiv m).continuous))
    fun x ↦ ?_
  rw [completionTensorCongr_coe, TensorPow.succCompletionEquiv_coe,
    TensorPow.succCompletionEquiv_coe]
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul,
        TensorPow.unitaryPow_succ_incl, TensorProduct.congrIsometry_apply,
        TensorProduct.congr_tmul]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]

/-- For `n ≥ 1`, `TensorPow H n` has no nonzero `unitaryPow (U g) n`-invariant vectors when
`U` has no nonzero finite-dimensional invariant subspaces. -/
theorem TensorPow.eq_zero_of_invariant_unitaryPow {G : Type*} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : G → (H ≃ₗᵢ[ℂ] H)) (hU : HasNoFiniteDimInvariantSubspace U)
    {n : ℕ} (hn : n ≠ 0) {ψ : TensorPow H n}
    (hψ : ∀ g, TensorPow.unitaryPow (U g) n ψ = ψ) : ψ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let ψ' := (TensorPow.succCompletionEquiv m).symm ψ
  have hψ' : ∀ g, completionTensorCongr (U g) (TensorPow.unitaryPow (U g) m) ψ' = ψ' := fun g ↦ by
    apply (TensorPow.succCompletionEquiv m).injective
    rw [succCompletionEquiv_unitaryPow]
    dsimp only [ψ']
    rw [LinearIsometryEquiv.apply_symm_apply, hψ g]
  rw [← (TensorPow.succCompletionEquiv m).symm.map_eq_zero_iff]
  exact eq_zero_of_invariant_completion_tensorProduct U hU
    (fun g ↦ TensorPow.unitaryPow (U g) m) hψ'

@[simp, grind =]
theorem coe_symEquiv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (u : H ≃ₗᵢ[ℂ] H) (ψ : SymSector H n) :
    ((_root_.SymmetricFock.symEquiv n u ψ : SymSector H n) : TensorPow H n) =
      TensorPow.unitaryPow u n (ψ : TensorPow H n) :=
  DFunLike.congr_fun
    (ext_symSector_clm
      (S := (symSubmodule H n).subtypeₗᵢ.toContinuousLinearMap ∘L
        (_root_.SymmetricFock.symEquiv n u).toContinuousLinearEquiv.toContinuousLinearMap)
      (T := (TensorPow.unitaryPow u n).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (symSubmodule H n).subtypeₗᵢ.toContinuousLinearMap)
      fun f ↦ by simp [symEquiv_symPow]) ψ

@[simp, grind =]
theorem symEquiv_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H ≃ₗᵢ[ℂ] H) (ψ : SymSector H 0) :
    _root_.SymmetricFock.symEquiv 0 u ψ = ψ :=
  Subtype.ext (by rw [coe_symEquiv, TensorPow.unitaryPow_zero])

/-- For `n ≥ 1`, `SymSector H n` has no nonzero `SymmetricFock.symEquiv n (U g)`-invariant vectors
when `U` has no nonzero finite-dimensional invariant subspaces. -/
theorem eq_zero_of_invariant_symSector {G : Type*} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : G → (H ≃ₗᵢ[ℂ] H))
    (hU : HasNoFiniteDimInvariantSubspace U) {n : ℕ} (hn : n ≠ 0) {ψ : SymSector H n}
    (hψ : ∀ g, _root_.SymmetricFock.symEquiv n (U g) ψ = ψ) : ψ = 0 :=
  Subtype.ext <| TensorPow.eq_zero_of_invariant_unitaryPow U hU hn fun g ↦ by
    rw [← coe_symEquiv, hψ g]

/-- **Invariant Vectors on Symmetric Fock Space**: if `U` has no nonzero finite-dimensional
invariant subspaces, then every `SymmetricFock.secondQuantUnitary (U g)`-invariant vector in
`SymFock H` is a scalar multiple of the vacuum `vacuum`. -/
theorem mem_span_vacuum_of_invariant_symFock {G : Type*} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : G → (H ≃ₗᵢ[ℂ] H))
    (hU : HasNoFiniteDimInvariantSubspace U) {Φ : SymFock H}
    (hΦ : ∀ g, _root_.SymmetricFock.secondQuantUnitary (U g) Φ = Φ) :
    ∃ c : ℂ, Φ = c • vacuum := by
  refine ⟨symSectorZeroEquiv (Φ 0), lp.ext (funext fun n ↦ ?_)⟩
  cases n with
  | zero =>
      rw [FunLike.coe_smul, Pi.smul_apply, vacuum_zero]
      exact (symSectorZeroEquiv.symm_apply_apply (Φ 0)).symm
  | succ m =>
      rw [FunLike.coe_smul, Pi.smul_apply, vacuum_succ, smul_zero]
      exact eq_zero_of_invariant_symSector U hU (Nat.succ_ne_zero m) fun g ↦
        (secondQuantUnitary_apply (U g) Φ (m + 1)).symm.trans
          (congrArg (fun Ψ : SymFock H ↦ Ψ (m + 1)) (hΦ g))

/-- **Product Fock Invariant-Vector Corollary**: if `U` has no nonzero finite-dimensional
invariant subspaces, then every vector in `SymFock (WithLp 2 (H × H))` invariant under the
second-quantized diagonal doubling `(U g).withLpProdCongr 2 (U g)` is a scalar multiple of
the vacuum. -/
theorem mem_span_vacuum_of_invariant_symFock_prod {G : Type*} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : G → (H ≃ₗᵢ[ℂ] H)) (hU : HasNoFiniteDimInvariantSubspace U)
    {Φ : SymFock (WithLp 2 (H × H))}
    (hΦ : ∀ g, _root_.SymmetricFock.secondQuantUnitary ((U g).withLpProdCongr 2 (U g)) Φ = Φ) :
    ∃ c : ℂ, Φ = c • vacuum :=
  mem_span_vacuum_of_invariant_symFock (fun g ↦ (U g).withLpProdCongr 2 (U g)) (hU.prod hU) hΦ

end SecondQuantization

/-! ### 3. `[Nontrivial]` Witnesses for `HasNoFiniteDimInvariantSubspace` -/

section Witnesses

private theorem memℓp_shift_int (x : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    Memℓp (fun n ↦ x (n - k)) 2 := by
  have hx := (memℓp_gen_iff (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
  rw [memℓp_gen_iff (by norm_num)]
  exact (Equiv.subRight k).summable_iff.mpr hx

private def intShiftLinear (k : ℤ) :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ x (n - k), memℓp_shift_int x k⟩
  invFun x := ⟨fun n ↦ x (n + k), show Memℓp (fun n ↦ x (n + k)) 2 from by
    simpa [sub_neg_eq_add] using memℓp_shift_int x (-k)⟩
  map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
  left_inv x := lp.ext (funext fun _ ↦ by simp)
  right_inv x := lp.ext (funext fun _ ↦ by simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun n ↦ x (n - k), memℓp_shift_int x k⟩ : lp (fun _ : ℤ ↦ ℂ) 2)
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    change ‖(⟨fun n ↦ x (n - k), memℓp_shift_int x k⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 = ‖x‖ ^ 2
    rw [h1, h2]
    exact (Equiv.subRight k).tsum_eq (fun n ↦ ‖x n‖ ^ 2)

/-- Witness of a `[Nontrivial]` Hilbert space and unitary `ℤ`-action with
`HasNoFiniteDimInvariantSubspace`: the bilateral shift on `ℓ²(ℤ, ℂ)`. -/
theorem exists_nontrivial_hasNoFiniteDimInvariantSubspace :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : Nontrivial H)
      (U : ℤ → (H ≃ₗᵢ[ℂ] H)), HasNoFiniteDimInvariantSubspace U := by
  have hNontriv : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ by
      have h0 := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z 0) h; simp at h0⟩⟩
  refine ⟨lp (fun _ : ℤ ↦ ℂ) 2, inferInstance, inferInstance, hNontriv,
    intShiftLinear, fun W hW_fin hW_inv ↦ ?_⟩
  by_contra hW_ne
  let T : W →ₗ[ℂ] W :=
    ⟨⟨fun w ↦ ⟨intShiftLinear 1 w.val, hW_inv 1 w.val w.property⟩,
      fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩
  have hW_nontriv : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
  have hw_eq : intShiftLinear 1 w.val = μ • w.val :=
    congrArg (fun z : W ↦ z.val) ((Module.End.mem_eigenspace_iff).mp hw_mem)
  have hμ_norm : ‖μ‖ = 1 := by
    have hn := (intShiftLinear 1).norm_map w.val
    rw [hw_eq, norm_smul] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hw_ne))
      (hn.trans (one_mul _).symm)
  have hshift_norm : ∀ n : ℤ, ‖w.val (n - 1)‖ = ‖w.val n‖ := fun n ↦ by
    have hpt : w.val (n - 1) = μ * w.val n :=
      congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z n) hw_eq
    rw [hpt, norm_mul, hμ_norm, one_mul]
  have hconst : ∀ n : ℤ, ‖w.val n‖ ^ 2 = ‖w.val 0‖ ^ 2 := fun n ↦ by
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
        have hk := hshift_norm ((k : ℤ) + 1); simp only [add_sub_cancel_right] at hk; rw [← hk, ih]
    | pred k ih => rw [hshift_norm (-(k : ℤ)), ih]
  have hw_sum : Summable fun n : ℤ ↦ ‖w.val n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp w.val)
  have h0_le : ‖w.val 0‖ ^ 2 = 0 := by
    by_contra hpos
    have hfin := Metric.tendsto_nhds.mp hw_sum.tendsto_cofinite_zero (‖w.val 0‖ ^ 2)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hpos))
    rw [Filter.eventually_cofinite, show {n : ℤ | ¬dist (‖w.val n‖ ^ 2) 0 < ‖w.val 0‖ ^ 2} =
      Set.univ from Set.eq_univ_iff_forall.mpr fun n ↦ by
        simp [hconst n, Real.norm_of_nonneg (sq_nonneg _)]] at hfin
    exact Set.infinite_univ hfin
  exact hw_ne (Subtype.ext (lp.ext (funext fun n ↦ by
    have hn : ‖w.val n‖ ^ 2 = 0 := (hconst n).trans h0_le
    rwa [sq_eq_zero_iff, norm_eq_zero] at hn)))

/-- Witness of a `[Nontrivial]` Hilbert space and unitary action failing
`HasNoFiniteDimInvariantSubspace`: the trivial action on `ℂ`. -/
theorem exists_nontrivial_not_hasNoFiniteDimInvariantSubspace :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : Nontrivial H)
      (U : ℤ → (H ≃ₗᵢ[ℂ] H)), ¬ HasNoFiniteDimInvariantSubspace U :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, fun _ ↦ LinearIsometryEquiv.refl ℂ ℂ,
    fun h ↦ top_ne_bot (h ⊤ inferInstance fun _ _ _ ↦ trivial)⟩

end Witnesses

end PaperLib.SymmetricFock

end
