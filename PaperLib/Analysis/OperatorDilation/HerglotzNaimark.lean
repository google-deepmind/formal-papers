/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.NumericalRangeCompression
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Sarason's Lemma, Naimark's Herglotz Theorem, and Sz.-Nagy Unitary Dilation

This module develops three foundational operator dilation theorems for bounded linear operators on
Hilbert spaces:

1. **Sarason's semi-invariant subspace lemma**: `OperatorDilation.IsPowerDilation`, the forward
   block upper-triangular dilation criterion `OperatorDilation.isPowerDilation_of_invariant_three`,
   and the converse `OperatorDilation.sarason_semiInvariant` realizing any power dilation `X` of
   `T` on a closed subspace `M` as a `3 × 3` block upper-triangular operator with `(2, 2)` block
   `T` relative to `K = H₁ ⊕ M ⊕ H₃`.
2. **Naimark's operator-valued Herglotz representation theorem**: the general Toeplitz-GNS
   representation `OperatorDilation.naimark_herglotz_general` for analytic `H →L[ℂ] H`-valued
   functions on `Metric.ball 0 1` with `0 ≤ (ℜ (V z) : H →L[ℂ] H)`, the normalized isometric-unitary
   form `OperatorDilation.naimark_herglotz_unitary_dilation` when `V 0 = 1`, Taylor coefficient
   recovery, and the sharpness counterexample
   `OperatorDilation.not_exists_isometry_herglotz_two_mul_one` showing `V 0 = 1` cannot be dropped
   for isometric embeddings.
3. **Sz.-Nagy's unitary dilation theorem**: `OperatorDilation.szNagy_unitary_dilation`, deduced
   from Naimark's theorem via the operator Cayley transform, together with polynomial and resolvent
   compression identities and concrete `[Nontrivial]` witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `OperatorDilation.IsPowerDilation`, `OperatorDilation.isPowerDilation_of_invariant_three`,
  `OperatorDilation.sarason_semiInvariant`.
* `OperatorDilation.naimark_herglotz_general`,
  `OperatorDilation.naimark_herglotz_unitary_dilation`,
  `OperatorDilation.eq_two_smul_compression_of_herglotz_representation`,
  `OperatorDilation.not_exists_isometry_herglotz_two_mul_one`.
* `OperatorDilation.szNagy_unitary_dilation`.
* Concrete positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` and `ℂ`.

## References

* Jim Agler, Zinaida A. Lykova, N. J. Young, *On the Operators with Numerical Range in an
  Ellipse*, arXiv:2311.00680 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology ContinuousLinearMap
open scoped ComplexConjugate ComplexStarModule InnerProductSpace Interval Real

namespace OperatorDilation

universe u v

/-! ### Section 1: Sarason's Semi-Invariant Subspace Lemma -/

section Sarason

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  [CompleteSpace K]

/-- An operator `X : K →L[𝕜] K` is a **power dilation** of `T : M →L[𝕜] M` on a closed (complete)
subspace `M : Submodule 𝕜 K` if `(X ^ n).compression M.subtypeL = T ^ n` for all `n ≥ 1`. -/
def IsPowerDilation (X : K →L[𝕜] K) (M : Submodule 𝕜 K) [CompleteSpace M] (T : M →L[𝕜] M) :
    Prop :=
  ∀ n : ℕ, 1 ≤ n → (X ^ n).compression M.subtypeL = T ^ n

/-- Unfolds `OperatorDilation.IsPowerDilation`. -/
theorem isPowerDilation_def (X : K →L[𝕜] K) (M : Submodule 𝕜 K) [CompleteSpace M] (T : M →L[𝕜] M) :
    IsPowerDilation X M T ↔ ∀ n : ℕ, 1 ≤ n → (X ^ n).compression M.subtypeL = T ^ n :=
  Iff.rfl

/-- Characterization of `IsPowerDilation` over all `n : ℕ` (`n = 0` holds trivially). -/
theorem isPowerDilation_iff_forall_nat (X : K →L[𝕜] K) (M : Submodule 𝕜 K) [CompleteSpace M]
    (T : M →L[𝕜] M) :
    IsPowerDilation X M T ↔ ∀ n : ℕ, (X ^ n).compression M.subtypeL = T ^ n := by
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases n with _ | n
  · simp only [pow_zero, compression_one_submodule]
  · exact h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- Every power dilation satisfies `(X ^ n).compression M.subtypeL = T ^ n` for all `n : ℕ`. -/
theorem IsPowerDilation.compression_pow {X : K →L[𝕜] K} {M : Submodule 𝕜 K} [CompleteSpace M]
    {T : M →L[𝕜] M} (hDil : IsPowerDilation X M T) (n : ℕ) :
    (X ^ n).compression M.subtypeL = T ^ n :=
  (isPowerDilation_iff_forall_nat X M T).mp hDil n

/-- Taking `n = 1` in a power dilation gives `X.compression M.subtypeL = T`. -/
theorem IsPowerDilation.compression_eq {X : K →L[𝕜] K} {M : Submodule 𝕜 K} [CompleteSpace M]
    {T : M →L[𝕜] M} (hDil : IsPowerDilation X M T) :
    X.compression M.subtypeL = T := by
  simpa only [pow_one] using hDil.compression_pow 1

private lemma blockOp3_upperTriangular_pow
    {E₀ E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₀] [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [Module 𝕜 E₀] [Module 𝕜 E₁] [Module 𝕜 E₂]
    (A₀₀ : E₀ →L[𝕜] E₀) (A₀₁ : E₁ →L[𝕜] E₀) (A₀₂ : E₂ →L[𝕜] E₀)
    (A₁₁ : E₁ →L[𝕜] E₁) (A₁₂ : E₂ →L[𝕜] E₁) (A₂₂ : E₂ →L[𝕜] E₂) (n : ℕ) :
    ∃ B₀₁ B₀₂ B₁₂,
      (blockOp3 A₀₀ A₀₁ A₀₂ 0 A₁₁ A₁₂ 0 0 A₂₂) ^ n =
        blockOp3 (A₀₀ ^ n) B₀₁ B₀₂ 0 (A₁₁ ^ n) B₁₂ 0 0 (A₂₂ ^ n) := by
  induction n with
  | zero =>
    refine ⟨0, 0, 0, ?_⟩; simp only [pow_zero, one_def]; exact blockOp3_id.symm
  | succ k ih =>
    obtain ⟨B₀₁, B₀₂, B₁₂, hk⟩ := ih
    refine ⟨A₀₀ ∘L B₀₁ + A₀₁ ∘L (A₁₁ ^ k),
      A₀₀ ∘L B₀₂ + A₀₁ ∘L B₁₂ + A₀₂ ∘L (A₂₂ ^ k),
      A₁₁ ∘L B₁₂ + A₁₂ ∘L (A₂₂ ^ k), ?_⟩
    rw [pow_succ', hk, ContinuousLinearMap.mul_def, blockOp3_comp_blockOp3]
    simp only [comp_zero, zero_comp, add_zero, zero_add, ← ContinuousLinearMap.mul_def,
      ← pow_succ']

/-- **Forward direction of Sarason's lemma**: if `K = H₁ ⊕ H₂ ⊕ H₃` is an orthogonal direct sum of
three complete subspaces and both `H₁` and `H₁ ⊔ H₂` are `X`-invariant, then `X` is block upper
triangular under `Submodule.orthogonalSumThreeEquiv` and is a power dilation of its `(2, 2)`
compression `X.compression H₂.subtypeL`. -/
theorem isPowerDilation_of_invariant_three (X : K →L[𝕜] K)
    (H₁ H₂ H₃ : Submodule 𝕜 K) [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    (h12 : H₁.IsOrtho H₂) (h13 : H₁.IsOrtho H₃) (h23 : H₂.IsOrtho H₃)
    (htop : H₁ ⊔ H₂ ⊔ H₃ = ⊤) (hX1 : ∀ x ∈ H₁, X x ∈ H₁)
    (hX12 : ∀ x ∈ H₁ ⊔ H₂, X x ∈ H₁ ⊔ H₂) :
    ((Submodule.orthogonalSumThreeEquiv H₁ H₂ H₃ h12 h13 h23 htop :
        K →L[𝕜] WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃))) ∘L X ∘L
        ((Submodule.orthogonalSumThreeEquiv H₁ H₂ H₃ h12 h13 h23 htop).symm :
          WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃)) →L[𝕜] K) =
      blockOp3
        (H₁.subtypeL.adjoint ∘L X ∘L H₁.subtypeL)
        (H₁.subtypeL.adjoint ∘L X ∘L H₂.subtypeL)
        (H₁.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)
        0 (X.compression H₂.subtypeL) (H₂.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)
        0 0 (H₃.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)) ∧
      IsPowerDilation X H₂ (X.compression H₂.subtypeL) := by
  have h21 : H₂.subtypeL.adjoint ∘L X ∘L H₁.subtypeL = 0 :=
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho X h12.symm hX1
  have h31 : H₃.subtypeL.adjoint ∘L X ∘L H₁.subtypeL = 0 :=
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho X h13.symm hX1
  have h312 : H₃.IsOrtho (H₁ ⊔ H₂) := (Submodule.isOrtho_iff_le.mpr
    (sup_le (Submodule.isOrtho_iff_le.mp h13) (Submodule.isOrtho_iff_le.mp h23))).symm
  have h32 : H₃.subtypeL.adjoint ∘L X ∘L H₂.subtypeL = 0 :=
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho X h312 fun x hx ↦
      hX12 x (Submodule.mem_sup_right hx)
  let e := Submodule.orthogonalSumThreeEquiv H₁ H₂ H₃ h12 h13 h23 htop
  have hconj : (e : K →L[𝕜] WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃))) ∘L X ∘L
        (e.symm : WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃)) →L[𝕜] K) =
      blockOp3
        (H₁.subtypeL.adjoint ∘L X ∘L H₁.subtypeL)
        (H₁.subtypeL.adjoint ∘L X ∘L H₂.subtypeL)
        (H₁.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)
        0 (X.compression H₂.subtypeL) (H₂.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)
        0 0 (H₃.subtypeL.adjoint ∘L X ∘L H₃.subtypeL) := by
    rw [conj_orthogonalSumThreeEquiv_eq_blockOp3, h21, h31, h32, compression_def]
  have hpow : ∀ m : ℕ,
      (e : K →L[𝕜] WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃))) ∘L (X ^ m) ∘L
        (e.symm : WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃)) →L[𝕜] K) =
        ((e : K →L[𝕜] WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃))) ∘L X ∘L
          (e.symm : WithLp 2 (↥H₁ × WithLp 2 (↥H₂ × ↥H₃)) →L[𝕜] K)) ^ m := fun m ↦ by
    induction m with
    | zero => simp only [pow_zero, one_def]; ext p; simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← ih]
      ext p; simp
  refine ⟨hconj, fun n _ ↦ ?_⟩
  obtain ⟨B₀₁, B₀₂, B₁₂, hblockPow⟩ := blockOp3_upperTriangular_pow
    (H₁.subtypeL.adjoint ∘L X ∘L H₁.subtypeL) (H₁.subtypeL.adjoint ∘L X ∘L H₂.subtypeL)
    (H₁.subtypeL.adjoint ∘L X ∘L H₃.subtypeL) (X.compression H₂.subtypeL)
    (H₂.subtypeL.adjoint ∘L X ∘L H₃.subtypeL) (H₃.subtypeL.adjoint ∘L X ∘L H₃.subtypeL) n
  have heq : blockOp3
      (H₁.subtypeL.adjoint ∘L (X ^ n) ∘L H₁.subtypeL)
      (H₁.subtypeL.adjoint ∘L (X ^ n) ∘L H₂.subtypeL)
      (H₁.subtypeL.adjoint ∘L (X ^ n) ∘L H₃.subtypeL)
      (H₂.subtypeL.adjoint ∘L (X ^ n) ∘L H₁.subtypeL)
      (H₂.subtypeL.adjoint ∘L (X ^ n) ∘L H₂.subtypeL)
      (H₂.subtypeL.adjoint ∘L (X ^ n) ∘L H₃.subtypeL)
      (H₃.subtypeL.adjoint ∘L (X ^ n) ∘L H₁.subtypeL)
      (H₃.subtypeL.adjoint ∘L (X ^ n) ∘L H₂.subtypeL)
      (H₃.subtypeL.adjoint ∘L (X ^ n) ∘L H₃.subtypeL) =
      blockOp3 ((H₁.subtypeL.adjoint ∘L X ∘L H₁.subtypeL) ^ n) B₀₁ B₀₂ 0
        ((X.compression H₂.subtypeL) ^ n) B₁₂ 0 0
        ((H₃.subtypeL.adjoint ∘L X ∘L H₃.subtypeL) ^ n) := by
    rw [← conj_orthogonalSumThreeEquiv_eq_blockOp3 (X ^ n) H₁ H₂ H₃ h12 h13 h23 htop, hpow n,
      hconj, hblockPow]
  rw [blockOp3_eq_iff] at heq
  rw [compression_def]
  exact heq.2.2.2.2.1

/-- **Sarason's semi-invariant subspace lemma**: if `X : K →L[𝕜] K` is a power dilation of
`T : M →L[𝕜] M` on a complete subspace `M : Submodule 𝕜 K`, then there exist closed subspaces
`H₁, H₃ : Submodule 𝕜 K` pairwise orthogonal with `M` and spanning `⊤`, such that both `H₁` and
`H₁ ⊔ M` are `X`-invariant and `Submodule.orthogonalSumThreeEquiv` conjugates `X` to a `3 × 3`
upper-triangular block operator with `(2, 2)` block equal to `T`. -/
theorem sarason_semiInvariant {X : K →L[𝕜] K} {M : Submodule 𝕜 K} [CompleteSpace M]
    {T : M →L[𝕜] M} (hDil : IsPowerDilation X M T) :
    ∃ (H₁ H₃ : Submodule 𝕜 K) (_ : CompleteSpace H₁) (_ : CompleteSpace H₃)
      (h1M : H₁.IsOrtho M) (h13 : H₁.IsOrtho H₃) (hM3 : M.IsOrtho H₃)
      (htop : H₁ ⊔ M ⊔ H₃ = ⊤),
      IsClosed (H₁ : Set K) ∧ IsClosed (H₃ : Set K) ∧
      (∀ x ∈ H₁, X x ∈ H₁) ∧ (∀ x ∈ H₁ ⊔ M, X x ∈ H₁ ⊔ M) ∧
      ((Submodule.orthogonalSumThreeEquiv H₁ M H₃ h1M h13 hM3 htop :
          K →L[𝕜] WithLp 2 (↥H₁ × WithLp 2 (↥M × ↥H₃))) ∘L X ∘L
        ((Submodule.orthogonalSumThreeEquiv H₁ M H₃ h1M h13 hM3 htop).symm :
          WithLp 2 (↥H₁ × WithLp 2 (↥M × ↥H₃)) →L[𝕜] K) =
        blockOp3
          (H₁.subtypeL.adjoint ∘L X ∘L H₁.subtypeL)
          (H₁.subtypeL.adjoint ∘L X ∘L M.subtypeL)
          (H₁.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)
          0 T (M.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)
          0 0 (H₃.subtypeL.adjoint ∘L X ∘L H₃.subtypeL)) := by
  let M0 : Submodule 𝕜 K := Submodule.span 𝕜 (⋃ n : ℕ, (X ^ n) '' (M : Set K))
  let clM : Submodule 𝕜 K := M0.topologicalClosure
  let H₁ : Submodule 𝕜 K := clM ⊓ Mᗮ
  let H₃ : Submodule 𝕜 K := clMᗮ
  have hclM_closed : IsClosed (clM : Set K) := M0.isClosed_topologicalClosure
  have hH₁_closed : IsClosed (H₁ : Set K) := hclM_closed.inter M.isClosed_orthogonal
  have hH₃_closed : IsClosed (H₃ : Set K) := clM.isClosed_orthogonal
  have : CompleteSpace clM := hclM_closed.completeSpace_coe
  have : CompleteSpace H₁ := hH₁_closed.completeSpace_coe
  have : CompleteSpace H₃ := hH₃_closed.completeSpace_coe
  have hM_le_clM : M ≤ clM := fun y hy ↦ M0.le_topologicalClosure (Submodule.subset_span
    (Set.mem_iUnion.mpr ⟨0, ⟨y, hy, by simp⟩⟩))
  have hX_M0 : ∀ x ∈ M0, X x ∈ M0 := fun x hx ↦
    Submodule.span_induction (fun _ hz ↦ by
      rcases Set.mem_iUnion.mp hz with ⟨n, y, hy, rfl⟩
      refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨n + 1, y, hy, ?_⟩)
      rw [pow_succ', mul_apply_eq_comp])
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  have hX_clM : ∀ x ∈ clM, X x ∈ clM := fun x hx ↦ by
    have hx' : x ∈ closure (M0 : Set K) := Submodule.topologicalClosure_coe (s := M0) ▸ hx
    have hsub : closure (X '' (M0 : Set K)) ⊆ closure (M0 : Set K) :=
      closure_mono fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hX_M0 y hy
    change X x ∈ (M0.topologicalClosure : Set K)
    rw [Submodule.topologicalClosure_coe]
    exact hsub ((image_closure_subset_closure_image X.continuous) (Set.mem_image_of_mem X hx'))
  have h1M : H₁.IsOrtho M := Submodule.isOrtho_iff_le.mpr fun _ hx ↦ hx.2
  have h13 : H₁.IsOrtho H₃ :=
    Submodule.isOrtho_iff_le.mpr fun _ hx ↦ Submodule.le_orthogonal_orthogonal _ hx.1
  have hM3 : M.IsOrtho H₃ :=
    Submodule.isOrtho_iff_le.mpr fun _ hx ↦ Submodule.le_orthogonal_orthogonal _ (hM_le_clM hx)
  have h1M_eq : H₁ ⊔ M = clM := by
    rw [sup_comm]
    simpa only [H₁, inf_comm] using
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hM_le_clM
  have htop : H₁ ⊔ M ⊔ H₃ = ⊤ := by
    rw [h1M_eq]; exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hproj_comm : ∀ x ∈ clM,
      M.orthogonalProjectionOnto (X x) =
        M.orthogonalProjectionOnto (X (M.orthogonalProjectionOnto x : K)) := by
    let F : Set K := {x : K | M.orthogonalProjectionOnto (X x) =
      M.orthogonalProjectionOnto (X (M.orthogonalProjectionOnto x : K))}
    have hF_closed : IsClosed F := isClosed_eq
      (M.orthogonalProjectionOnto.continuous.comp X.continuous)
      (M.orthogonalProjectionOnto.continuous.comp
        (X.continuous.comp (M.subtypeL.continuous.comp M.orthogonalProjectionOnto.continuous)))
    have hF_M0 : (M0 : Set K) ⊆ F := fun x hx ↦
      Submodule.span_induction (fun _ hz ↦ by
        rcases Set.mem_iUnion.mp hz with ⟨n, y, hy, rfl⟩
        change M.orthogonalProjectionOnto (X ((X ^ n) y)) =
          M.orthogonalProjectionOnto (X (M.orthogonalProjectionOnto ((X ^ n) y) : K))
        have hLHS : M.orthogonalProjectionOnto (X ((X ^ n) y)) = (T ^ (n + 1)) ⟨y, hy⟩ := by
          simpa only [compression_apply, Submodule.adjoint_subtypeL, Submodule.subtypeL_apply,
            pow_succ', mul_apply_eq_comp] using
              congrArg (fun f : M →L[𝕜] M ↦ f ⟨y, hy⟩) (hDil.compression_pow (n + 1))
        have hn : M.orthogonalProjectionOnto ((X ^ n) y) = (T ^ n) ⟨y, hy⟩ := by
          simpa only [compression_apply, Submodule.adjoint_subtypeL, Submodule.subtypeL_apply]
            using congrArg (fun f : M →L[𝕜] M ↦ f ⟨y, hy⟩) (hDil.compression_pow n)
        have h1 : M.orthogonalProjectionOnto (X ((T ^ n) ⟨y, hy⟩ : K)) =
            T ((T ^ n) ⟨y, hy⟩) := by
          simpa only [compression_apply, Submodule.adjoint_subtypeL, Submodule.subtypeL_apply]
            using congrArg (fun f : M →L[𝕜] M ↦ f ((T ^ n) ⟨y, hy⟩)) hDil.compression_eq
        rw [hLHS, hn, h1, pow_succ', mul_apply_eq_comp])
        (by simp [F])
        (fun a b _ _ ha hb ↦ by
          change M.orthogonalProjectionOnto (X (a + b)) =
            M.orthogonalProjectionOnto (X (M.orthogonalProjectionOnto (a + b) : K))
          simp only [map_add, Submodule.coe_add] at ha hb ⊢; rw [ha, hb])
        (fun c a _ ha ↦ by
          change M.orthogonalProjectionOnto (X (c • a)) =
            M.orthogonalProjectionOnto (X (M.orthogonalProjectionOnto (c • a) : K))
          simp only [map_smul, SetLike.val_smul] at ha ⊢; rw [ha]) hx
    exact fun x hx ↦ closure_minimal hF_M0 hF_closed hx
  have hX1 : ∀ x ∈ H₁, X x ∈ H₁ := fun x hx ↦ by
    refine ⟨hX_clM x hx.1, ?_⟩
    change X x ∈ Mᗮ
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, hproj_comm x hx.1,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hx.2, Submodule.coe_zero, map_zero,
      map_zero]
  have hX12 : ∀ x ∈ H₁ ⊔ M, X x ∈ H₁ ⊔ M := fun x hx ↦ by
    rw [h1M_eq] at hx ⊢; exact hX_clM x hx
  have hfwd := isPowerDilation_of_invariant_three X H₁ M H₃ h1M h13 hM3 htop hX1 hX12
  refine ⟨H₁, H₃, inferInstance, inferInstance, h1M, h13, hM3, htop, hH₁_closed, hH₃_closed,
    hX1, hX12, ?_⟩
  simpa only [hDil.compression_eq] using hfwd.1

end Sarason

/-! ### Section 2: Naimark's Operator-Valued Herglotz Representation Theorem -/

section NaimarkHerglotz

private lemma nonneg_realPart_iff_re_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} :
    (0 : H →L[ℂ] H) ≤ (ℜ A : H →L[ℂ] H) ↔ ∀ x : H, 0 ≤ (⟪x, A x⟫_ℂ).re := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  have hsym : ∀ x : H, ⟪(ℜ A : H →L[ℂ] H) x, x⟫_ℂ = ⟪x, (ℜ A : H →L[ℂ] H) x⟫_ℂ := fun x ↦ by
    rw [← adjoint_inner_right, ← star_eq_adjoint, (ℜ A).property.star_eq]
  simp [hsym, inner_realPart_apply_self]

private lemma norm_smul_lt_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z • T‖ < 1 := by
  rw [norm_smul]
  calc ‖z‖ * ‖T‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg z)
    _ = ‖z‖ := mul_one _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma isUnit_one_sub_smul_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IsUnit ((1 : H →L[ℂ] H) - z • T) :=
  isUnit_one_sub_of_norm_lt_one (norm_smul_lt_one hT hz)

private lemma hasSum_inverse_one_sub_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • (T ^ n)) (Ring.inverse ((1 : H →L[ℂ] H) - z • T)) := by
  simpa only [smul_pow] using hasSum_geom_series_inverse (z • T) (norm_smul_lt_one hT hz)

private lemma hasSum_cayley_transform {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ if n = 0 then (1 : H →L[ℂ] H) else (2 : ℂ) • z ^ n • (T ^ n))
      (((1 : H →L[ℂ] H) + z • T) ∘L Ring.inverse ((1 : H →L[ℂ] H) - z • T)) := by
  have hs := hasSum_inverse_one_sub_smul hT hz
  have hs2 : HasSum (fun n : ℕ ↦ z ^ (n + 1) • (T ^ (n + 1)))
      ((z • T) ∘L Ring.inverse (1 - z • T)) := by
    have hmul := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (z • T)).hasSum hs
    have hfun : (fun n : ℕ ↦ z ^ (n + 1) • (T ^ (n + 1))) =
        fun n : ℕ ↦ (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (z • T)) (z ^ n • (T ^ n)) :=
      funext fun n ↦ by
        rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_def, comp_smul, smul_comp,
          smul_smul, ← ContinuousLinearMap.mul_def, pow_succ z n, pow_succ' T n]
    rw [hfun]
    exact hmul
  have hs2' : HasSum (fun n : ℕ ↦ if n = 0 then (0 : H →L[ℂ] H) else z ^ n • (T ^ n))
      ((z • T) ∘L Ring.inverse (1 - z • T)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false] using hs2
  have hsum := hs.add hs2'
  have hadd : Ring.inverse (1 - z • T) + (z • T) ∘L Ring.inverse (1 - z • T) =
      (1 + z • T) ∘L Ring.inverse (1 - z • T) := by rw [add_comp, one_def, id_comp]
  rw [hadd] at hsum
  have hfun2 : (fun n : ℕ ↦ if n = 0 then (1 : H →L[ℂ] H) else (2 : ℂ) • z ^ n • (T ^ n)) =
      fun n : ℕ ↦ z ^ n • (T ^ n) + if n = 0 then 0 else z ^ n • (T ^ n) :=
    funext fun n ↦ by rcases n with _ | n <;> simp [two_smul]
  rw [hfun2]
  exact hsum

private lemma norm_unitary_clm_le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : K ≃ₗᵢ[ℂ] K) : ‖U.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun k ↦ by
    change ‖U k‖ ≤ 1 * ‖k‖; rw [one_mul, U.norm_map]

private lemma hasSum_comp_cayley_transform {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : H →L[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • (if n = 0 then B.adjoint ∘L B else
        (2 : ℂ) • (B.adjoint ∘L (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L B)))
      (B.adjoint ∘L (((1 : K →L[ℂ] K) + z • U.toLinearIsometry.toContinuousLinearMap) ∘L
        Ring.inverse ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap)) ∘L B) := by
  let Φ : (K →L[ℂ] K) →L[ℂ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.compL ℂ H K H B.adjoint).comp ((ContinuousLinearMap.compL ℂ H K K).flip B)
  have hΦ := Φ.hasSum (hasSum_cayley_transform (norm_unitary_clm_le_one U) hz)
  dsimp only [Φ, compL_apply, flip_apply] at hΦ
  have hfun : (fun n : ℕ ↦ z ^ n • (if n = 0 then B.adjoint ∘L B else
        (2 : ℂ) • (B.adjoint ∘L (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L B))) =
      fun n : ℕ ↦ B.adjoint ∘L (if n = 0 then (1 : K →L[ℂ] K) else
        (2 : ℂ) • z ^ n • (U.toLinearIsometry.toContinuousLinearMap ^ n)) ∘L B :=
    funext fun n ↦ by
      rcases n with _ | m
      · simp [one_def]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          comp_smul, smul_comp, smul_comm (2 : ℂ) (z ^ (m + 1))]
  rw [hfun]
  exact hΦ

private lemma integral_exp_mul_I_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * m * θ) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [show (fun θ : ℝ ↦ Complex.exp (Complex.I * m * θ)) =
      fun θ : ℝ ↦ Complex.exp ((Complex.I * m) * θ) from rfl, integral_exp_mul_complex hne]
    have hexp : Complex.exp (Complex.I * m * (2 * π : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * (2 * π : ℂ) = (m : ℂ) * (2 * π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp]

private noncomputable def herglotzCoeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : ℂ → H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n V 0

private noncomputable def herglotzKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : ℂ → H →L[ℂ] H) : ℤ → H →L[ℂ] H
  | 0 => (ℜ (V 0) : H →L[ℂ] H)
  | (n + 1 : ℕ) => (1 / 2 : ℂ) • herglotzCoeff V (n + 1)
  | -((n + 1 : ℕ) : ℤ) => ((1 / 2 : ℂ) • herglotzCoeff V (n + 1)).adjoint

private lemma adjoint_herglotzKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : ℂ → H →L[ℂ] H) (m : ℤ) :
    (herglotzKernel V m).adjoint = herglotzKernel V (-m) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact (ℜ (V 0)).prop
    | succ n => rfl
  | negSucc n => simp only [Int.negSucc_eq, neg_neg]; exact adjoint_adjoint _

private lemma herglotzKernel_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : ℂ → H →L[ℂ] H) :
    herglotzKernel V 0 = (ℜ (V 0) : H →L[ℂ] H) := rfl

private lemma herglotzKernel_ofNat_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : ℂ → H →L[ℂ] H) (n : ℕ) :
    herglotzKernel V ((n + 1 : ℕ) : ℤ) = (1 / 2 : ℂ) • herglotzCoeff V (n + 1) := rfl

private lemma herglotzKernel_neg_ofNat_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : ℂ → H →L[ℂ] H) (n : ℕ) :
    herglotzKernel V (-((n + 1 : ℕ) : ℤ)) = ((1 / 2 : ℂ) • herglotzCoeff V (n + 1)).adjoint := rfl

private lemma integral_herglotz_matrix_entry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : ℂ → H →L[ℂ] H}
    (hV_diff : DifferentiableOn ℂ V (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (j k : ℤ) (x y : H) :
    (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
          ⟪x, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) y⟫_ℂ =
      (r : ℂ) ^ (k - j).natAbs * ⟪x, herglotzKernel V (k - j) y⟫_ℂ := by
  let C := herglotzCoeff V
  let F : ℕ → ℝ → ℂ := fun n θ ↦ (2 : ℂ)⁻¹ * (r : ℂ) ^ n *
    (Complex.exp (Complex.I * ((j - k + n : ℤ) : ℂ) * θ) * ⟪x, C n y⟫_ℂ +
      Complex.exp (Complex.I * ((j - k - n : ℤ) : ℂ) * θ) * ⟪x, (C n).adjoint y⟫_ℂ)
  have hC_taylor : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • C n) (V z) :=
    fun z hz ↦ by
      have hfun : (fun n : ℕ ↦ z ^ n • C n) =
          fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • z ^ n • iteratedDeriv n V 0 :=
        funext fun n ↦ by dsimp only [C, herglotzCoeff]; rw [smul_comm]
      rw [hfun]
      simpa only [sub_zero] using Complex.hasSum_taylorSeries_on_ball hV_diff hz
  have hsum_F : ∀ θ : ℝ, HasSum (fun n ↦ F n θ)
      (Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
        ⟪x, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) y⟫_ℂ) := by
    intro θ
    set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    have hV := hC_taylor w hw
    have h1 : HasSum (fun n : ℕ ↦ w ^ n * ⟪x, C n y⟫_ℂ) ⟪x, V w y⟫_ℂ := by
      let L1 : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
      simpa only [L1, comp_apply, innerSL_apply_apply, apply_apply, smul_apply,
        inner_smul_right] using L1.hasSum hV
    have h2 : HasSum (fun n : ℕ ↦ conj (w ^ n * ⟪y, C n x⟫_ℂ)) (conj ⟪y, V w x⟫_ℂ) := by
      let L2 : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)
      have h2' : HasSum (fun n : ℕ ↦ w ^ n * ⟪y, C n x⟫_ℂ) ⟪y, V w x⟫_ℂ := by
        simpa only [L2, comp_apply, innerSL_apply_apply, apply_apply, smul_apply,
          inner_smul_right] using L2.hasSum hV
      exact Complex.conjCLE.toContinuousLinearMap.hasSum h2'
    have hadd := ((h1.add h2).mul_left (2 : ℂ)⁻¹).mul_left
      (Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ))
    have hrhs : Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
        ((2 : ℂ)⁻¹ * (⟪x, V w y⟫_ℂ + conj ⟪y, V w x⟫_ℂ)) =
        Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
          ⟪x, (ℜ (V w) : H →L[ℂ] H) y⟫_ℂ := by
      congr 1
      rw [realPart_apply_coe, smul_apply, add_apply, star_eq_adjoint, ← Complex.coe_smul,
        inner_smul_right, inner_add_right, adjoint_inner_right, inner_conj_symm (V w x) y]
      push_cast; rfl
    rw [hrhs] at hadd
    have hfunF : (fun n ↦ F n θ) = fun n ↦ Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
        ((2 : ℂ)⁻¹ * (w ^ n * ⟪x, C n y⟫_ℂ + conj (w ^ n * ⟪y, C n x⟫_ℂ))) :=
      funext fun n ↦ by
        have hconj_w : conj (w ^ n) = (r : ℂ) ^ n * Complex.exp (-Complex.I * n * θ) := by
          rw [map_pow, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, mul_pow, ← Complex.exp_natCast_mul]; congr 2; ring
        have hpow_w : w ^ n = (r : ℂ) ^ n * Complex.exp (Complex.I * n * θ) := by
          rw [mul_pow, ← Complex.exp_natCast_mul]; congr 2; ring
        have he1 : Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
            Complex.exp (Complex.I * n * θ) =
            Complex.exp (Complex.I * ((j - k + n : ℤ) : ℂ) * θ) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have he2 : Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
            Complex.exp (-Complex.I * n * θ) =
            Complex.exp (Complex.I * ((j - k - n : ℤ) : ℂ) * θ) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        dsimp only [F]
        rw [map_mul, hconj_w, hpow_w, inner_conj_symm, adjoint_inner_right, ← he1, ← he2]; ring
    rw [hfunF]
    exact hadd
  let R : ℝ := (1 + r) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hrR : r < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hR_mem : (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; exact hR1
  have htend : Tendsto (fun n : ℕ ↦ ‖(R : ℂ) ^ n • C n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hC_taylor (R : ℂ) hR_mem).summable.tendsto_atTop_zero.norm
  obtain ⟨M, hM⟩ := htend.bddAbove_range
  have hM0 : 0 ≤ M := (norm_nonneg ((R : ℂ) ^ 0 • C 0)).trans (hM ⟨0, rfl⟩)
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ (M * ‖x‖ * ‖y‖) * (r / R) ^ n
  have hF_bound : ∀ n, ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * π) → ‖F n θ‖ ≤ bound n θ := by
    intro n; refine ae_of_all _ fun θ _ ↦ ?_
    have hR_pow : R ^ n * ‖C n‖ ≤ M := by
      have h1 : ‖(R : ℂ) ^ n • C n‖ ≤ M := hM ⟨n, rfl⟩
      rwa [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at h1
    have hr_pow : r ^ n * ‖C n‖ ≤ M * (r / R) ^ n := by
      calc r ^ n * ‖C n‖ = (r / R) ^ n * (R ^ n * ‖C n‖) := by
            rw [div_pow]; field_simp [ne_of_gt (pow_pos hR_pos n)]
        _ ≤ M * (r / R) ^ n := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hR_pow (by positivity)
    have hnorm_e : ∀ m : ℤ, ‖Complex.exp (Complex.I * (m : ℂ) * θ)‖ = 1 := fun m ↦ by
      rw [show Complex.I * (m : ℂ) * θ = (((m : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hip1 : ‖⟪x, C n y⟫_ℂ‖ ≤ ‖x‖ * (‖C n‖ * ‖y‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((C n).le_opNorm y) (norm_nonneg x))
    have hip2 : ‖⟪x, (C n).adjoint y⟫_ℂ‖ ≤ ‖x‖ * (‖C n‖ * ‖y‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [ContinuousLinearMap.adjoint.norm_map] using (C n).adjoint.le_opNorm y)
        (norm_nonneg x))
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    calc (2 : ℝ)⁻¹ * r ^ n *
          ‖Complex.exp (Complex.I * ((j - k + n : ℤ) : ℂ) * θ) * ⟪x, C n y⟫_ℂ +
            Complex.exp (Complex.I * ((j - k - n : ℤ) : ℂ) * θ) * ⟪x, (C n).adjoint y⟫_ℂ‖
        ≤ (2 : ℝ)⁻¹ * r ^ n * (‖⟪x, C n y⟫_ℂ‖ + ‖⟪x, (C n).adjoint y⟫_ℂ‖) := by
          gcongr; refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hnorm_e, hnorm_e, one_mul, one_mul]
      _ ≤ (2 : ℝ)⁻¹ * r ^ n * (2 * (‖C n‖ * ‖x‖ * ‖y‖)) := by
          nlinarith [hip1, hip2, norm_nonneg x, norm_nonneg y, norm_nonneg (C n),
            pow_nonneg hr0.le n]
      _ = (r ^ n * ‖C n‖) * ‖x‖ * ‖y‖ := by ring
      _ ≤ (M * (r / R) ^ n) * ‖x‖ * ‖y‖ := by gcongr
      _ = (M * ‖x‖ * ‖y‖) * (r / R) ^ n := by ring
  have hbound_sum : Summable (fun n ↦ (M * ‖x‖ * ‖y‖) * (r / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le hR_pos.le)
      ((div_lt_one hR_pos).mpr hrR)).mul_left _
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence bound
    (fun n ↦ Continuous.aestronglyMeasurable (by dsimp only [F]; fun_prop)) hF_bound
    (ae_of_all _ fun _ _ ↦ hbound_sum) (by dsimp only [bound]; exact intervalIntegrable_const)
    (ae_of_all _ fun θ _ ↦ hsum_F θ)
  have hint_eval : ∀ n : ℕ, ∫ θ in (0 : ℝ)..(2 * π), F n θ =
      (2 : ℂ)⁻¹ * (r : ℂ) ^ n *
        ((if j - k + n = 0 then (2 * π : ℂ) else 0) * ⟪x, C n y⟫_ℂ +
          (if j - k - n = 0 then (2 * π : ℂ) else 0) * ⟪x, (C n).adjoint y⟫_ℂ) := fun n ↦ by
    have hc1 : IntervalIntegrable (fun θ : ℝ ↦
        Complex.exp (Complex.I * ((j - k + n : ℤ) : ℂ) * θ) * ⟪x, C n y⟫_ℂ) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hc2 : IntervalIntegrable (fun θ : ℝ ↦
        Complex.exp (Complex.I * ((j - k - n : ℤ) : ℂ) * θ) * ⟪x, (C n).adjoint y⟫_ℂ)
        volume 0 (2 * π) := Continuous.intervalIntegrable (by fun_prop) _ _
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_exp_mul_I_int (j - k + n), integral_exp_mul_I_int (j - k - n)]
  have hsingle : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * π), F n θ)
      ((2 * π : ℂ) * (r : ℂ) ^ (k - j).natAbs * ⟪x, herglotzKernel V (k - j) y⟫_ℂ) := by
    convert hasSum_single (k - j).natAbs fun n hn ↦ ?_
    · rw [hint_eval]
      rcases lt_trichotomy (k - j) 0 with hlt | heq | hgt
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hlt.ne)
        have hneg : k - j = -(((m + 1 : ℕ) : ℤ)) := by omega
        have h1 : j - k + ((k - j).natAbs : ℤ) ≠ 0 := by omega
        have h2 : j - k - ((k - j).natAbs : ℤ) = 0 := by omega
        simp only [h1, h2, ↓reduceIte, zero_mul, zero_add]
        rw [hm, hneg, herglotzKernel_neg_ofNat_succ, map_smulₛₗ, smul_apply, inner_smul_right,
          map_div₀, map_one, map_ofNat]
        dsimp only [C]; ring
      · have hC0 : C 0 = V 0 := by simp [C, herglotzCoeff]
        have hjk : j - k = 0 := by omega
        simp only [heq, hjk, Int.natAbs_zero, Nat.cast_zero, add_zero, sub_zero, ↓reduceIte,
          pow_zero, herglotzKernel_zero, realPart_apply_coe, smul_apply, add_apply,
          star_eq_adjoint, ← Complex.coe_smul, inner_smul_right, inner_add_right, hC0]
        push_cast; ring
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hgt.ne')
        have hpos : k - j = ((m + 1 : ℕ) : ℤ) := by omega
        have h1 : j - k + ((k - j).natAbs : ℤ) = 0 := by omega
        have h2 : j - k - ((k - j).natAbs : ℤ) ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte, zero_mul, add_zero]
        rw [hm, hpos, herglotzKernel_ofNat_succ, smul_apply, inner_smul_right]; ring
    · have h1 : j - k + (n : ℤ) ≠ 0 := by omega
      have h2 : j - k - (n : ℤ) ≠ 0 := by omega
      simp [hint_eval, h1, h2]
  rw [hint_sum.unique hsingle]
  have h2pi : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [h2pi]

private lemma herglotzKernel_toeplitz_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : ℂ → H →L[ℂ] H}
    (hV_diff : DifferentiableOn ℂ V (Metric.ball 0 1))
    (hV_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, (0 : H →L[ℂ] H) ≤ (ℜ (V z) : H →L[ℂ] H))
    (f : ℤ →₀ H) :
    0 ≤ (∑ j ∈ f.support, ∑ k ∈ f.support, ⟪f j, herglotzKernel V (k - j) (f k)⟫_ℂ).re := by
  have hr_nonneg : ∀ r : ℝ, 0 < r → r < 1 →
      0 ≤ (∑ j ∈ f.support, ∑ k ∈ f.support,
        (r : ℂ) ^ (k - j).natAbs * ⟪f j, herglotzKernel V (k - j) (f k)⟫_ℂ).re := by
    intro r hr0 hr1
    let u : ℝ → H := fun θ ↦ ∑ j ∈ f.support, Complex.exp (-Complex.I * j * θ) • f j
    have hball : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 :=
      fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    have hcont_V : Continuous fun θ : ℝ ↦
        (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) : H →L[ℂ] H) := by
      have h1 : Continuous fun θ : ℝ ↦ V ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        hV_diff.continuousOn.comp_continuous (by fun_prop) hball
      have hre : (fun θ : ℝ ↦ (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) : H →L[ℂ] H)) =
          fun θ : ℝ ↦ (2 : ℝ)⁻¹ • (V ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
            (V ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).adjoint) := by
        ext θ x; simp [realPart_apply_coe, star_eq_adjoint]
      rw [hre]
      exact (h1.add (ContinuousLinearMap.adjoint.continuous.comp h1)).const_smul (2 : ℝ)⁻¹
    have hrepr : ∑ j ∈ f.support, ∑ k ∈ f.support,
          (r : ℂ) ^ (k - j).natAbs * ⟪f j, herglotzKernel V (k - j) (f k)⟫_ℂ =
        (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          ⟪u θ, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (u θ)⟫_ℂ := by
      have hintegrand : ∀ θ : ℝ,
          ⟪u θ, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (u θ)⟫_ℂ =
          ∑ j ∈ f.support, ∑ k ∈ f.support,
            Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
              ⟪f j, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (f k)⟫_ℂ := by
        intro θ
        rw [show u θ = ∑ j ∈ f.support, Complex.exp (-Complex.I * j * θ) • f j from rfl, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_smul_right]
        have hconj : conj (Complex.exp (-Complex.I * j * θ)) = Complex.exp (Complex.I * j * θ) := by
          rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
        rw [hconj, ← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
      have hint_term : ∀ j k : ℤ, IntervalIntegrable (fun θ : ℝ ↦
          Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
            ⟪f j, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (f k)⟫_ℂ)
          volume 0 (2 * π) := fun j k ↦ Continuous.intervalIntegrable
        (Continuous.mul (by fun_prop)
          (continuous_const.inner ((ContinuousLinearMap.apply ℂ H (f k)).continuous.comp hcont_V)))
        _ _
      simp_rw [hintegrand]
      have hint_sum1 : ∫ θ in (0 : ℝ)..(2 * π),
          ∑ j ∈ f.support, ∑ k ∈ f.support,
            Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
              ⟪f j, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (f k)⟫_ℂ =
          ∑ j ∈ f.support, ∫ θ in (0 : ℝ)..(2 * π), ∑ k ∈ f.support,
            Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
              ⟪f j, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (f k)⟫_ℂ :=
        intervalIntegral.integral_finsetSum fun j _ ↦ Continuous.intervalIntegrable
          (continuous_finsetSum _ fun k _ ↦ Continuous.mul (by fun_prop)
            (continuous_const.inner
              ((ContinuousLinearMap.apply ℂ H (f k)).continuous.comp hcont_V)))
          _ _
      rw [hint_sum1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hint_sum2 : ∫ θ in (0 : ℝ)..(2 * π), ∑ k ∈ f.support,
            Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
              ⟪f j, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (f k)⟫_ℂ =
          ∑ k ∈ f.support, ∫ θ in (0 : ℝ)..(2 * π),
            Complex.exp (Complex.I * ((j - k : ℤ) : ℂ) * θ) *
              ⟪f j, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (f k)⟫_ℂ :=
        intervalIntegral.integral_finsetSum fun k _ ↦ hint_term j k
      rw [hint_sum2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦
        (integral_herglotz_matrix_entry hV_diff hr0 hr1 j k (f j) (f k)).symm
    rw [hrepr]
    have hre_eq : ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          ⟪u θ, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (u θ)⟫_ℂ).re =
        (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          (⟪u θ, (ℜ (V ((r : ℂ) * Complex.exp (Complex.I * θ))) : H →L[ℂ] H) (u θ)⟫_ℂ).re := by
      rw [show (2 * π : ℂ)⁻¹ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      congr 1
      have hu : Continuous u := continuous_finsetSum _ fun _ _ ↦ by fun_prop
      exact (Complex.reCLM.intervalIntegral_comp_comm
        (Continuous.intervalIntegrable (hu.inner (hcont_V.clm_apply hu)) _ _)).symm
    rw [hre_eq]
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_)
    simpa only [inner_realPart_apply_self, Complex.ofReal_re] using
      nonneg_realPart_iff_re_inner_nonneg.mp (hV_pos _ (hball θ)) (u θ)
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_tend : Tendsto rseq atTop (𝓝 (1 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [rseq, sub_zero] using tendsto_const_nhds.sub ht
  have hsum_tend : Tendsto (fun n : ℕ ↦ (∑ j ∈ f.support, ∑ k ∈ f.support,
        (rseq n : ℂ) ^ (k - j).natAbs * ⟪f j, herglotzKernel V (k - j) (f k)⟫_ℂ).re)
      atTop (𝓝 (∑ j ∈ f.support, ∑ k ∈ f.support, ⟪f j, herglotzKernel V (k - j) (f k)⟫_ℂ).re) := by
    have ht : Tendsto (fun n : ℕ ↦ ∑ j ∈ f.support, ∑ k ∈ f.support,
          (rseq n : ℂ) ^ (k - j).natAbs * ⟪f j, herglotzKernel V (k - j) (f k)⟫_ℂ)
        atTop (𝓝 (∑ j ∈ f.support, ∑ k ∈ f.support,
          (1 : ℂ) ^ (k - j).natAbs * ⟪f j, herglotzKernel V (k - j) (f k)⟫_ℂ)) :=
      tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
        (((Complex.continuous_ofReal.tendsto 1).comp hrseq_tend).pow _).mul tendsto_const_nhds
    simp only [one_pow, one_mul] at ht
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  refine ge_of_tendsto hsum_tend (Eventually.of_forall fun n ↦ hr_nonneg (rseq n) ?_ ?_)
  · have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(by positivity : (0 : ℝ) ≤ n)]
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) h2
    dsimp only [rseq]; linarith
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [rseq]; linarith

/-- **Naimark's operator-valued Herglotz representation theorem (general form)**:
if `V : ℂ → H →L[ℂ] H` is complex differentiable on `Metric.ball 0 1` and satisfies
`0 ≤ (ℜ (V z) : H →L[ℂ] H)` for all `z ∈ Metric.ball 0 1`, then there exist a complex Hilbert
space `K : Type u`, a bounded operator `B : H →L[ℂ] K` with `B† ∘L B = (ℜ (V 0) : H →L[ℂ] H)`,
and a unitary operator `U : K ≃ₗᵢ[ℂ] K` such that for all `z ∈ Metric.ball 0 1`,
`IsUnit (1 - z • (U : K →L[ℂ] K))` and
`V z = I • (ℑ (V 0)) + B† ∘L ((1 + z • U) ∘L Ring.inverse (1 - z • U)) ∘L B`. -/
theorem naimark_herglotz_general {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : ℂ → H →L[ℂ] H}
    (hV_diff : DifferentiableOn ℂ V (Metric.ball 0 1))
    (hV_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, (0 : H →L[ℂ] H) ≤ (ℜ (V z) : H →L[ℂ] H)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (B : H →L[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
      B.adjoint ∘L B = (ℜ (V 0) : H →L[ℂ] H) ∧
      (∀ n : ℕ, 1 ≤ n →
        (n.factorial : ℂ)⁻¹ • iteratedDeriv n V 0 =
          (2 : ℂ) • (B.adjoint ∘L (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L B)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        IsUnit ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap) ∧
        V z = Complex.I • (ℑ (V 0) : H →L[ℂ] H) +
          B.adjoint ∘L
            (((1 : K →L[ℂ] K) + z • U.toLinearIsometry.toContinuousLinearMap) ∘L
              Ring.inverse
                ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap)) ∘L B := by
  classical
  let F := ℤ →₀ H
  let ip : F → F → ℂ := fun f g ↦
    ∑ j ∈ f.support, ∑ k ∈ g.support, ⟪f j, herglotzKernel V (k - j) (g k)⟫_ℂ
  have hip_sum : ∀ (f g : F) (s t : Finset ℤ), f.support ⊆ s → g.support ⊆ t →
      ip f g = ∑ j ∈ s, ∑ k ∈ t, ⟪f j, herglotzKernel V (k - j) (g k)⟫_ℂ := fun f g s t hs ht ↦
    (Finset.sum_subset hs fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]).trans (Finset.sum_congr rfl fun j _ ↦
        Finset.sum_subset ht fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])
  let core : PreInnerProductSpace.Core ℂ F :=
    { inner := ip
      conj_inner_symm := fun f g ↦ by
        dsimp only [ip]; rw [map_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (map_sum _ _ _).trans
          (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [inner_conj_symm, ← adjoint_inner_right, adjoint_herglotzKernel, neg_sub]
      re_inner_nonneg := herglotzKernel_toeplitz_nonneg hV_diff hV_pos
      add_left := fun f₁ f₂ g ↦ by
        let s := f₁.support ∪ f₂.support
        rw [hip_sum (f₁ + f₂) g s g.support Finsupp.support_add Finset.Subset.rfl,
          hip_sum f₁ g s g.support Finset.subset_union_left Finset.Subset.rfl,
          hip_sum f₂ g s g.support Finset.subset_union_right Finset.Subset.rfl,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib.symm.trans
          (Finset.sum_congr rfl fun k _ ↦ by rw [add_apply, inner_add_left])).symm
      smul_left := fun f g c ↦ by
        rw [hip_sum (c • f) g f.support g.support Finsupp.support_smul Finset.Subset.rfl]
        dsimp only [ip]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, inner_smul_left] }
  let _ : SeminormedAddCommGroup F := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore core
  let K : Type u := UniformSpace.Completion F
  have hip_single : ∀ (j k : ℤ) (x y : H),
      ⟪Finsupp.single j x, Finsupp.single k y⟫_ℂ = ⟪x, herglotzKernel V (k - j) y⟫_ℂ :=
    fun j k x y ↦ by
      change ip (Finsupp.single j x) (Finsupp.single k y) = _
      rw [hip_sum _ _ {j} {k} Finsupp.support_single_subset Finsupp.support_single_subset,
        Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]
  have hB_bound : ∀ x : H,
      ‖((Finsupp.lsingle (0 : ℤ) : H →ₗ[ℂ] F) x : F)‖ ≤
        Real.sqrt ‖(ℜ (V 0) : H →L[ℂ] H)‖ * ‖x‖ := fun x ↦ by
    rw [Finsupp.lsingle_apply]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ F, hip_single, sub_zero,
        herglotzKernel_zero, mul_pow, Real.sq_sqrt (norm_nonneg _)]
      calc (⟪x, (ℜ (V 0) : H →L[ℂ] H) x⟫_ℂ).re
          ≤ ‖⟪x, (ℜ (V 0) : H →L[ℂ] H) x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖(ℜ (V 0) : H →L[ℂ] H) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖(ℜ (V 0) : H →L[ℂ] H)‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((ℜ (V 0) : H →L[ℂ] H).le_opNorm x) (norm_nonneg x)
        _ = ‖(ℜ (V 0) : H →L[ℂ] H)‖ * ‖x‖ ^ 2 := by ring)
  let B : H →L[ℂ] K := (UniformSpace.Completion.toComplL (S := ℂ) (α := F)).comp
    ((Finsupp.lsingle (0 : ℤ) : H →ₗ[ℂ] F).mkContinuous (Real.sqrt ‖(ℜ (V 0) : H →L[ℂ] H)‖)
      hB_bound)
  let shiftFwd : F →ₗ[ℂ] F := Finsupp.lmapDomain H ℂ (· + (1 : ℤ))
  let shiftBwd : F →ₗ[ℂ] F := Finsupp.lmapDomain H ℂ (· + (-1 : ℤ))
  have hshift_single : ∀ j x, shiftFwd (Finsupp.single j x) = Finsupp.single (j + 1) x :=
    fun _ _ ↦ Finsupp.mapDomain_single
  have hshift_norm : ∀ f : F, ‖shiftFwd f‖ = ‖f‖ := fun f ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ F, @InnerProductSpace.norm_sq_eq_re_inner ℂ F]
      congr 1; change ip (shiftFwd f) (shiftFwd f) = ip f f
      have hsupp : (shiftFwd f).support ⊆ f.support.image (· + (1 : ℤ)) :=
        Finsupp.mapDomain_support
      have hval : ∀ j, shiftFwd f (j + 1) = f j := fun j ↦
        Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ add_right_cancel h) f j
      rw [hip_sum _ _ _ _ hsupp hsupp, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      refine Finset.sum_congr rfl fun j _ ↦
        (Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)).trans
          (Finset.sum_congr rfl fun k _ ↦ by
            rw [hval j, hval k, show (k + 1) - (j + 1) = k - j by ring]))
  let shiftEquiv : F ≃ₗᵢ[ℂ] F :=
    { toLinearMap := shiftFwd
      invFun := shiftBwd
      left_inv := fun f ↦ by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          change shiftBwd (shiftFwd (f₁ + f₂)) = f₁ + f₂
          rw [map_add, map_add]
          simp only [LinearMap.toFun_eq_coe] at ih₁ ih₂
          rw [ih₁, ih₂]
        | single j x =>
          change Finsupp.mapDomain (· + (-1 : ℤ))
            (Finsupp.mapDomain (· + (1 : ℤ)) (Finsupp.single j x)) = Finsupp.single j x
          rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]; simp
      right_inv := fun f ↦ by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          change shiftFwd (shiftBwd (f₁ + f₂)) = f₁ + f₂
          rw [map_add, map_add]
          simp only [LinearMap.toFun_eq_coe] at ih₁ ih₂
          rw [ih₁, ih₂]
        | single j x =>
          change Finsupp.mapDomain (· + (1 : ℤ))
            (Finsupp.mapDomain (· + (-1 : ℤ)) (Finsupp.single j x)) = Finsupp.single j x
          rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]; simp
      norm_map' := hshift_norm }
  let U : K ≃ₗᵢ[ℂ] K := shiftEquiv.completion
  have hU_pow : ∀ (n : ℕ) (x : H),
      (U.toLinearIsometry.toContinuousLinearMap ^ n) (B x) =
        ((Finsupp.single (n : ℤ) x : F) : K) := by
    intro n x; induction n with
    | zero => simp [B, Finsupp.lsingle_apply]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, comp_apply]
      change U ((U.toLinearIsometry.toContinuousLinearMap ^ m) (B x)) = _
      rw [ih, LinearIsometryEquiv.completion_apply_coe]
      change ((shiftFwd (Finsupp.single (m : ℤ) x) : F) : K) = _
      rw [hshift_single]; congr 2
  have hB_adj : B.adjoint ∘L B = (ℜ (V 0) : H →L[ℂ] H) := by
    ext x; refine ext_inner_left ℂ fun y ↦ ?_
    rw [comp_apply, adjoint_inner_right]
    change ⟪((Finsupp.single (0 : ℤ) y : F) : K), ((Finsupp.single (0 : ℤ) x : F) : K)⟫_ℂ = _
    rw [UniformSpace.Completion.inner_coe, hip_single, sub_zero, herglotzKernel_zero]
  have hU_moment : ∀ (n : ℕ), 1 ≤ n →
      B.adjoint ∘L (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L B =
        (1 / 2 : ℂ) • herglotzCoeff V n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    ext x; refine ext_inner_left ℂ fun y ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right, hU_pow]
    change ⟪((Finsupp.single (0 : ℤ) y : F) : K),
        ((Finsupp.single ((m + 1 : ℕ) : ℤ) x : F) : K)⟫_ℂ = _
    rw [UniformSpace.Completion.inner_coe, hip_single, sub_zero, herglotzKernel_ofNat_succ]
  refine ⟨K, inferInstance, inferInstance, inferInstance, B, U, hB_adj, ?_, ?_⟩
  · intro n hn; rw [hU_moment n hn, smul_smul]; norm_num [herglotzCoeff]
  · intro z hz
    refine ⟨isUnit_one_sub_smul_of_norm_le_one (norm_unitary_clm_le_one U) hz, ?_⟩
    have hRHS_series : HasSum
        (fun n : ℕ ↦ if n = 0 then (ℜ (V 0) : H →L[ℂ] H) else z ^ n • herglotzCoeff V n)
        (B.adjoint ∘L (((1 : K →L[ℂ] K) + z • U.toLinearIsometry.toContinuousLinearMap) ∘L
          Ring.inverse ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap)) ∘L B) := by
      have hfun1 :
          (fun n : ℕ ↦ if n = 0 then (ℜ (V 0) : H →L[ℂ] H) else z ^ n • herglotzCoeff V n) =
          fun n : ℕ ↦ z ^ n • (if n = 0 then B.adjoint ∘L B else
            (2 : ℂ) • (B.adjoint ∘L (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L B)) :=
        funext fun n ↦ by
          rcases n with _ | m
          · simp [hB_adj]
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            rw [hU_moment (m + 1) (Nat.succ_le_succ (Nat.zero_le m)), smul_smul, smul_smul,
              mul_assoc]
            norm_num
      rw [hfun1]
      exact hasSum_comp_cayley_transform B U hz
    have hV_series : HasSum (fun n : ℕ ↦ z ^ n • herglotzCoeff V n) (V z) := by
      have hfun2 : (fun n : ℕ ↦ z ^ n • herglotzCoeff V n) =
          fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • z ^ n • iteratedDeriv n V 0 :=
        funext fun n ↦ by dsimp only [herglotzCoeff]; rw [smul_comm]
      rw [hfun2]
      simpa only [sub_zero] using Complex.hasSum_taylorSeries_on_ball hV_diff hz
    have hV_split : HasSum
        (fun n : ℕ ↦ if n = 0 then (ℜ (V 0) : H →L[ℂ] H) else z ^ n • herglotzCoeff V n)
        (V z - Complex.I • (ℑ (V 0) : H →L[ℂ] H)) := by
      have hfun3 :
          (fun n : ℕ ↦ if n = 0 then (ℜ (V 0) : H →L[ℂ] H) else z ^ n • herglotzCoeff V n) =
          fun n : ℕ ↦ z ^ n • herglotzCoeff V n -
            if n = 0 then Complex.I • (ℑ (V 0) : H →L[ℂ] H) else 0 :=
        funext fun n ↦ by
          rcases n with _ | m
          · simp only [pow_zero, one_smul, ↓reduceIte, herglotzCoeff, Nat.factorial_zero,
              Nat.cast_one, inv_one, iteratedDeriv_zero]
            rw [← realPart_add_I_smul_imaginaryPart (V 0)]; simp [sub_eq_add_neg]
          · simp
      rw [hfun3]
      exact hV_series.sub (hasSum_ite_eq 0 (Complex.I • (ℑ (V 0) : H →L[ℂ] H)))
    exact eq_add_of_sub_eq' (hV_split.unique hRHS_series)

/-- **Naimark's operator-valued Herglotz representation theorem (normalized form `V 0 = 1`)**:
if `V : ℂ → H →L[ℂ] H` is complex differentiable on `Metric.ball 0 1`, satisfies
`0 ≤ (ℜ (V z) : H →L[ℂ] H)` for all `z ∈ Metric.ball 0 1`, and `V 0 = 1`, then there exist a
complex Hilbert space `K : Type u`, a linear isometry `I : H →ₗᵢ[ℂ] K`, and a unitary operator
`U : K ≃ₗᵢ[ℂ] K` such that `IsUnit (1 - z • U.toLinearIsometry.toContinuousLinearMap)` and
`V z = I† ∘L ((1 + z • U) ∘L Ring.inverse (1 - z • U)) ∘L I` for all `z ∈ Metric.ball 0 1`,
as well as `(n ! : ℂ)⁻¹ • iteratedDeriv n V 0 = 2 • (I† ∘L U^n ∘L I)` for all `n ≥ 1`. -/
theorem naimark_herglotz_unitary_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : ℂ → H →L[ℂ] H}
    (hV_diff : DifferentiableOn ℂ V (Metric.ball 0 1))
    (hV_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, (0 : H →L[ℂ] H) ≤ (ℜ (V z) : H →L[ℂ] H))
    (hV0 : V 0 = 1) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
      (∀ n : ℕ, 1 ≤ n →
        (n.factorial : ℂ)⁻¹ • iteratedDeriv n V 0 =
          (2 : ℂ) • (I.toContinuousLinearMap.adjoint ∘L
            (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        IsUnit ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap) ∧
        V z = I.toContinuousLinearMap.adjoint ∘L
          (((1 : K →L[ℂ] K) + z • U.toLinearIsometry.toContinuousLinearMap) ∘L
            Ring.inverse ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap)) ∘L
          I.toContinuousLinearMap := by
  obtain ⟨K, _, _, _, B, U, hBadj, hderiv, hrepr⟩ := naimark_herglotz_general hV_diff hV_pos
  have hBiso : ∀ x : H, ‖B x‖ = ‖x‖ := fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        ← adjoint_inner_right B x (B x), ← comp_apply, hBadj, hV0]
      simp)
  let I : H →ₗᵢ[ℂ] K := ⟨B.toLinearMap, hBiso⟩
  have hIB : I.toContinuousLinearMap = B := rfl
  refine ⟨K, inferInstance, inferInstance, inferInstance, I, U, ?_, ?_⟩
  · simpa only [hIB] using hderiv
  · intro z hz
    obtain ⟨hunit, hvz⟩ := hrepr z hz
    refine ⟨hunit, ?_⟩
    have him1 : (ℑ (1 : H →L[ℂ] H) : H →L[ℂ] H) = 0 := by
      ext x; simp [imaginaryPart_apply_coe, star_one]
    rw [hvz, hV0, him1, smul_zero, zero_add, hIB]

private lemma eq_of_hasSum_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℕ → E} {f : ℂ → E}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • a n) (f z))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • b n) (f z)) (n : ℕ) :
    a n = b n := by
  let d : ℕ → E := fun m ↦ a m - b m
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ z ^ m • d m) 0 := fun z hz ↦ by
    simpa only [d, smul_sub, sub_self] using (ha z hz).sub (hb z hz)
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have htend : Tendsto (fun m : ℕ ↦ ‖(1 / 2 : ℂ) ^ m • d m‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hd (1 / 2 : ℂ) hhalf).summable.tendsto_atTop_zero.norm
  obtain ⟨M, hM⟩ := htend.bddAbove_range
  have hM0 : 0 ≤ M := (norm_nonneg ((1 / 2 : ℂ) ^ 0 • d 0)).trans (hM ⟨0, rfl⟩)
  have hbound : ∀ m, ‖d m‖ ≤ M * (2 : ℝ) ^ m := fun m ↦ by
    have hm : ‖(1 / 2 : ℂ) ^ m • d m‖ ≤ M := hM ⟨m, rfl⟩
    rw [norm_smul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_div, inv_pow] at hm
    calc ‖d m‖ = (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * ‖d m‖) := by
          field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)]
      _ ≤ M * (2 : ℝ) ^ m := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm (by positivity)
  suffices hzero : ∀ m, d m = 0 from sub_eq_zero.mp (hzero n)
  intro m; induction m using Nat.strong_induction_on with
  | ind k ih =>
    have hnorm_le : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ‖d k‖ ≤ (M * (2 : ℝ) ^ k * 4) * r := by
      intro r hr0 hr4
      have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith
      have hr_sum := hd (r : ℂ) hr_mem
      rw [← hasSum_nat_add_iff' k] at hr_sum
      have hprefix : ∑ i ∈ Finset.range k, (r : ℂ) ^ i • d i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), smul_zero]
      rw [hprefix, sub_zero] at hr_sum
      have hdiv : HasSum (fun j : ℕ ↦ (r : ℂ) ^ j • d (j + k)) 0 := by
        have hmul := hr_sum.const_smul ((r : ℂ)⁻¹ ^ k)
        rw [smul_zero] at hmul
        have hfun : (fun j : ℕ ↦ (r : ℂ) ^ j • d (j + k)) =
            fun n : ℕ ↦ (r : ℂ)⁻¹ ^ k • ((r : ℂ) ^ (n + k) • d (n + k)) :=
          funext fun j ↦ by
            rw [smul_smul, pow_add, mul_comm ((r : ℂ) ^ j) ((r : ℂ) ^ k), ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_pow, one_mul]
        rw [hfun]
        exact hmul
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, one_smul, zero_sub] at hdiv
      have htail_norm : ∀ j : ℕ,
          ‖(r : ℂ) ^ (j + 1) • d (j + 1 + k)‖ ≤ (M * (2 : ℝ) ^ k) * (2 * r) ^ (j + 1) := fun j ↦ by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc r ^ (j + 1) * ‖d (j + 1 + k)‖
            ≤ r ^ (j + 1) * (M * (2 : ℝ) ^ (j + 1 + k)) :=
              mul_le_mul_of_nonneg_left (hbound (j + 1 + k)) (by positivity)
          _ = (M * (2 : ℝ) ^ k) * (2 * r) ^ (j + 1) := by rw [pow_add, mul_pow]; ring
      have hgeom : Summable (fun j : ℕ ↦ (M * (2 : ℝ) ^ k) * (2 * r) ^ (j + 1)) := by
        have hg : Summable (fun j : ℕ ↦ (M * (2 : ℝ) ^ k) * ((2 * r) * (2 * r) ^ j)) :=
          ((summable_geometric_of_lt_one (r := 2 * r) (by positivity) (by linarith)).mul_left
            (2 * r)).mul_left (M * (2 : ℝ) ^ k)
        simpa only [pow_succ', mul_comm ((2 * r) ^ _)] using hg
      have hs_tail : Summable (fun j : ℕ ↦ ‖(r : ℂ) ^ (j + 1) • d (j + 1 + k)‖) :=
        hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_norm
      have heq_neg : d k = - ∑' j : ℕ, (r : ℂ) ^ (j + 1) • d (j + 1 + k) := by
        rw [hdiv.tsum_eq, zero_add, neg_neg]
      calc ‖d k‖ = ‖∑' j : ℕ, (r : ℂ) ^ (j + 1) • d (j + 1 + k)‖ := by rw [heq_neg, norm_neg]
        _ ≤ ∑' j : ℕ, ‖(r : ℂ) ^ (j + 1) • d (j + 1 + k)‖ := norm_tsum_le_tsum_norm hs_tail
        _ ≤ ∑' j : ℕ, (M * (2 : ℝ) ^ k) * (2 * r) ^ (j + 1) :=
            hs_tail.tsum_le_tsum htail_norm hgeom
        _ = (M * (2 : ℝ) ^ k) * ((2 * r) * ∑' j : ℕ, (2 * r) ^ j) := by
            simp_rw [pow_succ', ← mul_assoc]; rw [tsum_mul_left]
        _ = (M * (2 : ℝ) ^ k) * ((2 * r) * (1 - 2 * r)⁻¹) := by
            rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
        _ ≤ (M * (2 : ℝ) ^ k) * ((2 * r) * 2) := by
            gcongr; exact inv_le_of_inv_le₀ (by positivity) (by linarith)
        _ = (M * (2 : ℝ) ^ k * 4) * r := by ring
    have htend0 : Tendsto (fun m : ℕ ↦ (M * (2 : ℝ) ^ k * 4) * (1 / ((m : ℝ) + 4)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    have hle0 : ‖d k‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend0
      (Eventually.of_forall fun m : ℕ ↦ by
        have hm4 : (4 : ℝ) ≤ (m : ℝ) + 4 := le_add_of_nonneg_left (Nat.cast_nonneg m)
        exact hnorm_le (1 / ((m : ℝ) + 4)) (div_pos zero_lt_one (by linarith))
          (one_div_le_one_div_of_le (by norm_num) hm4))
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- **Taylor coefficient recovery from a Herglotz representation**: if `V` is complex
differentiable on `Metric.ball 0 1` and admits a unitary representation
`V z = I† ∘L ((1 + z • U) ∘L Ring.inverse (1 - z • U)) ∘L I` on `Metric.ball 0 1`, then
`(n ! : ℂ)⁻¹ • iteratedDeriv n V 0 = (2 : ℂ) • (I† ∘L U ^ n ∘L I)` for all `n ≥ 1`. -/
theorem eq_two_smul_compression_of_herglotz_representation {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : ℂ → H →L[ℂ] H} (hV_diff : DifferentiableOn ℂ V (Metric.ball 0 1))
    {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K}
    (hrepr : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      V z = I.toContinuousLinearMap.adjoint ∘L
        (((1 : K →L[ℂ] K) + z • U.toLinearIsometry.toContinuousLinearMap) ∘L
          Ring.inverse ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap)) ∘L
        I.toContinuousLinearMap)
    {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n V 0 =
      (2 : ℂ) • (I.toContinuousLinearMap.adjoint ∘L
        (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap) := by
  have ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ z ^ m • herglotzCoeff V m) (V z) :=
    fun z hz ↦ by
      have hfun : (fun m : ℕ ↦ z ^ m • herglotzCoeff V m) =
          fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • z ^ m • iteratedDeriv m V 0 :=
        funext fun m ↦ by dsimp only [herglotzCoeff]; rw [smul_comm]
      rw [hfun]
      simpa only [sub_zero] using Complex.hasSum_taylorSeries_on_ball hV_diff hz
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ z ^ m • (if m = 0 then (1 : H →L[ℂ] H) else
        (2 : ℂ) • (I.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ m) ∘L I.toContinuousLinearMap))) (V z) := by
    intro z hz
    have hI_adj : I.toContinuousLinearMap.adjoint ∘L I.toContinuousLinearMap = 1 :=
      (isometry_iff_adjoint_comp_self I.toContinuousLinearMap).mp I.isometry
    simpa only [← hrepr z hz, hI_adj] using
      hasSum_comp_cayley_transform I.toContinuousLinearMap U hz
  have hne : n ≠ 0 := Nat.ne_zero_of_lt hn
  simpa only [herglotzCoeff, hne, ↓reduceIte] using eq_of_hasSum_pow_smul ha hb n

/-- **Sharpness witness for Naimark's theorem**: on `H = ℂ`, the constant function
`V z = (2 : ℂ) • 1` is complex differentiable on `Metric.ball 0 1` with
`0 ≤ (ℜ (V z) : ℂ →L[ℂ] ℂ)` everywhere on `Metric.ball 0 1`. -/
theorem differentiableOn_and_nonneg_realPart_two_mul_one :
    DifferentiableOn ℂ (fun _ : ℂ ↦ (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (0 : ℂ →L[ℂ] ℂ) ≤ (ℜ ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) : ℂ →L[ℂ] ℂ) := by
  refine ⟨differentiableOn_const _, fun _ _ ↦ nonneg_realPart_iff_re_inner_nonneg.mpr fun x ↦ ?_⟩
  rw [smul_apply, one_def, id_apply, inner_smul_right, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero]
  simpa only [RCLike.re_to_complex] using
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inner_self_nonneg (𝕜 := ℂ) (x := x))

/-- **Sharpness counterexample for Naimark's theorem without `V 0 = 1`**: on `H = ℂ`, the analytic
positive-real-part operator function `V z = (2 : ℂ) • 1` admits **no** representation
`V z = I† ∘L ((1 + z • U) ∘L Ring.inverse (1 - z • U)) ∘L I` with an isometry `I : ℂ →ₗᵢ[ℂ] K`
and unitary `U : K ≃ₗᵢ[ℂ] K`. -/
theorem not_exists_isometry_herglotz_two_mul_one :
    ¬ ∃ (K : Type v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (I : ℂ →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        IsUnit ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap) ∧
        (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) =
          I.toContinuousLinearMap.adjoint ∘L
            (((1 : K →L[ℂ] K) + z • U.toLinearIsometry.toContinuousLinearMap) ∘L
              Ring.inverse ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap)) ∘L
            I.toContinuousLinearMap := by
  rintro ⟨K, _, _, _, I, U, hrepr⟩
  obtain ⟨_, h0⟩ := hrepr 0 (Metric.mem_ball_self zero_lt_one)
  have hI_adj : I.toContinuousLinearMap.adjoint ∘L I.toContinuousLinearMap = 1 :=
    (isometry_iff_adjoint_comp_self I.toContinuousLinearMap).mp I.isometry
  rw [zero_smul, add_zero, sub_zero, Ring.inverse_one,
    show (1 : K →L[ℂ] K) ∘L (1 : K →L[ℂ] K) = 1 by ext; simp,
    show (1 : K →L[ℂ] K) ∘L I.toContinuousLinearMap = I.toContinuousLinearMap by ext; simp,
    hI_adj] at h0
  have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ f (1 : ℂ)) h0
  simp only [smul_apply, one_def, id_apply, smul_eq_mul, mul_one] at h1
  norm_num at h1

end NaimarkHerglotz

/-! ### Section 3: Sz.-Nagy Unitary Dilation Theorem -/

section SzNagy

private lemma differentiableOn_cayley_transform {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ((1 : H →L[ℂ] H) + z • T) ∘L Ring.inverse ((1 : H →L[ℂ] H) - z • T))
      (Metric.ball 0 1) := by
  let g : ℂ →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) T
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : H →L[ℂ] H) 1) :=
    fun z hz ↦ (mem_ball_zero_iff).mpr (norm_smul_lt_one hT hz)
  have hinv_analytic : AnalyticOnNhd ℂ
      (fun x : H →L[ℂ] H ↦ Ring.inverse ((1 : H →L[ℂ] H) - x)) (Metric.ball (0 : H →L[ℂ] H) 1) :=
    fun x hx ↦ (hasFPowerSeriesOnBall_inverse_one_sub ℂ (H →L[ℂ] H)).analyticAt_of_mem
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
          exact mem_ball_zero_iff.mp hx)
  have hinv_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ Ring.inverse ((1 : H →L[ℂ] H) - z • T)) (Metric.ball 0 1) :=
    hinv_analytic.differentiableOn.comp g.differentiable.differentiableOn hg_maps
  have hlin_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 : H →L[ℂ] H) + z • T) (Metric.ball 0 1) :=
    ((differentiable_const (1 : H →L[ℂ] H)).add (differentiable_id.smul_const T)).differentiableOn
  exact fun z hz ↦ (hlin_diff z hz).mul (hinv_diff z hz)

private lemma nonneg_realPart_cayley_transform {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (0 : H →L[ℂ] H) ≤
      (ℜ (((1 : H →L[ℂ] H) + z • T) ∘L Ring.inverse ((1 : H →L[ℂ] H) - z • T)) : H →L[ℂ] H) := by
  rw [nonneg_realPart_iff_re_inner_nonneg]; intro x
  obtain ⟨u, hu⟩ := isUnit_one_sub_smul_of_norm_le_one hT hz
  set y : H := Ring.inverse ((1 : H →L[ℂ] H) - z • T) x
  have hmul : ((1 : H →L[ℂ] H) - z • T) ∘L Ring.inverse ((1 : H →L[ℂ] H) - z • T) = 1 := by
    rw [← ContinuousLinearMap.mul_def, ← hu, Ring.inverse_unit]; exact u.mul_inv
  have hx : x = y - z • T y := by
    simpa only [comp_apply, sub_apply, one_def, id_apply, smul_apply, y] using
      (congrArg (fun f : H →L[ℂ] H ↦ f x) hmul).symm
  have hVx : (((1 : H →L[ℂ] H) + z • T) ∘L Ring.inverse ((1 : H →L[ℂ] H) - z • T)) x =
      y + z • T y := by
    simp only [comp_apply, add_apply, one_def, id_apply, smul_apply, y]
  nth_rw 1 [hx]
  rw [hVx]
  simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right]
  have him : (z * ⟪y, T y⟫_ℂ - conj z * ⟪T y, y⟫_ℂ).re = 0 := by
    have hconj : conj z * ⟪T y, y⟫_ℂ = conj (z * ⟪y, T y⟫_ℂ) := by
      rw [map_mul, inner_conj_symm (T y) y]
    rw [hconj, Complex.sub_re, Complex.conj_re, sub_self]
  have hre_sq : (⟪y, y⟫_ℂ - z * (conj z * ⟪T y, T y⟫_ℂ)).re = ‖y‖ ^ 2 - ‖z‖ ^ 2 * ‖T y‖ ^ 2 := by
    rw [Complex.sub_re, show z * (conj z * ⟪T y, T y⟫_ℂ) = (z * conj z) * ⟪T y, T y⟫_ℂ by ring,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hring : ⟪y, y⟫_ℂ - conj z * ⟪T y, y⟫_ℂ + z * (⟪y, T y⟫_ℂ - conj z * ⟪T y, T y⟫_ℂ) =
      (⟪y, y⟫_ℂ - z * (conj z * ⟪T y, T y⟫_ℂ)) + (z * ⟪y, T y⟫_ℂ - conj z * ⟪T y, y⟫_ℂ) := by ring
  rw [hring, Complex.add_re, him, add_zero, hre_sq]
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by have hlt := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hTy : ‖T y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 := T.le_of_opNorm_le hT y; nlinarith [norm_nonneg (T y), norm_nonneg y]
  nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖y‖]

/-- **Sz.-Nagy's unitary dilation theorem**: every contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`) on a
complex Hilbert space `H : Type u` admits a complex Hilbert space `K : Type u`, a linear isometry
`I : H →ₗᵢ[ℂ] K`, and a unitary operator `U : K ≃ₗᵢ[ℂ] K` such that:
1. `I† ∘L U ^ n ∘L I = T ^ n` for all `n : ℕ`;
2. `I† ∘L Polynomial.aeval U p ∘L I = Polynomial.aeval T p` for all `p : Polynomial ℂ`;
3. for every `z ∈ Metric.ball (0 : ℂ) 1`, `1 - z • T` and `1 - z • U` are units and
   `I† ∘L Ring.inverse (1 - z • U) ∘L I = Ring.inverse (1 - z • T)`. -/
theorem szNagy_unitary_dilation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
      (∀ n : ℕ, I.toContinuousLinearMap.adjoint ∘L
        (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap = T ^ n) ∧
      (∀ p : Polynomial ℂ, I.toContinuousLinearMap.adjoint ∘L
        Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap p ∘L I.toContinuousLinearMap =
        Polynomial.aeval T p) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        IsUnit ((1 : H →L[ℂ] H) - z • T) ∧
        IsUnit ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap) ∧
        I.toContinuousLinearMap.adjoint ∘L
          Ring.inverse ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap) ∘L
          I.toContinuousLinearMap = Ring.inverse ((1 : H →L[ℂ] H) - z • T) := by
  let V : ℂ → H →L[ℂ] H := fun z ↦
    ((1 : H →L[ℂ] H) + z • T) ∘L Ring.inverse ((1 : H →L[ℂ] H) - z • T)
  obtain ⟨K, _, _, _, I, U, _, hrepr⟩ := naimark_herglotz_unitary_dilation
    (differentiableOn_cayley_transform hT) (fun z hz ↦ nonneg_realPart_cayley_transform hT hz)
    (by simp only [zero_smul, add_zero, sub_zero, Ring.inverse_one]
        rw [one_def, id_comp, ← one_def])
  have hI_adj : I.toContinuousLinearMap.adjoint ∘L I.toContinuousLinearMap = 1 :=
    (isometry_iff_adjoint_comp_self I.toContinuousLinearMap).mp I.isometry
  have hpow : ∀ n : ℕ, I.toContinuousLinearMap.adjoint ∘L
      (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap = T ^ n := by
    have ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n •
        (if n = 0 then (1 : H →L[ℂ] H) else (2 : ℂ) • (T ^ n))) (V z) := fun z hz ↦ by
      have hfun : (fun n : ℕ ↦ z ^ n • (if n = 0 then (1 : H →L[ℂ] H) else (2 : ℂ) • (T ^ n))) =
          fun n : ℕ ↦ if n = 0 then (1 : H →L[ℂ] H) else (2 : ℂ) • z ^ n • (T ^ n) :=
        funext fun n ↦ by rcases n with _ | m <;> simp [smul_comm (2 : ℂ)]
      rw [hfun]
      exact hasSum_cayley_transform hT hz
    have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n •
        (if n = 0 then (1 : H →L[ℂ] H) else (2 : ℂ) •
          (I.toContinuousLinearMap.adjoint ∘L
            (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap))) (V z) :=
      fun z hz ↦ by
        simpa only [← (hrepr z hz).2, hI_adj] using
          hasSum_comp_cayley_transform I.toContinuousLinearMap U hz
    intro n; rcases n with _ | m
    · rw [pow_zero]; exact hI_adj
    · have heq := eq_of_hasSum_pow_smul ha hb (m + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at heq
      have h2 := congrArg ((2 : ℂ)⁻¹ • ·) heq
      simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] using h2.symm
  refine ⟨K, inferInstance, inferInstance, inferInstance, I, U, hpow, ?_, ?_⟩
  · intro p; induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [map_add, comp_add, add_comp, ihp, ihq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      rw [hpow n]
  · intro z hz
    refine ⟨isUnit_one_sub_smul_of_norm_le_one hT hz, (hrepr z hz).1, ?_⟩
    let Φ : (K →L[ℂ] K) →L[ℂ] (H →L[ℂ] H) :=
      (ContinuousLinearMap.compL ℂ H K H I.toContinuousLinearMap.adjoint).comp
        ((ContinuousLinearMap.compL ℂ H K K).flip I.toContinuousLinearMap)
    have hs1 := hasSum_inverse_one_sub_smul hT hz
    have hs2 := Φ.hasSum (hasSum_inverse_one_sub_smul (norm_unitary_clm_le_one U) hz)
    dsimp only [Φ, compL_apply, flip_apply] at hs2
    have hs2' : HasSum (fun n : ℕ ↦ z ^ n • (T ^ n))
        (I.toContinuousLinearMap.adjoint ∘L
          Ring.inverse ((1 : K →L[ℂ] K) - z • U.toLinearIsometry.toContinuousLinearMap) ∘L
          I.toContinuousLinearMap) := by
      have hfun : (fun n : ℕ ↦ z ^ n • (T ^ n)) =
          fun n : ℕ ↦ I.toContinuousLinearMap.adjoint ∘L
            (z ^ n • (U.toLinearIsometry.toContinuousLinearMap ^ n)) ∘L
            I.toContinuousLinearMap :=
        funext fun n ↦ by
          rw [smul_comp, comp_smul, hpow n]
      rw [hfun]
      exact hs2
    exact hs2'.unique hs1

end SzNagy

/-! ### Section 4: Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `IsPowerDilation` on `EuclideanSpace ℂ (Fin 2)`: the `2 × 2` Jordan
shift operator `[[0, 1], [0, 0]]` is a power dilation of `0` on `span ℂ {e₁}`. -/
theorem exists_isPowerDilation_jordanShift_witness :
    ∃ (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (M : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (_ : CompleteSpace M),
      Nontrivial M ∧ IsPowerDilation X M 0 := by
  let X := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let H₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ ({e₀} : Set _)
  let M : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ ({e₁} : Set _)
  let H₃ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ⊥
  have : CompleteSpace H₁ := (Submodule.isComplete_of_finiteDimensional H₁).completeSpace_coe
  have : CompleteSpace M := (Submodule.isComplete_of_finiteDimensional M).completeSpace_coe
  have : CompleteSpace H₃ := (Submodule.isComplete_of_finiteDimensional H₃).completeSpace_coe
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)
  have h12 : H₁.IsOrtho M := Submodule.isOrtho_iff_le.mpr fun x hx y hy ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [inner_smul_left, inner_smul_right, he10]
  have htop : H₁ ⊔ M ⊔ H₃ = ⊤ := by
    rw [sup_bot_eq, eq_top_iff]; intro x _
    have hx : x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hx]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hXe0 : X e₀ = 0 := by
    ext i; fin_cases i <;>
      simp [X, e₀, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        jordanShiftMatrixFinTwo_apply]
  have hXe1 : X e₁ = e₀ := by
    ext i; fin_cases i <;>
      simp [X, e₀, e₁, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        jordanShiftMatrixFinTwo_apply]
  have hX1 : ∀ x ∈ H₁, X x ∈ H₁ := fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hXe0, smul_zero]; exact Submodule.zero_mem _
  have hX12 : ∀ x ∈ H₁ ⊔ M, X x ∈ H₁ ⊔ M := fun _ _ ↦ by
    rw [show H₁ ⊔ M = ⊤ by simpa [H₃] using htop]; trivial
  have hcomp : X.compression M.subtypeL = 0 := by
    ext ⟨y, hy⟩ : 1; refine ext_inner_left ℂ fun ⟨w, hw⟩ ↦ ?_
    rw [inner_compression_apply, zero_apply, inner_zero_right]
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change ⟪b • e₁, X (a • e₁)⟫_ℂ = 0
    rw [map_smul, inner_smul_left, inner_smul_right, hXe1, he10, mul_zero, mul_zero]
  have hMnt : Nontrivial M :=
    ⟨⟨⟨e₁, Submodule.subset_span (Set.mem_singleton _)⟩, 0, fun h ↦ by
      have := congrArg (fun u : M ↦ (u : EuclideanSpace ℂ (Fin 2)).ofLp 1) h; simp [e₁] at this⟩⟩
  have hfwd := isPowerDilation_of_invariant_three X H₁ M H₃ h12
    (Submodule.isOrtho_iff_le.mpr fun _ _ y hy ↦ by
      rw [(Submodule.mem_bot ℂ).mp hy, inner_zero_left])
    (Submodule.isOrtho_iff_le.mpr fun _ _ y hy ↦ by
      rw [(Submodule.mem_bot ℂ).mp hy, inner_zero_left])
    htop hX1 hX12
  rw [hcomp] at hfwd
  exact ⟨X, M, inferInstance, hMnt, hfwd.2⟩

/-- Negative witness for `IsPowerDilation` on `EuclideanSpace ℂ (Fin 2)`: for the coordinate swap
`X`, its compression to `span ℂ {e₀}` is `0`, yet `(X ^ 2).compression = 1 ≠ 0`, so `X` is not a
power dilation of `0`. -/
theorem exists_not_isPowerDilation_swap_witness :
    ∃ (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (M : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (_ : CompleteSpace M),
      Nontrivial M ∧ X.compression M.subtypeL = 0 ∧ ¬ IsPowerDilation X M 0 := by
  let swapMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let X := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) swapMat
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let M : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ ({e₀} : Set _)
  have : CompleteSpace M := (Submodule.isComplete_of_finiteDimensional M).completeSpace_coe
  have hMnt : Nontrivial M :=
    ⟨⟨⟨e₀, Submodule.subset_span (Set.mem_singleton _)⟩, 0, fun h ↦ by
      have := congrArg (fun u : M ↦ (u : EuclideanSpace ℂ (Fin 2)).ofLp 0) h; simp [e₀] at this⟩⟩
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0, RCLike.ofReal_one, one_pow]
  have hXe0 : X e₀ = e₁ := by
    ext i; fin_cases i <;>
      simp [X, swapMat, e₀, e₁, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hXe1 : X e₁ = e₀ := by
    ext i; fin_cases i <;>
      simp [X, swapMat, e₀, e₁, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hcomp : X.compression M.subtypeL = 0 := by
    ext ⟨y, hy⟩ : 1; refine ext_inner_left ℂ fun ⟨w, hw⟩ ↦ ?_
    rw [inner_compression_apply, zero_apply, inner_zero_right]
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change ⟪b • e₀, X (a • e₀)⟫_ℂ = 0
    rw [map_smul, inner_smul_left, inner_smul_right, hXe0, he01, mul_zero, mul_zero]
  refine ⟨X, M, inferInstance, hMnt, hcomp, fun hDil ↦ ?_⟩
  have h2 := hDil 2 (by decide)
  have hX2 : (X ^ 2) e₀ = e₀ := by rw [pow_two, mul_apply_eq_comp, hXe0, hXe1]
  have heq := congrArg
    (fun f : M →L[ℂ] M ↦ ⟪(⟨e₀, Submodule.subset_span (Set.mem_singleton _)⟩ : M),
      f ⟨e₀, Submodule.subset_span (Set.mem_singleton _)⟩⟫_ℂ) h2
  rw [inner_compression_apply, Submodule.subtypeL_apply, hX2, he00] at heq
  simp only [zero_pow (by decide : 2 ≠ 0), zero_apply, inner_zero_right] at heq
  exact one_ne_zero heq

/-- Positive witness for `szNagy_unitary_dilation` on `EuclideanSpace ℂ (Fin 2)`: the strict
contraction `(1 / 2 : ℂ) • 1` admits a unitary power dilation. -/
theorem exists_szNagy_unitary_dilation_witness :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖T‖ ≤ 1 ∧
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (I : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
        ∀ n : ℕ, I.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap = T ^ n := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • 1
  have hT : ‖T‖ ≤ 1 := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left norm_id_le (by positivity)).trans (by norm_num)
  obtain ⟨K, i1, i2, i3, I, U, hpow, _⟩ := szNagy_unitary_dilation hT
  exact ⟨T, hT, K, i1, i2, i3, I, U, hpow⟩

/-- Negative witness for `szNagy_unitary_dilation` on `EuclideanSpace ℂ (Fin 2)`: the operator
`(2 : ℂ) • 1` has norm `2 > 1` and admits no unitary dilation on any Hilbert space. -/
theorem exists_not_szNagy_unitary_dilation_witness :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      1 < ‖T‖ ∧
      ¬ ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (I : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
        ∀ n : ℕ, I.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap = T ^ n := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • 1
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have he0_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have hT_gt : 1 < ‖T‖ := by
    have h2 : ‖T e₀‖ = 2 := by simp [T, norm_smul, he0_norm]
    have hle := T.le_opNorm e₀
    rw [h2, he0_norm, mul_one] at hle; linarith
  refine ⟨T, hT_gt, ?_⟩
  rintro ⟨K, _, _, _, I, U, hpow⟩
  have h1 := hpow 1; simp only [pow_one] at h1
  have hle : ‖T e₀‖ ≤ 1 := by
    rw [← h1, comp_apply, comp_apply]
    have hI : ‖I.toContinuousLinearMap‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖I x‖ ≤ 1 * ‖x‖; rw [one_mul, I.norm_map]
    have hIadj : ‖I.toContinuousLinearMap.adjoint‖ ≤ 1 := by
      simpa only [ContinuousLinearMap.adjoint.norm_map] using hI
    calc ‖I.toContinuousLinearMap.adjoint (U (I e₀))‖
        ≤ ‖I.toContinuousLinearMap.adjoint‖ * ‖U (I e₀)‖ :=
          I.toContinuousLinearMap.adjoint.le_opNorm _
      _ ≤ 1 * ‖U (I e₀)‖ := mul_le_mul_of_nonneg_right hIadj (norm_nonneg _)
      _ = ‖e₀‖ := by rw [one_mul, U.norm_map, I.norm_map]
      _ = 1 := he0_norm
  have h2 : ‖T e₀‖ = 2 := by simp [T, norm_smul, he0_norm]
  linarith

end Witnesses

end OperatorDilation
