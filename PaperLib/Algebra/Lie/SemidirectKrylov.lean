module

public import PaperLib.Algebra.Lie.SpecialLinearSemidirect

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Schur–Krylov Reduction for $\mathfrak{sl}_n(K) \ltimes (K^n)^k$

This module establishes the general Schur–Krylov reduction for the coadjoint kernel
`SlRaisKer K W X` of `SpecialLinearSemidirect (Fin n) (Fin k) K`:

1. **Conjugation invariance** (`slRaisKerConjEquiv`): `SlRaisKer K W X ≃ₗ[K]
   SlRaisKer K (W * P⁻¹) (P * X * P⁻¹)` for every invertible `P`.
2. **Generalized Schur block-step equivalence** (`slRaisKerBlockStepEquivGen`): for any block
   matrix `fromBlocks X₁₁ W' X₂₁ X'` on `Fin k ⊕ Fin m`,
   `SlRaisKer K (blockProj K k m) (fromBlocks X₁₁ W' X₂₁ X') ≃ₗ[K] SlRaisKer K W' X'`.
3. **Krylov observability matrix** (`krylovMat`) and its conjugation and block-step kernel
   equivalences (`kerKrylovMatConjEquiv`, `kerKrylovMatBlockStepEquiv`).
4. **Uniform coadjoint kernel dimension formulas** under Krylov full-rank hypotheses in all three
   Vorushilov regimes:
   - Regime 1 (`1 ≤ n ≤ k`, `ker W.mulVecLin = ⊥`):
     `finrank K (SlRaisKer K W X) = k * n - n ^ 2 + 1`;
   - Regime 2 (`n = k * d + 1`, `finrank K (ker (krylovMat d W X).mulVecLin) ≤ 1`):
     `finrank K (SlRaisKer K W X) = k`;
   - Regime 3 (`n = k * d + (k - 1)`, `2 ≤ k`, `ker (krylovMat (d + 1) W X).mulVecLin = ⊥`):
     `finrank K (SlRaisKer K W X) = k`.

## Source correspondence

Companion exposition
:
* `slRaisKerConjEquiv`, `slRaisKerBlockStepEquivGen`.
*: `krylovMat`,
  `kerKrylovMatConjEquiv`, `kerKrylovMatBlockStepEquiv`.
* `finrank_slRaisKer_of_ker_mulVecLin_eq_bot`,
  `finrank_slRaisKer_of_finrank_ker_krylovMat_le_one`,
  `finrank_slRaisKer_of_ker_krylovMat_eq_bot`.
-/

public section

namespace PaperLib.SemidirectKronecker

open LieAlgebra LieAlgebra.SpecialLinearSemidirect
open scoped Matrix

/-! ### 1. Conjugation Invariance and Generalized Schur Block-Step Equivalence -/

section ConjugationAndBlockStep

/-- Conjugating `(W, X)` by an invertible matrix `P` preserves `SlRaisKer` via
`(V, A) ↦ (P * V, P * A * P⁻¹)`. -/
noncomputable def slRaisKerConjEquiv {K : Type*} [Field K] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (W : Matrix κ ι K) (X : Matrix ι ι K)
    (P : Matrix ι ι K) (hP : IsUnit P.det) :
    SlRaisKer K W X ≃ₗ[K] SlRaisKer K (W * P⁻¹) (P * X * P⁻¹) where
  toFun p := ⟨(P * p.val.1, P * p.val.2 * P⁻¹), by
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    rw [mem_slRaisKer_iff]
    rcases mem_slRaisKer_iff.mp p.property with ⟨htr, hW, hX⟩
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc (P * p.val.2 * P⁻¹).trace = (P⁻¹ * (P * p.val.2)).trace := Matrix.trace_mul_comm _ _
        _ = (P⁻¹ * P * p.val.2).trace := by rw [← Matrix.mul_assoc]
        _ = p.val.2.trace := by rw [hPinvP, Matrix.one_mul]
        _ = 0 := htr
    · calc W * P⁻¹ * (P * p.val.2 * P⁻¹)
          = W * (P⁻¹ * P) * p.val.2 * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = W * p.val.2 * P⁻¹ := by rw [hPinvP, Matrix.mul_one]
        _ = 0 := by rw [hW, Matrix.zero_mul]
    · have htr_vw : (P * p.val.1 * (W * P⁻¹)).trace = (p.val.1 * W).trace := by
        calc (P * p.val.1 * (W * P⁻¹)).trace
            = (P * (p.val.1 * W) * P⁻¹).trace := by simp only [Matrix.mul_assoc]
          _ = (P⁻¹ * (P * (p.val.1 * W))).trace := Matrix.trace_mul_comm _ _
          _ = (P⁻¹ * P * (p.val.1 * W)).trace := by rw [← Matrix.mul_assoc]
          _ = (p.val.1 * W).trace := by rw [hPinvP, Matrix.one_mul]
      have hmid : P * X * P⁻¹ * (P * p.val.2 * P⁻¹) - P * p.val.2 * P⁻¹ * (P * X * P⁻¹) -
          P * p.val.1 * (W * P⁻¹) = P * (X * p.val.2 - p.val.2 * X - p.val.1 * W) * P⁻¹ := by
        have h1 : P * X * P⁻¹ * (P * p.val.2 * P⁻¹) = P * (X * p.val.2) * P⁻¹ := by
          calc P * X * P⁻¹ * (P * p.val.2 * P⁻¹)
              = P * X * (P⁻¹ * P) * p.val.2 * P⁻¹ := by simp only [Matrix.mul_assoc]
            _ = P * (X * p.val.2) * P⁻¹ := by
                rw [hPinvP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        have h2 : P * p.val.2 * P⁻¹ * (P * X * P⁻¹) = P * (p.val.2 * X) * P⁻¹ := by
          calc P * p.val.2 * P⁻¹ * (P * X * P⁻¹)
              = P * p.val.2 * (P⁻¹ * P) * X * P⁻¹ := by simp only [Matrix.mul_assoc]
            _ = P * (p.val.2 * X) * P⁻¹ := by
                rw [hPinvP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        have h3 : P * p.val.1 * (W * P⁻¹) = P * (p.val.1 * W) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
        rw [h1, h2, h3, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.mul_sub]
      rw [hmid, htr_vw, ← Matrix.smul_mul, ← Matrix.mul_smul, hX, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hPPinv]⟩
  invFun q := ⟨(P⁻¹ * q.val.1, P⁻¹ * q.val.2 * P), by
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    rw [mem_slRaisKer_iff]
    rcases mem_slRaisKer_iff.mp q.property with ⟨htr, hW, hX⟩
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · calc (P⁻¹ * q.val.2 * P).trace = (P * (P⁻¹ * q.val.2)).trace := Matrix.trace_mul_comm _ _
        _ = (P * P⁻¹ * q.val.2).trace := by rw [← Matrix.mul_assoc]
        _ = q.val.2.trace := by rw [hPPinv, Matrix.one_mul]
        _ = 0 := htr
    · calc W * (P⁻¹ * q.val.2 * P) = (W * P⁻¹ * q.val.2) * P := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hW, Matrix.zero_mul]
    · have htr_vw : (P⁻¹ * q.val.1 * W).trace = (q.val.1 * (W * P⁻¹)).trace := by
        calc (P⁻¹ * q.val.1 * W).trace = (P⁻¹ * (q.val.1 * W)).trace := by rw [Matrix.mul_assoc]
          _ = ((q.val.1 * W) * P⁻¹).trace := Matrix.trace_mul_comm _ _
          _ = (q.val.1 * (W * P⁻¹)).trace := by rw [Matrix.mul_assoc]
      have hmid : X * (P⁻¹ * q.val.2 * P) - P⁻¹ * q.val.2 * P * X - P⁻¹ * q.val.1 * W =
          P⁻¹ * (P * X * P⁻¹ * q.val.2 - q.val.2 * (P * X * P⁻¹) - q.val.1 * (W * P⁻¹)) * P := by
        have h1 : P⁻¹ * (P * X * P⁻¹ * q.val.2) * P = X * (P⁻¹ * q.val.2 * P) := by
          calc P⁻¹ * (P * X * P⁻¹ * q.val.2) * P
              = (P⁻¹ * P) * X * P⁻¹ * q.val.2 * P := by simp only [Matrix.mul_assoc]
            _ = X * (P⁻¹ * q.val.2 * P) := by
                rw [hPinvP, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        have h2 : P⁻¹ * (q.val.2 * (P * X * P⁻¹)) * P = P⁻¹ * q.val.2 * P * X := by
          calc P⁻¹ * (q.val.2 * (P * X * P⁻¹)) * P
              = P⁻¹ * q.val.2 * P * X * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
            _ = P⁻¹ * q.val.2 * P * X := by rw [hPinvP, Matrix.mul_one]
        have h3 : P⁻¹ * (q.val.1 * (W * P⁻¹)) * P = P⁻¹ * q.val.1 * W := by
          calc P⁻¹ * (q.val.1 * (W * P⁻¹)) * P
              = P⁻¹ * q.val.1 * W * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
            _ = P⁻¹ * q.val.1 * W := by rw [hPinvP, Matrix.mul_one]
        rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h1, h2, h3]
      rw [hmid, htr_vw, ← Matrix.smul_mul, ← Matrix.mul_smul, hX, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hPinvP]⟩
  left_inv p := by
    have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
    · dsimp only
      calc P⁻¹ * (P * p.val.2 * P⁻¹) * P = (P⁻¹ * P) * p.val.2 * (P⁻¹ * P) := by
            simp only [Matrix.mul_assoc]
        _ = p.val.2 := by rw [hPinvP, Matrix.one_mul, Matrix.mul_one]
  right_inv q := by
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    · dsimp only
      calc P * (P⁻¹ * q.val.2 * P) * P⁻¹ = (P * P⁻¹) * q.val.2 * (P * P⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = q.val.2 := by rw [hPPinv, Matrix.one_mul, Matrix.mul_one]
  map_add' p q := by
    apply Subtype.ext
    refine Prod.ext (by simp [Matrix.mul_add]) (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c p := by
    apply Subtype.ext
    refine Prod.ext (by simp [Matrix.mul_smul]) (by simp)

private theorem mul_blockProj_apply' {K : Type*} [CommRing K] {k m : ℕ}
    (V : Matrix (Fin k ⊕ Fin m) (Fin k) K) (idx l : Fin k ⊕ Fin m) :
    (V * blockProj K k m) idx l = Sum.casesOn l (fun j ↦ V idx j) (fun _ ↦ 0) := by
  cases l <;> simp [Matrix.mul_apply]

private theorem blockProj_mul_fromBlocks' {K : Type*} [CommRing K] {k m : ℕ}
    (A₁₁ : Matrix (Fin k) (Fin k) K) (A₁₂ : Matrix (Fin k) (Fin m) K)
    (A₂₁ : Matrix (Fin m) (Fin k) K) (A₂₂ : Matrix (Fin m) (Fin m) K)
    (i : Fin k) (l : Fin k ⊕ Fin m) :
    (blockProj K k m * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) i l =
      Sum.casesOn l (fun j ↦ A₁₁ i j) (fun j ↦ A₁₂ i j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; cases l <;> simp

private theorem trace_fromBlocks_eq' {K : Type*} [CommRing K] {k m : ℕ}
    (A₁₁ : Matrix (Fin k) (Fin k) K) (A₁₂ : Matrix (Fin k) (Fin m) K)
    (A₂₁ : Matrix (Fin m) (Fin k) K) (A₂₂ : Matrix (Fin m) (Fin m) K) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).trace = A₁₁.trace + A₂₂.trace := by
  simp [Matrix.trace, Matrix.diag]

/-- **Generalized Schur block-step linear equivalence** on `Fin k ⊕ Fin m`: for ANY blocks
`X₁₁, X₂₁`, when `(m : K) ≠ 0` and `((k + m : ℕ) : K) ≠ 0`,
`SlRaisKer K (blockProj K k m) (fromBlocks X₁₁ W' X₂₁ X')` is linearly equivalent to
`SlRaisKer K W' X'` via `(V, A) ↦ (A₂₁, A₂₂)`. -/
noncomputable def slRaisKerBlockStepEquivGen {K : Type*} [Field K] {k m : ℕ}
    (hm : (m : K) ≠ 0) (hkm : ((k + m : ℕ) : K) ≠ 0)
    (X₁₁ : Matrix (Fin k) (Fin k) K) (W' : Matrix (Fin k) (Fin m) K)
    (X₂₁ : Matrix (Fin m) (Fin k) K) (X' : Matrix (Fin m) (Fin m) K) :
    SlRaisKer K (blockProj K k m) (Matrix.fromBlocks X₁₁ W' X₂₁ X') ≃ₗ[K] SlRaisKer K W' X' :=
  let X : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) K := Matrix.fromBlocks X₁₁ W' X₂₁ X'
  { toFun := fun p ↦ ⟨(p.val.2.toBlocks₂₁, p.val.2.toBlocks₂₂), by
      have hcard_sum : (Fintype.card (Fin k ⊕ Fin m) : K) ≠ 0 := by simpa using hkm
      have hcard_m : (Fintype.card (Fin m) : K) ≠ 0 := by simpa using hm
      rw [mem_slRaisKer_iff_exists_smul_one hcard_m]
      rcases (mem_slRaisKer_iff_exists_smul_one hcard_sum).mp p.property with ⟨htr, hW, c, hc⟩
      set A := p.val.2
      have hAeq : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks A).symm
      have h11 : A.toBlocks₁₁ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inl j)
        rwa [hAeq, blockProj_mul_fromBlocks'] at hw
      have h12 : A.toBlocks₁₂ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inr j)
        rwa [hAeq, blockProj_mul_fromBlocks'] at hw
      have hA : A = Matrix.fromBlocks 0 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
        conv_lhs => rw [hAeq, h11, h12]
      have htr22 : A.toBlocks₂₂.trace = 0 := by
        have ht : A.trace = (0 : Matrix (Fin k) (Fin k) K).trace + A.toBlocks₂₂.trace := by
          conv_lhs => rw [hA]
          exact trace_fromBlocks_eq' 0 0 A.toBlocks₂₁ A.toBlocks₂₂
        rw [htr, Matrix.trace_zero, zero_add] at ht
        exact ht.symm
      have hp1 : X * A = Matrix.fromBlocks (W' * A.toBlocks₂₁) (W' * A.toBlocks₂₂)
          (X' * A.toBlocks₂₁) (X' * A.toBlocks₂₂) := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      have hp2 : A * X = Matrix.fromBlocks 0 0 (A.toBlocks₂₁ * X₁₁ + A.toBlocks₂₂ * X₂₁)
          (A.toBlocks₂₁ * W' + A.toBlocks₂₂ * X') := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      change X * A - A * X - p.val.1 * blockProj K k m = c • 1 at hc
      dsimp only
      refine ⟨htr22, ?_, c, ?_⟩
      · ext i j; have h12' := congrFun (congrFun hc (Sum.inl i)) (Sum.inr j)
        simpa [hp1, hp2, mul_blockProj_apply', Matrix.one_apply] using h12'
      · ext i j; have h22' := congrFun (congrFun hc (Sum.inr i)) (Sum.inr j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply', Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply,
          Sum.inr.injEq] at h22' ⊢
        rw [← h22']; abel⟩
    invFun := fun q ↦ ⟨(Matrix.of fun idx j ↦ Sum.casesOn idx
          (fun i ↦
            (W' * q.val.1 +
                ((m : K)⁻¹ * (q.val.1 * W').trace) • (1 : Matrix (Fin k) (Fin k) K)) i j)
          (fun i ↦ (X' * q.val.1 - q.val.1 * X₁₁ - q.val.2 * X₂₁) i j),
        Matrix.fromBlocks 0 0 q.val.1 q.val.2), by
      have hcard_sum : (Fintype.card (Fin k ⊕ Fin m) : K) ≠ 0 := by simpa using hkm
      have hcard_m : (Fintype.card (Fin m) : K) ≠ 0 := by simpa using hm
      rw [mem_slRaisKer_iff_exists_smul_one hcard_sum]
      rcases (mem_slRaisKer_iff_exists_smul_one hcard_m).mp q.property with ⟨htr, hW', c, hc⟩
      have hc_eq : c = -(m : K)⁻¹ * (q.val.1 * W').trace := by
        have ht := congrArg Matrix.trace hc
        rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm X' q.val.2, sub_self,
          zero_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have ht' : (m : K) * c = -(q.val.1 * W').trace := by rw [mul_comm, ← ht]
        calc c = (m : K)⁻¹ * ((m : K) * c) := by rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
          _ = -(m : K)⁻¹ * (q.val.1 * W').trace := by rw [ht']; ring
      let B : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) K := Matrix.fromBlocks 0 0 q.val.1 q.val.2
      dsimp only
      refine ⟨by rw [trace_fromBlocks_eq', Matrix.trace_zero, htr, add_zero],
        by ext i l; rw [blockProj_mul_fromBlocks']; cases l <;> rfl, c, ?_⟩
      have hp1 : X * B = Matrix.fromBlocks (W' * q.val.1) (W' * q.val.2)
          (X' * q.val.1) (X' * q.val.2) := by
        simp [X, B, Matrix.fromBlocks_multiply]
      have hp2 : B * X = Matrix.fromBlocks 0 0 (q.val.1 * X₁₁ + q.val.2 * X₂₁)
          (q.val.1 * W' + q.val.2 * X') := by
        simp [X, B, Matrix.fromBlocks_multiply]
      change X * B - B * X - _ * blockProj K k m = c • 1
      ext (i | i) (j | j)
      · simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply', Matrix.fromBlocks_apply₁₁,
          Matrix.zero_apply, sub_zero, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Sum.inl.injEq, hc_eq]
        ring
      · simp [hp1, hp2, mul_blockProj_apply', hW', Matrix.one_apply]
      · simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply', Matrix.fromBlocks_apply₂₁,
          Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq,
          ↓reduceIte, smul_zero]
        ring
      · have hs := congrFun (congrFun hc i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at hs
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply', Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq]
        rw [← hs]; abel⟩
    left_inv := fun p ↦ by
      have hcard_sum : (Fintype.card (Fin k ⊕ Fin m) : K) ≠ 0 := by simpa using hkm
      rcases (mem_slRaisKer_iff_exists_smul_one hcard_sum).mp p.property with ⟨_, hW, c, hc⟩
      set V := p.val.1; set A := p.val.2
      have hAeq : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks A).symm
      have h11 : A.toBlocks₁₁ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inl j)
        rwa [hAeq, blockProj_mul_fromBlocks'] at hw
      have h12 : A.toBlocks₁₂ = 0 := by
        ext i j; have hw := congrFun (congrFun hW i) (Sum.inr j)
        rwa [hAeq, blockProj_mul_fromBlocks'] at hw
      have hA : A = Matrix.fromBlocks 0 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
        conv_lhs => rw [hAeq, h11, h12]
      have hp1 : X * A = Matrix.fromBlocks (W' * A.toBlocks₂₁) (W' * A.toBlocks₂₂)
          (X' * A.toBlocks₂₁) (X' * A.toBlocks₂₂) := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      have hp2 : A * X = Matrix.fromBlocks 0 0 (A.toBlocks₂₁ * X₁₁ + A.toBlocks₂₂ * X₂₁)
          (A.toBlocks₂₁ * W' + A.toBlocks₂₂ * X') := by
        conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
      change X * A - A * X - V * blockProj K k m = c • 1 at hc
      have hc22 : X' * A.toBlocks₂₂ - A.toBlocks₂₂ * X' - A.toBlocks₂₁ * W' =
          c • (1 : Matrix (Fin m) (Fin m) K) := by
        ext i j; have h22' := congrFun (congrFun hc (Sum.inr i)) (Sum.inr j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply', Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply,
          Sum.inr.injEq] at h22' ⊢
        rw [← h22']; abel
      have hc_eq : c = -(m : K)⁻¹ * (A.toBlocks₂₁ * W').trace := by
        have ht := congrArg Matrix.trace hc22
        rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm X' A.toBlocks₂₂, sub_self,
          zero_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have ht' : (m : K) * c = -(A.toBlocks₂₁ * W').trace := by rw [mul_comm, ← ht]
        calc c = (m : K)⁻¹ * ((m : K) * c) := by rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
          _ = -(m : K)⁻¹ * (A.toBlocks₂₁ * W').trace := by rw [ht']; ring
      apply Subtype.ext
      dsimp only
      refine Prod.ext ?_ hA.symm
      ext (i | i) j
      · have h11' := congrFun (congrFun hc (Sum.inl i)) (Sum.inl j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply', Matrix.fromBlocks_apply₁₁,
          Matrix.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq,
          hc_eq, smul_eq_mul] at h11'
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        have h11'' := sub_eq_iff_eq_add.mp h11'
        calc (W' * A.toBlocks₂₁) i j + (m : K)⁻¹ * (A.toBlocks₂₁ * W').trace *
              (if i = j then 1 else 0)
            = (-(m : K)⁻¹ * (A.toBlocks₂₁ * W').trace * (if i = j then 1 else 0) +
                V (Sum.inl i) j) +
              (m : K)⁻¹ * (A.toBlocks₂₁ * W').trace * (if i = j then 1 else 0) := by rw [h11'']
          _ = V (Sum.inl i) j := by ring
      · have h21' := congrFun (congrFun hc (Sum.inr i)) (Sum.inl j)
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply', Matrix.fromBlocks_apply₂₁,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq,
          ↓reduceIte, smul_zero] at h21'
        simp only [Matrix.of_apply, Matrix.sub_apply]
        linear_combination h21'
    right_inv := fun _ ↦ by apply Subtype.ext; exact Prod.ext rfl rfl
    map_add' := fun _ _ ↦ by apply Subtype.ext; exact Prod.ext (by ext i j; rfl) (by ext i j; rfl)
    map_smul' := fun _ _ ↦ by
      apply Subtype.ext; exact Prod.ext (by ext i j; rfl) (by ext i j; rfl) }

end ConjugationAndBlockStep

/-! ### 2. Krylov Observability Matrix and Kernel Reduction -/

section KrylovMatrix

/-- The `d`-step Krylov observability matrix stacking `W, W * X, ..., W * X ^ (d - 1)`. -/
def krylovMat {K : Type*} [CommRing K] {n k : ℕ} (d : ℕ)
    (W : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d × Fin k) (Fin n) K :=
  Matrix.of fun p l ↦ (W * X ^ p.1.val) p.2 l

@[simp]
theorem krylovMat_apply {K : Type*} [CommRing K] {n k d : ℕ}
    (W : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin n) K)
    (p : Fin d × Fin k) (l : Fin n) :
    krylovMat d W X p l = (W * X ^ p.1.val) p.2 l := by
  rfl

@[simp]
theorem krylovMat_mulVec_apply {K : Type*} [CommRing K] {n k d : ℕ}
    (W : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (p : Fin d × Fin k) :
    (krylovMat d W X *ᵥ v) p = ((W * X ^ p.1.val) *ᵥ v) p.2 := by
  rfl

theorem mem_ker_krylovMat_iff {K : Type*} [CommRing K] {n k d : ℕ}
    (W : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    v ∈ LinearMap.ker (krylovMat d W X).mulVecLin ↔
      ∀ j : Fin d, (W * X ^ j.val) *ᵥ v = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv j
    ext i
    exact congrFun hv (j, i)
  · intro h
    ext ⟨j, i⟩
    exact congrFun (h j) i

private lemma conj_pow {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X P : Matrix ι ι K) (hP : IsUnit P.det) (r : ℕ) :
    (P * X * P⁻¹) ^ r = P * X ^ r * P⁻¹ := by
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  induction r with
  | zero => simp [hPPinv]
  | succ r ihr =>
    rw [pow_succ, pow_succ, ihr]
    calc P * X ^ r * P⁻¹ * (P * X * P⁻¹)
        = P * X ^ r * (P⁻¹ * P) * X * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (X ^ r * X) * P⁻¹ := by rw [hPinvP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Conjugating `(W, X)` by an invertible `P` preserves the kernel of `krylovMat d W X`. -/
noncomputable def kerKrylovMatConjEquiv {K : Type*} [Field K] {n k d : ℕ}
    (W : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin n) K)
    (P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P.det) :
    LinearMap.ker (krylovMat d W X).mulVecLin ≃ₗ[K]
      LinearMap.ker (krylovMat d (W * P⁻¹) (P * X * P⁻¹)).mulVecLin where
  toFun v := ⟨P *ᵥ v.val, by
    have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    rw [mem_ker_krylovMat_iff]
    intro j
    have hv := (mem_ker_krylovMat_iff W X v.val).mp v.property j
    rw [conj_pow X P hP j.val]
    calc (W * P⁻¹ * (P * X ^ j.val * P⁻¹)) *ᵥ (P *ᵥ v.val)
        = (W * (P⁻¹ * P) * X ^ j.val * (P⁻¹ * P)) *ᵥ v.val := by
          rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = (W * X ^ j.val) *ᵥ v.val := by rw [hPinvP, Matrix.mul_one, Matrix.mul_one]
      _ = 0 := hv⟩
  invFun w := ⟨P⁻¹ *ᵥ w.val, by
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    rw [mem_ker_krylovMat_iff]
    intro j
    have hw := (mem_ker_krylovMat_iff (W * P⁻¹) (P * X * P⁻¹) w.val).mp w.property j
    rw [conj_pow X P hP j.val] at hw
    calc (W * X ^ j.val) *ᵥ (P⁻¹ *ᵥ w.val)
        = (W * (P⁻¹ * P) * X ^ j.val * P⁻¹) *ᵥ w.val := by
          rw [hPinvP, Matrix.mul_one, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (W * P⁻¹ * (P * X ^ j.val * P⁻¹)) *ᵥ w.val := by simp only [Matrix.mul_assoc]
      _ = 0 := hw⟩
  left_inv v := by
    apply Subtype.ext; dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
  right_inv w := by
    apply Subtype.ext; dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
  map_add' x y := Subtype.ext (Matrix.mulVec_add P x.val y.val)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul P c x.val)

private lemma blockProj_mulVec_elim {K : Type*} [CommRing K] {k m : ℕ}
    (v₁ : Fin k → K) (v₂ : Fin m → K) :
    blockProj K k m *ᵥ Sum.elim v₁ v₂ = v₁ := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Finset.sum_ite_eq]

private lemma fromBlocks_mulVec_zero_elim {K : Type*} [CommRing K] {k m : ℕ}
    (X₁₁ : Matrix (Fin k) (Fin k) K) (W' : Matrix (Fin k) (Fin m) K)
    (X₂₁ : Matrix (Fin m) (Fin k) K) (X' : Matrix (Fin m) (Fin m) K)
    (v₂ : Fin m → K) :
    Matrix.fromBlocks X₁₁ W' X₂₁ X' *ᵥ Sum.elim (0 : Fin k → K) v₂ =
      Sum.elim (W' *ᵥ v₂) (X' *ᵥ v₂) := by
  ext (i | i) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_pow_mulVec_zero_elim {K : Type*} [CommRing K] {k m : ℕ}
    (X₁₁ : Matrix (Fin k) (Fin k) K) (W' : Matrix (Fin k) (Fin m) K)
    (X₂₁ : Matrix (Fin m) (Fin k) K) (X' : Matrix (Fin m) (Fin m) K)
    (v₂ : Fin m → K) (j : ℕ)
    (hj : ∀ r < j, (W' * X' ^ r) *ᵥ v₂ = 0) :
    (Matrix.fromBlocks X₁₁ W' X₂₁ X') ^ j *ᵥ Sum.elim (0 : Fin k → K) v₂ =
      Sum.elim (0 : Fin k → K) (X' ^ j *ᵥ v₂) := by
  induction j with
  | zero => simp [Matrix.one_mulVec]
  | succ j ih =>
    have hprev := ih (fun r hr ↦ hj r (Nat.lt_succ_of_lt hr))
    rw [pow_succ', ← Matrix.mulVec_mulVec, hprev, fromBlocks_mulVec_zero_elim]
    have h0 : W' *ᵥ (X' ^ j *ᵥ v₂) = 0 := by
      rw [Matrix.mulVec_mulVec]
      exact hj j (Nat.lt_succ_self j)
    rw [h0, Matrix.mulVec_mulVec, ← pow_succ']

/-- **Krylov block-step kernel equivalence**: for `W = blockProj K k m` and
`X = fromBlocks X₁₁ W' X₂₁ X'` reindexed to `Fin (k + m)`, the kernel of `krylovMat (d + 1)`
is linearly equivalent to the kernel of `krylovMat d W' X'`. -/
def kerKrylovMatBlockStepEquiv {K : Type*} [CommRing K] {k m d : ℕ}
    (X₁₁ : Matrix (Fin k) (Fin k) K) (W' : Matrix (Fin k) (Fin m) K)
    (X₂₁ : Matrix (Fin m) (Fin k) K) (X' : Matrix (Fin m) (Fin m) K) :
    LinearMap.ker (krylovMat (d + 1) ((blockProj K k m).submatrix id finSumFinEquiv.symm)
      ((Matrix.fromBlocks X₁₁ W' X₂₁ X').submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm)).mulVecLin ≃ₗ[K]
      LinearMap.ker (krylovMat d W' X').mulVecLin :=
  let Xb := Matrix.fromBlocks X₁₁ W' X₂₁ X'
  let Xf := Xb.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let Wf := (blockProj K k m).submatrix id finSumFinEquiv.symm
  have hpow : ∀ r : ℕ, Xf ^ r = (Xb ^ r).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    intro r
    induction r with
    | zero =>
      ext i j; simp [Matrix.one_apply]
    | succ r ihr =>
      rw [pow_succ, pow_succ, ihr]
      ext i j
      simp only [Xf, Matrix.mul_apply, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl)
  have hmulVec : ∀ (r : ℕ) (v : Fin (k + m) → K),
      (Wf * Xf ^ r) *ᵥ v = (blockProj K k m * Xb ^ r) *ᵥ (v ∘ finSumFinEquiv) := by
    intro r v
    rw [hpow r]
    ext i
    simp only [Wf, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
      id_eq, Function.comp_apply]
    refine Fintype.sum_equiv finSumFinEquiv.symm _ _ fun l ↦ ?_
    congr 1
    · exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl
    · simp
  { toFun := fun v ↦ ⟨fun l ↦ v.val (finSumFinEquiv (Sum.inr l)), by
      rw [mem_ker_krylovMat_iff]
      have hv : ∀ j : Fin (d + 1), (blockProj K k m * Xb ^ j.val) *ᵥ (v.val ∘ finSumFinEquiv) = 0 :=
        fun j ↦ by rw [← hmulVec]; exact (mem_ker_krylovMat_iff Wf Xf v.val).mp v.property j
      have hv1 : (fun i : Fin k ↦ v.val (finSumFinEquiv (Sum.inl i))) = 0 := by
        have h0 := hv 0
        rw [Fin.val_zero, pow_zero, Matrix.mul_one] at h0
        have heq : v.val ∘ finSumFinEquiv =
            Sum.elim (fun i ↦ v.val (finSumFinEquiv (Sum.inl i)))
              (fun l ↦ v.val (finSumFinEquiv (Sum.inr l))) := by
          ext (i | l) <;> rfl
        rw [heq, blockProj_mulVec_elim] at h0
        exact h0
      have hv_elim : v.val ∘ finSumFinEquiv =
          Sum.elim (0 : Fin k → K) (fun l ↦ v.val (finSumFinEquiv (Sum.inr l))) := by
        ext (i | l)
        · exact congrFun hv1 i
        · rfl
      have hrec : ∀ j : ℕ, j < d →
          (W' * X' ^ j) *ᵥ (fun l ↦ v.val (finSumFinEquiv (Sum.inr l))) = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hjd
          have hstep := fromBlocks_pow_mulVec_zero_elim X₁₁ W' X₂₁ X'
            (fun l ↦ v.val (finSumFinEquiv (Sum.inr l))) j (fun r hr ↦ ih r hr (by omega))
          have hnext := hv ⟨j + 1, by omega⟩
          rw [hv_elim, ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec, hstep,
            fromBlocks_mulVec_zero_elim, blockProj_mulVec_elim, Matrix.mulVec_mulVec] at hnext
          exact hnext
      exact fun j ↦ hrec j.val j.isLt⟩
    invFun := fun u ↦ ⟨Sum.elim (0 : Fin k → K) u.val ∘ finSumFinEquiv.symm, by
      rw [mem_ker_krylovMat_iff]
      intro j
      rw [hmulVec]
      have hcomp : (Sum.elim (0 : Fin k → K) u.val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv =
          Sum.elim (0 : Fin k → K) u.val := by
        ext x; simp
      rw [hcomp]
      have hu := (mem_ker_krylovMat_iff W' X' u.val).mp u.property
      rcases j with ⟨_ | r, hr⟩
      · rw [pow_zero, Matrix.mul_one, blockProj_mulVec_elim]
      · have hstep := fromBlocks_pow_mulVec_zero_elim X₁₁ W' X₂₁ X' u.val r
          (fun t ht ↦ hu ⟨t, by omega⟩)
        rw [← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec, hstep,
          fromBlocks_mulVec_zero_elim, blockProj_mulVec_elim, Matrix.mulVec_mulVec]
        exact hu ⟨r, by omega⟩⟩
    left_inv := fun v ↦ by
      apply Subtype.ext
      have hv0 := (mem_ker_krylovMat_iff Wf Xf v.val).mp v.property 0
      rw [hmulVec, Fin.val_zero, pow_zero, Matrix.mul_one] at hv0
      have hv1 : ∀ i : Fin k, v.val (finSumFinEquiv (Sum.inl i)) = 0 := by
        intro i
        have heq : v.val ∘ finSumFinEquiv =
            Sum.elim (fun i ↦ v.val (finSumFinEquiv (Sum.inl i)))
              (fun l ↦ v.val (finSumFinEquiv (Sum.inr l))) := by
          ext (a | b) <;> rfl
        rw [heq, blockProj_mulVec_elim] at hv0
        exact congrFun hv0 i
      ext x
      dsimp only [Function.comp_apply]
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      rw [Equiv.symm_apply_apply]
      cases s with
      | inl i => exact (hv1 i).symm
      | inr l => rfl
    right_inv := fun u ↦ by
      apply Subtype.ext; ext l; simp
    map_add' := fun _ _ ↦ by apply Subtype.ext; rfl
    map_smul' := fun _ _ ↦ by apply Subtype.ext; rfl }

end KrylovMatrix

/-! ### 3. Basis Extension for Full-Row-Rank `W` -/

section RowExtension

/-- If `W : Matrix (Fin k) (Fin (k + m)) K` has linearly independent rows, there exists an
invertible `P : Matrix (Fin (k + m)) (Fin (k + m)) K` with
`W * P⁻¹ = (blockProj K k m).submatrix id finSumFinEquiv.symm`. -/
private theorem exists_inv_mul_eq_stepW {K : Type*} [Field K] {k m : ℕ}
    (W : Matrix (Fin k) (Fin (k + m)) K) (hW : LinearIndependent K (fun i : Fin k ↦ W i)) :
    ∃ P : Matrix (Fin (k + m)) (Fin (k + m)) K,
      IsUnit P.det ∧ W * P⁻¹ = (blockProj K k m).submatrix id finSumFinEquiv.symm := by
  let U : Submodule K (Fin (k + m) → K) := Submodule.span K (Set.range fun i : Fin k ↦ W i)
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl U
  have hdimU : Module.finrank K U = k := by
    rw [finrank_span_eq_card hW, Fintype.card_fin]
  have hdimC : Module.finrank K C = m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hdimU, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  let bC := Module.finBasisOfFinrankEq K C hdimC
  let rows : Fin (k + m) → (Fin (k + m) → K) := fun idx ↦
    Sum.casesOn (finSumFinEquiv.symm idx) (fun i ↦ W i) (fun l ↦ (bC l : Fin (k + m) → K))
  let P : Matrix (Fin (k + m)) (Fin (k + m)) K := Matrix.of rows
  have hrows_li : LinearIndependent K rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ i : Fin k, c (finSumFinEquiv (Sum.inl i)) • W i) +
        ∑ l : Fin m, c (finSumFinEquiv (Sum.inr l)) • (bC l : Fin (k + m) → K) = 0 := by
      rw [← hc]
      have h1 : ∑ idx : Fin (k + m), c idx • rows idx =
          ∑ s : Fin k ⊕ Fin m, c (finSumFinEquiv s) • rows (finSumFinEquiv s) :=
        Fintype.sum_equiv finSumFinEquiv.symm _ _ fun idx ↦ by simp
      rw [h1, Fintype.sum_sum_type]
      symm
      congr 1
      · apply Finset.sum_congr rfl; intro i _; simp [rows]
      · apply Finset.sum_congr rfl; intro l _; simp [rows]
    have hUmem : (∑ i : Fin k, c (finSumFinEquiv (Sum.inl i)) • W i) ∈ U :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hCmem : (∑ l : Fin m, c (finSumFinEquiv (Sum.inr l)) • (bC l : Fin (k + m) → K)) ∈ C :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (bC l).property
    have hneg : (∑ i : Fin k, c (finSumFinEquiv (Sum.inl i)) • W i) =
        -(∑ l : Fin m, c (finSumFinEquiv (Sum.inr l)) • (bC l : Fin (k + m) → K)) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hU0 : ∑ i : Fin k, c (finSumFinEquiv (Sum.inl i)) • W i = 0 := by
      have hdisj := hcompl.disjoint
      rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj
      exact hdisj _ ⟨hUmem, hneg ▸ C.neg_mem hCmem⟩
    have hC0 : ∑ l : Fin m, c (finSumFinEquiv (Sum.inr l)) • (bC l : Fin (k + m) → K) = 0 := by
      rw [hU0, zero_add] at hsplit; exact hsplit
    have hcU := Fintype.linearIndependent_iff.mp hW (fun i ↦ c (finSumFinEquiv (Sum.inl i))) hU0
    have hC0' : ∑ l : Fin m, c (finSumFinEquiv (Sum.inr l)) • bC l = 0 := by
      apply Subtype.ext
      simpa using hC0
    have hcC := Fintype.linearIndependent_iff.mp bC.linearIndependent
      (fun l ↦ c (finSumFinEquiv (Sum.inr l))) hC0'
    intro idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i => exact hcU i
    | inr l => exact hcC l
  have hPunit : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    have hker : LinearMap.ker Pᵀ.mulVecLin ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective Pᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hbot
      have hbij : Function.Bijective Pᵀ.mulVecLin :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let eT := LinearEquiv.ofBijective Pᵀ.mulVecLin hbij
      let Q : Matrix (Fin (k + m)) (Fin (k + m)) K := LinearMap.toMatrix' eT.symm.toLinearMap
      have hQP : Q * Pᵀ = 1 := by
        ext i j
        have hcomp : eT.symm (Pᵀ *ᵥ Pi.single j (1 : K)) = Pi.single j (1 : K) :=
          eT.symm_apply_apply (Pi.single j 1)
        have hQmv : Q *ᵥ (Pᵀ *ᵥ Pi.single j (1 : K)) = eT.symm (Pᵀ *ᵥ Pi.single j (1 : K)) := by
          change Q.mulVecLin (Pᵀ *ᵥ Pi.single j 1) = eT.symm.toLinearMap (Pᵀ *ᵥ Pi.single j 1)
          rw [LinearMap.mulVecLin_toMatrix']
        have h1 := congrFun (hQmv.trans hcomp) i
        rw [Matrix.mulVec_mulVec] at h1
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
      have hdet1 : Q.det * Pᵀ.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
      rw [Matrix.det_transpose, hdet0, mul_zero] at hdet1
      exact zero_ne_one hdet1
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc_mem
    have hsum : ∑ i : Fin (k + m), c i • rows i = 0 := by
      ext j
      have hj := congrFun hc_mem j
      simpa [Matrix.mulVec, dotProduct, P, Matrix.transpose_apply, mul_comm] using hj
    have hc0 := Fintype.linearIndependent_iff.mp hrows_li c hsum
    exact hc_ne (funext hc0)
  refine ⟨P, hPunit, ?_⟩
  have hWP : (blockProj K k m).submatrix id finSumFinEquiv.symm * P = W := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (finSumFinEquiv (Sum.inl i))]
    · simp [P, rows]
    · intro l _ hl
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective l
      cases s with
      | inl i' =>
        have hne : i ≠ i' := fun h ↦ hl (by rw [h])
        simp [hne]
      | inr l' =>
        simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hWP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPunit, Matrix.mul_one]

/-- Surjectivity of `W.mulVecLin` implies linear independence of the rows of `W`. -/
private theorem linearIndependent_rows_of_surjective_mulVecLin {K : Type*} [Field K] {k n : ℕ}
    (W : Matrix (Fin k) (Fin n) K) (hsurj : Function.Surjective W.mulVecLin) :
    LinearIndependent K (fun i : Fin k ↦ W i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨v, hv⟩ := hsurj (Pi.single i₀ 1)
  have hdot : ∑ l : Fin n, (∑ i : Fin k, c i * W i l) * v l = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hl := congrFun hc l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
    rw [hl, zero_mul]
  have hswap : ∑ l : Fin n, (∑ i : Fin k, c i * W i l) * v l =
      ∑ i : Fin k, c i * (W *ᵥ v) i := by
    simp only [Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hswap] at hdot
  have hv' : W *ᵥ v = Pi.single i₀ 1 := hv
  rw [hv', Finset.sum_eq_single i₀] at hdot
  · simpa using hdot
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end RowExtension

/-! ### 4. Uniform Kernel Dimension Formulas in All Three Vorushilov Regimes -/

section UniformDimensions

/-- **Regime 1 (`1 ≤ n ≤ k`)**: whenever `(n : K) ≠ 0` and `W : Matrix (Fin k) (Fin n) K` has
trivial column kernel (`ker W.mulVecLin = ⊥`), `finrank K (SlRaisKer K W X) = k * n - n ^ 2 + 1`
for EVERY `X : Matrix (Fin n) (Fin n) K`. -/
theorem finrank_slRaisKer_of_ker_mulVecLin_eq_bot {K : Type*} [Field K] {k n : ℕ}
    (hn1 : 1 ≤ n) (hnk : n ≤ k) (hn : (n : K) ≠ 0)
    (W : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin n) K)
    (hker : LinearMap.ker W.mulVecLin = ⊥) :
    Module.finrank K (SlRaisKer K W X) = k * n - n ^ 2 + 1 := by
  have hcard : (Fintype.card (Fin n) : K) ≠ 0 := by simpa using hn
  have hWinj : Function.Injective W.mulVecLin := LinearMap.ker_eq_bot.mp hker
  -- Every `(V, A) ∈ SlRaisKer K W X` has `A = 0`.
  have hA0 : ∀ p ∈ SlRaisKer K W X, p.2 = 0 := by
    intro p hp
    have hW := (mem_slRaisKer_iff.mp hp).2.1
    ext i j
    have hcol : W *ᵥ (fun r ↦ p.2 r j) = 0 := by
      ext s
      have hs := congrFun (congrFun hW s) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hs
    have hzero : (fun r ↦ p.2 r j) = 0 := hWinj (by simpa [Matrix.mulVecLin_apply] using hcol)
    exact congrFun hzero i
  -- `W` has a left inverse `L` since `W.mulVecLin` is injective.
  obtain ⟨L_lin, hL_lin⟩ := LinearMap.exists_leftInverse_of_injective W.mulVecLin hker
  let L : Matrix (Fin n) (Fin k) K := LinearMap.toMatrix' L_lin
  have hLW : L * W = 1 := by
    ext i j
    have hcomp : L_lin (W *ᵥ Pi.single j (1 : K)) = Pi.single j (1 : K) :=
      LinearMap.congr_fun hL_lin (Pi.single j 1)
    have hLmv : L *ᵥ (W *ᵥ Pi.single j (1 : K)) = L_lin (W *ᵥ Pi.single j (1 : K)) := by
      change L.mulVecLin (W *ᵥ Pi.single j 1) = L_lin (W *ᵥ Pi.single j 1)
      rw [LinearMap.mulVecLin_toMatrix']
    have h1 := congrFun (hLmv.trans hcomp) i
    rw [Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  -- Define `Ψ(V) = V * W - ((V * W).trace / n) • 1`.
  let Ψ : Matrix (Fin n) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun V ↦ V * W - ((V * W).trace / (n : K)) • (1 : Matrix (Fin n) (Fin n) K)
      map_add' := fun V₁ V₂ ↦ by
        simp only [Matrix.add_mul, Matrix.trace_add, add_div, add_smul]
        abel
      map_smul' := fun c V ↦ by
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_sub,
          smul_smul, RingHom.id_apply] }
  -- `SlRaisKer K W X ≃ₗ[K] ker Ψ`.
  let eKer : SlRaisKer K W X ≃ₗ[K] LinearMap.ker Ψ :=
    { toFun := fun p ↦ ⟨p.val.1, by
        rw [LinearMap.mem_ker]
        have hA := hA0 p.val p.property
        rcases (mem_slRaisKer_iff_exists_smul_one hcard).mp p.property with ⟨_, _, c, hc⟩
        rw [hA, Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_sub] at hc
        have hVW : p.val.1 * W = (-c) • (1 : Matrix (Fin n) (Fin n) K) := by
          rw [neg_smul]; exact neg_eq_iff_eq_neg.mp hc
        change p.val.1 * W - ((p.val.1 * W).trace / (n : K)) • 1 = 0
        rw [hVW, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          mul_div_cancel_right₀ _ hn, sub_self]⟩
      invFun := fun V ↦ ⟨(V.val, 0), by
        rw [mem_slRaisKer_iff_exists_smul_one hcard]
        dsimp only
        refine ⟨Matrix.trace_zero _ _, Matrix.mul_zero _, -((V.val * W).trace / (n : K)), ?_⟩
        have hV : V.val * W - ((V.val * W).trace / (n : K)) • (1 : Matrix (Fin n) (Fin n) K) = 0 :=
          LinearMap.mem_ker.mp V.property
        have hVW := sub_eq_zero.mp hV
        rw [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_sub, neg_smul, ← hVW]⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        exact Prod.ext rfl (hA0 p.val p.property).symm
      right_inv := fun _ ↦ by apply Subtype.ext; rfl
      map_add' := fun _ _ ↦ by apply Subtype.ext; rfl
      map_smul' := fun _ _ ↦ by apply Subtype.ext; rfl }
  -- `range Ψ = ker (traceLinearMap)`.
  let trMap : Matrix (Fin n) (Fin n) K →ₗ[K] K := Matrix.traceLinearMap (Fin n) K K
  have hrange : LinearMap.range Ψ = LinearMap.ker trMap := by
    apply le_antisymm
    · rintro _ ⟨V, rfl⟩
      rw [LinearMap.mem_ker]
      change (V * W - ((V * W).trace / (n : K)) • (1 : Matrix (Fin n) (Fin n) K)).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hn, sub_self]
    · intro M hM
      rw [LinearMap.mem_ker] at hM
      refine ⟨M * L, ?_⟩
      change M * L * W - ((M * L * W).trace / (n : K)) • 1 = M
      rw [Matrix.mul_assoc, hLW, Matrix.mul_one, show M.trace = 0 from hM, zero_div, zero_smul,
        sub_zero]
  have htr_surj : Function.Surjective trMap := by
    intro c
    refine ⟨(c / (n : K)) • (1 : Matrix (Fin n) (Fin n) K), ?_⟩
    change ((c / (n : K)) • (1 : Matrix (Fin n) (Fin n) K)).trace = c
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hn]
  have hdim_range : Module.finrank K (LinearMap.range Ψ) = n ^ 2 - 1 := by
    rw [hrange]
    have hrn := LinearMap.finrank_range_add_finrank_ker trMap
    rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, Module.finrank_self,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
    have hsq : 1 ≤ n * n := Nat.mul_le_mul hn1 hn1
    rw [sq]; omega
  have hrnΨ := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hdim_range, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, mul_one] at hrnΨ
  rw [eKer.finrank_eq]
  have hle : n ^ 2 ≤ k * n := by
    rw [sq, mul_comm k n]
    exact Nat.mul_le_mul_left n hnk
  have h1 : 1 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn1 hn1
  rw [mul_comm n k] at hrnΨ
  omega

/-- Base case `n = 1`: `SlRaisKer K W X ≃ₗ[K] (Fin k → K)` for all `W, X`. -/
theorem finrank_slRaisKer_fin_one {K : Type*} [Field K] {k : ℕ}
    (W : Matrix (Fin k) (Fin 1) K) (X : Matrix (Fin 1) (Fin 1) K) :
    Module.finrank K (SlRaisKer K W X) = k := by
  let e : SlRaisKer K W X ≃ₗ[K] (Fin k → K) :=
    { toFun := fun p j ↦ p.val.1 0 j
      invFun := fun v ↦ ⟨(Matrix.of fun _ j ↦ v j, 0), by
        rw [mem_slRaisKer_iff]
        refine ⟨Matrix.trace_zero _ _, Matrix.mul_zero _, ?_⟩
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi hj
        simp [Matrix.trace, Matrix.diag]⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        have hA0 : p.val.2 = 0 := by
          ext i j
          have hi : i = 0 := Subsingleton.elim i 0
          have hj : j = 0 := Subsingleton.elim j 0
          subst hi hj
          simpa [Matrix.trace, Matrix.diag] using (mem_slRaisKer_iff.mp p.property).1
        refine Prod.ext ?_ hA0.symm
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- **Regime 2 (`n = k * d + 1`)**: over a field of characteristic zero, if
`finrank K (ker (krylovMat d W X).mulVecLin) ≤ 1`, then `finrank K (SlRaisKer K W X) = k`. -/
theorem finrank_slRaisKer_of_finrank_ker_krylovMat_le_one {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (d : ℕ)
    (W : Matrix (Fin k) (Fin (k * d + 1)) K)
    (X : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K)
    (hker : Module.finrank K (LinearMap.ker (krylovMat d W X).mulVecLin) ≤ 1) :
    Module.finrank K (SlRaisKer K W X) = k := by
  induction d with
  | zero =>
    simpa using finrank_slRaisKer_fin_one W X
  | succ d ih =>
    let m := k * d + 1
    let eIdx : Fin (k + m) ≃ Fin (k * (d + 1) + 1) := finCongr (by ring)
    let W₀ : Matrix (Fin k) (Fin (k + m)) K := W.submatrix id eIdx
    let X₀ : Matrix (Fin (k + m)) (Fin (k + m)) K := X.submatrix eIdx eIdx
    have hker₀ : Module.finrank K (LinearMap.ker (krylovMat (d + 1) W₀ X₀).mulVecLin) ≤ 1 := by
      let eK : LinearMap.ker (krylovMat (d + 1) W₀ X₀).mulVecLin ≃ₗ[K]
          LinearMap.ker (krylovMat (d + 1) W X).mulVecLin :=
        { toFun := fun v ↦ ⟨v.val ∘ eIdx.symm, by
            rw [mem_ker_krylovMat_iff]
            intro j
            have hv := (mem_ker_krylovMat_iff W₀ X₀ v.val).mp v.property j
            have hpow : ∀ r, X₀ ^ r = (X ^ r).submatrix eIdx eIdx := by
              intro r; induction r with
              | zero => ext a b; simp [Matrix.one_apply]
              | succ r ihr =>
                rw [pow_succ, pow_succ, ihr]; ext a b
                simp only [X₀, Matrix.mul_apply, Matrix.submatrix_apply]
                exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
            rw [hpow] at hv
            ext i
            have hi := congrFun hv i
            simp only [W₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
              id_eq, Function.comp_apply, Pi.zero_apply] at hi ⊢
            rw [← hi]
            refine (Fintype.sum_equiv eIdx _ _ fun l ↦ ?_).symm
            congr 1
            exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl⟩
          invFun := fun u ↦ ⟨u.val ∘ eIdx, by
            rw [mem_ker_krylovMat_iff]
            intro j
            have hu := (mem_ker_krylovMat_iff W X u.val).mp u.property j
            have hpow : ∀ r, X₀ ^ r = (X ^ r).submatrix eIdx eIdx := by
              intro r; induction r with
              | zero => ext a b; simp [Matrix.one_apply]
              | succ r ihr =>
                rw [pow_succ, pow_succ, ihr]; ext a b
                simp only [X₀, Matrix.mul_apply, Matrix.submatrix_apply]
                exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
            rw [hpow]
            ext i
            have hi := congrFun hu i
            simp only [W₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
              id_eq, Function.comp_apply, Pi.zero_apply] at hi ⊢
            rw [← hi]
            refine Fintype.sum_equiv eIdx _ _ fun l ↦ ?_
            congr 1
            exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl⟩
          left_inv := fun v ↦ by apply Subtype.ext; ext x; simp
          right_inv := fun u ↦ by apply Subtype.ext; ext x; simp
          map_add' := fun _ _ ↦ by apply Subtype.ext; rfl
          map_smul' := fun _ _ ↦ by apply Subtype.ext; rfl }
      rw [eK.finrank_eq]; exact hker
    -- `krylovMat (d + 1) W₀ X₀` has surjective `mulVecLin`, hence `W₀` has surjective `mulVecLin`.
    have hK_surj : Function.Surjective (krylovMat (d + 1) W₀ X₀).mulVecLin := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (krylovMat (d + 1) W₀ X₀).mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      have hcod : Module.finrank K (Fin (d + 1) × Fin k → K) = k + m - 1 := by
        rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        dsimp only [m]; ring_nf; omega
      have hle : Module.finrank K (LinearMap.range (krylovMat (d + 1) W₀ X₀).mulVecLin) ≤
          k + m - 1 := hcod ▸ Submodule.finrank_le _
      have heq : Module.finrank K (LinearMap.range (krylovMat (d + 1) W₀ X₀).mulVecLin) =
          Module.finrank K (Fin (d + 1) × Fin k → K) := by omega
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq heq)
    have hW₀_surj : Function.Surjective W₀.mulVecLin := by
      intro y
      obtain ⟨v, hv⟩ := hK_surj (fun p ↦ if p.1 = 0 then y p.2 else 0)
      refine ⟨v, ?_⟩
      ext i
      have h0 := congrFun hv (0, i)
      simpa [Matrix.mulVecLin_apply, krylovMat_mulVec_apply] using h0
    have hW₀_li := linearIndependent_rows_of_surjective_mulVecLin W₀ hW₀_surj
    obtain ⟨P, hPunit, hWP⟩ := exists_inv_mul_eq_stepW W₀ hW₀_li
    let X₁ : Matrix (Fin (k + m)) (Fin (k + m)) K := P * X₀ * P⁻¹
    let Xb : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) K :=
      X₁.submatrix finSumFinEquiv finSumFinEquiv
    have hX₁_eq : X₁ = (Matrix.fromBlocks Xb.toBlocks₁₁ Xb.toBlocks₁₂ Xb.toBlocks₂₁
        Xb.toBlocks₂₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      rw [Matrix.fromBlocks_toBlocks]
      ext a b; simp [Xb]
    have hker₁ : Module.finrank K
        (LinearMap.ker (krylovMat d Xb.toBlocks₁₂ Xb.toBlocks₂₂).mulVecLin) ≤ 1 := by
      have h1 := (kerKrylovMatConjEquiv (d := d + 1) W₀ X₀ P hPunit).finrank_eq
      rw [hWP] at h1
      have h2 := (kerKrylovMatBlockStepEquiv (d := d) Xb.toBlocks₁₁ Xb.toBlocks₁₂
        Xb.toBlocks₂₁ Xb.toBlocks₂₂).finrank_eq
      rw [← hX₁_eq] at h2
      rw [← h2, ← h1]
      exact hker₀
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [m]; omega)
    have hkm_ne : ((k + m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [m]; omega)
    have hstep1 : Module.finrank K (SlRaisKer K W X) = Module.finrank K (SlRaisKer K W₀ X₀) :=
      (slRaisKerReindexEquiv W X eIdx.symm).symm.finrank_eq
    have hstep2 : Module.finrank K (SlRaisKer K W₀ X₀) =
        Module.finrank K (SlRaisKer K ((blockProj K k m).submatrix id finSumFinEquiv.symm) X₁) := by
      have h := (slRaisKerConjEquiv W₀ X₀ P hPunit).finrank_eq
      rwa [hWP] at h
    have hstep3 : Module.finrank K
          (SlRaisKer K ((blockProj K k m).submatrix id finSumFinEquiv.symm) X₁) =
        Module.finrank K (SlRaisKer K (blockProj K k m)
          (Matrix.fromBlocks Xb.toBlocks₁₁ Xb.toBlocks₁₂ Xb.toBlocks₂₁ Xb.toBlocks₂₂)) := by
      rw [hX₁_eq]
      exact (slRaisKerReindexEquiv (blockProj K k m) _ finSumFinEquiv).finrank_eq
    have hstep4 : Module.finrank K (SlRaisKer K (blockProj K k m)
          (Matrix.fromBlocks Xb.toBlocks₁₁ Xb.toBlocks₁₂ Xb.toBlocks₂₁ Xb.toBlocks₂₂)) =
        Module.finrank K (SlRaisKer K Xb.toBlocks₁₂ Xb.toBlocks₂₂) :=
      (slRaisKerBlockStepEquivGen hm_ne hkm_ne _ _ _ _).finrank_eq
    rw [hstep1, hstep2, hstep3, hstep4]
    exact ih Xb.toBlocks₁₂ Xb.toBlocks₂₂ hker₁

/-- **Regime 3 (`n = k * d + (k - 1)`, `2 ≤ k`)**: over a field of characteristic zero, if
`ker (krylovMat (d + 1) W X).mulVecLin = ⊥`, then `finrank K (SlRaisKer K W X) = k`. -/
theorem finrank_slRaisKer_of_ker_krylovMat_eq_bot {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ)
    (W : Matrix (Fin k) (Fin (k * d + (k - 1))) K)
    (X : Matrix (Fin (k * d + (k - 1))) (Fin (k * d + (k - 1))) K)
    (hker : LinearMap.ker (krylovMat (d + 1) W X).mulVecLin = ⊥) :
    Module.finrank K (SlRaisKer K W X) = k := by
  induction d with
  | zero =>
    let eIdx : Fin (k - 1) ≃ Fin (k * 0 + (k - 1)) := finCongr (by omega)
    let W₀ : Matrix (Fin k) (Fin (k - 1)) K := W.submatrix id eIdx
    let X₀ : Matrix (Fin (k - 1)) (Fin (k - 1)) K := X.submatrix eIdx eIdx
    have hkerW₀ : LinearMap.ker W₀.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hv' : v ∘ eIdx.symm ∈ LinearMap.ker (krylovMat 1 W X).mulVecLin := by
        rw [mem_ker_krylovMat_iff]
        intro j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        rw [Fin.val_zero, pow_zero, Matrix.mul_one]
        ext i
        have hi := congrFun hv i
        simp only [W₀, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Function.comp_apply, Pi.zero_apply] at hi ⊢
        rw [← hi]
        exact (Fintype.sum_equiv eIdx _ _ fun l ↦ by simp).symm
      rw [hker, Submodule.mem_bot] at hv'
      ext l
      have hl := congrFun hv' (eIdx l)
      simpa using hl
    have hstep : Module.finrank K (SlRaisKer K W X) = Module.finrank K (SlRaisKer K W₀ X₀) :=
      (slRaisKerReindexEquiv W X eIdx.symm).symm.finrank_eq
    rw [hstep, finrank_slRaisKer_of_ker_mulVecLin_eq_bot (by omega) (by omega)
      (Nat.cast_ne_zero.mpr (by omega)) W₀ X₀ hkerW₀]
    have hle : (k - 1) ^ 2 ≤ k * (k - 1) := by
      rw [sq]; exact Nat.mul_le_mul_right (k - 1) (by omega)
    zify [hle, show 1 ≤ k by omega]
    ring
  | succ d ih =>
    let m := k * d + (k - 1)
    let eIdx : Fin (k + m) ≃ Fin (k * (d + 1) + (k - 1)) := finCongr (by ring)
    let W₀ : Matrix (Fin k) (Fin (k + m)) K := W.submatrix id eIdx
    let X₀ : Matrix (Fin (k + m)) (Fin (k + m)) K := X.submatrix eIdx eIdx
    have hker₀ : LinearMap.ker (krylovMat (d + 2) W₀ X₀).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hpow : ∀ r, X₀ ^ r = (X ^ r).submatrix eIdx eIdx := by
        intro r; induction r with
        | zero => ext a b; simp [Matrix.one_apply]
        | succ r ihr =>
          rw [pow_succ, pow_succ, ihr]; ext a b
          simp only [X₀, Matrix.mul_apply, Matrix.submatrix_apply]
          exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
      have hv' : v ∘ eIdx.symm ∈ LinearMap.ker (krylovMat (d + 2) W X).mulVecLin := by
        rw [mem_ker_krylovMat_iff]
        intro j
        have hj := (mem_ker_krylovMat_iff W₀ X₀ v).mp hv j
        rw [hpow] at hj
        ext i
        have hi := congrFun hj i
        simp only [W₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
          id_eq, Function.comp_apply, Pi.zero_apply] at hi ⊢
        rw [← hi]
        refine (Fintype.sum_equiv eIdx _ _ fun l ↦ ?_).symm
        congr 1
        exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
      rw [hker, Submodule.mem_bot] at hv'
      ext l
      have hl := congrFun hv' (eIdx l)
      simpa using hl
    -- Prove rows of `W₀` are linearly independent by counting independent row relations.
    have hW₀_li : LinearIndependent K (fun i : Fin k ↦ W₀ i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hc_ne
      have hex : ∃ i₀ : Fin k, c i₀ ≠ 0 := by
        by_contra hall
        apply hc_ne
        intro i
        by_contra hi
        exact hall ⟨i, hi⟩
      obtain ⟨i₀, hi₀⟩ := hex
      let ψ : (Fin (d + 2) × Fin k → K) →ₗ[K] (Fin (d + 2) → K) :=
        { toFun := fun y r ↦ ∑ i : Fin k, c i * y (r, i)
          map_add' := fun y₁ y₂ ↦ by
            ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a y ↦ by
            ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring }
      have hψ_surj : Function.Surjective ψ := by
        intro z
        refine ⟨fun p ↦ if p.2 = i₀ then z p.1 / c i₀ else 0, ?_⟩
        ext r
        change ∑ i : Fin k, c i * (if i = i₀ then z r / c i₀ else 0) = z r
        rw [Finset.sum_eq_single i₀]
        · simp [mul_div_cancel₀ _ hi₀]
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrange_le : LinearMap.range (krylovMat (d + 2) W₀ X₀).mulVecLin ≤ LinearMap.ker ψ := by
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker]
        ext r
        change ∑ i : Fin k, c i * ((W₀ * X₀ ^ r.val) *ᵥ v) i = 0
        have h1 : ∑ i : Fin k, c i * ((W₀ * X₀ ^ r.val) *ᵥ v) i =
            ∑ l : Fin (k + m), (∑ i : Fin k, c i * W₀ i l) * (X₀ ^ r.val *ᵥ v) l := by
          let u : Fin (k + m) → K := X₀ ^ r.val *ᵥ v
          have hmv : (W₀ * X₀ ^ r.val) *ᵥ v = W₀ *ᵥ u :=
            (Matrix.mulVec_mulVec v W₀ (X₀ ^ r.val)).symm
          rw [hmv]
          change ∑ i : Fin k, c i * (W₀ *ᵥ u) i =
            ∑ l : Fin (k + m), (∑ i : Fin k, c i * W₀ i l) * u l
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        rw [h1]
        apply Finset.sum_eq_zero
        intro l _
        have hl := congrFun hc l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
        rw [hl, zero_mul]
      have hdim_range : Module.finrank K (LinearMap.range (krylovMat (d + 2) W₀ X₀).mulVecLin) =
          k + m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (krylovMat (d + 2) W₀ X₀).mulVecLin
        rw [hker₀, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
        exact hrn
      have hdim_kerψ : Module.finrank K (LinearMap.ker ψ) + (d + 2) = (d + 2) * k := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ
        rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_pi, Fintype.card_fin,
          Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrn
        omega
      have hle := Submodule.finrank_mono hrange_le
      rw [hdim_range] at hle
      have hkm_eq : k + m + 1 = (d + 2) * k := by
        have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
        calc k + m + 1 = k + k * d + (k - 1 + 1) := by dsimp only [m]; omega
          _ = (d + 2) * k := by rw [hsub]; ring
      omega
    obtain ⟨P, hPunit, hWP⟩ := exists_inv_mul_eq_stepW W₀ hW₀_li
    let X₁ : Matrix (Fin (k + m)) (Fin (k + m)) K := P * X₀ * P⁻¹
    let Xb : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) K :=
      X₁.submatrix finSumFinEquiv finSumFinEquiv
    have hX₁_eq : X₁ = (Matrix.fromBlocks Xb.toBlocks₁₁ Xb.toBlocks₁₂ Xb.toBlocks₂₁
        Xb.toBlocks₂₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      rw [Matrix.fromBlocks_toBlocks]
      ext a b; simp [Xb]
    have hker₁ : LinearMap.ker (krylovMat (d + 1) Xb.toBlocks₁₂ Xb.toBlocks₂₂).mulVecLin = ⊥ := by
      have h1 := (kerKrylovMatConjEquiv (d := d + 2) W₀ X₀ P hPunit).finrank_eq
      rw [hWP, hker₀, finrank_bot] at h1
      have h2 := (kerKrylovMatBlockStepEquiv (d := d + 1) Xb.toBlocks₁₁ Xb.toBlocks₁₂
        Xb.toBlocks₂₁ Xb.toBlocks₂₂).finrank_eq
      rw [← hX₁_eq] at h2
      have h0 : Module.finrank K
          (LinearMap.ker (krylovMat (d + 1) Xb.toBlocks₁₂ Xb.toBlocks₂₂).mulVecLin) = 0 := by
        rw [← h2, ← h1]
      exact Submodule.finrank_eq_zero.mp h0
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [m]; omega)
    have hkm_ne : ((k + m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [m]; omega)
    have hstep1 : Module.finrank K (SlRaisKer K W X) = Module.finrank K (SlRaisKer K W₀ X₀) :=
      (slRaisKerReindexEquiv W X eIdx.symm).symm.finrank_eq
    have hstep2 : Module.finrank K (SlRaisKer K W₀ X₀) =
        Module.finrank K (SlRaisKer K ((blockProj K k m).submatrix id finSumFinEquiv.symm) X₁) := by
      have h := (slRaisKerConjEquiv W₀ X₀ P hPunit).finrank_eq
      rwa [hWP] at h
    have hstep3 : Module.finrank K
          (SlRaisKer K ((blockProj K k m).submatrix id finSumFinEquiv.symm) X₁) =
        Module.finrank K (SlRaisKer K (blockProj K k m)
          (Matrix.fromBlocks Xb.toBlocks₁₁ Xb.toBlocks₁₂ Xb.toBlocks₂₁ Xb.toBlocks₂₂)) := by
      rw [hX₁_eq]
      exact (slRaisKerReindexEquiv (blockProj K k m) _ finSumFinEquiv).finrank_eq
    have hstep4 : Module.finrank K (SlRaisKer K (blockProj K k m)
          (Matrix.fromBlocks Xb.toBlocks₁₁ Xb.toBlocks₁₂ Xb.toBlocks₂₁ Xb.toBlocks₂₂)) =
        Module.finrank K (SlRaisKer K Xb.toBlocks₁₂ Xb.toBlocks₂₂) :=
      (slRaisKerBlockStepEquivGen hm_ne hkm_ne _ _ _ _).finrank_eq
    rw [hstep1, hstep2, hstep3, hstep4]
    exact ih Xb.toBlocks₁₂ Xb.toBlocks₂₂ hker₁

end UniformDimensions

end PaperLib.SemidirectKronecker
