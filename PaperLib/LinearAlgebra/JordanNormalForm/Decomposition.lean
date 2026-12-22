/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Jordan Normal Form Existence, Uniqueness, and Spectral Criteria

This module establishes the kernel-dimension calculus, uniqueness up to block permutation,
single-block characterizations, upper-triangular superdiagonal criteria (with specialization to
`Polynomial.aeval`), and existence of the Jordan normal form over algebraically closed fields:

1. **Kernel dimensions of Jordan blocks and block-diagonal matrices**: exact formula
   `Matrix.finrank_ker_upperJordanBlock_sub_pow` (`if μ = ν then min m r else 0`), block-additive
   reduction `Matrix.finrank_ker_sigmaBlockDiag`, and
   `Matrix.finrank_ker_jordanNormalMatrix_sub_pow` together with
   `Matrix.finrank_ker_jordanNormalMatrix_sub` and `Matrix.hasEigenvalue_jordanNormalMatrix_iff`
   when all block sizes are positive.
2. **Uniqueness and single-block characterizations**:
   `Matrix.isSimilar_jordanNormalMatrix_iff_exists_equiv` (uniqueness up to block permutation via
   successive differences of kernel dimensions), `Matrix.isSimilar_upperJordanBlock_iff`, and
   `Matrix.isSimilar_jordanNormalMatrix_upperJordanBlock_iff`.
3. **Upper-triangular superdiagonal criteria**: for any upper-triangular `n × n` matrix `M` with
   constant diagonal `c` and constant first superdiagonal `d`, vanishing of `d` (for `2 ≤ n`)
   forces `2 ≤ finrank K (ker (M - c I))` and non-similarity to any single Jordan block, while
   `d ≠ 0` forces similarity to `Matrix.upperJordanBlock n c` (for all `n : ℕ`, including
   `n = 0, 1`). Specializing to `Polynomial.aeval (upperJordanBlock n lam) p` (`2 ≤ n`) yields
   exact `derivative` criteria valid in all characteristics.
4. **Existence of Jordan normal form**:
   `Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top` for split operators
   over arbitrary fields and `Matrix.exists_isSimilar_jordanNormalMatrix` over algebraically closed
   fields.
5. **Nontrivial low-dimensional witnesses**: `Fin 3` nilpotent blocks `[3]` vs `[2, 1]` sharing
   characteristic polynomial, trace, and determinant yet failing similarity, `Fin 2` polynomial
   evaluations over `ℚ`, and positive-characteristic `ZMod 2` witnesses separating `X ^ 2` from
   `X ^ 3`.

## Main declarations

* `Matrix.finrank_ker_upperJordanBlock_sub_pow`, `Matrix.finrank_ker_sigmaBlockDiag`,
  `Matrix.finrank_ker_jordanNormalMatrix_sub_pow`, `Matrix.finrank_ker_jordanNormalMatrix_sub`,
  `Matrix.hasEigenvalue_jordanNormalMatrix_iff`.
* `Matrix.isSimilar_jordanNormalMatrix_iff_exists_equiv`, `Matrix.isSimilar_upperJordanBlock_iff`,
  `Matrix.isSimilar_jordanNormalMatrix_upperJordanBlock_iff`,
  `Matrix.not_isSimilar_jordanNormalMatrix_upperJordanBlock_of_two_le`.
* `Matrix.two_le_finrank_ker_sub_of_superdiag_eq_zero`,
  `Matrix.not_isSimilar_upperJordanBlock_of_superdiag_eq_zero`,
  `Matrix.finrank_ker_sub_eq_one_of_superdiag_ne_zero`,
  `Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero`,
  `Matrix.two_le_finrank_ker_aeval_upperJordanBlock_iff`,
  `Matrix.isSimilar_aeval_upperJordanBlock_iff`.
* `Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top`,
  `Matrix.exists_isSimilar_jordanNormalMatrix`.
* `Matrix.not_isSimilar_jordanNormalMatrix_fin_three_witness`,
  `Matrix.isSimilar_aeval_upperJordanBlock_rat_fin_two_witness`,
  `Matrix.not_isSimilar_aeval_upperJordanBlock_rat_fin_two_witness`,
  `Matrix.not_isSimilar_aeval_upperJordanBlock_zmod_two_witness`,
  `Matrix.isSimilar_aeval_upperJordanBlock_zmod_two_witness`.

## References

* Shubhodip Mondal, *Surjectivity of maps induced on matrices by polynomials and entire
  functions*, arXiv:1503.04209 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Polynomial

namespace Matrix

/-! ### 1. Kernel dimensions of Jordan blocks and block-diagonal matrices -/

section KernelDimensions

variable {K : Type*} [Field K]

private noncomputable def shiftPowKerEquiv (r m : ℕ) :
    LinearMap.ker (((TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K) ^ m).mulVecLin) ≃ₗ[K]
      (Fin (min m r) → K) where
  toFun v k := v.val ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right m r)⟩
  invFun w :=
    ⟨fun j ↦ if h : (j : ℕ) < min m r then w ⟨j.val, h⟩ else 0, by
      rw [LinearMap.mem_ker]
      ext i
      rw [Matrix.mulVecLin_apply, PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply,
        Pi.zero_apply]
      split_ifs with hi hmin
      · dsimp only at hmin
        have hle : min m r ≤ (i : ℕ) + m := (min_le_left m r).trans (Nat.le_add_left m i)
        omega
      · rfl
      · rfl⟩
  left_inv v := by
    ext j
    have hv := LinearMap.mem_ker.mp v.property
    rw [Matrix.mulVecLin_apply] at hv
    dsimp only
    split_ifs with hj
    · rfl
    · have hmj : m ≤ (j : ℕ) := by
        have hjr : (j : ℕ) < r := j.isLt
        omega
      have hhi : (j : ℕ) - m + m = j := Nat.sub_add_cancel hmj
      have hi_lt : (j : ℕ) - m < r := by omega
      have hmul := congrFun hv ⟨(j : ℕ) - m, hi_lt⟩
      rw [PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply, Pi.zero_apply] at hmul
      have hij : (⟨(j : ℕ) - m, hi_lt⟩ : Fin r).val + m < r := by
        dsimp only
        omega
      simp only [hij, ↓reduceDIte] at hmul
      have hfin : (⟨(⟨(j : ℕ) - m, hi_lt⟩ : Fin r).val + m, hij⟩ : Fin r) = j := Fin.ext hhi
      rw [hfin] at hmul
      exact hmul.symm
  right_inv w := by
    ext k
    simp [k.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact dimension of `ker (((upperJordanBlock r μ - algebraMap K _ ν) ^ m).mulVecLin)`: it is
`min m r` when `μ = ν` and `0` otherwise. -/
theorem finrank_ker_upperJordanBlock_sub_pow [DecidableEq K] (r : ℕ) (μ ν : K) (m : ℕ) :
    Module.finrank K (LinearMap.ker (((upperJordanBlock r μ -
        algebraMap K (Matrix (Fin r) (Fin r) K) ν) ^ m).mulVecLin)) =
      if μ = ν then min m r else 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), upperJordanBlock_sub_algebraMap]
    exact (shiftPowKerEquiv (K := K) r m).finrank_eq.trans (Module.finrank_fin_fun K)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hμν)]
    have hunit : IsUnit ((upperJordanBlock r μ -
        algebraMap K (Matrix (Fin r) (Fin r) K) ν) ^ m) :=
      (isUnit_upperJordanBlock_sub_of_ne r hμν).pow m
    have hinj : Function.Injective (((upperJordanBlock r μ -
        algebraMap K (Matrix (Fin r) (Fin r) K) ν) ^ m).mulVecLin) :=
      Matrix.mulVec_injective_of_isUnit hunit
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]

/-- The kernel dimension of `Matrix.sigmaBlockDiag r hsum B` splits as the sum of the kernel
dimensions of the blocks `B i`. -/
theorem finrank_ker_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K) :
    Module.finrank K (LinearMap.ker (sigmaBlockDiag r hsum B).mulVecLin) =
      ∑ i, Module.finrank K (LinearMap.ker (B i).mulVecLin) := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let Φ : (Fin n → K) ≃ₗ[K] (∀ i : Fin p, Fin (r i) → K) :=
    { toFun := fun v i j ↦ v (e ⟨i, j⟩)
      invFun := fun w a ↦ w (e.symm a).1 (e.symm a).2
      left_inv := fun v ↦ funext fun a ↦ by
        obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
        dsimp only
        rw [e.symm_apply_apply]
      right_inv := fun w ↦ funext fun i ↦ funext fun j ↦ by
        dsimp only
        rw [e.symm_apply_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmul (v : Fin n → K) (i : Fin p) (j : Fin (r i)) :
      Φ ((sigmaBlockDiag r hsum B).mulVecLin v) i j = (B i).mulVecLin (Φ v i) j := by
    change ((sigmaBlockDiag r hsum B) *ᵥ v) (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩)) =
      (B i *ᵥ (fun j' ↦ v (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)))) j
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)) *
          v (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)) =
        B i j j' * v (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩))
      rw [sigmaBlockDiag_apply_same]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i', j'⟩)) *
          v (Fin.cast hsum (finSigmaFinEquiv ⟨i', j'⟩)) = 0
      rw [sigmaBlockDiag_apply_ne r hsum B hi'.symm, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  let Ψ : LinearMap.ker (sigmaBlockDiag r hsum B).mulVecLin ≃ₗ[K]
      ∀ i : Fin p, LinearMap.ker (B i).mulVecLin :=
    { toFun := fun v i ↦ ⟨Φ v.val i, by
        rw [LinearMap.mem_ker]
        ext j
        rw [← hmul v.val i j]
        have hv := LinearMap.mem_ker.mp v.property
        rw [hv]
        rfl⟩
      invFun := fun w ↦ ⟨Φ.symm (fun i ↦ (w i).val), by
        rw [LinearMap.mem_ker]
        apply Φ.injective
        ext i j
        rw [hmul, Φ.apply_symm_apply]
        have hw := LinearMap.mem_ker.mp (w i).property
        rw [hw]
        rfl⟩
      left_inv := fun v ↦ Subtype.ext (Φ.symm_apply_apply v.val)
      right_inv := fun w ↦ funext fun i ↦ Subtype.ext (by
        change Φ (Φ.symm fun k ↦ (w k).val) i = (w i).val
        rw [Φ.apply_symm_apply])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [Ψ.finrank_eq, Module.finrank_pi_fintype]

/-- Kernel dimension formula for
`((jordanNormalMatrix r μ hsum - algebraMap K _ ν) ^ m).mulVecLin`. -/
theorem finrank_ker_jordanNormalMatrix_sub_pow {p n : ℕ} [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (ν : K) (m : ℕ) :
    Module.finrank K (LinearMap.ker (((jordanNormalMatrix r μ hsum -
        algebraMap K (Matrix (Fin n) (Fin n) K) ν) ^ m).mulVecLin)) =
      ∑ i with μ i = ν, min m (r i) := by
  have hmat :
      (jordanNormalMatrix r μ hsum - algebraMap K (Matrix (Fin n) (Fin n) K) ν) ^ m =
        sigmaBlockDiag r hsum
          (fun i ↦ (upperJordanBlock (r i) (μ i) -
            algebraMap K (Matrix (Fin (r i)) (Fin (r i)) K) ν) ^ m) := by
    rw [jordanNormalMatrix_def, ← sigmaBlockDiag_algebraMap r hsum ν, ← sigmaBlockDiag_sub,
      ← sigmaBlockDiag_pow]
    rfl
  rw [hmat, finrank_ker_sigmaBlockDiag]
  simp_rw [finrank_ker_upperJordanBlock_sub_pow, Finset.sum_filter]

/-- When every Jordan block has positive size, the geometric multiplicity of `ν` in
`Matrix.jordanNormalMatrix r μ hsum` equals the number of blocks with eigenvalue `ν`. -/
theorem finrank_ker_jordanNormalMatrix_sub {p n : ℕ} [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) (ν : K) :
    Module.finrank K (LinearMap.ker ((jordanNormalMatrix r μ hsum -
        algebraMap K (Matrix (Fin n) (Fin n) K) ν).mulVecLin)) =
      #{i | μ i = ν} := by
  have h1 := finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν 1
  rw [pow_one] at h1
  rw [h1, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hri : 0 < r i := hr i
  omega

/-- When every Jordan block has positive size, `ν` is an eigenvalue of
`Matrix.jordanNormalMatrix r μ hsum` if and only if `ν = μ i` for some block `i`. -/
theorem hasEigenvalue_jordanNormalMatrix_iff {p n : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) (ν : K) :
    Module.End.HasEigenvalue (jordanNormalMatrix r μ hsum).mulVecLin ν ↔ ∃ i, μ i = ν := by
  classical
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  have hsub :
      (jordanNormalMatrix r μ hsum).mulVecLin - ν • 1 =
        (jordanNormalMatrix r μ hsum - algebraMap K (Matrix (Fin n) (Fin n) K) ν).mulVecLin := by
    ext v i
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hsub]
  have hpos :
      LinearMap.ker ((jordanNormalMatrix r μ hsum -
          algebraMap K (Matrix (Fin n) (Fin n) K) ν).mulVecLin) ≠ ⊥ ↔
        0 < Module.finrank K (LinearMap.ker ((jordanNormalMatrix r μ hsum -
          algebraMap K (Matrix (Fin n) (Fin n) K) ν).mulVecLin)) := by
    rw [ne_eq, ← Submodule.finrank_eq_zero (R := K)]
    exact Nat.pos_iff_ne_zero.symm
  rw [hpos, finrank_ker_jordanNormalMatrix_sub r μ hsum hr ν, Finset.card_pos]
  simp [Finset.Nonempty]

end KernelDimensions

/-! ### 2. Uniqueness up to permutation and single-block characterizations -/

section UniquenessAndSingleBlock

variable {K : Type*} [Field K]

/-- **Uniqueness of the Jordan normal form up to block permutation.** Two Jordan normal matrices
with positive block sizes are similar if and only if there is a bijection of block indices
preserving both block sizes and eigenvalues. -/
theorem isSimilar_jordanNormalMatrix_iff_exists_equiv {p₁ p₂ n : ℕ}
    {r₁ : Fin p₁ → ℕ} {r₂ : Fin p₂ → ℕ} {μ₁ : Fin p₁ → K} {μ₂ : Fin p₂ → K}
    (hsum₁ : ∑ i, r₁ i = n) (hsum₂ : ∑ j, r₂ j = n)
    (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ j, 0 < r₂ j) :
    IsSimilar (jordanNormalMatrix r₁ μ₁ hsum₁) (jordanNormalMatrix r₂ μ₂ hsum₂) ↔
      ∃ e : Fin p₁ ≃ Fin p₂, ∀ i, r₂ (e i) = r₁ i ∧ μ₂ (e i) = μ₁ i := by
  classical
  constructor
  · intro hsim
    have hker (ν : K) (m : ℕ) :
        ∑ i with μ₁ i = ν, min m (r₁ i) = ∑ j with μ₂ j = ν, min m (r₂ j) := by
      have heq := hsim.finrank_ker_sub_pow_eq ν m
      rwa [finrank_ker_jordanNormalMatrix_sub_pow r₁ μ₁ hsum₁ ν m,
        finrank_ker_jordanNormalMatrix_sub_pow r₂ μ₂ hsum₂ ν m] at heq
    have hcount_gt (ν : K) (k : ℕ) :
        #{i | μ₁ i = ν ∧ k < r₁ i} = #{j | μ₂ j = ν ∧ k < r₂ j} := by
      have hdiff {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → K) :
          ∑ i with μ i = ν, min (k + 1) (r i) =
            ∑ i with μ i = ν, min k (r i) + #{i | μ i = ν ∧ k < r i} := by
        rw [Finset.card_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hμ : μ i = ν <;> by_cases hk : k < r i <;> simp [hμ, hk] <;> omega
      have h1 := hdiff r₁ μ₁
      have h2 := hdiff r₂ μ₂
      rw [hker ν (k + 1), hker ν k] at h1
      omega
    have hcount_succ (ν : K) (k : ℕ) :
        #{i | μ₁ i = ν ∧ r₁ i = k + 1} = #{j | μ₂ j = ν ∧ r₂ j = k + 1} := by
      have hsplit {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → K) :
          #{i | μ i = ν ∧ k < r i} =
            #{i | μ i = ν ∧ r i = k + 1} + #{i | μ i = ν ∧ k + 1 < r i} := by
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hμ : μ i = ν <;> by_cases h1 : k < r i <;> by_cases h2 : r i = k + 1 <;>
          by_cases h3 : k + 1 < r i <;> simp [hμ, h1, h2, h3] <;> omega
      have h1 := hsplit r₁ μ₁
      have h2 := hsplit r₂ μ₂
      rw [hcount_gt ν k, hcount_gt ν (k + 1)] at h1
      omega
    have hcard (a : ℕ × K) :
        Fintype.card {i : Fin p₁ // (r₁ i, μ₁ i) = a} =
          Fintype.card {j : Fin p₂ // (r₂ j, μ₂ j) = a} := by
      rcases a with ⟨m, ν⟩
      rw [Fintype.card_subtype, Fintype.card_subtype]
      rcases m with _ | k
      · simp only [Prod.mk.injEq, and_comm]
        have h1 : Finset.univ.filter (fun i : Fin p₁ ↦ μ₁ i = ν ∧ r₁ i = 0) = ∅ := by
          ext i; simp [(hr₁ i).ne']
        have h2 : Finset.univ.filter (fun j : Fin p₂ ↦ μ₂ j = ν ∧ r₂ j = 0) = ∅ := by
          ext j; simp [(hr₂ j).ne']
        rw [h1, h2]
        rfl
      · simpa only [Prod.mk.injEq, and_comm] using hcount_succ ν k
    refine ⟨Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hcard a), fun i ↦ ?_⟩
    have hfib := Equiv.ofFiberEquiv_map (fun a ↦ Fintype.equivOfCardEq (hcard a)) i
    exact Prod.ext_iff.mp hfib
  · rintro ⟨e, he⟩
    exact isSimilar_jordanNormalMatrix_equiv hsum₁ hsum₂ e (fun i ↦ (he i).1) (fun i ↦ (he i).2)

/-- **Single Jordan block characterization.** For `0 < n`, an `n × n` matrix `A` is similar to
`Matrix.upperJordanBlock n μ` if and only if `(A - algebraMap K _ μ) ^ n = 0` and
`finrank K (ker ((A - algebraMap K _ μ).mulVecLin)) = 1`. -/
theorem isSimilar_upperJordanBlock_iff {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K)
    (μ : K) :
    IsSimilar A (upperJordanBlock n μ) ↔
      (A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ n = 0 ∧
        Module.finrank K
          (LinearMap.ker ((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ).mulVecLin)) = 1 := by
  classical
  constructor
  · intro hsim
    refine ⟨?_, ?_⟩
    · have hpow : IsSimilar ((A - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ n) 0 := by
        have hsub := (hsim.sub_algebraMap μ).pow n
        rwa [upperJordanBlock_sub_algebraMap,
          PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero] at hsub
      exact hpow.eq_zero_of_isSimilar_zero
    · have heq := hsim.finrank_ker_sub_pow_eq μ 1
      rw [finrank_ker_upperJordanBlock_sub_pow] at heq
      rw [pow_one] at heq
      simp only [↓reduceIte] at heq
      rw [heq]
      omega
  · rintro ⟨hpow, hker⟩
    let f : Module.End K (Fin n → K) :=
      (A - algebraMap K (Matrix (Fin n) (Fin n) K) μ).mulVecLin
    have hf_nil : IsNilpotent f :=
      ⟨n, by
        dsimp only [f]
        rw [← Matrix.mulVecLin_pow, hpow, Matrix.mulVecLin_zero]⟩
    obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hf_nil
    have hcard : Fintype.card ι = 1 := by
      have h1 := c.finrank_ker_pow 1
      rw [pow_one] at h1
      have hmin : ∑ i : ι, min 1 (c.len i) = Fintype.card ι := by
        rw [← Finset.card_univ, Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlen_pos := c.len_pos i
        omega
      rw [hmin] at h1
      exact h1.symm.trans hker
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
    have hlen : c.len i₀ = n := by
      have hdim := c.finrank_eq_sum_len
      rw [Module.finrank_fin_fun, Finset.sum_eq_single i₀] at hdim
      · exact hdim.symm
      · intro i _ hi
        exact absurd (hi₀ i) hi
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i₀))
    let g : Module.End K (Fin n → K) :=
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K).mulVecLin
    have hg_nil : IsNilpotent g :=
      ⟨n, by
        dsimp only [g]
        rw [← Matrix.mulVecLin_pow, PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero,
          Matrix.mulVecLin_zero]⟩
    have hkers (k : ℕ) :
        Module.finrank K (LinearMap.ker (f ^ k)) = Module.finrank K (LinearMap.ker (g ^ k)) := by
      rw [c.finrank_ker_pow k, Finset.sum_eq_single i₀]
      · rw [hlen]
        have hgk : g ^ k =
            ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) ^ k).mulVecLin :=
          (Matrix.mulVecLin_pow _ k).symm
        rw [hgk]
        have heq := finrank_ker_upperJordanBlock_sub_pow (K := K) n μ μ k
        rw [upperJordanBlock_sub_algebraMap, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at heq
        exact heq.symm
      · intro i _ hi
        exact absurd (hi₀ i) hi
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i₀))
    obtain ⟨e, he⟩ := (Module.End.exists_linearEquiv_conj_eq_iff hf_nil hg_nil).mpr hkers
    refine IsSimilar.linearEquiv_conj.mpr ⟨e, ?_⟩
    have hf_sub : f = A.mulVecLin - μ • 1 := by
      ext v i
      simp [f, Algebra.algebraMap_eq_smul_one]
    have hconj_sub : e.conj (A.mulVecLin - μ • 1) = e.conj A.mulVecLin - μ • 1 := by
      ext v
      simp
    rw [hf_sub, hconj_sub] at he
    apply LinearMap.ext
    intro v
    ext i
    have hv := LinearMap.congr_fun he v
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hv
    have hv' := congrFun hv i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_iff_eq_add] at hv'
    rw [hv', upperJordanBlock_def]
    have hgv : g v i = (TauCeti.superdiagonalShift n *ᵥ v) i := rfl
    rw [hgv]
    simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Pi.add_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal]
    ring

/-- A Jordan normal matrix with positive block sizes is similar to a single upper Jordan block
`Matrix.upperJordanBlock n μ` if and only if `p = 1` and its sole eigenvalue is `μ`. -/
theorem isSimilar_jordanNormalMatrix_upperJordanBlock_iff {p n : ℕ} (hn : 0 < n)
    (r : Fin p → ℕ) (lam : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) (μ : K) :
    IsSimilar (jordanNormalMatrix r lam hsum) (upperJordanBlock n μ) ↔
      p = 1 ∧ ∀ i, μ = lam i := by
  have h1 : upperJordanBlock n μ =
      jordanNormalMatrix (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ μ)
        (Fin.sum_univ_one (fun _ : Fin 1 ↦ n)) := by
    rw [jordanNormalMatrix_fin_one]
  rw [h1, isSimilar_jordanNormalMatrix_iff_exists_equiv hsum
    (Fin.sum_univ_one (fun _ : Fin 1 ↦ n)) hr (fun _ ↦ hn)]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨Fintype.card_fin p ▸ Fintype.card_fin 1 ▸ Fintype.card_congr e, fun i ↦ (he i).2⟩
  · rintro ⟨hp, hμ⟩
    subst hp
    refine ⟨Equiv.refl (Fin 1), fun i ↦ ⟨?_, hμ i⟩⟩
    have hsum' : r 0 = n := by simpa using hsum
    fin_cases i
    exact hsum'.symm

/-- A Jordan normal matrix with at least two nonempty blocks (`2 ≤ p`) is never similar to a
single upper Jordan block. -/
theorem not_isSimilar_jordanNormalMatrix_upperJordanBlock_of_two_le {p n : ℕ} (hp : 2 ≤ p)
    (hn : 0 < n) (r : Fin p → ℕ) (lam : Fin p → K) (hsum : ∑ i, r i = n)
    (hr : ∀ i, 0 < r i) (μ : K) :
    ¬ IsSimilar (jordanNormalMatrix r lam hsum) (upperJordanBlock n μ) := by
  rw [isSimilar_jordanNormalMatrix_upperJordanBlock_iff hn r lam hsum hr μ]
  omega

end UniquenessAndSingleBlock

/-! ### 3. Upper-triangular superdiagonal criterion and polynomial specialization -/

section SuperdiagonalCriterion

variable {K : Type*} [Field K]

/-- If an upper-triangular `n × n` matrix `M` (`2 ≤ n`) has constant diagonal `c` and zero first
superdiagonal (`d = 0`), then `ker ((M - c I).mulVecLin)` has dimension at least `2`. -/
theorem two_le_finrank_ker_sub_of_superdiag_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) K) (htri : M.IsUpperTriangular)
    (c d : K) (hdiag : ∀ i, M i i = c)
    (hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = d) (hd : d = 0) :
    2 ≤ Module.finrank K
      (LinearMap.ker ((M - algebraMap K (Matrix (Fin n) (Fin n) K) c).mulVecLin)) := by
  let e₀ : Fin n → K := Pi.single ⟨0, by omega⟩ 1
  let e₁ : Fin n → K := Pi.single ⟨1, by omega⟩ 1
  let N := M - algebraMap K (Matrix (Fin n) (Fin n) K) c
  have hNtri : N.IsUpperTriangular := by
    rw [show N = M - Matrix.diagonal (fun _ : Fin n ↦ c) by rfl]
    exact htri.sub (Matrix.blockTriangular_diagonal _)
  have hNdiag : ∀ i, N i i = 0 := fun i ↦ by
    simp [N, hdiag i, Matrix.algebraMap_matrix_apply]
  have he₀ : e₀ ∈ LinearMap.ker N.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, hNdiag]
    · exact hNtri (Fin.lt_def.mpr hipos)
  have he₁ : e₁ ∈ LinearMap.ker N.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    rcases lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi_gt
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi]
      simp only [N, Matrix.sub_apply, Matrix.algebraMap_matrix_apply]
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), sub_zero,
        hsuper ⟨0, by omega⟩ ⟨1, by omega⟩ rfl, hd]
    · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi, hNdiag]
    · exact hNtri (Fin.lt_def.mpr hi_gt)
  let v : Fin 2 → Fin n → K := ![e₀, e₁]
  have hv_mem : ∀ k : Fin 2, v k ∈ LinearMap.ker N.mulVecLin := by
    intro k
    fin_cases k
    · exact he₀
    · exact he₁
  have hv_ind : LinearIndependent K v := by
    refine Fintype.linearIndependent_iff.mpr fun a ha k ↦ ?_
    have h0 := congrFun ha ⟨0, by omega⟩
    have h1 := congrFun ha ⟨1, by omega⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, e₀, e₁, Pi.single_apply] at h0 h1
    fin_cases k
    · simpa using h0
    · simpa using h1
  have hle : Submodule.span K (Set.range v) ≤ LinearMap.ker N.mulVecLin :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_mem)
  have hdim := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hv_ind, Fintype.card_fin] at hdim

/-- If an upper-triangular `n × n` matrix `M` (`2 ≤ n`) has constant diagonal `c` and zero first
superdiagonal (`d = 0`), then `M` is not similar to `Matrix.upperJordanBlock n t` for any `t`. -/
theorem not_isSimilar_upperJordanBlock_of_superdiag_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) K) (htri : M.IsUpperTriangular)
    (c d : K) (hdiag : ∀ i, M i i = c)
    (hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = d) (hd : d = 0) (t : K) :
    ¬ IsSimilar M (upperJordanBlock n t) := by
  classical
  intro hsim
  have h2 := two_le_finrank_ker_sub_of_superdiag_eq_zero hn M htri c d hdiag hsuper hd
  have heq := hsim.finrank_ker_sub_pow_eq c 1
  rw [finrank_ker_upperJordanBlock_sub_pow] at heq
  rw [pow_one] at heq
  rw [heq] at h2
  split_ifs at h2 <;> omega

/-- If an upper-triangular `n × n` matrix `M` (`0 < n`) has constant diagonal `c` and nonzero
first superdiagonal (`d ≠ 0`), then `ker ((M - c I).mulVecLin)` is 1-dimensional. -/
theorem finrank_ker_sub_eq_one_of_superdiag_ne_zero {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) K) (htri : M.IsUpperTriangular)
    (c d : K) (hdiag : ∀ i, M i i = c)
    (hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = d) (hd : d ≠ 0) :
    Module.finrank K
        (LinearMap.ker ((M - algebraMap K (Matrix (Fin n) (Fin n) K) c).mulVecLin)) =
      1 := by
  let N := M - algebraMap K (Matrix (Fin n) (Fin n) K) c
  have hNtri : N.IsUpperTriangular := by
    rw [show N = M - Matrix.diagonal (fun _ : Fin n ↦ c) by rfl]
    exact htri.sub (Matrix.blockTriangular_diagonal _)
  have hNdiag : ∀ i, N i i = 0 := fun i ↦ by
    simp [N, hdiag i, Matrix.algebraMap_matrix_apply]
  have hNsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → N i j = d := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [N, hsuper i j hij, Matrix.algebraMap_matrix_apply, hne]
  let e₀ : Fin n → K := Pi.single ⟨0, hn⟩ 1
  have he₀ : e₀ ∈ LinearMap.ker N.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [hi, hNdiag]
    · exact hNtri (Fin.lt_def.mpr hipos)
  have hker_eq : LinearMap.ker N.mulVecLin = K ∙ e₀ := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hv_down : ∀ k : ℕ, ∀ j : Fin n, n - 1 - (j : ℕ) = k →
          0 < (j : ℕ) → v j = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro j hk hjpos
          have hi_lt : (j : ℕ) - 1 < n := by omega
          let i : Fin n := ⟨(j : ℕ) - 1, hi_lt⟩
          have hrow := congrFun hv i
          rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
          rw [Finset.sum_eq_single j] at hrow
          · have hij : (j : ℕ) = (i : ℕ) + 1 := by dsimp [i]; omega
            rw [hNsuper i j hij] at hrow
            exact (mul_eq_zero.mp hrow).resolve_left hd
          · intro l _ hl
            rcases lt_trichotomy l i with hli | rfl | hil
            · rw [hNtri hli, zero_mul]
            · rw [hNdiag i, zero_mul]
            · rw [Fin.lt_def] at hil
              dsimp only [i] at hil
              have hlj : (j : ℕ) < (l : ℕ) := by
                have hne : (l : ℕ) ≠ (j : ℕ) := fun heq ↦ hl (Fin.ext heq)
                omega
              have hlt_k : n - 1 - (l : ℕ) < k := by
                have := l.isLt
                omega
              rw [ih (n - 1 - (l : ℕ)) hlt_k l rfl (by omega), mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j))
      have hv_eq : v = v ⟨0, hn⟩ • e₀ := by
        ext j
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
        · have hj : j = ⟨0, hn⟩ := Fin.ext hj0
          simp [hj, e₀]
        · have hj0 : v j = 0 := hv_down (n - 1 - (j : ℕ)) j rfl hjpos
          have hne : j ≠ ⟨0, hn⟩ := fun h ↦ by
            have := congrArg Fin.val h
            dsimp only at this
            omega
          simp [hj0, e₀, hne]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₀)
  rw [hker_eq, finrank_span_singleton]
  intro h0
  have h := congrFun h0 ⟨0, hn⟩
  simp [e₀] at h

/-- If an upper-triangular `n × n` matrix `M` has constant diagonal `c` and nonzero first
superdiagonal (`d ≠ 0`), then `M` is similar to `Matrix.upperJordanBlock n c` (for all `n : ℕ`,
including `n = 0, 1`). -/
theorem isSimilar_upperJordanBlock_of_superdiag_ne_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (htri : M.IsUpperTriangular)
    (c d : K) (hdiag : ∀ i, M i i = c)
    (hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = d) (hd : d ≠ 0) :
    IsSimilar M (upperJordanBlock n c) := by
  cases n with
  | zero =>
    have hM : M = upperJordanBlock 0 c := by
      ext i
      exact Fin.elim0 i
    rw [hM]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    refine (isSimilar_upperJordanBlock_iff hn M c).mpr ⟨?_, ?_⟩
    · have hNtri :
          (M - algebraMap K (Matrix (Fin (m + 1)) (Fin (m + 1)) K) c).IsUpperTriangular := by
        rw [Matrix.algebraMap_eq_diagonal]
        exact htri.sub (Matrix.blockTriangular_diagonal _)
      have hNdiag : ∀ i, (M - algebraMap K (Matrix (Fin (m + 1)) (Fin (m + 1)) K) c) i i = 0 :=
        fun i ↦ by simp [hdiag i, Matrix.algebraMap_matrix_apply]
      simpa using Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hNtri hNdiag
    · exact finrank_ker_sub_eq_one_of_superdiag_ne_zero hn M htri c d hdiag hsuper hd

/-- For `2 ≤ n` and any polynomial `p : K[X]` in any characteristic, the eigenspace of
`Polynomial.aeval (upperJordanBlock n lam) p` at `p.eval lam` has dimension at least `2` if and
only if `(Polynomial.derivative p).eval lam = 0`. -/
theorem two_le_finrank_ker_aeval_upperJordanBlock_iff {n : ℕ} (hn : 2 ≤ n) (lam : K)
    (p : K[X]) :
    2 ≤ Module.finrank K (LinearMap.ker ((Polynomial.aeval (upperJordanBlock n lam) p -
        algebraMap K (Matrix (Fin n) (Fin n) K) (p.eval lam)).mulVecLin)) ↔
      (Polynomial.derivative p).eval lam = 0 := by
  let M := Polynomial.aeval (upperJordanBlock n lam) p
  have htri : M.IsUpperTriangular := aeval_upperJordanBlock_isUpperTriangular n lam p
  have hdiag : ∀ i, M i i = p.eval lam := aeval_upperJordanBlock_diag n lam p
  have hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = (Polynomial.derivative p).eval lam :=
    fun _ _ hij ↦ aeval_upperJordanBlock_superdiag n lam p hij
  constructor
  · intro h2
    by_contra hne
    have h1 := finrank_ker_sub_eq_one_of_superdiag_ne_zero (by omega) M htri (p.eval lam)
      ((Polynomial.derivative p).eval lam) hdiag hsuper hne
    dsimp only [M] at h1
    omega
  · intro h0
    exact two_le_finrank_ker_sub_of_superdiag_eq_zero hn M htri (p.eval lam)
      ((Polynomial.derivative p).eval lam) hdiag hsuper h0

/-- For `2 ≤ n` and any polynomial `p : K[X]` in any characteristic,
`Polynomial.aeval (upperJordanBlock n lam) p` is similar to a single upper Jordan block
`Matrix.upperJordanBlock n (p.eval lam)` if and only if `(Polynomial.derivative p).eval lam ≠ 0`. -/
theorem isSimilar_aeval_upperJordanBlock_iff {n : ℕ} (hn : 2 ≤ n) (lam : K) (p : K[X]) :
    IsSimilar (Polynomial.aeval (upperJordanBlock n lam) p)
        (upperJordanBlock n (p.eval lam)) ↔
      (Polynomial.derivative p).eval lam ≠ 0 := by
  let M := Polynomial.aeval (upperJordanBlock n lam) p
  have htri : M.IsUpperTriangular := aeval_upperJordanBlock_isUpperTriangular n lam p
  have hdiag : ∀ i, M i i = p.eval lam := aeval_upperJordanBlock_diag n lam p
  have hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = (Polynomial.derivative p).eval lam :=
    fun _ _ hij ↦ aeval_upperJordanBlock_superdiag n lam p hij
  constructor
  · intro hsim h0
    exact not_isSimilar_upperJordanBlock_of_superdiag_eq_zero hn M htri (p.eval lam)
      ((Polynomial.derivative p).eval lam) hdiag hsuper h0 (p.eval lam) hsim
  · intro hne
    exact isSimilar_upperJordanBlock_of_superdiag_ne_zero M htri (p.eval lam)
      ((Polynomial.derivative p).eval lam) hdiag hsuper hne

end SuperdiagonalCriterion

/-! ### 4. Existence of Jordan normal form -/

section Existence

/-- **Split Jordan normal form existence.** Over an arbitrary field `K`, any square matrix `A`
whose maximal generalized eigenspaces span `Fin n → K` is similar to a
`Matrix.jordanNormalMatrix` with positive block sizes. -/
theorem exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top {n : ℕ}
    {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (hsplit : ⨆ lam : K, Module.End.maxGenEigenspace (A.mulVecLin : Module.End K (Fin n → K)) lam =
      ⊤) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n),
      (∀ i, 0 < r i) ∧ IsSimilar A (jordanNormalMatrix r μ hsum) := by
  classical
  let f : Module.End K (Fin n → K) := A.mulVecLin
  have hf_indep : iSupIndep f.maxGenEigenspace := Module.End.independent_maxGenEigenspace f
  have hfin : {lam : K | f.maxGenEigenspace lam ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep hf_indep
  let F : Finset K := hfin.toFinset
  let W : F → Submodule K (Fin n → K) := fun lam ↦ f.maxGenEigenspace lam.val
  have hW_indep : iSupIndep W := hf_indep.comp Subtype.coe_injective
  have hW_top : ⨆ lam : F, W lam = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : Submodule K (Fin n → K)) = ⨆ lam : K, f.maxGenEigenspace lam := hsplit.symm
      _ ≤ ⨆ lam : F, W lam := by
        refine iSup_le fun lam ↦ ?_
        by_cases hbot : f.maxGenEigenspace lam = ⊥
        · rw [hbot]; exact bot_le
        · exact le_iSup W ⟨lam, hfin.mem_toFinset.mpr hbot⟩
  have hmap (lam : F) :
      Set.MapsTo (f - algebraMap K (Module.End K (Fin n → K)) lam.val) (W lam) (W lam) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm
        (Algebra.mul_sub_algebraMap_commutes f lam.val) lam.val
  have hnil (lam : F) :
      IsNilpotent ((f - algebraMap K (Module.End K (Fin n → K)) lam.val).restrict (hmap lam)) :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f lam.val (hmap lam)
  let ι : F → Type := fun lam ↦ (Module.End.exists_jordanChainBasis (hnil lam)).choose
  let instF : ∀ lam : F, Fintype (ι lam) :=
    fun lam ↦ (Module.End.exists_jordanChainBasis (hnil lam)).choose_spec.choose
  let c : ∀ lam : F,
      Module.End.JordanChainBasis
        ((f - algebraMap K (Module.End K (Fin n → K)) lam.val).restrict (hmap lam)) (ι lam) :=
    fun lam ↦ Classical.choice
      (Module.End.exists_jordanChainBasis (hnil lam)).choose_spec.choose_spec
  let Ω := Σ lam : F, ι lam
  let p : ℕ := Fintype.card Ω
  let eΩ : Fin p ≃ Ω := (Fintype.equivFin Ω).symm
  let μ : Fin p → K := fun k ↦ (eΩ k).1.val
  let r : Fin p → ℕ := fun k ↦ (c (eΩ k).1).len (eΩ k).2
  have hr_pos (k : Fin p) : 0 < r k := (c (eΩ k).1).len_pos (eΩ k).2
  let e_sum : (Π₀ lam : F, W lam) ≃ₗ[K] (Fin n → K) := hW_indep.linearEquiv hW_top
  let b_lam (lam : F) : Module.Basis (Σ idx : ι lam, Fin ((c lam).len idx)) K (W lam) :=
    (c lam).basis.reindex (Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm)
  let b₀ : Module.Basis (Σ lam : F, Σ idx : ι lam, Fin ((c lam).len idx)) K (Fin n → K) :=
    (DFinsupp.basis b_lam).map e_sum
  let e_assoc :
      (Σ lam : F, Σ idx : ι lam, Fin ((c lam).len idx)) ≃ (Σ x : Ω, Fin ((c x.1).len x.2)) :=
    (Equiv.sigmaAssoc (fun lam idx ↦ Fin ((c lam).len idx))).symm
  let e_perm : (Σ k : Fin p, Fin (r k)) ≃ (Σ x : Ω, Fin ((c x.1).len x.2)) :=
    @Equiv.sigmaCongrLeft (Fin p) Ω (fun x : Ω ↦ Fin ((c x.1).len x.2)) eΩ
  let e_blk :
      (Σ lam : F, Σ idx : ι lam, Fin ((c lam).len idx)) ≃ (Σ k : Fin p, Fin (r k)) :=
    e_assoc.trans e_perm.symm
  let b₁ : Module.Basis (Σ k : Fin p, Fin (r k)) K (Fin n → K) := b₀.reindex e_blk
  have hsum : ∑ k : Fin p, r k = n := by
    have hcard := Module.finrank_eq_card_basis b₁
    rw [Module.finrank_fin_fun, Fintype.card_sigma] at hcard
    simpa [Fintype.card_fin] using hcard.symm
  let e_idx : (Σ k : Fin p, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let b : Module.Basis (Fin n) K (Fin n → K) := b₁.reindex e_idx
  have hDF (lam : F) (x : Σ idx : ι lam, Fin ((c lam).len idx)) :
      DFinsupp.basis b_lam ⟨lam, x⟩ = DFinsupp.single lam (b_lam lam x) := by
    refine Module.Basis.apply_eq_iff.mpr ?_
    ext ⟨lam', y⟩
    by_cases h : lam = lam'
    · subst h
      simp [DFinsupp.basis, Finsupp.single_apply_left sigma_mk_injective]
    · simp [DFinsupp.basis, h, Ne.symm h]
  have hb_eq (k : Fin p) (j : Fin (r k)) :
      b (e_idx ⟨k, j⟩) =
        (((c (eΩ k).1).basis ⟨(eΩ k).2, Fin.rev j⟩ : W (eΩ k).1) : Fin n → K) := by
    dsimp only [b, b₁, b₀]
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.reindex_apply, Module.Basis.map_apply]
    have hsymm : e_blk.symm ⟨k, j⟩ = ⟨(eΩ k).1, ⟨(eΩ k).2, j⟩⟩ := by
      dsimp only [e_blk]
      rw [Equiv.symm_trans_apply, Equiv.symm_symm]
      rfl
    rw [hsymm, hDF]
    dsimp only [e_sum, b_lam]
    rw [iSupIndep.linearEquiv_apply, DFinsupp.sumAddHom_single, Module.Basis.reindex_apply]
    simp
  have hf_act (k : Fin p) (j : Fin (r k)) :
      f (b (e_idx ⟨k, j⟩)) =
        μ k • b (e_idx ⟨k, j⟩) +
          if hj : 0 < (j : ℕ) then
            b (e_idx ⟨k, ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩⟩)
          else 0 := by
    let lam := (eΩ k).1
    let idx := (eΩ k).2
    let f_lam := (f - algebraMap K (Module.End K (Fin n → K)) lam.val).restrict (hmap lam)
    let x : W lam := (c lam).basis ⟨idx, Fin.rev j⟩
    have hx_sub : (f_lam x : Fin n → K) = f (x : Fin n → K) - lam.val • (x : Fin n → K) := by
      change (f - algebraMap K (Module.End K (Fin n → K)) lam.val) (x : Fin n → K) = _
      simp [Module.algebraMap_end_apply]
    have hx_eq : f (x : Fin n → K) = lam.val • (x : Fin n → K) + (f_lam x : Fin n → K) := by
      rw [hx_sub, add_sub_cancel]
    rw [hb_eq k j]
    change f (x : Fin n → K) = μ k • (x : Fin n → K) + _
    rw [hx_eq]
    congr 1
    have happ := (c lam).apply_basis idx (Fin.rev j)
    change f_lam x = _ at happ
    rw [happ]
    have hjlt : (j : ℕ) < r k := j.isLt
    have hlen_rk : (c lam).len idx = r k := rfl
    split_ifs with hlt hj
    · rw [hb_eq k ⟨(j : ℕ) - 1, by omega⟩]
      have h2 : ((Fin.rev ⟨(j : ℕ) - 1, by omega⟩ : Fin ((c lam).len idx)) : ℕ) =
          (c lam).len idx - ((j : ℕ) - 1 + 1) := by
        simp
      have h3 : (Fin.rev j : ℕ) = r k - ((j : ℕ) + 1) := by
        simp
      have h1 : (Fin.rev j : ℕ) + 1 =
          ((Fin.rev ⟨(j : ℕ) - 1, by omega⟩ : Fin ((c lam).len idx)) : ℕ) := by
        rw [h2, h3, hlen_rk]
        omega
      exact congrArg (fun z ↦ (((c lam).basis ⟨idx, z⟩ : W lam) : Fin n → K)) (Fin.ext h1)
    · have hlt' : r k - ((j : ℕ) + 1) + 1 < r k := by
        simpa only [Fin.val_rev, hlen_rk] using hlt
      omega
    · have hlt' : ¬ (r k - ((j : ℕ) + 1) + 1 < r k) := by
        simpa only [Fin.val_rev, hlen_rk] using hlt
      omega
    · rfl
  have hmat : LinearMap.toMatrix b b f = jordanNormalMatrix r μ hsum := by
    ext x y
    obtain ⟨⟨k₁, j₁⟩, rfl⟩ := e_idx.surjective x
    obtain ⟨⟨k₂, j₂⟩, rfl⟩ := e_idx.surjective y
    rw [LinearMap.toMatrix_apply, hf_act k₂ j₂, map_add, map_smul, b.repr_self]
    by_cases hk : k₁ = k₂
    · subst hk
      change (μ k₁ • Finsupp.single (e_idx ⟨k₁, j₂⟩) (1 : K) +
          b.repr (if hj : 0 < (j₂ : ℕ) then
            b (e_idx ⟨k₁, ⟨(j₂ : ℕ) - 1, by have := j₂.isLt; omega⟩⟩) else 0))
          (e_idx ⟨k₁, j₁⟩) =
        jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₂⟩))
      rw [jordanNormalMatrix_apply_same, upperJordanBlock_apply,
        FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases heq : j₁ = j₂
      · subst heq
        rw [Finsupp.single_eq_same, mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        split_ifs with hj
        · rw [b.repr_self, Finsupp.single_eq_of_ne]
          · exact add_zero _
          · intro h
            have hval := congrArg (fun z : Σ k : Fin p, Fin (r k) ↦ (z.2 : ℕ))
              (e_idx.injective h)
            dsimp only at hval
            omega
        · rw [map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero]
      · have hne_e : e_idx ⟨k₁, j₂⟩ ≠ e_idx ⟨k₁, j₁⟩ := by
          intro h
          have hval := congrArg (fun z : Σ k : Fin p, Fin (r k) ↦ (z.2 : ℕ)) (e_idx.injective h)
          dsimp only at hval
          exact heq (Fin.ext hval.symm)
        rw [Finsupp.single_eq_of_ne hne_e.symm, mul_zero, zero_add,
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
        by_cases hsup : (j₂ : ℕ) = (j₁ : ℕ) + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsup h)]
          have hj : 0 < (j₂ : ℕ) := by omega
          simp only [hj, ↓reduceDIte]
          have hfin : (⟨(j₂ : ℕ) - 1, by have := j₂.isLt; omega⟩ : Fin (r k₁)) = j₁ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, b.repr_self, Finsupp.single_eq_same]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsup)]
          split_ifs with hj
          · rw [b.repr_self, Finsupp.single_eq_of_ne]
            intro h
            have hval := congrArg (fun z : Σ k : Fin p, Fin (r k) ↦ (z.2 : ℕ))
              (e_idx.injective h)
            dsimp only at hval
            exact hsup (by omega)
          · simp
    · change (μ k₂ • Finsupp.single (e_idx ⟨k₂, j₂⟩) (1 : K) +
          b.repr (if hj : 0 < (j₂ : ℕ) then
            b (e_idx ⟨k₂, ⟨(j₂ : ℕ) - 1, by have := j₂.isLt; omega⟩⟩) else 0))
          (e_idx ⟨k₁, j₁⟩) =
        jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j₂⟩))
      rw [jordanNormalMatrix_apply_ne r μ hsum hk, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hne1 : e_idx ⟨k₁, j₁⟩ ≠ e_idx ⟨k₂, j₂⟩ := by
        intro h
        exact hk (congrArg Sigma.fst (e_idx.injective h))
      rw [Finsupp.single_eq_of_ne hne1, mul_zero, zero_add]
      split_ifs with hj
      · rw [b.repr_self, Finsupp.single_eq_of_ne]
        intro h
        exact hk (congrArg Sigma.fst (e_idx.injective h))
      · simp
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := b.equiv (Pi.basisFun K (Fin n)) (Equiv.refl _)
  have he_conj : e.conj f = (jordanNormalMatrix r μ hsum).mulVecLin := by
    apply (Pi.basisFun K (Fin n)).ext
    intro j
    rw [LinearEquiv.conj_apply_apply]
    have he_symm : e.symm (Pi.basisFun K (Fin n) j) = b j := by
      dsimp only [e]
      rw [Module.Basis.equiv_symm, Module.Basis.equiv_apply]
      rfl
    rw [he_symm]
    have hrepr := LinearMap.toMatrix_mulVec_repr b b f (b j)
    rw [hmat, b.repr_self] at hrepr
    have hmul_b : f (b j) = ∑ i, jordanNormalMatrix r μ hsum i j • b i := by
      rw [← b.sum_repr (f (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hrepr, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Finsupp.single_eq_of_ne hl]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j))
    rw [hmul_b, map_sum]
    simp_rw [map_smul]
    have he_b (i : Fin n) : e (b i) = Pi.basisFun K (Fin n) i := by
      dsimp only [e]
      rw [Module.Basis.equiv_apply]
      rfl
    simp_rw [he_b]
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  exact ⟨p, r, μ, hsum, hr_pos, IsSimilar.linearEquiv_conj.mpr ⟨e, he_conj⟩⟩

/-- **Existence of Jordan normal form over algebraically closed fields.** Every `n × n` matrix
over an algebraically closed field `K` is similar to a `Matrix.jordanNormalMatrix` with positive
block sizes. -/
theorem exists_isSimilar_jordanNormalMatrix {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n),
      (∀ i, 0 < r i) ∧ IsSimilar A (jordanNormalMatrix r μ hsum) :=
  exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top A
    (Module.End.iSup_maxGenEigenspace_eq_top (A.mulVecLin : Module.End K (Fin n → K)))

end Existence

/-! ### 5. Nontrivial low-dimensional witnesses -/

section Witnesses

/-- Over any field `K`, the `3 × 3` nilpotent Jordan normal matrices with block sizes `[3]` and
`[2, 1]` have equal characteristic polynomial `X ^ 3`, trace `0`, and determinant `0`, yet are not
similar. -/
theorem not_isSimilar_jordanNormalMatrix_fin_three_witness {K : Type*} [Field K] :
    let r₁ : Fin 1 → ℕ := ![3]
    let r₂ : Fin 2 → ℕ := ![2, 1]
    let μ₁ : Fin 1 → K := ![0]
    let μ₂ : Fin 2 → K := ![0, 0]
    let hsum₁ : ∑ i, r₁ i = 3 := by decide
    let hsum₂ : ∑ i, r₂ i = 3 := by decide
    let J₁ := jordanNormalMatrix r₁ μ₁ hsum₁
    let J₂ := jordanNormalMatrix r₂ μ₂ hsum₂
    J₁.charpoly = J₂.charpoly ∧ J₁.trace = J₂.trace ∧ J₁.det = J₂.det ∧ ¬ IsSimilar J₁ J₂ := by
  intro r₁ r₂ μ₁ μ₂ hsum₁ hsum₂ J₁ J₂
  have h1 : J₁ = upperJordanBlock 3 (0 : K) := jordanNormalMatrix_fin_one r₁ μ₁ hsum₁
  have hdet1 : J₁.det = 0 := by
    rw [h1, Matrix.det_of_isUpperTriangular (upperJordanBlock_isUpperTriangular 3 0)]
    simp
  have h0 : (0 : Fin 3) = Fin.cast hsum₂ (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := by decide
  have h1' : (1 : Fin 3) = Fin.cast hsum₂ (finSigmaFinEquiv ⟨0, ⟨1, by decide⟩⟩) := by decide
  have h2' : (2 : Fin 3) = Fin.cast hsum₂ (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := by decide
  have hdet2 : J₂.det = 0 := by
    rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_jordanNormalMatrix r₂ μ₂ hsum₂)]
    refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
    rw [h0]
    change jordanNormalMatrix r₂ μ₂ hsum₂ _ _ = 0
    rw [jordanNormalMatrix_apply_same]
    simp [μ₂]
  have htr1 : J₁.trace = 0 := by
    rw [h1, Matrix.trace]
    simp [TauCeti.superdiagonalShift_apply]
  have htr2 : J₂.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    rw [h0, h1', h2']
    change jordanNormalMatrix r₂ μ₂ hsum₂ _ _ +
        jordanNormalMatrix r₂ μ₂ hsum₂ _ _ +
        jordanNormalMatrix r₂ μ₂ hsum₂ _ _ = 0
    simp only [jordanNormalMatrix_apply_same, upperJordanBlock_apply_diag, μ₂, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
  have hcp1 : J₁.charpoly = Polynomial.X ^ 3 := by
    rw [h1, Matrix.charpoly_of_isUpperTriangular _ (upperJordanBlock_isUpperTriangular 3 0)]
    simp [upperJordanBlock_apply]
  have hcp2 : J₂.charpoly = Polynomial.X ^ 3 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_jordanNormalMatrix r₂ μ₂ hsum₂),
      Fin.prod_univ_three]
    change (Polynomial.X - Polynomial.C (J₂ 0 0)) * (Polynomial.X - Polynomial.C (J₂ 1 1)) *
      (Polynomial.X - Polynomial.C (J₂ 2 2)) = Polynomial.X ^ 3
    rw [h0, h1', h2']
    change (Polynomial.X - Polynomial.C (jordanNormalMatrix r₂ μ₂ hsum₂ _ _)) *
        (Polynomial.X - Polynomial.C (jordanNormalMatrix r₂ μ₂ hsum₂ _ _)) *
        (Polynomial.X - Polynomial.C (jordanNormalMatrix r₂ μ₂ hsum₂ _ _)) =
      Polynomial.X ^ 3
    simp only [jordanNormalMatrix_apply_same, upperJordanBlock_apply_diag, μ₂, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, sub_zero]
    ring
  refine ⟨hcp1.trans hcp2.symm, htr1.trans htr2.symm, hdet1.trans hdet2.symm, ?_⟩
  rw [h1]
  exact fun h ↦ not_isSimilar_jordanNormalMatrix_upperJordanBlock_of_two_le le_rfl (by decide) r₂ μ₂
    hsum₂ (fun i ↦ by fin_cases i <;> decide) 0 h.symm

/-- Over `ℚ`, evaluating `X ^ 2` at `upperJordanBlock 2 1` produces a matrix similar to
`upperJordanBlock 2 1`. -/
theorem isSimilar_aeval_upperJordanBlock_rat_fin_two_witness :
    IsSimilar (Polynomial.aeval (upperJordanBlock 2 (1 : ℚ)) (Polynomial.X ^ 2 : ℚ[X]))
      (upperJordanBlock 2 (1 : ℚ)) := by
  have hev : (Polynomial.X ^ 2 : ℚ[X]).eval 1 = 1 := by norm_num
  have hiff :=
    isSimilar_aeval_upperJordanBlock_iff (K := ℚ) (n := 2) (by decide) 1 (Polynomial.X ^ 2)
  rw [hev] at hiff
  rw [hiff]
  norm_num [Polynomial.derivative_pow]

/-- Over `ℚ`, evaluating `X ^ 2` at `upperJordanBlock 2 0` produces a matrix not similar to any
single `2 × 2` Jordan block. -/
theorem not_isSimilar_aeval_upperJordanBlock_rat_fin_two_witness (t : ℚ) :
    ¬ IsSimilar (Polynomial.aeval (upperJordanBlock 2 (0 : ℚ)) (Polynomial.X ^ 2 : ℚ[X]))
        (upperJordanBlock 2 t) := by
  have htri := aeval_upperJordanBlock_isUpperTriangular 2 (0 : ℚ) (Polynomial.X ^ 2 : ℚ[X])
  have hdiag := aeval_upperJordanBlock_diag 2 (0 : ℚ) (Polynomial.X ^ 2 : ℚ[X])
  have hsuper : ∀ i j : Fin 2, (j : ℕ) = (i : ℕ) + 1 →
      Polynomial.aeval (upperJordanBlock 2 (0 : ℚ)) (Polynomial.X ^ 2 : ℚ[X]) i j =
        (Polynomial.derivative (Polynomial.X ^ 2 : ℚ[X])).eval 0 :=
    fun _ _ hij ↦ aeval_upperJordanBlock_superdiag 2 (0 : ℚ) (Polynomial.X ^ 2 : ℚ[X]) hij
  exact not_isSimilar_upperJordanBlock_of_superdiag_eq_zero (by decide) _ htri _ _ hdiag hsuper
    (by norm_num [Polynomial.derivative_pow]) t

/-- Over `ZMod 2`, evaluating `X ^ 2` at `upperJordanBlock 2 1` kills the first superdiagonal
because `2 = 0` in characteristic `2`, giving `2 ≤ finrank (ker (M - 1))` and non-similarity to
every single `2 × 2` Jordan block. -/
theorem not_isSimilar_aeval_upperJordanBlock_zmod_two_witness (t : ZMod 2) :
    2 ≤ Module.finrank (ZMod 2) (LinearMap.ker
      ((Polynomial.aeval (upperJordanBlock 2 (1 : ZMod 2)) (Polynomial.X ^ 2 : (ZMod 2)[X]) -
        algebraMap (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) 1).mulVecLin)) ∧
      ¬ IsSimilar
          (Polynomial.aeval (upperJordanBlock 2 (1 : ZMod 2)) (Polynomial.X ^ 2 : (ZMod 2)[X]))
          (upperJordanBlock 2 t) := by
  have hev : (Polynomial.X ^ 2 : (ZMod 2)[X]).eval 1 = 1 := by simp
  have hderiv : (Polynomial.derivative (Polynomial.X ^ 2 : (ZMod 2)[X])).eval 1 = 0 := by
    simp only [Polynomial.derivative_X_pow_succ, Nat.cast_one, map_add, map_one, pow_one,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, mul_one]
    decide
  refine ⟨?_, ?_⟩
  · have hiff := two_le_finrank_ker_aeval_upperJordanBlock_iff (K := ZMod 2) (n := 2) (by decide) 1
      (Polynomial.X ^ 2)
    rw [hev] at hiff
    exact hiff.mpr hderiv
  · have htri :=
      aeval_upperJordanBlock_isUpperTriangular 2 (1 : ZMod 2) (Polynomial.X ^ 2 : (ZMod 2)[X])
    have hdiag :=
      aeval_upperJordanBlock_diag 2 (1 : ZMod 2) (Polynomial.X ^ 2 : (ZMod 2)[X])
    have hsuper : ∀ i j : Fin 2, (j : ℕ) = (i : ℕ) + 1 →
        Polynomial.aeval (upperJordanBlock 2 (1 : ZMod 2)) (Polynomial.X ^ 2 : (ZMod 2)[X]) i j =
          (Polynomial.derivative (Polynomial.X ^ 2 : (ZMod 2)[X])).eval 1 :=
      fun _ _ hij ↦
        aeval_upperJordanBlock_superdiag 2 (1 : ZMod 2) (Polynomial.X ^ 2 : (ZMod 2)[X]) hij
    exact not_isSimilar_upperJordanBlock_of_superdiag_eq_zero (by decide) _ htri _ _ hdiag hsuper
      hderiv t

/-- Over `ZMod 2`, evaluating `X ^ 3` at `upperJordanBlock 2 1` has nonzero derivative `3 * 1 ^ 2 =
1`, so the resulting matrix is similar to `upperJordanBlock 2 1`. -/
theorem isSimilar_aeval_upperJordanBlock_zmod_two_witness :
    IsSimilar
        (Polynomial.aeval (upperJordanBlock 2 (1 : ZMod 2)) (Polynomial.X ^ 3 : (ZMod 2)[X]))
        (upperJordanBlock 2 (1 : ZMod 2)) := by
  have hev : (Polynomial.X ^ 3 : (ZMod 2)[X]).eval 1 = 1 := by simp
  have hiff :=
    isSimilar_aeval_upperJordanBlock_iff (K := ZMod 2) (n := 2) (by decide) 1 (Polynomial.X ^ 3)
  rw [hev] at hiff
  rw [hiff]
  simp only [Polynomial.derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, ne_eq]
  decide

end Witnesses

end Matrix
