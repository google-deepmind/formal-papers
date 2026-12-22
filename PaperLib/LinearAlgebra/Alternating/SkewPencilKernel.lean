module

public import PaperLib.LinearAlgebra.Alternating.JordanKronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scalar Kernel Dimensions of Canonical Skew-Symmetric Pencils

Given a field `K` and a block list `blocks : List (SkewPencilBlock K)`, this module proves the
scalar kernel-dimension bounds and generic rank formulas for linear combinations
`μ • canonicalPencilA blocks + λ • canonicalPencilB blocks`, together with simultaneous
congruence (`SkewPencilEquiv`) transport corollaries:

* `LinearMap.BilinForm.card_kroneckerSizes_le_finrank_ker`: the kernel dimension at every
  `(μ, λ)` is at least the number of Kronecker blocks.
* `LinearMap.BilinForm.finrank_ker_canonicalPencil_of_all_isKronecker`: when every block is
  Kronecker and `(μ, λ) ≠ (0, 0)`, the kernel dimension equals `blocks.length`.
* `LinearMap.BilinForm.exists_ne_zero_finrank_ker_ge_add_two_of_not_all_isKronecker`: if at
  least one block is a Jordan block, some `(μ, λ) ≠ (0, 0)` raises the kernel dimension by at
  least `2` above the Kronecker count.
* `LinearMap.BilinForm.exists_finrank_ker_eq_card_kroneckerSizes`: over an infinite field `K`,
  a generic scalar `λ` makes the kernel dimension equal to the exact Kronecker count.
* `LinearMap.BilinForm.finrank_ker_linearComb_eq_of_skewPencilEquiv_all_isKronecker` and
  `LinearMap.BilinForm.exists_ne_zero_card_add_two_le_finrank_ker_of_skewPencilEquiv`: transport
  versions for any pair `(A, B)` simultaneously equivalent to `blocks`.

All declarations in this module are proved under standard Lean axioms.

## References

* I. K. Kozlov, *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a
  commutative ideal*, arXiv:2409.04454 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open SkewPencilBlock

universe u

section ScalarKernels

variable {K : Type u} [Field K]

private lemma mem_ker_kronecker_iff {m : ℕ} {μ lam : K} (hne : (μ, lam) ≠ (0, 0))
    (x : Fin (kronecker m : SkewPencilBlock K).dim → K) :
    x ∈ LinearMap.ker ((μ • (kronecker m : SkewPencilBlock K).matA +
        lam • (kronecker m : SkewPencilBlock K).matB).mulVecLin) ↔
      (∀ r : ℕ, (hr : r < m) → x ⟨m + 1 + r, by simp; omega⟩ = 0) ∧
        (∀ r : ℕ, (hr : r < m) →
          μ * x ⟨r, by simp; omega⟩ + lam * x ⟨r + 1, by simp; omega⟩ = 0) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hx ↦ ⟨?_, fun r hr ↦ ?_⟩, fun ⟨hy, hz⟩ ↦ ?_⟩
  · by_cases hμ : μ ≠ 0
    · intro r hr; induction r with
      | zero =>
        have h0 := congrFun hx ⟨0, by simp⟩
        rw [kronecker_mulVec_first μ lam x 0 (Nat.zero_le m), Pi.zero_apply] at h0
        simp only [hr, ↓reduceDIte, lt_self_iff_false, add_zero, mul_eq_zero] at h0
        exact h0.resolve_left hμ
      | succ r ih =>
        have h1 := congrFun hx ⟨r + 1, by simp; omega⟩
        rw [kronecker_mulVec_first μ lam x (r + 1) (by omega), Pi.zero_apply] at h1
        have heq : (⟨m + (r + 1), by simp; omega⟩ :
            Fin (kronecker m : SkewPencilBlock K).dim) =
            ⟨m + 1 + r, by simp; omega⟩ := by ext; dsimp; omega
        simp only [hr, ↓reduceDIte, Nat.succ_pos, heq, ih (by omega), mul_zero, add_zero,
          mul_eq_zero] at h1
        exact h1.resolve_left hμ
    · push Not at hμ
      have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
      intro r hr
      have h1 := congrFun hx ⟨r + 1, by simp; omega⟩
      rw [kronecker_mulVec_first μ lam x (r + 1) (by omega), Pi.zero_apply, hμ] at h1
      have heq : (⟨m + (r + 1), by simp; omega⟩ :
          Fin (kronecker m : SkewPencilBlock K).dim) =
          ⟨m + 1 + r, by simp; omega⟩ := by ext; dsimp; omega
      split_ifs at h1 with hlt hpos
      · simp only [zero_mul, zero_add, heq, mul_eq_zero] at h1; exact h1.resolve_left hlam
      · exfalso; omega
      · simp only [zero_add, heq, mul_eq_zero] at h1; exact h1.resolve_left hlam
      · exfalso; omega
  · have h := congrFun hx ⟨m + 1 + r, by simp; omega⟩
    rwa [kronecker_mulVec_last μ lam x r hr, Pi.zero_apply, neg_eq_zero] at h
  · ext ⟨i, hi⟩; rw [Pi.zero_apply]
    have hi' : i < 2 * m + 1 := by simpa using hi
    by_cases him : i ≤ m
    · rw [kronecker_mulVec_first μ lam x i him]
      split_ifs with h₁ h₂
      · have heq : (⟨m + i, by simp; omega⟩ :
            Fin (kronecker m : SkewPencilBlock K).dim) =
            ⟨m + 1 + (i - 1), by simp; omega⟩ := by ext; dsimp; omega
        simp [hy i h₁, heq, hy (i - 1) (by omega)]
      · simp [hy i h₁]
      · have heq : (⟨m + i, by simp; omega⟩ :
            Fin (kronecker m : SkewPencilBlock K).dim) =
            ⟨m + 1 + (i - 1), by simp; omega⟩ := by ext; dsimp; omega
        simp [heq, hy (i - 1) (by omega)]
      · simp
    · have hr : i - (m + 1) < m := by omega
      have heq : (⟨i, hi⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
          ⟨m + 1 + (i - (m + 1)), by simp; omega⟩ := by ext; dsimp; omega
      rw [heq, kronecker_mulVec_last μ lam x (i - (m + 1)) hr, hz (i - (m + 1)) hr, neg_zero]

private lemma finrank_ker_kronecker_eq_one (m : ℕ) {μ lam : K} (hne : (μ, lam) ≠ (0, 0)) :
    Module.finrank K (LinearMap.ker ((μ • (kronecker m : SkewPencilBlock K).matA +
      lam • (kronecker m : SkewPencilBlock K).matB).mulVecLin)) = 1 := by
  let M := μ • (kronecker m : SkewPencilBlock K).matA +
    lam • (kronecker m : SkewPencilBlock K).matB
  by_cases hlam : lam ≠ 0
  · let vecOf (c : K) : Fin (kronecker m : SkewPencilBlock K).dim → K :=
      fun j ↦ if j.val ≤ m then c * (-μ / lam) ^ j.val else 0
    have hmem : ∀ c : K, vecOf c ∈ LinearMap.ker M.mulVecLin := fun c ↦ by
      rw [mem_ker_kronecker_iff hne]
      refine ⟨fun r hr ↦ by simp [vecOf, show ¬(m + 1 + r ≤ m) by omega], fun r hr ↦ ?_⟩
      simp only [vecOf, show r ≤ m by omega, show r + 1 ≤ m by omega, ↓reduceIte, pow_succ]
      field_simp [hlam]; ring
    let e : LinearMap.ker M.mulVecLin ≃ₗ[K] K :=
      { toFun := fun x ↦ x.val ⟨0, by simp⟩
        invFun := fun c ↦ ⟨vecOf c, hmem c⟩
        left_inv := fun x ↦ by
          rcases (mem_ker_kronecker_iff hne x.val).mp x.property with ⟨hy, hz⟩
          have hrec : ∀ j : ℕ, (hjm : j ≤ m) →
              x.val ⟨j, by simp; omega⟩ = x.val ⟨0, by simp⟩ * (-μ / lam) ^ j := by
            intro j hjm; induction j with
            | zero => simp
            | succ j ih =>
              have hstep := hz j (by omega)
              have hsolve : x.val ⟨j + 1, by simp; omega⟩ =
                  x.val ⟨j, by simp; omega⟩ * (-μ / lam) := by
                field_simp [hlam]; linear_combination hstep
              rw [hsolve, ih (by omega), mul_assoc, ← pow_succ]
          ext ⟨j, hj⟩
          have hj' : j < 2 * m + 1 := by simpa using hj
          by_cases hjm : j ≤ m
          · simp only [vecOf, hjm, ↓reduceIte]; exact (hrec j hjm).symm
          · have heq : (⟨j, hj⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
                ⟨m + 1 + (j - (m + 1)), by simp; omega⟩ := by ext; dsimp; omega
            simp only [vecOf, hjm, ↓reduceIte]; rw [heq, hy (j - (m + 1)) (by omega)]
        right_inv := fun c ↦ by simp [vecOf]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  · push Not at hlam
    have hμ : μ ≠ 0 := fun h0 ↦ hne (Prod.ext h0 hlam)
    let idxM : Fin (kronecker m : SkewPencilBlock K).dim := ⟨m, by simp; omega⟩
    have hmem : ∀ c : K, (c • Pi.single idxM (1 : K)) ∈ LinearMap.ker M.mulVecLin := fun c ↦ by
      rw [mem_ker_kronecker_iff hne]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · have hne' : (⟨m + 1 + r, by simp; omega⟩ :
            Fin (kronecker m : SkewPencilBlock K).dim) ≠ idxM := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [idxM] at this; omega
        simp [Pi.single_eq_of_ne hne']
      · have hne' : (⟨r, by simp; omega⟩ :
            Fin (kronecker m : SkewPencilBlock K).dim) ≠ idxM := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [idxM] at this; omega
        simp [hlam, Pi.single_eq_of_ne hne']
    let e : LinearMap.ker M.mulVecLin ≃ₗ[K] K :=
      { toFun := fun x ↦ x.val idxM
        invFun := fun c ↦ ⟨c • Pi.single idxM 1, hmem c⟩
        left_inv := fun x ↦ by
          rcases (mem_ker_kronecker_iff hne x.val).mp x.property with ⟨hy, hz⟩
          ext ⟨j, hj⟩
          have hj' : j < 2 * m + 1 := by simpa using hj
          by_cases hjm : j = m
          · subst hjm; simp [idxM]
          · have hne' : (⟨j, hj⟩ : Fin (kronecker m : SkewPencilBlock K).dim) ≠
                idxM := fun h ↦ hjm (congr_arg Fin.val h)
            simp only [Pi.smul_apply, Pi.single_eq_of_ne hne', smul_zero]
            by_cases hlt : j < m
            · have hzj := hz j hlt
              simp only [hlam, zero_mul, add_zero, mul_eq_zero] at hzj
              exact (hzj.resolve_left hμ).symm
            · have heq : (⟨j, hj⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
                  ⟨m + 1 + (j - (m + 1)), by simp; omega⟩ := by ext; dsimp; omega
              rw [heq, hy (j - (m + 1)) (by omega)]
        right_inv := fun c ↦ by simp [idxM]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]

private lemma one_le_finrank_ker_kronecker (m : ℕ) (μ lam : K) :
    1 ≤ Module.finrank K (LinearMap.ker
      ((μ • (kronecker m : SkewPencilBlock K).matA +
        lam • (kronecker m : SkewPencilBlock K).matB).mulVecLin)) := by
  by_cases hne : (μ, lam) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    have hker : LinearMap.ker (((0 : K) • (kronecker m : SkewPencilBlock K).matA +
        (0 : K) • (kronecker m : SkewPencilBlock K).matB).mulVecLin) = ⊤ := by simp
    rw [hker, finrank_top, Module.finrank_pi, Fintype.card_fin]; simp
  · rw [finrank_ker_kronecker_eq_one m hne]

private lemma ker_jordanPairMatrix_eq_bot (r : ℕ) {α : K} (β : K) (hα : α ≠ 0) :
    LinearMap.ker (jordanPairMatrix r α β).mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hlow : ∀ b : ℕ, (hb : b < r + 1) → x ⟨b, by omega⟩ = 0 := by
    intro b hb; induction b with
    | zero =>
      have h0 := congrFun hx ⟨(r + 1) + 0, by omega⟩
      rw [jordanPairMatrix_mulVec_lower α β x 0 (Nat.succ_pos r), Pi.zero_apply] at h0
      simp only [lt_self_iff_false, ↓reduceDIte, sub_zero, neg_mul, neg_eq_zero,
        mul_eq_zero] at h0
      exact h0.resolve_left hα
    | succ b ih =>
      have h1 := congrFun hx ⟨(r + 1) + (b + 1), by omega⟩
      rw [jordanPairMatrix_mulVec_lower α β x (b + 1) hb, Pi.zero_apply] at h1
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, ih (by omega), mul_zero, sub_zero,
        neg_mul, neg_eq_zero, mul_eq_zero] at h1
      exact h1.resolve_left hα
  have hupp : ∀ k : ℕ, (hk : k ≤ r) → x ⟨(r + 1) + (r - k), by omega⟩ = 0 := by
    intro k hk; induction k with
    | zero =>
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [jordanPairMatrix_mulVec_upper α β x r (by omega), Pi.zero_apply] at h0
      simp only [lt_self_iff_false, ↓reduceDIte, add_zero, mul_eq_zero] at h0
      simpa using h0.resolve_left hα
    | succ k ih =>
      have h1 := congrFun hx ⟨r - (k + 1), by omega⟩
      rw [jordanPairMatrix_mulVec_upper α β x (r - (k + 1)) (by omega), Pi.zero_apply] at h1
      have heq : (⟨(r + 1) + (r - (k + 1)) + 1, by omega⟩ : Fin (2 * (r + 1))) =
          ⟨(r + 1) + (r - k), by omega⟩ := by ext; dsimp; omega
      simp only [show r - (k + 1) + 1 < r + 1 by omega, ↓reduceDIte, heq, ih (by omega),
        mul_zero, add_zero, mul_eq_zero] at h1
      exact h1.resolve_left hα
  ext ⟨j, hj⟩; rw [Pi.zero_apply]
  by_cases hlt : j < r + 1
  · exact hlow j hlt
  · have heq : (⟨j, hj⟩ : Fin (2 * (r + 1))) =
        ⟨(r + 1) + (r - (r - (j - (r + 1)))), by omega⟩ := by ext; dsimp; omega
    rw [heq]; exact hupp (r - (j - (r + 1))) (by omega)

private lemma mem_ker_jordanPairMatrix_zero_one (r : ℕ) {i : Fin (2 * (r + 1))}
    (hi : i.val = r ∨ i.val = r + 1) :
    (Pi.single i (1 : K)) ∈ LinearMap.ker (jordanPairMatrix r (0 : K) (1 : K)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext ⟨j, hj⟩; rw [Pi.zero_apply]
  by_cases hlt : j < r + 1
  · rw [jordanPairMatrix_mulVec_upper (0 : K) (1 : K) _ j hlt]
    split_ifs with h
    · have hne : (⟨(r + 1) + j + 1, by omega⟩ : Fin (2 * (r + 1))) ≠ i := fun hv ↦ by
        have := congr_arg Fin.val hv; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · simp
  · rw [show (⟨j, hj⟩ : Fin (2 * (r + 1))) = ⟨(r + 1) + (j - (r + 1)), by omega⟩ by
      ext; dsimp; omega,
      jordanPairMatrix_mulVec_lower (0 : K) (1 : K) _ (j - (r + 1)) (by omega)]
    split_ifs with h
    · have hne : (⟨j - (r + 1) - 1, by omega⟩ : Fin (2 * (r + 1))) ≠ i := fun hv ↦ by
        have := congr_arg Fin.val hv; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · simp

private lemma two_le_finrank_ker_jordanPairMatrix_zero_one (r : ℕ) :
    2 ≤ Module.finrank K (LinearMap.ker (jordanPairMatrix r (0 : K) (1 : K)).mulVecLin) := by
  let i₁ : Fin (2 * (r + 1)) := ⟨r, by omega⟩
  let i₂ : Fin (2 * (r + 1)) := ⟨r + 1, by omega⟩
  let v : Fin 2 → LinearMap.ker (jordanPairMatrix r (0 : K) (1 : K)).mulVecLin :=
    ![⟨Pi.single i₁ 1, mem_ker_jordanPairMatrix_zero_one r (Or.inl rfl)⟩,
      ⟨Pi.single i₂ 1, mem_ker_jordanPairMatrix_zero_one r (Or.inr rfl)⟩]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    have hgval := congr_arg Subtype.val hg
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hgval
    have hne : i₁ ≠ i₂ := fun hv ↦ by have := congr_arg Fin.val hv; dsimp [i₁, i₂] at this; omega
    fin_cases k
    · simpa [Pi.single_eq_of_ne hne] using congrFun hgval i₁
    · simpa [Pi.single_eq_of_ne hne.symm] using congrFun hgval i₂
  simpa using hli.fintype_card_le_finrank

/-- For every block list `blocks` and all scalars `μ, λ ∈ K`, the kernel dimension of
`μ • canonicalPencilA blocks + λ • canonicalPencilB blocks` is at least the number of Kronecker
blocks. -/
theorem card_kroneckerSizes_le_finrank_ker (blocks : List (SkewPencilBlock K)) (μ lam : K) :
    (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes.card ≤
      Module.finrank K (LinearMap.ker
        (μ • canonicalPencilA blocks + lam • canonicalPencilB blocks)) := by
  rw [(kerCanonicalPencilEquiv blocks μ lam).finrank_eq, Module.finrank_pi_fintype,
    card_kroneckerSizes_eq_sum_ite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases blocks.get i with
  | kronecker m =>
    simp only [isKronecker_kronecker, ↓reduceIte]
    exact one_le_finrank_ker_kronecker m μ lam
  | jordanFinite _ _ => simp
  | jordanInfty _ => simp

/-- If all blocks in `blocks` are Kronecker blocks, then for every nonzero scalar pair
`(μ, λ) ≠ (0, 0)` the kernel dimension of
`μ • canonicalPencilA blocks + λ • canonicalPencilB blocks` equals `blocks.length`. -/
theorem finrank_ker_canonicalPencil_of_all_isKronecker {blocks : List (SkewPencilBlock K)}
    (hKron : ∀ b ∈ blocks, b.IsKronecker) {μ lam : K} (hne : (μ, lam) ≠ (0, 0)) :
    Module.finrank K (LinearMap.ker
      (μ • canonicalPencilA blocks + lam • canonicalPencilB blocks)) = blocks.length := by
  rw [(kerCanonicalPencilEquiv blocks μ lam).finrank_eq, Module.finrank_pi_fintype]
  have h1 : ∀ i : Fin blocks.length,
      Module.finrank K (LinearMap.ker
        ((μ • (blocks.get i).matA + lam • (blocks.get i).matB).mulVecLin)) = 1 := fun i ↦ by
    rcases (isKronecker_iff_exists _).mp (hKron _ (blocks.get_mem i)) with ⟨m, hm⟩
    rw [hm]; exact finrank_ker_kronecker_eq_one m hne
  simp_rw [h1]; simp

private lemma finrank_ker_ge_add_two_at_index (blocks : List (SkewPencilBlock K))
    (i₀ : Fin blocks.length) (hni₀ : ¬ (blocks.get i₀).IsKronecker) (μ lam : K)
    (htwo : 2 ≤ Module.finrank K (LinearMap.ker
      ((μ • (blocks.get i₀).matA + lam • (blocks.get i₀).matB).mulVecLin))) :
    (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes.card + 2 ≤
      Module.finrank K (LinearMap.ker
        (μ • canonicalPencilA blocks + lam • canonicalPencilB blocks)) := by
  rw [(kerCanonicalPencilEquiv blocks μ lam).finrank_eq, Module.finrank_pi_fintype,
    card_kroneckerSizes_eq_sum_ite, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [hni₀, ↓reduceIte, zero_add, add_comm _ 2]
  refine Nat.add_le_add htwo (Finset.sum_le_sum fun i _ ↦ ?_)
  cases blocks.get i with
  | kronecker m =>
    simp only [isKronecker_kronecker, ↓reduceIte]
    exact one_le_finrank_ker_kronecker m μ lam
  | jordanFinite _ _ => simp
  | jordanInfty _ => simp

private lemma two_le_finrank_ker_of_eq_jordanFinite (b : SkewPencilBlock K) {r : ℕ} {μ₀ : K}
    (hb : b = .jordanFinite r μ₀) :
    2 ≤ Module.finrank K (LinearMap.ker (((1 : K) • b.matA + (-μ₀) • b.matB).mulVecLin)) := by
  subst hb
  have hmat : (1 : K) • (jordanFinite r μ₀).matA +
      (-μ₀) • (jordanFinite r μ₀).matB = jordanPairMatrix r (0 : K) (1 : K) := by
    rw [linearComb_jordanFinite_eq, one_mul, add_neg_cancel]
  rw [hmat]; exact two_le_finrank_ker_jordanPairMatrix_zero_one r

private lemma two_le_finrank_ker_of_eq_jordanInfty (b : SkewPencilBlock K) {r : ℕ}
    (hb : b = .jordanInfty r) :
    2 ≤ Module.finrank K (LinearMap.ker (((0 : K) • b.matA + (1 : K) • b.matB).mulVecLin)) := by
  subst hb; rw [linearComb_jordanInfty_eq]; exact two_le_finrank_ker_jordanPairMatrix_zero_one r

/-- If `blocks` contains at least one non-Kronecker (Jordan) block, then there exists a nonzero
scalar pair `(μ, λ) ≠ (0, 0)` where the kernel dimension exceeds the number of Kronecker blocks
by at least `2`. -/
theorem exists_ne_zero_finrank_ker_ge_add_two_of_not_all_isKronecker
    {blocks : List (SkewPencilBlock K)} (hNotKron : ¬ ∀ b ∈ blocks, b.IsKronecker) :
    ∃ p : K × K, p ≠ (0, 0) ∧
      (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes.card + 2 ≤
        Module.finrank K (LinearMap.ker
          (p.1 • canonicalPencilA blocks + p.2 • canonicalPencilB blocks)) := by
  push Not at hNotKron
  rcases hNotKron with ⟨b₀, hb₀, hnb₀⟩
  rcases List.mem_iff_get.mp hb₀ with ⟨i₀, rfl⟩
  cases hbi₀ : blocks.get i₀ with
  | kronecker m => exact absurd (hbi₀ ▸ isKronecker_kronecker m) hnb₀
  | jordanFinite r μ₀ =>
    exact ⟨(1, -μ₀), fun h ↦ one_ne_zero (congr_arg Prod.fst h),
      finrank_ker_ge_add_two_at_index blocks i₀ hnb₀ 1 (-μ₀)
        (two_le_finrank_ker_of_eq_jordanFinite (blocks.get i₀) hbi₀)⟩
  | jordanInfty r =>
    exact ⟨(0, 1), fun h ↦ one_ne_zero (congr_arg Prod.snd h),
      finrank_ker_ge_add_two_at_index blocks i₀ hnb₀ 0 1
        (two_le_finrank_ker_of_eq_jordanInfty (blocks.get i₀) hbi₀)⟩

private lemma finrank_ker_eq_zero_of_eq_jordanFinite (b : SkewPencilBlock K) {r : ℕ}
    {μ₀ lam : K} (hb : b = .jordanFinite r μ₀) (hne : (1 : K) * μ₀ + lam ≠ 0) :
    Module.finrank K (LinearMap.ker (((1 : K) • b.matA + lam • b.matB).mulVecLin)) = 0 := by
  subst hb
  have hker : LinearMap.ker (((1 : K) • (jordanFinite r μ₀).matA +
      lam • (jordanFinite r μ₀).matB).mulVecLin) = ⊥ := by
    rw [linearComb_jordanFinite_eq]; exact ker_jordanPairMatrix_eq_bot r (1 : K) hne
  rw [hker, finrank_bot]

private lemma finrank_ker_eq_zero_of_eq_jordanInfty (b : SkewPencilBlock K) {r : ℕ} {lam : K}
    (hb : b = .jordanInfty r) :
    Module.finrank K (LinearMap.ker (((1 : K) • b.matA + lam • b.matB).mulVecLin)) = 0 := by
  subst hb
  have hker : LinearMap.ker (((1 : K) • (jordanInfty r : SkewPencilBlock K).matA +
      lam • (jordanInfty r : SkewPencilBlock K).matB).mulVecLin) = ⊥ := by
    rw [linearComb_jordanInfty_eq]; exact ker_jordanPairMatrix_eq_bot r lam one_ne_zero
  rw [hker, finrank_bot]

/-- Over an infinite field `K`, every block list `blocks` admits a scalar `λ ∈ K` for which the
kernel dimension of `canonicalPencilA blocks + λ • canonicalPencilB blocks` equals the exact
number of Kronecker blocks. -/
theorem exists_finrank_ker_eq_card_kroneckerSizes [Infinite K]
    (blocks : List (SkewPencilBlock K)) :
    ∃ lam : K,
      Module.finrank K (LinearMap.ker
        (canonicalPencilA blocks + lam • canonicalPencilB blocks)) =
        (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes.card := by
  classical
  let bad : Finset K := (blocks.filterMap fun b ↦ match b with
    | .jordanFinite _ μ₀ => some (-μ₀) | _ => none).toFinset
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset bad
  refine ⟨lam, ?_⟩
  have h1 : canonicalPencilA blocks + lam • canonicalPencilB blocks =
      (1 : K) • canonicalPencilA blocks + lam • canonicalPencilB blocks := by simp
  rw [h1, (kerCanonicalPencilEquiv blocks 1 lam).finrank_eq, Module.finrank_pi_fintype,
    card_kroneckerSizes_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem := blocks.get_mem i
  cases hb : blocks.get i with
  | kronecker m =>
    simp only [isKronecker_kronecker, ↓reduceIte]
    exact finrank_ker_kronecker_eq_one m (fun h ↦ one_ne_zero (congr_arg Prod.fst h))
  | jordanFinite r μ₀ =>
    simp only [not_isKronecker_jordanFinite, ↓reduceIte]
    have hne : (1 : K) * μ₀ + lam ≠ 0 := fun heq ↦ hlam <|
      List.mem_toFinset.mpr <| List.mem_filterMap.mpr
        ⟨.jordanFinite r μ₀, hb ▸ hmem, by simp only [Option.some.injEq]; linear_combination -heq⟩
    exact finrank_ker_eq_zero_of_eq_jordanFinite _ rfl hne
  | jordanInfty r =>
    simp only [not_isKronecker_jordanInfty, ↓reduceIte]
    exact finrank_ker_eq_zero_of_eq_jordanInfty _ rfl

end ScalarKernels

section EquivTransport

/-- If `(V, A, B)` is simultaneously equivalent to a pure Kronecker block pencil `blocks` over a
field `K`, then for every nonzero scalar pair `(μ, λ) ≠ (0, 0)` the kernel dimension of
`μ • A + λ • B` equals `blocks.length`. -/
theorem finrank_ker_linearComb_eq_of_skewPencilEquiv_all_isKronecker {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A B : BilinForm K V} {blocks : List (SkewPencilBlock K)}
    (hKron : ∀ b ∈ blocks, b.IsKronecker)
    (e : SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks))
    {μ lam : K} (hne : (μ, lam) ≠ (0, 0)) :
    Module.finrank K (LinearMap.ker (μ • A + lam • B)) = blocks.length :=
  (e.finrank_ker_linearComb_eq μ lam).trans
    (finrank_ker_canonicalPencil_of_all_isKronecker hKron hne)

/-- If `(V, A, B)` is simultaneously equivalent to a block pencil `blocks` containing at least one
non-Kronecker (Jordan) block over a field `K`, then there exists `(μ, λ) ≠ (0, 0)` such that the
kernel dimension of `μ • A + λ • B` exceeds `kroneckerSizes.card` by at least `2`. -/
theorem exists_ne_zero_card_add_two_le_finrank_ker_of_skewPencilEquiv {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A B : BilinForm K V} {blocks : List (SkewPencilBlock K)}
    (hNotKron : ¬ ∀ b ∈ blocks, b.IsKronecker)
    (e : SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks)) :
    ∃ p : K × K, p ≠ (0, 0) ∧
      (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes.card + 2 ≤
        Module.finrank K (LinearMap.ker (p.1 • A + p.2 • B)) := by
  rcases exists_ne_zero_finrank_ker_ge_add_two_of_not_all_isKronecker hNotKron with
    ⟨p, hp, hle⟩
  exact ⟨p, hp, by simpa only [e.finrank_ker_linearComb_eq p.1 p.2] using hle⟩

end EquivTransport

end LinearMap.BilinForm
