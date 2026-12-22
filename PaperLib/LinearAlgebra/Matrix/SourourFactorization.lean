module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Sourour's Matrix Factorization Theorem

Proves Sourour's theorem (1986) over any field `K`: every non-scalar invertible `n × n` matrix
`A` (`2 ≤ n`) factors as `A = B * C` with `B, C` similar to upper triangular matrices of
prescribed nonzero diagonals `b, c` (`∏ i, b i * c i = A.det`), together with spectral,
unipotent, diagonalizability corollaries and `2 × 2` witnesses over `ℚ`.

## Main declarations

- `Matrix.exists_forall_mulVec_ne_smul_of_notMem_range_scalar`: non-eigenvectors of non-scalars.
- `Matrix.exists_isSimilar_upperTriangular_perm`: diagonal permutation of upper triangular form.
- `Matrix.sourour_factorization`, `Matrix.sourour_factorization_fintype`,
  `Matrix.sourour_factorization_linearOrder`: Sourour's factorization theorem.
- `Matrix.charpoly_eq_prod_of_isSimilar_upperTriangular`,
  `Matrix.sub_one_pow_card_eq_zero_of_isSimilar_upperTriangular_diag_one`,
  `Matrix.isSimilar_diagonal_of_isSimilar_upperTriangular_injective`: spectral corollaries.
- `Matrix.sourour_factorization_fin_two_witness`,
  `Matrix.not_sourour_factorization_scalar_witness`: `2 × 2` rational witnesses.

## References

* Kennett L. Dela Rosa, Juan Paolo C. Santos, *On commutators of unipotent matrices of index 2*,
  arXiv:2409.13339 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Polynomial

/-! ### 1. Non-eigenvectors of non-scalar matrices -/

section Semiring

/-- Every non-scalar square matrix `A : Matrix ι ι R` over a semiring admits a vector `v : ι → R`
that is not an eigenvector of `A`. -/
theorem exists_forall_mulVec_ne_smul_of_notMem_range_scalar {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [Semiring R] {A : Matrix ι ι R} (hA : A ∉ Set.range (Matrix.scalar ι)) :
    ∃ v : ι → R, ∀ c : R, A *ᵥ v ≠ c • v := by
  by_contra! hcon
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact hA ⟨0, by ext i; exact isEmptyElim i⟩
  · have hsingle (j : ι) : ∀ i, i ≠ j → A i j = 0 := by
      obtain ⟨c, hc⟩ := hcon (Pi.single j (1 : R))
      intro i hij; simpa [Matrix.mulVec_single, mul_one, hij] using congrFun hc i
    have hdiag (i : ι) : A i i = A i₀ i₀ := by
      by_cases hi0 : i = i₀
      · rw [hi0]
      · obtain ⟨c, hc⟩ := hcon (Pi.single i (1 : R) + Pi.single i₀ (1 : R))
        have hi' := congrFun hc i; have hi₀' := congrFun hc i₀
        simp only [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single, MulOpposite.op_one,
          one_smul, col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne (Ne.symm hi0),
          hsingle i₀ i hi0, hsingle i i₀ (Ne.symm hi0), add_zero, zero_add] at hi' hi₀'
        exact hi'.trans hi₀'.symm
    refine hA ⟨A i₀ i₀, ?_⟩
    ext i j; by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [hij, hsingle j i hij]

end Semiring

/-! ### 2. Permuting the diagonal of an upper triangular matrix up to similarity -/

section PermuteUpperTriangular

variable {K : Type*} [Field K]

private lemma isSimilar_reindex_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {A B : Matrix ι₁ ι₁ K}
    (h : IsSimilar A B) : IsSimilar (A.reindex e e) (B.reindex e e) := by
  obtain ⟨P, rfl⟩ := h; let φ := Matrix.reindexRingEquiv K e
  refine ⟨⟨φ P.val, φ P.inv, by rw [← map_mul, P.val_inv, map_one],
    by rw [← map_mul, P.inv_val, map_one]⟩, by simp [φ]⟩

private lemma reindex_mul_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (A B : Matrix ι₁ ι₁ K) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e :=
  ((Matrix.reindexRingEquiv K e).map_mul A B).symm

private def blockSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
  (finSumFinEquiv (m := 1) (n := k)).trans (finCongr (Nat.add_comm 1 k))

private lemma blockSumEquiv_inl {k : ℕ} : blockSumEquiv k (Sum.inl 0) = 0 := by
  ext; simp [blockSumEquiv]

private lemma blockSumEquiv_inr {k : ℕ} (j : Fin k) :
    blockSumEquiv k (Sum.inr j) = j.succ := by ext; simp [blockSumEquiv]

private lemma blockSumEquiv_symm_zero {k : ℕ} : (blockSumEquiv k).symm 0 = Sum.inl 0 :=
  (blockSumEquiv k).symm_apply_eq.mpr blockSumEquiv_inl.symm

private lemma blockSumEquiv_symm_succ {k : ℕ} (j : Fin k) :
    (blockSumEquiv k).symm j.succ = Sum.inr j :=
  (blockSumEquiv k).symm_apply_eq.mpr (blockSumEquiv_inr j).symm

private lemma conj_fromBlocks_padOne {k : ℕ} (P : (Matrix (Fin k) (Fin k) K)ˣ)
    (a : K) (b : Matrix (Fin 1) (Fin k) K) (c : Matrix (Fin k) (Fin 1) K)
    (D : Matrix (Fin k) (Fin k) K) :
    IsSimilar ((Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) b c D).reindex
        (blockSumEquiv k) (blockSumEquiv k))
      ((Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (b * P.inv) (P.val * c)
        (P.val * D * P.inv)).reindex (blockSumEquiv k) (blockSumEquiv k)) :=
  isSimilar_reindex_equiv (blockSumEquiv k)
    ⟨⟨Matrix.fromBlocks 1 0 0 P.val, Matrix.fromBlocks 1 0 0 P.inv,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩,
      by simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]⟩

private lemma exists_elim_superdiag {m : ℕ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hU : U.IsUpperTriangular)
    (j : Fin m) (hne : U j.castSucc j.castSucc ≠ U j.succ j.succ) :
    ∃ U' : Matrix (Fin (m + 1)) (Fin (m + 1)) K, IsSimilar U U' ∧ U'.IsUpperTriangular ∧
      U' j.castSucc j.succ = 0 ∧ ∀ i, U' i i = U i i := by
  let j0 := j.castSucc; let j1 := j.succ; let α : K := U j0 j1 / (U j0 j0 - U j1 j1)
  let U' := Matrix.transvection j0 j1 α * U * Matrix.transvection j0 j1 (-α)
  have hjlt : j0 < j1 := Fin.castSucc_lt_succ; have hU10 : U j1 j0 = 0 := hU hjlt
  have hU'_entry (a b : Fin (m + 1)) :
      U' a b = (if a = j0 then U j0 b + α * U j1 b else U a b) +
        (if b = j1 then (-α) * (if a = j0 then U j0 j0 + α * U j1 j0 else U a j0) else 0) := by
    have hM (x y : Fin (m + 1)) : (Matrix.transvection j0 j1 α * U) x y =
        if x = j0 then U j0 y + α * U j1 y else U x y := by by_cases hx : x = j0 <;> simp [hx]
    by_cases hb : b = j1 <;> simp [U', hb, hM]
  refine ⟨U', ⟨Matrix.GeneralLinearGroup.transvection j0 j1 (Fin.ne_of_lt hjlt) α, rfl⟩,
    ?_, ?_, fun i ↦ ?_⟩
  · intro a b hba; rw [hU'_entry a b]
    by_cases ha : a = j0 <;> by_cases hb : b = j1
    · exact False.elim (lt_asymm hjlt (ha ▸ hb ▸ hba))
    · simp only [ha, ↓reduceIte, hb, add_zero]
      rw [show U j0 b = 0 from hU (ha ▸ hba),
        show U j1 b = 0 from hU (lt_trans (ha ▸ hba) hjlt), mul_zero, add_zero]
    · simp only [ha, ↓reduceIte, hb]
      rw [show U a j1 = 0 from hU (hb ▸ hba),
        show U a j0 = 0 from hU (lt_trans hjlt (hb ▸ hba)), mul_zero, add_zero]
    · simp [ha, hb, hU hba]
  · rw [hU'_entry j0 j1]; simp only [↓reduceIte, hU10, mul_zero, add_zero]
    rw [show U j0 j1 + α * U j1 j1 + (-α) * U j0 j0 = U j0 j1 - α * (U j0 j0 - U j1 j1) by ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hne), sub_self]
  · rw [hU'_entry i i]; by_cases hi0 : i = j0
    · subst hi0; simp [Fin.ne_of_lt hjlt, hU10]
    · by_cases hi1 : i = j1
      · subst hi1; simp [hi0, hU10]
      · simp [hi0, hi1]

private lemma exists_swap_adjacent_of_zero {m : ℕ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hU : U.IsUpperTriangular)
    (j : Fin m) (hzero : U j.castSucc j.succ = 0) :
    let s : Equiv.Perm (Fin (m + 1)) := Equiv.swap j.castSucc j.succ
    ∃ U' : Matrix (Fin (m + 1)) (Fin (m + 1)) K,
      IsSimilar U U' ∧ U'.IsUpperTriangular ∧ ∀ i, U' i i = U (s i) (s i) := by
  intro s; let U' := U.reindex s s; have hs_symm : s.symm = s := Equiv.symm_swap _ _
  refine ⟨U', IsSimilar.reindex s U, ?_, fun i ↦ by simp [U', hs_symm]⟩
  intro a b hba; simp only [U', Matrix.reindex_apply, Matrix.submatrix_apply, hs_symm]
  have hsv (x : Fin (m + 1)) : (s x).val =
      if x.val = j.val then j.val + 1 else if x.val = j.val + 1 then j.val else x.val := by
    simp only [s, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> rfl
  by_cases h : a = j.succ ∧ b = j.castSucc
  · rcases h with ⟨rfl, rfl⟩; simp [s, hzero]
  · apply hU; rw [Fin.lt_def]; dsimp only [id_eq]; rw [hsv b, hsv a]
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, not_and] at h
    have : b.val < a.val := hba; split_ifs <;> omega

private lemma moveIndexToZero {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) K), U.IsUpperTriangular →
      ∃ V : Matrix (Fin (m + 1)) (Fin (m + 1)) K, IsSimilar U V ∧ V.IsUpperTriangular ∧
        V 0 0 = U ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        (∀ i : Fin m, i.val < k → V i.succ i.succ = U i.castSucc i.castSucc) ∧
        (∀ i : Fin m, k ≤ i.val → V i.succ i.succ = U i.succ i.succ)
  | 0, _, U, hU => ⟨U, IsSimilar.refl U, hU, rfl, fun _ hi ↦ by omega, fun _ _ ↦ rfl⟩
  | t + 1, hk, U, hU => by
    have ht : t ≤ m := Nat.le_of_succ_le hk; let j : Fin m := ⟨t, hk⟩
    by_cases heq : U j.castSucc j.castSucc = U j.succ j.succ
    · obtain ⟨V, hsim, hV, h00, hlt, hge⟩ := moveIndexToZero t ht U hU
      refine ⟨V, hsim, hV, h00.trans heq, fun i hi ↦ ?_, fun i hi ↦ hge i (Nat.le_of_succ_le hi)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hit | hit
      · exact hlt i hit
      · rw [(Fin.ext hit : i = j), hge j (le_refl t), heq]
    · obtain ⟨U₁, hsim₁, hU₁, hzero₁, hdiag₁⟩ := exists_elim_superdiag hU j heq
      obtain ⟨U₂, hsim₂, hU₂, hdiag₂⟩ := exists_swap_adjacent_of_zero hU₁ j hzero₁
      have hdiagU₂ (x : Fin (m + 1)) : U₂ x x =
          U (Equiv.swap j.castSucc j.succ x) (Equiv.swap j.castSucc j.succ x) := by
        rw [hdiag₂, hdiag₁]
      obtain ⟨V, hsimV, hV, h00, hlt, hge⟩ := moveIndexToZero t ht U₂ hU₂
      refine ⟨V, hsim₁.trans (hsim₂.trans hsimV), hV,
        by rw [h00]; change U₂ j.castSucc j.castSucc = U ⟨t + 1, _⟩ ⟨t + 1, _⟩
           rw [hdiagU₂, Equiv.swap_apply_left]; rfl,
        fun i hi ↦ ?_, fun i hi ↦ by
          rw [hge i (Nat.le_of_succ_le hi), hdiagU₂, Equiv.swap_apply_of_ne_of_ne
            (by simp [Fin.ext_iff, j]; omega) (by simp [Fin.ext_iff, j]; omega)]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hit | hit
      · rw [hlt i hit, hdiagU₂, Equiv.swap_apply_of_ne_of_ne
          (by simp [Fin.ext_iff, j]; omega) (by simp [Fin.ext_iff, j]; omega)]
      · rw [(Fin.ext hit : i = j), hge j (le_refl t), hdiagU₂, Equiv.swap_apply_right]

private lemma perm_rest_of_succAbove {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ τ : Equiv.Perm (Fin m), ∀ j : Fin m, (σ 0).succAbove (τ j) = σ j.succ := by
  let i₀ := σ 0
  let e1 : Fin m ≃ {y : Fin (m + 1) // y ≠ i₀} :=
    Equiv.ofBijective (fun j ↦ ⟨i₀.succAbove j, Fin.succAbove_ne i₀ j⟩)
      ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy; exact ⟨j, rfl⟩⟩
  let e2 : Fin m ≃ {y : Fin (m + 1) // y ≠ i₀} :=
    Equiv.ofBijective (fun j ↦ ⟨σ j.succ, fun h ↦ Fin.succ_ne_zero j (σ.injective h)⟩)
      ⟨fun _ _ h ↦ Fin.succ_injective _ (σ.injective (congrArg Subtype.val h)), fun x ↦ by
        rcases Fin.eq_zero_or_eq_succ (σ.symm x.val) with h0 | ⟨j, hj⟩
        · exact False.elim (x.property (by simpa [i₀] using congrArg σ h0))
        · exact ⟨j, Subtype.ext (by simpa [eq_comm] using congrArg σ hj)⟩⟩
  refine ⟨e2.trans e1.symm, fun j ↦ congrArg Subtype.val (e1.apply_symm_apply (e2 j))⟩

private lemma exists_isSimilar_upperTriangular_perm_fin :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) K), U.IsUpperTriangular →
      ∀ (σ : Equiv.Perm (Fin n)), ∃ U' : Matrix (Fin n) (Fin n) K,
        U'.IsUpperTriangular ∧ (∀ i, U' i i = U (σ i) (σ i)) ∧ IsSimilar U U'
  | 0, U, hU, _ => ⟨U, hU, fun i ↦ Fin.elim0 i, IsSimilar.refl U⟩
  | m + 1, U, hU, σ => by
    let i₀ := σ 0
    obtain ⟨V, hsimV, hV, h00, hlt, hge⟩ :=
      moveIndexToZero i₀.val (Nat.lt_succ_iff.mp i₀.isLt) U hU
    have hV_diag (j : Fin m) : V j.succ j.succ = U (i₀.succAbove j) (i₀.succAbove j) := by
      by_cases hj : j.val < i₀.val
      · rw [hlt j hj, Fin.succAbove_of_castSucc_lt i₀ j hj]
      · rw [hge j (Nat.le_of_not_lt hj), Fin.succAbove_of_le_castSucc i₀ j
          (Fin.le_def.mpr (Nat.le_of_not_lt hj))]
    let W := V.submatrix Fin.succ Fin.succ; obtain ⟨τ, hτ⟩ := perm_rest_of_succAbove σ
    obtain ⟨W', hW', hW'diag, P, hP⟩ := exists_isSimilar_upperTriangular_perm_fin W
      (fun _ _ h ↦ hV (Fin.succ_lt_succ_iff.mpr h)) τ
    let eS := blockSumEquiv m
    let r : Matrix (Fin 1) (Fin m) K := Matrix.of fun _ j ↦ V 0 j.succ
    have hV_blk : (Matrix.fromBlocks (Matrix.of fun _ _ ↦ V 0 0) r 0 W).reindex eS eS = V := by
      ext i j; refine Fin.cases (fun j ↦ Fin.cases ?_ ?_ j) (fun i' j ↦ Fin.cases ?_ ?_ j) i j
      · simp [eS, blockSumEquiv_symm_zero]
      · intro j'; simp [eS, blockSumEquiv_symm_zero, blockSumEquiv_symm_succ, r]
      · simp only [eS, Matrix.reindex_apply, Matrix.submatrix_apply, blockSumEquiv_symm_zero,
          blockSumEquiv_symm_succ, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact (hV (Fin.succ_pos i')).symm
      · intro j'; simp [eS, blockSumEquiv_symm_succ, W]
    let U' := (Matrix.fromBlocks (Matrix.of fun _ _ ↦ V 0 0) (r * P.inv) 0 W').reindex eS eS
    have hsimU' : IsSimilar V U' := by
      have hsim := conj_fromBlocks_padOne P (V 0 0) r 0 W
      change IsSimilar ((Matrix.fromBlocks (Matrix.of fun _ _ ↦ V 0 0) r 0 W).reindex eS eS) _
        at hsim
      rwa [hV_blk, Matrix.mul_zero, hP] at hsim
    refine ⟨U', ?_, fun i ↦ ?_, hsimV.trans hsimU'⟩
    · intro a b hba; induction a using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ hba)
      | succ a' => induction b using Fin.cases with
        | zero => simp [U', eS, blockSumEquiv_symm_zero, blockSumEquiv_symm_succ]
        | succ b' =>
          simpa [U', eS, blockSumEquiv_symm_succ] using hW' (Fin.succ_lt_succ_iff.mp hba)
    · induction i using Fin.cases with
      | zero => simpa [U', eS, blockSumEquiv_symm_zero] using h00
      | succ j =>
        simpa [U', eS, blockSumEquiv_symm_succ, hW'diag j, W] using
          (hV_diag (τ j)).trans (congrArg (fun x ↦ U x x) (hτ j))

/-- Any upper triangular matrix `U : Matrix ι ι K` over a field `K` is similar to an upper
triangular matrix `U'` whose diagonal entries are permuted by `σ : Equiv.Perm ι`. -/
theorem exists_isSimilar_upperTriangular_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (U : Matrix ι ι K) (hU : U.IsUpperTriangular) (σ : Equiv.Perm ι) :
    ∃ U' : Matrix ι ι K,
      U'.IsUpperTriangular ∧ (∀ i, U' i i = U (σ i) (σ i)) ∧ IsSimilar U U' := by
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let U₀ := U.reindex e.toEquiv e.toEquiv
  obtain ⟨U₀', hU₀', hdiag₀, hsim₀⟩ := exists_isSimilar_upperTriangular_perm_fin U₀
    (fun _ _ h ↦ hU (e.symm.strictMono h)) ((e.toEquiv.symm.trans σ).trans e.toEquiv)
  refine ⟨U₀'.reindex e.toEquiv.symm e.toEquiv.symm, fun _ _ h ↦ hU₀' (e.strictMono h),
    fun i ↦ by simp [U₀, hdiag₀ (e i)], ?_⟩
  have hsim_re := isSimilar_reindex_equiv e.toEquiv.symm hsim₀
  rwa [show U₀.reindex e.toEquiv.symm e.toEquiv.symm = U by ext i j; simp [U₀]] at hsim_re

end PermuteUpperTriangular

/-! ### 3. Sourour's factorization theorem -/

section SourourTheorem

variable {K : Type*} [Field K]

private lemma sourour_factorization_fin_two {A : Matrix (Fin 2) (Fin 2) K}
    (hns : A ∉ Set.range (Matrix.scalar (Fin 2))) {b c : Fin 2 → K}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i, c i ≠ 0) (hdet : (∏ i, b i * c i) = A.det) :
    ∃ B C : Matrix (Fin 2) (Fin 2) K, A = B * C ∧
      (∃ U : Matrix (Fin 2) (Fin 2) K,
        U.IsUpperTriangular ∧ (∀ i, U i i = b i) ∧ IsSimilar B U) ∧
      (∃ V : Matrix (Fin 2) (Fin 2) K,
        V.IsUpperTriangular ∧ (∀ i, V i i = c i) ∧ IsSimilar C V) := by
  have hdet_ne : A.det ≠ 0 := by
    rw [← hdet, Fin.prod_univ_two]
    exact mul_ne_zero (mul_ne_zero (hb 0) (hc 0)) (mul_ne_zero (hb 1) (hc 1))
  let B₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => b 0 | 0, 1 => A.trace - (b 0 * c 0 + b 1 * c 1) | 1, 0 => 0 | 1, 1 => b 1
  let C₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => c 0 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => c 1
  have hB₀_tri : B₀.IsUpperTriangular := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [B₀]
  let V₀ := C₀.reindex (Equiv.swap 0 1) (Equiv.swap 0 1)
  have hV₀_tri : V₀.IsUpperTriangular := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [V₀, C₀]
  obtain ⟨V, hV_tri, hV_diag, hV_sim⟩ :=
    exists_isSimilar_upperTriangular_perm V₀ hV₀_tri (Equiv.swap 0 1)
  have hM_tr : (B₀ * C₀).trace = A.trace := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, B₀, C₀]; ring
  have hM_det : (B₀ * C₀).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two, ← hdet, Fin.prod_univ_two]
    simp [B₀, C₀]; ring
  have hM_ns : B₀ * C₀ ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨a, ha⟩; have h10 := congrFun (congrFun ha 1) 0
    simp [B₀, C₀, Matrix.mul_apply, Fin.sum_univ_two] at h10; exact hb 1 h10.symm
  let gA := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet_ne
  let gM := Matrix.GeneralLinearGroup.mkOfDetNeZero (B₀ * C₀) (hM_det ▸ hdet_ne)
  obtain ⟨P, hP⟩ := isConj_iff.mp <| (TauCeti.isConj_iff_of_notMem_range_scalar
    (g := gA) (h := gM) hns hM_ns).mpr ⟨hM_tr.symm, hM_det.symm⟩
  have hA_eq : A = (P⁻¹ : GL (Fin 2) K).val * (B₀ * C₀) * P.val := by
    simpa [gA, gM, Units.val_mul, Matrix.mul_assoc] using
      congrArg Units.val (show gA = P⁻¹ * gM * P by rw [← hP]; group)
  let B := (P⁻¹ : GL (Fin 2) K).val * B₀ * P.val; let C := (P⁻¹ : GL (Fin 2) K).val * C₀ * P.val
  refine ⟨B, C, ?_, ⟨B₀, hB₀_tri, fun i ↦ by fin_cases i <;> rfl,
      ⟨P, by simp [B, Matrix.mul_assoc]⟩⟩,
    ⟨V, hV_tri, fun i ↦ by rw [hV_diag i]; fin_cases i <;> rfl,
      (show IsSimilar C C₀ from ⟨P, by simp [C, Matrix.mul_assoc]⟩).trans
        ((IsSimilar.reindex (Equiv.swap 0 1) C₀).trans hV_sim)⟩⟩
  rw [hA_eq]; simp only [B, C, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.val, Units.mul_inv, Matrix.one_mul]

private lemma basis_from_non_eigenvector {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) K} {v₀ : Fin (k + 1) → K}
    (hv₀ : ∀ c : K, A *ᵥ v₀ ≠ c • v₀) (μ₀ : K) :
    ∃ bas : Module.Basis (Fin (k + 1)) K (Fin (k + 1) → K),
      bas 0 = v₀ ∧ bas 1 = A *ᵥ v₀ - μ₀ • v₀ := by
  classical
  let v₁ : Fin (k + 1) → K := A *ᵥ v₀ - μ₀ • v₀
  have hli : LinearIndependent K ![v₀, v₁] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    rw [Fin.sum_univ_two] at hg; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hcomb : g 1 • (A *ᵥ v₀) = (g 1 * μ₀ - g 0) • v₀ := by
        calc g 1 • (A *ᵥ v₀) = g 1 • (v₁ + μ₀ • v₀) := by simp [v₁]
          _ = (g 0 • v₀ + g 1 • v₁) + (g 1 * μ₀ - g 0) • v₀ := by
              rw [smul_add, smul_smul, sub_smul]; abel
          _ = (g 1 * μ₀ - g 0) • v₀ := by rw [hg, zero_add]
      exact hv₀ ((g 1)⁻¹ * (g 1 * μ₀ - g 0)) <| by
        rw [← smul_smul, ← hcomb, smul_smul, inv_mul_cancel₀ h1, one_smul]
    have hg0 : g 0 = 0 := (smul_eq_zero.mp (by simpa [hg1] using hg)).resolve_right <|
      fun (h : v₀ = 0) ↦ hv₀ 0 (by simp [h])
    intro i; fin_cases i <;> assumption
  let s := hli.linearIndepOn_id.extend (Set.subset_univ _)
  let b_ext := Module.Basis.extend hli.linearIndepOn_id
  have hv0_mem : v₀ ∈ s := Module.Basis.subset_extend _ ⟨0, rfl⟩
  have hv1_mem : v₁ ∈ s := Module.Basis.subset_extend _ ⟨1, rfl⟩
  have hv01_ne : (⟨v₀, hv0_mem⟩ : s) ≠ ⟨v₁, hv1_mem⟩ := fun h ↦ hv₀ (1 + μ₀) <| by
    rw [add_smul, one_smul]; exact eq_add_of_sub_eq (Subtype.ext_iff.mp h).symm
  have : Finite s := Module.Finite.finite_basis b_ext; let _ft : Fintype s := Fintype.ofFinite _
  have hcard : Fintype.card s = k + 1 := by
    rw [← Module.finrank_eq_card_basis b_ext, Module.finrank_fin_fun]
  let e1 := (Fintype.equivFinOfCardEq hcard).symm
  let e2 := e1.trans (Equiv.swap (e1 0) ⟨v₀, hv0_mem⟩)
  have he2_0 : e2 0 = ⟨v₀, hv0_mem⟩ := by simp [e2]
  have hne0 : e2.symm ⟨v₁, hv1_mem⟩ ≠ 0 := fun h ↦
    hv01_ne (by rw [← he2_0, ← h, e2.apply_symm_apply])
  have h01_fin : (0 : Fin (k + 1)) ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)] at this
  let e := (Equiv.swap (1 : Fin (k + 1)) (e2.symm ⟨v₁, hv1_mem⟩)).trans e2
  refine ⟨b_ext.reindex e.symm, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    dsimp only [e]; rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01_fin hne0.symm, he2_0]
    exact Module.Basis.extend_apply_self _ _
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, show e 1 = ⟨v₁, hv1_mem⟩ by simp [e]]
    exact Module.Basis.extend_apply_self _ _

private lemma exists_conj_col_zero_succ {k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
    (hns : A ∉ Set.range (Matrix.scalar (Fin (k + 1)))) (μ₀ : K) :
    ∃ A₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K, IsSimilar A A₀ ∧ A₀ 0 0 = μ₀ ∧
      A₀ 1 0 = 1 ∧ ∀ j : Fin k, j.val ≠ 0 → A₀ j.succ 0 = 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_forall_mulVec_ne_smul_of_notMem_range_scalar hns
  obtain ⟨bas, hbas0, hbas1⟩ := basis_from_non_eigenvector hk hv₀ μ₀
  let e_bas := (Pi.basisFun K (Fin (k + 1))).equiv bas (Equiv.refl _)
  let P := LinearMap.toMatrixAlgEquiv' e_bas.toLinearMap
  let Pinv := LinearMap.toMatrixAlgEquiv' e_bas.symm.toLinearMap
  have hvi : P * Pinv = 1 := by
    rw [← map_mul, show e_bas.toLinearMap * e_bas.symm.toLinearMap = 1 from
      LinearMap.ext e_bas.apply_symm_apply, map_one]
  have hiv : Pinv * P = 1 := by
    rw [← map_mul, show e_bas.symm.toLinearMap * e_bas.toLinearMap = 1 from
      LinearMap.ext e_bas.symm_apply_apply, map_one]
  let A₀ := Pinv * A * P
  have hP (j : Fin (k + 1)) : P *ᵥ Pi.basisFun K (Fin (k + 1)) j = bas j := by
    change (Matrix.toLinAlgEquiv' P) (Pi.basisFun K (Fin (k + 1)) j) = bas j
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', LinearEquiv.coe_toLinearMap,
        Module.Basis.equiv_apply,
      Equiv.refl_apply]
  have hPinv (j : Fin (k + 1)) : Pinv *ᵥ bas j = Pi.basisFun K (Fin (k + 1)) j := by
    rw [← hP j, Matrix.mulVec_mulVec, hiv, Matrix.one_mulVec]
  have hcol0 : A₀ *ᵥ Pi.basisFun K (Fin (k + 1)) 0 =
      μ₀ • Pi.basisFun K (Fin (k + 1)) 0 + Pi.basisFun K (Fin (k + 1)) 1 := by
    calc A₀ *ᵥ Pi.basisFun K (Fin (k + 1)) 0 = Pinv *ᵥ (A *ᵥ v₀) := by
          dsimp only [A₀]; rw [← Matrix.mulVec_mulVec, hP 0, hbas0, ← Matrix.mulVec_mulVec]
      _ = Pinv *ᵥ (A *ᵥ v₀ - μ₀ • v₀) + μ₀ • (Pinv *ᵥ v₀) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, sub_add_cancel]
      _ = μ₀ • Pi.basisFun K (Fin (k + 1)) 0 + Pi.basisFun K (Fin (k + 1)) 1 := by
          rw [← hbas1, ← hbas0, hPinv 1, hPinv 0]; exact add_comm _ _
  have hentry (i : Fin (k + 1)) : A₀ i 0 =
      (μ₀ • Pi.basisFun K (Fin (k + 1)) 0 + Pi.basisFun K (Fin (k + 1)) 1) i := by
    simpa [Matrix.mulVec_single, Pi.basisFun_apply] using congrFun hcol0 i
  have h01 : (0 : Fin (k + 1)) ≠ 1 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
  refine ⟨A₀, ⟨⟨Pinv, P, hiv, hvi⟩, rfl⟩, by rw [hentry 0]; simp [Pi.basisFun_apply, h01],
    by rw [hentry 1]; simp [Pi.basisFun_apply, h01.symm], fun j hj ↦ ?_⟩
  have hj1 : j.succ ≠ 1 := fun h ↦ hj (by
    have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)] at hv; omega)
  rw [hentry j.succ]; simp [Pi.basisFun_apply, Fin.succ_ne_zero j, hj1]

private lemma det_col_zero_schur {k : ℕ} {μ₀ : K} (hμ₀ : μ₀ ≠ 0)
    (A₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (h00 : A₀ 0 0 = μ₀)
    (e₀' : Fin k → K) (hcol : ∀ i : Fin k, A₀ i.succ 0 = e₀' i) :
    let r : Fin k → K := fun j ↦ A₀ 0 j.succ
    let A₁ : Matrix (Fin k) (Fin k) K := fun i j ↦ A₀ i.succ j.succ
    let M : Matrix (Fin k) (Fin k) K := A₁ - μ₀⁻¹ • Matrix.vecMulVec e₀' r
    A₀.det = μ₀ * M.det := by
  intro r A₁ M; let eS := blockSumEquiv k
  let L_s : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) K :=
    Matrix.fromBlocks 1 0 (Matrix.of fun i _ ↦ μ₀⁻¹ * e₀' i) 1
  let U_s : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) K :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ μ₀) (Matrix.of fun _ j ↦ r j) 0 M
  have hLU : A₀.reindex eS.symm eS.symm = L_s * U_s := by
    have hmul : L_s * U_s = Matrix.fromBlocks (Matrix.of fun _ _ ↦ μ₀) (Matrix.of fun _ j ↦ r j)
        (Matrix.of fun i _ ↦ e₀' i) A₁ := by
      dsimp only [L_s, U_s]; rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul]; congr 1
      · ext i j; fin_cases j; simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
        change μ₀⁻¹ * e₀' i * μ₀ = e₀' i
        rw [mul_comm μ₀⁻¹ (e₀' i), mul_assoc, inv_mul_cancel₀ hμ₀, mul_one]
      · ext i j; simp [M, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, mul_comm,
          mul_left_comm]
    rw [hmul]; ext a b; rcases a with a1 | a2 <;> rcases b with b1 | b2
    · fin_cases a1; fin_cases b1; simp [eS, blockSumEquiv_inl, h00]
    · fin_cases a1; simp [eS, blockSumEquiv_inl, blockSumEquiv_inr, r]
    · fin_cases b1; simp [eS, blockSumEquiv_inl, blockSumEquiv_inr, hcol a2]
    · simp only [eS, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        blockSumEquiv_inr, Matrix.fromBlocks_apply₂₂]; rfl
  rw [← Matrix.det_reindex_self eS.symm A₀, hLU, Matrix.det_mul,
    show L_s.det = 1 by dsimp only [L_s]; simp,
    show U_s.det = μ₀ * M.det by
      dsimp only [U_s]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]; simp,
    one_mul]

private lemma tweak_scalar_schur {k : ℕ} (hk : 2 ≤ k) {μ₀ lam : K}
    (hμ₀ : μ₀ ≠ 0) (hlam : lam ≠ 0) (A₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
    (h00 : A₀ 0 0 = μ₀) (h10 : A₀ 1 0 = 1)
    (hcol : ∀ j : Fin k, j.val ≠ 0 → A₀ j.succ 0 = 0)
    (hM : (Matrix.of (fun i j : Fin k ↦ A₀ i.succ j.succ) -
      μ₀⁻¹ • Matrix.vecMulVec (Pi.single (⟨0, by omega⟩ : Fin k) (1 : K))
        (fun j : Fin k ↦ A₀ 0 j.succ)) = Matrix.scalar (Fin k) lam) :
    let e0 : Fin k := ⟨0, by omega⟩; let j₂ : Fin (k + 1) := ⟨2, by omega⟩
    let A₀' := Matrix.transvection 0 j₂ 1 * A₀ * Matrix.transvection 0 j₂ (-1)
    let M' := Matrix.of (fun i j : Fin k ↦ A₀' i.succ j.succ) -
      μ₀⁻¹ • Matrix.vecMulVec (Pi.single e0 1) (fun j : Fin k ↦ A₀' 0 j.succ)
    IsSimilar A₀ A₀' ∧ A₀' 0 0 = μ₀ ∧ A₀' 1 0 = 1 ∧
      (∀ j : Fin k, j.val ≠ 0 → A₀' j.succ 0 = 0) ∧ M' ∉ Set.range (Matrix.scalar (Fin k)) := by
  intro e0 j₂ A₀' M'; let j₁ : Fin k := ⟨1, by omega⟩
  have h02 : (0 : Fin (k + 1)) ≠ j₂ := by simp [j₂, Fin.ext_iff]
  have h10_fin : (1 : Fin (k + 1)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)] at this
  have h10_k : j₁ ≠ e0 := by simp [j₁, e0, Fin.ext_iff]
  have h2_succ : j₂ = j₁.succ := rfl
  have he0_succ : e0.succ = (1 : Fin (k + 1)) := by
    ext; simp [e0, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
  have hA'_col (i : Fin (k + 1)) : A₀' i 0 = if i = 0 then A₀ 0 0 + A₀ j₂ 0 else A₀ i 0 := by
    dsimp only [A₀']; rw [Matrix.mul_transvection_apply_of_ne 0 j₂ i 0 h02 (-1) _]
    by_cases hi : i = 0 <;> simp [hi]
  have hA_20 : A₀ j₂ 0 = 0 := by rw [h2_succ]; exact hcol j₁ (by simp [j₁])
  have hM01_eq : A₀ 0 j₂ - μ₀ * A₀ 1 j₂ = 0 := by
    have h01 := congrFun (congrFun hM e0) j₁
    simp only [e0, j₁, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul, Matrix.scalar_apply] at h01
    rw [he0_succ, ← h2_succ, Matrix.diagonal_apply_ne _ h10_k.symm] at h01
    rw [show A₀ 0 j₂ - μ₀ * A₀ 1 j₂ = -μ₀ * (A₀ 1 j₂ - μ₀⁻¹ * A₀ 0 j₂) by
      rw [mul_sub, neg_mul, neg_mul, ← mul_assoc, mul_inv_cancel₀ hμ₀]; ring, h01, mul_zero]
  have hA_22 : A₀ j₂ j₂ = lam := by
    have h11 := congrFun (congrFun hM j₁) j₁
    dsimp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply] at h11
    rw [Pi.single_eq_of_ne h10_k] at h11
    simp only [zero_mul, mul_zero, sub_zero, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq] at h11
    rwa [← h2_succ] at h11
  have hA'02 : A₀' 0 j₂ = A₀ 0 j₂ + lam - μ₀ := by
    simp [A₀', Matrix.mul_transvection_apply_same, sub_eq_add_neg, h00, hA_20, hA_22]
  have hA'12 : A₀' 1 j₂ = A₀ 1 j₂ - 1 := by
    dsimp only [A₀']
    rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ h10_fin,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ h10_fin, h10]; ring
  have hM'01 : M' e0 j₁ = -(μ₀⁻¹ * lam) := by
    simp only [M', Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul, he0_succ, ← h2_succ, hA'12, hA'02]
    rw [show A₀ 1 j₂ = μ₀⁻¹ * A₀ 0 j₂ by
        rw [sub_eq_zero.mp hM01_eq, ← mul_assoc, inv_mul_cancel₀ hμ₀, one_mul],
      show μ₀⁻¹ * A₀ 0 j₂ - 1 - μ₀⁻¹ * (A₀ 0 j₂ + lam - μ₀) =
        -(μ₀⁻¹ * lam) + (μ₀⁻¹ * μ₀ - 1) by ring, inv_mul_cancel₀ hμ₀, sub_self, add_zero]
  refine ⟨⟨Matrix.GeneralLinearGroup.transvection 0 j₂ h02 1, rfl⟩,
    by simp [hA'_col 0, h00, hA_20], by simp [hA'_col 1, h10_fin, h10],
    fun j hj ↦ by simp [hA'_col j.succ, Fin.succ_ne_zero j, hcol j hj], ?_⟩
  rintro ⟨s, hs⟩; have h01 := congrFun (congrFun hs e0) j₁
  rw [hM'01, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h10_k.symm] at h01
  exact mul_ne_zero (inv_ne_zero hμ₀) hlam (neg_eq_zero.mp h01.symm)

private lemma sourour_lift_step {k : ℕ} (b c : Fin (k + 1) → K) (hb0 : b 0 ≠ 0) (hc0 : c 0 ≠ 0)
    (A₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (h00 : A₀ 0 0 = b 0 * c 0)
    (e₀' : Fin k → K) (hcol : ∀ i : Fin k, A₀ i.succ 0 = e₀' i)
    (B' C' U' V' : Matrix (Fin k) (Fin k) K)
    (hM : (Matrix.of (fun i j : Fin k ↦ A₀ i.succ j.succ) -
      (b 0 * c 0)⁻¹ • Matrix.vecMulVec e₀' (fun j : Fin k ↦ A₀ 0 j.succ)) = B' * C')
    (hU'_tri : U'.IsUpperTriangular) (hU'_diag : ∀ i, U' i i = b i.succ) (hB' : IsSimilar B' U')
    (hV'_tri : V'.IsUpperTriangular) (hV'_diag : ∀ i, V' i i = c i.succ) (hC' : IsSimilar C' V') :
    ∃ B₀ C₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K, A₀ = B₀ * C₀ ∧
      (∃ U : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
        U.IsUpperTriangular ∧ (∀ i, U i i = b i) ∧ IsSimilar B₀ U) ∧
      (∃ V : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
        V.IsUpperTriangular ∧ (∀ i, V i i = c i) ∧ IsSimilar C₀ V) := by
  let r : Fin k → K := fun j ↦ A₀ 0 j.succ; let eS := blockSumEquiv k
  let cvec : Matrix (Fin k) (Fin 1) K := Matrix.of fun i _ ↦ (c 0)⁻¹ * e₀' i
  let rvec : Matrix (Fin 1) (Fin k) K := Matrix.of fun _ j ↦ (b 0)⁻¹ * r j
  let B_blk := Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ b 0) 0 cvec B'
  let C_blk := Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ c 0) rvec 0 C'
  let B₀ := B_blk.reindex eS eS; let C₀ := C_blk.reindex eS eS
  have hBC : A₀ = B₀ * C₀ := by
    have hprod_blk : B_blk * C_blk = A₀.reindex eS.symm eS.symm := by
      dsimp only [B_blk, C_blk]; rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
      ext a b_idx; rcases a with a1 | a2 <;> rcases b_idx with b1 | b2
      · fin_cases a1; fin_cases b1; simp [eS, blockSumEquiv_inl, h00, Matrix.mul_apply]
      · fin_cases a1
        simp [eS, blockSumEquiv_inl, blockSumEquiv_inr, rvec, r, Matrix.mul_apply,
          ← mul_assoc, mul_inv_cancel₀ hb0]
      · obtain rfl : b1 = 0 := Subsingleton.elim _ _
        simp only [eS, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Fintype.sum_unique,
          Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          blockSumEquiv_inl, blockSumEquiv_inr, cvec]
        change (c 0)⁻¹ * e₀' a2 * c 0 = A₀ a2.succ 0
        rw [hcol a2, mul_comm (c 0)⁻¹, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      · have hentry := congrFun (congrFun hM a2) b2
        simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, sub_eq_iff_eq_add] at hentry
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, eS, blockSumEquiv_inr, Matrix.mul_apply,
          Fintype.sum_unique, cvec, rvec, r, Matrix.of_apply]
        rw [← Matrix.mul_apply, hentry, _root_.mul_inv_rev]; ring
    rw [reindex_mul_reindex eS B_blk C_blk, hprod_blk]; ext i j; simp
  obtain ⟨P, hP⟩ := hB'
  let B₁ :=
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ b 0) 0 (P.val * cvec) U').reindex eS eS
  have hB₁_sub (i j : Fin k) : B₁ i.succ j.succ = U' i j := by
    simp [B₁, eS, blockSumEquiv_symm_succ]
  let rot : Equiv.Perm (Fin (k + 1)) := (finRotate (k + 1)).symm; let B₂ := B₁.reindex rot rot
  have hB₂_tri : B₂.IsUpperTriangular := by
    intro x y hyx; simp only [B₂, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl
    · let y' : Fin k := ⟨y.val, lt_trans (hyx : y.val < x'.val) x'.isLt⟩
      rw [show rot.symm x'.castSucc = x'.succ from finRotate_of_lt x'.isLt,
        show rot.symm y = y'.succ from finRotate_of_lt y'.isLt, hB₁_sub x' y']
      exact hU'_tri (show y' < x' from hyx)
    · let y' : Fin k := ⟨y.val, hyx⟩
      rw [show rot.symm (Fin.last k) = 0 from finRotate_last,
        show rot.symm y = y'.succ from finRotate_of_lt hyx]
      simp [B₁, eS, blockSumEquiv_symm_zero, blockSumEquiv_symm_succ]
  obtain ⟨U, hU_tri, hU_diag, hU_sim⟩ := exists_isSimilar_upperTriangular_perm B₂ hB₂_tri rot
  have hU_diag' (i : Fin (k + 1)) : U i i = b i := by
    rw [hU_diag i]; simp only [B₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    exact Fin.cases (by simp [B₁, eS, blockSumEquiv_symm_zero])
      (fun j ↦ by rw [hB₁_sub j j, hU'_diag j]) i
  obtain ⟨Q, hQ⟩ := hC'
  let V :=
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ c 0) (rvec * Q.inv) 0 V').reindex eS eS
  have hV_tri : V.IsUpperTriangular := by
    intro x y hyx; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
    · exact absurd hyx (Fin.not_lt_zero _)
    · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
      · simp [V, eS, blockSumEquiv_symm_zero, blockSumEquiv_symm_succ]
      · simpa [V, eS, blockSumEquiv_symm_succ] using hV'_tri (Fin.succ_lt_succ_iff.mp hyx)
  refine ⟨B₀, C₀, hBC,
    ⟨U, hU_tri, hU_diag',
      (by have h := conj_fromBlocks_padOne P (b 0) 0 cvec B'; rwa [Matrix.zero_mul, hP] at h :
        IsSimilar B₀ B₁).trans ((IsSimilar.reindex rot B₁).trans hU_sim)⟩,
    ⟨V, hV_tri, Fin.cases (by simp [V, eS, blockSumEquiv_symm_zero])
      (fun j ↦ by simp [V, eS, blockSumEquiv_symm_succ, hV'_diag j]),
      by have h := conj_fromBlocks_padOne Q (c 0) rvec 0 C'; rwa [Matrix.mul_zero, hQ] at h⟩⟩

private theorem sourour_factorization_nat :
    ∀ {n : ℕ}, 2 ≤ n →
      ∀ {A : Matrix (Fin n) (Fin n) K}, A ∉ Set.range (Matrix.scalar (Fin n)) →
        ∀ {b c : Fin n → K}, (∀ i, b i ≠ 0) → (∀ i, c i ≠ 0) → (∏ i, b i * c i) = A.det →
          ∃ B C : Matrix (Fin n) (Fin n) K, A = B * C ∧
            (∃ U : Matrix (Fin n) (Fin n) K,
              U.IsUpperTriangular ∧ (∀ i, U i i = b i) ∧ IsSimilar B U) ∧
            (∃ V : Matrix (Fin n) (Fin n) K,
              V.IsUpperTriangular ∧ (∀ i, V i i = c i) ∧ IsSimilar C V)
  | 0, hn, _, _, _, _, _, _, _ | 1, hn, _, _, _, _, _, _, _ => by omega
  | 2, _, A, hns, b, c, hb, hc, hdet => sourour_factorization_fin_two hns hb hc hdet
  | k + 3, _, A, hns, b, c, hb, hc, hdet => by
    let n := k + 2; have hn : 2 ≤ n := by omega
    let μ₀ : K := b 0 * c 0; have hμ₀ : μ₀ ≠ 0 := mul_ne_zero (hb 0) (hc 0)
    let e0 : Fin n := ⟨0, by omega⟩; let e₀' : Fin n → K := Pi.single e0 1
    have he0_succ : e0.succ = (1 : Fin (n + 1)) := by
      ext; simp [e0, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
    obtain ⟨A₀, hA₀_sim, h00, h10, hcol⟩ := exists_conj_col_zero_succ (by omega : 1 ≤ n) A hns μ₀
    have hcol' (i : Fin n) : A₀ i.succ 0 = e₀' i := by
      by_cases hi : i = e0
      · subst hi; simp [e₀', he0_succ, h10]
      · simp [e₀', hi, hcol i (fun h ↦ hi (Fin.ext h))]
    let M : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j : Fin n ↦ A₀ i.succ j.succ) -
      μ₀⁻¹ • Matrix.vecMulVec e₀' (fun j : Fin n ↦ A₀ 0 j.succ)
    have hdet_prod : (∏ i : Fin (n + 1), b i * c i) = μ₀ * ∏ j : Fin n, b j.succ * c j.succ :=
      Fin.prod_univ_succ fun i ↦ b i * c i
    suffices hstep : ∀ (A_cur : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
        IsSimilar A A_cur → A_cur 0 0 = μ₀ → (∀ i : Fin n, A_cur i.succ 0 = e₀' i) →
        (Matrix.of (fun i j : Fin n ↦ A_cur i.succ j.succ) -
          μ₀⁻¹ • Matrix.vecMulVec e₀' (fun j : Fin n ↦ A_cur 0 j.succ)) ∉
          Set.range (Matrix.scalar (Fin n)) → _ by
      by_cases hM_sc : M ∈ Set.range (Matrix.scalar (Fin n))
      · obtain ⟨lam, hlam_eq⟩ := hM_sc
        have hM_det_ne : M.det ≠ 0 := fun h0 ↦ mul_ne_zero hμ₀ (Finset.prod_ne_zero_iff.mpr
            fun (i : Fin n) _ ↦ mul_ne_zero (hb i.succ) (hc i.succ)) <| by
          have hdet0 := det_col_zero_schur hμ₀ A₀ h00 e₀' hcol'
          rw [← hdet_prod, hdet, hA₀_sim.det_eq, show A₀.det = μ₀ * M.det from hdet0,
            h0, mul_zero]
        have hlam_ne : lam ≠ 0 := fun h0 ↦ by
          have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
          exact hM_det_ne (by rw [← hlam_eq, h0, map_zero, Matrix.det_zero])
        obtain ⟨hA₀'_sim, hA₀'00, hA₀'10, hA₀'rest, hM'_ns⟩ :=
          tweak_scalar_schur hn hμ₀ hlam_ne A₀ h00 h10 hcol hlam_eq.symm
        let j₂ : Fin (n + 1) := ⟨2, by omega⟩
        have hA₀'_col (i : Fin n) : (Matrix.transvection (0 : Fin (n + 1)) j₂ (1 : K) * A₀ *
            Matrix.transvection (0 : Fin (n + 1)) j₂ (-1 : K)) i.succ 0 = e₀' i := by
          by_cases hi : i = e0
          · subst hi; rw [he0_succ, hA₀'10]; simp [e₀']
          · rw [hA₀'rest i (fun h ↦ hi (Fin.ext h))]; simp [e₀', hi]
        exact hstep _ (hA₀_sim.trans hA₀'_sim) hA₀'00 hA₀'_col hM'_ns
      · exact hstep A₀ hA₀_sim h00 hcol' hM_sc
    intro A_cur hcur_sim hcur00 hcur_col hcur_M_ns
    have hM_det : (∏ j : Fin n, b j.succ * c j.succ) =
        (Matrix.of (fun i j : Fin n ↦ A_cur i.succ j.succ) -
          μ₀⁻¹ • Matrix.vecMulVec e₀' (fun j : Fin n ↦ A_cur 0 j.succ)).det :=
      mul_left_cancel₀ hμ₀ <| by
        have hcur_det := det_col_zero_schur hμ₀ A_cur hcur00 e₀' hcur_col
        rw [← hdet_prod, hdet, hcur_sim.det_eq, show A_cur.det = μ₀ * _ from hcur_det]; rfl
    obtain ⟨B', C', hBC', ⟨U', hU'tri, hU'diag, hB'sim⟩, ⟨V', hV'tri, hV'diag, hC'sim⟩⟩ :=
      sourour_factorization_nat hn hcur_M_ns (fun i ↦ hb i.succ) (fun i ↦ hc i.succ) hM_det
    obtain ⟨B₀, C₀, hAcur_eq, ⟨U, hUtri, hUdiag, hB₀sim⟩, ⟨V, hVtri, hVdiag, hC₀sim⟩⟩ :=
      sourour_lift_step b c (hb 0) (hc 0) A_cur hcur00 e₀' hcur_col B' C' U' V' hBC'
        hU'tri hU'diag hB'sim hV'tri hV'diag hC'sim
    obtain ⟨P, hP⟩ := hcur_sim.symm; let B := P.val * B₀ * P.inv; let C := P.val * C₀ * P.inv
    refine ⟨B, C, ?_, ⟨U, hUtri, hUdiag, IsSimilar.trans ⟨P⁻¹, by simp [B, Matrix.mul_assoc]⟩
      hB₀sim⟩, ⟨V, hVtri, hVdiag, IsSimilar.trans ⟨P⁻¹, by simp [C, Matrix.mul_assoc]⟩ hC₀sim⟩⟩
    rw [← hP, hAcur_eq]; simp only [B, C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.inv, P.inv_val, Matrix.one_mul]

private lemma reindex_notMem_range_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {A : Matrix ι ι K} (hns : A ∉ Set.range (Matrix.scalar ι)) :
    A.reindex e e ∉ Set.range (Matrix.scalar (Fin (Fintype.card ι))) := by
  rintro ⟨a, ha⟩; refine hns ⟨a, ?_⟩; ext i j
  have hij := congrFun (congrFun ha (e i)) (e j)
  by_cases heq : i = j
  · subst heq; simpa using hij
  · simp [heq] at hij; simp [heq, hij]

private lemma reindex_det_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {A : Matrix ι ι K} {b c : ι → K}
    (hdet : (∏ i, b i * c i) = A.det) :
    (∏ i : Fin (Fintype.card ι), b (e.symm i) * c (e.symm i)) = (A.reindex e e).det := by
  rw [Matrix.det_reindex_self e A, ← hdet]; exact Fintype.prod_equiv e.symm _ _ (fun _ ↦ rfl)

/-- **Sourour's Matrix Factorization Theorem (1986, Theorem 1)**: over any field `K`, every
non-scalar invertible `n × n` matrix `A` (`2 ≤ n`) factors as `A = B * C`, where `B` and `C` are
similar to upper triangular matrices with prescribed nonzero diagonal entries `b` and `c`
satisfying `∏ i, b i * c i = A.det`. -/
theorem sourour_factorization {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (hns : A ∉ Set.range (Matrix.scalar (Fin n))) {b c : Fin n → K}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i, c i ≠ 0) (hdet : (∏ i, b i * c i) = A.det) :
    ∃ B C : Matrix (Fin n) (Fin n) K, A = B * C ∧
      (∃ U : Matrix (Fin n) (Fin n) K,
        U.IsUpperTriangular ∧ (∀ i, U i i = b i) ∧ IsSimilar B U) ∧
      (∃ V : Matrix (Fin n) (Fin n) K,
        V.IsUpperTriangular ∧ (∀ i, V i i = c i) ∧ IsSimilar C V) :=
  sourour_factorization_nat hn hns hb hc hdet

/-- General finite-index formulation of Sourour's factorization theorem, obtained by reindexing
along `Fintype.equivFin ι`. -/
theorem sourour_factorization_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {A : Matrix ι ι K} (hns : A ∉ Set.range (Matrix.scalar ι))
    {b c : ι → K} (hb : ∀ i, b i ≠ 0) (hc : ∀ i, c i ≠ 0) (hdet : (∏ i, b i * c i) = A.det) :
    ∃ B C : Matrix ι ι K, A = B * C ∧
      (∃ U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K,
        U.IsUpperTriangular ∧ (∀ i, U i i = b ((Fintype.equivFin ι).symm i)) ∧
        IsSimilar (B.reindex (Fintype.equivFin ι) (Fintype.equivFin ι)) U) ∧
      (∃ V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K,
        V.IsUpperTriangular ∧ (∀ i, V i i = c ((Fintype.equivFin ι).symm i)) ∧
        IsSimilar (C.reindex (Fintype.equivFin ι) (Fintype.equivFin ι)) V) := by
  let e := Fintype.equivFin ι
  obtain ⟨B₀, C₀, hBC₀, ⟨U, hUtri, hUdiag, hBsim⟩, ⟨V, hVtri, hVdiag, hCsim⟩⟩ :=
    sourour_factorization hcard (reindex_notMem_range_scalar e hns)
      (fun i ↦ hb (e.symm i)) (fun i ↦ hc (e.symm i)) (reindex_det_prod e hdet)
  let B := B₀.reindex e.symm e.symm; let C := C₀.reindex e.symm e.symm
  refine ⟨B, C, ?_, ⟨U, hUtri, hUdiag, ?_⟩, ⟨V, hVtri, hVdiag, ?_⟩⟩
  · rw [reindex_mul_reindex e.symm B₀ C₀, ← hBC₀]; ext i j; simp
  · rwa [show B.reindex e e = B₀ by ext i j; simp [B]]
  · rwa [show C.reindex e e = C₀ by ext i j; simp [C]]

/-- Ordered finite-index formulation of Sourour's factorization theorem, yielding upper triangular
matrices `U, V : Matrix ι ι K` directly on `ι`. -/
theorem sourour_factorization_linearOrder {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (hcard : 2 ≤ Fintype.card ι) {A : Matrix ι ι K} (hns : A ∉ Set.range (Matrix.scalar ι))
    {b c : ι → K} (hb : ∀ i, b i ≠ 0) (hc : ∀ i, c i ≠ 0) (hdet : (∏ i, b i * c i) = A.det) :
    ∃ B C : Matrix ι ι K, A = B * C ∧
      (∃ U : Matrix ι ι K, U.IsUpperTriangular ∧ (∀ i, U i i = b i) ∧ IsSimilar B U) ∧
      (∃ V : Matrix ι ι K, V.IsUpperTriangular ∧ (∀ i, V i i = c i) ∧ IsSimilar C V) := by
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  obtain ⟨B₀, C₀, hBC₀, ⟨U₀, hU₀tri, hU₀diag, hBsim⟩, ⟨V₀, hV₀tri, hV₀diag, hCsim⟩⟩ :=
    sourour_factorization hcard (reindex_notMem_range_scalar e.toEquiv hns)
      (fun i ↦ hb (e.symm i)) (fun i ↦ hc (e.symm i)) (reindex_det_prod e.toEquiv hdet)
  refine ⟨B₀.reindex e.toEquiv.symm e.toEquiv.symm, C₀.reindex e.toEquiv.symm e.toEquiv.symm, ?_,
    ⟨U₀.reindex e.toEquiv.symm e.toEquiv.symm, fun _ _ h ↦ hU₀tri (e.strictMono h),
      fun i ↦ by simp [hU₀diag (e i)], isSimilar_reindex_equiv e.toEquiv.symm hBsim⟩,
    ⟨V₀.reindex e.toEquiv.symm e.toEquiv.symm, fun _ _ h ↦ hV₀tri (e.strictMono h),
      fun i ↦ by simp [hV₀diag (e i)], isSimilar_reindex_equiv e.toEquiv.symm hCsim⟩⟩
  rw [reindex_mul_reindex e.toEquiv.symm B₀ C₀, ← hBC₀]; ext i j; simp

end SourourTheorem

/-! ### 4. Characteristic polynomial, unipotence, and diagonalizability corollaries -/

section Corollaries

/-- A matrix `B` similar to an upper triangular matrix `U` with diagonal `b` has characteristic
polynomial `∏ i, (X - C (b i))`. -/
theorem charpoly_eq_prod_of_isSimilar_upperTriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CommRing R] {B U : Matrix ι ι R} {b : ι → R}
    (hsim : IsSimilar B U) (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i = b i) :
    B.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (b i)) := by
  rw [hsim.charpoly_eq, Matrix.charpoly_of_isUpperTriangular U hU]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hdiag i]

/-- A matrix `B` similar to an upper triangular matrix `U` with diagonal `b` has determinant
`∏ i, b i`. -/
theorem det_eq_prod_of_isSimilar_upperTriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CommRing R] {B U : Matrix ι ι R} {b : ι → R}
    (hsim : IsSimilar B U) (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i = b i) :
    B.det = ∏ i : ι, b i := by simp [hsim.det_eq, Matrix.det_of_isUpperTriangular hU, hdiag]

/-- If `B` is similar to an upper triangular matrix with all diagonal entries `1`, then
`(B - 1) ^ Fintype.card ι = 0`. -/
theorem sub_one_pow_card_eq_zero_of_isSimilar_upperTriangular_diag_one {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] [CommRing R] {B U : Matrix ι ι R}
    (hsim : IsSimilar B U) (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i = 1) :
    (B - 1) ^ Fintype.card ι = 0 := by
  have hcp : B.charpoly = (Polynomial.X - 1) ^ Fintype.card ι := by
    rw [charpoly_eq_prod_of_isSimilar_upperTriangular hsim hU hdiag]; simp [Finset.card_univ]
  have hch := Matrix.aeval_self_charpoly B
  rwa [hcp, map_pow, map_sub, Polynomial.aeval_X, map_one] at hch

/-- If `B` is similar to an upper triangular matrix with all diagonal entries `1`, then `B - 1`
is nilpotent (i.e., `B` is unipotent). -/
theorem isNilpotent_sub_one_of_isSimilar_upperTriangular_diag_one {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] [CommRing R] {B U : Matrix ι ι R}
    (hsim : IsSimilar B U) (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i = 1) :
    IsNilpotent (B - 1) :=
  ⟨Fintype.card ι, sub_one_pow_card_eq_zero_of_isSimilar_upperTriangular_diag_one hsim hU hdiag⟩

private def upperEigenvector {n : ℕ} {K : Type*} [Field K]
    (U : Matrix (Fin n) (Fin n) K) (j i : Fin n) : K :=
  if j < i then 0 else if i = j then 1 else
    (∑ k : Fin n, if _hik : i < k then U i k * upperEigenvector U j k else 0) / (U j j - U i i)
termination_by n - i.val
decreasing_by exact Nat.sub_lt_sub_left (Fin.isLt i) _hik

private lemma upperEigenvector_of_lt {n : ℕ} {K : Type*} [Field K] (U : Matrix (Fin n) (Fin n) K)
    {j i : Fin n} (hji : j < i) : upperEigenvector U j i = 0 := by
  rw [upperEigenvector]; simp [hji]

private lemma upperEigenvector_self {n : ℕ} {K : Type*} [Field K] (U : Matrix (Fin n) (Fin n) K)
    (j : Fin n) : upperEigenvector U j j = 1 := by rw [upperEigenvector]; simp

private lemma upperEigenvector_of_gt {n : ℕ} {K : Type*} [Field K]
    (U : Matrix (Fin n) (Fin n) K) {i j : Fin n} (hij : i < j) : upperEigenvector U j i =
    (∑ k : Fin n, if _hik : i < k then U i k * upperEigenvector U j k else 0) /
      (U j j - U i i) := by rw [upperEigenvector]; simp [not_lt.mpr (le_of_lt hij), ne_of_lt hij]

private lemma isSimilar_diagonal_of_upperTriangular_injective_fin {n : ℕ} {K : Type*} [Field K]
    {U : Matrix (Fin n) (Fin n) K} (hU : U.IsUpperTriangular)
    (hinj : Function.Injective (fun i ↦ U i i)) :
    IsSimilar U (Matrix.diagonal (fun i ↦ U i i)) := by
  let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ upperEigenvector U j i
  have hP_tri : P.IsUpperTriangular := fun _ _ h ↦ upperEigenvector_of_lt U h
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr <| by
    rw [Matrix.det_of_isUpperTriangular hP_tri]; dsimp only [P, Matrix.of_apply]
    rw [Finset.prod_eq_one fun j _ ↦ upperEigenvector_self U j]; exact isUnit_one
  have hmul : U * P = P * Matrix.diagonal (fun i ↦ U i i) := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]; dsimp only [P, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hsum : ∑ k : Fin n, U i k * upperEigenvector U j k = U i i * upperEigenvector U j i +
          ∑ k : Fin n, (if _hik : i < k then U i k * upperEigenvector U j k else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
        have hterm (k : Fin n) (hk : k ∈ Finset.univ.erase i) : U i k * upperEigenvector U j k =
            if _hik : i < k then U i k * upperEigenvector U j k else 0 := by
          by_cases hik : i < k
          · simp [hik]
          · simp [hik, hU (lt_of_le_of_ne (le_of_not_gt hik) (Finset.mem_erase.mp hk).1)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_erase_eq_sub (Finset.mem_univ i)]; simp
      have hne : U j j - U i i ≠ 0 := sub_ne_zero.mpr fun h ↦ absurd (hinj h) (ne_of_gt hij)
      rw [hsum, show (∑ k : Fin n, if _hik : i < k then U i k * upperEigenvector U j k else 0) =
        (U j j - U i i) * upperEigenvector U j i by
          rw [upperEigenvector_of_gt U hij, mul_div_cancel₀ _ hne]]; ring
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · simp [hU hlt]
        · exact absurd rfl hki
        · simp [upperEigenvector_of_lt U hgt]) (by simp)]
      simp [upperEigenvector_self]
    · rw [upperEigenvector_of_lt U hji, zero_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge k i with hki | hik
      · simp [hU hki]
      · simp [upperEigenvector_of_lt U (lt_of_lt_of_le hji hik)]
  refine ⟨hP_unit.unit⁻¹, ?_⟩
  change (hP_unit.unit⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val * U * hP_unit.unit.val = _
  rw [Matrix.mul_assoc,
    show U * hP_unit.unit.val = hP_unit.unit.val * Matrix.diagonal _ from hmul,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- If `B` is similar to an upper triangular matrix `U` whose diagonal `b` is injective (all
eigenvalues are distinct), then `B` is similar to `Matrix.diagonal b`. -/
theorem isSimilar_diagonal_of_isSimilar_upperTriangular_injective {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] [Field K] {B U : Matrix ι ι K} {b : ι → K}
    (hsim : IsSimilar B U) (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i = b i)
    (hinj : Function.Injective b) : IsSimilar B (Matrix.diagonal b) := by
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let U₀ := U.reindex e.toEquiv e.toEquiv
  have hU₀ : U₀.IsUpperTriangular := fun _ _ h ↦ hU (e.symm.strictMono h)
  have hsim₁ := isSimilar_reindex_equiv e.toEquiv.symm
    (isSimilar_diagonal_of_upperTriangular_injective_fin hU₀ fun x y hxy ↦
      e.symm.injective (hinj (by simpa [U₀, hdiag] using hxy)))
  have hD₀_eq : (Matrix.diagonal (fun i ↦ U₀ i i)).reindex e.toEquiv.symm e.toEquiv.symm =
      Matrix.diagonal b := by ext i j; by_cases hij : i = j <;> simp [U₀, hij, hdiag]
  rw [show U₀.reindex e.toEquiv.symm e.toEquiv.symm = U by ext i j; simp [U₀], hD₀_eq] at hsim₁
  exact hsim.trans hsim₁

end Corollaries

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `2 × 2` Sourour factorization witness over `ℚ`: the non-scalar companion matrix
with rows `(0, -6)` and `(1, 5)` (determinant `6`) factors as `B * C` with `B` similar to an
upper triangular matrix with diagonal `(1, 2)` and `C` similar to an upper triangular matrix with
diagonal `(3, 1)`. -/
theorem sourour_factorization_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -6 | 1, 0 => 1 | 1, 1 => 5
    A ∉ Set.range (Matrix.scalar (Fin 2)) ∧
      ∃ B C : Matrix (Fin 2) (Fin 2) ℚ, A = B * C ∧
        (∃ U : Matrix (Fin 2) (Fin 2) ℚ,
          U.IsUpperTriangular ∧ (∀ i, U i i = ![1, 2] i) ∧ IsSimilar B U) ∧
        (∃ V : Matrix (Fin 2) (Fin 2) ℚ,
          V.IsUpperTriangular ∧ (∀ i, V i i = ![3, 1] i) ∧ IsSimilar C V) := by
  intro A
  have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨a, ha⟩; exact absurd (congrFun (congrFun ha 1) 0) (by simp [A])
  exact ⟨hns, sourour_factorization (by omega) hns (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (by rw [Matrix.det_fin_two]; norm_num [A, Fin.prod_univ_two])⟩

/-- Sharpness witness for the non-scalar hypothesis in Sourour's theorem: the `2 × 2` identity
matrix `1 : Matrix (Fin 2) (Fin 2) ℚ` satisfies `∏ i, ![1, 1] i * ![2, 2⁻¹] i = 1.det`, yet
cannot be factored as `B * C` with `B` similar to an upper triangular matrix of diagonal `(1, 1)`
and `C` similar to an upper triangular matrix of diagonal `(2, 2⁻¹)`. -/
theorem not_sourour_factorization_scalar_witness :
    (∏ i : Fin 2, ![1, 1] i * ![2, (2 : ℚ)⁻¹] i) = (1 : Matrix (Fin 2) (Fin 2) ℚ).det ∧
      ¬ ∃ B C : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix (Fin 2) (Fin 2) ℚ) = B * C ∧
        (∃ U : Matrix (Fin 2) (Fin 2) ℚ,
          U.IsUpperTriangular ∧ (∀ i, U i i = ![1, 1] i) ∧ IsSimilar B U) ∧
        (∃ V : Matrix (Fin 2) (Fin 2) ℚ,
          V.IsUpperTriangular ∧ (∀ i, V i i = ![2, (2 : ℚ)⁻¹] i) ∧ IsSimilar C V) := by
  refine ⟨by norm_num [Fin.prod_univ_two], ?_⟩
  rintro ⟨B, C, h1, ⟨U, hU_tri, hU_diag, hB⟩, ⟨V, hV_tri, hV_diag, hC⟩⟩
  have hBC : B * C = 1 := h1.symm; have hCB : C * B = 1 := mul_eq_one_comm.mp hBC
  have hBnil : (B - 1) ^ 2 = 0 := by
    simpa using sub_one_pow_card_eq_zero_of_isSimilar_upperTriangular_diag_one hB hU_tri
      (fun i ↦ by fin_cases i <;> exact hU_diag _)
  have hcomm : (B - 1) * C = C * (B - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one, hBC, hCB]
  have hC1_sq : (1 - C) ^ 2 = 0 := by
    rw [show 1 - C = (B - 1) * C by rw [sub_mul, one_mul, hBC], sq, Matrix.mul_assoc,
      ← Matrix.mul_assoc C, ← hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc (B - 1), ← sq, hBnil,
      Matrix.zero_mul]
  have hC_ch := Matrix.aeval_self_charpoly C
  rw [charpoly_eq_prod_of_isSimilar_upperTriangular hC hV_tri hV_diag] at hC_ch
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hC_ch
  have hid : C = (2 : ℚ) • ((1 - C) ^ 2 - (C - algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2) *
      (C - algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2⁻¹)) := by
    simp only [sq, sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]; ext i j; simp; ring
  rw [hid, hC1_sq, hC_ch, sub_zero, smul_zero, Matrix.mul_zero] at hBC; exact zero_ne_one hBC

end Witnesses

end Matrix
