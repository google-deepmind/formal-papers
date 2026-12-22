/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.SigningUniqueness

/-!
# Binary Matrix Minors, Gluing, and Zero-Corner Reduction

This module establishes the binary matrix minor/equivalence framework (`IsBinaryMatrixEquiv`,
`IsBinaryMatrixMinor`, `fanoBlock`, `IsMinimalNonRegular`) and proves the first part of Step 2 of
Gerards's (1989) proof: every minimal non-regular binary matrix has row and column support at
least `2` and is equivalent to one admitting a `{0, ±1}` signing `B` with `B 0 0 = 0`, `B \ row 0`
totally unimodular, and `B \ col 0` totally unimodular.

## Main results

- `Matrix.IsBinaryMatrixEquiv`, `Matrix.IsBinaryMatrixMinor`, `Matrix.fanoBlock`,
  `Matrix.IsMinimalNonRegular`.
- `Matrix.IsMinimalNonTU.proper_submatrix_mem`, `Matrix.exists_min_nonTU_submatrix`.
- `Matrix.IsMinimalNonRegular.row_two_le_card`, `Matrix.IsMinimalNonRegular.col_two_le_card`.
- `Matrix.exists_almostTU_signing`, `Matrix.exists_zero_corner_almostTU`.
-/

@[expose] public section

open Set Function Matrix

namespace Matrix

/-! ### 1. Sign Scaling, Minimal Non-TU Helpers, and Binary Matrix Minors -/

section BinaryMatrixMinors

variable {m n : Type*}

private lemma signType_coe_mul_self {s : SignType} (hs : s ≠ 0) : (s : ℤ) * (s : ℤ) = 1 := by
  cases s with
  | zero => exact (hs rfl).elim
  | pos => rfl
  | neg => rfl

private lemma prod_signType_mem_pm_one {ι : Type*} [Fintype ι] (f : ι → SignType)
    (hf : ∀ i, f i ≠ 0) : (∏ i : ι, (f i : ℤ)) = 1 ∨ (∏ i : ι, (f i : ℤ)) = -1 := by
  have hsq : (∏ i : ι, (f i : ℤ)) * (∏ i : ι, (f i : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ signType_coe_mul_self (hf i)
  exact mul_self_eq_one_iff.mp hsq

lemma IsTotallyUnimodular.mul_row_col_sign {B : Matrix m n ℤ} (hB : B.IsTotallyUnimodular)
    (r : m → SignType) (c : n → SignType) :
    (of fun i j ↦ (r i : ℤ) * B i j * (c j : ℤ)).IsTotallyUnimodular :=
  (hB.mul_row_sign r).mul_col_sign c

lemma IsSigning.mul_row_col_sign {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (hS : B.IsSigning A) (r : m → SignType) (c : n → SignType)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0) :
    (of fun i j ↦ (r i : ℤ) * B i j * (c j : ℤ)).IsSigning A :=
  (hS.mul_row_sign r hr).mul_col_sign c hc

lemma det_mul_row_col_sign {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (r c : Fin k → SignType) :
    (of fun i j ↦ (r i : ℤ) * M i j * (c j : ℤ)).det =
      (∏ i, (r i : ℤ)) * M.det * (∏ j, (c j : ℤ)) := by
  have hmat : (of fun i j ↦ (r i : ℤ) * M i j * (c j : ℤ)) =
      diagonal (fun i ↦ (r i : ℤ)) * M * diagonal (fun j ↦ (c j : ℤ)) := by
    ext i j; simp
  rw [hmat, det_mul, det_mul, det_diagonal, det_diagonal]

lemma IsMinimalNonTU.proper_submatrix_mem {k j : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hM : M.IsMinimalNonTU) (f g : Fin j → Fin (k + 1)) (hjk : j < k + 1) :
    (M.submatrix f g).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  classical
  have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (k + 1))).card :=
    lt_of_le_of_lt Finset.card_image_le (by simp [hjk])
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have havoid : ∀ a : Fin j, f a ≠ i₀ := fun a ha ↦
    hi₀ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
  let f' : Fin j → Fin k := fun a ↦ (Fin.exists_succAbove_eq (havoid a)).choose
  have hf' : ∀ a, i₀.succAbove (f' a) = f a := fun a ↦
    (Fin.exists_succAbove_eq (havoid a)).choose_spec
  have hsub : M.submatrix f g = (M.submatrix i₀.succAbove id).submatrix f' g := by
    ext a b; simp [hf']
  rw [hsub]
  exact (isTotallyUnimodular_iff _).mp (hM.2.2.1 i₀) j f' g

lemma IsMinimalNonTU.mul_row_col_sign {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hM : M.IsMinimalNonTU) (r c : Fin (k + 1) → SignType)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0) :
    (of fun i j ↦ (r i : ℤ) * M i j * (c j : ℤ)).IsMinimalNonTU := by
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hM.1 i j
    refine ⟨r i * s * c j, ?_⟩
    simp [← hs]
  · intro hmem
    rw [det_mul_row_col_sign] at hmem
    apply hM.2.1
    rcases prod_signType_mem_pm_one r hr with hrp | hrp <;>
      rcases prod_signType_mem_pm_one c hc with hcp | hcp <;>
      rw [mem_signRange_iff] at hmem ⊢ <;>
      simp [hrp, hcp] at hmem ⊢ <;> omega
  · have hsub : (of fun a b ↦ (r a : ℤ) * M a b * (c b : ℤ)).submatrix i.succAbove id =
        of fun a b ↦ (r (i.succAbove a) : ℤ) * (M.submatrix i.succAbove id a b) * (c b : ℤ) := rfl
    rw [hsub]
    exact (hM.2.2.1 i).mul_row_col_sign (fun a ↦ r (i.succAbove a)) c
  · have hsub : (of fun a b ↦ (r a : ℤ) * M a b * (c b : ℤ)).submatrix id j.succAbove =
        of fun a b ↦ (r a : ℤ) * (M.submatrix id j.succAbove a b) * (c (j.succAbove b) : ℤ) := rfl
    rw [hsub]
    exact (hM.2.2.2 j).mul_row_col_sign r (fun b ↦ c (j.succAbove b))

lemma IsMinimalNonTU.submatrix_perm {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hM : M.IsMinimalNonTU) (σ τ : Equiv.Perm (Fin (k + 1))) :
    (M.submatrix σ τ).IsMinimalNonTU := by
  refine ⟨fun i j ↦ hM.1 (σ i) (τ j), ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · intro hmem
    have hdet : |(M.submatrix σ τ).det| = |M.det| := by
      have h1 : (M.submatrix σ τ).det =
          (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) * M.det := by
        have hp1 : (M.submatrix σ id).det = (Equiv.Perm.sign σ : ℤ) * M.det := det_permute σ M
        have hp2 : ((M.submatrix σ id).submatrix id τ).det =
            (Equiv.Perm.sign τ : ℤ) * (M.submatrix σ id).det := det_permute' τ _
        calc
          (M.submatrix σ τ).det = ((M.submatrix σ id).submatrix id τ).det := rfl
          _ = (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * M.det) := by rw [hp2, hp1]
          _ = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) * M.det := by ring
      rw [h1]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;>
        simp [hs, ht]
    apply hM.2.1
    rw [mem_signRange_iff_abs_le_one] at hmem ⊢
    omega
  · have havoid : ∀ a : Fin k, σ (i.succAbove a) ≠ σ i := fun a ha ↦
      Fin.succAbove_ne i a (σ.injective ha)
    let f' : Fin k → Fin k := fun a ↦ (Fin.exists_succAbove_eq (havoid a)).choose
    have hf' : ∀ a, (σ i).succAbove (f' a) = σ (i.succAbove a) := fun a ↦
      (Fin.exists_succAbove_eq (havoid a)).choose_spec
    have hsub : (M.submatrix σ τ).submatrix i.succAbove id =
        (M.submatrix (σ i).succAbove id).submatrix f' τ := by
      ext a b; simp [hf']
    rw [hsub]
    exact (hM.2.2.1 (σ i)).submatrix f' τ
  · have havoid : ∀ b : Fin k, τ (j.succAbove b) ≠ τ j := fun b hb ↦
      Fin.succAbove_ne j b (τ.injective hb)
    let g' : Fin k → Fin k := fun b ↦ (Fin.exists_succAbove_eq (havoid b)).choose
    have hg' : ∀ b, (τ j).succAbove (g' b) = τ (j.succAbove b) := fun b ↦
      (Fin.exists_succAbove_eq (havoid b)).choose_spec
    have hsub : (M.submatrix σ τ).submatrix id j.succAbove =
        (M.submatrix id (τ j).succAbove).submatrix σ g' := by
      ext a b; simp [hg']
    rw [hsub]
    exact (hM.2.2.2 (τ j)).submatrix σ g'

/-- Equivalence of binary `Fin`-indexed matrices under row/column permutations, binary pivots on
nonzero entries, and transposition. -/
inductive IsBinaryMatrixEquiv :
    ∀ {m₁ n₁ m₂ n₂ : ℕ}, Matrix (Fin m₁) (Fin n₁) (ZMod 2) →
      Matrix (Fin m₂) (Fin n₂) (ZMod 2) → Prop
  | refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : IsBinaryMatrixEquiv A A
  | reindex {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) (ZMod 2))
      (e₁ : Fin m₂ ≃ Fin m₁) (e₂ : Fin n₂ ≃ Fin n₁) :
      IsBinaryMatrixEquiv A (A.submatrix e₁ e₂)
  | pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (p : Fin m) (q : Fin n)
      (hpq : A p q = 1) :
      IsBinaryMatrixEquiv A (A.binPivot p q)
  | transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
      IsBinaryMatrixEquiv A Aᵀ
  | trans {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
      {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)}
      {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
      {C : Matrix (Fin m₃) (Fin n₃) (ZMod 2)} :
      IsBinaryMatrixEquiv A B → IsBinaryMatrixEquiv B C → IsBinaryMatrixEquiv A C

lemma IsBinaryMatrixEquiv.symm {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (h : IsBinaryMatrixEquiv A B) : IsBinaryMatrixEquiv B A := by
  induction h with
  | refl A => exact .refl A
  | reindex A e₁ e₂ =>
    have hback : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by ext i j; simp
    simpa [hback] using IsBinaryMatrixEquiv.reindex (A.submatrix e₁ e₂) e₁.symm e₂.symm
  | pivot A p q hpq =>
    have hpq' : (A.binPivot p q) p q = 1 := by simpa [binPivot_apply_self] using hpq
    simpa [binPivot_involutive] using IsBinaryMatrixEquiv.pivot (A.binPivot p q) p q hpq'
  | transpose A => simpa using IsBinaryMatrixEquiv.transpose Aᵀ
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

lemma IsBinaryMatrixEquiv.size_eq {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (h : IsBinaryMatrixEquiv A B) : m₁ + n₁ = m₂ + n₂ := by
  induction h with
  | refl => rfl
  | reindex _ e₁ e₂ =>
    have h1 := Fintype.card_congr e₁
    have h2 := Fintype.card_congr e₂
    simp only [Fintype.card_fin] at h1 h2
    omega
  | pivot => rfl
  | transpose => omega
  | trans _ _ ih1 ih2 => omega

lemma IsBinaryMatrixEquiv.isRegularBinary_iff {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (h : IsBinaryMatrixEquiv A B) : A.IsRegularBinary ↔ B.IsRegularBinary := by
  induction h with
  | refl => exact Iff.rfl
  | reindex A e₁ e₂ =>
    refine ⟨fun hA ↦ hA.submatrix e₁ e₂, fun hB ↦ ?_⟩
    have hback : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by ext i j; simp
    simpa [hback] using hB.submatrix e₁.symm e₂.symm
  | pivot A p q hpq => exact (Matrix.isRegularBinary_binPivot_iff hpq).symm
  | transpose A => exact Matrix.isRegularBinary_transpose_iff.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Binary matrix minor relation: `IsBinaryMatrixMinor B A` means `B` is obtained from `A` by
taking injective submatrices, row/column permutations, binary pivots on `1`-entries, and
transposition. -/
inductive IsBinaryMatrixMinor :
    ∀ {m₁ n₁ m₂ n₂ : ℕ}, Matrix (Fin m₁) (Fin n₁) (ZMod 2) →
      Matrix (Fin m₂) (Fin n₂) (ZMod 2) → Prop
  | submatrix {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₂) (Fin n₂) (ZMod 2))
      (f : Fin m₁ → Fin m₂) (g : Fin n₁ → Fin n₂) (hf : Injective f) (hg : Injective g) :
      IsBinaryMatrixMinor (A.submatrix f g) A
  | equiv {m₁ n₁ m₂ n₂ : ℕ} {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)}
      {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)} :
      IsBinaryMatrixEquiv A B → IsBinaryMatrixMinor B A
  | trans {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
      {C : Matrix (Fin m₁) (Fin n₁) (ZMod 2)}
      {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
      {A : Matrix (Fin m₃) (Fin n₃) (ZMod 2)} :
      IsBinaryMatrixMinor C B → IsBinaryMatrixMinor B A → IsBinaryMatrixMinor C A

lemma IsBinaryMatrixMinor.refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsBinaryMatrixMinor A A :=
  .equiv (.refl A)

lemma IsBinaryMatrixMinor.size_le {m₁ n₁ m₂ n₂ : ℕ}
    {B : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {A : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (h : IsBinaryMatrixMinor B A) : m₁ + n₁ ≤ m₂ + n₂ := by
  induction h with
  | submatrix _ f g hf hg =>
    have h1 := Fintype.card_le_of_injective f hf
    have h2 := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at h1 h2
    omega
  | equiv he => exact le_of_eq he.size_eq.symm
  | trans _ _ ih1 ih2 => omega

lemma IsBinaryMatrixMinor.isRegularBinary {m₁ n₁ m₂ n₂ : ℕ}
    {B : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {A : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (h : IsBinaryMatrixMinor B A) (hA : A.IsRegularBinary) : B.IsRegularBinary := by
  induction h with
  | submatrix _ f g _ _ => exact hA.submatrix f g
  | equiv he => exact he.isRegularBinary_iff.mp hA
  | trans _ _ ih1 ih2 => exact ih1 (ih2 hA)

lemma IsBinaryMatrixMinor.of_equiv_right {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    {C : Matrix (Fin m₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    {A : Matrix (Fin m₃) (Fin n₃) (ZMod 2)}
    (hCB : IsBinaryMatrixMinor C B) (hBA : IsBinaryMatrixEquiv A B) :
    IsBinaryMatrixMinor C A :=
  .trans hCB (.equiv hBA)

/-- The `3 × 4` binary representation block of the Fano matroid $F_7$. -/
def fanoBlock : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  !![0, 1, 1, 1; 1, 1, 0, 1; 1, 0, 1, 1]

lemma fanoBlock_def : fanoBlock = !![0, 1, 1, 1; 1, 1, 0, 1; 1, 0, 1, 1] := rfl

/-- A binary matrix `A` is *minimal non-regular* if `A` has no totally unimodular signing while
every binary matrix minor of `A` with strictly smaller `m' + n'` is regular. -/
def IsMinimalNonRegular {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  ¬ A.IsRegularBinary ∧
    ∀ {m' n' : ℕ} (A' : Matrix (Fin m') (Fin n') (ZMod 2)),
      IsBinaryMatrixMinor A' A → m' + n' < m + n → A'.IsRegularBinary

lemma IsMinimalNonRegular.of_equiv {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (he : IsBinaryMatrixEquiv A B) :
    IsMinimalNonRegular B := by
  refine ⟨fun hB ↦ hmin.1 (he.isRegularBinary_iff.mpr hB), fun A' hminor hlt ↦ ?_⟩
  exact hmin.2 A' (hminor.of_equiv_right he) (by have := he.size_eq; omega)

lemma IsMinimalNonRegular.submatrix_regular {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hmin : IsMinimalNonRegular A)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) (hf : Injective f) (hg : Injective g)
    (hlt : m' + n' < m + n) : (A.submatrix f g).IsRegularBinary :=
  hmin.2 _ (.submatrix A f g hf hg) hlt

end BinaryMatrixMinors

/-! ### 2. Row/Column Support, Gluing, and Zero-Corner Reduction -/

section SupportAndGluing

/-- If deleting row `i₀` from a `{0, ±1}` matrix `B` leaves a totally unimodular matrix and row
`i₀` has at most one nonzero entry, then `B` itself is totally unimodular. -/
theorem isTotallyUnimodular_of_delete_row_and_atMostOne {m n : Type*}
    {B : Matrix m n ℤ} (hS : B.IsSignMatrix) (i₀ : m)
    (hdel : (B.submatrix (fun i : {i : m // i ≠ i₀} ↦ i.val) id).IsTotallyUnimodular)
    (huniq : ∀ j₁ j₂ : n, B i₀ j₁ ≠ 0 → B i₀ j₂ ≠ 0 → j₁ = j₂) :
    B.IsTotallyUnimodular := by
  classical
  rw [isTotallyUnimodular_iff]
  intro k f g
  by_cases hhit : ∃ r : Fin k, f r = i₀
  · obtain ⟨r₀, hr₀⟩ := hhit
    by_cases hdup : ∃ r₁ : Fin k, r₁ ≠ r₀ ∧ f r₁ = i₀
    · obtain ⟨r₁, hne, hr₁⟩ := hdup
      have hzero : (B.submatrix f g).det = 0 :=
        det_zero_of_row_eq hne (funext fun c ↦ by simp [hr₀, hr₁])
      rw [hzero]; exact ⟨0, rfl⟩
    · push Not at hdup
      cases k with
      | zero => exact r₀.elim0
      | succ k' =>
        rw [det_succ_row (B.submatrix f g) r₀]
        by_cases hcol : ∃ c₀ : Fin (k' + 1), B i₀ (g c₀) ≠ 0
        · obtain ⟨c₀, hc₀⟩ := hcol
          by_cases hdupC : ∃ c₁ : Fin (k' + 1), c₁ ≠ c₀ ∧ B i₀ (g c₁) ≠ 0
          · obtain ⟨c₁, hneC, hc₁⟩ := hdupC
            have hgeq : g c₁ = g c₀ := huniq _ _ hc₁ hc₀
            have hzero : (B.submatrix f g).det = 0 :=
              det_zero_of_column_eq hneC (fun r ↦ by simp [hgeq])
            rw [← det_succ_row (B.submatrix f g) r₀, hzero]; exact ⟨0, rfl⟩
          · push Not at hdupC
            have hsum : ∑ c : Fin (k' + 1), (-1 : ℤ) ^ ((r₀ : ℕ) + (c : ℕ)) *
                (B.submatrix f g r₀ c) *
                ((B.submatrix f g).submatrix r₀.succAbove c.succAbove).det =
                (-1 : ℤ) ^ ((r₀ : ℕ) + (c₀ : ℕ)) * B i₀ (g c₀) *
                ((B.submatrix f g).submatrix r₀.succAbove c₀.succAbove).det := by
              rw [Finset.sum_eq_single c₀]
              · simp [hr₀]
              · intro c _ hcne; simp [hr₀, hdupC c hcne]
              · intro h; exact (h (Finset.mem_univ c₀)).elim
            rw [hsum]
            have hminor : ((B.submatrix f g).submatrix r₀.succAbove c₀.succAbove).det ∈
                Set.range (SignType.cast : SignType → ℤ) := by
              have hsub : (B.submatrix f g).submatrix r₀.succAbove c₀.succAbove =
                  (B.submatrix (fun i : {i : m // i ≠ i₀} ↦ i.val) id).submatrix
                    (fun a ↦ ⟨f (r₀.succAbove a), hdup (r₀.succAbove a) (Fin.succAbove_ne r₀ a)⟩)
                    (g ∘ c₀.succAbove) := by
                ext a b; rfl
              rw [hsub]
              exact (isTotallyUnimodular_iff _).mp hdel k' _ _
            have hpow : (-1 : ℤ) ^ ((r₀ : ℕ) + (c₀ : ℕ)) = 1 ∨
                (-1 : ℤ) ^ ((r₀ : ℕ) + (c₀ : ℕ)) = -1 := by
              rcases Nat.even_or_odd ((r₀ : ℕ) + (c₀ : ℕ)) with h | h
              · left; exact h.neg_one_pow
              · right; exact h.neg_one_pow
            set d := ((B.submatrix f g).submatrix r₀.succAbove c₀.succAbove).det
            rcases hpow with hp | hp <;>
              rcases (mem_signRange_iff _).mp (hS i₀ (g c₀)) with he | he | he <;>
              rcases (mem_signRange_iff _).mp hminor with hm | hm | hm <;>
              rw [mem_signRange_iff, hp, he, hm] <;> decide
        · push Not at hcol
          have hzero : ∑ c : Fin (k' + 1), (-1 : ℤ) ^ ((r₀ : ℕ) + (c : ℕ)) *
              (B.submatrix f g r₀ c) *
              ((B.submatrix f g).submatrix r₀.succAbove c.succAbove).det = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by simp [hr₀, hcol c]
          rw [hzero]; exact ⟨0, rfl⟩
  · push Not at hhit
    have hsub : B.submatrix f g =
        (B.submatrix (fun i : {i : m // i ≠ i₀} ↦ i.val) id).submatrix
          (fun a ↦ ⟨f a, hhit a⟩) g := by
      ext a b; rfl
    rw [hsub]
    exact (isTotallyUnimodular_iff _).mp hdel k _ _

lemma IsMinimalNonRegular.pos_rows {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) : 0 < m := by
  by_contra h
  have hm : m = 0 := by omega
  subst hm
  apply hmin.1
  refine ⟨0, emptyRows_isTotallyUnimodular 0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

lemma IsMinimalNonRegular.pos_cols {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) : 0 < n :=
  (hmin.of_equiv (.transpose A)).pos_rows

lemma IsMinimalNonRegular.row_two_le_card {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (i₀ : Fin m) :
    2 ≤ (Finset.univ.filter fun j : Fin n ↦ A i₀ j = 1).card := by
  by_contra hlt
  have hle : (Finset.univ.filter fun j : Fin n ↦ A i₀ j = 1).card ≤ 1 := by omega
  have huniq : ∀ j₁ j₂ : Fin n, A i₀ j₁ = 1 → A i₀ j₂ = 1 → j₁ = j₂ := fun j₁ j₂ h1 h2 ↦ by
    have hs : ((Finset.univ.filter fun j : Fin n ↦ A i₀ j = 1) : Set (Fin n)).Subsingleton :=
      Finset.card_le_one.mp hle
    exact hs (by simp [h1]) (by simp [h2])
  cases m with
  | zero => exact i₀.elim0
  | succ m' =>
    have hreg : (A.submatrix i₀.succAbove id).IsRegularBinary :=
      hmin.submatrix_regular i₀.succAbove id Fin.succAbove_right_injective injective_id
        (by omega)
    obtain ⟨B', hB'TU, hB'S⟩ := hreg
    let e_inv : Fin m' ≃ {i : Fin (m' + 1) // i ≠ i₀} :=
      Equiv.ofBijective (fun a ↦ ⟨i₀.succAbove a, Fin.succAbove_ne i₀ a⟩)
        ⟨fun a b hab ↦ Fin.succAbove_right_injective (congrArg Subtype.val hab),
         fun ⟨i, hi⟩ ↦ let ⟨a, ha⟩ := Fin.exists_succAbove_eq hi; ⟨a, Subtype.ext ha⟩⟩
    let e : {i : Fin (m' + 1) // i ≠ i₀} ≃ Fin m' := e_inv.symm
    let B : Matrix (Fin (m' + 1)) (Fin n) ℤ := of fun i j ↦
      if hi : i = i₀ then (if A i₀ j = 1 then 1 else 0)
      else B' (e ⟨i, hi⟩) j
    have hBS : B.IsSigning A := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simp only [B, of_apply]
        split_ifs
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact hB'S.1 _ j
      · simp only [B, of_apply]
        split_ifs with hi h1
        · subst hi; simp [h1]
        · subst hi
          generalize hx : A i j = x
          fin_cases x
          · rfl
          · exact (h1 hx).elim
        · have heq : i₀.succAbove (e ⟨i, hi⟩) = i :=
            congrArg Subtype.val (e_inv.apply_symm_apply ⟨i, hi⟩)
          simpa [heq] using hB'S.2 (e ⟨i, hi⟩) j
    have hBdel :
        (B.submatrix (fun i : {i : Fin (m' + 1) // i ≠ i₀} ↦ i.val) id).IsTotallyUnimodular := by
      have hsub : B.submatrix (fun i : {i : Fin (m' + 1) // i ≠ i₀} ↦ i.val) id =
          B'.submatrix e id := by
        ext ⟨i, hi⟩ j; simp [B, hi]
      rw [hsub]
      exact hB'TU.submatrix e id
    have hBTU : B.IsTotallyUnimodular :=
      isTotallyUnimodular_of_delete_row_and_atMostOne hBS.1 i₀ hBdel (fun j₁ j₂ h1 h2 ↦
        huniq j₁ j₂ ((hBS.ne_zero_iff i₀ j₁).mp h1) ((hBS.ne_zero_iff i₀ j₂).mp h2))
    exact hmin.1 ⟨B, hBTU, hBS⟩

lemma IsMinimalNonRegular.col_two_le_card {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (j₀ : Fin n) :
    2 ≤ (Finset.univ.filter fun i : Fin m ↦ A i j₀ = 1).card :=
  (hmin.of_equiv (.transpose A)).row_two_le_card j₀

/-- Gluing lemma: for any minimal non-regular `(m + 1) × (n + 1)` binary matrix `A`, there is a
`{0, ±1}` signing `B` of `A` such that deleting row `0` or deleting column `0` yields a totally
unimodular matrix. -/
theorem exists_almostTU_signing {m n : ℕ} {A : Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ,
      B.IsSigning A ∧
      (B.submatrix Fin.succ id).IsTotallyUnimodular ∧
      (B.submatrix id Fin.succ).IsTotallyUnimodular := by
  have hregR : (A.submatrix Fin.succ id).IsRegularBinary :=
    hmin.submatrix_regular Fin.succ id (Fin.succ_injective m) injective_id (by omega)
  have hregC : (A.submatrix id Fin.succ).IsRegularBinary :=
    hmin.submatrix_regular id Fin.succ injective_id (Fin.succ_injective n) (by omega)
  obtain ⟨Br, hBrTU, hBrS⟩ := hregR
  obtain ⟨Bc, hBcTU, hBcS⟩ := hregC
  have hOv1TU : (Br.submatrix id Fin.succ).IsTotallyUnimodular := hBrTU.submatrix id Fin.succ
  have hOv2TU : (Bc.submatrix Fin.succ id).IsTotallyUnimodular := hBcTU.submatrix Fin.succ id
  have hOv1S : (Br.submatrix id Fin.succ).IsSigning (A.submatrix Fin.succ Fin.succ) :=
    hBrS.submatrix id Fin.succ
  have hOv2S : (Bc.submatrix Fin.succ id).IsSigning (A.submatrix Fin.succ Fin.succ) :=
    hBcS.submatrix Fin.succ id
  obtain ⟨r, c, hr, hc, hrel⟩ := tu_signing_unique hOv1TU hOv1S hOv2TU hOv2S
  let c' : Fin (n + 1) → SignType := Fin.cases 1 c
  have hc' : ∀ j : Fin (n + 1), c' j ≠ 0 := fun j ↦ by
    cases j using Fin.cases with
    | zero => simp [c']
    | succ j' => exact hc j'
  let Br' : Matrix (Fin m) (Fin (n + 1)) ℤ := of fun i j ↦ (r i : ℤ) * Br i j * (c' j : ℤ)
  have hBr'TU : Br'.IsTotallyUnimodular := hBrTU.mul_row_col_sign r c'
  have hBr'S : Br'.IsSigning (A.submatrix Fin.succ id) := hBrS.mul_row_col_sign r c' hr hc'
  have hagree : ∀ (i : Fin m) (j : Fin n), Br' i j.succ = Bc i.succ j := fun i j ↦ by
    simpa [Br', c'] using (hrel i j).symm
  let B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := of fun i j ↦
    Fin.cases
      (Fin.cases (if A 0 0 = 1 then 1 else 0) (fun j' ↦ Bc 0 j') j)
      (fun i' ↦ Br' i' j) i
  have hB_row : B.submatrix Fin.succ id = Br' := by ext i j; simp [B]
  have hB_col : B.submatrix id Fin.succ = Bc := by
    ext i j
    cases i using Fin.cases with
    | zero => simp [B]
    | succ i' => simp [B, hagree]
  refine ⟨B, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, hB_row ▸ hBr'TU, hB_col ▸ hBcTU⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp only [B, of_apply, Fin.cases_zero]
        split_ifs
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
      | succ j' => simpa [B] using hBcS.1 0 j'
    | succ i' => simpa [B] using hBr'S.1 i' j
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp only [B, of_apply, Fin.cases_zero]
        split_ifs with h1
        · simp [h1]
        · generalize hx : A 0 0 = x
          fin_cases x
          · rfl
          · exact (h1 hx).elim
      | succ j' => simpa [B] using hBcS.2 0 j'
    | succ i' => simpa [B] using hBr'S.2 i' j

/-- Every non-totally-unimodular `{0, ±1}` matrix contains a minimal non-TU square submatrix. -/
theorem exists_min_nonTU_submatrix {m n : Type*} {B : Matrix m n ℤ}
    (hS : B.IsSignMatrix) (hnot : ¬ B.IsTotallyUnimodular) :
    ∃ (k : ℕ) (f : Fin (k + 1) → m) (g : Fin (k + 1) → n),
      Injective f ∧ Injective g ∧ (B.submatrix f g).IsMinimalNonTU := by
  classical
  have hex : ∃ k : ℕ, ∃ (f : Fin k → m) (g : Fin k → n),
      (B.submatrix f g).det ∉ Set.range (SignType.cast : SignType → ℤ) := by
    rw [isTotallyUnimodular_iff] at hnot
    push Not at hnot
    exact hnot
  have hspec := Nat.find_spec hex
  have hmin_find : ∀ j < Nat.find hex,
      ∀ (f : Fin j → m) (g : Fin j → n),
        (B.submatrix f g).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    intro j hj f g
    by_contra hbad
    exact Nat.find_min hex hj ⟨f, g, hbad⟩
  generalize hk_eq : Nat.find hex = k₀ at hspec hmin_find
  obtain ⟨f, g, hdet⟩ := hspec
  cases k₀ with
  | zero => exact (hdet ⟨1, by simp⟩).elim
  | succ k =>
    have hf : Injective f := fun a b hab ↦ by
      by_contra hne
      have h0 : (B.submatrix f g).det = 0 := det_zero_of_row_eq hne (funext fun c ↦ by simp [hab])
      exact hdet ⟨0, h0.symm⟩
    have hg : Injective g := fun a b hab ↦ by
      by_contra hne
      have h0 : (B.submatrix f g).det = 0 :=
        det_zero_of_column_eq hne (fun r ↦ by simp [hab])
      exact hdet ⟨0, h0.symm⟩
    refine ⟨k, f, g, hf, hg, fun i j ↦ hS (f i) (g j), hdet, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [isTotallyUnimodular_iff]
      intro d f' g'
      by_cases hd : d < k + 1
      · simpa [submatrix_submatrix] using hmin_find d hd ((f ∘ i.succAbove) ∘ f') (g ∘ g')
      · have hnotinj : ¬ Injective f' := fun hinj ↦ by
          have := Fintype.card_le_of_injective f' hinj
          simp only [Fintype.card_fin] at this
          omega
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        have h0 : (((B.submatrix f g).submatrix i.succAbove id).submatrix f' g').det = 0 :=
          det_zero_of_row_eq hne (funext fun c ↦ by simp [hab])
        rw [h0]; exact ⟨0, rfl⟩
    · rw [isTotallyUnimodular_iff]
      intro d f' g'
      by_cases hd : d < k + 1
      · simpa [submatrix_submatrix] using hmin_find d hd (f ∘ f') ((g ∘ j.succAbove) ∘ g')
      · have hnotinj : ¬ Injective g' := fun hinj ↦ by
          have := Fintype.card_le_of_injective g' hinj
          simp only [Fintype.card_fin] at this
          omega
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        have h0 : (((B.submatrix f g).submatrix id j.succAbove).submatrix f' g').det = 0 :=
          det_zero_of_column_eq hne (fun r ↦ by simp [hab])
        rw [h0]; exact ⟨0, rfl⟩

/-- Helper: given a `(k + 1) × (k + 1)` minimal non-TU submatrix of `B` where `B \ row 0` and
`B \ col 0` are TU, we can pivot to an equivalent `(A', B')` with `B' 0 0 = 0` and both
`B' \ row 0` and `B' \ col 0` still TU. -/
private lemma exists_zero_corner_almostTU_aux {m n : ℕ} :
    ∀ k : ℕ,
      ∀ {A : Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod 2)}
        {B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ},
        B.IsSigning A →
        (B.submatrix Fin.succ id).IsTotallyUnimodular →
        (B.submatrix id Fin.succ).IsTotallyUnimodular →
        (∃ (f : Fin (k + 1) → Fin (m + 1)) (g : Fin (k + 1) → Fin (n + 1)),
          Injective f ∧ Injective g ∧ (B.submatrix f g).IsMinimalNonTU) →
        ∃ (A' : Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod 2))
          (B' : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ),
          IsBinaryMatrixEquiv A A' ∧ B'.IsSigning A' ∧ B' 0 0 = 0 ∧
          (B'.submatrix Fin.succ id).IsTotallyUnimodular ∧
          (B'.submatrix id Fin.succ).IsTotallyUnimodular := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B hS hRowTU hColTU ⟨f, g, hf, hg, hminN⟩
    by_cases h00 : B 0 0 = 0
    · exact ⟨A, B, .refl A, hS, h00, hRowTU, hColTU⟩
    · have hk0 : 0 < k := by
        by_contra h
        have hk : k = 0 := by omega
        subst hk
        have hdet : (B.submatrix f g).det = B (f 0) (g 0) := by simp
        exact hminN.2.1 (hdet.symm ▸ hS.1 (f 0) (g 0))
      have h0f : ∃ r₀ : Fin (k + 1), f r₀ = 0 := by
        by_contra hno; push Not at hno
        have hsub : B.submatrix f g =
            (B.submatrix Fin.succ id).submatrix (fun a ↦ (f a).pred (hno a)) g := by
          ext a b; simp [Fin.succ_pred]
        have hmem := (isTotallyUnimodular_iff _).mp hRowTU (k + 1)
          (fun a ↦ (f a).pred (hno a)) g
        rw [← hsub] at hmem
        exact hminN.2.1 hmem
      have h0g : ∃ c₀ : Fin (k + 1), g c₀ = 0 := by
        by_contra hno; push Not at hno
        have hsub : B.submatrix f g =
            (B.submatrix id Fin.succ).submatrix f (fun b ↦ (g b).pred (hno b)) := by
          ext a b; simp [Fin.succ_pred]
        have hmem := (isTotallyUnimodular_iff _).mp hColTU (k + 1) f
          (fun b ↦ (g b).pred (hno b))
        rw [← hsub] at hmem
        exact hminN.2.1 hmem
      obtain ⟨r₀, hr₀⟩ := h0f
      obtain ⟨c₀, hc₀⟩ := h0g
      let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 r₀
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 c₀
      let f1 := f ∘ σ
      let g1 := g ∘ τ
      have hf1 : Injective f1 := hf.comp σ.injective
      have hg1 : Injective g1 := hg.comp τ.injective
      have hf1_0 : f1 0 = 0 := by simp [f1, σ, hr₀]
      have hg1_0 : g1 0 = 0 := by simp [g1, τ, hc₀]
      have hN1 : (B.submatrix f1 g1).IsMinimalNonTU := by
        simpa [f1, g1, submatrix_submatrix] using hminN.submatrix_perm σ τ
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          let p := f1 1
          let q := g1 1
          have hp0 : p ≠ 0 := fun h ↦ Fin.zero_ne_one (hf1 (h.trans hf1_0.symm)).symm
          have hq0 : q ≠ 0 := fun h ↦ Fin.zero_ne_one (hg1 (h.trans hg1_0.symm)).symm
          have hdet2 : |(B.submatrix f1 g1).det| = 2 := (hN1.abs_det_eq_two_and_minors).1
          have hdet_eq : (B.submatrix f1 g1).det = B 0 0 * B p q - B 0 q * B p 0 := by
            rw [det_fin_two]; simp [hf1_0, hg1_0, p, q]
          have h1 := (mem_signRange_iff _).mp (hS.1 0 0)
          have h2 := (mem_signRange_iff _).mp (hS.1 p q)
          have h3 := (mem_signRange_iff _).mp (hS.1 0 q)
          have h4 := (mem_signRange_iff _).mp (hS.1 p 0)
          have hrel : B 0 0 * B p q = -(B 0 q * B p 0) ∧ B p q ≠ 0 := by
            rw [hdet_eq] at hdet2
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
              rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
              simp [h1, h2, h3, h4] at hdet2 ⊢
          have hpq_ne : B p q ≠ 0 := hrel.2
          have hApq : A p q = 1 := (hS.ne_zero_iff p q).mp hpq_ne
          let Bflip : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := of fun i j ↦
            if i = 0 ∧ j = 0 then -B 0 0 else B i j
          have hBflipS : Bflip.IsSigning A := by
            refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
            · simp only [Bflip, of_apply]
              split_ifs
              · rcases (mem_signRange_iff _).mp (hS.1 0 0) with h | h | h <;>
                  rw [mem_signRange_iff] <;> simp [h]
              · exact hS.1 i j
            · simp only [Bflip, of_apply]
              split_ifs with h
              · rcases h with ⟨rfl, rfl⟩
                have hneg : ∀ x : ZMod 2, -x = x := by decide
                simpa [hneg] using hS.2 0 0
              · exact hS.2 i j
          have hBflipRow : Bflip.submatrix Fin.succ id = B.submatrix Fin.succ id := by
            ext i j; simp [Bflip, Fin.succ_ne_zero]
          have hBflipCol : Bflip.submatrix id Fin.succ = B.submatrix id Fin.succ := by
            ext i j; simp [Bflip, Fin.succ_ne_zero]
          let B' := Bflip.realPivot p q
          have hp_pred : (p.pred hp0).succ = p := Fin.succ_pred p hp0
          have hq_pred : (q.pred hq0).succ = q := Fin.succ_pred q hq0
          have hB'Row : (B'.submatrix Fin.succ id).IsTotallyUnimodular := by
            have hsub : B'.submatrix Fin.succ id =
                (Bflip.submatrix Fin.succ id).realPivot (p.pred hp0) q := by
              have h := realPivot_submatrix Bflip Fin.succ id (Fin.succ_injective m) injective_id
                (p.pred hp0) q
              simpa [hp_pred, B'] using h
            rw [hsub, hBflipRow]
            exact hRowTU.realPivot (by simpa [hp_pred] using hpq_ne)
          have hB'Col : (B'.submatrix id Fin.succ).IsTotallyUnimodular := by
            have hsub : B'.submatrix id Fin.succ =
                (Bflip.submatrix id Fin.succ).realPivot p (q.pred hq0) := by
              have h := realPivot_submatrix Bflip id Fin.succ injective_id (Fin.succ_injective n)
                p (q.pred hq0)
              simpa [hq_pred, B'] using h
            rw [hsub, hBflipCol]
            exact hColTU.realPivot (by simpa [hq_pred] using hpq_ne)
          have hB'00 : B' 0 0 = 0 := by
            have hval : B' 0 0 = -B 0 0 - B p q * B 0 q * B p 0 := by
              simp [B', realPivot_apply_ne _ hp0.symm hq0.symm, Bflip, hp0, hq0]
            have hsq : B p q * B p q = 1 := hS.1.sq_eq_one_of_ne_zero hpq_ne
            have hmul : B p q * B' 0 0 = 0 := by
              calc
                B p q * B' 0 0 = -(B 0 0 * B p q) - (B p q * B p q) * (B 0 q * B p 0) := by
                  rw [hval]; ring
                _ = 0 := by rw [hrel.1, hsq]; ring
            exact (mul_eq_zero.mp hmul).resolve_left hpq_ne
          have hB'Sign : B'.IsSigning (A.binPivot p q) := by
            refine ⟨fun i j ↦ ?_, fun i j ↦
              realPivot_mod_two hBflipS (by simp [Bflip, hp0, hpq_ne]) i j⟩
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rw [hB'00]; exact ⟨0, rfl⟩
              | succ j' => exact hB'Col.isSignMatrix 0 j'
            | succ i' => exact hB'Row.isSignMatrix i' j
          exact ⟨A.binPivot p q, B', .pivot A p q hApq, hB'Sign, hB'00, hB'Row, hB'Col⟩
        | succ k'' =>
          have hDdet : |((B.submatrix f1 g1).submatrix Fin.succ Fin.succ).det| = 1 := by
            simpa using (hN1.abs_det_eq_two_and_minors).2 0 0
          have hDne : ∃ a b : Fin (k'' + 2), B (f1 a.succ) (g1 b.succ) ≠ 0 := by
            by_contra hall; push Not at hall
            have hzero : ((B.submatrix f1 g1).submatrix Fin.succ Fin.succ).det = 0 :=
              det_eq_zero_of_row_eq_zero (0 : Fin (k'' + 2)) (fun b ↦ by simpa using hall 0 b)
            rw [hzero] at hDdet; simp at hDdet
          obtain ⟨a₀, b₀, hab₀⟩ := hDne
          let p := f1 a₀.succ
          let q := g1 b₀.succ
          have hp0 : p ≠ 0 := fun h ↦ Fin.succ_ne_zero a₀ (hf1 (h.trans hf1_0.symm))
          have hq0 : q ≠ 0 := fun h ↦ Fin.succ_ne_zero b₀ (hg1 (h.trans hg1_0.symm))
          have hApq : A p q = 1 := (hS.ne_zero_iff p q).mp hab₀
          let B' := B.realPivot p q
          have hp_pred : (p.pred hp0).succ = p := Fin.succ_pred p hp0
          have hq_pred : (q.pred hq0).succ = q := Fin.succ_pred q hq0
          have hB'Row : (B'.submatrix Fin.succ id).IsTotallyUnimodular := by
            have hsub : B'.submatrix Fin.succ id =
                (B.submatrix Fin.succ id).realPivot (p.pred hp0) q := by
              have h := realPivot_submatrix B Fin.succ id (Fin.succ_injective m) injective_id
                (p.pred hp0) q
              simpa [hp_pred, B'] using h
            rw [hsub]
            exact hRowTU.realPivot (by simpa [hp_pred] using hab₀)
          have hB'Col : (B'.submatrix id Fin.succ).IsTotallyUnimodular := by
            have hsub : B'.submatrix id Fin.succ =
                (B.submatrix id Fin.succ).realPivot p (q.pred hq0) := by
              have h := realPivot_submatrix B id Fin.succ injective_id (Fin.succ_injective n)
                p (q.pred hq0)
              simpa [hq_pred, B'] using h
            rw [hsub]
            exact hColTU.realPivot (by simpa [hq_pred] using hab₀)
          have hB'00_sign : B' 0 0 ∈ Set.range (SignType.cast : SignType → ℤ) := by
            have h2 := hN1.proper_submatrix_mem (Fin.cons 0 (fun _ : Fin 1 ↦ a₀.succ))
              (Fin.cons 0 (fun _ : Fin 1 ↦ b₀.succ)) (by omega)
            have hdet2 : ((B.submatrix f1 g1).submatrix
                (Fin.cons 0 (fun _ : Fin 1 ↦ a₀.succ))
                (Fin.cons 0 (fun _ : Fin 1 ↦ b₀.succ))).det =
                B 0 0 * B p q - B 0 q * B p 0 := by
              rw [det_fin_two]; simp [hf1_0, hg1_0, p, q]
            rw [hdet2] at h2
            have hval : B' 0 0 = B p q * (B 0 0 * B p q - B 0 q * B p 0) := by
              have hsq : B p q * B p q = 1 := hS.1.sq_eq_one_of_ne_zero hab₀
              rw [show B' 0 0 = B.realPivot p q 0 0 from rfl,
                realPivot_apply_ne _ hp0.symm hq0.symm]
              calc
                B 0 0 - B p q * B 0 q * B p 0 =
                    (B p q * B p q) * B 0 0 - B p q * B 0 q * B p 0 := by rw [hsq, one_mul]
                _ = B p q * (B 0 0 * B p q - B 0 q * B p 0) := by ring
            rw [hval, mem_signRange_iff]
            rcases mul_self_eq_one_iff.mp (hS.1.sq_eq_one_of_ne_zero hab₀) with hp | hp <;>
              rcases (mem_signRange_iff _).mp h2 with hd | hd | hd <;>
              rw [hd] <;> simp [p, q, hp]
          have hB'Sign : B'.IsSigning (A.binPivot p q) := by
            refine ⟨fun i j ↦ ?_, fun i j ↦ realPivot_mod_two hS hab₀ i j⟩
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact hB'00_sign
              | succ j' => exact hB'Col.isSignMatrix 0 j'
            | succ i' => exact hB'Row.isSignMatrix i' j
          let f' : Fin (k'' + 2) → Fin (m + 1) := f1 ∘ a₀.succ.succAbove
          let g' : Fin (k'' + 2) → Fin (n + 1) := g1 ∘ b₀.succ.succAbove
          have hf'_avoid : ∀ i, f' i ≠ p := fun i h ↦ Fin.succAbove_ne a₀.succ i (hf1 h)
          have hg'_avoid : ∀ j, g' j ≠ q := fun j h ↦ Fin.succAbove_ne b₀.succ j (hg1 h)
          have hdet_pivot := det_submatrix_realPivot_avoid B
            (hS.1.sq_eq_one_of_ne_zero hab₀) f' g' hf'_avoid hg'_avoid
          have hrange_f : Set.range (Fin.cons p f') = Set.range f1 := by
            ext x; simp only [Set.mem_range]; constructor
            · rintro ⟨i, rfl⟩
              cases i using Fin.cases with
              | zero => exact ⟨a₀.succ, rfl⟩
              | succ i' => exact ⟨a₀.succ.succAbove i', rfl⟩
            · rintro ⟨i, rfl⟩
              by_cases hi : i = a₀.succ
              · exact ⟨0, by simp [hi, p]⟩
              · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
                exact ⟨j.succ, by simp [f', hj]⟩
          have hrange_g : Set.range (Fin.cons q g') = Set.range g1 := by
            ext x; simp only [Set.mem_range]; constructor
            · rintro ⟨i, rfl⟩
              cases i using Fin.cases with
              | zero => exact ⟨b₀.succ, rfl⟩
              | succ i' => exact ⟨b₀.succ.succAbove i', rfl⟩
            · rintro ⟨i, rfl⟩
              by_cases hi : i = b₀.succ
              · exact ⟨0, by simp [hi, q]⟩
              · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
                exact ⟨j.succ, by simp [g', hj]⟩
          have hcons_f_inj : Injective (Fin.cons p f') := fun i j hij ↦ by
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' => exact (hf'_avoid j' hij.symm).elim
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact (hf'_avoid i' hij).elim
              | succ j' => exact congrArg Fin.succ (Fin.succAbove_right_injective (hf1 hij))
          have hcons_g_inj : Injective (Fin.cons q g') := fun i j hij ↦ by
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' => exact (hg'_avoid j' hij.symm).elim
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact (hg'_avoid i' hij).elim
              | succ j' => exact congrArg Fin.succ (Fin.succAbove_right_injective (hg1 hij))
          have habs_eq : |(B'.submatrix f' g').det| = 2 := by
            have h1 := abs_det_submatrix_eq_of_range_eq B hcons_f_inj hcons_g_inj
              hrange_f hrange_g
            have h2 : |(B'.submatrix f' g').det| =
                |(B.submatrix (Fin.cons p f') (Fin.cons q g')).det| := by
              rw [show B' = B.realPivot p q from rfl, hdet_pivot]
              rcases mul_self_eq_one_iff.mp (hS.1.sq_eq_one_of_ne_zero hab₀) with hp | hp <;>
                simp [p, q, hp]
            rw [h2, h1, (hN1.abs_det_eq_two_and_minors).1]
          have hB'notTU : ¬ (B'.submatrix f' g').IsTotallyUnimodular := fun hTU ↦ by
            have hm := (isTotallyUnimodular_iff _).mp hTU (k'' + 2) id id
            rw [submatrix_id_id, mem_signRange_iff_abs_le_one] at hm
            omega
          obtain ⟨k_sub, fs, gs, hfs, hgs, hminSub⟩ :=
            exists_min_nonTU_submatrix (fun a b ↦ hB'Sign.1 (f' a) (g' b)) hB'notTU
          have hk_le : k_sub + 1 ≤ k'' + 2 := by
            simpa using Fintype.card_le_of_injective fs hfs
          obtain ⟨A'', B'', heq2, hS2, h002, hRow2, hCol2⟩ :=
            ih k_sub (by omega) hB'Sign hB'Row hB'Col
              ⟨f' ∘ fs, g' ∘ gs, (hf1.comp Fin.succAbove_right_injective).comp hfs,
                (hg1.comp Fin.succAbove_right_injective).comp hgs, hminSub⟩
          exact ⟨A'', B'', .trans (.pivot A p q hApq) heq2, hS2, h002, hRow2, hCol2⟩

/-- Every minimal non-regular `(m + 1) × (n + 1)` binary matrix is equivalent to one admitting a
`{0, ±1}` signing `B` with `B 0 0 = 0`, `B \ row 0` TU, and `B \ col 0` TU. -/
theorem exists_zero_corner_almostTU {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) :
    ∃ (A' : Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod 2))
      (B' : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ),
      IsBinaryMatrixEquiv A A' ∧ B'.IsSigning A' ∧ B' 0 0 = 0 ∧
      (B'.submatrix Fin.succ id).IsTotallyUnimodular ∧
      (B'.submatrix id Fin.succ).IsTotallyUnimodular := by
  obtain ⟨B, hS, hRowTU, hColTU⟩ := exists_almostTU_signing hmin
  have hnotTU : ¬ B.IsTotallyUnimodular := fun h ↦ hmin.1 ⟨B, h, hS⟩
  obtain ⟨k, f, g, hf, hg, hminN⟩ := exists_min_nonTU_submatrix hS.1 hnotTU
  exact exists_zero_corner_almostTU_aux k hS hRowTU hColTU ⟨f, g, hf, hg, hminN⟩

end SupportAndGluing

end Matrix
