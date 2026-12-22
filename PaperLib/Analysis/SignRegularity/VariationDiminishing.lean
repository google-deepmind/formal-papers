module

public import PaperLib.Analysis.SignRegularity.Order
public import PaperLib.Analysis.SignRegularity.SignVariations

import PaperLib.Analysis.SignRegularity.Density
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Karlin's Variation-Diminishing Theorem for Sign-Regular Matrices

Finite-dimensional variation-diminishing theorems for strictly sign-regular, weakly
sign-regular, and totally nonnegative matrices (Karlin, *Total Positivity*, Vol. 1,
Chapter 3, Theorem 3.1 and Proposition 3.1), proved under standard Lean axioms.

## Main declarations

* Strictly sign-regular variation diminution over ordered fields:
  `Matrix.IsStrictlySignRegularOfOrderWith.mulVec_ne_zero`,
  `Matrix.IsStrictlySignRegularOfOrderWith.strongSignChanges_mulVec_le`,
  `Matrix.IsStrictlySignRegularOfOrderWith.weakSignChanges_mulVec_le`,
  `Matrix.IsStrictlySignRegularOfOrderWith.firstNonzeroSign_mulVec_eq_of_eq`,
  `Matrix.IsStrictlySignRegularOfOrderWith.lastNonzeroSign_mulVec_eq_of_eq`,
  `Matrix.IsStrictlySignRegularOfOrderWith.firstStrongSign_mulVec_eq_of_eq`,
  `Matrix.IsStrictlySignRegularOfOrderWith.lastStrongSign_mulVec_eq_of_eq`,
  `Matrix.IsStrictlySignRegularOfOrder.mulVec_ne_zero`,
  `Matrix.IsStrictlySignRegularOfOrder.strongSignChanges_mulVec_le`,
  `Matrix.IsStrictlySignRegularOfOrder.weakSignChanges_mulVec_le`,
  `Matrix.IsTotallyPositiveOfOrder.strongSignChanges_mulVec_le`,
  `Matrix.IsTotallyPositiveOfOrder.weakSignChanges_mulVec_le`,
  `Matrix.IsTotallyPositiveOfOrder.firstNonzeroSign_mulVec_eq_of_eq`,
  `Matrix.IsTotallyPositiveOfOrder.lastNonzeroSign_mulVec_eq_of_eq`,
  `Matrix.IsTotallyPositiveOfOrder.firstStrongSign_mulVec_eq_of_eq`,
  `Matrix.IsTotallyPositiveOfOrder.lastStrongSign_mulVec_eq_of_eq`.
* Weak sign-regular variation diminution over `ℝ` via Gantmacher–Krein density:
  `Matrix.IsSignRegularOfOrderWith.weakSignChanges_mulVec_le`,
  `Matrix.IsSignRegularOfOrder.weakSignChanges_mulVec_le`,
  `Matrix.IsSignRegularOfOrderWith.firstNonzeroSign_mulVec_eq_of_eq`,
  `Matrix.IsSignRegularOfOrderWith.lastNonzeroSign_mulVec_eq_of_eq`.
* Totally nonnegative corollaries and monotonicity preservation over `ℝ`:
  `Matrix.IsTotallyNonnegOfOrder.weakSignChanges_mulVec_le`,
  `Matrix.IsTotallyNonnegOfOrder.firstNonzeroSign_mulVec_eq_of_eq`,
  `Matrix.IsTotallyNonnegOfOrder.lastNonzeroSign_mulVec_eq_of_eq`,
  `Matrix.IsTotallyNonnegOfOrder.monotone_mulVec`,
  `Matrix.IsTotallyNonnegOfOrder.antitone_mulVec`.

## References

* Zakaria Derbazi, *On a connection between total positivity and Bernoulli stopping problems*,
  arXiv:2411.07103 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Private block-aggregation and determinant helpers -/

section BlockHelpers

private def blockWeight {n k : ℕ} {R : Type*} [Field R] [LinearOrder R]
    (x : Fin n → R) (s : Fin (k + 2) → ℕ) (b : Fin (k + 1)) (j : Fin n) : R :=
  if s b.castSucc ≤ j.val ∧ j.val < s b.succ then |x j| else 0

private def blockAggMatrix {m n k : ℕ} {R : Type*} [Field R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R)
    (s : Fin (k + 2) → ℕ) : Matrix (Fin m) (Fin (k + 1)) R :=
  Matrix.of fun i b ↦ ∑ j : Fin n, blockWeight x s b j * A i j

private lemma blockWeight_nonneg {n k : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (x : Fin n → R) (s : Fin (k + 2) → ℕ) (b : Fin (k + 1))
    (j : Fin n) : 0 ≤ blockWeight x s b j := by
  unfold blockWeight
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

private lemma blockWeight_mem_of_ne_zero {n k : ℕ} {R : Type*} [Field R] [LinearOrder R]
    {x : Fin n → R} {s : Fin (k + 2) → ℕ} {b : Fin (k + 1)} {j : Fin n}
    (h : blockWeight x s b j ≠ 0) : s b.castSucc ≤ j.val ∧ j.val < s b.succ := by
  unfold blockWeight at h
  split_ifs at h with hmem
  · exact hmem
  · exact absurd rfl h

private lemma strictMono_of_blockWeight_prod_ne_zero {n k d : ℕ} {R : Type*} [Field R]
    [LinearOrder R] {x : Fin n → R} {s : Fin (k + 2) → ℕ}
    (hs_mono : StrictMono s) {cols : Fin d → Fin (k + 1)} (hcols : StrictMono cols)
    {j : Fin d → Fin n} (hprod : ∏ a : Fin d, blockWeight x s (cols a) (j a) ≠ 0) :
    StrictMono j := by
  intro a b hab
  have ha_ne : blockWeight x s (cols a) (j a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod a (Finset.mem_univ a)
  have hb_ne : blockWeight x s (cols b) (j b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod b (Finset.mem_univ b)
  have ha : (j a).val < s (cols a).succ := (blockWeight_mem_of_ne_zero ha_ne).2
  have hb : s (cols b).castSucc ≤ (j b).val := (blockWeight_mem_of_ne_zero hb_ne).1
  have hcol_le : (cols a).succ ≤ (cols b).castSucc := hcols hab
  exact ha.trans_le ((hs_mono.monotone hcol_le).trans hb)

private lemma blockAggMatrix_submatrix_det {m n k d : ℕ} {R : Type*} [Field R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R)
    (s : Fin (k + 2) → ℕ) (rows : Fin d → Fin m) (cols : Fin d → Fin (k + 1)) :
    ((blockAggMatrix A x s).submatrix rows cols).det =
      ∑ j : Fin d → Fin n,
        (∏ b : Fin d, blockWeight x s (cols b) (j b)) * (A.submatrix rows j).det := by
  have hprod : ∀ σ : Equiv.Perm (Fin d),
      ∏ b : Fin d, (blockAggMatrix A x s).submatrix rows cols (σ b) b =
        ∑ j : Fin d → Fin n,
          (∏ b : Fin d, blockWeight x s (cols b) (j b)) * ∏ b : Fin d, A (rows (σ b)) (j b) := by
    intro σ
    simp only [submatrix_apply, blockAggMatrix, of_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  calc ((blockAggMatrix A x s).submatrix rows cols).det
      = ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : R) *
          ∑ j : Fin d → Fin n,
            (∏ b : Fin d, blockWeight x s (cols b) (j b)) * ∏ b : Fin d, A (rows (σ b)) (j b) := by
        rw [det_apply']
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [hprod σ]
    _ = ∑ j : Fin d → Fin n,
          (∏ b : Fin d, blockWeight x s (cols b) (j b)) * (A.submatrix rows j).det := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [det_apply', Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [submatrix_apply]
        ring

private lemma isStrictlySignRegularOfOrderWith_blockAggMatrix {m n k r : ℕ} {ε : ℕ → ℤˣ}
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin m) (Fin n) R} (hkr : k + 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} {s : Fin (k + 2) → ℕ}
    (hs_mono : StrictMono s)
    (hs_nz : ∀ b : Fin (k + 1), ∃ j : Fin n, s b.castSucc ≤ j.val ∧ j.val < s b.succ ∧ x j ≠ 0) :
    (blockAggMatrix A x s).IsStrictlySignRegularOfOrderWith (k + 1) ε := by
  intro d hd1 hdk rows cols hrows hcols
  rw [blockAggMatrix_submatrix_det, Finset.mul_sum]
  choose rep hrep1 hrep2 hrep_nz using hs_nz
  let j₀ : Fin d → Fin n := fun a ↦ rep (cols a)
  have hj₀_pos : 0 < ∏ b : Fin d, blockWeight x s (cols b) (j₀ b) := by
    refine Finset.prod_pos fun b _ ↦ ?_
    unfold blockWeight
    rw [ite_eq_left ⟨hrep1 (cols b), hrep2 (cols b)⟩]
    exact abs_pos.mpr (hrep_nz (cols b))
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · rw [← mul_assoc, mul_comm ((ε d : ℤ) : R), mul_assoc]
    rcases eq_or_ne (∏ b : Fin d, blockWeight x s (cols b) (j b)) 0 with h0 | hne
    · rw [h0, zero_mul]
    · have hj_mono : StrictMono j := strictMono_of_blockWeight_prod_ne_zero hs_mono hcols hne
      have hprod_pos : 0 < ∏ b : Fin d, blockWeight x s (cols b) (j b) :=
        lt_of_le_of_ne
          (Finset.prod_nonneg fun b _ ↦ blockWeight_nonneg x s (cols b) (j b)) hne.symm
      exact (mul_pos hprod_pos (hA hd1 (hdk.trans hkr) hrows hj_mono)).le
  · rw [← mul_assoc, mul_comm ((ε d : ℤ) : R), mul_assoc]
    have hj₀_mono : StrictMono j₀ :=
      strictMono_of_blockWeight_prod_ne_zero hs_mono hcols hj₀_pos.ne'
    exact mul_pos hj₀_pos (hA hd1 (hdk.trans hkr) hrows hj₀_mono)

private lemma unique_block_of_strictMono {n k : ℕ} {s : Fin (k + 2) → ℕ}
    (hs_mono : StrictMono s) (hs_0 : s 0 = 0) (hs_last : s (Fin.last (k + 1)) = n)
    (j : Fin n) : ∃! b : Fin (k + 1), s b.castSucc ≤ j.val ∧ j.val < s b.succ := by
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun b ↦ s b.castSucc ≤ j.val
  have h0_mem : (0 : Fin (k + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs_0]⟩
  let b₀ : Fin (k + 1) := S.max' ⟨0, h0_mem⟩
  have hb₀_le : s b₀.castSucc ≤ j.val := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  have hb₀_lt : j.val < s b₀.succ := by
    by_cases hlast : b₀ = Fin.last k
    · rw [hlast, Fin.succ_last, hs_last]; exact j.isLt
    · have hlt_k : b₀.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b₀.isLt)
        (fun h ↦ hlast (Fin.ext h))
      let b' : Fin (k + 1) := ⟨b₀.val + 1, Nat.add_lt_add_right hlt_k 1⟩
      have hb'_not : b' ∉ S := fun hmem ↦
        Nat.not_lt_of_le (Finset.le_max' S b' hmem) (Nat.lt_succ_self b₀.val)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb'_not
      have hcast : b'.castSucc = b₀.succ := Fin.ext rfl
      rwa [← hcast]
  refine ⟨b₀, ⟨hb₀_le, hb₀_lt⟩, fun b ⟨hb_le, hb_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy b b₀ with hlt | rfl | hgt
  · have hstep : b.succ ≤ b₀.castSucc := hlt
    exact absurd (lt_of_lt_of_le hb_lt ((hs_mono.monotone hstep).trans hb₀_le)) (lt_irrefl _)
  · rfl
  · have hstep : b₀.succ ≤ b.castSucc := hgt
    exact absurd (lt_of_lt_of_le hb₀_lt ((hs_mono.monotone hstep).trans hb_le)) (lt_irrefl _)

private lemma abs_mul_alt_eq {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (σ : ℤˣ) (b : ℕ) {v : R} (hv : 0 ≤ (σ : R) * (-1 : R) ^ b * v) :
    |v| * ((σ : R) * (-1 : R) ^ b) = v := by
  let u : R := (σ : R) * (-1 : R) ^ b
  have hu_sq : u * u = 1 := by
    have hσ : ((σ : ℤ) : R) * ((σ : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
    have hp : ((-1 : R) ^ b) * ((-1 : R) ^ b) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc u * u = (((σ : ℤ) : R) * ((σ : ℤ) : R)) * (((-1 : R) ^ b) * ((-1 : R) ^ b)) := by
          dsimp only [u]; ring
      _ = 1 := by rw [hσ, hp, mul_one]
  have habs_u : |u| = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
      simp [u, hm, pow_add, pow_mul]
  have habs_v : |v| = u * v := by
    calc |v| = 1 * |v| := (one_mul _).symm
      _ = |u| * |v| := by rw [habs_u]
      _ = |u * v| := (abs_mul u v).symm
      _ = u * v := abs_of_nonneg hv
  change |v| * u = v
  rw [habs_v, mul_right_comm, hu_sq, one_mul]

private lemma mulVec_eq_blockAggMatrix_mulVec {m n k : ℕ}
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) (σ : ℤˣ) (s : Fin (k + 2) → ℕ)
    (hs_mono : StrictMono s) (hs_0 : s 0 = 0) (hs_last : s (Fin.last (k + 1)) = n)
    (hs_sign : ∀ b : Fin (k + 1), ∀ j : Fin n,
      s b.castSucc ≤ j.val → j.val < s b.succ → 0 ≤ (σ : R) * (-1 : R) ^ b.val * x j) :
    A *ᵥ x = blockAggMatrix A x s *ᵥ (fun b : Fin (k + 1) ↦ (σ : R) * (-1 : R) ^ b.val) := by
  ext i
  simp only [mulVec, dotProduct, blockAggMatrix, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨b₀, ⟨hb₀_1, hb₀_2⟩, hb₀_uniq⟩ := unique_block_of_strictMono hs_mono hs_0 hs_last j
  rw [Finset.sum_eq_single b₀]
  · unfold blockWeight
    rw [ite_eq_left ⟨hb₀_1, hb₀_2⟩, mul_right_comm,
      abs_mul_alt_eq σ b₀.val (hs_sign b₀ j hb₀_1 hb₀_2), mul_comm]
  · intro b _ hbne
    unfold blockWeight
    have hnot : ¬ (s b.castSucc ≤ j.val ∧ j.val < s b.succ) := fun h ↦ hbne (hb₀_uniq b h)
    rw [ite_eq_right hnot, zero_mul, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ b₀) hnot

private lemma mulVec_eq_zero_of_det_ne_zero {d : ℕ} {R : Type*} [Field R]
    {M : Matrix (Fin d) (Fin d) R} (hdet : M.det ≠ 0) {v : Fin d → R} (hMv : M *ᵥ v = 0) :
    v = 0 := by
  have h1 : (M.adjugate * M) *ᵥ v = 0 := by
    rw [← mulVec_mulVec, hMv, mulVec_zero]
  rw [adjugate_mul, smul_mulVec, one_mulVec] at h1
  exact (smul_eq_zero.mp h1).resolve_left hdet

private lemma det_eq_zero_of_mulVec_eq_zero {d : ℕ} {R : Type*} [Field R]
    {M : Matrix (Fin d) (Fin d) R} {v : Fin d → R} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) :
    M.det = 0 := by
  by_contra hdet
  exact hv (mulVec_eq_zero_of_det_ne_zero hdet hMv)

private lemma det_cons_col_zero_linComb {k : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (c : Fin (k + 1) → R) :
    (Matrix.of fun β : Fin (k + 1) ↦
      Fin.cons ((B *ᵥ c) β) (fun a : Fin k ↦ B β a.succ)).det = c 0 * B.det := by
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun β : Fin (k + 1) ↦ Fin.cons ((B *ᵥ c) β) (fun a : Fin k ↦ B β a.succ)
  have hN : N = B.updateCol 0 (B *ᵥ c) := by
    ext β j; refine Fin.cases ?_ (fun a ↦ ?_) j <;> simp [N]
  have hcol : B *ᵥ c = c 0 • (fun β ↦ B β 0) +
      ∑ a : Fin k, c a.succ • (fun β ↦ B β a.succ) := by
    ext β
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, mul_comm]
  have hsum_zero : ∀ s : Finset (Fin k),
      (B.updateCol 0 (c 0 • (fun β ↦ B β 0) +
        ∑ a ∈ s, c a.succ • (fun β ↦ B β a.succ))).det = c 0 * B.det := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, add_zero, det_updateCol_smul]
      have hB0 : B.updateCol 0 (fun β ↦ B β 0) = B := by
        ext β j; rcases eq_or_ne j 0 with rfl | hj <;> simp [*]
      rw [hB0]
    | @insert a s ha ih =>
      have hrearr : (c 0 • fun β ↦ B β 0) + (c a.succ • (fun β ↦ B β a.succ) +
          ∑ x ∈ s, c x.succ • fun β ↦ B β x.succ) =
          ((c 0 • fun β ↦ B β 0) + ∑ x ∈ s, c x.succ • fun β ↦ B β x.succ) +
          c a.succ • fun β ↦ B β a.succ := by abel
      rw [Finset.sum_insert ha, hrearr, det_updateCol_add, det_updateCol_smul, ih]
      have hcol_eq : (B.updateCol 0 (fun β ↦ B β a.succ)).det = 0 :=
        det_zero_of_column_eq (Fin.succ_ne_zero a).symm (by simp)
      rw [hcol_eq, mul_zero, add_zero]
  change N.det = c 0 * B.det
  rw [hN, hcol, hsum_zero Finset.univ]

private lemma submatrix_det_ne_zero {m n d r : ℕ} {ε : ℕ → ℤˣ}
    {R : Type*} [CommRing R] [LinearOrder R]
    {B : Matrix (Fin m) (Fin n) R} (hB : B.IsStrictlySignRegularOfOrderWith r ε)
    (hd1 : 1 ≤ d) (hdr : d ≤ r) {rows : Fin d → Fin m} {cols : Fin d → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) : (B.submatrix rows cols).det ≠ 0 := by
  have hpos := hB hd1 hdr hrows hcols
  intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

end BlockHelpers

/-! ### 2. Strictly sign-regular variation diminution over ordered fields -/

section StrictlySignRegular

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma strongSignChanges_mulVec_le_aux {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hx : x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) :
    (weakSignChanges x + 1 ≤ m → A *ᵥ x ≠ 0) ∧
      strongSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
  obtain ⟨σ, s, _, hs_mono, hs_0, hs_last, hs_sign, hs_nz⟩ := exists_signBlockPartition hx
  generalize hk_def : weakSignChanges x = k at hvar s hs_mono hs_0 hs_last hs_sign hs_nz ⊢
  have hkr : k + 1 ≤ r := by omega
  let B := blockAggMatrix A x s
  let c : Fin (k + 1) → R := fun b ↦ (σ : R) * (-1 : R) ^ b.val
  have hB : B.IsStrictlySignRegularOfOrderWith (k + 1) ε :=
    isStrictlySignRegularOfOrderWith_blockAggMatrix hkr hA hs_mono hs_nz
  have hAx : A *ᵥ x = B *ᵥ c :=
    mulVec_eq_blockAggMatrix_mulVec A x σ s hs_mono hs_0 hs_last hs_sign
  have hc0 : c 0 ≠ 0 := by
    simp only [c, Fin.val_zero, pow_zero, mul_one, ne_eq, Int.cast_eq_zero]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have hne_of_le : k + 1 ≤ m → A *ᵥ x ≠ 0 := by
    intro hkm h0
    let rows : Fin (k + 1) → Fin m := Fin.castLE hkm
    have hdet : (B.submatrix rows id).det ≠ 0 :=
      submatrix_det_ne_zero hB (Nat.succ_pos k) le_rfl (Fin.strictMono_castLE hkm) strictMono_id
    have hsub0 : (B.submatrix rows id) *ᵥ c = 0 := by
      ext a
      have ha := congr_fun (hAx ▸ h0) (rows a)
      simpa [mulVec, dotProduct] using ha
    exact hc0 (congr_fun (mulVec_eq_zero_of_det_ne_zero hdet hsub0) 0)
  refine ⟨hne_of_le, ?_⟩
  by_cases hkm : k + 1 ≤ m
  · have hy : A *ᵥ x ≠ 0 := hne_of_le hkm
    by_contra hgt
    have hk1 : k + 1 ≤ strongSignChanges (A *ᵥ x) := Nat.lt_of_not_ge hgt
    obtain ⟨idx, θ, hidx, hnn⟩ := (le_strongSignChanges_iff_exists_strictMono hy (k + 1)).mp hk1
    let M : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
      Matrix.of fun β : Fin (k + 2) ↦
        Fin.cons ((A *ᵥ x) (idx β)) (fun b : Fin (k + 1) ↦ B (idx β) b)
    let v : Fin (k + 2) → R := Fin.cons (-1) c
    have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 0
    have hMv : M *ᵥ v = 0 := by
      ext β
      simp only [M, v, mulVec, dotProduct, of_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Pi.zero_apply]
      have hβ : (A *ᵥ x) (idx β) = (B *ᵥ c) (idx β) := congr_fun hAx (idx β)
      simp only [mulVec, dotProduct, Fin.sum_univ_succ] at hβ
      rw [hβ]
      ring
    have hMdet : M.det = 0 := det_eq_zero_of_mulVec_eq_zero hv hMv
    have hsub_eq : ∀ β : Fin (k + 2),
        M.submatrix β.succAbove Fin.succ = B.submatrix (idx ∘ β.succAbove) id := by
      intro β; ext a b; simp [M]
    have hsum_zero : 0 = ∑ β : Fin (k + 2),
        ((θ : R) * (-1 : R) ^ β.val * (A *ᵥ x) (idx β)) *
          ((ε (k + 1) : R) * (B.submatrix (idx ∘ β.succAbove) id).det) := by
      calc (0 : R) = ((θ : R) * (ε (k + 1) : R)) * M.det := by rw [hMdet, mul_zero]
        _ = ∑ β : Fin (k + 2),
              ((θ : R) * (-1 : R) ^ β.val * (A *ᵥ x) (idx β)) *
                ((ε (k + 1) : R) * (B.submatrix (idx ∘ β.succAbove) id).det) := by
          rw [det_succ_column_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [M, of_apply, Fin.cons_zero, hsub_eq β]; ring
    have h0_sub : (B.submatrix (idx ∘ (0 : Fin (k + 2)).succAbove) id).det ≠ 0 :=
      submatrix_det_ne_zero hB (Nat.succ_pos k) le_rfl
        (hidx.comp (Fin.strictMono_succAbove (0 : Fin (k + 2)))) strictMono_id
    have hex_nz : ∃ β₀ : Fin (k + 2), (A *ᵥ x) (idx β₀) ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub0 : (B.submatrix (idx ∘ (0 : Fin (k + 2)).succAbove) id) *ᵥ c = 0 := by
        ext a
        have ha := congr_fun hAx (idx ((0 : Fin (k + 2)).succAbove a))
        rw [hall ((0 : Fin (k + 2)).succAbove a)] at ha
        simpa [mulVec, dotProduct] using ha.symm
      exact hc0 (congr_fun (mulVec_eq_zero_of_det_ne_zero h0_sub hsub0) 0)
    obtain ⟨β₀, hβ₀⟩ := hex_nz
    have hθ_ne : ((θ : ℤ) : R) ≠ 0 := by
      rcases Int.units_eq_one_or θ with rfl | rfl <;> norm_num
    have hpos_sum : 0 < ∑ β : Fin (k + 2),
        ((θ : R) * (-1 : R) ^ β.val * (A *ᵥ x) (idx β)) *
          ((ε (k + 1) : R) * (B.submatrix (idx ∘ β.succAbove) id).det) := by
      refine Finset.sum_pos' (fun β _ ↦ ?_) ⟨β₀, Finset.mem_univ β₀, ?_⟩
      · exact mul_nonneg (hnn β)
          (hB (Nat.succ_pos k) le_rfl (hidx.comp (Fin.strictMono_succAbove β)) strictMono_id).le
      · have hf1 : 0 < (θ : R) * (-1 : R) ^ β₀.val * (A *ᵥ x) (idx β₀) :=
          lt_of_le_of_ne (hnn β₀) (mul_ne_zero (mul_ne_zero hθ_ne (pow_ne_zero _ (by norm_num)))
            hβ₀).symm
        exact mul_pos hf1
          (hB (Nat.succ_pos k) le_rfl (hidx.comp (Fin.strictMono_succAbove β₀)) strictMono_id)
    linarith
  · exact (strongSignChanges_le (A *ᵥ x)).trans (by omega)

/-- **Karlin's variation-diminishing theorem (nonvanishing)**: if `A : Matrix (Fin m) (Fin n) R` is
strictly sign-regular of order `r` (`1 ≤ r ≤ m`) and `x ≠ 0` satisfies `weakSignChanges x ≤ r - 1`,
then `A *ᵥ x ≠ 0`. -/
theorem IsStrictlySignRegularOfOrderWith.mulVec_ne_zero {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hrm : r ≤ m)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hx : x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) : A *ᵥ x ≠ 0 :=
  (strongSignChanges_mulVec_le_aux hr hA hx hvar).1 (by omega)

/-- **Karlin's variation-diminishing theorem (strictly sign-regular strong bound)**: if
`A : Matrix (Fin m) (Fin n) R` is strictly sign-regular of order `r` (`1 ≤ r`) and `x ≠ 0`
satisfies `weakSignChanges x ≤ r - 1`, then `strongSignChanges (A *ᵥ x) ≤ weakSignChanges x`. -/
theorem IsStrictlySignRegularOfOrderWith.strongSignChanges_mulVec_le {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hx : x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) : strongSignChanges (A *ᵥ x) ≤ weakSignChanges x :=
  (strongSignChanges_mulVec_le_aux hr hA hx hvar).2

/-- Weak sign variations never increase under multiplication by an order-`r` strictly
sign-regular matrix when `weakSignChanges x ≤ r - 1`. -/
theorem IsStrictlySignRegularOfOrderWith.weakSignChanges_mulVec_le {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R}
    (hvar : weakSignChanges x ≤ r - 1) : weakSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (weakSignChanges_le_strongSignChanges (A *ᵥ x)).trans
      (hA.strongSignChanges_mulVec_le hr hx hvar)

private lemma endpointSign_mulVec_eq_aux {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hy : A *ᵥ x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) {idx : Fin (weakSignChanges x + 1) → Fin m}
    {θ : ℤˣ} (hidx : StrictMono idx)
    (hnonneg : ∀ β : Fin (weakSignChanges x + 1),
      0 ≤ (θ : R) * (-1 : R) ^ β.val * (A *ᵥ x) (idx β)) :
    SignType.sign (θ : ℤ) =
      SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * firstNonzeroSign x := by
  have hx : x ≠ 0 := fun h0 ↦ hy (by subst h0; exact mulVec_zero A)
  obtain ⟨σ, s, hσ, hs_mono, hs_0, hs_last, hs_sign, hs_nz⟩ := exists_signBlockPartition hx
  generalize hk_def : weakSignChanges x = k at *
  have hkr : k + 1 ≤ r := by omega
  let B := blockAggMatrix A x s
  let c : Fin (k + 1) → R := fun b ↦ (σ : R) * (-1 : R) ^ b.val
  have hB : B.IsStrictlySignRegularOfOrderWith (k + 1) ε :=
    isStrictlySignRegularOfOrderWith_blockAggMatrix hkr hA hs_mono hs_nz
  have hAx : A *ᵥ x = B *ᵥ c :=
    mulVec_eq_blockAggMatrix_mulVec A x σ s hs_mono hs_0 hs_last hs_sign
  have hc0 : c 0 ≠ 0 := by
    simp only [c, Fin.val_zero, pow_zero, mul_one, ne_eq, Int.cast_eq_zero]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have hB_det : (B.submatrix idx id).det ≠ 0 :=
    submatrix_det_ne_zero hB (Nat.succ_pos k) le_rfl hidx strictMono_id
  have hex_nz : ∃ β₀ : Fin (k + 1), (A *ᵥ x) (idx β₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub0 : (B.submatrix idx id) *ᵥ c = 0 := by
      ext a
      have ha := congr_fun hAx (idx a)
      rw [hall a] at ha
      simpa [mulVec, dotProduct] using ha.symm
    exact hc0 (congr_fun (mulVec_eq_zero_of_det_ne_zero hB_det hsub0) 0)
  obtain ⟨β₀, hβ₀⟩ := hex_nz
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun β : Fin (k + 1) ↦
      Fin.cons ((A *ᵥ x) (idx β)) (fun a : Fin k ↦ B (idx β) a.succ)
  have hN_eq : N.det = (σ : R) * (B.submatrix idx id).det := by
    have hcol : N = Matrix.of fun β : Fin (k + 1) ↦
        Fin.cons (((B.submatrix idx id) *ᵥ c) β)
          (fun a : Fin k ↦ (B.submatrix idx id) β a.succ) := by
      ext β j
      refine Fin.cases ?_ (fun a ↦ ?_) j
      · have hβ := congr_fun hAx (idx β); simpa [N, mulVec, dotProduct] using hβ
      · simp [N]
    rw [hcol, det_cons_col_zero_linComb]; simp [c]
  let εk : ℤˣ := if k = 0 then 1 else ε k
  have hcof_pos : ∀ β : Fin (k + 1),
      0 < (εk : R) * (B.submatrix (idx ∘ β.succAbove) Fin.succ).det := by
    intro β
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0; simp [εk, det_isEmpty]
    · have hεk : εk = ε k := ite_eq_right (Nat.ne_of_gt hkpos)
      rw [hεk]
      exact hB hkpos (Nat.le_succ k) (hidx.comp (Fin.strictMono_succAbove β)) Fin.strictMono_succ
  have hsubN : ∀ β : Fin (k + 1),
      N.submatrix β.succAbove Fin.succ = B.submatrix (idx ∘ β.succAbove) Fin.succ := by
    intro β; ext a b; simp [N]
  have hθ_ne : ((θ : ℤ) : R) ≠ 0 := by
    rcases Int.units_eq_one_or θ with rfl | rfl <;> norm_num
  have hN_pos : 0 < (θ : R) * (εk : R) * N.det := by
    rw [det_succ_column_zero, Finset.mul_sum]
    have hrewrite : (∑ β : Fin (k + 1),
        ((θ : R) * (εk : R)) * ((-1 : R) ^ β.val * N β 0 *
            (N.submatrix β.succAbove Fin.succ).det)) =
        ∑ β : Fin (k + 1),
          ((θ : R) * (-1 : R) ^ β.val * (A *ᵥ x) (idx β)) *
            ((εk : R) * (B.submatrix (idx ∘ β.succAbove) Fin.succ).det) := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [N, of_apply, Fin.cons_zero, hsubN β]; ring
    rw [hrewrite]
    refine Finset.sum_pos' (fun β _ ↦ mul_nonneg (hnonneg β) (hcof_pos β).le)
      ⟨β₀, Finset.mem_univ β₀, ?_⟩
    have hf1 : 0 < (θ : R) * (-1 : R) ^ β₀.val * (A *ᵥ x) (idx β₀) :=
      lt_of_le_of_ne (hnonneg β₀)
        (mul_ne_zero (mul_ne_zero hθ_ne (pow_ne_zero _ (by norm_num))) hβ₀).symm
    exact mul_pos hf1 (hcof_pos β₀)
  rw [hN_eq] at hN_pos
  have hBdet_pos : 0 < (ε (k + 1) : R) * (B.submatrix idx id).det :=
    hB (Nat.succ_pos k) le_rfl hidx strictMono_id
  have hsq : ((ε (k + 1) : ℤ) : R) * ((ε (k + 1) : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (ε (k + 1)) with h1 | h1 <;> simp [h1]
  have hprod_eq : (θ : R) * (εk : R) * ((σ : R) * (B.submatrix idx id).det) =
      (((θ * εk * ε (k + 1) * σ : ℤˣ) : ℤ) : R) *
        ((ε (k + 1) : R) * (B.submatrix idx id).det) := by
    simp only [Units.val_mul, Int.cast_mul]
    calc (θ : R) * (εk : R) * ((σ : R) * (B.submatrix idx id).det)
        = ((θ : R) * (εk : R) * (σ : R)) *
            ((((ε (k + 1) : ℤ) : R) * ((ε (k + 1) : ℤ) : R)) * (B.submatrix idx id).det) := by
          rw [hsq, one_mul]; ring
      _ = ((θ : R) * (εk : R) * (ε (k + 1) : R) * (σ : R)) *
            ((ε (k + 1) : R) * (B.submatrix idx id).det) := by ring
  rw [hprod_eq] at hN_pos
  have hunit_pos : 0 < (((θ * εk * ε (k + 1) * σ : ℤˣ) : ℤ) : R) :=
    pos_of_mul_pos_left hN_pos hBdet_pos.le
  have hunit_one : θ * εk * ε (k + 1) * σ = 1 := by
    rcases Int.units_eq_one_or (θ * εk * ε (k + 1) * σ) with h1 | h1
    · exact h1
    · rw [h1] at hunit_pos; norm_num at hunit_pos
  have hθ_unit : θ = εk * ε (k + 1) * σ := by
    have hsq_u : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> decide
    calc θ = θ * (εk * εk) * (ε (k + 1) * ε (k + 1)) * (σ * σ) := by
          rw [hsq_u, hsq_u, hsq_u, mul_one, mul_one, mul_one]
      _ = (θ * εk * ε (k + 1) * σ) * (εk * ε (k + 1) * σ) := by ac_rfl
      _ = εk * ε (k + 1) * σ := by rw [hunit_one, one_mul]
  rw [hθ_unit, Units.val_mul, sign_mul, hσ]

/-- **Endpoint sign rule for strictly sign-regular matrices**: when `A` is strictly sign-regular
of order `r` (`1 ≤ r`), `A *ᵥ x ≠ 0`, `weakSignChanges x ≤ r - 1`, and
`weakSignChanges (A *ᵥ x) = weakSignChanges x` (with `k = weakSignChanges x`), the first nonzero
sign of `A *ᵥ x` equals `sign (ε_k ε_{k+1}) * firstNonzeroSign x` (with `ε_0 = 1`). -/
theorem IsStrictlySignRegularOfOrderWith.firstNonzeroSign_mulVec_eq_of_eq {m n r : ℕ}
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hy : A *ᵥ x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    firstNonzeroSign (A *ᵥ x) =
      SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * firstNonzeroSign x := by
  obtain ⟨idx, θ, hidx, hpos⟩ := (le_weakSignChanges_iff_exists_strictMono hy _).mp heq.symm.le
  rw [← sign_eq_firstNonzeroSign_of_weakSignChanges_eq heq hidx hpos]
  exact endpointSign_mulVec_eq_aux hr hA hy hvar hidx fun β ↦ (hpos β).le

/-- Terminal sign rule for strictly sign-regular matrices when `weakSignChanges (A *ᵥ x) =
weakSignChanges x`. -/
theorem IsStrictlySignRegularOfOrderWith.lastNonzeroSign_mulVec_eq_of_eq {m n r : ℕ}
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hy : A *ᵥ x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    lastNonzeroSign (A *ᵥ x) =
      SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * lastNonzeroSign x := by
  rw [lastNonzeroSign_eq_pow_mul_firstNonzeroSign, lastNonzeroSign_eq_pow_mul_firstNonzeroSign,
    heq, hA.firstNonzeroSign_mulVec_eq_of_eq hr hy hvar heq, mul_left_comm]

/-- **Strong endpoint sign rule for strictly sign-regular matrices**: when `A` is strictly
sign-regular of order `r` (`1 ≤ r`), `A *ᵥ x ≠ 0`, `weakSignChanges x ≤ r - 1`, and
`strongSignChanges (A *ᵥ x) = weakSignChanges x` (with `k = weakSignChanges x`), the first strong
sign of `A *ᵥ x` equals `sign (ε_k ε_{k+1}) * firstNonzeroSign x` (with `ε_0 = 1`). -/
theorem IsStrictlySignRegularOfOrderWith.firstStrongSign_mulVec_eq_of_eq {m n r : ℕ}
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hy : A *ᵥ x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) (heq : strongSignChanges (A *ᵥ x) = weakSignChanges x) :
    firstStrongSign (A *ᵥ x) =
      SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * firstNonzeroSign x := by
  obtain ⟨idx, θ, hidx, hnn⟩ := (le_strongSignChanges_iff_exists_strictMono hy _).mp heq.symm.le
  rw [← sign_eq_firstStrongSign_of_strongSignChanges_eq hy heq hidx hnn]
  exact endpointSign_mulVec_eq_aux hr hA hy hvar hidx hnn

/-- Strong terminal sign rule for strictly sign-regular matrices when
`strongSignChanges (A *ᵥ x) = weakSignChanges x`. -/
theorem IsStrictlySignRegularOfOrderWith.lastStrongSign_mulVec_eq_of_eq {m n r : ℕ}
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) {x : Fin n → R} (hy : A *ᵥ x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) (heq : strongSignChanges (A *ᵥ x) = weakSignChanges x) :
    lastStrongSign (A *ᵥ x) =
      SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * lastNonzeroSign x := by
  rw [lastStrongSign_eq_pow_mul_firstStrongSign, lastNonzeroSign_eq_pow_mul_firstNonzeroSign,
    heq, hA.firstStrongSign_mulVec_eq_of_eq hr hy hvar heq, mul_left_comm]

/-- Pattern-free nonvanishing for order-`r` strictly sign-regular matrices (`1 ≤ r ≤ m`). -/
theorem IsStrictlySignRegularOfOrder.mulVec_ne_zero {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hrm : r ≤ m)
    (hA : A.IsStrictlySignRegularOfOrder r) {x : Fin n → R} (hx : x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) : A *ᵥ x ≠ 0 :=
  let ⟨_, hε⟩ := hA; hε.mulVec_ne_zero hr hrm hx hvar

/-- Pattern-free strong variation-diminishing bound for order-`r` strictly sign-regular
matrices. -/
theorem IsStrictlySignRegularOfOrder.strongSignChanges_mulVec_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrder r) {x : Fin n → R} (hx : x ≠ 0)
    (hvar : weakSignChanges x ≤ r - 1) : strongSignChanges (A *ᵥ x) ≤ weakSignChanges x :=
  let ⟨_, hε⟩ := hA; hε.strongSignChanges_mulVec_le hr hx hvar

/-- Pattern-free weak variation-diminishing bound for order-`r` strictly sign-regular
matrices. -/
theorem IsStrictlySignRegularOfOrder.weakSignChanges_mulVec_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r)
    (hA : A.IsStrictlySignRegularOfOrder r) {x : Fin n → R}
    (hvar : weakSignChanges x ≤ r - 1) : weakSignChanges (A *ᵥ x) ≤ weakSignChanges x :=
  let ⟨_, hε⟩ := hA; hε.weakSignChanges_mulVec_le hr hvar

/-- Strong variation-diminishing bound for order-`r` totally positive matrices (`1 ≤ r`). -/
theorem IsTotallyPositiveOfOrder.strongSignChanges_mulVec_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hA : A.IsTotallyPositiveOfOrder r)
    {x : Fin n → R} (hx : x ≠ 0) (hvar : weakSignChanges x ≤ r - 1) :
    strongSignChanges (A *ᵥ x) ≤ weakSignChanges x :=
  ((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder r A).mpr
    hA).strongSignChanges_mulVec_le hr hx hvar

/-- Weak variation-diminishing bound for order-`r` totally positive matrices (`1 ≤ r`). -/
theorem IsTotallyPositiveOfOrder.weakSignChanges_mulVec_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hA : A.IsTotallyPositiveOfOrder r)
    {x : Fin n → R} (hvar : weakSignChanges x ≤ r - 1) :
    weakSignChanges (A *ᵥ x) ≤ weakSignChanges x :=
  ((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder r A).mpr
    hA).weakSignChanges_mulVec_le hr hvar

/-- Initial sign preservation for order-`r` totally positive matrices at equality of
weak sign variations. -/
theorem IsTotallyPositiveOfOrder.firstNonzeroSign_mulVec_eq_of_eq {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hA : A.IsTotallyPositiveOfOrder r)
    {x : Fin n → R} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    firstNonzeroSign (A *ᵥ x) = firstNonzeroSign x := by
  have h := ((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder r A).mpr
    hA).firstNonzeroSign_mulVec_eq_of_eq hr hy hvar heq
  simpa using h

/-- Terminal sign preservation for order-`r` totally positive matrices at equality of
weak sign variations. -/
theorem IsTotallyPositiveOfOrder.lastNonzeroSign_mulVec_eq_of_eq {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hA : A.IsTotallyPositiveOfOrder r)
    {x : Fin n → R} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    lastNonzeroSign (A *ᵥ x) = lastNonzeroSign x := by
  have h := ((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder r A).mpr
    hA).lastNonzeroSign_mulVec_eq_of_eq hr hy hvar heq
  simpa using h

/-- Initial strong sign preservation for order-`r` totally positive matrices at equality
`strongSignChanges (A *ᵥ x) = weakSignChanges x`. -/
theorem IsTotallyPositiveOfOrder.firstStrongSign_mulVec_eq_of_eq {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hA : A.IsTotallyPositiveOfOrder r)
    {x : Fin n → R} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : strongSignChanges (A *ᵥ x) = weakSignChanges x) :
    firstStrongSign (A *ᵥ x) = firstNonzeroSign x := by
  have h := ((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder r A).mpr
    hA).firstStrongSign_mulVec_eq_of_eq hr hy hvar heq
  simpa using h

/-- Terminal strong sign preservation for order-`r` totally positive matrices at equality
`strongSignChanges (A *ᵥ x) = weakSignChanges x`. -/
theorem IsTotallyPositiveOfOrder.lastStrongSign_mulVec_eq_of_eq {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (hA : A.IsTotallyPositiveOfOrder r)
    {x : Fin n → R} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : strongSignChanges (A *ᵥ x) = weakSignChanges x) :
    lastStrongSign (A *ᵥ x) = lastNonzeroSign x := by
  have h := ((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder r A).mpr
    hA).lastStrongSign_mulVec_eq_of_eq hr hy hvar heq
  simpa using h

end StrictlySignRegular

/-! ### 3. Weak sign-regular variation diminution over `ℝ` -/

section WeakSignRegularReal

private lemma tendsto_mulVec_of_tendsto {m n : ℕ}
    {BSeq : ℕ → Matrix (Fin m) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (htend : Filter.Tendsto BSeq Filter.atTop (nhds A)) (x : Fin n → ℝ) :
    Filter.Tendsto (fun j ↦ BSeq j *ᵥ x) Filter.atTop (nhds (A *ᵥ x)) := by
  let X : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun k _ ↦ x k
  have hmul : Filter.Tendsto (fun j ↦ BSeq j * X) Filter.atTop (nhds (A * X)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto A).comp htend
  rw [tendsto_pi_nhds]
  intro i
  have heq : (fun j ↦ (BSeq j *ᵥ x) i) = (fun j ↦ (BSeq j * X) i (0 : Fin 1)) := by
    ext j; simp [mulVec, dotProduct, X, Matrix.mul_apply]
  rw [heq]
  exact (continuous_apply_apply i (0 : Fin 1)).continuousAt.tendsto.comp hmul

private lemma firstStrongSign_eq_firstNonzeroSign_of_eq {m : ℕ} {z : Fin m → ℝ}
    (hz : z ≠ 0) (heq : strongSignChanges z = weakSignChanges z) :
    firstStrongSign z = firstNonzeroSign z := by
  obtain ⟨idx, θ, hidx, hpos⟩ :=
    (le_weakSignChanges_iff_exists_strictMono hz (weakSignChanges z)).mp le_rfl
  exact (sign_eq_firstStrongSign_of_strongSignChanges_eq hz heq hidx
    fun j ↦ (hpos j).le).symm.trans (sign_eq_firstNonzeroSign_of_weakSignChanges_eq rfl hidx hpos)

/-- **Karlin's variation-diminishing theorem (weak sign-regular case over `ℝ`)**: if
`A : Matrix (Fin m) (Fin n) ℝ` is sign-regular of order `r` (`1 ≤ r`) with pattern `ε` and
`weakSignChanges x ≤ r - 1`, then `weakSignChanges (A *ᵥ x) ≤ weakSignChanges x`. -/
theorem IsSignRegularOfOrderWith.weakSignChanges_mulVec_le {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 1 ≤ r) (hA : A.IsSignRegularOfOrderWith r ε)
    {x : Fin n → ℝ} (hvar : weakSignChanges x ≤ r - 1) :
    weakSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
  obtain ⟨BSeq, hBSeq, htend⟩ := exists_tendsto_isStrictlySignRegularOfOrderWith hA
  have htend_y := tendsto_mulVec_of_tendsto htend x
  have hliminf := weakSignChanges_le_liminf htend_y
  have hle : Filter.liminf (fun j ↦ weakSignChanges (BSeq j *ᵥ x)) Filter.atTop ≤
      weakSignChanges x := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨j, hj⟩ := hb.exists
    exact hj.trans ((hBSeq j).weakSignChanges_mulVec_le hr hvar)
  exact hliminf.trans hle

/-- Pattern-free variation-diminishing theorem for real order-`r` sign-regular matrices. -/
theorem IsSignRegularOfOrder.weakSignChanges_mulVec_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 1 ≤ r) (hA : A.IsSignRegularOfOrder r)
    {x : Fin n → ℝ} (hvar : weakSignChanges x ≤ r - 1) :
    weakSignChanges (A *ᵥ x) ≤ weakSignChanges x :=
  let ⟨_, hε⟩ := hA; hε.weakSignChanges_mulVec_le hr hvar

/-- **Endpoint sign rule for real sign-regular matrices**: when `A : Matrix (Fin m) (Fin n) ℝ` is
sign-regular of order `r` (`1 ≤ r`) with pattern `ε`, `A *ᵥ x ≠ 0`, `weakSignChanges x ≤ r - 1`,
and `weakSignChanges (A *ᵥ x) = weakSignChanges x` (with `k = weakSignChanges x`), the first
nonzero sign of `A *ᵥ x` equals `sign (ε_k ε_{k+1}) * firstNonzeroSign x` (with `ε_0 = 1`). -/
theorem IsSignRegularOfOrderWith.firstNonzeroSign_mulVec_eq_of_eq {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 1 ≤ r) (hA : A.IsSignRegularOfOrderWith r ε)
    {x : Fin n → ℝ} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    firstNonzeroSign (A *ᵥ x) =
      SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * firstNonzeroSign x := by
  have hx : x ≠ 0 := fun h0 ↦ hy (by subst h0; exact mulVec_zero A)
  obtain ⟨BSeq, hBSeq, htend⟩ := exists_tendsto_isStrictlySignRegularOfOrderWith hA
  have htend_y := tendsto_mulVec_of_tendsto htend x
  have hev := (eventually_weakSignChanges_le_and_strongSignChanges_ge htend_y).and
    (eventually_firstStrongSign_eq_firstNonzeroSign htend_y hy)
  obtain ⟨j, ⟨hlow, _⟩, hyj_ne, hstrong_first⟩ := hev.exists
  have hhigh : strongSignChanges (BSeq j *ᵥ x) ≤ weakSignChanges x :=
    (hBSeq j).strongSignChanges_mulVec_le hr hx hvar
  have hmid : weakSignChanges (BSeq j *ᵥ x) ≤ strongSignChanges (BSeq j *ᵥ x) :=
    weakSignChanges_le_strongSignChanges (BSeq j *ᵥ x)
  have hweak_eq : weakSignChanges (BSeq j *ᵥ x) = weakSignChanges x := by omega
  have hstrong_eq_weak : strongSignChanges (BSeq j *ᵥ x) = weakSignChanges (BSeq j *ᵥ x) := by
    omega
  have hstrong_eq_y : strongSignChanges (BSeq j *ᵥ x) = weakSignChanges (A *ᵥ x) := by omega
  have hfirst_y : firstNonzeroSign (A *ᵥ x) = firstNonzeroSign (BSeq j *ᵥ x) := by
    rw [← (hstrong_first hstrong_eq_y).1,
      firstStrongSign_eq_firstNonzeroSign_of_eq hyj_ne hstrong_eq_weak]
  rw [hfirst_y, (hBSeq j).firstNonzeroSign_mulVec_eq_of_eq hr hyj_ne hvar hweak_eq]

/-- Terminal sign rule for real order-`r` sign-regular matrices at equality of weak sign
variations. -/
theorem IsSignRegularOfOrderWith.lastNonzeroSign_mulVec_eq_of_eq {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 1 ≤ r) (hA : A.IsSignRegularOfOrderWith r ε)
    {x : Fin n → ℝ} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    lastNonzeroSign (A *ᵥ x) =
      SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * lastNonzeroSign x := by
  rw [lastNonzeroSign_eq_pow_mul_firstNonzeroSign, lastNonzeroSign_eq_pow_mul_firstNonzeroSign,
    heq, hA.firstNonzeroSign_mulVec_eq_of_eq hr hy hvar heq, mul_left_comm]

end WeakSignRegularReal

/-! ### 4. Totally nonnegative corollaries and monotonicity preservation -/

section TotallyNonnegCorollaries

private lemma monotone_weakSignChanges_le_one {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    weakSignChanges y ≤ 1 := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · by_contra hgt
    have h2 : 2 ≤ weakSignChanges y := Nat.lt_of_not_ge hgt
    obtain ⟨idx, θ, hidx, hpos⟩ := (le_weakSignChanges_iff_exists_strictMono hy0 2).mp h2
    have h0 := hpos 0; have h1 := hpos 1; have h2' := hpos 2
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg, Fin.val_two,
      even_two, Even.neg_pow, one_pow] at h0 h1 h2'
    have hle01 : y (idx 0) ≤ y (idx 1) := hy (hidx.monotone (by decide : (0 : Fin 3) ≤ 1))
    have hle12 : y (idx 1) ≤ y (idx 2) := hy (hidx.monotone (by decide : (1 : Fin 3) ≤ 2))
    rcases Int.units_eq_one_or θ with rfl | rfl <;> norm_num at h0 h1 h2' <;> linarith

private lemma monotone_firstNonzeroSign_of_weakSignChanges_eq_one {n : ℕ} {y : Fin n → ℝ}
    (hy : Monotone y) (hvar : weakSignChanges y = 1) : firstNonzeroSign y = -1 := by
  have hy0 : y ≠ 0 := fun h0 ↦ by subst h0; simp at hvar
  obtain ⟨idx, θ, hidx, hpos⟩ := (le_weakSignChanges_iff_exists_strictMono hy0 1).mp hvar.ge
  have hθ := sign_eq_firstNonzeroSign_of_weakSignChanges_eq hvar hidx hpos
  have h0 := hpos 0; have h1 := hpos 1
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg] at h0 h1
  have hle : y (idx 0) ≤ y (idx 1) := hy (hidx.monotone (by decide : (0 : Fin 2) ≤ 1))
  rcases Int.units_eq_one_or θ with rfl | rfl
  · norm_num at h0 h1; linarith
  · rw [← hθ]; rfl

private lemma nonneg_of_gt_of_weakSignChanges_eq_one_first_neg {m : ℕ} {z : Fin m → ℝ}
    (hvar : weakSignChanges z = 1) (hfirst : firstNonzeroSign z = -1)
    {i₁ i₂ : Fin m} (hi : i₁ < i₂) (hz₁ : 0 < z i₁) : 0 ≤ z i₂ := by
  by_contra hz₂_not
  have hz₂ : z i₂ < 0 := lt_of_not_ge hz₂_not
  have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; simp at hz₁
  obtain ⟨idx, θ, hidx, hpos⟩ := (le_weakSignChanges_iff_exists_strictMono hz0 1).mp hvar.ge
  have hθ := sign_eq_firstNonzeroSign_of_weakSignChanges_eq hvar hidx hpos
  rw [hfirst] at hθ
  have hθ_neg : θ = -1 := by
    rcases Int.units_eq_one_or θ with rfl | rfl
    · norm_num at hθ
    · rfl
  subst hθ_neg
  have h0 := hpos 0; have h1 := hpos 1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Fin.val_zero, pow_zero,
    mul_one, neg_mul, one_mul, Left.neg_pos_iff, Fin.val_one, pow_one, mul_neg, neg_neg] at h0 h1
  have h01 : idx 0 < idx 1 := hidx (by decide : (0 : Fin 2) < 1)
  have hne : idx 0 ≠ i₁ := fun heq ↦ by rw [heq] at h0; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let f : Fin 3 → Fin m := ![idx 0, i₁, i₂]
    have hf : StrictMono f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [f, hlt.trans hi]
    have h2 : 2 ≤ weakSignChanges z :=
      (le_weakSignChanges_iff_exists_strictMono hz0 2).mpr ⟨f, -1, hf, fun j ↦ by
        fin_cases j <;> simp [f, h0, hz₁, hz₂]⟩
    omega
  · let f : Fin 3 → Fin m := ![i₁, idx 0, idx 1]
    have hf : StrictMono f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [f, hgt.trans h01]
    have h2 : 2 ≤ weakSignChanges z :=
      (le_weakSignChanges_iff_exists_strictMono hz0 2).mpr ⟨f, 1, hf, fun j ↦ by
        fin_cases j <;> simp [f, hz₁, h0, h1]⟩
    omega

/-- **Variation-diminishing property for order-`r` totally nonnegative matrices**: if
`A : Matrix (Fin m) (Fin n) ℝ` is totally nonnegative of order `r` (`1 ≤ r`) and
`weakSignChanges x ≤ r - 1`, then `weakSignChanges (A *ᵥ x) ≤ weakSignChanges x`. -/
theorem IsTotallyNonnegOfOrder.weakSignChanges_mulVec_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 1 ≤ r) (hA : A.IsTotallyNonnegOfOrder r)
    {x : Fin n → ℝ} (hvar : weakSignChanges x ≤ r - 1) :
    weakSignChanges (A *ᵥ x) ≤ weakSignChanges x :=
  ((isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder r A).mpr
    hA).weakSignChanges_mulVec_le hr hvar

/-- Initial sign preservation for real order-`r` totally nonnegative matrices at equality of
weak sign variations. -/
theorem IsTotallyNonnegOfOrder.firstNonzeroSign_mulVec_eq_of_eq {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 1 ≤ r) (hA : A.IsTotallyNonnegOfOrder r)
    {x : Fin n → ℝ} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    firstNonzeroSign (A *ᵥ x) = firstNonzeroSign x := by
  have h := ((isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder r A).mpr
    hA).firstNonzeroSign_mulVec_eq_of_eq hr hy hvar heq
  simpa using h

/-- Terminal sign preservation for real order-`r` totally nonnegative matrices at equality of
weak sign variations. -/
theorem IsTotallyNonnegOfOrder.lastNonzeroSign_mulVec_eq_of_eq {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 1 ≤ r) (hA : A.IsTotallyNonnegOfOrder r)
    {x : Fin n → ℝ} (hy : A *ᵥ x ≠ 0) (hvar : weakSignChanges x ≤ r - 1)
    (heq : weakSignChanges (A *ᵥ x) = weakSignChanges x) :
    lastNonzeroSign (A *ᵥ x) = lastNonzeroSign x := by
  have h := ((isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder r A).mpr
    hA).lastNonzeroSign_mulVec_eq_of_eq hr hy hvar heq
  simpa using h

/-- **Monotonicity preservation for constant-row-sum `TN_r` (`r ≥ 2`) matrices**: if
`A : Matrix (Fin m) (Fin n) ℝ` is totally nonnegative of order `r` (`2 ≤ r`) with constant row
sum `c`, then `A *ᵥ x` is monotone whenever `x` is monotone. -/
theorem IsTotallyNonnegOfOrder.monotone_mulVec {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 2 ≤ r) (hA : A.IsTotallyNonnegOfOrder r)
    {c : ℝ} (hrow : ∀ i : Fin m, ∑ j : Fin n, A i j = c)
    {x : Fin n → ℝ} (hx : Monotone x) : Monotone (A *ᵥ x) := by
  intro i₁ i₂ hi
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact le_rfl
  · by_contra hnot
    have hgt : (A *ᵥ x) i₂ < (A *ᵥ x) i₁ := lt_of_not_ge hnot
    have hentry : ∀ i j, 0 ≤ A i j := fun i j ↦ by
      simpa [det_fin_one] using hA (k := 1) (by omega)
        (fun a b hab ↦ absurd hab (by omega)) (fun a b hab ↦ absurd hab (by omega))
        (rows := fun _ ↦ i) (cols := fun _ ↦ j)
    have hc_nn : 0 ≤ c := by
      rw [← hrow i₁]
      exact Finset.sum_nonneg fun j _ ↦ hentry i₁ j
    rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
    · have hA0 : A = 0 := by
        ext i j
        have hsum0 : ∑ k : Fin n, A i k = 0 := hrow i
        exact le_antisymm
          ((Finset.single_le_sum (fun k _ ↦ hentry i k) (Finset.mem_univ j)).trans_eq hsum0)
          (hentry i j)
      rw [hA0, zero_mulVec] at hgt
      exact lt_irrefl 0 hgt
    · let α : ℝ := ((A *ᵥ x) i₁ + (A *ᵥ x) i₂) / 2
      let y : Fin n → ℝ := fun j ↦ x j - α / c
      have hy_mono : Monotone y := fun a b hab ↦ sub_le_sub_right (hx hab) (α / c)
      have hAy : ∀ i : Fin m, (A *ᵥ y) i = (A *ᵥ x) i - α := by
        intro i
        simp only [y, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hrow i, mul_div_cancel₀ _ hc_pos.ne']
      have hAy1 : 0 < (A *ᵥ y) i₁ := by rw [hAy]; dsimp only [α]; linarith
      have hAy2 : (A *ᵥ y) i₂ < 0 := by rw [hAy]; dsimp only [α]; linarith
      have hAy_ne : A *ᵥ y ≠ 0 := fun h0 ↦ by rw [h0] at hAy1; exact lt_irrefl 0 hAy1
      let f : Fin 2 → Fin m := ![i₁, i₂]
      have hf : StrictMono f := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [f]
      have hAy_ge : 1 ≤ weakSignChanges (A *ᵥ y) :=
        (le_weakSignChanges_iff_exists_strictMono hAy_ne 1).mpr ⟨f, 1, hf, fun j ↦ by
          fin_cases j <;> simp [f, hAy1, hAy2]⟩
      have hy_le : weakSignChanges y ≤ 1 := monotone_weakSignChanges_le_one hy_mono
      have hAy_le : weakSignChanges (A *ᵥ y) ≤ weakSignChanges y :=
        hA.weakSignChanges_mulVec_le (by omega) (by omega)
      have hAy_eq1 : weakSignChanges (A *ᵥ y) = 1 := by omega
      have hy_eq1 : weakSignChanges y = 1 := by omega
      have hfirst_y : firstNonzeroSign y = -1 :=
        monotone_firstNonzeroSign_of_weakSignChanges_eq_one hy_mono hy_eq1
      have hfirst_Ay : firstNonzeroSign (A *ᵥ y) = -1 := by
        rw [hA.firstNonzeroSign_mulVec_eq_of_eq (by omega) hAy_ne (by omega) (by omega), hfirst_y]
      have hAy2_nn := nonneg_of_gt_of_weakSignChanges_eq_one_first_neg hAy_eq1 hfirst_Ay hlt hAy1
      linarith

/-- **Antitonicity preservation for constant-row-sum `TN_r` (`r ≥ 2`) matrices**: if
`A : Matrix (Fin m) (Fin n) ℝ` is totally nonnegative of order `r` (`2 ≤ r`) with constant row
sum `c`, then `A *ᵥ x` is antitone whenever `x` is antitone. -/
theorem IsTotallyNonnegOfOrder.antitone_mulVec {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : 2 ≤ r) (hA : A.IsTotallyNonnegOfOrder r)
    {c : ℝ} (hrow : ∀ i : Fin m, ∑ j : Fin n, A i j = c)
    {x : Fin n → ℝ} (hx : Antitone x) : Antitone (A *ᵥ x) := by
  have hmono : Monotone (A *ᵥ (-x)) := hA.monotone_mulVec hr hrow hx.neg
  intro a b hab
  have h := hmono hab
  simp only [mulVec_neg, Pi.neg_apply, neg_le_neg_iff] at h
  exact h

end TotallyNonnegCorollaries

/-! ### 5. Concrete non-vacuous benchmark witnesses on `Fin 3` and `Fin 4` -/

section BenchmarkWitnesses

private lemma strictMono_finThree_pair_vd (f : Fin 2 → Fin 3) (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  have h0 : (f 0).val < 3 := (f 0).isLt
  have h1 : (f 1).val < 3 := (f 1).isLt
  omega

private lemma strictMono_finThree_eq_id_vd (f : Fin 3 → Fin 3) (hf : StrictMono f) : f = id := by
  have h01 : (f 0).val < (f 1).val := hf (by decide)
  have h12 : (f 1).val < (f 2).val := hf (by decide)
  have h2 : (f 2).val < 3 := (f 2).isLt
  ext i; fin_cases i <;> simp <;> omega

private lemma strictMono_finFour_pair_vd (f : Fin 2 → Fin 4) (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 0 ∧ f 1 = 3) ∨
    (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 3) ∨ (f 0 = 2 ∧ f 1 = 3) := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  have h0 : (f 0).val < 4 := (f 0).isLt
  have h1 : (f 1).val < 4 := (f 1).isLt
  omega

-- Concrete `Fin 3` benchmark witness: an alternating strictly sign-regular matrix `A`
-- (`ε_k = (-1)^{k-1}`) diminishes strong sign variations and reverses the initial nonzero sign
-- on `x = ![1, -1, 0]` (`weakSignChanges x = 1`, `ε_1 ε_2 = -1`) while preserving it on
-- `y = ![1, 0, 1]` (`weakSignChanges y = 0`).
example :
    let ε : ℕ → ℤˣ := fun k ↦ (-1) ^ (k - 1)
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 10
      | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 3
      | 2, 0 => 10 | 2, 1 => 3 | _, _ => 1
    let x : Fin 3 → ℝ := ![1, -1, 0]
    let y : Fin 3 → ℝ := ![1, 0, 1]
    A.IsStrictlySignRegularOfOrderWith 3 ε ∧
      A *ᵥ x = ![-2, 2, 7] ∧
      weakSignChanges x = 1 ∧ strongSignChanges (A *ᵥ x) = 1 ∧
      firstNonzeroSign x = 1 ∧ firstNonzeroSign (A *ᵥ x) = -1 ∧
      A *ᵥ y = ![11, 6, 11] ∧
      weakSignChanges y = 0 ∧ strongSignChanges (A *ᵥ y) = 0 ∧
      firstNonzeroSign y = 1 ∧ firstNonzeroSign (A *ᵥ y) = 1 := by
  intro ε A x y
  have hSSR : A.IsStrictlySignRegularOfOrderWith 3 ε := by
    intro k hk1 hk3 rows cols hrows hcols
    interval_cases k
    · rw [det_fin_one]
      have hi : (rows 0).val < 3 := (rows 0).isLt
      have hj : (cols 0).val < 3 := (cols 0).isLt
      interval_cases hri : (rows 0).val <;> interval_cases hcj : (cols 0).val <;>
        norm_num [ε, A, hri, hcj]
    · rw [det_fin_two]
      rcases strictMono_finThree_pair_vd rows hrows with ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
        rcases strictMono_finThree_pair_vd cols hcols with ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        norm_num [ε, A, r0, r1, c0, c1]
    · rw [strictMono_finThree_eq_id_vd rows hrows, strictMono_finThree_eq_id_vd cols hcols,
        submatrix_id_id, det_fin_three]
      norm_num [ε, A]
  have hAx : A *ᵥ x = ![-2, 2, 7] := by
    ext i; fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hAy : A *ᵥ y = ![11, 6, 11] := by
    ext i; fin_cases i <;> simp [A, y, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hwx : weakSignChanges x = 1 := by
    rw [weakSignChanges_def, show List.ofFn x = [(1 : ℝ), -1, 0] by simp [x, List.ofFn_succ],
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_zero_cons, List.signVariations_singleton]
    simp [sign_pos (show (0 : ℝ) < 1 by norm_num), sign_neg (show (-1 : ℝ) < 0 by norm_num)]
  have hsAx : strongSignChanges (A *ᵥ x) = 1 := by
    rw [hAx, strongSignChanges_eq_weakSignChanges_of_forall_ne_zero
        (fun i ↦ by fin_cases i <;> norm_num),
      weakSignChanges_def,
      show List.ofFn (![-2, 2, 7] : Fin 3 → ℝ) = [(-2 : ℝ), 2, 7] by simp [List.ofFn_succ],
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]
    simp [sign_neg (show (-2 : ℝ) < 0 by norm_num), sign_pos (show (0 : ℝ) < 2 by norm_num),
      sign_pos (show (0 : ℝ) < 7 by norm_num)]
  have hfx : firstNonzeroSign x = 1 := by
    rw [firstNonzeroSign_def, show List.ofFn x = [(1 : ℝ), -1, 0] by simp [x, List.ofFn_succ],
      List.firstSign_cons_of_ne_zero _ (by norm_num)]
    exact sign_pos (by norm_num)
  have hfAx : firstNonzeroSign (A *ᵥ x) = -1 := by
    rw [hAx, firstNonzeroSign_def,
      show List.ofFn (![-2, 2, 7] : Fin 3 → ℝ) = [(-2 : ℝ), 2, 7] by simp [List.ofFn_succ],
      List.firstSign_cons_of_ne_zero _ (by norm_num)]
    exact sign_neg (by norm_num)
  have hwy : weakSignChanges y = 0 := by
    rw [weakSignChanges_def, show List.ofFn y = [(1 : ℝ), 0, 1] by simp [y, List.ofFn_succ],
      List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]
    simp
  have hsAy : strongSignChanges (A *ᵥ y) = 0 := by
    rw [hAy, strongSignChanges_eq_weakSignChanges_of_forall_ne_zero
        (fun i ↦ by fin_cases i <;> norm_num),
      weakSignChanges_def,
      show List.ofFn (![11, 6, 11] : Fin 3 → ℝ) = [(11 : ℝ), 6, 11] by simp [List.ofFn_succ],
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]
    simp [sign_pos (show (0 : ℝ) < 11 by norm_num), sign_pos (show (0 : ℝ) < 6 by norm_num)]
  have hfy : firstNonzeroSign y = 1 := by
    rw [firstNonzeroSign_def, show List.ofFn y = [(1 : ℝ), 0, 1] by simp [y, List.ofFn_succ],
      List.firstSign_cons_of_ne_zero _ (by norm_num)]
    exact sign_pos (by norm_num)
  have hfAy : firstNonzeroSign (A *ᵥ y) = 1 := by
    rw [hAy, firstNonzeroSign_def,
      show List.ofFn (![11, 6, 11] : Fin 3 → ℝ) = [(11 : ℝ), 6, 11] by simp [List.ofFn_succ],
      List.firstSign_cons_of_ne_zero _ (by norm_num)]
    exact sign_pos (by norm_num)
  exact ⟨hSSR, hAx, hwx, hsAx, hfx, hfAx, hAy, hwy, hsAy, hfy, hfAy⟩

-- Concrete `Fin 4` benchmark witness: a tridiagonal row-stochastic `TN_2` matrix maps the
-- monotone vector `x = ![-3, -1, 0, 5]` to the strictly increasing vector
-- `A *ᵥ x = ![-5 / 2, -5 / 4, 1, 15 / 4]` while preserving `weakSignChanges = 1` and
-- `firstNonzeroSign = -1`.
example :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 3 / 4 | 0, 1 => 1 / 4
      | 1, 0 => 1 / 4 | 1, 1 => 1 / 2 | 1, 2 => 1 / 4
      | 2, 1 => 1 / 4 | 2, 2 => 1 / 2 | 2, 3 => 1 / 4
      | 3, 2 => 1 / 4 | 3, 3 => 3 / 4
      | _, _ => 0
    let x : Fin 4 → ℝ := ![-3, -1, 0, 5]
    A.IsTotallyNonnegOfOrder 2 ∧
      (∀ i : Fin 4, ∑ j : Fin 4, A i j = 1) ∧
      Monotone x ∧
      A *ᵥ x = ![-5 / 2, -5 / 4, 1, 15 / 4] ∧
      Monotone (A *ᵥ x) ∧
      weakSignChanges x = 1 ∧
      weakSignChanges (A *ᵥ x) = 1 ∧
      firstNonzeroSign x = -1 ∧
      firstNonzeroSign (A *ᵥ x) = -1 := by
  intro A x
  have hTN2 : A.IsTotallyNonnegOfOrder 2 := by
    intro k hk2 rows cols hrows hcols
    interval_cases k
    · simp [det_isEmpty]
    · rw [det_fin_one]
      have hi : (rows 0).val < 4 := (rows 0).isLt
      have hj : (cols 0).val < 4 := (cols 0).isLt
      interval_cases hri : (rows 0).val <;> interval_cases hcj : (cols 0).val <;>
        norm_num [A, hri, hcj]
    · rw [det_fin_two]
      rcases strictMono_finFour_pair_vd rows hrows with
        ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
        rcases strictMono_finFour_pair_vd cols hcols with
          ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        norm_num [A, r0, r1, c0, c1]
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, A i j = 1 := by
    intro i; fin_cases i <;> simp [A, Fin.sum_univ_four] <;> norm_num
  have hx_mono : Monotone x := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [x] <;> norm_num
  have hAx : A *ᵥ x = ![-5 / 2, -5 / 4, 1, 15 / 4] := by
    ext i; fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hAx_mono : Monotone (A *ᵥ x) := hTN2.monotone_mulVec le_rfl hrow hx_mono
  have hwx : weakSignChanges x = 1 := by
    rw [weakSignChanges_def,
      show List.ofFn x = [(-3 : ℝ), -1, 0, 5] by simp [x, List.ofFn_succ],
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]
    simp [sign_neg (show (-3 : ℝ) < 0 by norm_num), sign_neg (show (-1 : ℝ) < 0 by norm_num),
      sign_pos (show (0 : ℝ) < 5 by norm_num)]
  have hwAx : weakSignChanges (A *ᵥ x) = 1 := by
    rw [hAx, weakSignChanges_def,
      show List.ofFn (![-5 / 2, -5 / 4, 1, 15 / 4] : Fin 4 → ℝ) =
        [(-5 / 2 : ℝ), -5 / 4, 1, 15 / 4] by simp [List.ofFn_succ],
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]
    simp [sign_neg (show (-5 / 2 : ℝ) < 0 by norm_num),
      sign_neg (show (-5 / 4 : ℝ) < 0 by norm_num),
      sign_pos (show (0 : ℝ) < 1 by norm_num),
      sign_pos (show (0 : ℝ) < 15 / 4 by norm_num)]
  have hfx : firstNonzeroSign x = -1 := by
    rw [firstNonzeroSign_def,
      show List.ofFn x = [(-3 : ℝ), -1, 0, 5] by simp [x, List.ofFn_succ],
      List.firstSign_cons_of_ne_zero _ (by norm_num)]
    exact sign_neg (by norm_num)
  have hfAx : firstNonzeroSign (A *ᵥ x) = -1 := by
    rw [hAx, firstNonzeroSign_def,
      show List.ofFn (![-5 / 2, -5 / 4, 1, 15 / 4] : Fin 4 → ℝ) =
        [(-5 / 2 : ℝ), -5 / 4, 1, 15 / 4] by simp [List.ofFn_succ],
      List.firstSign_cons_of_ne_zero _ (by norm_num)]
    exact sign_neg (by norm_num)
  exact ⟨hTN2, hrow, hx_mono, hAx, hAx_mono, hwx, hwAx, hfx, hfAx⟩

end BenchmarkWitnesses

end Matrix
