module

public import PaperLib.LinearAlgebra.Matrix.CompletelyPositive

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diananda's Decomposition Theorem in Low Dimensions (`n ≤ 4`)

This module proves the low-dimensional sufficiency half of Diananda's theorem (1962): every
doubly nonnegative real square matrix of order at most `4` is completely positive.

## Main declarations

- `Matrix.isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_zero`,
  `Matrix.isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_one`,
  `Matrix.isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_two`,
  `Matrix.isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three`,
  `Matrix.isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_four`.
- `Matrix.isCompletelyPositiveMatrix_iff_isDoublyNonnegative_of_card_le_four`.

## Source correspondence

- P. H. Diananda, *On non-negative forms in real variables some or all of which are
  non-negative*, Proc. Cambridge Philos. Soc. **58** (1962), 17–25.
- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003,
  Theorem 2.4.

## References

* Yan-Qin Bai, Chuan-Hao Guo, *Doubly nonnegative relaxation method for solving multiple
  objective quadratic programming problems*, arXiv:1211.4670 (2012) (source licensed under CC BY
  3.0).
-/

@[expose] public section

namespace Matrix

section Diananda

private lemma isSymm_entry {ι : Type*} {A : Matrix ι ι ℝ} (h : A.IsSymm) (i j : ι) :
    A i j = A j i := by
  have := congrFun (congrFun h j) i
  simpa using this

private lemma zero_row_of_posSemidef_diag_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {i : Fin n} (hi : A i i = 0) (j : Fin n) : A i j = 0 := by
  by_contra hij
  have hquad : ∀ t : ℝ, 0 ≤ (Pi.single i t + Pi.single j (1 : ℝ)) ⬝ᵥ
      (A *ᵥ (Pi.single i t + Pi.single j 1)) :=
    fun t ↦ hA.dotProduct_mulVec_nonneg _
  have hexp : ∀ t : ℝ, (Pi.single i t + Pi.single j (1 : ℝ)) ⬝ᵥ
      (A *ᵥ (Pi.single i t + Pi.single j 1)) = 2 * t * A i j + A j j := by
    intro t
    have hsym : A j i = A i j := isSymm_entry hA.1.isSymm j i
    simp only [dotProduct, mulVec, Pi.add_apply, Pi.single_apply, add_mul, mul_add,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hi, hsym]
    ring
  have hneg := hquad (-(A j j + 1) / (2 * A i j))
  rw [hexp] at hneg
  have h2 : 2 * A i j ≠ 0 := mul_ne_zero two_ne_zero hij
  have hcancel : 2 * (-(A j j + 1) / (2 * A i j)) * A i j = -(A j j + 1) := by
    calc 2 * (-(A j j + 1) / (2 * A i j)) * A i j
        = (-(A j j + 1) / (2 * A i j)) * (2 * A i j) := by ring
      _ = -(A j j + 1) := div_mul_cancel₀ _ h2
  linarith

private lemma schur_complement_rankOne_posSemidef {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosSemidef) (h0 : 0 < A 0 0) :
    (A - vecMulVec (fun i ↦ A i 0 / Real.sqrt (A 0 0))
      (fun i ↦ A i 0 / Real.sqrt (A 0 0))).PosSemidef := by
  set u : Fin (n + 1) → ℝ := fun i ↦ A i 0 / Real.sqrt (A 0 0)
  have hsym : (A - vecMulVec u u).IsSymm := by
    refine hA.1.isSymm.sub ?_
    ext i j; simp [vecMulVec_apply, mul_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  simp only [star_trivial]
  set s : ℝ := Real.sqrt (A 0 0)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h0
  have hs_sq : s * s = A 0 0 := Real.mul_self_sqrt h0.le
  set t : ℝ := -(x ⬝ᵥ u) / s
  let y : Fin (n + 1) → ℝ := x + Pi.single 0 t
  have hy : 0 ≤ y ⬝ᵥ (A *ᵥ y) := hA.dotProduct_mulVec_nonneg y
  have hcol : (A *ᵥ Pi.single 0 1) = s • u := by
    ext i
    simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, Pi.smul_apply, smul_eq_mul,
      u, s]
    exact (mul_div_cancel₀ _ hs_pos.ne').symm
  have hrow : (Pi.single 0 (1 : ℝ)) ⬝ᵥ (A *ᵥ x) = s * (x ⬝ᵥ u) := by
    have h1 : (Pi.single 0 (1 : ℝ)) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ *ᵥ Pi.single 0 1) := by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
    rw [h1, hA.1.isSymm.eq, hcol, dotProduct_smul, smul_eq_mul]
  have hsingle_t : Pi.single (0 : Fin (n + 1)) t = t • Pi.single 0 1 := by
    ext i; by_cases hi : i = 0 <;> simp [Pi.smul_apply, hi]
  have hcol_t : A *ᵥ Pi.single 0 t = (t * s) • u := by
    rw [hsingle_t, mulVec_smul, hcol, smul_smul]
  have hrow_t : (Pi.single 0 t) ⬝ᵥ (A *ᵥ x) = t * (s * (x ⬝ᵥ u)) := by
    rw [hsingle_t, smul_dotProduct, smul_eq_mul, hrow]
  have hrank1 : (vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) • u := by
    ext i
    simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcalc : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((A - vecMulVec u u) *ᵥ x) := by
    have hy_exp : y ⬝ᵥ (A *ᵥ y) =
        x ⬝ᵥ (A *ᵥ x) + (Pi.single 0 t) ⬝ᵥ (A *ᵥ x) +
        x ⬝ᵥ (A *ᵥ Pi.single 0 t) + (Pi.single 0 t) ⬝ᵥ (A *ᵥ Pi.single 0 t) := by
      simp only [y, dotProduct_add, add_dotProduct, mulVec_add]
      ring
    have hu0 : s * u 0 = A 0 0 := by
      dsimp only [u, s]
      exact mul_div_cancel₀ _ hs_pos.ne'
    rw [hy_exp, hrow_t, hcol_t, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      single_dotProduct, sub_mulVec, dotProduct_sub, hrank1, dotProduct_smul, smul_eq_mul,
      dotProduct_comm u x]
    have hlast : t * s * (t * u 0) = t * (t * (s * u 0)) := by ring
    rw [hlast, hu0]
    dsimp only [t]
    have hne : s ≠ 0 := hs_pos.ne'
    have hterm1 : -(x ⬝ᵥ u) / s * (s * (x ⬝ᵥ u)) = -(x ⬝ᵥ u) ^ 2 := by
      calc -(x ⬝ᵥ u) / s * (s * (x ⬝ᵥ u))
          = -((x ⬝ᵥ u) / s * s) * (x ⬝ᵥ u) := by ring
        _ = -(x ⬝ᵥ u) ^ 2 := by rw [div_mul_cancel₀ _ hne]; ring
    have hterm2 : -(x ⬝ᵥ u) / s * (-(x ⬝ᵥ u) / s * A 0 0) = (x ⬝ᵥ u) ^ 2 := by
      calc -(x ⬝ᵥ u) / s * (-(x ⬝ᵥ u) / s * A 0 0)
          = (x ⬝ᵥ u) ^ 2 / (s * s) * A 0 0 := by ring
        _ = (x ⬝ᵥ u) ^ 2 / A 0 0 * A 0 0 := by rw [hs_sq]
        _ = (x ⬝ᵥ u) ^ 2 := div_mul_cancel₀ _ h0.ne'
    linarith
  linarith

private lemma isCompletelyPositiveMatrix_of_zero_row0 {n : ℕ}
    (ih : ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsDoublyNonnegative → B.IsCompletelyPositiveMatrix)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsDoublyNonnegative)
    (h0 : A 0 0 = 0) : A.IsCompletelyPositiveMatrix := by
  let B : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ
  have hB : B.IsCompletelyPositiveMatrix := ih B (hA.submatrix Fin.succ)
  rcases hB with ⟨m, W, hW, hBW⟩
  let V : Matrix (Fin (n + 1)) (Fin m) ℝ :=
    Matrix.of fun i k ↦ Fin.cases 0 (fun j ↦ W j k) i
  refine ⟨m, V, fun i k ↦ ?_, ?_⟩
  · refine Fin.cases (le_refl 0) (fun j ↦ ?_) i
    simpa [V] using hW j k
  · ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [zero_row_of_posSemidef_diag_zero hA.posSemidef h0 j,
        Matrix.mul_apply, Matrix.of_apply, V]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [isSymm_entry hA.isSymm i'.succ 0,
          zero_row_of_posSemidef_diag_zero hA.posSemidef h0 i'.succ]
        simp [Matrix.mul_apply, Matrix.of_apply, Function.swap, V]
      · have hij := congrFun (congrFun hBW i') j'
        simpa [B, Matrix.mul_apply, Matrix.of_apply, Function.swap, V] using hij

/-- Every doubly nonnegative `0 × 0` real matrix is completely positive. -/
theorem isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_zero {A : Matrix (Fin 0) (Fin 0) ℝ}
    (_hA : A.IsDoublyNonnegative) : A.IsCompletelyPositiveMatrix :=
  ⟨0, 0, fun _ _ ↦ le_refl 0, by ext i; exact Fin.elim0 i⟩

/-- Every doubly nonnegative `1 × 1` real matrix is completely positive. -/
theorem isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A.IsDoublyNonnegative) : A.IsCompletelyPositiveMatrix := by
  refine ⟨1, Matrix.of fun _ _ ↦ Real.sqrt (A 0 0), fun _ _ ↦ Real.sqrt_nonneg _, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Matrix.of_apply,
    Real.mul_self_sqrt (hA.nonneg 0 0)]

/-- Every doubly nonnegative `2 × 2` real matrix is completely positive. -/
theorem isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsDoublyNonnegative) : A.IsCompletelyPositiveMatrix := by
  by_cases h0 : A 0 0 = 0
  · exact isCompletelyPositiveMatrix_of_zero_row0
      (fun _ hB ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_one hB) hA h0
  · have h0_pos : 0 < A 0 0 := lt_of_le_of_ne (hA.nonneg 0 0) (Ne.symm h0)
    let u : Fin 2 → ℝ := fun i ↦ A i 0 / Real.sqrt (A 0 0)
    have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ div_nonneg (hA.nonneg i 0) (Real.sqrt_nonneg _)
    have hschur := schur_complement_rankOne_posSemidef hA.posSemidef h0_pos
    let B : Matrix (Fin 2) (Fin 2) ℝ := A - vecMulVec u u
    have hB_symm : B.IsSymm := hschur.1.isSymm
    have hB00 : B 0 0 = 0 := by
      simp [B, u, vecMulVec_apply, Real.mul_self_sqrt h0_pos.le]
    have hB_zero0 : ∀ j : Fin 2, B 0 j = 0 :=
      zero_row_of_posSemidef_diag_zero hschur hB00
    have hB_dnn : B.IsDoublyNonnegative := by
      refine ⟨hB_symm, hschur, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j
      · exact hB00.ge
      · exact (hB_zero0 1).ge
      · change 0 ≤ B 1 0
        rw [isSymm_entry hB_symm 1 0, hB_zero0 1]
      · exact (hschur.diag_nonneg : 0 ≤ B 1 1)
    have hAB : A = vecMulVec u u + B := by simp [B]
    rw [hAB]
    exact (isCompletelyPositiveMatrix_vecMulVec_self hu_nn).add
      (isCompletelyPositiveMatrix_of_zero_row0
        (fun _ hC ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_one hC) hB_dnn hB00)

private lemma rankOne_reduce_positive_entry {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsDoublyNonnegative)
    (hpos : ∀ i j, 0 < A i j) :
    ∃ (u : Fin (n + 1) → ℝ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      (∀ i, 0 ≤ u i) ∧ B.IsDoublyNonnegative ∧ A = vecMulVec u u + B ∧
      ∃ i₀ j₀, B i₀ j₀ = 0 := by
  have h0_pos : 0 < A 0 0 := hpos 0 0
  let u₀ : Fin (n + 1) → ℝ := fun i ↦ A i 0 / Real.sqrt (A 0 0)
  have hu₀_pos : ∀ i, 0 < u₀ i := fun i ↦ div_pos (hpos i 0) (Real.sqrt_pos.mpr h0_pos)
  let r : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦ A i j / (u₀ i * u₀ j)
  have hr_pos : ∀ i j, 0 < r i j := fun i j ↦
    div_pos (hpos i j) (mul_pos (hu₀_pos i) (hu₀_pos j))
  have hr00 : r 0 0 = 1 := by
    simp [r, u₀, Real.mul_self_sqrt h0_pos.le, div_self h0_pos.ne']
  let S : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ
  have hSne : S.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let t : ℝ := S.inf' hSne fun p ↦ r p.1 p.2
  have ht_pos : 0 < t := (Finset.lt_inf'_iff hSne).mpr fun p _ ↦ hr_pos p.1 p.2
  have ht_le_one : t ≤ 1 := hr00 ▸ Finset.inf'_le (fun p ↦ r p.1 p.2) (Finset.mem_univ (0, 0))
  obtain ⟨⟨i₀, j₀⟩, _, hij₀⟩ := Finset.exists_mem_eq_inf' hSne fun p ↦ r p.1 p.2
  let u : Fin (n + 1) → ℝ := fun i ↦ Real.sqrt t * u₀ i
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A - vecMulVec u u
  have hvec_eq : vecMulVec u u = t • vecMulVec u₀ u₀ := by
    ext i j
    simp only [vecMulVec_apply, u]
    calc (Real.sqrt t * u₀ i) * (Real.sqrt t * u₀ j)
        = (Real.sqrt t * Real.sqrt t) * (u₀ i * u₀ j) := by ring
      _ = t * (u₀ i * u₀ j) := by rw [Real.mul_self_sqrt ht_pos.le]
  have hB_eq : B = (1 - t) • A + t • (A - vecMulVec u₀ u₀) := by
    ext i j
    simp [B, hvec_eq]
    ring
  have hschur := schur_complement_rankOne_posSemidef hA.posSemidef h0_pos
  have hB_psd : B.PosSemidef := by
    rw [hB_eq]
    exact (hA.posSemidef.smul (sub_nonneg.mpr ht_le_one)).add (hschur.smul ht_pos.le)
  have hB_entry : ∀ i j, B i j = A i j - t * (u₀ i * u₀ j) := by
    intro i j
    simp only [B, u]
    calc A i j - (Real.sqrt t * u₀ i) * (Real.sqrt t * u₀ j)
        = A i j - (Real.sqrt t * Real.sqrt t) * (u₀ i * u₀ j) := by ring
      _ = A i j - t * (u₀ i * u₀ j) := by rw [Real.mul_self_sqrt ht_pos.le]
  have hB_nonneg : ∀ i j, 0 ≤ B i j := by
    intro i j
    have ht_le : t ≤ r i j := Finset.inf'_le (fun p ↦ r p.1 p.2) (Finset.mem_univ (i, j))
    have hmul : t * (u₀ i * u₀ j) ≤ A i j :=
      (le_div_iff₀ (mul_pos (hu₀_pos i) (hu₀_pos j))).mp ht_le
    linarith only [hmul, hB_entry i j]
  refine ⟨u, B, fun i ↦ mul_nonneg (Real.sqrt_nonneg t) (hu₀_pos i).le,
    ⟨hB_psd.1.isSymm, hB_psd, hB_nonneg⟩, by simp [B], i₀, j₀, ?_⟩
  have ht_eq : t = r i₀ j₀ := hij₀
  rw [hB_entry i₀ j₀, ht_eq]
  dsimp only [r]
  rw [div_mul_cancel₀ _ (mul_pos (hu₀_pos i₀) (hu₀_pos j₀)).ne', sub_self]

/-- Every doubly nonnegative `3 × 3` real matrix is completely positive. -/
theorem isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsDoublyNonnegative) : A.IsCompletelyPositiveMatrix := by
  have h_with_zero : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsDoublyNonnegative →
      (∃ i j, M i j = 0) → M.IsCompletelyPositiveMatrix := by
    intro M hM ⟨i₀, j₀, hij₀⟩
    by_cases hdiag : ∃ k, M k k = 0
    · obtain ⟨k, hk⟩ := hdiag
      let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 k
      rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e M]
      refine isCompletelyPositiveMatrix_of_zero_row0
        (fun _ hB ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_two hB)
        (hM.submatrix e) ?_
      simpa [e] using hk
    · push Not at hdiag
      have hne : i₀ ≠ j₀ := fun h ↦ hdiag i₀ (h ▸ hij₀)
      obtain ⟨k₀, hk₀i, hk₀j⟩ : ∃ k₀ : Fin 3, k₀ ≠ i₀ ∧ k₀ ≠ j₀ := by
        fin_cases i₀ <;> fin_cases j₀ <;>
          first
          | exact absurd rfl hne
          | exact ⟨2, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨0, by decide, by decide⟩
      let f : Fin 3 → Fin 3 := ![i₀, k₀, j₀]
      have hf_inj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          simp [f, hk₀i, hk₀j, hk₀i.symm, hk₀j.symm, hne, hne.symm] at hab ⊢
      let e : Fin 3 ≃ Fin 3 :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e M]
      set N : Matrix (Fin 3) (Fin 3) ℝ := M.submatrix e e
      have hN : N.IsDoublyNonnegative := hM.submatrix e
      have hN00 : 0 < N 0 0 := lt_of_le_of_ne (hN.nonneg 0 0) (Ne.symm (hdiag i₀))
      have hN02 : N 0 2 = 0 := by simpa [N, e, f] using hij₀
      let u : Fin 3 → ℝ := fun i ↦ N i 0 / Real.sqrt (N 0 0)
      have hu2 : u 2 = 0 := by
        simp [u, isSymm_entry hN.isSymm 2 0, hN02]
      have hschur := schur_complement_rankOne_posSemidef hN.posSemidef hN00
      let B : Matrix (Fin 3) (Fin 3) ℝ := N - vecMulVec u u
      have hB_symm : B.IsSymm := hschur.1.isSymm
      have hB00 : B 0 0 = 0 := by
        simp [B, u, vecMulVec_apply, Real.mul_self_sqrt hN00.le]
      have hB_zero0 : ∀ j : Fin 3, B 0 j = 0 :=
        zero_row_of_posSemidef_diag_zero hschur hB00
      have hB_dnn : B.IsDoublyNonnegative := by
        refine ⟨hB_symm, hschur, fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j
        · exact hB00.ge
        · exact (hB_zero0 1).ge
        · exact (hB_zero0 2).ge
        · change 0 ≤ B 1 0
          rw [isSymm_entry hB_symm 1 0, hB_zero0 1]
        · exact (hschur.diag_nonneg : 0 ≤ B 1 1)
        · simp [B, vecMulVec_apply, hu2, hN.nonneg 1 2]
        · change 0 ≤ B 2 0
          rw [isSymm_entry hB_symm 2 0, hB_zero0 2]
        · simp [B, vecMulVec_apply, hu2, hN.nonneg 2 1]
        · exact (hschur.diag_nonneg : 0 ≤ B 2 2)
      rw [show N = vecMulVec u u + B by simp [B]]
      exact (isCompletelyPositiveMatrix_vecMulVec_self fun i ↦
          div_nonneg (hN.nonneg i 0) (Real.sqrt_nonneg _)).add
        (isCompletelyPositiveMatrix_of_zero_row0
          (fun _ hC ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_two hC) hB_dnn hB00)
  by_cases hall : ∀ i j, 0 < A i j
  · obtain ⟨u, B, hu, hB, rfl, i₀, j₀, hij₀⟩ := rankOne_reduce_positive_entry hA hall
    exact (isCompletelyPositiveMatrix_vecMulVec_self hu).add (h_with_zero B hB ⟨i₀, j₀, hij₀⟩)
  · push Not at hall
    obtain ⟨i₀, j₀, hle⟩ := hall
    exact h_with_zero A hA ⟨i₀, j₀, le_antisymm hle (hA.nonneg i₀ j₀)⟩

private lemma isCompletelyPositiveMatrix_fin_four_cycle {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.IsDoublyNonnegative) (h02 : A 0 2 = 0) (h13 : A 1 3 = 0)
    (ha1 : 0 < A 1 1) (ha3 : 0 < A 3 3) : A.IsCompletelyPositiveMatrix := by
  have h20 : A 2 0 = 0 := (isSymm_entry hA.isSymm 2 0).trans h02
  have h31 : A 3 1 = 0 := (isSymm_entry hA.isSymm 3 1).trans h13
  set a₁ : ℝ := A 1 1
  set a₃ : ℝ := A 3 3
  set b₀₁ : ℝ := A 0 1
  set b₁₂ : ℝ := A 1 2
  set b₂₃ : ℝ := A 2 3
  set b₃₀ : ℝ := A 3 0
  have hb₀₁ : 0 ≤ b₀₁ := hA.nonneg 0 1
  have hb₁₂ : 0 ≤ b₁₂ := hA.nonneg 1 2
  have hb₂₃ : 0 ≤ b₂₃ := hA.nonneg 2 3
  have hb₃₀ : 0 ≤ b₃₀ := hA.nonneg 3 0
  have h10 : A 1 0 = b₀₁ := isSymm_entry hA.isSymm 1 0
  have h21 : A 2 1 = b₁₂ := isSymm_entry hA.isSymm 2 1
  have h32 : A 3 2 = b₂₃ := isSymm_entry hA.isSymm 3 2
  have h03 : A 0 3 = b₃₀ := isSymm_entry hA.isSymm 0 3
  set p₀ : ℝ := A 0 0 - b₀₁ ^ 2 / a₁ - b₃₀ ^ 2 / a₃
  set p₂ : ℝ := A 2 2 - b₁₂ ^ 2 / a₁ - b₂₃ ^ 2 / a₃
  set q : ℝ := b₀₁ * b₁₂ / a₁ + b₂₃ * b₃₀ / a₃
  have hschur2 : ∀ x₀ x₂ : ℝ, 0 ≤ p₀ * x₀ ^ 2 - 2 * q * x₀ * x₂ + p₂ * x₂ ^ 2 := by
    intro x₀ x₂
    let x : Fin 4 → ℝ := ![x₀, -(b₀₁ * x₀ + b₁₂ * x₂) / a₁, x₂, -(b₃₀ * x₀ + b₂₃ * x₂) / a₃]
    have hq := hA.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at hq
    have hid : x ⬝ᵥ (A *ᵥ x) = p₀ * x₀ ^ 2 - 2 * q * x₀ * x₂ + p₂ * x₂ ^ 2 := by
      simp only [x, dotProduct, mulVec, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        h02, h20, h13, h31, h10, h21, h32, h03]
      dsimp only [p₀, p₂, q, a₁, a₃, b₀₁, b₁₂, b₂₃, b₃₀]
      have ha1_ne : A 1 1 ≠ 0 := ha1.ne'
      have ha3_ne : A 3 3 ≠ 0 := ha3.ne'
      field_simp
      ring
    linarith only [hq, hid]
  have hp₀ : 0 ≤ p₀ := by simpa using hschur2 1 0
  have hp₂ : 0 ≤ p₂ := by simpa using hschur2 0 1
  have hq : 0 ≤ q := add_nonneg (div_nonneg (mul_nonneg hb₀₁ hb₁₂) ha1.le)
    (div_nonneg (mul_nonneg hb₂₃ hb₃₀) ha3.le)
  have hq_sq : q ^ 2 ≤ p₀ * p₂ := by
    by_cases hp₂0 : p₂ = 0
    · have hlin : ∀ x₀ : ℝ, 0 ≤ p₀ * x₀ ^ 2 - 2 * q * x₀ := by
        intro x₀; simpa [hp₂0] using hschur2 x₀ 1
      by_cases hq0 : q = 0
      · simp [hq0, hp₂0]
      · exfalso
        have hpos_q : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
        have hp1_pos : 0 < p₀ + 1 := by linarith
        have hbad := hlin (q / (p₀ + 1))
        have hid_q : p₀ * (q / (p₀ + 1)) ^ 2 - 2 * q * (q / (p₀ + 1)) =
            -(q ^ 2 * (p₀ + 2)) / (p₀ + 1) ^ 2 := by
          have hne : p₀ + 1 ≠ 0 := hp1_pos.ne'
          field_simp
          ring
        rw [hid_q] at hbad
        have hnum_pos : 0 < q ^ 2 * (p₀ + 2) := mul_pos (sq_pos_of_pos hpos_q) (by linarith)
        have hden_pos : 0 < (p₀ + 1) ^ 2 := sq_pos_of_pos hp1_pos
        have hneg : -(q ^ 2 * (p₀ + 2)) / (p₀ + 1) ^ 2 < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos
        linarith
    · have hp₂_pos : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hp₂0)
      have hval := hschur2 p₂ q
      have heq : p₀ * p₂ ^ 2 - 2 * q * p₂ * q + p₂ * q ^ 2 = p₂ * (p₀ * p₂ - q ^ 2) := by ring
      rw [heq] at hval
      nlinarith
  obtain ⟨α₀, β₀, α₂, β₂, hα₀, hβ₀, hα₂, hβ₂, hsum0, hsum2, hprod1, hprod2⟩ :
      ∃ α₀ β₀ α₂ β₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ β₀ ∧ 0 ≤ α₂ ∧ 0 ≤ β₂ ∧
        α₀ + β₀ ≤ p₀ ∧ α₂ + β₂ ≤ p₂ ∧
        α₀ * α₂ = (b₀₁ * b₁₂ / a₁) ^ 2 ∧ β₀ * β₂ = (b₂₃ * b₃₀ / a₃) ^ 2 := by
    by_cases hp_zero : p₀ = 0 ∨ p₂ = 0
    · have hq0 : q = 0 := by
        rcases hp_zero with h | h <;> nlinarith [sq_nonneg q]
      have hterm1 : b₀₁ * b₁₂ / a₁ = 0 :=
        le_antisymm (by linarith [div_nonneg (mul_nonneg hb₂₃ hb₃₀) ha3.le])
          (div_nonneg (mul_nonneg hb₀₁ hb₁₂) ha1.le)
      have hterm2 : b₂₃ * b₃₀ / a₃ = 0 :=
        le_antisymm (by linarith [div_nonneg (mul_nonneg hb₀₁ hb₁₂) ha1.le])
          (div_nonneg (mul_nonneg hb₂₃ hb₃₀) ha3.le)
      exact ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
        by linarith, by linarith, by simp [hterm1], by simp [hterm2]⟩
    · push Not at hp_zero
      have hp₀_pos : 0 < p₀ := lt_of_le_of_ne hp₀ (Ne.symm hp_zero.1)
      have hp₂_pos : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hp_zero.2)
      set t : ℝ := Real.sqrt (p₀ / p₂)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hp₀_pos hp₂_pos)
      have ht_sq : t ^ 2 = p₀ / p₂ := Real.sq_sqrt (div_nonneg hp₀_pos.le hp₂_pos.le)
      refine ⟨(b₀₁ * b₁₂ / a₁) * t, (b₂₃ * b₃₀ / a₃) * t,
        (b₀₁ * b₁₂ / a₁) / t, (b₂₃ * b₃₀ / a₃) / t,
        mul_nonneg (div_nonneg (mul_nonneg hb₀₁ hb₁₂) ha1.le) ht_pos.le,
        mul_nonneg (div_nonneg (mul_nonneg hb₂₃ hb₃₀) ha3.le) ht_pos.le,
        div_nonneg (div_nonneg (mul_nonneg hb₀₁ hb₁₂) ha1.le) ht_pos.le,
        div_nonneg (div_nonneg (mul_nonneg hb₂₃ hb₃₀) ha3.le) ht_pos.le,
        ?_, ?_, ?_, ?_⟩
      · have hqt : (q * t) ^ 2 ≤ p₀ ^ 2 := by
          calc (q * t) ^ 2 = q ^ 2 * t ^ 2 := by ring
            _ = q ^ 2 * (p₀ / p₂) := by rw [ht_sq]
            _ ≤ (p₀ * p₂) * (p₀ / p₂) :=
              mul_le_mul_of_nonneg_right hq_sq (div_nonneg hp₀_pos.le hp₂_pos.le)
            _ = p₀ ^ 2 := by
              have hne : p₂ ≠ 0 := hp₂_pos.ne'
              field_simp
        have hqt_nn : 0 ≤ q * t := mul_nonneg hq ht_pos.le
        have : q * t ≤ p₀ := by nlinarith only [hqt, hqt_nn, hp₀_pos]
        linarith [show (b₀₁ * b₁₂ / a₁) * t + (b₂₃ * b₃₀ / a₃) * t = q * t by dsimp only [q]; ring]
      · have hqt : (q / t) ^ 2 ≤ p₂ ^ 2 := by
          calc (q / t) ^ 2 = q ^ 2 / t ^ 2 := by ring
            _ = q ^ 2 / (p₀ / p₂) := by rw [ht_sq]
            _ ≤ (p₀ * p₂) / (p₀ / p₂) :=
              div_le_div_of_nonneg_right hq_sq (div_nonneg hp₀_pos.le hp₂_pos.le)
            _ = p₂ ^ 2 := by
              have hne : p₀ ≠ 0 := hp₀_pos.ne'
              field_simp
        have hqt_nn : 0 ≤ q / t := div_nonneg hq ht_pos.le
        have : q / t ≤ p₂ := by nlinarith only [hqt, hqt_nn, hp₂_pos]
        linarith [show (b₀₁ * b₁₂ / a₁) / t + (b₂₃ * b₃₀ / a₃) / t = q / t by dsimp only [q]; ring]
      · calc (b₀₁ * b₁₂ / a₁ * t) * (b₀₁ * b₁₂ / a₁ / t)
            = (b₀₁ * b₁₂ / a₁) ^ 2 * (t / t) := by ring
          _ = (b₀₁ * b₁₂ / a₁) ^ 2 := by rw [div_self ht_pos.ne', mul_one]
      · calc (b₂₃ * b₃₀ / a₃ * t) * (b₂₃ * b₃₀ / a₃ / t)
            = (b₂₃ * b₃₀ / a₃) ^ 2 * (t / t) := by ring
          _ = (b₂₃ * b₃₀ / a₃) ^ 2 := by rw [div_self ht_pos.ne', mul_one]
  let A₁ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![b₀₁ ^ 2 / a₁ + α₀, b₀₁, 0, 0;
       b₀₁, a₁, b₁₂, 0;
       0, b₁₂, b₁₂ ^ 2 / a₁ + α₂, 0;
       0, 0, 0, 0]
  let A₂ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![b₃₀ ^ 2 / a₃ + β₀, 0, 0, b₃₀;
       0, 0, 0, 0;
       0, 0, b₂₃ ^ 2 / a₃ + β₂, b₂₃;
       b₃₀, 0, b₂₃, a₃]
  let d : Fin 4 → ℝ := ![p₀ - α₀ - β₀, 0, p₂ - α₂ - β₂, 0]
  have hA_split : A = A₁ + A₂ + diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₁, A₂, d, p₀, p₂, a₁, a₃, b₀₁, b₁₂, b₂₃, b₃₀,
        h02, h20, h13, h31, h10, h21, h32, h03] <;>
      ring
  have hA₁_dnn : A₁.IsDoublyNonnegative := by
    have hsym : A₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
    refine ⟨hsym, PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_, fun i j ↦ ?_⟩
    · have hexp : x ⬝ᵥ (A₁ *ᵥ x) =
          a₁ * (x 1 + (b₀₁ / a₁) * x 0 + (b₁₂ / a₁) * x 2) ^ 2 +
          (Real.sqrt α₀ * x 0 - Real.sqrt α₂ * x 2) ^ 2 := by
        simp only [A₁, dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
        have ha1_ne : a₁ ≠ 0 := ha1.ne'
        have hsq0 : Real.sqrt α₀ ^ 2 = α₀ := Real.sq_sqrt hα₀
        have hsq2 : Real.sqrt α₂ ^ 2 = α₂ := Real.sq_sqrt hα₂
        have hsq12 : Real.sqrt α₀ * Real.sqrt α₂ = b₀₁ * b₁₂ / a₁ := by
          rw [← Real.sqrt_mul hα₀, hprod1,
            Real.sqrt_sq (div_nonneg (mul_nonneg hb₀₁ hb₁₂) ha1.le)]
        calc x 0 * ((b₀₁ ^ 2 / a₁ + α₀) * x 0 + b₀₁ * x 1 + 0 * x 2 + 0 * x 3) +
              x 1 * (b₀₁ * x 0 + a₁ * x 1 + b₁₂ * x 2 + 0 * x 3) +
              x 2 * (0 * x 0 + b₁₂ * x 1 + (b₁₂ ^ 2 / a₁ + α₂) * x 2 + 0 * x 3) +
              x 3 * (0 * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3)
            = a₁ * (x 1 + (b₀₁ / a₁) * x 0 + (b₁₂ / a₁) * x 2) ^ 2 +
              (Real.sqrt α₀ ^ 2 * x 0 ^ 2 - 2 * (Real.sqrt α₀ * Real.sqrt α₂) * x 0 * x 2 +
                Real.sqrt α₂ ^ 2 * x 2 ^ 2) := by
              rw [hsq0, hsq2, hsq12]; field_simp; ring
          _ = a₁ * (x 1 + (b₀₁ / a₁) * x 0 + (b₁₂ / a₁) * x 2) ^ 2 +
              (Real.sqrt α₀ * x 0 - Real.sqrt α₂ * x 2) ^ 2 := by ring
      simp only [star_trivial]
      rw [hexp]
      exact add_nonneg (mul_nonneg ha1.le (sq_nonneg _)) (sq_nonneg _)
    · fin_cases i <;> fin_cases j <;>
        (simp only [A₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]; positivity)
  have hA₂_dnn : A₂.IsDoublyNonnegative := by
    have hsym : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
    refine ⟨hsym, PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_, fun i j ↦ ?_⟩
    · have hexp : x ⬝ᵥ (A₂ *ᵥ x) =
          a₃ * (x 3 + (b₃₀ / a₃) * x 0 + (b₂₃ / a₃) * x 2) ^ 2 +
          (Real.sqrt β₀ * x 0 - Real.sqrt β₂ * x 2) ^ 2 := by
        simp only [A₂, dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
        have ha3_ne : a₃ ≠ 0 := ha3.ne'
        have hsq0 : Real.sqrt β₀ ^ 2 = β₀ := Real.sq_sqrt hβ₀
        have hsq2 : Real.sqrt β₂ ^ 2 = β₂ := Real.sq_sqrt hβ₂
        have hsq12 : Real.sqrt β₀ * Real.sqrt β₂ = b₂₃ * b₃₀ / a₃ := by
          rw [← Real.sqrt_mul hβ₀, hprod2,
            Real.sqrt_sq (div_nonneg (mul_nonneg hb₂₃ hb₃₀) ha3.le)]
        calc x 0 * ((b₃₀ ^ 2 / a₃ + β₀) * x 0 + 0 * x 1 + 0 * x 2 + b₃₀ * x 3) +
              x 1 * (0 * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3) +
              x 2 * (0 * x 0 + 0 * x 1 + (b₂₃ ^ 2 / a₃ + β₂) * x 2 + b₂₃ * x 3) +
              x 3 * (b₃₀ * x 0 + 0 * x 1 + b₂₃ * x 2 + a₃ * x 3)
            = a₃ * (x 3 + (b₃₀ / a₃) * x 0 + (b₂₃ / a₃) * x 2) ^ 2 +
              (Real.sqrt β₀ ^ 2 * x 0 ^ 2 - 2 * (Real.sqrt β₀ * Real.sqrt β₂) * x 0 * x 2 +
                Real.sqrt β₂ ^ 2 * x 2 ^ 2) := by
              rw [hsq0, hsq2, hsq12]; field_simp; ring
          _ = a₃ * (x 3 + (b₃₀ / a₃) * x 0 + (b₂₃ / a₃) * x 2) ^ 2 +
              (Real.sqrt β₀ * x 0 - Real.sqrt β₂ * x 2) ^ 2 := by ring
      simp only [star_trivial]
      rw [hexp]
      exact add_nonneg (mul_nonneg ha3.le (sq_nonneg _)) (sq_nonneg _)
    · fin_cases i <;> fin_cases j <;>
        (simp only [A₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]; positivity)
  have hA₁_cp : A₁.IsCompletelyPositiveMatrix := by
    let e₁ : Fin 4 ≃ Fin 4 := Equiv.swap 0 3
    rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e₁ A₁]
    exact isCompletelyPositiveMatrix_of_zero_row0
      (fun _ hB ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hB)
      (hA₁_dnn.submatrix e₁) (by simp [e₁, A₁])
  have hA₂_cp : A₂.IsCompletelyPositiveMatrix := by
    let e₂ : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
    rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e₂ A₂]
    exact isCompletelyPositiveMatrix_of_zero_row0
      (fun _ hB ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hB)
      (hA₂_dnn.submatrix e₂) (by simp [e₂, A₂])
  have hD_cp : (diagonal d).IsCompletelyPositiveMatrix := by
    refine isCompletelyPositiveMatrix_diagonal fun i ↦ ?_
    fin_cases i <;> simp [d] <;> linarith
  rw [hA_split]
  exact (hA₁_cp.add hA₂_cp).add hD_cp

/-- Every doubly nonnegative `4 × 4` real matrix is completely positive. -/
theorem isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_four {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.IsDoublyNonnegative) : A.IsCompletelyPositiveMatrix := by
  have h_two_zeros : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.IsDoublyNonnegative →
      (∃ i j₁ j₂, j₁ ≠ j₂ ∧ M i j₁ = 0 ∧ M i j₂ = 0) → M.IsCompletelyPositiveMatrix := by
    intro M hM ⟨i₀, j₁, j₂, hjne, hz₁, hz₂⟩
    by_cases hdiag : ∃ k, M k k = 0
    · obtain ⟨k, hk⟩ := hdiag
      let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 k
      rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e M]
      exact isCompletelyPositiveMatrix_of_zero_row0
        (fun _ hB ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hB)
        (hM.submatrix e) (by simpa [e] using hk)
    · push Not at hdiag
      have hi₁ : i₀ ≠ j₁ := fun h ↦ hdiag i₀ (h ▸ hz₁)
      have hi₂ : i₀ ≠ j₂ := fun h ↦ hdiag i₀ (h ▸ hz₂)
      obtain ⟨k₀, hk₀i, hk₀₁, hk₀₂⟩ : ∃ k₀ : Fin 4, k₀ ≠ i₀ ∧ k₀ ≠ j₁ ∧ k₀ ≠ j₂ := by
        fin_cases i₀ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          first
          | exact False.elim (hjne rfl)
          | exact False.elim (hi₁ rfl)
          | exact False.elim (hi₂ rfl)
          | decide
      let f : Fin 4 → Fin 4 := ![i₀, k₀, j₁, j₂]
      have hf_inj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          simp [f, hi₁, hi₂, hjne, hk₀i, hk₀₁, hk₀₂, hi₁.symm, hi₂.symm, hjne.symm,
            hk₀i.symm, hk₀₁.symm, hk₀₂.symm] at hab ⊢
      let e : Fin 4 ≃ Fin 4 :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e M]
      set N : Matrix (Fin 4) (Fin 4) ℝ := M.submatrix e e
      have hN : N.IsDoublyNonnegative := hM.submatrix e
      have hN00 : 0 < N 0 0 := lt_of_le_of_ne (hN.nonneg 0 0) (Ne.symm (hdiag i₀))
      have hN02 : N 0 2 = 0 := by simpa [N, e, f] using hz₁
      have hN03 : N 0 3 = 0 := by simpa [N, e, f] using hz₂
      let u : Fin 4 → ℝ := fun i ↦ N i 0 / Real.sqrt (N 0 0)
      have hu2 : u 2 = 0 := by simp [u, isSymm_entry hN.isSymm 2 0, hN02]
      have hu3 : u 3 = 0 := by simp [u, isSymm_entry hN.isSymm 3 0, hN03]
      have hschur := schur_complement_rankOne_posSemidef hN.posSemidef hN00
      have hschur_symm : (N - vecMulVec u u).IsSymm := hschur.1.isSymm
      have hschur_diag : ∀ i, 0 ≤ (N - vecMulVec u u) i i := fun _ ↦ hschur.diag_nonneg
      let B : Matrix (Fin 4) (Fin 4) ℝ := N - vecMulVec u u
      have hB00 : B 0 0 = 0 := by
        have hsq : Real.sqrt (N 0 0) * Real.sqrt (N 0 0) = N 0 0 := Real.mul_self_sqrt hN00.le
        change N 0 0 - u 0 * u 0 = 0
        simp only [u]
        rw [div_mul_div_comm, hsq, mul_div_cancel_right₀ _ hN00.ne', sub_self]
      have hB_dnn : B.IsDoublyNonnegative := by
        refine ⟨hschur_symm, hschur, fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j
        · exact hB00.ge
        · change (N - vecMulVec u u) 0 1 ≥ 0
          rw [zero_row_of_posSemidef_diag_zero hschur hB00 1]
        · change (N - vecMulVec u u) 0 2 ≥ 0
          rw [zero_row_of_posSemidef_diag_zero hschur hB00 2]
        · change (N - vecMulVec u u) 0 3 ≥ 0
          rw [zero_row_of_posSemidef_diag_zero hschur hB00 3]
        · change (N - vecMulVec u u) 1 0 ≥ 0
          rw [isSymm_entry hschur_symm 1 0, zero_row_of_posSemidef_diag_zero hschur hB00 1]
        · exact hschur_diag 1
        · simp [B, vecMulVec_apply, hu2, hN.nonneg 1 2]
        · simp [B, vecMulVec_apply, hu3, hN.nonneg 1 3]
        · change (N - vecMulVec u u) 2 0 ≥ 0
          rw [isSymm_entry hschur_symm 2 0, zero_row_of_posSemidef_diag_zero hschur hB00 2]
        · simp [B, vecMulVec_apply, hu2, hN.nonneg 2 1]
        · exact hschur_diag 2
        · simp [B, vecMulVec_apply, hu2, hN.nonneg 2 3]
        · change (N - vecMulVec u u) 3 0 ≥ 0
          rw [isSymm_entry hschur_symm 3 0, zero_row_of_posSemidef_diag_zero hschur hB00 3]
        · simp [B, vecMulVec_apply, hu3, hN.nonneg 3 1]
        · simp [B, vecMulVec_apply, hu2, hN.nonneg 3 2]
        · exact hschur_diag 3
      rw [show N = vecMulVec u u + B by simp [B]]
      exact (isCompletelyPositiveMatrix_vecMulVec_self fun i ↦
          div_nonneg (hN.nonneg i 0) (Real.sqrt_nonneg _)).add
        (isCompletelyPositiveMatrix_of_zero_row0
          (fun _ hC ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hC) hB_dnn hB00)
  have h_one_zero : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.IsDoublyNonnegative →
      (∃ i j, M i j = 0) → M.IsCompletelyPositiveMatrix := by
    intro M hM ⟨i₀, j₀, hij₀⟩
    by_cases htwo : ∃ i j₁ j₂, j₁ ≠ j₂ ∧ M i j₁ = 0 ∧ M i j₂ = 0
    · exact h_two_zeros M hM htwo
    · by_cases hdiag : ∃ k, M k k = 0
      · obtain ⟨k, hk⟩ := hdiag
        let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 k
        rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e M]
        exact isCompletelyPositiveMatrix_of_zero_row0
          (fun _ hB ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hB)
          (hM.submatrix e) (by simpa [e] using hk)
      · push Not at htwo hdiag
        have hne : i₀ ≠ j₀ := fun h ↦ hdiag i₀ (h ▸ hij₀)
        obtain ⟨k₁, k₂, hk₁i, hk₁j, hk₂i, hk₂j, hk₁₂⟩ :
            ∃ k₁ k₂ : Fin 4, k₁ ≠ i₀ ∧ k₁ ≠ j₀ ∧ k₂ ≠ i₀ ∧ k₂ ≠ j₀ ∧ k₁ ≠ k₂ := by
          fin_cases i₀ <;> fin_cases j₀ <;>
            first
            | exact False.elim (hne rfl)
            | decide
        let f : Fin 4 → Fin 4 := ![i₀, k₁, j₀, k₂]
        have hf_inj : Function.Injective f := by
          intro a b hab
          fin_cases a <;> fin_cases b <;>
            simp [f, hne, hk₁i, hk₁j, hk₂i, hk₂j, hk₁₂, hne.symm, hk₁i.symm, hk₂i.symm,
              hk₁j.symm, hk₂j.symm, hk₁₂.symm] at hab ⊢
        let e : Fin 4 ≃ Fin 4 :=
          Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
        rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e M]
        set N : Matrix (Fin 4) (Fin 4) ℝ := M.submatrix e e
        have hN : N.IsDoublyNonnegative := hM.submatrix e
        have hN02 : N 0 2 = 0 := by simpa [N, e, f] using hij₀
        by_cases hN13 : N 1 3 = 0
        · exact isCompletelyPositiveMatrix_fin_four_cycle hN hN02 hN13
            (lt_of_le_of_ne (hN.nonneg 1 1) (Ne.symm (hdiag k₁)))
            (lt_of_le_of_ne (hN.nonneg 3 3) (Ne.symm (hdiag k₂)))
        · have hN00 : 0 < N 0 0 := lt_of_le_of_ne (hN.nonneg 0 0) (Ne.symm (hdiag i₀))
          have hN13_pos : 0 < N 1 3 := lt_of_le_of_ne (hN.nonneg 1 3) (Ne.symm hN13)
          let u₀ : Fin 4 → ℝ := fun i ↦ N i 0 / Real.sqrt (N 0 0)
          have hu₀_nn : ∀ i, 0 ≤ u₀ i := fun i ↦ div_nonneg (hN.nonneg i 0) (Real.sqrt_nonneg _)
          have hu₀2 : u₀ 2 = 0 := by simp [u₀, isSymm_entry hN.isSymm 2 0, hN02]
          by_cases hle13 : u₀ 1 * u₀ 3 ≤ N 1 3
          · have hschur := schur_complement_rankOne_posSemidef hN.posSemidef hN00
            have hschur_symm : (N - vecMulVec u₀ u₀).IsSymm := hschur.1.isSymm
            have hschur_diag : ∀ i, 0 ≤ (N - vecMulVec u₀ u₀) i i := fun _ ↦ hschur.diag_nonneg
            let B : Matrix (Fin 4) (Fin 4) ℝ := N - vecMulVec u₀ u₀
            have hB00 : B 0 0 = 0 := by
              have hsq : Real.sqrt (N 0 0) * Real.sqrt (N 0 0) = N 0 0 := Real.mul_self_sqrt hN00.le
              change N 0 0 - u₀ 0 * u₀ 0 = 0
              simp only [u₀]
              rw [div_mul_div_comm, hsq, mul_div_cancel_right₀ _ hN00.ne', sub_self]
            have hB_dnn : B.IsDoublyNonnegative := by
              refine ⟨hschur_symm, hschur, fun i j ↦ ?_⟩
              fin_cases i <;> fin_cases j
              · exact hB00.ge
              · change (N - vecMulVec u₀ u₀) 0 1 ≥ 0
                rw [zero_row_of_posSemidef_diag_zero hschur hB00 1]
              · change (N - vecMulVec u₀ u₀) 0 2 ≥ 0
                rw [zero_row_of_posSemidef_diag_zero hschur hB00 2]
              · change (N - vecMulVec u₀ u₀) 0 3 ≥ 0
                rw [zero_row_of_posSemidef_diag_zero hschur hB00 3]
              · change (N - vecMulVec u₀ u₀) 1 0 ≥ 0
                rw [isSymm_entry hschur_symm 1 0, zero_row_of_posSemidef_diag_zero hschur hB00 1]
              · exact hschur_diag 1
              · simp [B, vecMulVec_apply, hu₀2, hN.nonneg 1 2]
              · simp [B, vecMulVec_apply]; linarith
              · change (N - vecMulVec u₀ u₀) 2 0 ≥ 0
                rw [isSymm_entry hschur_symm 2 0, zero_row_of_posSemidef_diag_zero hschur hB00 2]
              · simp [B, vecMulVec_apply, hu₀2, hN.nonneg 2 1]
              · exact hschur_diag 2
              · simp [B, vecMulVec_apply, hu₀2, hN.nonneg 2 3]
              · change (N - vecMulVec u₀ u₀) 3 0 ≥ 0
                rw [isSymm_entry hschur_symm 3 0, zero_row_of_posSemidef_diag_zero hschur hB00 3]
              · change 0 ≤ (N - vecMulVec u₀ u₀) 3 1
                rw [isSymm_entry hschur_symm 3 1]
                change 0 ≤ N 1 3 - u₀ 1 * u₀ 3
                linarith only [hle13]
              · simp [B, vecMulVec_apply, hu₀2, hN.nonneg 3 2]
              · exact hschur_diag 3
            rw [show N = vecMulVec u₀ u₀ + B by simp [B]]
            exact (isCompletelyPositiveMatrix_vecMulVec_self hu₀_nn).add
              (isCompletelyPositiveMatrix_of_zero_row0
                (fun _ hC ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hC)
                hB_dnn hB00)
          · push Not at hle13
            have hu13_pos : 0 < u₀ 1 * u₀ 3 := lt_trans hN13_pos hle13
            set t : ℝ := N 1 3 / (u₀ 1 * u₀ 3)
            have ht_pos : 0 < t := div_pos hN13_pos hu13_pos
            have ht_lt_one : t < 1 := (div_lt_one hu13_pos).mpr hle13
            let u : Fin 4 → ℝ := fun i ↦ Real.sqrt t * u₀ i
            let B : Matrix (Fin 4) (Fin 4) ℝ := N - vecMulVec u u
            have hvec_eq : vecMulVec u u = t • vecMulVec u₀ u₀ := by
              ext i j
              simp only [vecMulVec_apply, u]
              calc (Real.sqrt t * u₀ i) * (Real.sqrt t * u₀ j)
                  = (Real.sqrt t * Real.sqrt t) * (u₀ i * u₀ j) := by ring
                _ = t * (u₀ i * u₀ j) := by rw [Real.mul_self_sqrt ht_pos.le]
            have hschur := schur_complement_rankOne_posSemidef hN.posSemidef hN00
            have hB_eq : B = (1 - t) • N + t • (N - vecMulVec u₀ u₀) := by
              ext i j; simp [B, hvec_eq]; ring
            have hB_psd : B.PosSemidef := by
              rw [hB_eq]
              exact (hN.posSemidef.smul (sub_nonneg.mpr ht_lt_one.le)).add (hschur.smul ht_pos.le)
            have hB_symm : B.IsSymm := hB_psd.1.isSymm
            have hB_diag : ∀ i, 0 ≤ B i i := fun _ ↦ hB_psd.diag_nonneg
            have hB13 : B 1 3 = 0 := by
              simp [B, hvec_eq, vecMulVec_apply, t, div_mul_cancel₀ _ hu13_pos.ne']
            have h0_eq : ∀ j, u₀ 0 * u₀ j = N 0 j := by
              intro j
              have hsq : Real.sqrt (N 0 0) * Real.sqrt (N 0 0) = N 0 0 := Real.mul_self_sqrt hN00.le
              simp only [u₀]
              rw [div_mul_div_comm, hsq, mul_div_cancel_left₀ _ hN00.ne',
                isSymm_entry hN.isSymm j 0]
            have hB_nn : ∀ i j, 0 ≤ B i j := by
              intro i j
              by_cases hij : i = j
              · subst hij; exact hB_diag i
              · have hrow0 : ∀ k, 0 ≤ B 0 k := fun k ↦ by
                  have hval : B 0 k = (1 - t) * N 0 k := by
                    simp [B, hvec_eq, vecMulVec_apply, h0_eq]; ring
                  rw [hval]
                  exact mul_nonneg (sub_nonneg.mpr ht_lt_one.le) (hN.nonneg 0 k)
                have hrow2 : ∀ k, 0 ≤ B 2 k := fun k ↦ by
                  simp [B, hvec_eq, vecMulVec_apply, hu₀2, hN.nonneg 2 k]
                fin_cases i
                · exact hrow0 j
                · fin_cases j
                  · change 0 ≤ B 1 0; rw [isSymm_entry hB_symm 1 0]; exact hrow0 1
                  · exact (hij rfl).elim
                  · change 0 ≤ B 1 2; rw [isSymm_entry hB_symm 1 2]; exact hrow2 1
                  · exact hB13.ge
                · exact hrow2 j
                · fin_cases j
                  · change 0 ≤ B 3 0; rw [isSymm_entry hB_symm 3 0]; exact hrow0 3
                  · change 0 ≤ B 3 1; rw [isSymm_entry hB_symm 3 1]; exact hB13.ge
                  · change 0 ≤ B 3 2; rw [isSymm_entry hB_symm 3 2]; exact hrow2 3
                  · exact (hij rfl).elim
            have hB02 : B 0 2 = 0 := by
              simp [B, hvec_eq, vecMulVec_apply, hu₀2, hN02]
            have hB_dnn : B.IsDoublyNonnegative := ⟨hB_symm, hB_psd, hB_nn⟩
            have hB_cp : B.IsCompletelyPositiveMatrix := by
              by_cases hB11 : B 1 1 = 0
              · let e₁ : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
                rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e₁ B]
                exact isCompletelyPositiveMatrix_of_zero_row0
                  (fun _ hC ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hC)
                  (hB_dnn.submatrix e₁) (by simpa [e₁] using hB11)
              · by_cases hB33 : B 3 3 = 0
                · let e₃ : Fin 4 ≃ Fin 4 := Equiv.swap 0 3
                  rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e₃ B]
                  exact isCompletelyPositiveMatrix_of_zero_row0
                    (fun _ hC ↦ isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three hC)
                    (hB_dnn.submatrix e₃) (by simpa [e₃] using hB33)
                · exact isCompletelyPositiveMatrix_fin_four_cycle hB_dnn hB02 hB13
                    (lt_of_le_of_ne (hB_nn 1 1) (Ne.symm hB11))
                    (lt_of_le_of_ne (hB_nn 3 3) (Ne.symm hB33))
            rw [show N = vecMulVec u u + B by simp [B]]
            exact (isCompletelyPositiveMatrix_vecMulVec_self fun i ↦
                mul_nonneg (Real.sqrt_nonneg t) (hu₀_nn i)).add hB_cp
  by_cases hall : ∀ i j, 0 < A i j
  · obtain ⟨u, B, hu, hB, rfl, i₀, j₀, hij₀⟩ := rankOne_reduce_positive_entry hA hall
    exact (isCompletelyPositiveMatrix_vecMulVec_self hu).add (h_one_zero B hB ⟨i₀, j₀, hij₀⟩)
  · push Not at hall
    obtain ⟨i₀, j₀, hle⟩ := hall
    exact h_one_zero A hA ⟨i₀, j₀, le_antisymm hle (hA.nonneg i₀ j₀)⟩

/-- **Diananda's decomposition theorem (low-dimensional sufficiency)**: on any finite index type
`ι` with `Fintype.card ι ≤ 4`, complete positivity and double nonnegativity coincide. -/
theorem isCompletelyPositiveMatrix_iff_isDoublyNonnegative_of_card_le_four {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 4) (A : Matrix ι ι ℝ) :
    A.IsCompletelyPositiveMatrix ↔ A.IsDoublyNonnegative := by
  refine ⟨IsCompletelyPositiveMatrix.isDoublyNonnegative, fun hA ↦ ?_⟩
  have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨
      Fintype.card ι = 3 ∨ Fintype.card ι = 4 := by omega
  rcases hcases with hk | hk | hk | hk | hk
  · let e : Fin 0 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e A]
    exact isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_zero (hA.submatrix e)
  · let e : Fin 1 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e A]
    exact isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_one (hA.submatrix e)
  · let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e A]
    exact isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_two (hA.submatrix e)
  · let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e A]
    exact isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three (hA.submatrix e)
  · let e : Fin 4 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    rw [← isCompletelyPositiveMatrix_submatrix_equiv_iff e A]
    exact isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_four (hA.submatrix e)

end Diananda

end Matrix
