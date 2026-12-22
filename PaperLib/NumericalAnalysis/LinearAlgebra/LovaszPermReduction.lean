module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnPermutedQR

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Lovász Column-Permutation Reduction (LLL-P) and Inverse-Transpose Norms

This module develops the Lovász condition, the weighted LLL potential function, constructive
LLL-P column-permutation reduction with certified swap traces, leading principal submatrix
invariance of column-permuted QR, and Hassibi's V-BLAST inverse-transpose column-norm formula
inside `namespace Matrix`.

## Main declarations

* `Matrix.IsLovaszReduced`, `Matrix.isLovaszReduced_def`, `Matrix.isLovaszReduced_iff`:
  adjacent-column Lovász condition `δ * R k k ^ 2 ≤ R k (k + 1) ^ 2 + R (k + 1) (k + 1) ^ 2`.
* `Matrix.qrLllPotential`, `Matrix.qrLllPotential_adjSwap_lt_smul`,
  `Matrix.qrLllPotential_adjSwap_lt`:
  weighted LLL potential and quantitative contraction under Lovász-violating adjacent swaps.
* `Matrix.adjSwapOfFin`, `Matrix.prodAdjSwaps`, `Matrix.lllPermReduce`, `Matrix.lllPermTrace`,
  `Matrix.isLovaszReduced_qrPermFactor_lllPermReduce`, `Matrix.lllPermReduce_diag_bounds`,
  `Matrix.qrLllPotential_lllPermReduce_le_pow`, `Matrix.lllPermTrace_length_le_factorial`,
  `Matrix.lllPermTrace_spec`: constructive LLL-P reduction algorithm, diagonal bounds, swap-count
  bound, and certified swap trace.
* `Matrix.restrictPerm`, `Matrix.submatrix_qrPermFactor_of_fixes_ge`,
  `Matrix.inv_transpose_isLowerTriangular`, `Matrix.inv_transpose_qrPermFactor`,
  `Matrix.inv_transpose_qrPermFactor_swap`, `Matrix.qrPermFactor_swap_diag_eq_inv_norm`: leading
  principal submatrix invariance and V-BLAST inverse-transpose norm theorem.
* `Matrix.exists_isLovaszReduced_fin_two`, `Matrix.exists_not_isLovaszReduced_fin_two`,
  `Matrix.lllPermReduce_fin_two_example`, `Matrix.qrPermFactor_swap_diag_fin_two_example`:
  concrete `Fin 2` witnesses.

## References

* Xiao-Wen Chang, Yingzi XU, *Success probability of the $L_0$-regularized box-constrained Babai
  point and column permutation strategies*, arXiv:2401.15815 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace Matrix

private lemma star_eq_transpose_real {n : Type*} (A : Matrix n n ℝ) : star A = Aᵀ := by ext; rfl

private lemma transpose_mul_self_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ unitaryGroup n ℝ) : Qᵀ * Q = 1 :=
  star_eq_transpose_real Q ▸ mem_unitaryGroup_iff'.mp hQ

private lemma mul_transpose_self_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ unitaryGroup n ℝ) : Q * Qᵀ = 1 :=
  star_eq_transpose_real Q ▸ mem_unitaryGroup_iff.mp hQ

private lemma givensReflect_mul_apply_of_ne {I : Type*} [Fintype I] [DecidableEq I]
    {p q i : I} (hip : i ≠ p) (hiq : i ≠ q) (c s : ℝ) (M : Matrix I I ℝ) (j : I) :
    (givensReflect p q c s * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hip, hiq]
  · intro l _ hli; simp [hip, hiq, Ne.symm hli]
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ### 1. Lovász condition, potential function, and constructive LLL-P reduction -/

section LovaszAndLLLP

/-- An `n × n` real matrix `R` satisfies the *Lovász condition* with parameter `δ` if for every
adjacent index pair `(k, k + 1)` with `k + 1 < n`,
`δ * R k k ^ 2 ≤ R k (k + 1) ^ 2 + R (k + 1) (k + 1) ^ 2`. -/
def IsLovaszReduced {n : ℕ} (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : Fin n) (hk : k.val + 1 < n),
    δ * R k k ^ 2 ≤ R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2

/-- Definitional unfolding of `Matrix.IsLovaszReduced`. -/
theorem isLovaszReduced_def {n : ℕ} (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsLovaszReduced δ R ↔
      ∀ (k : Fin n) (hk : k.val + 1 < n),
        δ * R k k ^ 2 ≤ R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 := Iff.rfl

/-- Equivalence characterization of `Matrix.IsLovaszReduced`. -/
theorem isLovaszReduced_iff {n : ℕ} {δ : ℝ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsLovaszReduced δ R ↔
      ∀ (k : Fin n) (hk : k.val + 1 < n),
        δ * R k k ^ 2 ≤ R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 := Iff.rfl

/-- The LLL potential `∏ i : Fin n, (R i i ^ 2) ^ (n - i.val)` of an `n × n` real matrix `R`. -/
def qrLllPotential {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ i : Fin n, (R i i ^ 2) ^ (n - i.val)

/-- Definitional formula for `Matrix.qrLllPotential`. -/
theorem qrLllPotential_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    qrLllPotential R = ∏ i : Fin n, (R i i ^ 2) ^ (n - i.val) := by rfl

/-- For an upper-triangular positive-diagonal matrix `R`, `Matrix.qrLllPotential R > 0`. -/
theorem qrLllPotential_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : 0 < qrLllPotential R :=
  Finset.prod_pos fun i _ ↦ pow_pos (sq_pos_of_pos (hR.diag_pos i)) _

/-- Quantitative LLL potential contraction under a Lovász-violating adjacent swap:
`qrLllPotential (qrPermFactor R (Equiv.swap k k')) < δ * qrLllPotential R`. -/
theorem qrLllPotential_adjSwap_lt_smul {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    qrLllPotential (qrPermFactor R (Equiv.swap k k')) < δ * qrLllPotential R := by
  intro k'
  let τ := Equiv.swap k k'; let R' := qrPermFactor R τ
  have hne : k ≠ k' := Fin.ne_of_lt (by simp [k', Fin.lt_def])
  have hmem_k' : k' ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k'⟩
  let S := (Finset.univ.erase k).erase k'
  have hprod_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      qrLllPotential M = (M k k ^ 2) ^ (n - k.val) * ((M k' k' ^ 2) ^ (n - k'.val) *
        ∏ i ∈ S, (M i i ^ 2) ^ (n - i.val)) := fun M ↦ by
    unfold qrLllPotential
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase _ _ hmem_k']
  have hS_eq : ∏ i ∈ S, (R' i i ^ 2) ^ (n - i.val) = ∏ i ∈ S, (R i i ^ 2) ^ (n - i.val) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik' : i ≠ k' := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    dsimp only [R', τ]; rw [qrPermFactor_adjSwap_diag_of_ne hR k hk hik hik']
  have hexp : n - k.val = (n - k'.val) + 1 := by simp [k']; omega
  have hmul_diag : R' k k * R' k' k' = R k k * R k' k' := qrPermFactor_adjSwap_diag_mul hR k hk
  set C := ((R k k ^ 2) ^ (n - k'.val) * (R k' k' ^ 2) ^ (n - k'.val)) *
    ∏ i ∈ S, (R i i ^ 2) ^ (n - i.val)
  have hC_pos : 0 < C := mul_pos (mul_pos (pow_pos (sq_pos_of_pos (hR.diag_pos k)) _)
    (pow_pos (sq_pos_of_pos (hR.diag_pos k')) _))
    (Finset.prod_pos fun i _ ↦ pow_pos (sq_pos_of_pos (hR.diag_pos i)) _)
  have hR'_pot : qrLllPotential R' = (R k k' ^ 2 + R k' k' ^ 2) * C := by
    have hpow_eq : (R' k k ^ 2) ^ (n - k'.val) * (R' k' k' ^ 2) ^ (n - k'.val) =
        (R k k ^ 2) ^ (n - k'.val) * (R k' k' ^ 2) ^ (n - k'.val) := by
      calc (R' k k ^ 2) ^ (n - k'.val) * (R' k' k' ^ 2) ^ (n - k'.val)
          = ((R' k k * R' k' k') ^ 2) ^ (n - k'.val) := by
            rw [← mul_pow (R' k k ^ 2), ← mul_pow (R' k k)]
        _ = ((R k k * R k' k') ^ 2) ^ (n - k'.val) := by rw [hmul_diag]
        _ = (R k k ^ 2) ^ (n - k'.val) * (R k' k' ^ 2) ^ (n - k'.val) := by
            rw [mul_pow (R k k), mul_pow (R k k ^ 2)]
    rw [hprod_eq R', hS_eq, hexp, pow_succ', ← mul_assoc, ← mul_assoc, mul_assoc (R' k k ^ 2),
      hpow_eq, ← qrPermFactor_adjSwap_sq_left hR k hk]
  have hR_pot : qrLllPotential R = R k k ^ 2 * C := by
    dsimp only [C]; rw [hprod_eq R, hexp, pow_succ', mul_assoc, ← mul_assoc ((R k k ^ 2) ^ _)]
  rw [hR'_pot, hR_pot]
  calc (R k k' ^ 2 + R k' k' ^ 2) * C
      < (δ * R k k ^ 2) * C := mul_lt_mul_of_pos_right hviol hC_pos
    _ = δ * (R k k ^ 2 * C) := by ring

/-- Strict LLL potential decrease
`qrLllPotential (qrPermFactor R (Equiv.swap k k')) < qrLllPotential R` under a Lovász violation
when `δ ≤ 1`. -/
theorem qrLllPotential_adjSwap_lt {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    qrLllPotential (qrPermFactor R (Equiv.swap k k')) < qrLllPotential R := by
  intro k'; have hlt := qrLllPotential_adjSwap_lt_smul hR k hk hviol
  have hpos := qrLllPotential_pos hR; nlinarith

/-- Adjacent transposition `Equiv.swap k ⟨k.val + 1, hk⟩` if `k.val + 1 < n`, else `1`. -/
def adjSwapOfFin {n : ℕ} (k : Fin n) : Equiv.Perm (Fin n) :=
  if hk : k.val + 1 < n then Equiv.swap k ⟨k.val + 1, hk⟩ else 1

/-- Evaluation of `Matrix.adjSwapOfFin` when `k.val + 1 < n`. -/
@[simp] theorem adjSwapOfFin_of_lt {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    adjSwapOfFin k = Equiv.swap k ⟨k.val + 1, hk⟩ := by
  simp [adjSwapOfFin, hk]

/-- Product of adjacent transpositions along a trace list `ks : List (Fin n)`. -/
def prodAdjSwaps {n : ℕ} : List (Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | k :: ks => adjSwapOfFin k * prodAdjSwaps ks

/-- Empty trace evaluates to the identity permutation. -/
@[simp] theorem prodAdjSwaps_nil {n : ℕ} : prodAdjSwaps ([] : List (Fin n)) = 1 := by
  simp [prodAdjSwaps]

/-- Cons step for `Matrix.prodAdjSwaps`. -/
@[simp] theorem prodAdjSwaps_cons {n : ℕ} (k : Fin n) (ks : List (Fin n)) :
    prodAdjSwaps (k :: ks) = adjSwapOfFin k * prodAdjSwaps ks := by
  simp [prodAdjSwaps]

private def LLLStepTrace {n : ℕ} (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ → List (Fin n) → Prop
  | _, [] => True
  | Rcur, k :: ks =>
    ∃ hk : k.val + 1 < n,
      Rcur k ⟨k.val + 1, hk⟩ ^ 2 + Rcur ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * Rcur k k ^ 2 ∧
      LLLStepTrace δ (qrPermFactor Rcur (Equiv.swap k ⟨k.val + 1, hk⟩)) ks

private lemma lllStepTrace_getElem {n : ℕ} {δ : ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    {ks : List (Fin n)} (hR : R.IsUpperTriangularPosDiag) (htr : LLLStepTrace δ R ks)
    (m : ℕ) (hm : m < ks.length) :
    let k := ks[m]
    let Rcur := qrPermFactor R (prodAdjSwaps (ks.take m))
    ∃ hk : k.val + 1 < n,
      Rcur k ⟨k.val + 1, hk⟩ ^ 2 + Rcur ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * Rcur k k ^ 2 := by
  induction ks generalizing R m with
  | nil => simp at hm
  | cons k₀ ks ih =>
    obtain ⟨hk₀, hviol₀, htr'⟩ := htr
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, prodAdjSwaps, qrPermFactor_one hR]
      exact ⟨hk₀, hviol₀⟩
    | succ m' =>
      have hm' : m' < ks.length := Nat.lt_of_succ_lt_succ hm
      have hR₁ := qrPermFactor_isUpperTriangularPosDiag hR (Equiv.swap k₀ ⟨k₀.val + 1, hk₀⟩)
      have hih := ih hR₁ htr' m' hm'
      simp only [List.getElem_cons_succ, List.take_succ_cons, prodAdjSwaps, adjSwapOfFin,
        hk₀, ↓reduceDIte, ← qrPermFactor_mul hR]
      exact hih

private lemma lllPermLoop_measure_lt {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k + 1 < n)
    (hlov : ¬ δ * qrPermFactor R σ ⟨k, by omega⟩ ⟨k, by omega⟩ ^ 2 ≤
      qrPermFactor R σ ⟨k, by omega⟩ ⟨k + 1, hk⟩ ^ 2 +
      qrPermFactor R σ ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ ^ 2) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
      qrLllPotential (qrPermFactor R τ) <
        qrLllPotential (qrPermFactor R (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)))).card <
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
      qrLllPotential (qrPermFactor R τ) < qrLllPotential (qrPermFactor R σ))).card := by
  have hRcur := qrPermFactor_isUpperTriangularPosDiag hR σ
  have hpot : qrLllPotential (qrPermFactor R (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) <
      qrLllPotential (qrPermFactor R σ) := by
    rw [← qrPermFactor_mul hR σ]
    exact qrLllPotential_adjSwap_lt hRcur hδ1 ⟨k, by omega⟩ hk (lt_of_not_ge hlov)
  refine Finset.card_lt_card ⟨fun τ hτ ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; exact hτ.trans hpot
  · have hmem : σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ ∈
        Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
          qrLllPotential (qrPermFactor R τ) < qrLllPotential (qrPermFactor R σ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpot
    have hself := hsub hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl] at hself

private noncomputable def lllPermLoop {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) × List (Fin n) :=
  if hk : k + 1 < n then
    if hlov : δ * qrPermFactor R σ ⟨k, by omega⟩ ⟨k, by omega⟩ ^ 2 ≤
        qrPermFactor R σ ⟨k, by omega⟩ ⟨k + 1, hk⟩ ^ 2 +
        qrPermFactor R σ ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ ^ 2 then
      lllPermLoop R δ hR hδ0 hδ1 σ (k + 1)
    else
      let res := lllPermLoop R δ hR hδ0 hδ1
        (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) (k - 1)
      (res.1, ⟨k, by omega⟩ :: res.2)
  else
    (σ, [])
termination_by
  ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
    qrLllPotential (qrPermFactor R τ) < qrLllPotential (qrPermFactor R σ))).card, n - k)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (lllPermLoop_measure_lt hR hδ1 σ k hk hlov)

/-- Constructive LLL-P column-permutation reduction algorithm returning a permutation
`σ : Equiv.Perm (Fin n)` such that `Matrix.qrPermFactor R σ` is Lovász-reduced. -/
noncomputable def lllPermReduce {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : Equiv.Perm (Fin n) :=
  (lllPermLoop R δ hR hδ0 hδ1 1 0).1

/-- Execution trace of adjacent swap indices `k : Fin n` performed by `Matrix.lllPermReduce`. -/
noncomputable def lllPermTrace {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : List (Fin n) :=
  (lllPermLoop R δ hR hδ0 hδ1 1 0).2

private def LLLLoopPost {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (σ : Equiv.Perm (Fin n)) (res : Equiv.Perm (Fin n) × List (Fin n)) : Prop :=
  IsLovaszReduced δ (qrPermFactor R res.1) ∧
    res.1 = σ * prodAdjSwaps res.2 ∧
    LLLStepTrace δ (qrPermFactor R σ) res.2 ∧
    qrLllPotential (qrPermFactor R res.1) ≤ δ ^ res.2.length * qrLllPotential (qrPermFactor R σ) ∧
    (∀ i : Fin n,
      (∃ a : Fin n, qrPermFactor R σ a a ≤ qrPermFactor R res.1 i i) ∧
      (∃ b : Fin n, qrPermFactor R res.1 i i ≤ qrPermFactor R σ b b))

private lemma diag_bounds_adjSwap_step {n : ℕ} {R_in R_mid R_out : Matrix (Fin n) (Fin n) ℝ}
    {δ : ℝ} (hR_in : R_in.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1)
    (kFin : Fin n) (hk : kFin.val + 1 < n)
    (hviol : R_in kFin ⟨kFin.val + 1, hk⟩ ^ 2 +
      R_in ⟨kFin.val + 1, hk⟩ ⟨kFin.val + 1, hk⟩ ^ 2 < δ * R_in kFin kFin ^ 2)
    (hmid : R_mid = qrPermFactor R_in (Equiv.swap kFin ⟨kFin.val + 1, hk⟩))
    (hbounds : ∀ i : Fin n, (∃ a, R_mid a a ≤ R_out i i) ∧ (∃ b, R_out i i ≤ R_mid b b))
    (i : Fin n) :
    (∃ a, R_in a a ≤ R_out i i) ∧ (∃ b, R_out i i ≤ R_in b b) := by
  let k' : Fin n := ⟨kFin.val + 1, hk⟩
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hbounds i
  have hmin := min_diag_adjSwap_le hR_in hδ1 kFin hk hviol
  have hmax := max_diag_adjSwap_le hR_in hδ1 kFin hk hviol
  dsimp only at hmin hmax; rw [← hmid] at hmin hmax
  have hlo : ∀ c : Fin n, ∃ a : Fin n, R_in a a ≤ R_mid c c := by
    intro c
    by_cases hc : c = kFin
    · rw [hc]; rcases min_le_iff.mp (le_min_iff.mp hmin).1 with h1 | h2
      · exact ⟨kFin, h1⟩
      · exact ⟨k', h2⟩
    · by_cases hc' : c = k'
      · rw [hc']; rcases min_le_iff.mp (le_min_iff.mp hmin).2 with h1 | h2
        · exact ⟨kFin, h1⟩
        · exact ⟨k', h2⟩
      · exact ⟨c, by rw [hmid, qrPermFactor_adjSwap_diag_of_ne hR_in kFin hk hc hc']⟩
  have hhi : ∀ c : Fin n, ∃ b : Fin n, R_mid c c ≤ R_in b b := by
    intro c
    by_cases hc : c = kFin
    · rw [hc]; rcases le_max_iff.mp (max_le_iff.mp hmax).1 with h1 | h2
      · exact ⟨kFin, h1⟩
      · exact ⟨k', h2⟩
    · by_cases hc' : c = k'
      · rw [hc']; rcases le_max_iff.mp (max_le_iff.mp hmax).2 with h1 | h2
        · exact ⟨kFin, h1⟩
        · exact ⟨k', h2⟩
      · exact ⟨c, by rw [hmid, qrPermFactor_adjSwap_diag_of_ne hR_in kFin hk hc hc']⟩
  obtain ⟨a, ha⟩ := hlo a'; obtain ⟨b, hb⟩ := hhi b'
  exact ⟨⟨a, le_trans ha ha'⟩, ⟨b, le_trans hb' hb⟩⟩

private lemma lllPermLoop_spec {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hinv : ∀ (j : Fin n) (hj : j.val + 1 < n), j.val < k →
      δ * qrPermFactor R σ j j ^ 2 ≤
        qrPermFactor R σ j ⟨j.val + 1, hj⟩ ^ 2 +
        qrPermFactor R σ ⟨j.val + 1, hj⟩ ⟨j.val + 1, hj⟩ ^ 2) :
    LLLLoopPost R δ σ (lllPermLoop R δ hR hδ0 hδ1 σ k) := by
  unfold lllPermLoop
  split_ifs with hk hlov
  · exact lllPermLoop_spec R δ hR hδ0 hδ1 σ (k + 1) fun j hj hjk ↦ by
      by_cases hjk_eq : j.val = k
      · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk_eq; simp only [hj_eq]; exact hlov
      · exact hinv j hj (by omega)
  · have hRcur := qrPermFactor_isUpperTriangularPosDiag hR σ
    let kFin : Fin n := ⟨k, by omega⟩; let k' : Fin n := ⟨k + 1, hk⟩
    let σ' := σ * Equiv.swap kFin k'; have hkFin : kFin.val + 1 < n := hk
    have hviol : qrPermFactor R σ kFin k' ^ 2 + qrPermFactor R σ k' k' ^ 2 <
        δ * qrPermFactor R σ kFin kFin ^ 2 := lt_of_not_ge hlov
    have hmul_qr : qrPermFactor R σ' = qrPermFactor (qrPermFactor R σ) (Equiv.swap kFin k') :=
      (qrPermFactor_mul hR σ (Equiv.swap kFin k')).symm
    have hinv' : ∀ (j : Fin n) (hj : j.val + 1 < n), j.val < k - 1 →
        δ * qrPermFactor R σ' j j ^ 2 ≤
          qrPermFactor R σ' j ⟨j.val + 1, hj⟩ ^ 2 +
          qrPermFactor R σ' ⟨j.val + 1, hj⟩ ⟨j.val + 1, hj⟩ ^ 2 := by
      intro j hj hjk
      have hk_pos : 1 ≤ k := by omega
      have hne_of_lt : ∀ u : Fin n, u.val < k → u ≠ kFin ∧ u ≠ k' := fun u hu ↦
        ⟨fun h ↦ by have := congrArg Fin.val h; simp [kFin] at this; omega,
         fun h ↦ by have := congrArg Fin.val h; simp [k'] at this; omega⟩
      let j' : Fin n := ⟨j.val + 1, hj⟩
      obtain ⟨hj_ne_k, hj_ne_k'⟩ := hne_of_lt j (by omega)
      obtain ⟨hj'_ne_k, hj'_ne_k'⟩ := hne_of_lt j' (by simp [j']; omega)
      have hG := qrPermFactor_adjSwap_eq_givensReflect_mul hRcur kFin hkFin
      have hentry : ∀ u v : Fin n, u ≠ kFin → u ≠ k' → v ≠ kFin → v ≠ k' →
          qrPermFactor R σ' u v = qrPermFactor R σ u v := by
        intro u v huk huk' hvk hvk'
        rw [hmul_qr, hG, givensReflect_mul_apply_of_ne huk huk', mul_permMatrixHom_apply,
          Equiv.swap_apply_of_ne_of_ne hvk hvk']
      rw [hentry j j hj_ne_k hj_ne_k' hj_ne_k hj_ne_k',
        hentry j j' hj_ne_k hj_ne_k' hj'_ne_k hj'_ne_k',
        hentry j' j' hj'_ne_k hj'_ne_k' hj'_ne_k hj'_ne_k']
      exact hinv j hj (by omega)
    obtain ⟨ih_lov, ih_perm, ih_trace, ih_pot, ih_diag⟩ :=
      lllPermLoop_spec R δ hR hδ0 hδ1 σ' (k - 1) hinv'
    refine ⟨ih_lov, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [ih_perm, prodAdjSwaps, adjSwapOfFin]
      split_ifs
      · rw [mul_assoc]
      · exact absurd hkFin ‹_›
    · dsimp only; refine ⟨hkFin, hviol, ?_⟩; rwa [← hmul_qr]
    · dsimp only [List.length_cons]
      have hstep : qrLllPotential (qrPermFactor R σ') ≤ δ * qrLllPotential (qrPermFactor R σ) := by
        rw [hmul_qr]; exact (qrLllPotential_adjSwap_lt_smul hRcur kFin hkFin hviol).le
      calc qrLllPotential (qrPermFactor R (lllPermLoop R δ hR hδ0 hδ1 σ' (k - 1)).1)
          ≤ δ ^ (lllPermLoop R δ hR hδ0 hδ1 σ' (k - 1)).2.length *
              qrLllPotential (qrPermFactor R σ') := ih_pot
        _ ≤ δ ^ ((lllPermLoop R δ hR hδ0 hδ1 σ' (k - 1)).2.length + 1) *
              qrLllPotential (qrPermFactor R σ) := by
            rw [pow_succ, mul_assoc]
            exact mul_le_mul_of_nonneg_left hstep (pow_nonneg hδ0.le _)
    · exact diag_bounds_adjSwap_step hRcur hδ1 kFin hkFin hviol hmul_qr ih_diag
  · refine ⟨fun j hj ↦ hinv j hj (by omega), by simp [prodAdjSwaps], trivial, by simp,
      fun i ↦ ⟨⟨i, le_rfl⟩, ⟨i, le_rfl⟩⟩⟩
termination_by
  ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
    qrLllPotential (qrPermFactor R τ) < qrLllPotential (qrPermFactor R σ))).card, n - k)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (lllPermLoop_measure_lt hR hδ1 σ k hk hlov)

/-- **LLL-P correctness theorem**: the column-permuted QR factor produced by `Matrix.lllPermReduce`
satisfies the Lovász condition `Matrix.IsLovaszReduced δ`. -/
theorem isLovaszReduced_qrPermFactor_lllPermReduce {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsLovaszReduced δ (qrPermFactor R (lllPermReduce R δ hR hδ0 hδ1)) :=
  (lllPermLoop_spec R δ hR hδ0 hδ1 1 0 (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))).1

/-- Every diagonal entry of `qrPermFactor R (lllPermReduce R δ hR hδ0 hδ1)` is bounded below and
above by diagonal entries of the original matrix `R`. -/
theorem lllPermReduce_diag_bounds {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (i : Fin n) :
    (∃ a : Fin n, R a a ≤ qrPermFactor R (lllPermReduce R δ hR hδ0 hδ1) i i) ∧
      (∃ b : Fin n, qrPermFactor R (lllPermReduce R δ hR hδ0 hδ1) i i ≤ R b b) := by
  have h := (lllPermLoop_spec R δ hR hδ0 hδ1 1 0
    (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))).2.2.2.2 i
  dsimp only [lllPermReduce]; simpa only [qrPermFactor_one hR] using h

/-- Geometric LLL potential contraction along the execution trace. -/
theorem qrLllPotential_lllPermReduce_le_pow {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    qrLllPotential (qrPermFactor R (lllPermReduce R δ hR hδ0 hδ1)) ≤
      δ ^ (lllPermTrace R δ hR hδ0 hδ1).length * qrLllPotential R := by
  have h := (lllPermLoop_spec R δ hR hδ0 hδ1 1 0
    (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))).2.2.2.1
  dsimp only [lllPermReduce, lllPermTrace]; simpa only [qrPermFactor_one hR] using h

/-- Step-by-step execution trace specification for `Matrix.lllPermReduce` and
`Matrix.lllPermTrace`. -/
theorem lllPermTrace_spec {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hR : R.IsUpperTriangularPosDiag) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    lllPermReduce R δ hR hδ0 hδ1 = prodAdjSwaps (lllPermTrace R δ hR hδ0 hδ1) ∧
      (∀ (m : ℕ) (hm : m < (lllPermTrace R δ hR hδ0 hδ1).length),
        ∃ hk : (lllPermTrace R δ hR hδ0 hδ1)[m].val + 1 < n,
          qrPermFactor R (prodAdjSwaps ((lllPermTrace R δ hR hδ0 hδ1).take m))
              ((lllPermTrace R δ hR hδ0 hδ1)[m])
              ⟨(lllPermTrace R δ hR hδ0 hδ1)[m].val + 1, hk⟩ ^ 2 +
            qrPermFactor R (prodAdjSwaps ((lllPermTrace R δ hR hδ0 hδ1).take m))
              ⟨(lllPermTrace R δ hR hδ0 hδ1)[m].val + 1, hk⟩
              ⟨(lllPermTrace R δ hR hδ0 hδ1)[m].val + 1, hk⟩ ^ 2 <
            δ * qrPermFactor R (prodAdjSwaps ((lllPermTrace R δ hR hδ0 hδ1).take m))
              ((lllPermTrace R δ hR hδ0 hδ1)[m])
              ((lllPermTrace R δ hR hδ0 hδ1)[m]) ^ 2) ∧
      (lllPermTrace R δ hR hδ0 hδ1 = [] ↔ IsLovaszReduced δ R) ∧
      (lllPermTrace R δ hR hδ0 hδ1 = [] → lllPermReduce R δ hR hδ0 hδ1 = 1) := by
  have hspec := lllPermLoop_spec R δ hR hδ0 hδ1 1 0 (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))
  have hperm : lllPermReduce R δ hR hδ0 hδ1 = prodAdjSwaps (lllPermTrace R δ hR hδ0 hδ1) := by
    simpa [lllPermReduce, lllPermTrace] using hspec.2.1
  have htrace : LLLStepTrace δ R (lllPermTrace R δ hR hδ0 hδ1) := by
    simpa [lllPermTrace, qrPermFactor_one hR] using hspec.2.2.1
  have hnil_red : lllPermTrace R δ hR hδ0 hδ1 = [] → lllPermReduce R δ hR hδ0 hδ1 = 1 :=
    fun hnil ↦ by rw [hperm, hnil, prodAdjSwaps]
  refine ⟨hperm, fun m hm ↦ lllStepTrace_getElem hR htrace m hm,
    ⟨fun hnil ↦ ?_, fun hlov ↦ ?_⟩, hnil_red⟩
  · have hred := isLovaszReduced_qrPermFactor_lllPermReduce R δ hR hδ0 hδ1
    rwa [hnil_red hnil, qrPermFactor_one hR] at hred
  · cases htr : lllPermTrace R δ hR hδ0 hδ1 with
    | nil => rfl
    | cons k ks =>
      rw [htr] at htrace; obtain ⟨hk, hviol, _⟩ := htrace
      exact absurd (hlov k hk) (not_le_of_gt hviol)

end LovaszAndLLLP

/-! ### 2. Leading principal submatrix invariance and V-BLAST inverse-transpose norm theorem -/

section SubmatrixAndVBLAST

private lemma perm_castLE_lt {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, k ≤ i.val → σ i = i) (x : Fin k) :
    (σ (Fin.castLE hk x)).val < k := by
  by_contra hlt
  have hfix := hσ (σ (Fin.castLE hk x)) (Nat.not_lt.mp hlt)
  have hx := congrArg Fin.val (σ.injective hfix)
  rw [Fin.val_castLE] at hx; omega

private lemma perm_inv_fixes_ge {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, k ≤ i.val → σ i = i) (i : Fin n) (hi : k ≤ i.val) :
    σ⁻¹ i = i := by
  apply σ.injective; simp [Equiv.Perm.inv_def, hσ i hi]

/-- Restriction of a permutation `σ : Equiv.Perm (Fin n)` that fixes all `i` with `k ≤ i.val` to
a permutation on `Fin k` (for `k ≤ n`). -/
def restrictPerm {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, k ≤ i.val → σ i = i) : Equiv.Perm (Fin k) where
  toFun x := ⟨(σ (Fin.castLE hk x)).val, perm_castLE_lt hk σ hσ x⟩
  invFun x := ⟨(σ⁻¹ (Fin.castLE hk x)).val, perm_castLE_lt hk σ⁻¹ (perm_inv_fixes_ge σ hσ) x⟩
  left_inv x := by
    ext; change (σ⁻¹ (σ (Fin.castLE hk x))).val = x.val; simp [Equiv.Perm.inv_def]
  right_inv x := by
    ext; change (σ (σ⁻¹ (Fin.castLE hk x))).val = x.val; simp [Equiv.Perm.inv_def]

/-- Compatibility of `Matrix.restrictPerm` with `Fin.castLE`. -/
@[simp] theorem castLE_restrictPerm {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, k ≤ i.val → σ i = i) (x : Fin k) :
    Fin.castLE hk (restrictPerm hk σ hσ x) = σ (Fin.castLE hk x) := by ext; rfl

private lemma sum_fin_of_vanish_ge {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ)
    (hf : ∀ l : Fin n, ¬ l.val < k → f l = 0) :
    ∑ l : Fin n, f l = ∑ l₀ : Fin k, f (Fin.castLE hk l₀) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hk hab]
  · intro l _ hl; apply hf l; intro hlt
    exact hl (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma submatrix_isUpperTriangularPosDiag {n k : ℕ} (hk : k ≤ n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    (R.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsUpperTriangularPosDiag :=
  isUpperTriangularPosDiag_iff.mpr
    ⟨hR.isUpperTriangular.submatrix_of_strictMono (fun _ _ h ↦ h),
     fun i ↦ hR.diag_pos (Fin.castLE hk i)⟩

/-- **Leading principal submatrix invariance of column-permuted QR**: if `σ` fixes all indices
`i ≥ k`, then the `k × k` leading principal submatrix of `qrPermFactor R σ` equals
`qrPermFactor` of the `k × k` leading principal submatrix of `R`, and every diagonal entry at
`i ≥ k` equals `R i i`. -/
theorem submatrix_qrPermFactor_of_fixes_ge {n k : ℕ} (hk : k ≤ n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i : Fin n, k ≤ i.val → σ i = i) :
    (qrPermFactor R σ).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      qrPermFactor (R.submatrix (Fin.castLE hk) (Fin.castLE hk)) (restrictPerm hk σ hσ) ∧
    ∀ i : Fin n, k ≤ i.val → qrPermFactor R σ i i = R i i := by
  let R₀ := R.submatrix (Fin.castLE hk) (Fin.castLE hk)
  let σ₀ := restrictPerm hk σ hσ
  have hR₀ := submatrix_isUpperTriangularPosDiag hk hR
  let Q₀ := qrPermOrth R₀ σ₀; let R₀' := qrPermFactor R₀ σ₀
  have hQ₀ := qrPermOrth_mem_unitaryGroup R₀ σ₀
  have hR₀' := qrPermFactor_isUpperTriangularPosDiag hR₀ σ₀
  have hQR₀ := mul_permMatrixHom_eq_qrPermOrth_mul R₀ σ₀
  have hQ₀_orth := mul_transpose_self_of_mem_unitaryGroup hQ₀
  have hQ₀_orth' := transpose_mul_self_of_mem_unitaryGroup hQ₀
  let R₁₂ : Matrix (Fin k) (Fin n) ℝ := of fun i₀ j ↦ R (Fin.castLE hk i₀) j
  let Qext : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦
    if hi : i.val < k then
      if hj : j.val < k then Q₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
  let Rext : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦
    if hi : i.val < k then
      if hj : j.val < k then R₀' ⟨i.val, hi⟩ ⟨j.val, hj⟩ else (Q₀ᵀ * R₁₂) ⟨i.val, hi⟩ j
    else if hj : j.val < k then 0 else R i j
  have hQext_ll : ∀ {i j : Fin n} (hi : i.val < k) (hj : j.val < k),
      Qext i j = Q₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ := fun hi hj ↦ by
    dsimp only [Qext, of_apply]; simp only [hi, hj, ↓reduceDIte]
  have hQext_lr : ∀ {i j : Fin n} (hi : i.val < k) (hj : ¬ j.val < k),
      Qext i j = 0 := fun hi hj ↦ by
    dsimp only [Qext, of_apply]; simp only [hi, hj, ↓reduceDIte]
  have hQext_r : ∀ {i j : Fin n} (hi : ¬ i.val < k),
      Qext i j = if i = j then 1 else 0 := fun hi ↦ by
    dsimp only [Qext, of_apply]; simp only [hi, ↓reduceDIte]
  have hRext_ll : ∀ {i j : Fin n} (hi : i.val < k) (hj : j.val < k),
      Rext i j = R₀' ⟨i.val, hi⟩ ⟨j.val, hj⟩ := fun hi hj ↦ by
    dsimp only [Rext, of_apply]; simp only [hi, hj, ↓reduceDIte]
  have hRext_lr : ∀ {i j : Fin n} (hi : i.val < k) (hj : ¬ j.val < k),
      Rext i j = (Q₀ᵀ * R₁₂) ⟨i.val, hi⟩ j := fun hi hj ↦ by
    dsimp only [Rext, of_apply]; simp only [hi, hj, ↓reduceDIte]
  have hRext_rl : ∀ {i j : Fin n} (hi : ¬ i.val < k) (hj : j.val < k),
      Rext i j = 0 := fun hi hj ↦ by
    dsimp only [Rext, of_apply]; simp only [hi, hj, ↓reduceDIte]
  have hRext_rr : ∀ {i j : Fin n} (hi : ¬ i.val < k) (hj : ¬ j.val < k),
      Rext i j = R i j := fun hi hj ↦ by
    dsimp only [Rext, of_apply]; simp only [hi, hj, ↓reduceDIte]
  have hQext : Qext ∈ unitaryGroup (Fin n) ℝ := by
    rw [mem_unitaryGroup_iff', star_eq_transpose_real]
    ext i j; rw [Matrix.mul_apply]; simp only [transpose_apply]
    by_cases hi : i.val < k
    · rw [sum_fin_of_vanish_ge hk _ fun l hl ↦ by
        rw [hQext_r hl, ite_eq_right (fun h : l = i ↦ absurd (h ▸ hi) hl), zero_mul]]
      by_cases hj : j.val < k
      · have hsum : ∑ l₀ : Fin k, Qext (Fin.castLE hk l₀) i * Qext (Fin.castLE hk l₀) j =
            (Q₀ᵀ * Q₀) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
          rw [transpose_apply, hQext_ll l₀.isLt hi, hQext_ll l₀.isLt hj]; rfl
        rw [hsum, hQ₀_orth', Matrix.one_apply, Matrix.one_apply]
        simp [Fin.ext_iff]
      · rw [Matrix.one_apply_ne (fun h : i = j ↦ hj (h ▸ hi))]
        refine Finset.sum_eq_zero fun l₀ _ ↦ ?_; rw [hQext_lr l₀.isLt hj, mul_zero]
    · by_cases hj : j.val < k
      · rw [Matrix.one_apply_ne (fun h : i = j ↦ hi (h ▸ hj)),
          sum_fin_of_vanish_ge hk _ fun l hl ↦ by
            rw [hQext_r (j := j) hl, ite_eq_right (fun h : l = j ↦ hl (h ▸ hj)), mul_zero]]
        refine Finset.sum_eq_zero fun l₀ _ ↦ ?_; rw [hQext_lr l₀.isLt hi, zero_mul]
      · rw [Matrix.one_apply, Finset.sum_eq_single i]
        · simp [hQext_r hi]
        · intro l _ hli
          by_cases hl : l.val < k
          · rw [hQext_lr hl hi, zero_mul]
          · rw [hQext_r hl, ite_eq_right (fun h : l = i ↦ hli h), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
  have hRext : Rext.IsUpperTriangularPosDiag := by
    refine isUpperTriangularPosDiag_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i.val < k
      · have hj : j.val < k := lt_trans hji hi
        rw [hRext_ll hi hj]
        exact hR₀'.isUpperTriangular (Fin.lt_def.mpr hji)
      · by_cases hj : j.val < k
        · exact hRext_rl hi hj
        · rw [hRext_rr hi hj]; exact hR.isUpperTriangular hji
    · by_cases hi : i.val < k
      · rw [hRext_ll hi hi]; exact hR₀'.diag_pos ⟨i.val, hi⟩
      · rw [hRext_rr hi hi]; exact hR.diag_pos i
  have heq : R * permMatrixHom σ = Qext * Rext := by
    ext i j; rw [mul_permMatrixHom_apply, Matrix.mul_apply]
    by_cases hi : i.val < k
    · rw [sum_fin_of_vanish_ge hk _ fun l hl ↦ by rw [hQext_lr hi hl, zero_mul]]
      by_cases hj : j.val < k
      · let i₀ : Fin k := ⟨i.val, hi⟩; let j₀ : Fin k := ⟨j.val, hj⟩
        have hprod : ∑ l₀ : Fin k, Qext i (Fin.castLE hk l₀) * Rext (Fin.castLE hk l₀) j =
            (Q₀ * R₀') i₀ j₀ := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
          rw [hQext_ll hi l₀.isLt, hRext_ll l₀.isLt hj]; rfl
        rw [hprod, ← hQR₀, mul_permMatrixHom_apply]
        change R i (σ j) = R (Fin.castLE hk i₀) (Fin.castLE hk (σ₀ j₀))
        rw [castLE_restrictPerm]; rfl
      · have hprod : ∑ l₀ : Fin k, Qext i (Fin.castLE hk l₀) * Rext (Fin.castLE hk l₀) j =
            (Q₀ * (Q₀ᵀ * R₁₂)) ⟨i.val, hi⟩ j := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
          rw [hQext_ll hi l₀.isLt, hRext_lr l₀.isLt hj]; rfl
        rw [hσ j (Nat.not_lt.mp hj), hprod, ← Matrix.mul_assoc, hQ₀_orth, Matrix.one_mul]; rfl
    · rw [Finset.sum_eq_single i]
      · simp only [hQext_r hi, ↓reduceIte, one_mul]
        by_cases hj : j.val < k
        · rw [hRext_rl hi hj]; apply hR.isUpperTriangular
          have hσj_lt : (σ j).val < k := perm_castLE_lt hk σ hσ ⟨j.val, hj⟩
          change (σ j).val < i.val; omega
        · rw [hRext_rr hi hj, hσ j (Nat.not_lt.mp hj)]
      · intro l _ hli; rw [hQext_r hi, ite_eq_right (fun h ↦ absurd h hli.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
  have huniq := (qrPermFactor_unique hQext hRext heq).2.symm
  refine ⟨?_, fun i hik ↦ ?_⟩
  · ext i₀ j₀; rw [submatrix_apply, huniq, hRext_ll i₀.isLt j₀.isLt]; rfl
  · rw [huniq, hRext_rr (Nat.not_lt.mpr hik) (Nat.not_lt.mpr hik)]

/-- The inverse transpose `F = (R⁻¹)ᵀ` of an upper-triangular positive-diagonal matrix `R` is
lower triangular (`a < b → F a b = 0`) with diagonal entries `F a a = (R a a)⁻¹`. -/
theorem inv_transpose_isLowerTriangular {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) :
    (R⁻¹)ᵀ.IsLowerTriangular ∧ ∀ a : Fin n, (R⁻¹)ᵀ a a = (R a a)⁻¹ := by
  let _ : Invertible R := invertibleOfIsUnitDet R hR.isUnit_det
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [transpose_apply]; exact blockTriangular_inv_of_blockTriangular hR.isUpperTriangular hab
  · rw [transpose_apply]
    have hdiag : R⁻¹ a a * R a a = 1 :=
      inv_apply_diag_mul_of_isUpperTriangular hR.isUpperTriangular a
    exact mul_right_cancel₀ (hR.diag_pos a).ne'
      (hdiag.trans (inv_mul_cancel₀ (hR.diag_pos a).ne').symm)

/-- Inverse-transpose relation for column-permuted QR:
`((qrPermFactor R σ)⁻¹)ᵀ = (qrPermOrth R σ)ᵀ * ((R⁻¹)ᵀ * permMatrixHom σ)`. -/
theorem inv_transpose_qrPermFactor {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (σ : Equiv.Perm (Fin n)) :
    ((qrPermFactor R σ)⁻¹)ᵀ = (qrPermOrth R σ)ᵀ * ((R⁻¹)ᵀ * permMatrixHom σ) := by
  let Q := qrPermOrth R σ; let R' := qrPermFactor R σ
  let P : Matrix (Fin n) (Fin n) ℝ := permMatrixHom σ
  have hQ := qrPermOrth_mem_unitaryGroup R σ
  have hR' := qrPermFactor_isUpperTriangularPosDiag hR σ
  have hP := permMatrixHom_mem_unitaryGroup (n := Fin n) (R := ℝ) σ
  have hPQ : Rᵀ * Q = P * R'ᵀ := by
    have htr : Pᵀ * Rᵀ = R'ᵀ * Qᵀ := by
      simpa only [transpose_mul] using
        congrArg Matrix.transpose (mul_permMatrixHom_eq_qrPermOrth_mul R σ)
    calc Rᵀ * Q = P * (Pᵀ * Rᵀ) * Q := by
          rw [← Matrix.mul_assoc, mul_transpose_self_of_mem_unitaryGroup hP, Matrix.one_mul]
      _ = P * R'ᵀ := by
          rw [htr, Matrix.mul_assoc, Matrix.mul_assoc,
            transpose_mul_self_of_mem_unitaryGroup hQ, Matrix.mul_one]
  have hright : (Qᵀ * ((R⁻¹)ᵀ * P)) * R'ᵀ = 1 := by
    calc (Qᵀ * ((R⁻¹)ᵀ * P)) * R'ᵀ
        = Qᵀ * (((R⁻¹)ᵀ * Rᵀ) * Q) := by simp only [Matrix.mul_assoc, hPQ]
      _ = 1 := by
          rw [← transpose_mul, mul_nonsing_inv R hR.isUnit_det, transpose_one,
            Matrix.one_mul, transpose_mul_self_of_mem_unitaryGroup hQ]
  calc ((qrPermFactor R σ)⁻¹)ᵀ
      = (Qᵀ * ((R⁻¹)ᵀ * P)) * (R'ᵀ * (R'⁻¹)ᵀ) := by
        rw [← Matrix.mul_assoc, hright, Matrix.one_mul]
    _ = (qrPermOrth R σ)ᵀ * ((R⁻¹)ᵀ * permMatrixHom σ) := by
        rw [← transpose_mul, nonsing_inv_mul R' hR'.isUnit_det, transpose_one, Matrix.mul_one]

/-- Inverse-transpose relation specialized to a transposition `Equiv.swap j k`. -/
theorem inv_transpose_qrPermFactor_swap {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (j k : Fin n) :
    ((qrPermFactor R (Equiv.swap j k))⁻¹)ᵀ =
      (qrPermOrth R (Equiv.swap j k))ᵀ * ((R⁻¹)ᵀ * permMatrixHom (Equiv.swap j k)) :=
  inv_transpose_qrPermFactor hR (Equiv.swap j k)

private lemma submatrix_inv_of_isUpperTriangularPosDiag {n k : ℕ} (hk : k ≤ n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    (R.submatrix (Fin.castLE hk) (Fin.castLE hk))⁻¹ =
      (R⁻¹).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  have hR₀ := submatrix_isUpperTriangularPosDiag hk hR
  have hinv_tri : R⁻¹.IsUpperTriangular := hR.inv.isUpperTriangular
  have hmul : (R.submatrix (Fin.castLE hk) (Fin.castLE hk)) *
      (R⁻¹).submatrix (Fin.castLE hk) (Fin.castLE hk) = 1 := by
    ext i₀ j₀; rw [Matrix.mul_apply]
    have hsum := sum_fin_of_vanish_ge hk
      (fun l ↦ R (Fin.castLE hk i₀) l * R⁻¹ l (Fin.castLE hk j₀)) fun l hl ↦ by
        have hlt : Fin.castLE hk j₀ < l := by
          simp only [Fin.lt_def, Fin.val_castLE]; have := j₀.isLt; omega
        exact mul_eq_zero_of_right _ (hinv_tri hlt)
    change ∑ l₀ : Fin k, R (Fin.castLE hk i₀) (Fin.castLE hk l₀) *
      R⁻¹ (Fin.castLE hk l₀) (Fin.castLE hk j₀) = (1 : Matrix (Fin k) (Fin k) ℝ) i₀ j₀
    rw [← hsum, ← Matrix.mul_apply, mul_nonsing_inv R hR.isUnit_det, Matrix.one_apply,
      Matrix.one_apply]
    simp [Fin.ext_iff]
  rw [← Matrix.mul_one (R.submatrix _ _)⁻¹, ← hmul, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hR₀.isUnit_det, Matrix.one_mul]

private lemma qrPermFactor_swap_last_diag {m : ℕ} {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (j : Fin (m + 1)) :
    let k := Fin.last m
    let F := (R⁻¹)ᵀ
    qrPermFactor R (Equiv.swap j k) k k =
      (Real.sqrt (∑ i ∈ Finset.Icc j k, (F i j) ^ 2))⁻¹ := by
  intro k F
  let σ := Equiv.swap j k; let Q := qrPermOrth R σ; let R' := qrPermFactor R σ
  let F' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (R'⁻¹)ᵀ
  have hQ := qrPermOrth_mem_unitaryGroup R σ
  have hR' := qrPermFactor_isUpperTriangularPosDiag hR σ
  have hF_low : F.IsLowerTriangular ∧ ∀ a, F a a = (R a a)⁻¹ := inv_transpose_isLowerTriangular hR
  have hF'_low : F'.IsLowerTriangular ∧ ∀ a, F' a a = (R' a a)⁻¹ :=
    inv_transpose_isLowerTriangular hR'
  have hgram : F'ᵀ * F' =
      (F * permMatrixHom (R := ℝ) σ)ᵀ * (F * permMatrixHom (R := ℝ) σ) := by
    have hF'eq : F' = Qᵀ * (F * permMatrixHom (R := ℝ) σ) := inv_transpose_qrPermFactor_swap hR j k
    rw [hF'eq]
    calc ((Qᵀ * (F * permMatrixHom (R := ℝ) σ))ᵀ * (Qᵀ * (F * permMatrixHom (R := ℝ) σ)))
        = (F * permMatrixHom (R := ℝ) σ)ᵀ * (Q * Qᵀ) * (F * permMatrixHom (R := ℝ) σ) := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (F * permMatrixHom (R := ℝ) σ)ᵀ * (F * permMatrixHom (R := ℝ) σ) := by
            rw [mul_transpose_self_of_mem_unitaryGroup hQ, Matrix.mul_one]
  have hkk := congrFun (congrFun hgram k) k
  rw [Matrix.mul_apply, Matrix.mul_apply] at hkk
  have hlhs : ∑ i : Fin (m + 1), F'ᵀ k i * F' i k = ((R' k k)⁻¹) ^ 2 := by
    rw [Finset.sum_eq_single k]
    · rw [transpose_apply, hF'_low.2 k, sq]
    · intro i _ hik
      have hik' : i < k := lt_of_le_of_ne (Fin.le_last i) hik
      have h0 : F' i k = 0 := hF'_low.1 hik'
      rw [transpose_apply, h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hrhs : ∑ i : Fin (m + 1),
      (F * permMatrixHom (R := ℝ) σ)ᵀ k i * (F * permMatrixHom (R := ℝ) σ) i k =
      ∑ i ∈ Finset.Icc j k, (F i j) ^ 2 := by
    have hterm : ∀ i : Fin (m + 1),
        (F * permMatrixHom (R := ℝ) σ)ᵀ k i * (F * permMatrixHom (R := ℝ) σ) i k =
          (F i j) ^ 2 := fun i ↦ by rw [transpose_apply, mul_permMatrixHom_apply, sq]; simp [σ]
    simp_rw [hterm]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Icc j k))]
    · intro i _ hi; rw [Finset.mem_Icc, not_and_or] at hi
      rcases hi with hji | hik
      · have hij' : i < j := lt_of_not_ge hji
        rw [hF_low.1 hij', zero_pow (by decide : 2 ≠ 0)]
      · exact absurd (Fin.le_last i) hik
  have hsq : ((R' k k)⁻¹) ^ 2 = ∑ i ∈ Finset.Icc j k, (F i j) ^ 2 := by rw [← hlhs, hkk, hrhs]
  have hsqrt : (R' k k)⁻¹ = Real.sqrt (∑ i ∈ Finset.Icc j k, (F i j) ^ 2) := by
    rw [← hsq, Real.sqrt_sq (inv_nonneg.mpr (hR'.diag_pos k).le)]
  exact inv_eq_iff_eq_inv.mp hsqrt

/-- **V-BLAST inverse-transpose norm theorem**: for `j ≤ k` in `Fin n` and `R` upper triangular
with strictly positive diagonal, let `F := (R⁻¹)ᵀ`; then `0 < ∑ i ∈ Finset.Icc j k, (F i j) ^ 2`
and `qrPermFactor R (Equiv.swap j k) k k = (Real.sqrt (∑ i ∈ Finset.Icc j k, (F i j) ^ 2))⁻¹`. -/
theorem qrPermFactor_swap_diag_eq_inv_norm {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) {j k : Fin n} (hjk : j ≤ k) :
    let F := (R⁻¹)ᵀ
    0 < ∑ i ∈ Finset.Icc j k, (F i j) ^ 2 ∧
      qrPermFactor R (Equiv.swap j k) k k =
        (Real.sqrt (∑ i ∈ Finset.Icc j k, (F i j) ^ 2))⁻¹ := by
  intro F
  have hF_low := inv_transpose_isLowerTriangular hR
  refine ⟨lt_of_lt_of_le
    (by dsimp only [F]; rw [hF_low.2 j]; exact sq_pos_of_pos (inv_pos.mpr (hR.diag_pos j)))
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (F i j)) (Finset.mem_Icc.mpr ⟨le_rfl, hjk⟩)), ?_⟩
  let m := k.val + 1; have hm : m ≤ n := k.isLt
  let R₀ := R.submatrix (Fin.castLE hm) (Fin.castLE hm)
  have hR₀ := submatrix_isUpperTriangularPosDiag hm hR
  have hfix : ∀ i : Fin n, m ≤ i.val → Equiv.swap j k i = i := fun i him ↦ by
    dsimp only [m] at him
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by subst h; simp only [Fin.le_def] at hjk; omega)
      (fun h ↦ by have := congrArg Fin.val h; omega)
  let j₀ : Fin m := ⟨j.val, Nat.lt_succ_of_le hjk⟩; let k₀ : Fin m := Fin.last k.val
  have hk₀_eq : Fin.castLE hm k₀ = k := by ext; rfl
  have hj₀_eq : Fin.castLE hm j₀ = j := by ext; rfl
  have hσ₀ : restrictPerm hm (Equiv.swap j k) hfix = Equiv.swap j₀ k₀ := by
    refine Equiv.ext fun x ↦ Fin.castLE_injective hm ?_; rw [castLE_restrictPerm]
    rcases eq_or_ne x j₀ with rfl | hxj
    · rw [Equiv.swap_apply_left, hj₀_eq, Equiv.swap_apply_left, hk₀_eq]
    · rcases eq_or_ne x k₀ with rfl | hxk
      · rw [Equiv.swap_apply_right, hk₀_eq, Equiv.swap_apply_right, hj₀_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hxj (Fin.castLE_injective hm (h.trans hj₀_eq.symm)))
            (fun h ↦ hxk (Fin.castLE_injective hm (h.trans hk₀_eq.symm))),
          Equiv.swap_apply_of_ne_of_ne hxj hxk]
  have hsub := (submatrix_qrPermFactor_of_fixes_ge hm hR (Equiv.swap j k) hfix).1
  have hdiag : qrPermFactor R (Equiv.swap j k) k k = qrPermFactor R₀ (Equiv.swap j₀ k₀) k₀ k₀ := by
    simpa only [submatrix_apply, hk₀_eq, R₀, hσ₀] using congrFun (congrFun hsub k₀) k₀
  have hinv_sub : (R₀⁻¹)ᵀ = F.submatrix (Fin.castLE hm) (Fin.castLE hm) := by
    rw [submatrix_inv_of_isUpperTriangularPosDiag hm hR]; ext a b; rfl
  have himg : Finset.image (Fin.castLE hm) (Finset.Icc j₀ k₀) = Finset.Icc j k := by
    ext i; simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨i₀, ⟨hji₀, hi₀k⟩, heq⟩ ↦ heq ▸
        ⟨by simpa only [← hj₀_eq, Fin.castLE_le_castLE_iff] using hji₀,
         by simpa only [← hk₀_eq, Fin.castLE_le_castLE_iff] using hi₀k⟩,
      fun ⟨hji, hik⟩ ↦ ⟨⟨i.val, Nat.lt_succ_of_le hik⟩,
        ⟨by simpa only [Fin.le_def] using hji,
         by simpa only [Fin.le_def, k₀, Fin.val_last] using hik⟩, by ext; rfl⟩⟩
  have hsum_eq : ∑ i ∈ Finset.Icc j k, (F i j) ^ 2 =
      ∑ i₀ ∈ Finset.Icc j₀ k₀, (((R₀⁻¹)ᵀ) i₀ j₀) ^ 2 := by
    rw [← himg, Finset.sum_image fun _ _ _ _ hab ↦ Fin.castLE_injective hm hab]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [hinv_sub]; simp [hj₀_eq, F]
  rw [hdiag, hsum_eq]; exact qrPermFactor_swap_last_diag hR₀ j₀

end SubmatrixAndVBLAST

/-! ### 3. Concrete `Fin 2` witnesses -/

section FinTwoWitnesses

private lemma fin2_isUpperTriangularPosDiag {R : Matrix (Fin 2) (Fin 2) ℝ}
    (h10 : R 1 0 = 0) (h00 : 0 < R 0 0) (h11 : 0 < R 1 1) : R.IsUpperTriangularPosDiag := by
  refine isUpperTriangularPosDiag_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> assumption

/-- Positive witness for `Matrix.IsLovaszReduced`: the `2 × 2` identity matrix is upper
triangular with strictly positive diagonal and Lovász-reduced for `δ = 3 / 4`. -/
theorem exists_isLovaszReduced_fin_two :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.IsUpperTriangularPosDiag ∧ IsLovaszReduced (3 / 4) R := by
  refine ⟨1, isUpperTriangularPosDiag_one, fun k hk ↦ ?_⟩
  fin_cases k
  · norm_num
  · exact absurd hk (by decide)

/-- Negative witness for `Matrix.IsLovaszReduced`: `diag(2, 1)` is upper triangular with strictly
positive diagonal, yet fails the Lovász condition at `δ = 3 / 4`. -/
theorem exists_not_isLovaszReduced_fin_two :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.IsUpperTriangularPosDiag ∧ ¬ IsLovaszReduced (3 / 4) R := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨R, fin2_isUpperTriangularPosDiag (by simp [R]) (by simp [R]) (by simp [R]),
    fun hlov ↦ by have h0 := hlov 0 (by decide); norm_num [R] at h0⟩

/-- Concrete execution of `Matrix.lllPermReduce` and `Matrix.lllPermTrace` on `[[2, 1], [0, 1]]`
at `δ = 3 / 4`, performing one adjacent swap `[0]` to reach `Equiv.swap 0 1`. -/
theorem lllPermReduce_fin_two_example :
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 1)
    ∃ (hR : R.IsUpperTriangularPosDiag) (hδ0 : (0 : ℝ) < 3 / 4) (hδ1 : (3 / 4 : ℝ) ≤ 1),
      lllPermReduce R (3 / 4) hR hδ0 hδ1 = Equiv.swap 0 1 ∧
      lllPermTrace R (3 / 4) hR hδ0 hδ1 = [0] ∧
      IsLovaszReduced (3 / 4) (qrPermFactor R (lllPermReduce R (3 / 4) hR hδ0 hδ1)) := by
  intro R
  have hR := fin2_isUpperTriangularPosDiag (R := R) (by simp [R]) (by simp [R]) (by simp [R])
  have hδ0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hδ1 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hperm, hstep, hnil_iff, _⟩ := lllPermTrace_spec R (3 / 4 : ℝ) hR hδ0 hδ1
  have htr_ne : lllPermTrace R (3 / 4) hR hδ0 hδ1 ≠ [] := fun hnil ↦ by
    have h0 := hnil_iff.mp hnil 0 (by decide); norm_num [R] at h0
  cases htr : lllPermTrace R (3 / 4) hR hδ0 hδ1 with
  | nil => exact absurd htr htr_ne
  | cons k₀ ks =>
    have hk₀ : k₀ = 0 := by
      fin_cases k₀
      · rfl
      · have hs0 := hstep 0 (by simp [htr]); simp only [htr, List.getElem_cons_zero] at hs0
        obtain ⟨hk, _⟩ := hs0; exact absurd hk (by decide)
    subst hk₀
    let R' := qrPermFactor R (Equiv.swap 0 1)
    have hR'_lov : IsLovaszReduced (3 / 4) R' := by
      intro j hj; have hj0 : j = 0 := by fin_cases j <;> simp at hj ⊢
      subst hj0; have h1 : (⟨(0 : Fin 2).val + 1, hj⟩ : Fin 2) = 1 := rfl; rw [h1]
      have hsq1 := qrPermFactor_adjSwap_sq_left hR 0 hj
      have hsq2 := qrPermFactor_adjSwap_sq_sum_right hR 0 hj
      change R' 0 0 ^ 2 = R 0 1 ^ 2 + R 1 1 ^ 2 at hsq1
      change R' 0 1 ^ 2 + R' 1 1 ^ 2 = R 0 0 ^ 2 at hsq2
      have h00 : R 0 0 = 2 := by simp [R]
      have h01 : R 0 1 = 1 := by simp [R]
      have h11 : R 1 1 = 1 := by simp [R]
      rw [h01, h11] at hsq1; rw [h00] at hsq2; linarith
    have hks_nil : ks = [] := by
      cases hks : ks with
      | nil => rfl
      | cons k₁ ks' =>
        have hs1 := hstep 1 (by simp [htr, hks])
        simp only [htr, hks, List.getElem_cons_succ, List.getElem_cons_zero,
          List.take_succ_cons, List.take_zero, prodAdjSwaps, adjSwapOfFin,
          show (0 : Fin 2).val + 1 < 2 by decide, ↓reduceDIte, mul_one] at hs1
        obtain ⟨hk₁, hviol₁⟩ := hs1; exact absurd (hR'_lov k₁ hk₁) (not_le_of_gt hviol₁)
    subst hks_nil
    have hperm_eq : lllPermReduce R (3 / 4) hR hδ0 hδ1 = Equiv.swap 0 1 := by
      rw [hperm, htr]; simp [prodAdjSwaps, adjSwapOfFin]
    refine ⟨hR, hδ0, hδ1, hperm_eq, htr, ?_⟩; rw [hperm_eq]; exact hR'_lov

/-- Concrete V-BLAST inverse-transpose norm verification on `[[2, 3], [0, 4]]`, where both
`qrPermFactor R (Equiv.swap 0 1) 1 1` and `(√(∑ i ∈ Icc 0 1, ((R⁻¹)ᵀ i 0) ^ 2))⁻¹` equal `8 / 5`. -/
theorem qrPermFactor_swap_diag_fin_two_example :
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      of fun i j ↦ if i = 0 then (if j = 0 then 2 else 3) else (if j = 0 then 0 else 4)
    R.IsUpperTriangularPosDiag ∧
      qrPermFactor R (Equiv.swap 0 1) 1 1 = 8 / 5 ∧
      (Real.sqrt (∑ i ∈ Finset.Icc (0 : Fin 2) 1, ((R⁻¹)ᵀ i 0) ^ 2))⁻¹ = 8 / 5 := by
  intro R
  have hR := fin2_isUpperTriangularPosDiag (R := R) (by simp [R]) (by simp [R]) (by simp [R])
  have hdiag : qrPermFactor R (Equiv.swap 0 1) 1 1 = 8 / 5 := by
    have h := qrPermFactor_adjSwap_diag_right hR 0 (by decide)
    change qrPermFactor R (Equiv.swap 0 1) 1 1 =
      R 0 0 * R 1 1 / Real.sqrt (R 0 1 ^ 2 + R 1 1 ^ 2) at h
    have h00 : R 0 0 = 2 := by simp [R]
    have h01 : R 0 1 = 3 := by simp [R]
    have h11 : R 1 1 = 4 := by simp [R]
    rw [h00, h01, h11] at h
    have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
      rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at h; linarith
  have hinv := (qrPermFactor_swap_diag_eq_inv_norm hR (by decide : (0 : Fin 2) ≤ 1)).2
  exact ⟨hR, hdiag, hinv.symm.trans hdiag⟩

end FinTwoWitnesses

end Matrix
