module

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import PaperLib.Combinatorics.HadamardMatrix.Paley
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.OrthogonalArray.Strength
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Hadamard Equivalences, Extremal Strength-Three Parity Rigidity, and Paley Matrices

Combinatorial and linear-algebraic bridges between integer Hadamard matrices (`Matrix.IsHadamard`,
`ExistsHadamardMatrix`, `Matrix.HadamardConjecture`), saturated binary orthogonal arrays of
strengths `2` and `3`, extremal binary `OA(2n, n, 2, 3)` and linear `OA(2^M, 2^(M-1), 2, 3)` arrays,
and Sylvester / Paley quadratic-residue Hadamard constructions at small orders.

## Main declarations

- `Matrix.isHadamard_iff_mul_transpose`, `Matrix.isHadamard_iff_transpose_mul`,
  `Matrix.isHadamard_reindex_iff`, `Matrix.IsHadamard.mul_row_sign`,
  `Matrix.IsHadamard.mul_col_sign`, `ExistsHadamardMatrix`, `ExistsHadamardMatrix.mul`.
- `IsStrengthOA.derived`, `ExistsOA.derived`, `ExistsOA.existsHadamardMatrix_of_pred`,
  `existsHadamardMatrix_four_mul_iff_existsOA_two`,
  `existsHadamardMatrix_four_mul_iff_existsOA_three`, `existsOA_two_iff_existsOA_three_four_mul`.
- `OrthogonalArray.sylvesterHalfspaceOA`, `OrthogonalArray.isStrengthOA_sylvesterHalfspaceOA`,
  `OrthogonalArray.sylvesterOAGenerator`, `existsOA_two_pow_three`.
- `IsStrengthOA.hammingDist_mem_of_card_rows_eq_two_mul`,
  `IsStrengthOA.rowWeight_mod_two_eq`, `IsStrengthOA.rowWeight_zmod_two_mod_two_eq`,
  `IsStrengthOA.rowWeight_mod_two_eq_two_pow`, `exists_even_and_odd_rowWeight_oa_fin_eight`,
  `sum_row_eq_zero_of_isStrengthOA_three`, `sum_transpose_eq_zero_of_isStrengthOA_three`,
  `exists_linearMap_range_transpose_eq_of_isStrengthOA_three`.
- `Matrix.paleyMatrix`, `Matrix.isHadamard_paleyMatrix`,
  `existsHadamardMatrix_card_add_one_of_mod_four_eq_three`,
  `existsHadamardMatrix_four_mul_of_le_five`, `existsOA_two_and_three_of_mem_one_to_five`.

## References

* Fahim Rahim, Nicholas J. Cavenagh, *Row-column factorial designs with strength at least 2*,
  arXiv:2207.02397 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Integer Hadamard Matrix API, Parameter Existence, and Hadamard's Conjecture -/

namespace Matrix
open scoped Kronecker
section IntHadamard
variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ}
private lemma IsHadamard.entry_eq_one_or_neg_one (hH : H.IsHadamard) (i j : n) :
    H i j = 1 ∨ H i j = -1 := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)

private lemma IsHadamard.mul_transpose_eq (hH : H.IsHadamard) :
    H * H.transpose = (Fintype.card n : ℤ) • 1 := by simpa using hH.mul_conjTranspose

private lemma IsHadamard.transpose_mul_eq (hH : H.IsHadamard) :
    H.transpose * H = (Fintype.card n : ℤ) • 1 := by simpa using hH.conjTranspose_mul

private lemma IsHadamard.sum_mul_row_eq_zero (hH : H.IsHadamard) {i₁ i₂ : n} (hne : i₁ ≠ i₂) :
    ∑ j : n, H i₁ j * H i₂ j = 0 := by
  simpa [Matrix.mul_apply, hne] using congr($hH.mul_transpose_eq i₁ i₂)

private lemma IsHadamard.sum_mul_col_eq_zero (hH : H.IsHadamard) {j₁ j₂ : n} (hne : j₁ ≠ j₂) :
    ∑ i : n, H i j₁ * H i j₂ = 0 := by
  simpa [Matrix.mul_apply, hne] using congr($hH.transpose_mul_eq j₁ j₂)

/-- Row-orthogonality characterization of integer Hadamard matrices (`H * Hᵀ = |n| • 1`). -/
theorem isHadamard_iff_mul_transpose : H.IsHadamard ↔
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (Fintype.card n : ℤ) • 1 := by
  refine ⟨fun hH ↦ ⟨hH.entry_eq_one_or_neg_one, hH.mul_transpose_eq⟩, fun ⟨hpm, hmul⟩ ↦ ?_⟩
  have hentry := fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j)
  rcases isEmpty_or_nonempty n with _ | _
  · exact ⟨hentry, by ext i; exact isEmptyElim i, by ext i; exact isEmptyElim i⟩
  · exact IsHadamard.of_mul_conjTranspose hentry (by simpa using hmul)
      (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Column-orthogonality characterization of integer Hadamard matrices (`Hᵀ * H = |n| • 1`). -/
theorem isHadamard_iff_transpose_mul : H.IsHadamard ↔
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H.transpose * H = (Fintype.card n : ℤ) • 1 := by
  rw [← isHadamard_transpose_iff, isHadamard_iff_mul_transpose, transpose_transpose]
  exact and_congr_left' ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Reindexing rows and columns along equivalences `e₁, e₂ : n ≃ m` preserves `IsHadamard`. -/
theorem isHadamard_reindex_iff {m : Type*} [Fintype m] [DecidableEq m] (e₁ e₂ : n ≃ m) :
    (reindex e₁ e₂ H).IsHadamard ↔ H.IsHadamard := by
  rw [reindex_apply, isHadamard_submatrix_equiv_iff]

/-- Scaling each row `i` of an integer Hadamard matrix by `s i ∈ {1, -1}` preserves `IsHadamard`. -/
theorem IsHadamard.mul_row_sign (hH : H.IsHadamard) {s : n → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (Matrix.of fun i j ↦ s i * H i j).IsHadamard := by
  rw [isHadamard_iff_mul_transpose]; refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases hs i with hi | hi <;> rcases hH.entry_eq_one_or_neg_one i j with hij | hij <;>
      simp [hi, hij]
  · ext i₁ i₂; rw [Matrix.mul_apply]; by_cases h : i₁ = i₂
    · subst h; have hsq : ∀ j, (s i₁ * H i₁ j) * (s i₁ * H i₁ j) = 1 := fun j ↦ by
        rcases hs i₁ with hi | hi <;> rcases hH.entry_eq_one_or_neg_one i₁ j with hij | hij <;>
          simp [hi, hij]
      simp [hsq]
    · have hzero : ∑ j : n, (s i₁ * H i₁ j) * (s i₂ * H i₂ j) = 0 := by
        simp_rw [show ∀ j, (s i₁ * H i₁ j) * (s i₂ * H i₂ j) = (s i₁ * s i₂) * (H i₁ j * H i₂ j)
          from fun _ ↦ by ring, ← Finset.mul_sum, hH.sum_mul_row_eq_zero h, mul_zero]
      simp [hzero, h]

/-- Row sign-flip invariance of `Matrix.IsHadamard` for `s : n → ℤ` with `s i ∈ {1, -1}`. -/
theorem isHadamard_mul_row_sign_iff {s : n → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (Matrix.of fun i j ↦ s i * H i j).IsHadamard ↔ H.IsHadamard := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_row_sign hs⟩
  have hcancel : (Matrix.of fun i j ↦ s i * (Matrix.of fun i' j' ↦ s i' * H i' j') i j) = H := by
    ext i j; rcases hs i with hi | hi <;> simp [hi]
  rw [← hcancel]; exact h.mul_row_sign hs

/-- Scaling each column `j` of a Hadamard matrix by `s j ∈ {1, -1}` preserves `IsHadamard`. -/
theorem IsHadamard.mul_col_sign (hH : H.IsHadamard) {s : n → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    (Matrix.of fun i j ↦ H i j * s j).IsHadamard := by
  rw [← isHadamard_transpose_iff]
  have htr : (Matrix.of fun i j ↦ H i j * s j).transpose =
      Matrix.of fun j i ↦ s j * H.transpose j i := by ext j i; simp [mul_comm]
  rw [htr]; exact hH.transpose.mul_row_sign hs

/-- Column sign-flip invariance of `Matrix.IsHadamard` for `s : n → ℤ` with `s j ∈ {1, -1}`. -/
theorem isHadamard_mul_col_sign_iff {s : n → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    (Matrix.of fun i j ↦ H i j * s j).IsHadamard ↔ H.IsHadamard := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_col_sign hs⟩
  have hcancel : (Matrix.of fun i j ↦ (Matrix.of fun i' j' ↦ H i' j' * s j') i j * s j) = H := by
    ext i j; rcases hs j with hj | hj <;> simp [hj]
  rw [← hcancel]; exact h.mul_col_sign hs
end IntHadamard

/-- Parameter existence of an integer Hadamard matrix of order `n` on `Fin n`. -/
def ExistsHadamardMatrix (n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard

lemma existsHadamardMatrix_def (n : ℕ) :
    ExistsHadamardMatrix n = ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := rfl

@[simp, grind =] lemma existsHadamardMatrix_iff {n : ℕ} :
    ExistsHadamardMatrix n ↔ ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := Iff.rfl

/-- Equivalence between `ExistsHadamardMatrix n` and existence on any carrier `α` with `|α| = n`. -/
theorem existsHadamardMatrix_iff_of_card_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hα : Fintype.card α = n) : ExistsHadamardMatrix n ↔ ∃ H : Matrix α α ℤ, H.IsHadamard := by
  subst hα; let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨Matrix.reindex e.symm e.symm H, hH.reindex e.symm e.symm⟩,
    fun ⟨H, hH⟩ ↦ ⟨Matrix.reindex e e H, hH.reindex e e⟩⟩

/-- Any integer Hadamard matrix `H : Matrix α α ℤ` witnesses `ExistsHadamardMatrix |α|`. -/
theorem IsHadamard.existsHadamardMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℤ} (hH : H.IsHadamard) : ExistsHadamardMatrix (Fintype.card α) :=
  (existsHadamardMatrix_iff_of_card_eq rfl).mpr ⟨H, hH⟩

/-- Any integer Hadamard matrix on `α` with `|α| = n` witnesses `ExistsHadamardMatrix n`. -/
theorem IsHadamard.existsHadamardMatrix_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {H : Matrix α α ℤ} (hH : H.IsHadamard) (hα : Fintype.card α = n) :
    ExistsHadamardMatrix n := (existsHadamardMatrix_iff_of_card_eq hα).mpr ⟨H, hH⟩

namespace ExistsHadamardMatrix
open scoped Kronecker
/-- Kronecker product closure for `ExistsHadamardMatrix`: orders `m` and `n` give `m * n`. -/
theorem mul {m n : ℕ} (hm : ExistsHadamardMatrix m) (hn : ExistsHadamardMatrix n) :
    ExistsHadamardMatrix (m * n) := by
  obtain ⟨H₁, hH₁⟩ := hm; obtain ⟨H₂, hH₂⟩ := hn
  exact ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (H₁ ⊗ₖ H₂),
    (hH₁.kronecker hH₂).reindex finProdFinEquiv finProdFinEquiv⟩

/-- For any positive order `0 < n`, `ExistsHadamardMatrix n` implies `n = 1 ∨ n = 2 ∨ 4 ∣ n`. -/
theorem eq_one_or_two_or_four_dvd {n : ℕ} (hn : 0 < n) (h : ExistsHadamardMatrix n) :
    n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨H, hH⟩ := h; simpa using hH.card_eq_one_or_two_or_four_dvd Fintype.card_pos
end ExistsHadamardMatrix
/-- No integer Hadamard matrix exists of order `n > 2` when `4` does not divide `n`. -/
theorem not_existsHadamardMatrix_of_two_lt_of_not_four_dvd {n : ℕ} (hgt : 2 < n)
    (hdvd : ¬ 4 ∣ n) : ¬ ExistsHadamardMatrix n := fun h ↦ by
  rcases h.eq_one_or_two_or_four_dvd (by omega) with rfl | rfl | h4 <;> omega

/-- No integer Hadamard matrix of order `3` exists. -/
theorem not_existsHadamardMatrix_three : ¬ ExistsHadamardMatrix 3 :=
  not_existsHadamardMatrix_of_two_lt_of_not_four_dvd (by decide) (by decide)
end Matrix

/-! ### 2. Equivalence of Hadamard Matrices and Saturated Binary Orthogonal Arrays -/

namespace OrthogonalArray
open Matrix
section DerivedOA
private lemma card_subtype_ne_eq {C : Type*} [Fintype C] [DecidableEq C] (c₀ : C) :
    Fintype.card {c : C // c ≠ c₀} = Fintype.card C - 1 := by
  rw [Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun c : C ↦ c ≠ c₀) = Finset.univ.erase c₀ := by
    ext c; simp [eq_comm]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]

/-- Restricting a strength-`(t + 1)` array `B` to `{i // B i c₀ = s₀} × {c // c ≠ c₀}` gives `t`. -/
theorem IsStrengthOA.derived {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
    [DecidableEq C] [DecidableEq α] {t : ℕ} {B : R → C → α}
    (hB : IsStrengthOA (t + 1) B) (c₀ : C) (s₀ : α) :
    IsStrengthOA t (fun (r : {i : R // B i c₀ = s₀}) (c : {c : C // c ≠ c₀}) ↦ B r.val c.val) := by
  have hR₀_mul : Fintype.card {i : R // B i c₀ = s₀} * Fintype.card α = Fintype.card R := by
    rw [Fintype.card_subtype]; exact (hB.mono (Nat.succ_pos t)).card_filter_col_mul_eq c₀ s₀
  have hR₀_pos : 0 < Fintype.card {i : R // B i c₀ = s₀} := Nat.pos_of_ne_zero fun hzero ↦ by
    rw [hzero, zero_mul] at hR₀_mul; exact hB.card_rows_pos.ne hR₀_mul
  have ht_le : t ≤ Fintype.card {c : C // c ≠ c₀} := by
    rw [card_subtype_ne_eq]; have := hB.le_card_cols; omega
  refine ⟨hR₀_pos, hB.card_sym_pos, ht_le, fun e w ↦ ?_⟩
  let e' : Fin (t + 1) ↪ C := ⟨Fin.cons (α := fun _ ↦ C) c₀ (fun j ↦ (e j).val), by
    intro x y; refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
    exacts [fun _ ↦ rfl, fun j hj ↦ ((e j).property hj.symm).elim, fun i hi ↦
        ((e i).property hi).elim,
      fun i j hij ↦ congrArg Fin.succ (e.injective (Subtype.ext hij))]⟩
  have hfib : OrthogonalArray.subtupleFiberCount
      (fun (r : {i : R // B i c₀ = s₀}) (c : {c : C // c ≠ c₀}) ↦ B r.val c.val) e w =
      OrthogonalArray.subtupleFiberCount B e' (Fin.cons s₀ w) := by
    rw [OrthogonalArray.subtupleFiberCount_def, OrthogonalArray.subtupleFiberCount_def]
    exact Nat.card_congr ⟨fun ⟨⟨i, hi₀⟩, hi⟩ ↦ ⟨i, fun k ↦ Fin.cases hi₀ hi k⟩,
      fun ⟨i, hi⟩ ↦ ⟨⟨i, hi 0⟩, fun j ↦ hi j.succ⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [hfib]; refine Nat.eq_of_mul_eq_mul_right hB.card_sym_pos ?_
  rw [show OrthogonalArray.subtupleFiberCount B e' (Fin.cons s₀ w) * Fintype.card α ^ t *
      Fintype.card α = OrthogonalArray.subtupleFiberCount B e' (Fin.cons s₀ w) *
      Fintype.card α ^ (t + 1) by ring, hB.subtupleFiberCount_mul_pow, hR₀_mul]

/-- Derived-array parameter reduction: `ExistsOA N (k + 1) q (t + 1) → ExistsOA (N / q) k q t`. -/
theorem ExistsOA.derived {N k q t : ℕ} (h : ExistsOA N (k + 1) q (t + 1)) :
    ExistsOA (N / q) k q t := by
  have hq : 0 < q := h.pos_levels; obtain ⟨B, hB⟩ := h; let c₀ : Fin (k + 1) := 0
  let s₀ : Fin q := ⟨0, hq⟩
  have hR₀ : Fintype.card {i : Fin N // B i c₀ = s₀} = N / q := Nat.eq_div_of_mul_eq_left hq.ne'
    (by simpa [Fintype.card_subtype] using (hB.mono (Nat.succ_pos t)).card_filter_col_mul_eq c₀ s₀)
  have hC₀ : Fintype.card {c : Fin (k + 1) // c ≠ c₀} = k := by
    rw [card_subtype_ne_eq, Fintype.card_fin]; omega
  exact (hB.derived c₀ s₀).existsOA_of_card_eq hR₀ hC₀ (Fintype.card_fin q)
end DerivedOA

section BinarySignHelpers
private def oaSign (b : Fin 2) : ℤ := if b = 0 then 1 else -1

private def fin2OfSign (s : ℤ) : Fin 2 := if s = 1 then 0 else 1

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b; exacts [Or.inl rfl, Or.inr rfl]

private lemma zmod_two_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b; exacts [Or.inl rfl, Or.inr rfl]

private lemma oaSign_eq_one_or_neg_one (b : Fin 2) : oaSign b = 1 ∨ oaSign b = -1 := by
  fin_cases b <;> simp [oaSign]

private lemma oaSign_mul_self (b : Fin 2) : oaSign b * oaSign b = 1 := by fin_cases b <;> rfl

private lemma oaSign_fin2OfSign {s : ℤ} (hs : s = 1 ∨ s = -1) : oaSign (fin2OfSign s) = s := by
  rcases hs with rfl | rfl <;> rfl

private lemma ite_eq_two_eq_one_add_oaSign_mul (b w : Fin 2) :
    (if b = w then (2 : ℤ) else 0) = 1 + oaSign w * oaSign b := by
  fin_cases b <;> fin_cases w <;> rfl

private lemma oaSign_mul_eq_ite (b₁ b₂ : Fin 2) :
    oaSign b₁ * oaSign b₂ = 1 - if b₁ ≠ b₂ then (2 : ℤ) else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> rfl

private lemma oaSign_mul_cancel_left (a b c : ℤ) (ha : a * a = 1) : (a * b) * (a * c) = b * c := by
  linear_combination b * c * ha

private lemma expand_three_factors (a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    (1 + a₀ * b₀) * (1 + a₁ * b₁) * (1 + a₂ * b₂) = 1 + a₀ * b₀ + a₁ * b₁ + a₂ * b₂ +
      (a₀ * a₁) * (b₀ * b₁) + (a₀ * a₂) * (b₀ * b₂) + (a₁ * a₂) * (b₁ * b₂) +
      (a₀ * a₁ * a₂) * (b₀ * b₁ * b₂) := by ring

private lemma sum_ite_const_int {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (k : ℤ) :
    ∑ x : α, (if p x then k else 0) = ((Finset.univ.filter p).card : ℤ) * k := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma sum_oaSign_eq_zero_of_strength_one {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → Fin 2} (hA : IsStrengthOA 1 A) (c : C) : ∑ i : R, oaSign (A i c) = 0 := by
  have hfib : ((Finset.univ.filter (fun i : R ↦ A i c = 0)).card : ℤ) * 2 = Fintype.card R := by
    exact_mod_cast hA.card_filter_col_mul_eq c 0
  have hsum := sum_ite_const_int (fun i : R ↦ A i c = 0) 2
  simp_rw [ite_eq_two_eq_one_add_oaSign_mul _ 0, show oaSign 0 = 1 from rfl, one_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  linarith

private lemma sum_oaSign_mul_eq_zero_of_strength_two {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → Fin 2} (hA : IsStrengthOA 2 A) {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    ∑ i : R, oaSign (A i c₁) * oaSign (A i c₂) = 0 := by
  have hA₁ := hA.mono (by decide : 1 ≤ 2)
  have hfib : ((Finset.univ.filter (fun i : R ↦ A i c₁ = 0 ∧ A i c₂ = 0)).card : ℤ) * 4 =
      Fintype.card R := by exact_mod_cast hA.card_filter_pair_mul_eq hne 0 0
  have hsum := sum_ite_const_int (fun i : R ↦ A i c₁ = 0 ∧ A i c₂ = 0) 4
  have hpt : ∀ i : R, (if A i c₁ = 0 ∧ A i c₂ = 0 then (4 : ℤ) else 0) =
      1 + oaSign (A i c₁) + oaSign (A i c₂) + oaSign (A i c₁) * oaSign (A i c₂) := fun i ↦ by
    rcases fin_two_cases (A i c₁) with h1 | h1 <;> rcases fin_two_cases (A i c₂) with h2 | h2 <;>
      simp [h1, h2, oaSign]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_oaSign_eq_zero_of_strength_one hA₁] at hsum; linarith

private lemma sum_oaSign_triple_eq_zero_of_strength_three {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → Fin 2} (hA : IsStrengthOA 3 A) {c₁ c₂ c₃ : C}
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    ∑ i : R, oaSign (A i c₁) * oaSign (A i c₂) * oaSign (A i c₃) = 0 := by
  have hA₁ := hA.mono (by decide : 1 ≤ 3); have hA₂ := hA.mono (by decide : 2 ≤ 3)
  have hfib : ((Finset.univ.filter
      (fun i : R ↦ A i c₁ = 0 ∧ A i c₂ = 0 ∧ A i c₃ = 0)).card : ℤ) * 8 = Fintype.card R := by
    exact_mod_cast hA.card_filter_triple_mul_eq h₁₂ h₁₃ h₂₃ 0 0 0
  have hsum := sum_ite_const_int (fun i : R ↦ A i c₁ = 0 ∧ A i c₂ = 0 ∧ A i c₃ = 0) 8
  have hpt : ∀ i : R, (if A i c₁ = 0 ∧ A i c₂ = 0 ∧ A i c₃ = 0 then (8 : ℤ) else 0) =
      (1 + 1 * oaSign (A i c₁)) * (1 + 1 * oaSign (A i c₂)) * (1 + 1 * oaSign (A i c₃)) :=
    fun i ↦ by rcases fin_two_cases (A i c₁) with h1 | h1 <;>
      rcases fin_two_cases (A i c₂) with h2 | h2 <;>
      rcases fin_two_cases (A i c₃) with h3 | h3 <;> simp [h1, h2, h3, oaSign]
  simp_rw [hpt, expand_three_factors, one_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, sum_oaSign_eq_zero_of_strength_one hA₁,
    sum_oaSign_mul_eq_zero_of_strength_two hA₂ h₁₂, sum_oaSign_mul_eq_zero_of_strength_two hA₂ h₁₃,
    sum_oaSign_mul_eq_zero_of_strength_two hA₂ h₂₃] at hsum; linarith

private lemma hadamard_double_cube_add (e₀ e₁ e₂ s₀ s₁ s₂ : ℤ) :
    (1 + e₀ * s₀) * (1 + e₁ * s₁) * (1 + e₂ * s₂) +
        (1 + e₀ * -s₀) * (1 + e₁ * -s₁) * (1 + e₂ * -s₂) =
      2 + (2 * e₀ * e₁) * (s₀ * s₁) + (2 * e₀ * e₂) * (s₀ * s₂) + (2 * e₁ * e₂) * (s₁ * s₂) := by
  ring
end BinarySignHelpers

/-- Saturated `OA(N, N - 1, 2, 2)` arrays force `4 ≤ N`, `4 ∣ N`, and `ExistsHadamardMatrix N`. -/
theorem ExistsOA.existsHadamardMatrix_of_pred {N : ℕ} (h : ExistsOA N (N - 1) 2 2) :
    4 ≤ N ∧ 4 ∣ N ∧ ExistsHadamardMatrix N := by
  have hle : 2 ≤ N - 1 := h.le_degree; have hdvd : 4 ∣ N := by simpa using h.pow_dvd
  refine ⟨by omega, hdvd, ?_⟩; obtain ⟨A, hA⟩ := h; have hA₁ := hA.mono (by decide : 1 ≤ 2)
  let eCol : Fin N ≃ Option (Fin (N - 1)) := Fintype.equivOfCardEq (by simp; omega)
  let H : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j ↦
    match eCol j with | none => 1 | some c => oaSign (A i c)
  refine ⟨H, Matrix.isHadamard_iff_transpose_mul.mpr ⟨fun i j ↦ ?_, ?_⟩⟩
  · dsimp [H]; cases eCol j with
    | none => exact Or.inl rfl | some c => exact oaSign_eq_one_or_neg_one (A i c)
  · ext j₁ j₂; rw [Matrix.mul_apply]; by_cases hjj : j₁ = j₂
    · subst hjj; have hsq : ∀ i : Fin N, H i j₁ * H i j₁ = 1 := fun i ↦ by
        dsimp [H]; cases eCol j₁ with | none => rfl | some c => exact oaSign_mul_self (A i c)
      simp [hsq]
    · have he : eCol j₁ ≠ eCol j₂ := eCol.injective.ne hjj
      have hzero : ∑ i : Fin N, H i j₁ * H i j₂ = 0 := by
        dsimp [H]; rcases h₁ : eCol j₁ with _ | c₁ <;> rcases h₂ : eCol j₂ with _ | c₂
        · exact (he (h₁.trans h₂.symm)).elim
        · simpa using sum_oaSign_eq_zero_of_strength_one hA₁ c₂
        · simpa [mul_comm] using sum_oaSign_eq_zero_of_strength_one hA₁ c₁
        · exact sum_oaSign_mul_eq_zero_of_strength_two hA (fun hcc ↦ he (by rw [h₁, h₂, hcc]))
      simp [Matrix.transpose_apply, hzero, hjj]

private lemma existsOA_three_of_existsHadamardMatrix_four_mul {m : ℕ} (hm : 1 ≤ m)
    (h : ExistsHadamardMatrix (4 * m)) : ExistsOA (8 * m) (4 * m) 2 3 := by
  obtain ⟨H, hH⟩ := h; let B : Fin (4 * m) ⊕ Fin (4 * m) → Fin (4 * m) → Fin 2 := fun r c ↦
    match r with | Sum.inl i => fin2OfSign (H i c) | Sum.inr i => fin2OfSign (-H i c)
  have hsign_inl : ∀ i c, oaSign (B (Sum.inl i) c) = H i c :=
    fun i c ↦ oaSign_fin2OfSign (hH.entry_eq_one_or_neg_one i c)
  have hsign_inr : ∀ i c, oaSign (B (Sum.inr i) c) = -H i c :=
    fun i c ↦ oaSign_fin2OfSign (hH.neg.entry_eq_one_or_neg_one i c)
  have hB : IsStrengthOA 3 B := by
    refine ⟨by simp; omega, by decide, by simp; omega, fun e w ↦ ?_⟩
    rw [OrthogonalArray.subtupleFiberCount_eq_card_filter]
    have hpt : ∀ r : Fin (4 * m) ⊕ Fin (4 * m),
        (if ∀ j : Fin 3, B r (e j) = w j then (8 : ℤ) else 0) =
          (1 + oaSign (w 0) * oaSign (B r (e 0))) * (1 + oaSign (w 1) * oaSign (B r (e 1))) *
            (1 + oaSign (w 2) * oaSign (B r (e 2))) := fun r ↦ by
      simp only [Fin.forall_fin_succ, ← ite_eq_two_eq_one_add_oaSign_mul]
      by_cases ha : B r (e 0) = w 0 <;> by_cases hb : B r (e 1) = w 1 <;>
        by_cases hc : B r (e 2) = w 2 <;> simp [ha, hb, hc]
    have hsum_int : ((Finset.univ.filter
        (fun r : Fin (4 * m) ⊕ Fin (4 * m) ↦ ∀ j : Fin 3, B r (e j) = w j)).card : ℤ) * 8 =
        (8 * m : ℤ) := by
      rw [← sum_ite_const_int (fun r : Fin (4 * m) ⊕ Fin (4 * m) ↦ ∀ j : Fin 3, B r (e j) = w j) 8]
      simp_rw [hpt]; rw [Fintype.sum_sum_type]; simp_rw [hsign_inl, hsign_inr]
      rw [← Finset.sum_add_distrib]; simp_rw [hadamard_double_cube_add, Finset.sum_add_distrib,
        ← Finset.mul_sum, hH.sum_mul_col_eq_zero (e.injective.ne (by decide : (0 : Fin 3) ≠ 1)),
        hH.sum_mul_col_eq_zero (e.injective.ne (by decide : (0 : Fin 3) ≠ 2)),
        hH.sum_mul_col_eq_zero (e.injective.ne (by decide : (1 : Fin 3) ≠ 2))]; simp; ring
    have hnat : (Finset.univ.filter
        (fun r : Fin (4 * m) ⊕ Fin (4 * m) ↦ ∀ j : Fin 3, B r (e j) = w j)).card * 8 = 8 * m := by
      exact_mod_cast hsum_int
    simpa [show Fintype.card (Fin (4 * m) ⊕ Fin (4 * m)) = 8 * m by simp; omega] using hnat
  exact hB.existsOA_of_card_eq (by simp; omega) (by simp) (by simp)

private lemma existsOA_two_of_existsOA_three_four_mul {m : ℕ} (hm : 1 ≤ m)
    (h : ExistsOA (8 * m) (4 * m) 2 3) : ExistsOA (4 * m) (4 * m - 1) 2 2 := by
  have hk : (4 * m - 1) + 1 = 4 * m := by omega
  rw [← hk] at h; simpa [show 8 * m / 2 = 4 * m by omega] using h.derived

/-- For `1 ≤ m`, `ExistsHadamardMatrix (4 * m) ↔ ExistsOA (4 * m) (4 * m - 1) 2 2`. -/
theorem existsHadamardMatrix_four_mul_iff_existsOA_two {m : ℕ} (hm : 1 ≤ m) :
    ExistsHadamardMatrix (4 * m) ↔ ExistsOA (4 * m) (4 * m - 1) 2 2 :=
  ⟨fun h ↦ existsOA_two_of_existsOA_three_four_mul hm
    (existsOA_three_of_existsHadamardMatrix_four_mul hm h),
   fun h ↦ h.existsHadamardMatrix_of_pred.2.2⟩

/-- For `1 ≤ m`, `ExistsHadamardMatrix (4 * m) ↔ ExistsOA (8 * m) (4 * m) 2 3`. -/
theorem existsHadamardMatrix_four_mul_iff_existsOA_three {m : ℕ} (hm : 1 ≤ m) :
    ExistsHadamardMatrix (4 * m) ↔ ExistsOA (8 * m) (4 * m) 2 3 :=
  ⟨existsOA_three_of_existsHadamardMatrix_four_mul hm, fun h ↦
    (existsOA_two_of_existsOA_three_four_mul hm h).existsHadamardMatrix_of_pred.2.2⟩

/-- For `1 ≤ m`, `ExistsOA (4 * m) (4 * m - 1) 2 2 ↔ ExistsOA (8 * m) (4 * m) 2 3`. -/
theorem existsOA_two_iff_existsOA_three_four_mul {m : ℕ} (hm : 1 ≤ m) :
    ExistsOA (4 * m) (4 * m - 1) 2 2 ↔ ExistsOA (8 * m) (4 * m) 2 3 :=
  (existsHadamardMatrix_four_mul_iff_existsOA_two hm).symm.trans
    (existsHadamardMatrix_four_mul_iff_existsOA_three hm)
end OrthogonalArray

namespace Matrix
open OrthogonalArray
/-- Hadamard's conjecture holds iff `OA(4 * m, 4 * m - 1, 2, 2)` exists for every `m ≥ 1`. -/
theorem hadamardConjecture_iff_existsOA_two :
    HadamardConjecture ↔ ∀ m : ℕ, 1 ≤ m → ExistsOA (4 * m) (4 * m - 1) 2 2 := by
  rw [hadamardConjecture_iff]
  refine ⟨fun h m hm ↦ (existsHadamardMatrix_four_mul_iff_existsOA_two hm).mp (h m (by omega)),
    fun h m hm ↦
      (existsHadamardMatrix_four_mul_iff_existsOA_two (by omega)).mpr (h m (by omega))⟩

/-- Hadamard's conjecture holds iff `OA(8 * m, 4 * m, 2, 3)` exists for every `m ≥ 1`. -/
theorem hadamardConjecture_iff_existsOA_three :
    HadamardConjecture ↔ ∀ m : ℕ, 1 ≤ m → ExistsOA (8 * m) (4 * m) 2 3 := by
  rw [hadamardConjecture_iff]
  refine ⟨fun h m hm ↦ (existsHadamardMatrix_four_mul_iff_existsOA_three hm).mp (h m (by omega)),
    fun h m hm ↦
      (existsHadamardMatrix_four_mul_iff_existsOA_three (by omega)).mpr (h m (by omega))⟩
end Matrix

/-! ### 3. Extremal `OA(2n, n, 2, 3)` and Linear `OA(2^M, 2^(M-1), 2, 3)` Parity Rigidity -/

namespace OrthogonalArray
private def zmodSign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private lemma zmodSign_add (a b : ZMod 2) : zmodSign (a + b) = zmodSign a * zmodSign b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma ite_zmod_two (b w : ZMod 2) :
    (if b = w then (2 : ℤ) else 0) = 1 + zmodSign w * zmodSign b := by
  fin_cases b <;> fin_cases w <;> rfl

private lemma sum_zmodSign_dot {M : ℕ} {v : Fin M → ZMod 2} (hv : v ≠ 0) :
    ∑ x : Fin M → ZMod 2, zmodSign (∑ i, x i * v i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hv1 : v i₀ = 1 := (zmod_two_cases (v i₀)).resolve_left hi₀
  let δ : Fin M → ZMod 2 := Pi.single i₀ 1
  have hshift : ∀ x : Fin M → ZMod 2,
      zmodSign (∑ i, (x + δ) i * v i) = -zmodSign (∑ i, x i * v i) := fun x ↦ by
    have hsum : ∑ i, (x + δ) i * v i = (∑ i, x i * v i) + 1 := by
      simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, δ, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv1]
    rw [hsum, zmodSign_add]; dsimp [zmodSign]; ring
  have heq : (∑ x : Fin M → ZMod 2, zmodSign (∑ i, (x + δ) i * v i)) =
      ∑ x : Fin M → ZMod 2, zmodSign (∑ i, x i * v i) :=
    Equiv.sum_comp (Equiv.addRight δ) (fun x : Fin M → ZMod 2 ↦ zmodSign (∑ i, x i * v i))
  simp_rw [hshift, Finset.sum_neg_distrib] at heq; linarith

section SylvesterHalfspace
variable {M : ℕ} [NeZero M]
variable (M) in
/-- Sylvester halfspace array `(x, v) ↦ ∑ i, x i * v.1 i` for `v : Fin M → ZMod 2`, `v 0 = 1`. -/
def sylvesterHalfspaceOA (x : Fin M → ZMod 2) (v : {v : Fin M → ZMod 2 // v 0 = 1}) : ZMod 2 :=
  ∑ i : Fin M, x i * v.val i

variable (M) in
lemma sylvesterHalfspaceOA_def (x : Fin M → ZMod 2) (v : {v : Fin M → ZMod 2 // v 0 = 1}) :
    sylvesterHalfspaceOA M x v = ∑ i : Fin M, x i * v.val i := rfl

@[simp, grind =] lemma sylvesterHalfspaceOA_apply (x : Fin M → ZMod 2)
    (v : {v : Fin M → ZMod 2 // v 0 = 1}) :
    sylvesterHalfspaceOA M x v = ∑ i : Fin M, x i * v.val i := rfl

variable (M) in
/-- The affine halfspace `{v : Fin M → ZMod 2 // v 0 = 1}` has cardinality `2 ^ (M - 1)`. -/
theorem card_halfspace_zmod_two : Fintype.card {v : Fin M → ZMod 2 // v 0 = 1} = 2 ^ (M - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  let equiv : (Fin m → ZMod 2) ≃ {v : Fin (m + 1) → ZMod 2 // v 0 = 1} :=
    ⟨fun u ↦ ⟨Fin.cons 1 u, rfl⟩, fun v ↦ Fin.tail v.val, fun u ↦ by ext i; simp,
      fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        ext i; cases i using Fin.cases with | zero => simpa using hv.symm | succ _ => rfl⟩
  simpa using (Fintype.card_congr equiv).symm

/-- For `M ≥ 3`, `sylvesterHalfspaceOA M` is a strength-`3` binary orthogonal array. -/
theorem isStrengthOA_sylvesterHalfspaceOA (hM : 3 ≤ M) :
    IsStrengthOA 3 (sylvesterHalfspaceOA M) := by
  have hle : 3 ≤ Fintype.card {v : Fin M → ZMod 2 // v 0 = 1} := by
    rw [card_halfspace_zmod_two M]
    exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨Fintype.card_pos, by simp, hle, fun e w ↦ ?_⟩; rw [subtupleFiberCount_eq_card_filter]
  have hv1 : ∀ j : Fin 3, (e j).val ≠ 0 :=
      fun j h0 ↦ one_ne_zero ((e j).property.symm.trans (congrFun h0 0))
  have hv2 : ∀ {j₁ j₂ : Fin 3}, j₁ ≠ j₂ → (e j₁).val + (e j₂).val ≠ 0 := fun hne h0 ↦
    hne <| e.injective <| Subtype.ext <| funext fun i ↦ CharTwo.add_eq_zero.mp (congrFun h0 i)
  have hv3 : (e 0).val + (e 1).val + (e 2).val ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; simp only [Pi.add_apply, Pi.zero_apply, (e 0).property,
        (e 1).property, (e 2).property] at h
    exact absurd h (by decide)
  have hlhs : ∀ x : Fin M → ZMod 2,
      (if ∀ j : Fin 3, sylvesterHalfspaceOA M x (e j) = w j then (8 : ℤ) else 0) =
        (1 + zmodSign (w 0) * zmodSign (∑ i, x i * (e 0).val i)) *
          (1 + zmodSign (w 1) * zmodSign (∑ i, x i * (e 1).val i)) *
          (1 + zmodSign (w 2) * zmodSign (∑ i, x i * (e 2).val i)) := fun x ↦ by
    simp only [Fin.forall_fin_succ, sylvesterHalfspaceOA_apply, ← ite_zmod_two]
    by_cases ha : (∑ i, x i * (e 0).val i) = w 0 <;> by_cases hb : (∑ i, x i * (e 1).val i) =
        w 1 <;>
      by_cases hc : (∑ i, x i * (e 2).val i) = w 2 <;> simp [ha, hb, hc]
  have hmul : ∀ (u v : Fin M → ZMod 2) (x : Fin M → ZMod 2),
      zmodSign (∑ i, x i * u i) * zmodSign (∑ i, x i * v i) = zmodSign (∑ i, x i * (u + v) i) :=
    fun u v x ↦ by rw [← zmodSign_add, ← Finset.sum_add_distrib]; simp_rw [Pi.add_apply, mul_add]
  have hsum_int : ((Finset.univ.filter
      (fun x : Fin M → ZMod 2 ↦ ∀ j : Fin 3, sylvesterHalfspaceOA M x (e j) = w j)).card : ℤ) * 8 =
      Fintype.card (Fin M → ZMod 2) := by
    rw [← sum_ite_const_int]
    simp_rw [hlhs, expand_three_factors, hmul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_zmodSign_dot (hv1 _), sum_zmodSign_dot (hv2 (by decide : (0 : Fin 3) ≠ 1)),
      sum_zmodSign_dot (hv2 (by decide : (0 : Fin 3) ≠ 2)),
      sum_zmodSign_dot (hv2 (by decide : (1 : Fin 3) ≠ 2)), sum_zmodSign_dot hv3]; simp
  simpa using (by exact_mod_cast hsum_int :
    (Finset.univ.filter
      (fun x : Fin M → ZMod 2 ↦ ∀ j : Fin 3, sylvesterHalfspaceOA M x (e j) = w j)).card * 8 =
      Fintype.card (Fin M → ZMod 2))

variable (M) in
/-- Explicit `M × 2 ^ (M - 1)` generator matrix over `ZMod 2` enumerating `{v // v 0 = 1}`. -/
noncomputable def sylvesterOAGenerator : Matrix (Fin M) (Fin (2 ^ (M - 1))) (ZMod 2) :=
  Matrix.of fun i c ↦ ((@Fintype.equivOfCardEq {v : Fin M → ZMod 2 // v 0 = 1}
    (Fin (2 ^ (M - 1))) _ _ (by rw [card_halfspace_zmod_two M, Fintype.card_fin])).symm c).val i

variable (M) in
lemma sylvesterOAGenerator_def : sylvesterOAGenerator M = Matrix.of fun i c ↦
    ((@Fintype.equivOfCardEq {v : Fin M → ZMod 2 // v 0 = 1} (Fin (2 ^ (M - 1))) _ _
      (by rw [card_halfspace_zmod_two M, Fintype.card_fin])).symm c).val i := rfl

@[simp, grind =] lemma sylvesterOAGenerator_apply (i : Fin M) (c : Fin (2 ^ (M - 1))) :
    sylvesterOAGenerator M i c = ((@Fintype.equivOfCardEq {v : Fin M → ZMod 2 // v 0 = 1}
      (Fin (2 ^ (M -
          1))) _ _ (by rw [card_halfspace_zmod_two M, Fintype.card_fin])).symm c).val i :=
  rfl

/-- For `M ≥ 3`, `(x, c) ↦ Matrix.vecMul x (sylvesterOAGenerator M) c` has strength `3`. -/
theorem isStrengthOA_vecMul_sylvesterOAGenerator (hM : 3 ≤ M) :
    IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x (sylvesterOAGenerator M) c) := by
  let σC : Fin (2 ^ (M - 1)) ≃ {v : Fin M → ZMod 2 // v 0 = 1} :=
    (@Fintype.equivOfCardEq {v : Fin M → ZMod 2 // v 0 = 1} (Fin (2 ^ (M - 1))) _ _
      (by rw [card_halfspace_zmod_two M, Fintype.card_fin])).symm
  have heq : (fun x c ↦ Matrix.vecMul x (sylvesterOAGenerator M) c) =
      fun x c ↦ sylvesterHalfspaceOA M x (σC c) := by
    ext x c; simp [Matrix.vecMul, dotProduct, sylvesterOAGenerator_apply, σC]
  rw [heq]; exact (isStrengthOA_comp_col_equiv_iff σC).mpr
    (isStrengthOA_sylvesterHalfspaceOA hM)
end SylvesterHalfspace

/-- **Sylvester dyadic existence**: for `M ≥ 3`, `ExistsOA (2 ^ M) (2 ^ (M - 1)) 2 3` holds. -/
theorem existsOA_two_pow_three {M : ℕ} (hM : 3 ≤ M) : ExistsOA (2 ^ M) (2 ^ (M - 1)) 2 3 := by
  have : NeZero M := ⟨by omega⟩
  exact (isStrengthOA_vecMul_sylvesterOAGenerator hM).existsOA_of_card_eq
    (by simp) (by simp) (by simp)

namespace IsStrengthOA
section ExtremalHammingRigidity
variable {R C : Type*} [Fintype R] [Fintype C]
private lemma hammingDist_fin2_mem_of_card_rows_eq_two_mul {K : R → C → Fin 2}
    (hK : IsStrengthOA 3 K) (hRC : Fintype.card R = 2 * Fintype.card C) (i₁ i₂ : R) :
    Nat.card {c : C // K i₁ c ≠ K i₂ c} ∈ ({0, Fintype.card C / 2, Fintype.card C} : Set ℕ) := by
  classical
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; by_cases hii : i₁ = i₂
  · subst hii; exact Or.inl (by simp)
  · by_cases hall : ∀ c : C, K i₁ c ≠ K i₂ c
    · exact Or.inr (Or.inr <| by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card])
    · push Not at hall; obtain ⟨c₀, hc₀⟩ := hall
      have hK₁ := hK.mono (by decide : 1 ≤ 3); have hK₂ := hK.mono (by decide : 2 ≤ 3)
      let eU : R ≃ Bool × C := Fintype.equivOfCardEq (by simp [hRC])
      let rawRow : Bool × C → R → ℤ := fun p i ↦
        if p.1 then oaSign (K i c₀) * oaSign (K i p.2) else oaSign (K i p.2)
      have hraw_pm : ∀ p i, rawRow p i = 1 ∨ rawRow p i = -1 := fun ⟨b, c⟩ i ↦ by
        cases b
        · exact oaSign_eq_one_or_neg_one (K i c)
        · rcases oaSign_eq_one_or_neg_one (K i c₀) with h0 | h0 <;>
            rcases oaSign_eq_one_or_neg_one (K i c) with hc | hc <;> simp [rawRow, h0, hc]
      have hcross : ∀ c₁ c₂ : C,
          ∑ i : R, oaSign (K i c₁) * (oaSign (K i c₀) * oaSign (K i c₂)) = 0 := fun c₁ c₂ ↦ by
        by_cases h10 : c₁ = c₀
        · subst h10; simp_rw [← mul_assoc, oaSign_mul_self, one_mul]
          exact sum_oaSign_eq_zero_of_strength_one hK₁ c₂
        · by_cases h12 : c₁ = c₂
          · subst h12; simp_rw [mul_left_comm, oaSign_mul_self, mul_one]
            exact sum_oaSign_eq_zero_of_strength_one hK₁ c₀
          · by_cases h20 : c₂ = c₀
            · subst h20; simp_rw [oaSign_mul_self, mul_one]
              exact sum_oaSign_eq_zero_of_strength_one hK₁ c₁
            · simp_rw [← mul_assoc]
              exact sum_oaSign_triple_eq_zero_of_strength_three hK h10 h12 (Ne.symm h20)
      have hraw_orth : ∀ {p₁ p₂}, p₁ ≠ p₂ → ∑ i : R, rawRow p₁ i * rawRow p₂ i = 0 := by
        rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ hne; cases b₁ <;> cases b₂
        · exact sum_oaSign_mul_eq_zero_of_strength_two hK₂ (fun h ↦ hne (congrArg _ h))
        · exact hcross c₁ c₂
        · simpa [rawRow, mul_comm] using hcross c₂ c₁
        · dsimp [rawRow]; simp_rw [fun i ↦ oaSign_mul_cancel_left (oaSign (K i c₀))
            (oaSign (K i c₁)) (oaSign (K i c₂)) (oaSign_mul_self (K i c₀))]
          exact sum_oaSign_mul_eq_zero_of_strength_two hK₂ (fun h ↦ hne (congrArg _ h))
      let B : Matrix R R ℤ := Matrix.of fun r i ↦ rawRow (eU r) i
      have hB : B.IsHadamard := Matrix.isHadamard_iff_mul_transpose.mpr
        ⟨fun r i ↦ hraw_pm (eU r) i, by
          ext r₁ r₂; rw [Matrix.mul_apply]; by_cases hrr : r₁ = r₂
          · subst hrr; have hsq : ∀ i : R, B r₁ i * B r₁ i = 1 := fun i ↦ by
              rcases hraw_pm (eU r₁) i with h | h <;> simp [B, h]
            simp [hsq]
          · simp [B, Matrix.transpose_apply, hraw_orth (eU.injective.ne hrr), hrr]⟩
      have hcol_orth : ∑ p : Bool × C, rawRow p i₁ * rawRow p i₂ = 0 :=
        (Equiv.sum_comp eU (fun p ↦ rawRow p i₁ * rawRow p i₂)).symm.trans
          (hB.sum_mul_col_eq_zero hii)
      rw [Fintype.sum_prod_type, Fintype.sum_bool] at hcol_orth
      have htrue_sum : ∑ c : C, rawRow (true, c) i₁ * rawRow (true, c) i₂ =
          ∑ c : C, oaSign (K i₁ c) * oaSign (K i₂ c) := Finset.sum_congr rfl fun c _ ↦ by
        dsimp [rawRow]; rw [hc₀]; exact oaSign_mul_cancel_left _ _ _ (oaSign_mul_self (K i₂ c₀))
      dsimp [rawRow] at hcol_orth htrue_sum; rw [htrue_sum] at hcol_orth
      have hS_zero : ∑ c : C, oaSign (K i₁ c) * oaSign (K i₂ c) = 0 := by linarith
      have hd_card : (Finset.univ.filter (fun c : C ↦ K i₁ c ≠ K i₂ c)).card =
          Nat.card {c : C // K i₁ c ≠ K i₂ c} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hS_dist : ∑ c : C, oaSign (K i₁ c) * oaSign (K i₂ c) =
          (Fintype.card C : ℤ) - 2 * (Nat.card {c : C // K i₁ c ≠ K i₂ c} : ℤ) := by
        simp_rw [oaSign_mul_eq_ite]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          sum_ite_const_int (fun c : C ↦ K i₁ c ≠ K i₂ c) 2, hd_card, mul_comm]
      have hint : 2 * (Nat.card {c : C // K i₁ c ≠ K i₂ c} : ℤ) = Fintype.card C := by linarith
      have htwo_mul : 2 * Nat.card {c : C // K i₁ c ≠ K i₂ c} = Fintype.card C := by
        exact_mod_cast hint
      exact Or.inr (Or.inl (by omega))

section TwoSymbolAlphabet
variable {α : Type*} [Fintype α] {K : R → C → α}
/-- In any binary strength-`3` array `K : R → C → α` (`|α| = 2`, `|R| = 2 * |C|`), `4 ∣ |C|`. -/
theorem four_dvd_card_cols_of_card_rows_eq_two_mul (hK : IsStrengthOA 3 K)
    (hα : Fintype.card α = 2) (hRC : Fintype.card R = 2 * Fintype.card C) : 4 ∣ Fintype.card C := by
  have hdvd : 8 ∣ 2 * Fintype.card C := by have h := hK.dvd_card_rows; rwa [hα, hRC] at h
  omega

/-- Run-pair Hamming distances of an extremal binary strength-`3` array lie in `{0, |C|/2, |C|}`. -/
theorem hammingDist_mem_of_card_rows_eq_two_mul (hK : IsStrengthOA 3 K)
    (hα : Fintype.card α = 2) (hRC : Fintype.card R = 2 * Fintype.card C) (i₁ i₂ : R) :
    Nat.card {c : C // K i₁ c ≠ K i₂ c} ∈ ({0, Fintype.card C / 2, Fintype.card C} : Set ℕ) := by
  let eα : α ≃ Fin 2 := Fintype.equivOfCardEq (by simp [hα])
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ (eα.injective.ne_iff (x := K i₁ c)).symm)]
  exact hammingDist_fin2_mem_of_card_rows_eq_two_mul
    ((isStrengthOA_comp_sym_equiv_iff eα).mpr hK) hRC i₁ i₂

/-- Extremal binary strength-`3` arrays (`|α| = 2`, `|R| = 2 * |C|`) have even Hamming distances. -/
theorem even_hammingDist_of_card_rows_eq_two_mul (hK : IsStrengthOA 3 K)
    (hα : Fintype.card α = 2) (hRC : Fintype.card R = 2 * Fintype.card C) (i₁ i₂ : R) :
    Even (Nat.card {c : C // K i₁ c ≠ K i₂ c}) := by
  obtain ⟨m, hm⟩ := hK.four_dvd_card_cols_of_card_rows_eq_two_mul hα hRC
  have hmem := hK.hammingDist_mem_of_card_rows_eq_two_mul hα hRC i₁ i₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h0 | hhalf | hfull
  exacts [h0 ▸ ⟨0, rfl⟩, hhalf ▸ ⟨m, by omega⟩, hfull ▸ ⟨2 * m, by omega⟩]
end TwoSymbolAlphabet
/-- Row-weight parity constancy (`Fin 2`) for strength-`3` arrays with `|R| = 2 * |C|`. -/
theorem rowWeight_mod_two_eq {K : R → C → Fin 2} (hK : IsStrengthOA 3 K)
    (hRC : Fintype.card R = 2 * Fintype.card C) (i₁ i₂ : R) :
    Nat.card {c : C // K i₁ c = 1} % 2 = Nat.card {c : C // K i₂ c = 1} % 2 := by
  classical
  obtain ⟨m, hm⟩ := hK.even_hammingDist_of_card_rows_eq_two_mul (Fintype.card_fin 2) hRC i₁ i₂
  let A₁ := Finset.univ.filter (fun c ↦ K i₁ c = 1)
  let A₂ := Finset.univ.filter (fun c ↦ K i₂ c = 1)
  let D := Finset.univ.filter (fun c ↦ K i₁ c ≠ K i₂ c)
  have hD : D.card = m + m := by simpa [D, Nat.card_eq_fintype_card, Fintype.card_subtype] using hm
  have hpt : ∀ c : C, (if c ∈ A₁ then 1 else 0) + (if c ∈ A₂ then 1 else 0) =
      (if c ∈ A₁ ∩ A₂ then 1 else 0) + (if c ∈ A₁ ∩ A₂ then 1 else 0) +
        (if c ∈ D then 1 else 0) := fun c ↦ by
    simp only [A₁, A₂, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin_two_cases (K i₁ c) with h1 | h1 <;>
      rcases fin_two_cases (K i₂ c) with h2 | h2 <;> simp [h1, h2]
  have hsum : A₁.card + A₂.card = (A₁ ∩ A₂).card + (A₁ ∩ A₂).card + D.card := by
    simpa only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Nat.cast_id] using Finset.sum_congr (s₁ := Finset.univ) rfl fun c _ ↦ hpt c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]; change A₁.card % 2 = A₂.card % 2; omega

/-- Every strength-`3` array `K : R → C → Fin 2` (`|R| = 2 * |C|`) has all-even or all-odd rows. -/
theorem forall_even_rowWeight_or_forall_odd_rowWeight {K : R → C → Fin 2}
    (hK : IsStrengthOA 3 K) (hRC : Fintype.card R = 2 * Fintype.card C) :
    (∀ i : R, Even (Nat.card {c : C // K i c = 1})) ∨
      (∀ i : R, Odd (Nat.card {c : C // K i c = 1})) := by
  obtain ⟨i₀⟩ := hK.nonempty_rows
  rcases Nat.even_or_odd (Nat.card {c : C // K i₀ c = 1}) with hev | hodd
  · exact Or.inl fun i ↦ Nat.even_iff.mpr ((hK.rowWeight_mod_two_eq hRC i i₀).trans
      (Nat.even_iff.mp hev))
  · exact Or.inr fun i ↦ Nat.odd_iff.mpr ((hK.rowWeight_mod_two_eq hRC i i₀).trans
      (Nat.odd_iff.mp hodd))

/-- **Row-weight parity constancy (`ZMod 2`)** for strength-`3` arrays with `|R| = 2 * |C|`. -/
theorem rowWeight_zmod_two_mod_two_eq {K : R → C → ZMod 2} (hK : IsStrengthOA 3 K)
    (hRC : Fintype.card R = 2 * Fintype.card C) (i₁ i₂ : R) :
    Nat.card {c : C // K i₁ c = 1} % 2 = Nat.card {c : C // K i₂ c = 1} % 2 :=
  rowWeight_mod_two_eq (K := K) hK hRC i₁ i₂
end ExtremalHammingRigidity
/-- Dyadic row-weight parity constancy (`M ≥ 3`) on `Fin (2 ^ M) × Fin (2 ^ (M - 1))`. -/
theorem rowWeight_mod_two_eq_two_pow {M : ℕ} (hM : 3 ≤ M)
    {K : Fin (2 ^ M) → Fin (2 ^ (M - 1)) → Fin 2} (hK : IsStrengthOA 3 K)
    (i₁ i₂ : Fin (2 ^ M)) :
    Nat.card {c : Fin (2 ^ (M - 1)) // K i₁ c = 1} % 2 =
      Nat.card {c : Fin (2 ^ (M - 1)) // K i₂ c = 1} % 2 := by
  refine hK.rowWeight_mod_two_eq ?_ i₁ i₂
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, by omega⟩; simp [pow_succ']
end IsStrengthOA
/-- Extremal `OA(8, 4, 2, 3)` witnesses realizing both the all-even and all-odd weight branches. -/
theorem exists_even_and_odd_rowWeight_oa_fin_eight :
    (∃ K : Fin 8 → Fin 4 → Fin 2, IsStrengthOA 3 K ∧
      ∀ i : Fin 8, Even (Nat.card {c : Fin 4 // K i c = 1})) ∧
    (∃ K : Fin 8 → Fin 4 → Fin 2, IsStrengthOA 3 K ∧
      ∀ i : Fin 8, Odd (Nat.card {c : Fin 4 // K i c = 1})) := by
  obtain ⟨K_raw, hK_raw⟩ := existsOA_two_pow_three (M := 3) le_rfl
  let K₀ : Fin 8 → Fin 4 → Fin 2 := fun i c ↦ K_raw i c + (-K_raw 0 c)
  have hK₀ : IsStrengthOA 3 K₀ := hK_raw.add_right (fun c ↦ -K_raw 0 c)
  have h0_zero : ∀ c : Fin 4, K₀ 0 c = 0 := fun c ↦ add_neg_cancel (K_raw 0 c)
  let K₁ : Fin 8 → Fin 4 → Fin 2 := fun i c ↦ K₀ i c + if c = 0 then 1 else 0
  have hK₁ : IsStrengthOA 3 K₁ := hK₀.add_right (fun c ↦ if c = 0 then 1 else 0)
  refine ⟨⟨K₀, hK₀, fun i ↦ ?_⟩, ⟨K₁, hK₁, fun i ↦ ?_⟩⟩
  · have h0 : Nat.card {c : Fin 4 // K₀ 0 c = 1} = 0 := by simp [h0_zero]
    rw [Nat.even_iff, hK₀.rowWeight_mod_two_eq (by decide) i 0, h0]
  · have h1 : Nat.card {c : Fin 4 // K₁ 0 c = 1} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter (fun c : Fin 4 ↦ K₁ 0 c = 1)) = {0} := by
        ext c; fin_cases c <;> simp [K₁, h0_zero]
      rw [hfilt]; rfl
    rw [Nat.odd_iff, hK₁.rowWeight_mod_two_eq (by decide) i 0, h1]

section LinearDyadicRigidity
private lemma card_fin_two_pow_eq_two_mul {M : ℕ} (hM : 3 ≤ M) :
    Fintype.card (Fin M → ZMod 2) = 2 * Fintype.card (Fin (2 ^ (M - 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, by omega⟩
  simp [pow_succ']

private lemma vec_add_self_zmod_two {α : Type*} (u : α → ZMod 2) : u + u = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (u i)

section MatrixVar
variable {M : ℕ} {A : Matrix (Fin M) (Fin (2 ^ (M - 1))) (ZMod 2)}
/-- Codewords `Matrix.vecMul x A` of a linear `OA(2 ^ M, 2 ^ (M - 1), 2, 3)` (`M ≥ 3`) are even. -/
theorem even_card_vecMul_eq_one_of_isStrengthOA_three (hM : 3 ≤ M)
    (hA : IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x A c)) (x : Fin M → ZMod 2) :
    Even (Nat.card {c : Fin (2 ^ (M - 1)) // Matrix.vecMul x A c = 1}) := by
  have hmod := hA.rowWeight_zmod_two_mod_two_eq (card_fin_two_pow_eq_two_mul hM) x 0
  have hzero : Nat.card {c : Fin (2 ^ (M - 1)) // Matrix.vecMul (0 : Fin M → ZMod 2) A c = 1} =
      0 := by simp
  rw [Nat.even_iff, hmod, hzero]

/-- Every row `A i` of a generator for `OA(2 ^ M, 2 ^ (M - 1), 2, 3)` (`M ≥ 3`) has even weight. -/
theorem even_card_row_eq_one_of_isStrengthOA_three (hM : 3 ≤ M)
    (hA : IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x A c)) (i : Fin M) :
    Even (Nat.card {c : Fin (2 ^ (M - 1)) // A i c = 1}) := by
  have hev := even_card_vecMul_eq_one_of_isStrengthOA_three hM hA (Pi.single i 1)
  have hrow : ∀ c, Matrix.vecMul (Pi.single i (1 : ZMod 2)) A c = A i c := fun c ↦ by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  simpa [hrow] using hev

/-- For `M ≥ 3` and any generator `A` of `OA(2 ^ M, 2 ^ (M - 1), 2, 3)`, `∑ c, A i c = 0`. -/
theorem sum_row_eq_zero_of_isStrengthOA_three (hM : 3 ≤ M)
    (hA : IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x A c)) (i : Fin M) :
    ∑ c : Fin (2 ^ (M - 1)), A i c = 0 := by
  obtain ⟨k, hk⟩ := even_card_row_eq_one_of_isStrengthOA_three hM hA i
  have hcard : (Finset.univ.filter (fun c : Fin (2 ^ (M - 1)) ↦ A i c = 1)).card = k + k := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hk
  have hsum_eq : ∑ c : Fin (2 ^ (M - 1)), A i c =
      ((Finset.univ.filter (fun c : Fin (2 ^ (M - 1)) ↦ A i c = 1)).card : ZMod 2) := by
    have hpt : ∀ c : Fin (2 ^ (M - 1)), A i c = if A i c = 1 then (1 : ZMod 2) else 0 := fun c ↦ by
      rcases zmod_two_cases (A i c) with h | h <;> simp [h]
    conv_lhs => arg 2; ext c; rw [hpt c]
    simp [Finset.sum_boole]
  rw [hsum_eq, hcard, Nat.cast_add, CharTwo.add_self_eq_zero]

/-- For `M ≥ 3` and any generator `A` of `OA(2 ^ M, 2 ^ (M - 1), 2, 3)`, columns sum to `0`. -/
theorem sum_transpose_eq_zero_of_isStrengthOA_three (hM : 3 ≤ M)
    (hA : IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x A c)) :
    (∑ c : Fin (2 ^ (M - 1)), fun i ↦ A.transpose c i) = 0 := by
  ext i
  rw [Finset.sum_apply]
  exact sum_row_eq_zero_of_isStrengthOA_three hM hA i

private lemma transpose_ne_zero_of_isStrengthOA_three
    (hA : IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x A c)) (c : Fin (2 ^ (M - 1))) :
    A.transpose c ≠ 0 := fun hzero ↦ by
  let e₁ : Fin 1 ↪ Fin (2 ^ (M - 1)) := ⟨fun _ ↦ c, fun a b _ ↦ Subsingleton.elim a b⟩
  obtain ⟨x, hx⟩ := (hA.mono (by decide : 1 ≤ 3)).surjective_subtuple e₁ (fun _ ↦ 1)
  have hcol : ∀ i, A i c = 0 := fun i ↦ congrFun hzero i
  have hx_zero : Matrix.vecMul x A c = 0 := by simp [Matrix.vecMul, dotProduct, hcol]
  exact one_ne_zero ((congrFun hx 0).symm.trans hx_zero)

/-- Any generator `A` whose rowspace evaluation has strength `3` has injective `A.transpose`. -/
theorem injective_transpose_of_isStrengthOA_three
    (hA : IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x A c)) :
    Function.Injective A.transpose := fun c₁ c₂ hcol ↦ by
  by_contra hne
  let e₂ : Fin 2 ↪ Fin (2 ^ (M - 1)) :=
    ⟨![c₁, c₂], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  obtain ⟨x, hx⟩ := (hA.mono (by decide : 2 ≤ 3)).surjective_subtuple e₂ ![0, 1]
  have hfun : ∀ i, A i c₁ = A i c₂ := fun i ↦ congrFun hcol i
  have heq : Matrix.vecMul x A c₁ = Matrix.vecMul x A c₂ := by
    simp [Matrix.vecMul, dotProduct, hfun]
  exact zero_ne_one ((congrFun hx 0).symm.trans (heq.trans (congrFun hx 1)))

/-- Linear affine-hyperplane rigidity (`M ≥ 3`): `Set.range A.transpose = {v | ℓ v = 1}`. -/
theorem exists_linearMap_range_transpose_eq_of_isStrengthOA_three (hM : 3 ≤ M)
    (hA : IsStrengthOA 3 (fun x c ↦ Matrix.vecMul x A c)) :
    ∃ ℓ : (Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2, ℓ ≠ 0 ∧ Function.Injective A.transpose ∧
      Set.range A.transpose = {v : Fin M → ZMod 2 | ℓ v = 1} := by
  classical
  have hinj := injective_transpose_of_isStrengthOA_three hA
  let S : Finset (Fin M → ZMod 2) := Finset.univ.image (fun c ↦ A.transpose c)
  have hmem_S : ∀ {v : Fin M → ZMod 2}, v ∈ S ↔ v ∈ Set.range A.transpose := fun {v} ↦ by
    simp [S]; rfl
  have h0_notMem : (0 : Fin M → ZMod 2) ∉ S := by
    rw [hmem_S]; rintro ⟨c, hc⟩; exact transpose_ne_zero_of_isStrengthOA_three hA c hc
  have hsum_notMem : ∀ {u v : Fin M → ZMod 2}, u ∈ S → v ∈ S → u + v ∉ S := by
    intro u v hu hv hsum; rw [hmem_S] at hu hv hsum
    obtain ⟨c₁, rfl⟩ := hu; obtain ⟨c₂, rfl⟩ := hv; obtain ⟨c₃, hc₃⟩ := hsum
    by_cases h12 : c₁ = c₂
    · subst h12; rw [vec_add_self_zmod_two] at hc₃
      exact transpose_ne_zero_of_isStrengthOA_three hA c₃ hc₃
    · have h13 : c₁ ≠ c₃ := fun h ↦ by
        subst h; exact transpose_ne_zero_of_isStrengthOA_three hA c₂
          (add_left_cancel (a := A.transpose c₁) (by simpa using hc₃.symm))
      have h23 : c₂ ≠ c₃ := fun h ↦ by
        subst h; exact transpose_ne_zero_of_isStrengthOA_three hA c₁
          (add_right_cancel (b := A.transpose c₂) (by simpa using hc₃.symm))
      let e₃ : Fin 3 ↪ Fin (2 ^ (M - 1)) :=
        ⟨![c₁, c₂, c₃], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
      obtain ⟨x, hx⟩ := hA.surjective_subtuple e₃ ![1, 1, 1]
      have hcol : ∀ i, A i c₃ = A i c₁ + A i c₂ := fun i ↦ by
        simpa [Matrix.transpose_apply, Pi.add_apply] using congrFun hc₃ i
      have hvec_add : Matrix.vecMul x A c₃ = Matrix.vecMul x A c₁ + Matrix.vecMul x A c₂ := by
        simp [Matrix.vecMul, dotProduct, hcol, mul_add, Finset.sum_add_distrib]
      have hx₀ : Matrix.vecMul x A c₁ = 1 := congrFun hx 0
      have hx₁ : Matrix.vecMul x A c₂ = 1 := congrFun hx 1
      have hx₂ : Matrix.vecMul x A c₃ = 1 := congrFun hx 2
      rw [hx₀, hx₁, hx₂] at hvec_add; exact absurd hvec_add (by decide)
  have hS_card : S.card = 2 ^ (M - 1) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have himage_sub : ∀ {u w : Fin M → ZMod 2}, u ∈ S → w ∉ S → ∃ s ∈ S, u + s = w :=
    fun {u w} hu hw ↦ by
      have himage_eq : S.image (u + ·) = Finset.univ \ S := Finset.eq_of_subset_of_card_le
        (fun z hz ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsum_notMem hu hv⟩)
        (by have htot := card_fin_two_pow_eq_two_mul hM; simp only [Fintype.card_fin] at htot
            rw [Finset.card_image_of_injective _ (add_right_injective u), Finset.card_sdiff,
              Finset.inter_univ, Finset.card_univ, htot, hS_card]; omega)
      exact Finset.mem_image.mp (himage_eq.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩)
  have hc₀_pos : 0 < 2 ^ (M - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  let s₀ := A.transpose ⟨0, hc₀_pos⟩; have hs₀ : s₀ ∈ S := hmem_S.mpr ⟨⟨0, hc₀_pos⟩, rfl⟩
  have hW_add : ∀ {w₁ w₂ : Fin M → ZMod 2}, w₁ ∉ S → w₂ ∉ S → w₁ + w₂ ∉ S := fun hw₁ hw₂ ↦ by
    obtain ⟨s₁, hs₁, rfl⟩ := himage_sub hs₀ hw₁; obtain ⟨s₂, hs₂, rfl⟩ := himage_sub hs₁ hw₂
    rw [show (s₀ + s₁) + (s₁ + s₂) = s₀ + (s₁ + s₁) + s₂ by abel, vec_add_self_zmod_two, add_zero]
    exact hsum_notMem hs₀ hs₂
  have hSW_add : ∀ {u w : Fin M → ZMod 2}, u ∈ S → w ∉ S → u + w ∈ S := fun {u w} hu hw ↦ by
    obtain ⟨s, hs, rfl⟩ := himage_sub hu hw; rwa [← add_assoc, vec_add_self_zmod_two, zero_add]
  let ℓ : (Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ⟨⟨fun v ↦ if v ∈ S then 1 else 0, fun u v ↦ by
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [hu, hv, hsum_notMem hu hv, ite_true, ite_false]; decide
        · simp [hu, hv, hSW_add hu hv]
        · rw [add_comm u v]; simp [hu, hv, hSW_add hv hu]
        · simp [hu, hv, hW_add hu hv]⟩,
      fun r u ↦ by rcases zmod_two_cases r with rfl | rfl <;> simp [h0_notMem]⟩
  refine ⟨ℓ, fun hzero ↦ ?_, hinj, ?_⟩
  · have hs₀_val : ℓ s₀ = 0 := LinearMap.congr_fun hzero s₀; simp [ℓ, hs₀] at hs₀_val
  · ext v; simp only [Set.mem_ofPred_eq, ← hmem_S]
    change v ∈ S ↔ (if v ∈ S then (1 : ZMod 2) else 0) = 1; by_cases hv : v ∈ S <;> simp [hv]
end MatrixVar
end LinearDyadicRigidity
end OrthogonalArray

/-! ### 4. Paley Quadratic-Residue Hadamard Matrices and Small-Order Constructions -/

namespace Matrix
section Paley
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (F) in
/-- **Paley's bordered quadratic-residue matrix** on `Option F` over a finite field `F`. -/
def paleyMatrix : Matrix (Option F) (Option F) ℤ := Matrix.of fun x y ↦ match x, y with
  | none, _ => 1 | some _, none => 1
  | some a, some b => if a = b then -1 else quadraticChar F (a - b)

variable (F) in
lemma paleyMatrix_def : paleyMatrix F = Matrix.of fun x y ↦ match x, y with
    | none, _ => 1 | some _, none => 1
    | some a, some b => if a = b then -1 else quadraticChar F (a - b) := rfl

@[simp, grind =] lemma paleyMatrix_none_left (y : Option F) : paleyMatrix F none y = 1 := rfl

@[simp, grind =] lemma paleyMatrix_some_none (a : F) : paleyMatrix F (some a) none = 1 := rfl

@[simp, grind =] lemma paleyMatrix_some_self (a : F) : paleyMatrix F (some a) (some a) = -1 := by
  simp [paleyMatrix]

lemma paleyMatrix_some_of_ne {a b : F} (hab : a ≠ b) :
    paleyMatrix F (some a) (some b) = quadraticChar F (a - b) := by simp [paleyMatrix, hab]

private lemma sum_quadraticChar_mul_sub (hchar : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ z : F, quadraticChar F z * quadraticChar F (z - d) = -1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul, zero_add]
  have hfactor : ∀ z ∈ Finset.univ.erase (0 : F),
      quadraticChar F z * quadraticChar F (z - d) = quadraticChar F (1 - d * z⁻¹) := fun z hz ↦ by
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    rw [show z - d = z * (1 - d * z⁻¹) by rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hz0,
      mul_one], map_mul, ← mul_assoc, ← map_mul, ← sq, quadraticChar_sq_one' hz0, one_mul]
  rw [Finset.sum_congr rfl hfactor]
  have hbij : ∑ z ∈ Finset.univ.erase (0 : F), quadraticChar F (1 - d * z⁻¹) =
      ∑ w ∈ Finset.univ.erase (1 : F), quadraticChar F w := by
    refine Finset.sum_nbij' (fun z ↦ 1 - d * z⁻¹) (fun w ↦ d * (1 - w)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro z hz; have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      exact Finset.mem_erase.mpr
        ⟨fun h1 ↦ mul_ne_zero hd (inv_ne_zero hz0) (by linear_combination -h1), Finset.mem_univ _⟩
    · intro w hw; have hsub : 1 - w ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm
      exact Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hsub), Finset.mem_univ _⟩
    · intro z _; rw [sub_sub_cancel, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    · intro w _; rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_sub_cancel]
    · intro _ _; rfl
  rw [hbij, Finset.sum_erase_eq_sub (Finset.mem_univ (1 : F)), quadraticChar_sum_zero hchar,
    map_one, zero_sub]

/-- **Paley's Hadamard construction**: if `Fintype.card F % 4 = 3`, `(paleyMatrix F).IsHadamard`. -/
theorem isHadamard_paleyMatrix (hF : Fintype.card F % 4 = 3) : (paleyMatrix F).IsHadamard := by
  have hnot_sq : ¬ IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have hneg1 : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnot_sq
  have hchar : ringChar F ≠ 2 := fun h2 ↦ hnot_sq (FiniteField.isSquare_of_char_two h2 (-1))
  have hpm : ∀ x y : Option F, paleyMatrix F x y = 1 ∨ paleyMatrix F x y = -1 := fun x y ↦ by
    rcases x with _ | a <;> rcases y with _ | b
    exacts [Or.inl rfl, Or.inl rfl, Or.inl rfl, by
      by_cases hab : a = b
      · subst hab; exact Or.inr (paleyMatrix_some_self a)
      · rw [paleyMatrix_some_of_ne hab]; exact quadraticChar_dichotomy (sub_ne_zero.mpr hab)]
  refine isHadamard_iff_mul_transpose.mpr ⟨hpm, ?_⟩; ext x₁ x₂; rw [Matrix.mul_apply]
  by_cases hxx : x₁ = x₂
  · subst hxx; have hsq : ∀ y, paleyMatrix F x₁ y * paleyMatrix F x₁ y = 1 := fun y ↦ by
      rcases hpm x₁ y with h | h <;> simp [h]
    simp [hsq]
  · have hsome_eq : ∀ a b : F,
        paleyMatrix F (some a) (some b) = quadraticChar F (a - b) - if b = a then 1 else 0 := by
      intro a b; by_cases hab : a = b
      · subst hab; simp
      · simp [paleyMatrix_some_of_ne hab, Ne.symm hab]
    have hborder : ∀ a : F, ∑ y : Option F, paleyMatrix F none y * paleyMatrix F (some a) y = 0 :=
      fun a ↦ by
        have hz : ∑ b : F, quadraticChar F (a - b) = 0 :=
          ((Equiv.subLeft a).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hchar)
        rw [Fintype.sum_option]; simp_rw [paleyMatrix_none_left, one_mul, paleyMatrix_some_none,
          hsome_eq a]; rw [Finset.sum_sub_distrib, hz]; simp
    have horth : ∑ y : Option F, paleyMatrix F x₁ y * paleyMatrix F x₂ y = 0 := by
      rcases x₁ with _ | a₁ <;> rcases x₂ with _ | a₂
      · exact (hxx rfl).elim
      · exact hborder a₂
      · simpa [mul_comm] using hborder a₁
      · have ha : a₁ ≠ a₂ := fun h ↦ hxx (congrArg some h)
        rw [Fintype.sum_option]; simp_rw [paleyMatrix_some_none, mul_one, hsome_eq]
        have hexp : ∀ b : F, (quadraticChar F (a₁ - b) - if b = a₁ then 1 else 0) *
            (quadraticChar F (a₂ - b) - if b = a₂ then 1 else 0) =
              quadraticChar F (a₁ - b) * quadraticChar F (a₂ - b) -
                (if b = a₁ then quadraticChar F (a₂ - b) else 0) -
                (if b = a₂ then quadraticChar F (a₁ - b) else 0) := fun b ↦ by
          by_cases hb1 : b = a₁ <;> by_cases hb2 : b = a₂
          exacts [(ha (hb1.symm.trans hb2)).elim, by simp [hb1, ha], by simp [hb2, ha.symm],
            by simp [hb1, hb2]]
        simp_rw [hexp, Finset.sum_sub_distrib]
        have hjac : ∑ b : F, quadraticChar F (a₁ - b) * quadraticChar F (a₂ - b) = -1 := by
          rw [← sum_quadraticChar_mul_sub hchar (sub_ne_zero.mpr ha),
            ← (Equiv.subLeft a₁).sum_comp (fun z ↦ quadraticChar F z * quadraticChar F (z - _))]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Equiv.subLeft_apply, show a₁ - b - (a₁ - a₂) = a₂ - b by ring]
        have hanti : quadraticChar F (a₂ - a₁) + quadraticChar F (a₁ - a₂) = 0 := by
          rw [show a₂ - a₁ = (-1 : F) * (a₁ - a₂) by ring, map_mul, hneg1, neg_one_mul,
            neg_add_cancel]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hjac]; linarith
    simp [Matrix.transpose_apply, horth, hxx]
end Paley

/-- For every finite field `F` with `Fintype.card F % 4 = 3`, `ExistsHadamardMatrix (|F| + 1)`. -/
theorem existsHadamardMatrix_card_add_one_of_mod_four_eq_three (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 3) : ExistsHadamardMatrix (Fintype.card F + 1) := by
  classical
  exact (isHadamard_paleyMatrix (F := F) hF).existsHadamardMatrix_of_card_eq (by simp)

/-- Existence of a Hadamard matrix of order `1`. -/
theorem existsHadamardMatrix_one : ExistsHadamardMatrix 1 :=
  ⟨Matrix.hadamardOne, Matrix.isHadamard_hadamardOne⟩

/-- Existence of a Hadamard matrix of order `2` (the `2 × 2` Walsh–Hadamard matrix). -/
theorem existsHadamardMatrix_two : ExistsHadamardMatrix 2 :=
  ⟨Matrix.hadamardTwo, Matrix.isHadamard_hadamardTwo⟩

/-- Sylvester's Kronecker-power Hadamard matrices exist for every dyadic order `2 ^ j`. -/
theorem existsHadamardMatrix_two_pow (j : ℕ) : ExistsHadamardMatrix (2 ^ j) :=
  ⟨Matrix.hadamardPowTwo j, Matrix.isHadamard_hadamardPowTwo j⟩

/-- Existence of a Hadamard matrix of order `4`. -/
theorem existsHadamardMatrix_four : ExistsHadamardMatrix 4 := existsHadamardMatrix_two_pow 2

/-- Existence of a Hadamard matrix of order `8`. -/
theorem existsHadamardMatrix_eight : ExistsHadamardMatrix 8 := existsHadamardMatrix_two_pow 3

/-- Existence of a Hadamard matrix of order `12` via Williamson's plug-in construction. -/
theorem existsHadamardMatrix_twelve : ExistsHadamardMatrix 12 :=
  Matrix.exists_isHadamard_int_fin_twelve

/-- Existence of a Hadamard matrix of order `16`. -/
theorem existsHadamardMatrix_sixteen : ExistsHadamardMatrix 16 := existsHadamardMatrix_two_pow 4

/-- Existence of a Hadamard matrix of order `20` via Paley's construction over `ZMod 19`. -/
theorem existsHadamardMatrix_twenty : ExistsHadamardMatrix 20 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  simpa using existsHadamardMatrix_card_add_one_of_mod_four_eq_three (ZMod 19) (by decide)

/-- Hadamard matrices of order `4 * m` exist for all `1 ≤ m ≤ 5` (`4, 8, 12, 16, 20`). -/
theorem existsHadamardMatrix_four_mul_of_le_five {m : ℕ} (hm₁ : 1 ≤ m) (hm₅ : m ≤ 5) :
    ExistsHadamardMatrix (4 * m) := by
  interval_cases m
  exacts [existsHadamardMatrix_four, existsHadamardMatrix_eight, existsHadamardMatrix_twelve,
    existsHadamardMatrix_sixteen, existsHadamardMatrix_twenty]
end Matrix

namespace OrthogonalArray
open Matrix
/-- Saturated binary `OA(4 * m, 4 * m - 1, 2, 2)` arrays exist for all `1 ≤ m ≤ 5`. -/
theorem existsOA_four_mul_pred_two_of_le_five {m : ℕ} (hm₁ : 1 ≤ m) (hm₅ : m ≤ 5) :
    ExistsOA (4 * m) (4 * m - 1) 2 2 := (existsHadamardMatrix_four_mul_iff_existsOA_two hm₁).mp
  (existsHadamardMatrix_four_mul_of_le_five hm₁ hm₅)

/-- Saturated binary `OA(8 * m, 4 * m, 2, 3)` arrays exist for all `1 ≤ m ≤ 5`. -/
theorem existsOA_eight_mul_four_mul_three_of_le_five {m : ℕ} (hm₁ : 1 ≤ m) (hm₅ : m ≤ 5) :
    ExistsOA (8 * m) (4 * m) 2 3 := (existsHadamardMatrix_four_mul_iff_existsOA_three hm₁).mp
  (existsHadamardMatrix_four_mul_of_le_five hm₁ hm₅)

/-- Both `OA(4 * m, 4 * m - 1, 2, 2)` and `OA(8 * m, 4 * m, 2, 3)` exist for `1 ≤ m ≤ 5`. -/
theorem existsOA_two_and_three_of_mem_one_to_five {m : ℕ} (hm : m ∈ ({1, 2, 3, 4, 5} : Set ℕ)) :
    ExistsOA (4 * m) (4 * m - 1) 2 2 ∧ ExistsOA (8 * m) (4 * m) 2 3 := by
  have hm₁ : 1 ≤ m := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
  have hm₅ : m ≤ 5 := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨existsOA_four_mul_pred_two_of_le_five hm₁ hm₅,
    existsOA_eight_mul_four_mul_three_of_le_five hm₁ hm₅⟩
end OrthogonalArray

end

