module

public import PaperLib.Combinatorics.BlockDesign.HeffterArray

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Superposition and Cyclic-Diagonal Constructors for Heffter Arrays

Constructive infrastructure for square integer Heffter arrays (`BlockDesign.IsIntegerHeffterArray`)
and shiftable square integer Heffter arrays (`BlockDesign.IsShiftableHeffterArray`):

1. **Signed Magnitude Shifting and Cell-Disjoint Superposition**:
   - `BlockDesign.heffterShift` shifts positive integers by `+s` and nonpositive integers by `-s`,
     preserving positivity and shifting `Int.natAbs` by `+s` on nonzero integers.
   - `BlockDesign.heffterSuperimpose` combines a base array `A` with a cell-disjoint array `B`
     shifted by `s`. When `A` is an `H(n; k₁)` and `B` is a cell-disjoint shiftable `H(n; k₂)`,
     setting `s = n * k₁` produces an `H(n; k₁ + k₂)`
     (`BlockDesign.IsIntegerHeffterArray.superimpose_shiftable`), which is shiftable whenever `A` is
     shiftable (`BlockDesign.IsShiftableHeffterArray.superimpose`).
2. **Pigeonhole Cell Constructors and Cyclic-Diagonal Matrices**:
   - `BlockDesign.IsIntegerHeffterArray.of_cells_surj` and
     `BlockDesign.IsShiftableHeffterArray.of_cells_surj` deduce cell-wise uniqueness and the integer
     half-set property from cell counts `k`, zero row/column sums, bounds `1 ≤ |x| ≤ n * k`, and
     surjectivity of `Int.natAbs` onto `Icc 1 (n * k)`.
   - `BlockDesign.cyclicDiag` and `BlockDesign.cyclicDiagMatrix` construct partial `n × n` matrices
     supported on `k` distinct cyclic diagonals `d : Fin k → ℕ` with row-indexed entry functions.

## Main declarations

- `BlockDesign.cyclicDiag`, `BlockDesign.heffterShift`, `BlockDesign.heffterSuperimpose`,
  `BlockDesign.cyclicDiagMatrix`: cyclic diagonal offset, signed magnitude shift, cell-disjoint
  shifted superposition, and cyclic-diagonal partial matrix constructor.
- `BlockDesign.IsIntegerHeffterArray.of_cells_surj`,
  `BlockDesign.IsShiftableHeffterArray.of_cells_surj`: pigeonhole constructors from `Int.natAbs`
  surjectivity.
- `BlockDesign.isIntegerHeffterArray_cyclicDiagMatrix`,
  `BlockDesign.isShiftableHeffterArray_cyclicDiagMatrix`: Heffter criteria for
  `BlockDesign.cyclicDiagMatrix`.
- `BlockDesign.IsIntegerHeffterArray.superimpose_shiftable`,
  `BlockDesign.IsShiftableHeffterArray.superimpose`: cell-disjoint superposition theorems.

## References

* Marco Buratti, Anita Pasotti, *Shiftable Heffter spaces*, arXiv:2412.15685 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Cyclic Diagonals and Signed Magnitude Shifting -/

section BasicOps

/-- Modular addition unfolding for operands bounded by `n`. -/
lemma add_mod_of_lt {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- Modular subtraction unfolding `(b + n - a) % n` for operands bounded by `n`. -/
lemma sub_mod_of_lt {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (b + n - a) % n = if a ≤ b then b - a else b + n - a := by
  split_ifs with hle
  · have heq : b + n - a = b - a + n := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

/-- Cyclic diagonal offset `(j - i) mod n` of cell `(i, j)` in an `n × n` matrix. -/
def cyclicDiag {n : ℕ} (i j : Fin n) : ℕ :=
  (j.val + n - i.val) % n

/-- Definitional unfolding of `BlockDesign.cyclicDiag`. -/
lemma cyclicDiag_def {n : ℕ} (i j : Fin n) :
    cyclicDiag i j = (j.val + n - i.val) % n := by
  rfl

/-- Every cyclic diagonal index of an `n × n` matrix is strictly less than `n`. -/
lemma cyclicDiag_lt {n : ℕ} (i j : Fin n) : cyclicDiag i j < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)

/-- Column characterization of `BlockDesign.cyclicDiag`. -/
lemma cyclicDiag_col_iff {n : ℕ} (i j : Fin n) {d : ℕ} (hd : d < n) :
    cyclicDiag i j = d ↔ j.val = (i.val + d) % n := by
  rw [cyclicDiag_def, sub_mod_of_lt i.isLt j.isLt, add_mod_of_lt i.isLt hd]
  split_ifs <;> omega

/-- Row characterization of `BlockDesign.cyclicDiag`. -/
lemma cyclicDiag_row_iff {n : ℕ} (i j : Fin n) {d : ℕ} (hd : d < n) :
    cyclicDiag i j = d ↔ i.val = (j.val + n - d) % n := by
  rw [cyclicDiag_def, sub_mod_of_lt i.isLt j.isLt, sub_mod_of_lt hd j.isLt]
  split_ifs <;> omega

/-- Signed magnitude shift sending `x > 0` to `x + s` and `x ≤ 0` to `x - s`. -/
def heffterShift (s : ℕ) (x : ℤ) : ℤ :=
  if 0 < x then x + s else x - s

/-- Definitional unfolding of `BlockDesign.heffterShift`. -/
lemma heffterShift_def (s : ℕ) (x : ℤ) :
    heffterShift s x = if 0 < x then x + s else x - s := by
  rfl

/-- `BlockDesign.heffterShift` preserves positivity of integer entries. -/
@[simp]
lemma heffterShift_pos_iff (s : ℕ) (x : ℤ) : 0 < heffterShift s x ↔ 0 < x := by
  rw [heffterShift_def]
  split_ifs <;> omega

/-- On nonzero integers, `BlockDesign.heffterShift s` increases `Int.natAbs` by `s`. -/
lemma natAbs_heffterShift (s : ℕ) {x : ℤ} (_hx : x ≠ 0) :
    (heffterShift s x).natAbs = x.natAbs + s := by
  rw [heffterShift_def]
  split_ifs <;> omega

private lemma injOn_heffterShift (s : ℕ) {S : Finset ℤ} (h0 : (0 : ℤ) ∉ S) :
    Set.InjOn (heffterShift s) S := by
  intro x hx y hy heq
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
  simp only [heffterShift_def] at heq
  split_ifs at heq <;> omega

/-- Cell-wise superposition of `A` with `B` after shifting filled entries of `B` by `s`. -/
def heffterSuperimpose {n : ℕ} (s : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Option ℤ)) : Matrix (Fin n) (Fin n) (Option ℤ) :=
  Matrix.of fun i j ↦ match A i j with
    | some x => some x
    | none => (B i j).map (heffterShift s)

/-- Cell evaluation of `BlockDesign.heffterSuperimpose`. -/
@[simp]
lemma heffterSuperimpose_apply {n : ℕ} (s : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Option ℤ)) (i j : Fin n) :
    heffterSuperimpose s A B i j = match A i j with
      | some x => some x
      | none => (B i j).map (heffterShift s) := by
  rfl

end BasicOps

/-! ### Section 2: Pigeonhole Cell Constructors -/

section PigeonholeConstructors

private lemma card_isSome_cells {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (hrow : ∀ i : Fin n, #(univ.filter fun j : Fin n ↦ (A i j).isSome) = k) :
    #((univ : Finset (Fin n × Fin n)).filter fun p ↦ (A p.1 p.2).isSome) = n * k := by
  let rowSet : Fin n → Finset (Fin n × Fin n) := fun i ↦
    (univ.filter fun j : Fin n ↦ (A i j).isSome).image (fun j ↦ (i, j))
  have heq :
      ((univ : Finset (Fin n × Fin n)).filter fun p ↦ (A p.1 p.2).isSome) =
        univ.biUnion rowSet := by
    ext ⟨i, j⟩
    simp [rowSet]
  rw [heq, card_biUnion]
  · have hterm : ∀ i : Fin n, #(rowSet i) = k := by
      intro i
      dsimp [rowSet]
      rw [card_image_of_injective _ fun j₁ j₂ h ↦ (Prod.mk.inj h).2]
      exact hrow i
    simp [hterm]
  · intro i₁ _ i₂ _ hne
    change Disjoint (rowSet i₁) (rowSet i₂)
    rw [disjoint_left]
    intro p hp₁ hp₂
    rcases mem_image.mp hp₁ with ⟨j₁, -, rfl⟩
    rcases mem_image.mp hp₂ with ⟨j₂, -, heqp⟩
    exact hne (Prod.mk.inj heqp).1.symm

/-- Pigeonhole constructor for `BlockDesign.IsIntegerHeffterArray`: cell-level row/column counts
`k`, zero row/column sums, bounds `1 ≤ x.natAbs ≤ n * k`, and surjectivity of `Int.natAbs` onto
`[1, n * k]` imply cell uniqueness and the integer half-set condition automatically. -/
theorem IsIntegerHeffterArray.of_cells_surj {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (hn : 0 < n) (hk : 0 < k)
    (hrow_card : ∀ i : Fin n, #(univ.filter fun j : Fin n ↦ (A i j).isSome) = k)
    (hcol_card : ∀ j : Fin n, #(univ.filter fun i : Fin n ↦ (A i j).isSome) = k)
    (hrow_sum : ∀ i : Fin n, ∑ j : Fin n, (A i j).getD 0 = 0)
    (hcol_sum : ∀ j : Fin n, ∑ i : Fin n, (A i j).getD 0 = 0)
    (hbound : ∀ i j : Fin n, ∀ x : ℤ, A i j = some x → 1 ≤ x.natAbs ∧ x.natAbs ≤ n * k)
    (hsurj : ∀ m : ℕ, 1 ≤ m → m ≤ n * k → ∃ i j : Fin n, ∃ x : ℤ, A i j = some x ∧ x.natAbs = m) :
    IsIntegerHeffterArray n k A := by
  let S : Finset (Fin n × Fin n) := univ.filter fun p ↦ (A p.1 p.2).isSome
  let f : Fin n × Fin n → ℕ := fun p ↦ ((A p.1 p.2).getD 0).natAbs
  have hS_card : #S = n * k := card_isSome_cells hrow_card
  have himg_eq : S.image f = Icc 1 (n * k) := by
    ext m
    rw [mem_image, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, j⟩, hp, rfl⟩
      simp only [S, mem_filter, mem_univ, true_and] at hp
      cases hA : A i j with
      | none => simp [hA] at hp
      | some x => simpa [f, hA] using hbound i j x hA
    · rintro ⟨hm1, hmnk⟩
      obtain ⟨i, j, x, hA, hxm⟩ := hsurj m hm1 hmnk
      exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, by simp [hA]⟩, by simp [f, hA, hxm]⟩
  have hinj : Set.InjOn f S := by
    apply Finset.injOn_of_card_image_eq
    rw [himg_eq, Nat.card_Icc, hS_card]
    omega
  have hcell_abs_inj : ∀ i₁ j₁ i₂ j₂ : Fin n, ∀ x₁ x₂ : ℤ,
      A i₁ j₁ = some x₁ → A i₂ j₂ = some x₂ → x₁.natAbs = x₂.natAbs → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ x₁ x₂ h₁ h₂ habs
    have hp₁ : (i₁, j₁) ∈ S := mem_filter.mpr ⟨mem_univ _, by simp [h₁]⟩
    have hp₂ : (i₂, j₂) ∈ S := mem_filter.mpr ⟨mem_univ _, by simp [h₂]⟩
    have hfeq : f (i₁, j₁) = f (i₂, j₂) := by simp [f, h₁, h₂, habs]
    exact Prod.mk.inj (hinj hp₁ hp₂ hfeq)
  rw [isIntegerHeffterArray_iff_cells]
  refine ⟨hn, hk, ?_, ?_, fun i ↦ ⟨hrow_card i, hrow_sum i⟩, fun j ↦ ⟨hcol_card j, hcol_sum j⟩⟩
  · intro i₁ j₁ i₂ j₂ x h₁ h₂
    exact hcell_abs_inj i₁ j₁ i₂ j₂ x x h₁ h₂ rfl
  · rw [isIntHalfSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_heffterEntries.mp hx with ⟨i, j, hA⟩
      have hb := hbound i j x hA
      omega
    · intro h0
      rcases mem_heffterEntries.mp h0 with ⟨i, j, hA⟩
      have hb := hbound i j 0 hA
      omega
    · intro x hx hnx
      rcases mem_heffterEntries.mp hx with ⟨i₁, j₁, h₁⟩
      rcases mem_heffterEntries.mp hnx with ⟨i₂, j₂, h₂⟩
      obtain ⟨rfl, rfl⟩ := hcell_abs_inj i₁ j₁ i₂ j₂ x (-x) h₁ h₂ (Int.natAbs_neg x).symm
      have hxeq : x = -x := Option.some.inj (h₁.symm.trans h₂)
      have hb := hbound i₁ j₁ x h₁
      omega
    · intro x hx1 hxnk
      obtain ⟨i, j, y, hA, hyabs⟩ := hsurj x.natAbs (by omega) (by omega)
      have hyx : y = x ∨ y = -x := by omega
      rcases hyx with rfl | rfl
      · exact Or.inl (mem_heffterEntries.mpr ⟨i, j, hA⟩)
      · exact Or.inr (mem_heffterEntries.mpr ⟨i, j, hA⟩)

/-- Pigeonhole constructor for `BlockDesign.IsShiftableHeffterArray`. -/
theorem IsShiftableHeffterArray.of_cells_surj {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Option ℤ)}
    (hn : 0 < n) (hk : 0 < k) (heven : Even k)
    (hrow_card : ∀ i : Fin n, #(univ.filter fun j : Fin n ↦ (A i j).isSome) = k)
    (hcol_card : ∀ j : Fin n, #(univ.filter fun i : Fin n ↦ (A i j).isSome) = k)
    (hrow_sum : ∀ i : Fin n, ∑ j : Fin n, (A i j).getD 0 = 0)
    (hcol_sum : ∀ j : Fin n, ∑ i : Fin n, (A i j).getD 0 = 0)
    (hpos_row : ∀ i : Fin n,
      #(univ.filter fun j : Fin n ↦ (A i j).isSome ∧ 0 < (A i j).getD 0) = k / 2)
    (hpos_col : ∀ j : Fin n,
      #(univ.filter fun i : Fin n ↦ (A i j).isSome ∧ 0 < (A i j).getD 0) = k / 2)
    (hbound : ∀ i j : Fin n, ∀ x : ℤ, A i j = some x → 1 ≤ x.natAbs ∧ x.natAbs ≤ n * k)
    (hsurj : ∀ m : ℕ, 1 ≤ m → m ≤ n * k → ∃ i j : Fin n, ∃ x : ℤ, A i j = some x ∧ x.natAbs = m) :
    IsShiftableHeffterArray n k A := by
  have hA : IsIntegerHeffterArray n k A :=
    IsIntegerHeffterArray.of_cells_surj hn hk hrow_card hcol_card hrow_sum hcol_sum hbound hsurj
  rw [isShiftableHeffterArray_iff]
  refine ⟨hA, heven, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hinj : Set.InjOn (fun j : Fin n ↦ (A i j).getD 0)
        (univ.filter fun j : Fin n ↦ (A i j).isSome ∧ 0 < (A i j).getD 0) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj₁ hj₂
      cases h₁ : A i j₁ with
      | none => simp [h₁] at hj₁
      | some x₁ =>
        cases h₂ : A i j₂ with
        | none => simp [h₂] at hj₂
        | some x₂ =>
          simp only [h₁, h₂, Option.getD_some] at heq
          subst heq
          exact (hA.entry_unique h₁ h₂).2
    have hfilt : (heffterRowSet A i).filter (0 < ·) =
        (univ.filter fun j : Fin n ↦ (A i j).isSome ∧ 0 < (A i j).getD 0).image
          (fun j ↦ (A i j).getD 0) := by
      ext x
      simp only [mem_filter, mem_heffterRowSet, mem_image, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨j, hj⟩, hxpos⟩
        exact ⟨j, ⟨by simp [hj], by simpa [hj] using hxpos⟩, by simp [hj]⟩
      · rintro ⟨j, ⟨hjsome, hjpos⟩, rfl⟩
        cases h : A i j with
        | none => simp [h] at hjsome
        | some y => exact ⟨⟨j, h⟩, by simpa [h] using hjpos⟩
    rw [hfilt, card_image_of_injOn hinj, hpos_row i]
  · have hinj : Set.InjOn (fun i : Fin n ↦ (A i j).getD 0)
        (univ.filter fun i : Fin n ↦ (A i j).isSome ∧ 0 < (A i j).getD 0) := by
      intro i₁ hi₁ i₂ hi₂ heq
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hi₁ hi₂
      cases h₁ : A i₁ j with
      | none => simp [h₁] at hi₁
      | some x₁ =>
        cases h₂ : A i₂ j with
        | none => simp [h₂] at hi₂
        | some x₂ =>
          simp only [h₁, h₂, Option.getD_some] at heq
          subst heq
          exact (hA.entry_unique h₁ h₂).1
    have hfilt : (heffterColSet A j).filter (0 < ·) =
        (univ.filter fun i : Fin n ↦ (A i j).isSome ∧ 0 < (A i j).getD 0).image
          (fun i ↦ (A i j).getD 0) := by
      ext x
      simp only [mem_filter, mem_heffterColSet, mem_image, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, hi⟩, hxpos⟩
        exact ⟨i, ⟨by simp [hi], by simpa [hi] using hxpos⟩, by simp [hi]⟩
      · rintro ⟨i, ⟨hisome, hipos⟩, rfl⟩
        cases h : A i j with
        | none => simp [h] at hisome
        | some y => exact ⟨⟨i, h⟩, by simpa [h] using hipos⟩
    rw [hfilt, card_image_of_injOn hinj, hpos_col j]

end PigeonholeConstructors

/-! ### Section 3: Cyclic-Diagonal Matrices -/

section CyclicDiagMatrix

/-- Partial `n × n` matrix supported on cyclic diagonals `d : Fin k → ℕ` with row-indexed entry
functions `f : Fin k → ℕ → ℤ`. -/
noncomputable def cyclicDiagMatrix {n k : ℕ} (d : Fin k → ℕ) (f : Fin k → ℕ → ℤ) :
    Matrix (Fin n) (Fin n) (Option ℤ) :=
  Matrix.of fun i j ↦
    if h : ∃ c : Fin k, cyclicDiag i j = d c then some (f h.choose i.val) else none

/-- Cell evaluation of `BlockDesign.cyclicDiagMatrix`. -/
@[simp]
lemma cyclicDiagMatrix_apply {n k : ℕ} (d : Fin k → ℕ) (f : Fin k → ℕ → ℤ) (i j : Fin n) :
    cyclicDiagMatrix d f i j =
      if h : ∃ c : Fin k, cyclicDiag i j = d c then some (f h.choose i.val) else none := by
  rfl

/-- Cell `(i, j)` of `BlockDesign.cyclicDiagMatrix` is filled if and only if its cyclic diagonal
equals `d c` for some `c : Fin k`. -/
lemma isSome_cyclicDiagMatrix_iff {n k : ℕ} (d : Fin k → ℕ) (f : Fin k → ℕ → ℤ) (i j : Fin n) :
    (cyclicDiagMatrix d f i j).isSome ↔ ∃ c : Fin k, cyclicDiag i j = d c := by
  rw [cyclicDiagMatrix_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hs ↦ False.elim (Bool.false_ne_true hs), fun hc ↦ False.elim (h hc)⟩

private lemma cyclicDiagMatrix_eq_some {n k : ℕ} {d : Fin k → ℕ} (hd_inj : Function.Injective d)
    (f : Fin k → ℕ → ℤ) {i j : Fin n} {c : Fin k} (hc : cyclicDiag i j = d c) :
    cyclicDiagMatrix d f i j = some (f c i.val) := by
  rw [cyclicDiagMatrix_apply]
  split_ifs with h
  · congr 1
    exact congrFun (congrArg f (hd_inj (h.choose_spec.symm.trans hc))) i.val
  · exact False.elim (h ⟨c, hc⟩)

private lemma row_filter_cyclicDiagMatrix {n k : ℕ} {d : Fin k → ℕ}
    (hd_lt : ∀ c : Fin k, d c < n) (f : Fin k → ℕ → ℤ) (i : Fin n) :
    (univ.filter fun j : Fin n ↦ (cyclicDiagMatrix d f i j).isSome) =
      univ.image (fun c : Fin k ↦ ⟨(i.val +
          d c) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  ext j
  simp only [mem_filter, mem_univ, true_and, isSome_cyclicDiagMatrix_iff, mem_image, Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, ((cyclicDiag_col_iff i j (hd_lt c)).mp hc).symm⟩
  · rintro ⟨c, hjeq⟩
    exact ⟨c, (cyclicDiag_col_iff i j (hd_lt c)).mpr hjeq.symm⟩

private lemma col_filter_cyclicDiagMatrix {n k : ℕ} {d : Fin k → ℕ}
    (hd_lt : ∀ c : Fin k, d c < n) (f : Fin k → ℕ → ℤ) (j : Fin n) :
    (univ.filter fun i : Fin n ↦ (cyclicDiagMatrix d f i j).isSome) =
      univ.image (fun c : Fin k ↦
        ⟨(j.val + n - d c) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, isSome_cyclicDiagMatrix_iff, mem_image, Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, ((cyclicDiag_row_iff i j (hd_lt c)).mp hc).symm⟩
  · rintro ⟨c, hieq⟩
    exact ⟨c, (cyclicDiag_row_iff i j (hd_lt c)).mpr hieq.symm⟩

/-- Injectivity of the column-lookup map along row `i` for distinct cyclic diagonals. -/
lemma inj_row_colMap {n k : ℕ} {d : Fin k → ℕ} (hd_lt : ∀ c : Fin k, d c < n)
    (hd_inj : Function.Injective d) (i : Fin n) :
    Function.Injective (fun c : Fin k ↦
      (⟨(i.val + d c) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin n)) := by
  intro c₁ c₂ heq
  let j : Fin n := ⟨(i.val + d c₁) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have h₁ : cyclicDiag i j = d c₁ := (cyclicDiag_col_iff i j (hd_lt c₁)).mpr rfl
  have h₂ : cyclicDiag i j = d c₂ :=
    (cyclicDiag_col_iff i j (hd_lt c₂)).mpr (congrArg Fin.val heq)
  exact hd_inj (h₁.symm.trans h₂)

/-- Injectivity of the row-lookup map along column `j` for distinct cyclic diagonals. -/
lemma inj_col_rowMap {n k : ℕ} {d : Fin k → ℕ} (hd_lt : ∀ c : Fin k, d c < n)
    (hd_inj : Function.Injective d) (j : Fin n) :
    Function.Injective (fun c : Fin k ↦
      (⟨(j.val + n - d c) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin n)) := by
  intro c₁ c₂ heq
  let i : Fin n := ⟨(j.val + n - d c₁) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  have h₁ : cyclicDiag i j = d c₁ := (cyclicDiag_row_iff i j (hd_lt c₁)).mpr rfl
  have h₂ : cyclicDiag i j = d c₂ :=
    (cyclicDiag_row_iff i j (hd_lt c₂)).mpr (congrArg Fin.val heq)
  exact hd_inj (h₁.symm.trans h₂)

/-- Sufficient criteria for `BlockDesign.cyclicDiagMatrix d f` to be a square integer Heffter array
`H(n; k)`. -/
theorem isIntegerHeffterArray_cyclicDiagMatrix {n k : ℕ} {d : Fin k → ℕ} {f : Fin k → ℕ → ℤ}
    (hn : 0 < n) (hk : 0 < k)
    (hd_lt : ∀ c : Fin k, d c < n)
    (hd_inj : Function.Injective d)
    (hrow_sum : ∀ i : ℕ, i < n → ∑ c : Fin k, f c i = 0)
    (hcol_sum : ∀ j : ℕ, j < n → ∑ c : Fin k, f c ((j + n - d c) % n) = 0)
    (hbound : ∀ (c : Fin k) (i : ℕ), i < n → 1 ≤ (f c i).natAbs ∧ (f c i).natAbs ≤ n * k)
    (hsurj : ∀ m : ℕ, 1 ≤ m → m ≤ n * k →
      ∃ (c : Fin k) (i : ℕ), i < n ∧ (f c i).natAbs = m) :
    IsIntegerHeffterArray n k (cyclicDiagMatrix d f) := by
  refine IsIntegerHeffterArray.of_cells_surj hn hk (fun i ↦ ?_) (fun j ↦ ?_)
    (fun i ↦ ?_) (fun j ↦ ?_) (fun i j x hA ↦ ?_) (fun m hm1 hmnk ↦ ?_)
  · rw [row_filter_cyclicDiagMatrix hd_lt f i,
      card_image_of_injective _ (inj_row_colMap hd_lt hd_inj i), card_fin]
  · rw [col_filter_cyclicDiagMatrix hd_lt f j,
      card_image_of_injective _ (inj_col_rowMap hd_lt hd_inj j), card_fin]
  · have hsub : ∑ j ∈ univ.filter (fun j : Fin n ↦ (cyclicDiagMatrix d f i j).isSome),
        (cyclicDiagMatrix d f i j).getD 0 = ∑ j : Fin n, (cyclicDiagMatrix d f i j).getD 0 := by
      refine sum_subset (filter_subset _ _) fun j _ hj ↦ ?_
      rw [mem_filter] at hj
      cases h : cyclicDiagMatrix d f i j with
      | none => rfl
      | some y => exact False.elim (hj ⟨mem_univ j, by rw [h]; rfl⟩)
    rw [← hsub, row_filter_cyclicDiagMatrix hd_lt f i,
      sum_image fun c₁ _ c₂ _ heq ↦ inj_row_colMap hd_lt hd_inj i heq]
    have hval : ∀ c : Fin k,
        (cyclicDiagMatrix d f i ⟨(i.val + d c) % n, Nat.mod_lt _ hn⟩).getD 0 = f c i.val := by
      intro c
      have hc : cyclicDiag i ⟨(i.val + d c) % n, Nat.mod_lt _ hn⟩ = d c :=
        (cyclicDiag_col_iff i _ (hd_lt c)).mpr rfl
      rw [cyclicDiagMatrix_eq_some hd_inj f hc, Option.getD_some]
    simp_rw [hval]
    exact hrow_sum i.val i.isLt
  · have hsub : ∑ i ∈ univ.filter (fun i : Fin n ↦ (cyclicDiagMatrix d f i j).isSome),
        (cyclicDiagMatrix d f i j).getD 0 = ∑ i : Fin n, (cyclicDiagMatrix d f i j).getD 0 := by
      refine sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
      rw [mem_filter] at hi
      cases h : cyclicDiagMatrix d f i j with
      | none => rfl
      | some y => exact False.elim (hi ⟨mem_univ i, by rw [h]; rfl⟩)
    rw [← hsub, col_filter_cyclicDiagMatrix hd_lt f j,
      sum_image fun c₁ _ c₂ _ heq ↦ inj_col_rowMap hd_lt hd_inj j heq]
    have hval : ∀ c : Fin k,
        (cyclicDiagMatrix d f ⟨(j.val + n - d c) % n, Nat.mod_lt _ hn⟩ j).getD 0 =
          f c ((j.val + n - d c) % n) := by
      intro c
      have hc : cyclicDiag ⟨(j.val + n - d c) % n, Nat.mod_lt _ hn⟩ j = d c :=
        (cyclicDiag_row_iff _ j (hd_lt c)).mpr rfl
      rw [cyclicDiagMatrix_eq_some hd_inj f hc, Option.getD_some]
    simp_rw [hval]
    exact hcol_sum j.val j.isLt
  · rw [cyclicDiagMatrix_apply] at hA
    split_ifs at hA with h
    injection hA with hfx
    rw [← hfx]
    exact hbound h.choose i.val i.isLt
  · obtain ⟨c, i, hi, habs⟩ := hsurj m hm1 hmnk
    let iFin : Fin n := ⟨i, hi⟩
    let jFin : Fin n := ⟨(i + d c) % n, Nat.mod_lt _ hn⟩
    have hc : cyclicDiag iFin jFin = d c := (cyclicDiag_col_iff iFin jFin (hd_lt c)).mpr rfl
    exact ⟨iFin, jFin, f c i, cyclicDiagMatrix_eq_some hd_inj f hc, habs⟩

/-- Sufficient criteria for `BlockDesign.cyclicDiagMatrix d f` to be a shiftable square integer
Heffter array `H(n; k)`. -/
theorem isShiftableHeffterArray_cyclicDiagMatrix {n k : ℕ} {d : Fin k → ℕ} {f : Fin k → ℕ → ℤ}
    (hn : 0 < n) (hk : 0 < k) (heven : Even k)
    (hd_lt : ∀ c : Fin k, d c < n)
    (hd_inj : Function.Injective d)
    (hrow_sum : ∀ i : ℕ, i < n → ∑ c : Fin k, f c i = 0)
    (hcol_sum : ∀ j : ℕ, j < n → ∑ c : Fin k, f c ((j + n - d c) % n) = 0)
    (hpos_row : ∀ i : ℕ, i < n → #(univ.filter fun c : Fin k ↦ 0 < f c i) = k / 2)
    (hpos_col : ∀ j : ℕ, j < n →
      #(univ.filter fun c : Fin k ↦ 0 < f c ((j + n - d c) % n)) = k / 2)
    (hbound : ∀ (c : Fin k) (i : ℕ), i < n → 1 ≤ (f c i).natAbs ∧ (f c i).natAbs ≤ n * k)
    (hsurj : ∀ m : ℕ, 1 ≤ m → m ≤ n * k →
      ∃ (c : Fin k) (i : ℕ), i < n ∧ (f c i).natAbs = m) :
    IsShiftableHeffterArray n k (cyclicDiagMatrix d f) := by
  have hInt : IsIntegerHeffterArray n k (cyclicDiagMatrix d f) :=
    isIntegerHeffterArray_cyclicDiagMatrix hn hk hd_lt hd_inj hrow_sum hcol_sum hbound hsurj
  rw [isIntegerHeffterArray_iff_cells] at hInt
  refine IsShiftableHeffterArray.of_cells_surj hn hk heven
    (fun i ↦ (hInt.2.2.2.2.1 i).1) (fun j ↦ (hInt.2.2.2.2.2 j).1)
    (fun i ↦ (hInt.2.2.2.2.1 i).2) (fun j ↦ (hInt.2.2.2.2.2 j).2)
    (fun i ↦ ?_) (fun j ↦ ?_)
    (fun i j x hA ↦ ?_) (fun m hm1 hmnk ↦ ?_)
  · have hfeq :
        (univ.filter fun j : Fin n ↦
          (cyclicDiagMatrix d f i j).isSome ∧ 0 < (cyclicDiagMatrix d f i j).getD 0) =
        (univ.filter fun c : Fin k ↦ 0 < f c i.val).image
          (fun c : Fin k ↦ ⟨(i.val + d c) % n, Nat.mod_lt _ hn⟩) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, isSome_cyclicDiagMatrix_iff, mem_image,
        Fin.ext_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨c, hc⟩, hpos⟩
        rw [cyclicDiagMatrix_eq_some hd_inj f hc, Option.getD_some] at hpos
        exact ⟨c, hpos, ((cyclicDiag_col_iff i j (hd_lt c)).mp hc).symm⟩
      · rintro ⟨c, hpos, hjeq⟩
        have hc : cyclicDiag i j = d c := (cyclicDiag_col_iff i j (hd_lt c)).mpr hjeq.symm
        refine ⟨⟨c, hc⟩, ?_⟩
        rw [cyclicDiagMatrix_eq_some hd_inj f hc, Option.getD_some]
        exact hpos
    rw [hfeq, card_image_of_injective _ (inj_row_colMap hd_lt hd_inj i)]
    exact hpos_row i.val i.isLt
  · have hfeq :
        (univ.filter fun i : Fin n ↦
          (cyclicDiagMatrix d f i j).isSome ∧ 0 < (cyclicDiagMatrix d f i j).getD 0) =
        (univ.filter fun c : Fin k ↦ 0 < f c ((j.val + n - d c) % n)).image
          (fun c : Fin k ↦ ⟨(j.val + n - d c) % n, Nat.mod_lt _ hn⟩) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, isSome_cyclicDiagMatrix_iff, mem_image,
        Fin.ext_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨c, hc⟩, hpos⟩
        have hieq : i.val = (j.val + n - d c) % n := (cyclicDiag_row_iff i j (hd_lt c)).mp hc
        rw [cyclicDiagMatrix_eq_some hd_inj f hc, Option.getD_some, hieq] at hpos
        exact ⟨c, hpos, hieq.symm⟩
      · rintro ⟨c, hpos, hieq⟩
        have hc : cyclicDiag i j = d c := (cyclicDiag_row_iff i j (hd_lt c)).mpr hieq.symm
        refine ⟨⟨c, hc⟩, ?_⟩
        rw [cyclicDiagMatrix_eq_some hd_inj f hc, Option.getD_some, ← hieq]
        exact hpos
    rw [hfeq, card_image_of_injective _ (inj_col_rowMap hd_lt hd_inj j)]
    exact hpos_col j.val j.isLt
  · rw [cyclicDiagMatrix_apply] at hA
    split_ifs at hA with h
    injection hA with hfx
    rw [← hfx]
    exact hbound h.choose i.val i.isLt
  · obtain ⟨c, i, hi, habs⟩ := hsurj m hm1 hmnk
    let iFin : Fin n := ⟨i, hi⟩
    let jFin : Fin n := ⟨(i + d c) % n, Nat.mod_lt _ hn⟩
    have hc : cyclicDiag iFin jFin = d c := (cyclicDiag_col_iff iFin jFin (hd_lt c)).mpr rfl
    exact ⟨iFin, jFin, f c i, cyclicDiagMatrix_eq_some hd_inj f hc, habs⟩

end CyclicDiagMatrix

/-! ### Section 4: Cell-Disjoint Shifted Superposition -/

section Superposition

private lemma sum_heffterShift_eq_zero {s k : ℕ} {S : Finset ℤ}
    (h0 : (0 : ℤ) ∉ S) (_hcard : #S = k) (hsum : ∑ x ∈ S, x = 0)
    (heven : Even k) (hpos : #(S.filter (0 < ·)) = k / 2) :
    ∑ y ∈ S.image (heffterShift s), y = 0 := by
  rw [sum_image (injOn_heffterShift s h0)]
  have hpart : ∑ x ∈ S, heffterShift s x =
      ∑ x ∈ S.filter (0 < ·), heffterShift s x + ∑ x ∈ S.filter (¬ 0 < ·), heffterShift s x :=
    (sum_filter_add_sum_filter_not S (0 < ·) (heffterShift s)).symm
  have hsp : ∑ x ∈ S.filter (0 < ·), heffterShift s x =
      ∑ x ∈ S.filter (0 < ·), (x + (s : ℤ)) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hxp : 0 < x := (mem_filter.mp hx).2
    simp [heffterShift_def, hxp]
  have hsn : ∑ x ∈ S.filter (¬ 0 < ·), heffterShift s x =
      ∑ x ∈ S.filter (¬ 0 < ·), (x - (s : ℤ)) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hxn : ¬ 0 < x := (mem_filter.mp hx).2
    simp [heffterShift_def, hxn]
  have hcard_neg : #(S.filter (¬ 0 < ·)) = k / 2 := by
    have htot := card_filter_add_card_filter_not (s := S) (p := (0 < ·))
    rcases heven with ⟨m, rfl⟩
    omega
  rw [hpart, hsp, hsn, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, hpos, hcard_neg]
  have hsum_split := (sum_filter_add_sum_filter_not S (0 < ·) id).symm
  simp only [id_eq] at hsum_split
  linarith

private lemma isSome_heffterSuperimpose_iff {n : ℕ} (s : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Option ℤ)) (i j : Fin n) :
    (heffterSuperimpose s A B i j).isSome ↔ (A i j).isSome ∨ (B i j).isSome := by
  rw [heffterSuperimpose_apply]
  cases A i j <;> cases B i j <;> simp

private lemma mem_rowSet_superimpose {n : ℕ} (s : ℕ)
    {A B : Matrix (Fin n) (Fin n) (Option ℤ)}
    (hdisj : ∀ i j : Fin n, ¬ ((A i j).isSome ∧ (B i j).isSome)) (i : Fin n) :
    heffterRowSet (heffterSuperimpose s A B) i =
      heffterRowSet A i ∪ (heffterRowSet B i).image (heffterShift s) := by
  ext x
  simp only [mem_heffterRowSet, mem_union, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    rw [heffterSuperimpose_apply] at hj
    cases hA : A i j with
    | some a =>
      rw [hA] at hj
      injection hj with hax
      exact Or.inl ⟨j, hax ▸ hA⟩
    | none =>
      rw [hA] at hj
      cases hB : B i j with
      | none => simp [hB] at hj
      | some b =>
        rw [hB] at hj
        simp only [Option.map_some, Option.some.injEq] at hj
        exact Or.inr ⟨b, ⟨j, hB⟩, hj⟩
  · rintro (⟨j, hj⟩ | ⟨b, ⟨j, hB⟩, rfl⟩)
    · exact ⟨j, by simp [heffterSuperimpose_apply, hj]⟩
    · refine ⟨j, ?_⟩
      cases hA : A i j with
      | none => simp [heffterSuperimpose_apply, hA, hB]
      | some a => exact False.elim (hdisj i j ⟨by simp [hA], by simp [hB]⟩)

private lemma mem_colSet_superimpose {n : ℕ} (s : ℕ)
    {A B : Matrix (Fin n) (Fin n) (Option ℤ)}
    (hdisj : ∀ i j : Fin n, ¬ ((A i j).isSome ∧ (B i j).isSome)) (j : Fin n) :
    heffterColSet (heffterSuperimpose s A B) j =
      heffterColSet A j ∪ (heffterColSet B j).image (heffterShift s) := by
  ext x
  simp only [mem_heffterColSet, mem_union, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    rw [heffterSuperimpose_apply] at hi
    cases hA : A i j with
    | some a =>
      rw [hA] at hi
      injection hi with hax
      exact Or.inl ⟨i, hax ▸ hA⟩
    | none =>
      rw [hA] at hi
      cases hB : B i j with
      | none => simp [hB] at hi
      | some b =>
        rw [hB] at hi
        simp only [Option.map_some, Option.some.injEq] at hi
        exact Or.inr ⟨b, ⟨i, hB⟩, hi⟩
  · rintro (⟨i, hi⟩ | ⟨b, ⟨i, hB⟩, rfl⟩)
    · exact ⟨i, by simp [heffterSuperimpose_apply, hi]⟩
    · refine ⟨i, ?_⟩
      cases hA : A i j with
      | none => simp [heffterSuperimpose_apply, hA, hB]
      | some a => exact False.elim (hdisj i j ⟨by simp [hA], by simp [hB]⟩)

/-- Superimposing an integer Heffter array `A` of weight `k₁` with a cell-disjoint shiftable
Heffter array `B` of weight `k₂` (shifted by `n * k₁`) yields an integer Heffter array of weight
`k₁ + k₂` whose filled cells are the union of those of `A` and `B`. -/
theorem IsIntegerHeffterArray.superimpose_shiftable {n k₁ k₂ : ℕ}
    {A B : Matrix (Fin n) (Fin n) (Option ℤ)}
    (hA : IsIntegerHeffterArray n k₁ A)
    (hB : IsShiftableHeffterArray n k₂ B)
    (hdisj : ∀ i j : Fin n, ¬ ((A i j).isSome ∧ (B i j).isSome)) :
    IsIntegerHeffterArray n (k₁ + k₂) (heffterSuperimpose (n * k₁) A B) ∧
      ∀ i j : Fin n, (heffterSuperimpose (n * k₁) A B i j).isSome ↔
        (A i j).isSome ∨ (B i j).isSome := by
  let s := n * k₁
  let C := heffterSuperimpose s A B
  have hBI : IsIntegerHeffterArray n k₂ B := hB.isIntegerHeffterArray
  have hHalfA := isIntHalfSet_iff.mp hA.isIntHalfSet
  have hHalfB := isIntHalfSet_iff.mp hBI.isIntHalfSet
  have h0B : (0 : ℤ) ∉ heffterEntries B := hBI.isIntHalfSet.zero_notMem
  have hAbsA : ∀ x ∈ heffterEntries A, x.natAbs ≤ s := fun x hx ↦
    (Finset.mem_Icc.mp (hA.isIntHalfSet.natAbs_mem_Icc hx)).2
  have hAbsB : ∀ y ∈ heffterEntries B, 1 ≤ y.natAbs ∧ y.natAbs ≤ n * k₂ := fun y hy ↦
    Finset.mem_Icc.mp (hBI.isIntHalfSet.natAbs_mem_Icc hy)
  have hDisjEntries : Disjoint (heffterEntries A) ((heffterEntries B).image (heffterShift s)) := by
    rw [disjoint_left]
    intro x hxA hxB
    rcases mem_image.mp hxB with ⟨y, hyB, rfl⟩
    have hy0 : y ≠ 0 := fun h ↦ h0B (h ▸ hyB)
    have h1 := hAbsA _ hxA
    have h2 := (hAbsB y hyB).1
    have h3 := natAbs_heffterShift s hy0
    omega
  have hEntriesC : heffterEntries C =
      heffterEntries A ∪ (heffterEntries B).image (heffterShift s) := by
    ext x
    rw [mem_union, mem_image]
    refine ⟨?_, ?_⟩
    · intro hxC
      rcases mem_heffterEntries.mp hxC with ⟨i, j, hij⟩
      have hmem : x ∈ heffterRowSet C i := mem_heffterRowSet.mpr ⟨j, hij⟩
      rw [mem_rowSet_superimpose s hdisj i, mem_union] at hmem
      rcases hmem with hxA | hxB
      · exact Or.inl (subset_heffterEntries_row A i hxA)
      · rcases mem_image.mp hxB with ⟨y, hy, rfl⟩
        exact Or.inr ⟨y, subset_heffterEntries_row B i hy, rfl⟩
    · rintro (hxA | ⟨y, hyB, rfl⟩)
      · rcases mem_heffterEntries.mp hxA with ⟨i, j, hAij⟩
        exact mem_heffterEntries.mpr ⟨i, j, by simp [C, heffterSuperimpose_apply, hAij]⟩
      · rcases mem_heffterEntries.mp hyB with ⟨i, j, hBij⟩
        refine mem_heffterEntries.mpr ⟨i, j, ?_⟩
        cases hAij : A i j with
        | none => simp [C, heffterSuperimpose_apply, hAij, hBij]
        | some a => exact False.elim (hdisj i j ⟨by simp [hAij], by simp [hBij]⟩)
  refine ⟨?_, fun i j ↦ isSome_heffterSuperimpose_iff s A B i j⟩
  rw [isIntegerHeffterArray_iff]
  refine ⟨hA.n_pos, by have := hA.k_pos; omega, ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · intro i₁ j₁ i₂ j₂ x h₁ h₂
    rw [heffterSuperimpose_apply] at h₁ h₂
    cases hA₁ : A i₁ j₁ with
    | some a₁ =>
      rw [hA₁] at h₁
      injection h₁ with ha₁
      subst ha₁
      cases hA₂ : A i₂ j₂ with
      | some a₂ =>
        rw [hA₂] at h₂
        injection h₂ with ha₂
        exact hA.entry_unique hA₁ (ha₂ ▸ hA₂)
      | none =>
        rw [hA₂] at h₂
        cases hB₂ : B i₂ j₂ with
        | none => simp [hB₂] at h₂
        | some b₂ =>
          rw [hB₂] at h₂
          simp only [Option.map_some, Option.some.injEq] at h₂
          have hxA : a₁ ∈ heffterEntries A := mem_heffterEntries.mpr ⟨i₁, j₁, hA₁⟩
          have hxB : a₁ ∈ (heffterEntries B).image (heffterShift s) :=
            mem_image.mpr ⟨b₂, mem_heffterEntries.mpr ⟨i₂, j₂, hB₂⟩, h₂⟩
          exact False.elim (disjoint_left.mp hDisjEntries hxA hxB)
    | none =>
      rw [hA₁] at h₁
      cases hB₁ : B i₁ j₁ with
      | none => simp [hB₁] at h₁
      | some b₁ =>
        rw [hB₁] at h₁
        simp only [Option.map_some, Option.some.injEq] at h₁
        cases hA₂ : A i₂ j₂ with
        | some a₂ =>
          rw [hA₂] at h₂
          injection h₂ with ha₂
          have hxA : x ∈ heffterEntries A := mem_heffterEntries.mpr ⟨i₂, j₂, ha₂ ▸ hA₂⟩
          have hxB : x ∈ (heffterEntries B).image (heffterShift s) :=
            mem_image.mpr ⟨b₁, mem_heffterEntries.mpr ⟨i₁, j₁, hB₁⟩, h₁⟩
          exact False.elim (disjoint_left.mp hDisjEntries hxA hxB)
        | none =>
          rw [hA₂] at h₂
          cases hB₂ : B i₂ j₂ with
          | none => simp [hB₂] at h₂
          | some b₂ =>
            rw [hB₂] at h₂
            simp only [Option.map_some, Option.some.injEq] at h₂
            have hb_eq : b₁ = b₂ := injOn_heffterShift s h0B
              (mem_heffterEntries.mpr ⟨i₁, j₁, hB₁⟩)
              (mem_heffterEntries.mpr ⟨i₂, j₂, hB₂⟩) (h₁.trans h₂.symm)
            exact hBI.entry_unique hB₁ (hb_eq ▸ hB₂)
  · rw [hEntriesC, isIntHalfSet_iff]
    have hnk_add : n * (k₁ + k₂) = s + n * k₂ := by dsimp [s]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hxA | hxB
      · have hb := hHalfA.1 x hxA
        omega
      · rcases mem_image.mp hxB with ⟨y, hyB, rfl⟩
        have hy0 : y ≠ 0 := fun h ↦ h0B (h ▸ hyB)
        have hb := hAbsB y hyB
        have hsh := natAbs_heffterShift s hy0
        omega
    · rw [mem_union, not_or]
      refine ⟨hA.isIntHalfSet.zero_notMem, ?_⟩
      rintro hxB
      rcases mem_image.mp hxB with ⟨y, hyB, hy0eq⟩
      have hy0 : y ≠ 0 := fun h ↦ h0B (h ▸ hyB)
      have hb := (hAbsB y hyB).1
      have hsh := natAbs_heffterShift s hy0
      rw [hy0eq] at hsh
      omega
    · intro x hx hnx
      rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hnx with hnxA | hnxB
      · exact hA.isIntHalfSet.neg_notMem hxA hnxA
      · rcases mem_image.mp hnxB with ⟨y, hyB, hyx⟩
        have hy0 : y ≠ 0 := fun h ↦ h0B (h ▸ hyB)
        have h1 := hAbsA x hxA
        have h2 := (hAbsB y hyB).1
        have h3 := natAbs_heffterShift s hy0
        have h4 : (heffterShift s y).natAbs = x.natAbs := by rw [hyx, Int.natAbs_neg]
        omega
      · rcases mem_image.mp hxB with ⟨y, hyB, hyx⟩
        have hy0 : y ≠ 0 := fun h ↦ h0B (h ▸ hyB)
        have h1 := hAbsA (-x) hnxA
        have h2 := (hAbsB y hyB).1
        have h3 := natAbs_heffterShift s hy0
        rw [hyx] at h3
        omega
      · rcases mem_image.mp hxB with ⟨y₁, hy₁, rfl⟩
        rcases mem_image.mp hnxB with ⟨y₂, hy₂, hy₂eq⟩
        have heq_neg : y₂ = -y₁ := by
          simp only [heffterShift_def] at hy₂eq
          split_ifs at hy₂eq <;> omega
        exact hBI.isIntHalfSet.neg_notMem hy₁ (heq_neg ▸ hy₂)
    · intro x hx1 hxnk
      by_cases hle : x ≤ s
      · rcases hHalfA.2.2.2 x hx1 hle with hxA | hnxA
        · exact Or.inl (mem_union_left _ hxA)
        · exact Or.inr (mem_union_left _ hnxA)
      · have hsub1 : 1 ≤ x - s := by omega
        have hsub2 : x - s ≤ n * k₂ := by omega
        rcases hHalfB.2.2.2 (x - s) hsub1 hsub2 with hyB | hnyB
        · refine Or.inl (mem_union_right _ (mem_image.mpr ⟨x - s, hyB, ?_⟩))
          rw [heffterShift_def]
          split_ifs <;> omega
        · refine Or.inr (mem_union_right _ (mem_image.mpr ⟨-(x - s), hnyB, ?_⟩))
          rw [heffterShift_def]
          split_ifs <;> omega
  · rw [mem_rowSet_superimpose s hdisj i]
    have hdisj_row : Disjoint (heffterRowSet A i)
        ((heffterRowSet B i).image (heffterShift s)) :=
      hDisjEntries.mono (subset_heffterEntries_row A i)
        (image_subset_iff.mpr fun y hy ↦ mem_image_of_mem _ (subset_heffterEntries_row B i hy))
    have h0_rowB : (0 : ℤ) ∉ heffterRowSet B i := fun h0 ↦
      h0B (subset_heffterEntries_row B i h0)
    rw [card_union_of_disjoint hdisj_row, card_image_of_injOn (injOn_heffterShift s h0_rowB),
      hA.card_row i, hBI.card_row i, sum_union hdisj_row, hA.sum_row i, zero_add]
    exact ⟨rfl, sum_heffterShift_eq_zero h0_rowB (hBI.card_row i) (hBI.sum_row i)
      hB.even_k (hB.card_pos_row i)⟩
  · rw [mem_colSet_superimpose s hdisj j]
    have hdisj_col : Disjoint (heffterColSet A j)
        ((heffterColSet B j).image (heffterShift s)) :=
      hDisjEntries.mono (subset_heffterEntries_col A j)
        (image_subset_iff.mpr fun y hy ↦ mem_image_of_mem _ (subset_heffterEntries_col B j hy))
    have h0_colB : (0 : ℤ) ∉ heffterColSet B j := fun h0 ↦
      h0B (subset_heffterEntries_col B j h0)
    rw [card_union_of_disjoint hdisj_col, card_image_of_injOn (injOn_heffterShift s h0_colB),
      hA.card_col j, hBI.card_col j, sum_union hdisj_col, hA.sum_col j, zero_add]
    exact ⟨rfl, sum_heffterShift_eq_zero h0_colB (hBI.card_col j) (hBI.sum_col j)
      hB.even_k (hB.card_pos_col j)⟩

/-- Superimposing two cell-disjoint shiftable Heffter arrays of weights `k₁` and `k₂` yields a
shiftable Heffter array of weight `k₁ + k₂`. -/
theorem IsShiftableHeffterArray.superimpose {n k₁ k₂ : ℕ}
    {A B : Matrix (Fin n) (Fin n) (Option ℤ)}
    (hA : IsShiftableHeffterArray n k₁ A)
    (hB : IsShiftableHeffterArray n k₂ B)
    (hdisj : ∀ i j : Fin n, ¬ ((A i j).isSome ∧ (B i j).isSome)) :
    IsShiftableHeffterArray n (k₁ + k₂) (heffterSuperimpose (n * k₁) A B) ∧
      ∀ i j : Fin n, (heffterSuperimpose (n * k₁) A B i j).isSome ↔
        (A i j).isSome ∨ (B i j).isSome := by
  let s := n * k₁
  obtain ⟨hIntC, hsupp⟩ := hA.isIntegerHeffterArray.superimpose_shiftable hB hdisj
  have hBI : IsIntegerHeffterArray n k₂ B := hB.isIntegerHeffterArray
  have h0B : (0 : ℤ) ∉ heffterEntries B := hBI.isIntHalfSet.zero_notMem
  have hhalf_add : k₁ / 2 + k₂ / 2 = (k₁ + k₂) / 2 := by
    rcases hA.even_k with ⟨m₁, rfl⟩
    rcases hB.even_k with ⟨m₂, rfl⟩
    omega
  refine ⟨?_, hsupp⟩
  rw [isShiftableHeffterArray_iff]
  refine ⟨hIntC, hA.even_k.add hB.even_k, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [mem_rowSet_superimpose s hdisj i, filter_union]
    have hdisj_f : Disjoint ((heffterRowSet A i).filter (0 < ·))
        (((heffterRowSet B i).image (heffterShift s)).filter (0 < ·)) := by
      rw [disjoint_left]
      intro x hxA hxB
      rcases mem_image.mp (mem_filter.mp hxB).1 with ⟨y, hyB, rfl⟩
      have hy0 : y ≠ 0 := fun h ↦ h0B (h ▸ subset_heffterEntries_row B i hyB)
      have h1 := (Finset.mem_Icc.mp (hA.isIntegerHeffterArray.isIntHalfSet.natAbs_mem_Icc
        (subset_heffterEntries_row A i (mem_filter.mp hxA).1))).2
      have h2 := (Finset.mem_Icc.mp (hBI.isIntHalfSet.natAbs_mem_Icc
        (subset_heffterEntries_row B i hyB))).1
      have h3 := natAbs_heffterShift s hy0
      omega
    have himg_f : ((heffterRowSet B i).image (heffterShift s)).filter (0 < ·) =
        ((heffterRowSet B i).filter (0 < ·)).image (heffterShift s) := by
      ext x
      simp only [mem_filter, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨y, hy, rfl⟩, hpos⟩
        exact ⟨y, ⟨hy, (heffterShift_pos_iff s y).mp hpos⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hpos⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (heffterShift_pos_iff s y).mpr hpos⟩
    have h0_fB : (0 : ℤ) ∉ (heffterRowSet B i).filter (0 < ·) := by simp
    rw [card_union_of_disjoint hdisj_f, himg_f,
      card_image_of_injOn (injOn_heffterShift s h0_fB), hA.card_pos_row i, hB.card_pos_row i,
      hhalf_add]
  · rw [mem_colSet_superimpose s hdisj j, filter_union]
    have hdisj_f : Disjoint ((heffterColSet A j).filter (0 < ·))
        (((heffterColSet B j).image (heffterShift s)).filter (0 < ·)) := by
      rw [disjoint_left]
      intro x hxA hxB
      rcases mem_image.mp (mem_filter.mp hxB).1 with ⟨y, hyB, rfl⟩
      have hy0 : y ≠ 0 := fun h ↦ h0B (h ▸ subset_heffterEntries_col B j hyB)
      have h1 := (Finset.mem_Icc.mp (hA.isIntegerHeffterArray.isIntHalfSet.natAbs_mem_Icc
        (subset_heffterEntries_col A j (mem_filter.mp hxA).1))).2
      have h2 := (Finset.mem_Icc.mp (hBI.isIntHalfSet.natAbs_mem_Icc
        (subset_heffterEntries_col B j hyB))).1
      have h3 := natAbs_heffterShift s hy0
      omega
    have himg_f : ((heffterColSet B j).image (heffterShift s)).filter (0 < ·) =
        ((heffterColSet B j).filter (0 < ·)).image (heffterShift s) := by
      ext x
      simp only [mem_filter, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨y, hy, rfl⟩, hpos⟩
        exact ⟨y, ⟨hy, (heffterShift_pos_iff s y).mp hpos⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hpos⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (heffterShift_pos_iff s y).mpr hpos⟩
    have h0_fB : (0 : ℤ) ∉ (heffterColSet B j).filter (0 < ·) := by simp
    rw [card_union_of_disjoint hdisj_f, himg_f,
      card_image_of_injOn (injOn_heffterShift s h0_fB), hA.card_pos_col j, hB.card_pos_col j,
      hhalf_add]

end Superposition

end BlockDesign
