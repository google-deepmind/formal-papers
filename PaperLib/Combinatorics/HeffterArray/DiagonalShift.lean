module

public import PaperLib.Combinatorics.HeffterArray.Defs

/-!
# Balanced Shiftable Arrays, Four-Diagonal Blocks, and List Overlays

Infrastructure for shiftable partial integer arrays used to construct relative Heffter arrays:
- `IsBalancedShiftable`, `shiftEntry`, `shiftArray`, sign/count/disjointness/support invariance,
  and row/column sum preservation under shifting.
- Four-diagonal balanced shiftable arrays `sh1Array` (4 consecutive diagonals, support
  `[1, 4n + 1] \ {2n + 1}`) and `sh2Array` (two pairs of adjacent diagonals, support
  `[1, 4n + 2] \ {n + 1, 3n + 2}`).
- Block-diagonal index `blockDiagIdx`, `disjointCells_of_blockDiag`, and `2 × 2` block-diagonal
  balanced shiftable arrays `sh1BlockArray`, `sh2BlockArray`, and `sh3BlockArray`.
- List overlay `overlayList` with `Pairwise DisjointCells` additivity for counts, sums, supports,
  and cell disjointness against external arrays.

## Main declarations

- `HeffterArray.IsBalancedShiftable`, `HeffterArray.shiftEntry`, `HeffterArray.shiftArray`,
  `HeffterArray.isBalancedShiftable_shiftArray`, `HeffterArray.rowSum_shiftArray`,
  `HeffterArray.colSum_shiftArray`, `HeffterArray.rowSum_shiftArray_eq_zero`,
  `HeffterArray.colSum_shiftArray_eq_zero`, `HeffterArray.supportFinset_shiftArray`.
- `HeffterArray.sh1Array`, `HeffterArray.isBalancedShiftable_sh1Array`,
  `HeffterArray.rowSum_sh1Array`, `HeffterArray.colSum_sh1Array`,
  `HeffterArray.supportFinset_sh1Array`, `HeffterArray.sh2Array`,
  `HeffterArray.isBalancedShiftable_sh2Array`, `HeffterArray.rowSum_sh2Array`,
  `HeffterArray.colSum_sh2Array`, `HeffterArray.supportFinset_sh2Array`.
- `HeffterArray.blockDiagIdx`, `HeffterArray.disjointCells_of_blockDiag`,
  `HeffterArray.sh1BlockArray`, `HeffterArray.isBalancedShiftable_sh1BlockArray`,
  `HeffterArray.supportFinset_sh1BlockArray`, `HeffterArray.sh2BlockArray`,
  `HeffterArray.isBalancedShiftable_sh2BlockArray`, `HeffterArray.supportFinset_sh2BlockArray`,
  `HeffterArray.sh3BlockArray`, `HeffterArray.isBalancedShiftable_sh3BlockArray`,
  `HeffterArray.supportFinset_sh3BlockArray`.
- `HeffterArray.overlayList`, `HeffterArray.disjointCells_overlayList_left`,
  `HeffterArray.disjointCells_overlayList_right`, `HeffterArray.rowCount_overlayList`,
  `HeffterArray.colCount_overlayList`, `HeffterArray.rowSum_overlayList`,
  `HeffterArray.colSum_overlayList`, `HeffterArray.supportFinset_overlayList`.

## References

* Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
  $\mathrm{H}_k(n;k)$*, arXiv:2609.24399 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace HeffterArray
open scoped Finset

/-! ### Balanced shiftable arrays and shift invariance -/

section Shiftable

/-- Predicate asserting that every filled entry of `B` is nonzero and each row and column
contains `c` positive entries and `c` negative entries. -/
def IsBalancedShiftable {n : ℕ} (c : ℕ) (B : Fin n → Fin n → Option ℤ) : Prop :=
  (∀ i j z, B i j = some z → z ≠ 0) ∧
  (∀ i, #(Finset.univ.filter fun j ↦ 0 < (B i j).getD 0) = c) ∧
  (∀ i, #(Finset.univ.filter fun j ↦ (B i j).getD 0 < 0) = c) ∧
  (∀ j, #(Finset.univ.filter fun i ↦ 0 < (B i j).getD 0) = c) ∧
  (∀ j, #(Finset.univ.filter fun i ↦ (B i j).getD 0 < 0) = c)

lemma isBalancedShiftable_def {n : ℕ} (c : ℕ) (B : Fin n → Fin n → Option ℤ) :
    IsBalancedShiftable c B = ((∀ i j z, B i j = some z → z ≠ 0) ∧
      (∀ i, #(Finset.univ.filter fun j ↦ 0 < (B i j).getD 0) = c) ∧
      (∀ i, #(Finset.univ.filter fun j ↦ (B i j).getD 0 < 0) = c) ∧
      (∀ j, #(Finset.univ.filter fun i ↦ 0 < (B i j).getD 0) = c) ∧
      (∀ j, #(Finset.univ.filter fun i ↦ (B i j).getD 0 < 0) = c)) := rfl

lemma isBalancedShiftable_iff {n c : ℕ} {B : Fin n → Fin n → Option ℤ} :
    IsBalancedShiftable c B ↔ (∀ i j z, B i j = some z → z ≠ 0) ∧
      (∀ i, #(Finset.univ.filter fun j ↦ 0 < (B i j).getD 0) = c) ∧
      (∀ i, #(Finset.univ.filter fun j ↦ (B i j).getD 0 < 0) = c) ∧
      (∀ j, #(Finset.univ.filter fun i ↦ 0 < (B i j).getD 0) = c) ∧
      (∀ j, #(Finset.univ.filter fun i ↦ (B i j).getD 0 < 0) = c) := Iff.rfl

/-- Transpose invariance of `IsBalancedShiftable`. -/
theorem IsBalancedShiftable.transpose {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) : IsBalancedShiftable c (transposeArray B) :=
  ⟨fun i j z h ↦ hB.1 j i z h, hB.2.2.2.1, hB.2.2.2.2, hB.2.1, hB.2.2.1⟩

/-- Every row of a balanced `c`-shiftable array has `2 * c` filled entries. -/
theorem IsBalancedShiftable.rowCount_eq {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) (i : Fin n) : rowCount B i = 2 * c := by
  rw [rowCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun j ↦ 0 < (B i j).getD 0)
      (Finset.univ.filter fun j ↦ (B i j).getD 0 < 0) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun j ↦ (B i j).isSome) =
      (Finset.univ.filter fun j ↦ 0 < (B i j).getD 0) ∪
        (Finset.univ.filter fun j ↦ (B i j).getD 0 < 0) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases h : B i j with | none => simp | some z =>
      have := hB.1 i j z h; simp only [Option.isSome_some, Option.getD_some, true_iff]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hB.2.1 i, hB.2.2.1 i, two_mul]

/-- Every column of a balanced `c`-shiftable array has `2 * c` filled entries. -/
theorem IsBalancedShiftable.colCount_eq {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) (j : Fin n) : colCount B j = 2 * c :=
  (hB.transpose).rowCount_eq j

/-- Shift an integer `z` away from zero by `x`: add `x` if `0 < z`, else subtract `x`. -/
def shiftEntry (x : ℕ) (z : ℤ) : ℤ := if 0 < z then z + x else z - x

lemma shiftEntry_def (x : ℕ) (z : ℤ) : shiftEntry x z = if 0 < z then z + x else z - x := rfl

@[simp] lemma shiftEntry_pos {x : ℕ} {z : ℤ} (hz : 0 < z) : shiftEntry x z = z + x := by
  simp [shiftEntry, hz]

@[simp] lemma shiftEntry_neg {x : ℕ} {z : ℤ} (hz : z < 0) : shiftEntry x z = z - x := by
  simp [shiftEntry, show ¬ 0 < z by omega]

private lemma shiftEntry_pos_iff {x : ℕ} {z : ℤ} : 0 < shiftEntry x z ↔ 0 < z := by
  by_cases h : 0 < z <;> simp [shiftEntry, h] <;> omega

private lemma shiftEntry_neg_iff {x : ℕ} {z : ℤ} (hz : z ≠ 0) : shiftEntry x z < 0 ↔ z < 0 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [h]; omega
  · exact (hz rfl).elim
  · simp [h, show ¬ z < 0 by omega]; omega

private lemma natAbs_shiftEntry (x : ℕ) (z : ℤ) : (shiftEntry x z).natAbs = z.natAbs + x := by
  by_cases hz : 0 < z <;> simp [shiftEntry, hz] <;> omega

/-- Shift all filled entries of an `Option ℤ` partial array away from zero by `x`. -/
def shiftArray {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) : Fin n → Fin n → Option ℤ :=
  mapArray (shiftEntry x) B

lemma shiftArray_def {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) :
    shiftArray x B = mapArray (shiftEntry x) B := rfl

@[simp] lemma shiftArray_apply {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) (i j : Fin n) :
    shiftArray x B i j = (B i j).map (shiftEntry x) := rfl

@[simp] lemma rowCount_shiftArray {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) (i : Fin n) :
    rowCount (shiftArray x B) i = rowCount B i := rowCount_mapArray _ _ _

@[simp] lemma colCount_shiftArray {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) (j : Fin n) :
    colCount (shiftArray x B) j = colCount B j := colCount_mapArray _ _ _

lemma transposeArray_shiftArray {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) :
    transposeArray (shiftArray x B) = shiftArray x (transposeArray B) := rfl

lemma disjointCells_shiftArray_left {n : ℕ} (x : ℕ) (A B : Fin n → Fin n → Option ℤ) :
    DisjointCells (shiftArray x A) B ↔ DisjointCells A B := by simp [disjointCells_iff]

lemma disjointCells_shiftArray_right {n : ℕ} (x : ℕ) (A B : Fin n → Fin n → Option ℤ) :
    DisjointCells A (shiftArray x B) ↔ DisjointCells A B := by simp [disjointCells_iff]

private lemma filter_shiftArray_pos {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) (i : Fin n) :
    (Finset.univ.filter fun j ↦ 0 < (shiftArray x B i j).getD 0) =
      Finset.univ.filter fun j ↦ 0 < (B i j).getD 0 := by
  refine Finset.filter_congr fun j _ ↦ ?_; cases h : B i j <;> simp [h, shiftEntry_pos_iff]

private lemma filter_shiftArray_neg {n : ℕ} (x : ℕ) {B : Fin n → Fin n → Option ℤ}
    (hnz : ∀ i j z, B i j = some z → z ≠ 0) (i : Fin n) :
    (Finset.univ.filter fun j ↦ (shiftArray x B i j).getD 0 < 0) =
      Finset.univ.filter fun j ↦ (B i j).getD 0 < 0 := by
  refine Finset.filter_congr fun j _ ↦ ?_
  cases h : B i j with | none => simp [h] | some w => simp [h, shiftEntry_neg_iff (hnz i j w h)]

/-- Shifting a balanced `c`-shiftable array preserves `IsBalancedShiftable c`. -/
@[simp] theorem isBalancedShiftable_shiftArray {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) (x : ℕ) : IsBalancedShiftable c (shiftArray x B) := by
  refine ⟨fun i j z hz ↦ ?_, fun i ↦ by rw [filter_shiftArray_pos, hB.2.1 i],
    fun i ↦ by rw [filter_shiftArray_neg x hB.1, hB.2.2.1 i],
    fun j ↦ by simpa [transposeArray_shiftArray, transposeArray_apply] using
      (filter_shiftArray_pos x (transposeArray B) j) ▸ hB.2.2.2.1 j,
    fun j ↦ by simpa [transposeArray_shiftArray, transposeArray_apply] using
      (filter_shiftArray_neg x (fun a b w h ↦ hB.1 b a w h) j) ▸ hB.2.2.2.2 j⟩
  simp only [shiftArray_apply, Option.map_eq_some_iff] at hz; rcases hz with ⟨w, hw, rfl⟩
  have := hB.1 i j w hw; by_cases hpos : 0 < w <;> simp [shiftEntry, hpos] <;> omega

/-- Shifting a balanced shiftable array preserves every row sum. -/
theorem rowSum_shiftArray {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) (x : ℕ) (i : Fin n) :
    rowSum (shiftArray x B) i = rowSum B i := by
  simp only [rowSum_def, shiftArray_apply]
  have hterm : ∀ j : Fin n, ((B i j).map (shiftEntry x)).getD 0 =
      (B i j).getD 0 + (if 0 < (B i j).getD 0 then (x : ℤ) else 0) -
        (if (B i j).getD 0 < 0 then (x : ℤ) else 0) := by
    intro j; cases h : B i j with | none => simp | some z =>
      rcases lt_or_gt_of_ne (hB.1 i j z h) with hlt | hgt
      · have hn : ¬ 0 < z := by omega
        simp only [Option.map_some, Option.getD_some, shiftEntry_neg hlt, hlt, hn, ↓reduceIte]
        omega
      · have hn : ¬ z < 0 := by omega
        simp only [Option.map_some, Option.getD_some, shiftEntry_pos hgt, hgt, hn, ↓reduceIte]
        omega
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, hB.2.1 i, hB.2.2.1 i]; omega

/-- Shifting a balanced shiftable array preserves every column sum. -/
theorem colSum_shiftArray {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) (x : ℕ) (j : Fin n) :
    colSum (shiftArray x B) j = colSum B j := rowSum_shiftArray hB.transpose x j

/-- Shifting a balanced shiftable array with zero row sum yields zero row sum. -/
theorem rowSum_shiftArray_eq_zero {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) (x : ℕ) {i : Fin n} (hrow : rowSum B i = 0) :
    rowSum (shiftArray x B) i = 0 := (rowSum_shiftArray hB x i).trans hrow

/-- Shifting a balanced shiftable array with zero column sum yields zero column sum. -/
theorem colSum_shiftArray_eq_zero {n c : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsBalancedShiftable c B) (x : ℕ) {j : Fin n} (hcol : colSum B j = 0) :
    colSum (shiftArray x B) j = 0 := (colSum_shiftArray hB x j).trans hcol

/-- Shifting an array by `x` shifts its support finset by `+ x`. -/
@[simp] theorem supportFinset_shiftArray {n : ℕ} (x : ℕ) (B : Fin n → Fin n → Option ℤ) :
    supportFinset (shiftArray x B) = (supportFinset B).image (· + x) := by
  ext m; simp only [mem_supportFinset, Finset.mem_image, shiftArray_apply, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, j, z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w.natAbs, ⟨i, j, w, hw, rfl⟩, (natAbs_shiftEntry x w).symm⟩
  · rintro ⟨a, ⟨i, j, w, hw, rfl⟩, rfl⟩
    exact ⟨i, j, shiftEntry x w, ⟨w, hw, rfl⟩, natAbs_shiftEntry x w⟩

end Shiftable

/-! ### Four-diagonal balanced shiftable arrays `sh1Array` and `sh2Array` -/

section FourDiagShiftable

private def fourDiagArray {n : ℕ} (d₀ d₁ d₂ d₃ : Fin n) (f₀ f₁ f₂ f₃ : Fin n → ℤ) :
    Fin n → Fin n → Option ℤ := fun r col ↦
  let d := col - r
  if d = d₀ then some (f₀ r) else if d = d₁ then some (f₁ r)
  else if d = d₂ then some (f₂ r) else if d = d₃ then some (f₃ r) else none

private lemma fourDiagArray_mem_diags {n : ℕ} {d₀ d₁ d₂ d₃ : Fin n} {f₀ f₁ f₂ f₃ : Fin n → ℤ}
    {r col : Fin n} (h : (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃ r col).isSome) :
    col - r ∈ ({d₀, d₁, d₂, d₃} : Finset (Fin n)) := by
  simp only [fourDiagArray] at h; split_ifs at h with h0 h1 h2 h3 <;> simp_all

private lemma fourDiag_diag_term {M : Type*} [AddCommMonoid M] {n : ℕ}
    {d₀ d₁ d₂ d₃ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h03 : d₀ ≠ d₃)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (a₀ a₁ a₂ a₃ : Option ℤ) (g : Option ℤ → M) (hg : g none = 0) (d : Fin n) :
    g (if d = d₀ then a₀ else if d = d₁ then a₁ else if d = d₂ then a₂
        else if d = d₃ then a₃ else none) = (if d = d₀ then g a₀ else 0) +
      (if d = d₁ then g a₁ else 0) + (if d = d₂ then g a₂ else 0) +
      (if d = d₃ then g a₃ else 0) := by
  by_cases e0 : d = d₀; · subst e0; simp [h01, h02, h03]
  · by_cases e1 : d = d₁; · subst e1; simp [e0, h12, h13]
    · by_cases e2 : d = d₂; · subst e2; simp [e0, e1, h23]
      · by_cases e3 : d = d₃; · subst e3; simp [e0, e1, e2]
        · simp [e0, e1, e2, e3, hg]

private lemma sum_row_fourDiagArray {M : Type*} [AddCommMonoid M] {n : ℕ}
    {d₀ d₁ d₂ d₃ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h03 : d₀ ≠ d₃)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (f₀ f₁ f₂ f₃ : Fin n → ℤ) (g : Option ℤ → M) (hg : g none = 0) (r : Fin n) :
    ∑ col : Fin n, g (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃ r col) =
      g (some (f₀ r)) + g (some (f₁ r)) + g (some (f₂ r)) + g (some (f₃ r)) := by
  have : NeZero n := ⟨d₀.pos.ne'⟩
  rw [← Fintype.sum_equiv (Equiv.addLeft r)
    (fun d ↦ g (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃ r (r + d))) _ (fun _ ↦ rfl)]
  have hval : ∀ d : Fin n, g (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃ r (r + d)) =
      (if d = d₀ then g (some (f₀ r)) else 0) + (if d = d₁ then g (some (f₁ r)) else 0) +
        (if d = d₂ then g (some (f₂ r)) else 0) + (if d = d₃ then g (some (f₃ r)) else 0) :=
    fun d ↦ by
      simpa only [fourDiagArray, add_sub_cancel_left] using fourDiag_diag_term h01 h02 h03
        h12 h13 h23 (some (f₀ r)) (some (f₁ r)) (some (f₂ r)) (some (f₃ r)) g hg d
  simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_col_fourDiagArray {M : Type*} [AddCommMonoid M] {n : ℕ}
    {d₀ d₁ d₂ d₃ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h03 : d₀ ≠ d₃)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (f₀ f₁ f₂ f₃ : Fin n → ℤ) (g : Option ℤ → M) (hg : g none = 0) (col : Fin n) :
    ∑ r : Fin n, g (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃ r col) =
      g (some (f₀ (col - d₀))) + g (some (f₁ (col - d₁))) +
        g (some (f₂ (col - d₂))) + g (some (f₃ (col - d₃))) := by
  have : NeZero n := ⟨d₀.pos.ne'⟩
  rw [← Fintype.sum_equiv (Equiv.subLeft col)
    (fun d ↦ g (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃ (col - d) col)) _ (fun _ ↦ rfl)]
  have hval : ∀ d : Fin n, g (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃ (col - d) col) =
      (if d = d₀ then g (some (f₀ (col - d))) else 0) +
        (if d = d₁ then g (some (f₁ (col - d))) else 0) +
        (if d = d₂ then g (some (f₂ (col - d))) else 0) +
        (if d = d₃ then g (some (f₃ (col - d))) else 0) := fun d ↦ by
    simpa only [fourDiagArray, Equiv.subLeft_apply, sub_sub_cancel] using
      fourDiag_diag_term h01 h02 h03 h12 h13 h23 (some (f₀ (col - d)))
        (some (f₁ (col - d))) (some (f₂ (col - d))) (some (f₃ (col - d))) g hg d
  simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isBalancedShiftable_fourDiagArray {n : ℕ}
    {d₀ d₁ d₂ d₃ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h03 : d₀ ≠ d₃)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    {f₀ f₁ f₂ f₃ : Fin n → ℤ} (hf0 : ∀ r, 0 < f₀ r) (hf1 : ∀ r, f₁ r < 0)
    (hf2 : ∀ r, f₂ r < 0) (hf3 : ∀ r, 0 < f₃ r) :
    IsBalancedShiftable 2 (fourDiagArray d₀ d₁ d₂ d₃ f₀ f₁ f₂ f₃) := by
  refine ⟨fun r col z hz ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun col ↦ ?_, fun col ↦ ?_⟩
  · simp only [fourDiagArray] at hz; split_ifs at hz with h0 h1 h2 h3
    · have := hf0 r; cases hz; omega
    · have := hf1 r; cases hz; omega
    · have := hf2 r; cases hz; omega
    · have := hf3 r; cases hz; omega
  · rw [Finset.card_filter, sum_row_fourDiagArray h01 h02 h03 h12 h13 h23 _ _ _ _
      (fun o ↦ if 0 < o.getD 0 then 1 else 0) (by simp) r]
    simp [hf0 r, hf3 r, show ¬ 0 < f₁ r by have := hf1 r; omega,
      show ¬ 0 < f₂ r by have := hf2 r; omega]
  · rw [Finset.card_filter, sum_row_fourDiagArray h01 h02 h03 h12 h13 h23 _ _ _ _
      (fun o ↦ if o.getD 0 < 0 then 1 else 0) (by simp) r]
    simp [hf1 r, hf2 r, show ¬ f₀ r < 0 by have := hf0 r; omega,
      show ¬ f₃ r < 0 by have := hf3 r; omega]
  · rw [Finset.card_filter, sum_col_fourDiagArray h01 h02 h03 h12 h13 h23 _ _ _ _
      (fun o ↦ if 0 < o.getD 0 then 1 else 0) (by simp) col]
    simp [hf0 (col - d₀), hf3 (col - d₃),
      show ¬ 0 < f₁ (col - d₁) by have := hf1 (col - d₁); omega,
      show ¬ 0 < f₂ (col - d₂) by have := hf2 (col - d₂); omega]
  · rw [Finset.card_filter, sum_col_fourDiagArray h01 h02 h03 h12 h13 h23 _ _ _ _
      (fun o ↦ if o.getD 0 < 0 then 1 else 0) (by simp) col]
    simp [hf1 (col - d₁), hf2 (col - d₂),
      show ¬ f₀ (col - d₀) < 0 by have := hf0 (col - d₀); omega,
      show ¬ f₃ (col - d₃) < 0 by have := hf3 (col - d₃); omega]

private lemma image_add_val_add {n : ℕ} [NeZero n] (δ : Fin n) (s : ℕ) :
    Finset.univ.image (fun r : Fin n ↦ (r + δ).val + s) = Finset.Ico s (s + n) := by
  ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico]
  exact ⟨fun ⟨r, h⟩ ↦ ⟨h ▸ Nat.le_add_left _ _, by have := (r + δ).isLt; omega⟩,
    fun ⟨hs, hmn⟩ ↦ ⟨⟨m - s, by omega⟩ - δ, by rw [sub_add_cancel]; dsimp; omega⟩⟩

private lemma support_fourDiag_natAbs {n : ℕ} [NeZero n] {d₀ d₁ d₂ d₃ : Fin n}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h03 : d₀ ≠ d₃) (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (δ : Fin n) (s₀ s₁ s₂ s₃ : ℕ) :
    supportFinset (fourDiagArray d₀ d₁ d₂ d₃ (fun r ↦ (r.val : ℤ) + s₀)
      (fun r ↦ -((r.val : ℤ) + s₁)) (fun r ↦ -(((r + δ).val : ℤ) + s₂))
      (fun r ↦ ((r + δ).val : ℤ) + s₃)) =
      Finset.Ico s₀ (s₀ + n) ∪ Finset.Ico s₁ (s₁ + n) ∪
        Finset.Ico s₂ (s₂ + n) ∪ Finset.Ico s₃ (s₃ + n) := by
  rw [← image_add_val_add 0 s₀, ← image_add_val_add 0 s₁,
    ← image_add_val_add δ s₂, ← image_add_val_add δ s₃]
  ext m
  simp only [mem_supportFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, col, z, hz, rfl⟩; simp only [fourDiagArray] at hz
    split_ifs at hz with h0 h1 h2 h3 <;> cases hz
    · exact Or.inl (Or.inl (Or.inl ⟨r, by rw [add_zero]; omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨r, by rw [add_zero]; omega⟩))
    · exact Or.inl (Or.inr ⟨r, by have := Int.natCast_nonneg (r + δ).val; omega⟩)
    · exact Or.inr ⟨r, by have := Int.natCast_nonneg (r + δ).val; omega⟩
  · rintro (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    · exact ⟨r, r + d₀, (r.val : ℤ) + s₀, by simp [fourDiagArray], by rw [add_zero]; omega⟩
    · exact ⟨r, r + d₁, -((r.val : ℤ) + s₁), by simp [fourDiagArray, h01.symm],
        by rw [add_zero]; omega⟩
    · exact ⟨r, r + d₂, -(((r + δ).val : ℤ) + s₂), by simp [fourDiagArray, h02.symm, h12.symm],
        by have := Int.natCast_nonneg (r + δ).val; omega⟩
    · exact ⟨r, r + d₃, ((r + δ).val : ℤ) + s₃,
        by simp [fourDiagArray, h03.symm, h13.symm, h23.symm],
        by have := Int.natCast_nonneg (r + δ).val; omega⟩

/-- Balanced 2-shiftable partial `n × n` array supported on 4 consecutive diagonals
`{d₀, d₀ + 1, d₀ + 2, d₀ + 3}` with absolute-value support `[1, 4n + 1] \ {2n + 1}`. -/
def sh1Array (n : ℕ) (d₀ : Fin n) : Fin n → Fin n → Option ℤ := fun r c ↦
  have : NeZero n := ⟨d₀.pos.ne'⟩; let d := c - r
  if d = d₀ then some ((r.val : ℤ) + 1)
  else if d = d₀ + 1 then some (-((r.val : ℤ) + 1 + 2 * n + 1))
  else if d = d₀ + 2 then some (-((((r + 2 : Fin n).val : ℤ) + 1) + n))
  else if d = d₀ + 3 then some (((((r + 2 : Fin n).val : ℤ) + 1) + 3 * n + 1)) else none

lemma sh1Array_def (n : ℕ) (d₀ : Fin n) :
    sh1Array n d₀ = fun r c ↦
      have : NeZero n := ⟨d₀.pos.ne'⟩; let d := c - r
      if d = d₀ then some ((r.val : ℤ) + 1)
      else if d = d₀ + 1 then some (-((r.val : ℤ) + 1 + 2 * n + 1))
      else if d = d₀ + 2 then some (-((((r + 2 : Fin n).val : ℤ) + 1) + n))
      else if d = d₀ + 3 then some (((((r + 2 : Fin n).val : ℤ) + 1) + 3 * n + 1)) else none := rfl

private lemma sh1Array_eq_fourDiagArray (n : ℕ) (d₀ : Fin n) :
    have : NeZero n := ⟨d₀.pos.ne'⟩
    sh1Array n d₀ = fourDiagArray d₀ (d₀ + 1) (d₀ + 2) (d₀ + 3)
      (fun r ↦ (r.val : ℤ) + 1) (fun r ↦ -((r.val : ℤ) + 1 + 2 * n + 1))
      (fun r ↦ -((((r + 2 : Fin n).val : ℤ) + 1) + n))
      (fun r ↦ ((((r + 2 : Fin n).val : ℤ) + 1) + 3 * n + 1)) := rfl

private lemma sh1_diags_pairwise_ne {n : ℕ} [NeZero n] (hn : 4 ≤ n) (d₀ : Fin n) :
    d₀ ≠ d₀ + 1 ∧ d₀ ≠ d₀ + 2 ∧ d₀ ≠ d₀ + 3 ∧
      d₀ + 1 ≠ d₀ + 2 ∧ d₀ + 1 ≠ d₀ + 3 ∧ d₀ + 2 ≠ d₀ + 3 := by
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq ↦ h (congrArg Fin.val heq)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    apply_fun (· - d₀) at h <;> simp only [add_sub_cancel_left, sub_self] at h
  · exact hne 0 1 (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]) h
  · exact hne 0 2 (by simp [Nat.mod_eq_of_lt (by omega : 2 < n)]) h
  · exact hne 0 3 (by simp [Nat.mod_eq_of_lt (by omega : 3 < n)]) h
  · exact hne 1 2 (by simp [Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n)]) h
  · exact hne 1 3 (by simp [Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 3 < n)]) h
  · exact hne 2 3 (by simp [Nat.mod_eq_of_lt (by omega : 2 < n),
      Nat.mod_eq_of_lt (by omega : 3 < n)]) h

/-- Every filled cell of `sh1Array n d₀` lies on `{d₀, d₀ + 1, d₀ + 2, d₀ + 3}`. -/
theorem sh1Array_mem_diags {n : ℕ} (d₀ : Fin n) {r c : Fin n} (h : (sh1Array n d₀ r c).isSome) :
    have : NeZero n := ⟨d₀.pos.ne'⟩
    c - r ∈ ({d₀, d₀ + 1, d₀ + 2, d₀ + 3} : Finset (Fin n)) := by
  have : NeZero n := ⟨d₀.pos.ne'⟩; rw [sh1Array_eq_fourDiagArray] at h
  exact fourDiagArray_mem_diags h

/-- For `4 ≤ n`, `sh1Array n d₀` is balanced `2`-shiftable. -/
theorem isBalancedShiftable_sh1Array {n : ℕ} (hn : 4 ≤ n) (d₀ : Fin n) :
    IsBalancedShiftable 2 (sh1Array n d₀) := by
  have : NeZero n := ⟨by omega⟩
  rcases sh1_diags_pairwise_ne hn d₀ with ⟨h01, h02, h03, h12, h13, h23⟩
  rw [sh1Array_eq_fourDiagArray]
  exact isBalancedShiftable_fourDiagArray h01 h02 h03 h12 h13 h23 (fun r ↦ by omega)
    (fun r ↦ by omega) (fun r ↦ by have := Int.natCast_nonneg (r + 2 : Fin n).val; omega)
    (fun r ↦ by have := Int.natCast_nonneg (r + 2 : Fin n).val; omega)

/-- Every row sum of `sh1Array n d₀` is `0` when `4 ≤ n`. -/
theorem rowSum_sh1Array {n : ℕ} (hn : 4 ≤ n) (d₀ r : Fin n) : rowSum (sh1Array n d₀) r = 0 := by
  have : NeZero n := ⟨by omega⟩
  rcases sh1_diags_pairwise_ne hn d₀ with ⟨h01, h02, h03, h12, h13, h23⟩
  rw [rowSum_def, sh1Array_eq_fourDiagArray,
    sum_row_fourDiagArray h01 h02 h03 h12 h13 h23 _ _ _ _ (fun o ↦ o.getD 0) rfl r]
  dsimp; omega

/-- Every column sum of `sh1Array n d₀` is `0` when `4 ≤ n`. -/
theorem colSum_sh1Array {n : ℕ} (hn : 4 ≤ n) (d₀ c : Fin n) : colSum (sh1Array n d₀) c = 0 := by
  have : NeZero n := ⟨by omega⟩
  rcases sh1_diags_pairwise_ne hn d₀ with ⟨h01, h02, h03, h12, h13, h23⟩
  rw [colSum_def, sh1Array_eq_fourDiagArray,
    sum_col_fourDiagArray h01 h02 h03 h12 h13 h23 _ _ _ _ (fun o ↦ o.getD 0) rfl c]
  have hsub2 : c - (d₀ + 2) + 2 = c - d₀ := by rw [sub_add_eq_sub_sub, sub_add_cancel]
  have h3eq : (3 : Fin n) = 1 + 2 := Fin.ext (by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n),
      Nat.mod_eq_of_lt (by omega : 3 < n)])
  have hsub3 : c - (d₀ + 3) + 2 = c - (d₀ + 1) := by
    rw [h3eq, ← add_assoc, sub_add_eq_sub_sub, sub_add_cancel]
  dsimp only [Option.getD_some]; rw [hsub2, hsub3]; omega

/-- For `4 ≤ n`, the support of `sh1Array n d₀` is `[1, 4n + 1] \ {2n + 1}`. -/
theorem supportFinset_sh1Array {n : ℕ} (hn : 4 ≤ n) (d₀ : Fin n) :
    supportFinset (sh1Array n d₀) = (Finset.Icc 1 (4 * n + 1)).erase (2 * n + 1) := by
  have : NeZero n := ⟨by omega⟩
  rcases sh1_diags_pairwise_ne hn d₀ with ⟨h01, h02, h03, h12, h13, h23⟩
  have hsupp := support_fourDiag_natAbs h01 h02 h03 h12 h13 h23 (2 : Fin n) 1 (2 * n + 2)
    (n + 1) (3 * n + 2)
  have heq : sh1Array n d₀ = fourDiagArray d₀ (d₀ + 1) (d₀ + 2) (d₀ + 3)
      (fun r ↦ (r.val : ℤ) + (1 : ℕ)) (fun r ↦ -((r.val : ℤ) + ((2 * n + 2 : ℕ) : ℤ)))
      (fun r ↦ -(((r + 2 : Fin n).val : ℤ) + ((n + 1 : ℕ) : ℤ)))
      (fun r ↦ ((r + 2 : Fin n).val : ℤ) + ((3 * n + 2 : ℕ) : ℤ)) := by
    funext r c; simp only [sh1Array, fourDiagArray]; split_ifs <;> simp <;> omega
  rw [heq, hsupp]; ext m
  simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_erase, Finset.mem_Icc]; omega

/-- Balanced 2-shiftable partial `n × n` array supported on two pairs of adjacent diagonals
`{a, a + 1, c, c + 1}` with absolute-value support `[1, 4n + 2] \ {n + 1, 3n + 2}`. -/
def sh2Array (n : ℕ) (a c : Fin n) : Fin n → Fin n → Option ℤ := fun r col ↦
  have : NeZero n := ⟨a.pos.ne'⟩; let d := col - r
  if d = a then some ((r.val : ℤ) + 1)
  else if d = a + 1 then some (-((r.val : ℤ) + 1 + 2 * n + 1))
  else if d = c then some (-((((r + (c - a) : Fin n).val : ℤ) + 1) + n + 1))
  else if d = c + 1 then some (((((r + (c - a) : Fin n).val : ℤ) + 1) + 3 * n + 2)) else none

lemma sh2Array_def (n : ℕ) (a c : Fin n) :
    sh2Array n a c = fun r col ↦
      have : NeZero n := ⟨a.pos.ne'⟩; let d := col - r
      if d = a then some ((r.val : ℤ) + 1)
      else if d = a + 1 then some (-((r.val : ℤ) + 1 + 2 * n + 1))
      else if d = c then some (-((((r + (c - a) : Fin n).val : ℤ) + 1) + n + 1))
      else if d = c + 1 then some (((((r + (c - a) : Fin n).val : ℤ) + 1) + 3 * n + 2)) else none :=
  rfl

private lemma sh2Array_eq_fourDiagArray (n : ℕ) (a c : Fin n) :
    have : NeZero n := ⟨a.pos.ne'⟩
    sh2Array n a c = fourDiagArray a (a + 1) c (c + 1)
      (fun r ↦ (r.val : ℤ) + 1) (fun r ↦ -((r.val : ℤ) + 1 + 2 * n + 1))
      (fun r ↦ -((((r + (c - a) : Fin n).val : ℤ) + 1) + n + 1))
      (fun r ↦ ((((r + (c - a) : Fin n).val : ℤ) + 1) + 3 * n + 2)) := rfl

private lemma add_one_ne_self_of_four_le {n : ℕ} [NeZero n] (hn : 4 ≤ n) (x : Fin n) :
    x ≠ x + 1 := by
  intro h; apply_fun (· - x) at h; simp only [sub_self, add_sub_cancel_left] at h
  have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

/-- Every filled cell of `sh2Array n a c` lies on `{a, a + 1, c, c + 1}`. -/
theorem sh2Array_mem_diags {n : ℕ} (a c : Fin n) {r col : Fin n}
    (h : (sh2Array n a c r col).isSome) :
    have : NeZero n := ⟨a.pos.ne'⟩
    col - r ∈ ({a, a + 1, c, c + 1} : Finset (Fin n)) := by
  have : NeZero n := ⟨a.pos.ne'⟩; rw [sh2Array_eq_fourDiagArray] at h
  exact fourDiagArray_mem_diags h

/-- For `4 ≤ n` and distinct diagonals `a, a + 1, c, c + 1`, `sh2Array n a c` is
balanced `2`-shiftable. -/
theorem isBalancedShiftable_sh2Array {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a c : Fin n}
    (hac : a ≠ c) (hac1 : a ≠ c + 1) (ha1c : a + 1 ≠ c) (ha1c1 : a + 1 ≠ c + 1) :
    IsBalancedShiftable 2 (sh2Array n a c) := by
  rw [sh2Array_eq_fourDiagArray]
  exact isBalancedShiftable_fourDiagArray (add_one_ne_self_of_four_le hn a) hac hac1
    ha1c ha1c1 (add_one_ne_self_of_four_le hn c) (fun r ↦ by omega) (fun r ↦ by omega)
    (fun r ↦ by have := Int.natCast_nonneg (r + (c - a) : Fin n).val; omega)
    (fun r ↦ by have := Int.natCast_nonneg (r + (c - a) : Fin n).val; omega)

/-- Every row sum of `sh2Array n a c` is `0` when `4 ≤ n` and `a, a + 1, c, c + 1` are
pairwise distinct. -/
theorem rowSum_sh2Array {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a c : Fin n}
    (hac : a ≠ c) (hac1 : a ≠ c + 1) (ha1c : a + 1 ≠ c) (ha1c1 : a + 1 ≠ c + 1) (r : Fin n) :
    rowSum (sh2Array n a c) r = 0 := by
  rw [rowSum_def, sh2Array_eq_fourDiagArray,
    sum_row_fourDiagArray (add_one_ne_self_of_four_le hn a) hac hac1 ha1c ha1c1
      (add_one_ne_self_of_four_le hn c) _ _ _ _ (fun o ↦ o.getD 0) rfl r]
  dsimp; omega

/-- Every column sum of `sh2Array n a c` is `0` when `4 ≤ n` and `a, a + 1, c, c + 1` are
pairwise distinct. -/
theorem colSum_sh2Array {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a c : Fin n}
    (hac : a ≠ c) (hac1 : a ≠ c + 1) (ha1c : a + 1 ≠ c) (ha1c1 : a + 1 ≠ c + 1) (col : Fin n) :
    colSum (sh2Array n a c) col = 0 := by
  rw [colSum_def, sh2Array_eq_fourDiagArray,
    sum_col_fourDiagArray (add_one_ne_self_of_four_le hn a) hac hac1 ha1c ha1c1
      (add_one_ne_self_of_four_le hn c) _ _ _ _ (fun o ↦ o.getD 0) rfl col]
  have hsub1 : col - c + (c - a) = col - a := sub_add_sub_cancel col c a
  have hsub2 : col - (c + 1) + (c - a) = col - (a + 1) := by
    rw [sub_add_eq_sub_sub, sub_add_eq_add_sub, sub_add_sub_cancel, ← sub_add_eq_sub_sub]
  dsimp only [Option.getD_some]; rw [hsub1, hsub2]; omega

/-- For `4 ≤ n` and distinct diagonals `a, a + 1, c, c + 1`, the support of `sh2Array n a c` is
`[1, 4n + 2] \ {n + 1, 3n + 2}`. -/
theorem supportFinset_sh2Array {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a c : Fin n}
    (hac : a ≠ c) (hac1 : a ≠ c + 1) (ha1c : a + 1 ≠ c) (ha1c1 : a + 1 ≠ c + 1) :
    supportFinset (sh2Array n a c) =
      ((Finset.Icc 1 (4 * n + 2)).erase (n + 1)).erase (3 * n + 2) := by
  have hsupp := support_fourDiag_natAbs (add_one_ne_self_of_four_le hn a) hac hac1 ha1c ha1c1
    (add_one_ne_self_of_four_le hn c) (c - a) 1 (2 * n + 2) (n + 2) (3 * n + 3)
  have heq : sh2Array n a c = fourDiagArray a (a + 1) c (c + 1)
      (fun r ↦ (r.val : ℤ) + (1 : ℕ)) (fun r ↦ -((r.val : ℤ) + ((2 * n + 2 : ℕ) : ℤ)))
      (fun r ↦ -(((r + (c - a) : Fin n).val : ℤ) + ((n + 2 : ℕ) : ℤ)))
      (fun r ↦ ((r + (c - a) : Fin n).val : ℤ) + ((3 * n + 3 : ℕ) : ℤ)) := by
    funext r col; simp only [sh2Array, fourDiagArray]; split_ifs <;> simp <;> omega
  rw [heq, hsupp]; ext m
  simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_erase, Finset.mem_Icc]; omega

end FourDiagShiftable

/-! ### `2 × 2` block-diagonal shiftable arrays -/

section BlockShiftable

/-- Block-diagonal index `⌊c / 2⌋ - ⌊r / 2⌋` in `Fin (n / 2)` for `2 ≤ n`. -/
def blockDiagIdx (n : ℕ) (hn : 2 ≤ n) (r c : Fin n) : Fin (n / 2) :=
  ⟨c.val / 2 % (n / 2), Nat.mod_lt _ (by omega)⟩ - ⟨r.val / 2 % (n / 2), Nat.mod_lt _ (by omega)⟩

lemma blockDiagIdx_def (n : ℕ) (hn : 2 ≤ n) (r c : Fin n) :
    blockDiagIdx n hn r c = ⟨c.val / 2 % (n / 2), Nat.mod_lt _ (by omega)⟩ -
      ⟨r.val / 2 % (n / 2), Nat.mod_lt _ (by omega)⟩ := rfl

private lemma div_two_lt_of_even {n : ℕ} (heven : Even n) (r : Fin n) : r.val / 2 < n / 2 :=
  Nat.div_lt_of_lt_mul (by rcases heven with ⟨k, rfl⟩; omega)

lemma blockDiagIdx_eq_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (r c : Fin n) :
    blockDiagIdx n hn r c =
      ⟨c.val / 2, Nat.div_lt_of_lt_mul (by rcases heven with ⟨k, rfl⟩; omega)⟩ -
        ⟨r.val / 2, Nat.div_lt_of_lt_mul (by rcases heven with ⟨k, rfl⟩; omega)⟩ := by
  ext; simp [blockDiagIdx, Nat.mod_eq_of_lt (div_two_lt_of_even heven c),
    Nat.mod_eq_of_lt (div_two_lt_of_even heven r)]

/-- Partial arrays supported on disjoint finsets of block-diagonal indices are cell-disjoint. -/
theorem disjointCells_of_blockDiag {n : ℕ} {α : Type*} (hn : 2 ≤ n)
    {A B : Fin n → Fin n → Option α} {S₁ S₂ : Finset (Fin (n / 2))} (hdisj : Disjoint S₁ S₂)
    (hA : ∀ r c, (A r c).isSome → blockDiagIdx n hn r c ∈ S₁)
    (hB : ∀ r c, (B r c).isSome → blockDiagIdx n hn r c ∈ S₂) : DisjointCells A B := by
  intro r c; by_contra hnot; push Not at hnot
  exact Finset.disjoint_left.mp hdisj
    (hA r c (Option.isSome_iff_ne_none.mpr hnot.1))
    (hB r c (Option.isSome_iff_ne_none.mpr hnot.2))

private def finEvenEquiv {n : ℕ} (hn : 2 ≤ n) (heven : Even n) : Fin n ≃ Fin (n / 2) × Fin 2 where
  toFun r := (⟨r.val / 2, div_two_lt_of_even heven r⟩, ⟨r.val % 2, Nat.mod_lt _ two_pos⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by rcases heven with ⟨k, rfl⟩; omega⟩
  left_inv r := Fin.ext (by dsimp; omega)
  right_inv p := by ext <;> dsimp <;> omega

private def blockDiagArray {n : ℕ} (hn : 2 ≤ n)
    (g : Fin (n / 2) → ℕ → ℕ → ℕ → Option ℤ) : Fin n → Fin n → Option ℤ :=
  fun r c ↦ g (blockDiagIdx n hn r c) (r.val / 2) (r.val % 2) (c.val % 2)

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ p : Fin 2, f p = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma blockDiagIdx_symm {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (i j : Fin (n / 2)) (rp cp : Fin 2) :
    blockDiagIdx n hn ((finEvenEquiv hn heven).symm (i, rp))
      ((finEvenEquiv hn heven).symm (j, cp)) = j - i := by
  rw [blockDiagIdx_eq_of_even hn heven]; congr 1 <;> exact Fin.ext (by dsimp [finEvenEquiv]; omega)

private lemma symm_div_two {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (i : Fin (n / 2)) (p : Fin 2) :
    ((finEvenEquiv hn heven).symm (i, p)).val / 2 = i.val := by dsimp [finEvenEquiv]; omega

private lemma symm_mod_two {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (i : Fin (n / 2)) (p : Fin 2) :
    ((finEvenEquiv hn heven).symm (i, p)).val % 2 = p.val := by dsimp [finEvenEquiv]; omega

private lemma sum_row_blockDiagArray {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 2 ≤ n) (heven : Even n) (g : Fin (n / 2) → ℕ → ℕ → ℕ → Option ℤ)
    (h : Option ℤ → M) (r : Fin n) :
    ∑ c : Fin n, h (blockDiagArray hn g r c) =
      ∑ d : Fin (n / 2), (h (g d (r.val / 2) (r.val % 2) 0) +
          h (g d (r.val / 2) (r.val % 2) 1)) := by
  have : NeZero (n / 2) := ⟨by omega⟩
  let ir : Fin (n / 2) := ⟨r.val / 2, div_two_lt_of_even heven r⟩
  have hreq : r = (finEvenEquiv hn heven).symm (ir, ⟨r.val % 2, Nat.mod_lt _ two_pos⟩) :=
    ((finEvenEquiv hn heven).left_inv r).symm
  rw [← Fintype.sum_equiv (finEvenEquiv hn heven).symm
    (fun p ↦ h (blockDiagArray hn g r ((finEvenEquiv hn heven).symm p))) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, ← Fintype.sum_equiv (Equiv.addLeft ir)
      (fun d ↦ ∑ p : Fin 2, h (blockDiagArray hn g r ((finEvenEquiv hn heven).symm (ir + d, p))))
      _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [sum_fin_two]
  have h0 : blockDiagIdx n hn r ((finEvenEquiv hn heven).symm (ir + d, 0)) = d := by
    conv_lhs => rw [hreq, blockDiagIdx_symm]
    exact add_sub_cancel_left ir d
  have h1 : blockDiagIdx n hn r ((finEvenEquiv hn heven).symm (ir + d, 1)) = d := by
    conv_lhs => rw [hreq, blockDiagIdx_symm]
    exact add_sub_cancel_left ir d
  simp only [blockDiagArray, h0, h1, symm_mod_two, Fin.val_zero, Fin.val_one]

private lemma sum_col_blockDiagArray {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 2 ≤ n) (heven : Even n) (g : Fin (n / 2) → ℕ → ℕ → ℕ → Option ℤ)
    (h : Option ℤ → M) (c : Fin n) :
    ∑ r : Fin n, h (blockDiagArray hn g r c) = ∑ d : Fin (n / 2),
      (h (g d (⟨c.val / 2, div_two_lt_of_even heven c⟩ - d).val 0 (c.val % 2)) +
       h (g d (⟨c.val / 2, div_two_lt_of_even heven c⟩ - d).val 1 (c.val % 2))) := by
  have : NeZero (n / 2) := ⟨by omega⟩
  let jc : Fin (n / 2) := ⟨c.val / 2, div_two_lt_of_even heven c⟩
  have hceq : c = (finEvenEquiv hn heven).symm (jc, ⟨c.val % 2, Nat.mod_lt _ two_pos⟩) :=
    ((finEvenEquiv hn heven).left_inv c).symm
  rw [← Fintype.sum_equiv (finEvenEquiv hn heven).symm
    (fun p ↦ h (blockDiagArray hn g ((finEvenEquiv hn heven).symm p) c)) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, ← Fintype.sum_equiv (Equiv.subLeft jc)
      (fun d ↦ ∑ p : Fin 2, h (blockDiagArray hn g ((finEvenEquiv hn heven).symm (jc - d, p)) c))
      _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [sum_fin_two]
  have h0 : blockDiagIdx n hn ((finEvenEquiv hn heven).symm (jc - d, 0)) c = d := by
    conv_lhs => rw [hceq, blockDiagIdx_symm]
    exact sub_sub_cancel jc d
  have h1 : blockDiagIdx n hn ((finEvenEquiv hn heven).symm (jc - d, 1)) c = d := by
    conv_lhs => rw [hceq, blockDiagIdx_symm]
    exact sub_sub_cancel jc d
  simp only [blockDiagArray, h0, h1, symm_div_two, symm_mod_two, Fin.val_zero, Fin.val_one]; rfl

private lemma mem_supportFinset_blockDiagArray {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (g : Fin (n / 2) → ℕ → ℕ → ℕ → Option ℤ) {m : ℕ} :
    m ∈ supportFinset (blockDiagArray hn g) ↔
      ∃ (d i : Fin (n / 2)) (rp cp : Fin 2) (z : ℤ),
        g d i.val rp.val cp.val = some z ∧ z.natAbs = m := by
  have : NeZero (n / 2) := ⟨by omega⟩
  rw [mem_supportFinset]; constructor
  · rintro ⟨r, c, z, hz, rfl⟩
    exact ⟨blockDiagIdx n hn r c, ⟨r.val / 2, div_two_lt_of_even heven r⟩,
      ⟨r.val % 2, Nat.mod_lt _ two_pos⟩, ⟨c.val % 2, Nat.mod_lt _ two_pos⟩, z, hz, rfl⟩
  · rintro ⟨d, i, rp, cp, z, hz, rfl⟩
    refine ⟨(finEvenEquiv hn heven).symm (i, rp), (finEvenEquiv hn heven).symm (i + d, cp), z,
      ?_, rfl⟩
    have hdiag : blockDiagIdx n hn ((finEvenEquiv hn heven).symm (i, rp))
        ((finEvenEquiv hn heven).symm (i + d, cp)) = d := by
      rw [blockDiagIdx_symm]; exact add_sub_cancel_left i d
    simpa [blockDiagArray, hdiag, symm_div_two, symm_mod_two] using hz

private lemma sum_two_supp {m : ℕ} {M : Type*} [AddCommMonoid M] {d₀ d₁ : Fin m}
    (hd : d₀ ≠ d₁) (F : Fin m → M) (hsupp : ∀ d, d ≠ d₀ → d ≠ d₁ → F d = 0) :
    ∑ d : Fin m, F d = F d₀ + F d₁ := by
  rw [← Finset.add_sum_erase _ F (Finset.mem_univ d₀),
    Finset.sum_eq_single d₁ (fun d hm h1 ↦ hsupp d (by
      intro h0; subst h0; exact (Finset.mem_erase.mp hm).1 rfl) h1)
      (fun h ↦ by simp [hd.symm] at h)]

private lemma sum_three_supp {m : ℕ} {M : Type*} [AddCommMonoid M] {d₀ d₁ d₂ : Fin m}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) (F : Fin m → M)
    (hsupp : ∀ d, d ≠ d₀ → d ≠ d₁ → d ≠ d₂ → F d = 0) :
    ∑ d : Fin m, F d = F d₀ + F d₁ + F d₂ := by
  rw [← Finset.add_sum_erase _ F (Finset.mem_univ d₀),
    ← Finset.add_sum_erase _ F (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ d₁⟩),
    Finset.sum_eq_single d₂ (fun d hd h2 ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hd
      exact hsupp d hd.2 hd.1 h2) (fun h ↦ by simp [h02.symm, h12.symm] at h), add_assoc]

private lemma row_pos_of_pm {a b : ℤ} (h : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) :
    (if 0 < a then (1 : ℕ) else 0) + (if 0 < b then 1 else 0) = 1 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hb' : ¬ 0 < b := by omega
    simp [ha, hb']
  · have ha' : ¬ 0 < a := by omega
    simp [ha', hb]

private lemma row_neg_of_pm {a b : ℤ} (h : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) :
    (if a < 0 then (1 : ℕ) else 0) + (if b < 0 then 1 else 0) = 1 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : ¬ a < 0 := by omega
    simp [ha', hb]
  · have hb' : ¬ b < 0 := by omega
    simp [ha, hb']

private def z1Block (x : ℤ) (rp cp : ℕ) : ℤ :=
  if rp = 0 then if cp = 0 then x else -(x + 1) else if cp = 0 then -(x + 2) else x + 3

private def z1PairSpec (n : ℕ) (d₀ d₁ : Fin (n / 2)) (fx fy : ℕ → ℕ)
    (d : Fin (n / 2)) (i rp cp : ℕ) : Option ℤ :=
  if d = d₀ then some (z1Block (fx i : ℤ) rp cp)
  else if d = d₁ then some (-z1Block (fy i : ℤ) rp cp) else none

private lemma z1Block_pm_row {x : ℤ} (hx : 1 ≤ x) {rp : ℕ} (hr : rp = 0 ∨ rp = 1) :
    (0 < z1Block x rp 0 ∧ z1Block x rp 1 < 0) ∨ (z1Block x rp 0 < 0 ∧ 0 < z1Block x rp 1) := by
  rcases hr with rfl | rfl
  · left; simp only [z1Block, ↓reduceIte]; omega
  · right; simp only [z1Block, one_ne_zero, ↓reduceIte]; omega

private lemma z1Block_pm_col {x0 x1 : ℤ} (h0 : 1 ≤ x0) (h1 : 1 ≤ x1) {cp : ℕ}
    (hc : cp = 0 ∨ cp = 1) :
    (0 < z1Block x0 0 cp ∧ z1Block x1 1 cp < 0) ∨
      (z1Block x0 0 cp < 0 ∧ 0 < z1Block x1 1 cp) := by
  rcases hc with rfl | rfl
  · left; simp only [z1Block, one_ne_zero, ↓reduceIte]; omega
  · right; simp only [z1Block, one_ne_zero, ↓reduceIte]; omega

private lemma neg_pm_iff {a b : ℤ} :
    (0 < -a ∧ -b < 0) ∨ (-a < 0 ∧ 0 < -b) ↔ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by omega

private lemma isBalancedShiftable_z1Pair {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) {fx fy : ℕ → ℕ}
    (hfx : ∀ i, 1 ≤ fx i) (hfy : ∀ i, 1 ≤ fy i) :
    IsBalancedShiftable 2 (blockDiagArray (Nat.le_trans (by decide : 2 ≤ 4) hn)
      (z1PairSpec n d₀ d₁ fx fy)) := by
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 4) hn
  refine ⟨fun r c z hz ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · simp only [blockDiagArray, z1PairSpec] at hz
    split_ifs at hz with h0 h1 <;> cases hz <;>
      by_cases hr : r.val % 2 = 0 <;> by_cases hc : c.val % 2 = 0 <;>
      simp [z1Block, hr, hc] <;> have := hfx (r.val / 2) <;> have := hfy (r.val / 2) <;> omega
  · rw [Finset.card_filter,
      sum_row_blockDiagArray hn2 heven _ (fun o ↦ if 0 < o.getD 0 then 1 else 0) r,
      sum_two_supp hd _ (fun d h0 h1 ↦ by simp [z1PairSpec, h0, h1])]
    simp only [z1PairSpec, ↓reduceIte, hd.symm, Option.getD_some]
    have hr := Nat.mod_two_eq_zero_or_one r.val
    rw [row_pos_of_pm (z1Block_pm_row (by exact_mod_cast hfx (r.val / 2)) hr),
      row_pos_of_pm (neg_pm_iff.mpr (z1Block_pm_row (by exact_mod_cast hfy (r.val / 2)) hr))]
  · rw [Finset.card_filter,
      sum_row_blockDiagArray hn2 heven _ (fun o ↦ if o.getD 0 < 0 then 1 else 0) r,
      sum_two_supp hd _ (fun d h0 h1 ↦ by simp [z1PairSpec, h0, h1])]
    simp only [z1PairSpec, ↓reduceIte, hd.symm, Option.getD_some]
    have hr := Nat.mod_two_eq_zero_or_one r.val
    rw [row_neg_of_pm (z1Block_pm_row (by exact_mod_cast hfx (r.val / 2)) hr),
      row_neg_of_pm (neg_pm_iff.mpr (z1Block_pm_row (by exact_mod_cast hfy (r.val / 2)) hr))]
  · rw [Finset.card_filter,
      sum_col_blockDiagArray hn2 heven _ (fun o ↦ if 0 < o.getD 0 then 1 else 0) c,
      sum_two_supp hd _ (fun d h0 h1 ↦ by simp [z1PairSpec, h0, h1])]
    simp only [z1PairSpec, ↓reduceIte, hd.symm, Option.getD_some]
    have hc := Nat.mod_two_eq_zero_or_one c.val
    rw [row_pos_of_pm (z1Block_pm_col (by exact_mod_cast hfx _) (by exact_mod_cast hfx _) hc),
      row_pos_of_pm (neg_pm_iff.mpr
        (z1Block_pm_col (by exact_mod_cast hfy _) (by exact_mod_cast hfy _) hc))]
  · rw [Finset.card_filter,
      sum_col_blockDiagArray hn2 heven _ (fun o ↦ if o.getD 0 < 0 then 1 else 0) c,
      sum_two_supp hd _ (fun d h0 h1 ↦ by simp [z1PairSpec, h0, h1])]
    simp only [z1PairSpec, ↓reduceIte, hd.symm, Option.getD_some]
    have hc := Nat.mod_two_eq_zero_or_one c.val
    rw [row_neg_of_pm (z1Block_pm_col (by exact_mod_cast hfx _) (by exact_mod_cast hfx _) hc),
      row_neg_of_pm (neg_pm_iff.mpr
        (z1Block_pm_col (by exact_mod_cast hfy _) (by exact_mod_cast hfy _) hc))]

private lemma rowSum_z1Pair {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) (fx fy : ℕ → ℕ) (r : Fin n) :
    rowSum (blockDiagArray (Nat.le_trans (by decide : 2 ≤ 4) hn)
      (z1PairSpec n d₀ d₁ fx fy)) r = 0 := by
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 4) hn
  rw [rowSum_def, sum_row_blockDiagArray hn2 heven _ (fun o ↦ o.getD 0) r,
    sum_two_supp hd _ (fun d h0 h1 ↦ by simp [z1PairSpec, h0, h1])]
  rcases Nat.mod_two_eq_zero_or_one r.val with hrp | hrp <;>
    simp only [z1PairSpec, ↓reduceIte, hd.symm, Option.getD_some, z1Block, hrp, one_ne_zero] <;>
    omega

private lemma colSum_z1Pair {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) (fx fy : ℕ → ℕ) (c : Fin n) :
    colSum (blockDiagArray (Nat.le_trans (by decide : 2 ≤ 4) hn)
      (z1PairSpec n d₀ d₁ fx fy)) c = 0 := by
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 4) hn
  rw [colSum_def, sum_col_blockDiagArray hn2 heven _ (fun o ↦ o.getD 0) c,
    sum_two_supp hd _ (fun d h0 h1 ↦ by simp [z1PairSpec, h0, h1])]
  rcases Nat.mod_two_eq_zero_or_one c.val with hcp | hcp <;>
    simp only [z1PairSpec, ↓reduceIte, hd.symm, Option.getD_some, z1Block, hcp, one_ne_zero] <;>
    omega

private lemma z1Block_abs_mem {x : ℕ} (hx : 1 ≤ x) (rp cp : ℕ) :
    x ≤ (z1Block (x : ℤ) rp cp).natAbs ∧ (z1Block (x : ℤ) rp cp).natAbs ≤ x + 3 := by
  by_cases hr : rp = 0 <;> by_cases hc : cp = 0 <;> simp [z1Block, hr, hc] <;> omega

private lemma mem_supportFinset_z1Pair {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) {fx fy : ℕ → ℕ}
    (hfx : ∀ i, 1 ≤ fx i) (hfy : ∀ i, 1 ≤ fy i) {m : ℕ} :
    m ∈ supportFinset (blockDiagArray (Nat.le_trans (by decide : 2 ≤ 4) hn)
      (z1PairSpec n d₀ d₁ fx fy)) ↔
      ∃ i : Fin (n / 2), (fx i ≤ m ∧ m ≤ fx i + 3) ∨ (fy i ≤ m ∧ m ≤ fy i + 3) := by
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 4) hn
  rw [mem_supportFinset_blockDiagArray hn2 heven]; constructor
  · rintro ⟨d, i, rp, cp, z, hz, rfl⟩; simp only [z1PairSpec] at hz
    split_ifs at hz with h0 h1 <;> cases hz
    · exact ⟨i, Or.inl (z1Block_abs_mem (hfx i.val) rp.val cp.val)⟩
    · refine ⟨i, Or.inr ?_⟩; rw [Int.natAbs_neg]; exact z1Block_abs_mem (hfy i.val) rp.val cp.val
  · rintro ⟨i, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩
    · rcases (by omega : m = fx i.val ∨ m = fx i.val + 1 ∨ m = fx i.val + 2 ∨ m = fx i.val + 3) with
        rfl | rfl | rfl | rfl
      · exact ⟨d₀, i, 0, 0, (fx i.val : ℤ), by simp [z1PairSpec, z1Block], by omega⟩
      · exact ⟨d₀, i, 0, 1, -((fx i.val + 1 : ℕ) : ℤ), by simp [z1PairSpec, z1Block], by omega⟩
      · exact ⟨d₀, i, 1, 0, -((fx i.val + 2 : ℕ) : ℤ), by simp [z1PairSpec, z1Block], by omega⟩
      · exact ⟨d₀, i, 1, 1, ((fx i.val + 3 : ℕ) : ℤ), by simp [z1PairSpec, z1Block], by omega⟩
    · rcases (by omega : m = fy i.val ∨ m = fy i.val + 1 ∨ m = fy i.val + 2 ∨ m = fy i.val + 3) with
        rfl | rfl | rfl | rfl
      · exact ⟨d₁, i, 0, 0, -(fy i.val : ℤ), by simp [z1PairSpec, hd.symm, z1Block], by omega⟩
      · exact ⟨d₁, i, 0, 1, ((fy i.val + 1 : ℕ) : ℤ),
          by simp [z1PairSpec, hd.symm, z1Block], by omega⟩
      · exact ⟨d₁, i, 1, 0, ((fy i.val + 2 : ℕ) : ℤ),
          by simp [z1PairSpec, hd.symm, z1Block], by omega⟩
      · exact ⟨d₁, i, 1, 1, -((fy i.val + 3 : ℕ) : ℤ),
          by simp [z1PairSpec, hd.symm, z1Block], by omega⟩

/-- Balanced `2`-shiftable `2 × 2` block-diagonal `n × n` array on block diagonals `d₀, d₁`
(`Even n`, `4 ≤ n`) with support `[1, 4n + 1] \ {2n + 1}`. -/
def sh1BlockArray (n : ℕ) (d₀ d₁ : Fin (n / 2)) : Fin n → Fin n → Option ℤ := fun r c ↦
  have hn : 2 ≤ n := by have := d₀.pos; omega
  let d := blockDiagIdx n hn r c; let x : ℤ := 4 * ((r.val / 2 : ℕ) : ℤ) + 1
  let y : ℤ := 2 * (n : ℤ) + 1 + 4 * ((r.val / 2 : ℕ) : ℤ) + 1
  if d = d₀ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then x else -(x + 1)
    else if c.val % 2 = 0 then -(x + 2) else x + 3)
  else if d = d₁ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then -y else y + 1
    else if c.val % 2 = 0 then y + 2 else -(y + 3)) else none

lemma sh1BlockArray_def (n : ℕ) (d₀ d₁ : Fin (n / 2)) :
    sh1BlockArray n d₀ d₁ = fun r c ↦
      have hn : 2 ≤ n := by have := d₀.pos; omega
      let d := blockDiagIdx n hn r c; let x : ℤ := 4 * ((r.val / 2 : ℕ) : ℤ) + 1
      let y : ℤ := 2 * (n : ℤ) + 1 + 4 * ((r.val / 2 : ℕ) : ℤ) + 1
      if d = d₀ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then x else -(x + 1)
        else if c.val % 2 = 0 then -(x + 2) else x + 3)
      else if d = d₁ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then -y else y + 1
        else if c.val % 2 = 0 then y + 2 else -(y + 3)) else none := rfl

private lemma sh1BlockArray_eq_z1Pair {n : ℕ} (hn : 4 ≤ n) (d₀ d₁ : Fin (n / 2)) :
    sh1BlockArray n d₀ d₁ = blockDiagArray (Nat.le_trans (by decide : 2 ≤ 4) hn)
      (z1PairSpec n d₀ d₁ (fun i ↦ 4 * i + 1) (fun i ↦ 2 * n + 4 * i + 2)) := by
  funext r c
  have hdiag : ∀ h1 h2 : 2 ≤ n, blockDiagIdx n h1 r c = blockDiagIdx n h2 r c := fun _ _ ↦ rfl
  dsimp only [sh1BlockArray, blockDiagArray, z1PairSpec, z1Block]
  rw [hdiag _ (Nat.le_trans (by decide : 2 ≤ 4) hn)]; split_ifs with h0 h1 hr hc <;> simp <;> omega

/-- Every filled cell of `sh1BlockArray n d₀ d₁` has block-diagonal index in `{d₀, d₁}`. -/
theorem sh1BlockArray_mem_blockDiags {n : ℕ} (hn : 2 ≤ n) (d₀ d₁ : Fin (n / 2)) {r c : Fin n}
    (h : (sh1BlockArray n d₀ d₁ r c).isSome) :
    blockDiagIdx n hn r c ∈ ({d₀, d₁} : Finset (Fin (n / 2))) := by
  simp only [sh1BlockArray] at h; split_ifs at h with h0 h1 <;> simp_all

/-- For `Even n`, `4 ≤ n`, and `d₀ ≠ d₁`, `sh1BlockArray n d₀ d₁` is balanced `2`-shiftable. -/
theorem isBalancedShiftable_sh1BlockArray {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) : IsBalancedShiftable 2 (sh1BlockArray n d₀ d₁) := by
  rw [sh1BlockArray_eq_z1Pair hn]
  exact isBalancedShiftable_z1Pair heven hn hd (fun i ↦ by omega) (fun i ↦ by omega)

/-- Every row sum of `sh1BlockArray n d₀ d₁` is `0` when `Even n`, `4 ≤ n`, `d₀ ≠ d₁`. -/
theorem rowSum_sh1BlockArray {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) (r : Fin n) : rowSum (sh1BlockArray n d₀ d₁) r = 0 := by
  rw [sh1BlockArray_eq_z1Pair hn]; exact rowSum_z1Pair heven hn hd _ _ r

/-- Every column sum of `sh1BlockArray n d₀ d₁` is `0` when `Even n`, `4 ≤ n`, `d₀ ≠ d₁`. -/
theorem colSum_sh1BlockArray {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) (c : Fin n) : colSum (sh1BlockArray n d₀ d₁) c = 0 := by
  rw [sh1BlockArray_eq_z1Pair hn]; exact colSum_z1Pair heven hn hd _ _ c

/-- For `Even n`, `4 ≤ n`, and `d₀ ≠ d₁`, the support of `sh1BlockArray n d₀ d₁` is
`[1, 4n + 1] \ {2n + 1}`. -/
theorem supportFinset_sh1BlockArray {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) :
    supportFinset (sh1BlockArray n d₀ d₁) = (Finset.Icc 1 (4 * n + 1)).erase (2 * n + 1) := by
  rw [sh1BlockArray_eq_z1Pair hn]; ext m
  rw [mem_supportFinset_z1Pair heven hn hd (fun i ↦ by omega) (fun i ↦ by omega)]
  simp only [Finset.mem_erase, Finset.mem_Icc]; rcases heven with ⟨k, rfl⟩; constructor
  · rintro ⟨i, hi | hi⟩ <;> omega
  · rintro ⟨hne, hm1, hm2⟩; by_cases hle : m ≤ 2 * (k + k)
    · refine ⟨⟨(m - 1) / 4, by omega⟩, Or.inl ?_⟩; dsimp; omega
    · refine ⟨⟨(m - (2 * (k + k) + 2)) / 4, by omega⟩, Or.inr ?_⟩; dsimp; omega

private def sh3A (n i : ℕ) : ℕ := if i < n / 4 then 4 * i else n + 1 + 4 * (i - n / 4)

private lemma exists_sh3A_range (q m : ℕ) :
    (∃ i : Fin (4 * q / 2), sh3A (4 * q) i.val + 1 ≤ m ∧ m ≤ sh3A (4 * q) i.val + 4) ↔
      (1 ≤ m ∧ m ≤ 4 * q) ∨ (4 * q + 2 ≤ m ∧ m ≤ 8 * q + 1) := by
  constructor
  · rintro ⟨i, hm1, hm2⟩; by_cases hlt : i.val < 4 * q / 4
    · simp only [sh3A, hlt, ↓reduceIte] at hm1 hm2; exact Or.inl ⟨by omega, by omega⟩
    · simp only [sh3A, hlt, ↓reduceIte] at hm1 hm2; exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
    · refine ⟨⟨(m - 1) / 4, by omega⟩, ?_⟩
      have hlt : (m - 1) / 4 < 4 * q / 4 := by omega
      simp only [sh3A, hlt, ↓reduceIte]; omega
    · refine ⟨⟨q + (m - (4 * q + 2)) / 4, by omega⟩, ?_⟩
      have hlt : ¬ q + (m - (4 * q + 2)) / 4 < 4 * q / 4 := by omega
      simp only [sh3A, hlt, ↓reduceIte]; omega

private lemma exists_sh3A_shift (q s m : ℕ) :
    (∃ i : Fin (4 * q / 2), s + (sh3A (4 * q) i.val + 1) ≤ m ∧ m ≤ s + (sh3A (4 * q) i.val + 4)) ↔
      (s + 1 ≤ m ∧ m ≤ s + 4 * q) ∨ (s + 4 * q + 2 ≤ m ∧ m ≤ s + 8 * q + 1) := by
  have hshift := exists_sh3A_range q (m - s)
  exact ⟨fun ⟨i, hi1, hi2⟩ ↦ by have := hshift.mp ⟨i, by omega, by omega⟩; omega,
    fun hm ↦ by obtain ⟨i, hi1, hi2⟩ := hshift.mpr (by omega); exact ⟨i, by omega, by omega⟩⟩

/-- Balanced `2`-shiftable `2 × 2` block-diagonal `n × n` array on block diagonals `d₀, d₁`
(`4 ∣ n`, `4 ≤ n`) with support `[1, 4n + 2] \ {n + 1, 3n + 2}`. -/
def sh2BlockArray (n : ℕ) (d₀ d₁ : Fin (n / 2)) : Fin n → Fin n → Option ℤ := fun r c ↦
  have hn : 2 ≤ n := by have := d₀.pos; omega
  let d := blockDiagIdx n hn r c; let i := r.val / 2
  let x : ℤ := if i < n / 4 then 4 * (i : ℤ) + 1 else 4 * (i : ℤ) + 2
  let y : ℤ := if i < n / 4 then 2 * (n : ℤ) + 4 * (i : ℤ) + 2 else 2 * (n : ℤ) + 4 * (i : ℤ) + 3
  if d = d₀ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then x else -(x + 1)
    else if c.val % 2 = 0 then -(x + 2) else x + 3)
  else if d = d₁ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then -y else y + 1
    else if c.val % 2 = 0 then y + 2 else -(y + 3)) else none

lemma sh2BlockArray_def (n : ℕ) (d₀ d₁ : Fin (n / 2)) :
    sh2BlockArray n d₀ d₁ = fun r c ↦
      have hn : 2 ≤ n := by have := d₀.pos; omega
      let d := blockDiagIdx n hn r c; let i := r.val / 2
      let x : ℤ := if i < n / 4 then 4 * (i : ℤ) + 1 else 4 * (i : ℤ) + 2
      let y : ℤ :=
        if i < n / 4 then 2 * (n : ℤ) + 4 * (i : ℤ) + 2 else 2 * (n : ℤ) + 4 * (i : ℤ) + 3
      if d = d₀ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then x else -(x + 1)
        else if c.val % 2 = 0 then -(x + 2) else x + 3)
      else if d = d₁ then some (if r.val % 2 = 0 then if c.val % 2 = 0 then -y else y + 1
        else if c.val % 2 = 0 then y + 2 else -(y + 3)) else none := rfl

private lemma sh2BlockArray_eq_z1Pair {n : ℕ} (hn : 4 ≤ n) (d₀ d₁ : Fin (n / 2)) :
    sh2BlockArray n d₀ d₁ = blockDiagArray (Nat.le_trans (by decide : 2 ≤ 4) hn)
      (z1PairSpec n d₀ d₁ (fun i ↦ if i < n / 4 then 4 * i + 1 else 4 * i + 2)
        (fun i ↦ if i < n / 4 then 2 * n + 4 * i + 2 else 2 * n + 4 * i + 3)) := by
  funext r c
  have hdiag : ∀ h1 h2 : 2 ≤ n, blockDiagIdx n h1 r c = blockDiagIdx n h2 r c := fun _ _ ↦ rfl
  dsimp only [sh2BlockArray, blockDiagArray, z1PairSpec, z1Block]
  rw [hdiag _ (Nat.le_trans (by decide : 2 ≤ 4) hn)]
  by_cases hi : r.val / 2 < n / 4 <;> split_ifs <;> simp

/-- Every filled cell of `sh2BlockArray n d₀ d₁` has block-diagonal index in `{d₀, d₁}`. -/
theorem sh2BlockArray_mem_blockDiags {n : ℕ} (hn : 2 ≤ n) (d₀ d₁ : Fin (n / 2)) {r c : Fin n}
    (h : (sh2BlockArray n d₀ d₁ r c).isSome) :
    blockDiagIdx n hn r c ∈ ({d₀, d₁} : Finset (Fin (n / 2))) := by
  simp only [sh2BlockArray] at h; split_ifs at h with h0 h1 <;> simp_all

/-- For `4 ∣ n`, `4 ≤ n`, and `d₀ ≠ d₁`, `sh2BlockArray n d₀ d₁` is balanced `2`-shiftable. -/
theorem isBalancedShiftable_sh2BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) : IsBalancedShiftable 2 (sh2BlockArray n d₀ d₁) := by
  rw [sh2BlockArray_eq_z1Pair hn]
  exact isBalancedShiftable_z1Pair (even_iff_two_dvd.mpr (dvd_trans (by decide) h4)) hn hd
    (fun i ↦ by split_ifs <;> omega) (fun i ↦ by split_ifs <;> omega)

/-- Every row sum of `sh2BlockArray n d₀ d₁` is `0` when `4 ∣ n`, `4 ≤ n`, `d₀ ≠ d₁`. -/
theorem rowSum_sh2BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) (r : Fin n) : rowSum (sh2BlockArray n d₀ d₁) r = 0 := by
  rw [sh2BlockArray_eq_z1Pair hn]
  exact rowSum_z1Pair (even_iff_two_dvd.mpr (dvd_trans (by decide) h4)) hn hd _ _ r

/-- Every column sum of `sh2BlockArray n d₀ d₁` is `0` when `4 ∣ n`, `4 ≤ n`, `d₀ ≠ d₁`. -/
theorem colSum_sh2BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) (c : Fin n) : colSum (sh2BlockArray n d₀ d₁) c = 0 := by
  rw [sh2BlockArray_eq_z1Pair hn]
  exact colSum_z1Pair (even_iff_two_dvd.mpr (dvd_trans (by decide) h4)) hn hd _ _ c

/-- For `4 ∣ n`, `4 ≤ n`, and `d₀ ≠ d₁`, the support of `sh2BlockArray n d₀ d₁` is
`[1, 4n + 2] \ {n + 1, 3n + 2}`. -/
theorem supportFinset_sh2BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 4 ≤ n)
    {d₀ d₁ : Fin (n / 2)} (hd : d₀ ≠ d₁) :
    supportFinset (sh2BlockArray n d₀ d₁) =
      ((Finset.Icc 1 (4 * n + 2)).erase (n + 1)).erase (3 * n + 2) := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) h4)
  rw [sh2BlockArray_eq_z1Pair hn]; ext m
  rw [mem_supportFinset_z1Pair heven hn hd
    (fun i ↦ by split_ifs <;> omega) (fun i ↦ by split_ifs <;> omega)]
  rcases h4 with ⟨q, rfl⟩
  have hfx : ∀ i : Fin (4 * q / 2),
      (if i.val < 4 * q / 4 then 4 * i.val + 1 else 4 * i.val + 2) = sh3A (4 * q) i.val + 1 := by
    intro i; by_cases hlt : i.val < 4 * q / 4 <;> simp only [sh3A, hlt, ↓reduceIte]; omega
  have hfy : ∀ i : Fin (4 * q / 2),
      (if i.val < 4 * q / 4 then 2 * (4 * q) + 4 * i.val + 2 else 2 * (4 * q) + 4 * i.val + 3) =
        2 * (4 * q) + 1 + (sh3A (4 * q) i.val + 1) := by
    intro i; by_cases hlt : i.val < 4 * q / 4 <;> simp only [sh3A, hlt, ↓reduceIte] <;> omega
  simp_rw [hfx, hfy, exists_or]
  have h0 : (∃ i : Fin (4 * q / 2), sh3A (4 * q) i.val + 1 ≤ m ∧ m ≤ sh3A (4 * q) i.val + 1 + 3) ↔
      (1 ≤ m ∧ m ≤ 4 * q) ∨ (4 * q + 2 ≤ m ∧ m ≤ 8 * q + 1) := by
    simpa only [add_assoc] using exists_sh3A_range q m
  have h1 : (∃ i : Fin (4 * q / 2), 2 * (4 * q) + 1 + (sh3A (4 * q) i.val + 1) ≤ m ∧
        m ≤ 2 * (4 * q) + 1 + (sh3A (4 * q) i.val + 1) + 3) ↔
      (2 * (4 * q) + 1 + 1 ≤ m ∧ m ≤ 2 * (4 * q) + 1 + 4 * q) ∨
        (2 * (4 * q) + 1 + 4 * q + 2 ≤ m ∧ m ≤ 2 * (4 * q) + 1 + 8 * q + 1) := by
    simpa only [add_assoc] using exists_sh3A_shift q (2 * (4 * q) + 1) m
  rw [h0, h1]; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private def m0Block (a c rp cp : ℕ) : ℤ :=
  if rp = 0 then if cp = 0 then -((a : ℤ) + 2) else (a : ℤ) + 1
  else if cp = 0 then (a : ℤ) + 3 else -((c : ℤ) + 5)

private def m1Block (a b c rp cp : ℕ) : ℤ :=
  if rp = 0 then if cp = 0 then (a : ℤ) + 4 else -((b : ℤ) + 2)
  else if cp = 0 then -((b : ℤ) + 3) else (c : ℤ) + 4

private def m2Block (b c rp cp : ℕ) : ℤ :=
  if rp = 0 then if cp = 0 then (c : ℤ) + 3 else -((b : ℤ) + 4)
  else if cp = 0 then -((b : ℤ) + 5) else (c : ℤ) + 6

private def sh3Spec (n : ℕ) (d₀ d₁ d₂ : Fin (n / 2)) (d : Fin (n / 2)) (i rp cp : ℕ) :
    Option ℤ :=
  let a := sh3A n i; let b := 2 * n + a; let c := 4 * n + a
  if d = d₀ then some (m0Block a c rp cp) else if d = d₁ then some (m1Block a b c rp cp)
  else if d = d₂ then some (m2Block b c rp cp) else none

/-- Balanced `3`-shiftable `2 × 2` block-diagonal `n × n` array on block diagonals `d₀, d₁, d₂`
(`4 ∣ n`, `8 ≤ n`) with support `[1, 6n + 3] \ {n + 1, 3n + 2, 5n + 3}`. -/
def sh3BlockArray (n : ℕ) (d₀ d₁ d₂ : Fin (n / 2)) : Fin n → Fin n → Option ℤ := fun r col ↦
  have hn : 2 ≤ n := by have := d₀.pos; omega
  let d := blockDiagIdx n hn r col; let i := r.val / 2
  let a : ℤ := if i < n / 4 then 4 * (i : ℤ) else (n : ℤ) + 1 + 4 * ((i - n / 4 : ℕ) : ℤ)
  let b : ℤ := 2 * (n : ℤ) + a; let c : ℤ := 4 * (n : ℤ) + a
  if d = d₀ then some (if r.val % 2 = 0 then if col.val % 2 = 0 then -(a + 2) else a + 1
      else if col.val % 2 = 0 then a + 3 else -(c + 5))
  else if d = d₁ then some (if r.val % 2 = 0 then if col.val % 2 = 0 then a + 4 else -(b + 2)
      else if col.val % 2 = 0 then -(b + 3) else c + 4)
  else if d = d₂ then some (if r.val % 2 = 0 then if col.val % 2 = 0 then c + 3 else -(b + 4)
      else if col.val % 2 = 0 then -(b + 5) else c + 6) else none

lemma sh3BlockArray_def (n : ℕ) (d₀ d₁ d₂ : Fin (n / 2)) :
    sh3BlockArray n d₀ d₁ d₂ = fun r col ↦
      have hn : 2 ≤ n := by have := d₀.pos; omega
      let d := blockDiagIdx n hn r col; let i := r.val / 2
      let a : ℤ := if i < n / 4 then 4 * (i : ℤ) else (n : ℤ) + 1 + 4 * ((i - n / 4 : ℕ) : ℤ)
      let b : ℤ := 2 * (n : ℤ) + a; let c : ℤ := 4 * (n : ℤ) + a
      if d = d₀ then some (if r.val % 2 = 0 then if col.val % 2 = 0 then -(a + 2) else a + 1
          else if col.val % 2 = 0 then a + 3 else -(c + 5))
      else if d = d₁ then some (if r.val % 2 = 0 then if col.val % 2 = 0 then a + 4 else -(b + 2)
          else if col.val % 2 = 0 then -(b + 3) else c + 4)
      else if d = d₂ then some (if r.val % 2 = 0 then if col.val % 2 = 0 then c + 3 else -(b + 4)
          else if col.val % 2 = 0 then -(b + 5) else c + 6) else none := rfl

private lemma sh3BlockArray_eq_blockDiag {n : ℕ} (hn : 8 ≤ n) (d₀ d₁ d₂ : Fin (n / 2)) :
    sh3BlockArray n d₀ d₁ d₂ =
      blockDiagArray (Nat.le_trans (by decide : 2 ≤ 8) hn) (sh3Spec n d₀ d₁ d₂) := by
  funext r col
  have hdiag : ∀ h1 h2 : 2 ≤ n, blockDiagIdx n h1 r col = blockDiagIdx n h2 r col := fun _ _ ↦ rfl
  dsimp only [sh3BlockArray, blockDiagArray, sh3Spec, sh3A, m0Block, m1Block, m2Block]
  rw [hdiag _ (Nat.le_trans (by decide : 2 ≤ 8) hn)]
  by_cases hi : r.val / 2 < n / 4 <;> split_ifs <;> simp

/-- Every filled cell of `sh3BlockArray n d₀ d₁ d₂` has block-diagonal index in
`{d₀, d₁, d₂}`. -/
theorem sh3BlockArray_mem_blockDiags {n : ℕ} (hn : 2 ≤ n) (d₀ d₁ d₂ : Fin (n / 2))
    {r col : Fin n} (h : (sh3BlockArray n d₀ d₁ d₂ r col).isSome) :
    blockDiagIdx n hn r col ∈ ({d₀, d₁, d₂} : Finset (Fin (n / 2))) := by
  simp only [sh3BlockArray] at h; split_ifs at h with h0 h1 h2 <;> simp_all

private lemma sh3_pm_row {a b c rp : ℕ} (hr : rp = 0 ∨ rp = 1) :
    ((0 < m0Block a c rp 0 ∧ m0Block a c rp 1 < 0) ∨
      (m0Block a c rp 0 < 0 ∧ 0 < m0Block a c rp 1)) ∧
    ((0 < m1Block a b c rp 0 ∧ m1Block a b c rp 1 < 0) ∨
      (m1Block a b c rp 0 < 0 ∧ 0 < m1Block a b c rp 1)) ∧
    ((0 < m2Block b c rp 0 ∧ m2Block b c rp 1 < 0) ∨
      (m2Block b c rp 0 < 0 ∧ 0 < m2Block b c rp 1)) := by
  rcases hr with rfl | rfl
  · refine ⟨Or.inr ?_, Or.inl ?_, Or.inl ?_⟩ <;>
      simp only [m0Block, m1Block, m2Block, ↓reduceIte] <;> omega
  · refine ⟨Or.inl ?_, Or.inr ?_, Or.inr ?_⟩ <;>
      simp only [m0Block, m1Block, m2Block, one_ne_zero, ↓reduceIte] <;> omega

private lemma m0_pm_col {a₀ c₀ a₁ c₁ cp : ℕ} (hc : cp = 0 ∨ cp = 1) :
    (0 < m0Block a₀ c₀ 0 cp ∧ m0Block a₁ c₁ 1 cp < 0) ∨
      (m0Block a₀ c₀ 0 cp < 0 ∧ 0 < m0Block a₁ c₁ 1 cp) := by
  rcases hc with rfl | rfl
  · right; simp only [m0Block, one_ne_zero, ↓reduceIte]; omega
  · left; simp only [m0Block, one_ne_zero, ↓reduceIte]; omega

private lemma m1_pm_col {a₀ b₀ c₀ a₁ b₁ c₁ cp : ℕ} (hc : cp = 0 ∨ cp = 1) :
    (0 < m1Block a₀ b₀ c₀ 0 cp ∧ m1Block a₁ b₁ c₁ 1 cp < 0) ∨
      (m1Block a₀ b₀ c₀ 0 cp < 0 ∧ 0 < m1Block a₁ b₁ c₁ 1 cp) := by
  rcases hc with rfl | rfl
  · left; simp only [m1Block, one_ne_zero, ↓reduceIte]; omega
  · right; simp only [m1Block, one_ne_zero, ↓reduceIte]; omega

private lemma m2_pm_col {b₀ c₀ b₁ c₁ cp : ℕ} (hc : cp = 0 ∨ cp = 1) :
    (0 < m2Block b₀ c₀ 0 cp ∧ m2Block b₁ c₁ 1 cp < 0) ∨
      (m2Block b₀ c₀ 0 cp < 0 ∧ 0 < m2Block b₁ c₁ 1 cp) := by
  rcases hc with rfl | rfl
  · left; simp only [m2Block, one_ne_zero, ↓reduceIte]; omega
  · right; simp only [m2Block, one_ne_zero, ↓reduceIte]; omega

/-- For `4 ∣ n`, `8 ≤ n`, and pairwise distinct `d₀, d₁, d₂`, `sh3BlockArray n d₀ d₁ d₂` is
balanced `3`-shiftable. -/
theorem isBalancedShiftable_sh3BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 8 ≤ n)
    {d₀ d₁ d₂ : Fin (n / 2)} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) :
    IsBalancedShiftable 3 (sh3BlockArray n d₀ d₁ d₂) := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) h4)
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 8) hn
  rw [sh3BlockArray_eq_blockDiag hn]
  refine ⟨fun r col z hz ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun col ↦ ?_, fun col ↦ ?_⟩
  · simp only [blockDiagArray, sh3Spec] at hz
    by_cases hr : r.val % 2 = 0 <;> by_cases hc : col.val % 2 = 0 <;>
      split_ifs at hz with h0 h1 h2 <;> cases hz <;> simp [m0Block, m1Block, m2Block, hr, hc] <;>
      omega
  · rw [Finset.card_filter,
      sum_row_blockDiagArray hn2 heven _ (fun o ↦ if 0 < o.getD 0 then 1 else 0) r,
      sum_three_supp h01 h02 h12 _ (fun d h0 h1 h2 ↦ by simp [sh3Spec, h0, h1, h2])]
    simp only [sh3Spec, ↓reduceIte, h01.symm, h02.symm, h12.symm, Option.getD_some]
    obtain ⟨hm0, hm1, hm2⟩ := sh3_pm_row (a := sh3A n (r.val / 2)) (b := 2 * n + sh3A n (r.val / 2))
      (c := 4 * n + sh3A n (r.val / 2)) (Nat.mod_two_eq_zero_or_one r.val)
    rw [row_pos_of_pm hm0, row_pos_of_pm hm1, row_pos_of_pm hm2]
  · rw [Finset.card_filter,
      sum_row_blockDiagArray hn2 heven _ (fun o ↦ if o.getD 0 < 0 then 1 else 0) r,
      sum_three_supp h01 h02 h12 _ (fun d h0 h1 h2 ↦ by simp [sh3Spec, h0, h1, h2])]
    simp only [sh3Spec, ↓reduceIte, h01.symm, h02.symm, h12.symm, Option.getD_some]
    obtain ⟨hm0, hm1, hm2⟩ := sh3_pm_row (a := sh3A n (r.val / 2)) (b := 2 * n + sh3A n (r.val / 2))
      (c := 4 * n + sh3A n (r.val / 2)) (Nat.mod_two_eq_zero_or_one r.val)
    rw [row_neg_of_pm hm0, row_neg_of_pm hm1, row_neg_of_pm hm2]
  · rw [Finset.card_filter,
      sum_col_blockDiagArray hn2 heven _ (fun o ↦ if 0 < o.getD 0 then 1 else 0) col,
      sum_three_supp h01 h02 h12 _ (fun d h0 h1 h2 ↦ by simp [sh3Spec, h0, h1, h2])]
    simp only [sh3Spec, ↓reduceIte, h01.symm, h02.symm, h12.symm, Option.getD_some]
    have hc := Nat.mod_two_eq_zero_or_one col.val
    rw [row_pos_of_pm (m0_pm_col hc), row_pos_of_pm (m1_pm_col hc), row_pos_of_pm (m2_pm_col hc)]
  · rw [Finset.card_filter,
      sum_col_blockDiagArray hn2 heven _ (fun o ↦ if o.getD 0 < 0 then 1 else 0) col,
      sum_three_supp h01 h02 h12 _ (fun d h0 h1 h2 ↦ by simp [sh3Spec, h0, h1, h2])]
    simp only [sh3Spec, ↓reduceIte, h01.symm, h02.symm, h12.symm, Option.getD_some]
    have hc := Nat.mod_two_eq_zero_or_one col.val
    rw [row_neg_of_pm (m0_pm_col hc), row_neg_of_pm (m1_pm_col hc), row_neg_of_pm (m2_pm_col hc)]

/-- Every row sum of `sh3BlockArray n d₀ d₁ d₂` is `0` when `4 ∣ n`, `8 ≤ n`, and
`d₀, d₁, d₂` are pairwise distinct. -/
theorem rowSum_sh3BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 8 ≤ n)
    {d₀ d₁ d₂ : Fin (n / 2)} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) (r : Fin n) :
    rowSum (sh3BlockArray n d₀ d₁ d₂) r = 0 := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) h4)
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 8) hn
  rw [sh3BlockArray_eq_blockDiag hn, rowSum_def,
    sum_row_blockDiagArray hn2 heven _ (fun o ↦ o.getD 0) r,
    sum_three_supp h01 h02 h12 _ (fun d h0 h1 h2 ↦ by simp [sh3Spec, h0, h1, h2])]
  rcases Nat.mod_two_eq_zero_or_one r.val with hrp | hrp <;>
    simp only [sh3Spec, ↓reduceIte, h01.symm, h02.symm, h12.symm, Option.getD_some,
      m0Block, m1Block, m2Block, hrp, one_ne_zero] <;> omega

/-- Every column sum of `sh3BlockArray n d₀ d₁ d₂` is `0` when `4 ∣ n`, `8 ≤ n`, and
`d₀, d₁, d₂` are pairwise distinct. -/
theorem colSum_sh3BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 8 ≤ n)
    {d₀ d₁ d₂ : Fin (n / 2)} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) (col : Fin n) :
    colSum (sh3BlockArray n d₀ d₁ d₂) col = 0 := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) h4)
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 8) hn
  rw [sh3BlockArray_eq_blockDiag hn, colSum_def,
    sum_col_blockDiagArray hn2 heven _ (fun o ↦ o.getD 0) col,
    sum_three_supp h01 h02 h12 _ (fun d h0 h1 h2 ↦ by simp [sh3Spec, h0, h1, h2])]
  rcases Nat.mod_two_eq_zero_or_one col.val with hcp | hcp <;>
    simp only [sh3Spec, ↓reduceIte, h01.symm, h02.symm, h12.symm, Option.getD_some,
      m0Block, m1Block, m2Block, hcp, one_ne_zero] <;> omega

private lemma sh3Spec_mem_iff {n : ℕ} {d₀ d₁ d₂ : Fin (n / 2)}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) {m : ℕ} :
    (∃ (d i : Fin (n / 2)) (rp cp : Fin 2) (z : ℤ),
      sh3Spec n d₀ d₁ d₂ d i.val rp.val cp.val = some z ∧ z.natAbs = m) ↔
      ∃ i : Fin (n / 2),
        (sh3A n i.val + 1 ≤ m ∧ m ≤ sh3A n i.val + 4) ∨
        (2 * n + 1 + (sh3A n i.val + 1) ≤ m ∧ m ≤ 2 * n + 1 + (sh3A n i.val + 4)) ∨
        (4 * n + 2 + (sh3A n i.val + 1) ≤ m ∧ m ≤ 4 * n + 2 + (sh3A n i.val + 4)) := by
  constructor
  · rintro ⟨d, i, rp, cp, z, hz, rfl⟩
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have ha0 : (0 : ℤ) ≤ sh3A n i.val := Int.natCast_nonneg _
    simp only [sh3Spec] at hz
    rcases (by omega : rp.val = 0 ∨ rp.val = 1) with hrp | hrp <;>
      rcases (by omega : cp.val = 0 ∨ cp.val = 1) with hcp | hcp <;>
      split_ifs at hz with h0 h1 h2 <;> cases hz <;>
      simp only [m0Block, m1Block, m2Block, hrp, hcp, one_ne_zero, ↓reduceIte,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    all_goals first
      | exact ⟨i, Or.inl (by omega)⟩
      | exact ⟨i, Or.inr (Or.inl (by omega))⟩
      | exact ⟨i, Or.inr (Or.inr (by omega))⟩
  · rintro ⟨i, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩
    · rcases (by omega : m = sh3A n i.val + 1 ∨ m = sh3A n i.val + 2 ∨
        m = sh3A n i.val + 3 ∨ m = sh3A n i.val + 4) with rfl | rfl | rfl | rfl
      · exact ⟨d₀, i, 0, 1, ((sh3A n i.val + 1 : ℕ) : ℤ), by simp [sh3Spec, m0Block], by omega⟩
      · exact ⟨d₀, i, 0, 0, -((sh3A n i.val + 2 : ℕ) : ℤ), by simp [sh3Spec, m0Block], by omega⟩
      · exact ⟨d₀, i, 1, 0, ((sh3A n i.val + 3 : ℕ) : ℤ), by simp [sh3Spec, m0Block], by omega⟩
      · exact ⟨d₁, i, 0, 0, ((sh3A n i.val + 4 : ℕ) : ℤ),
          by simp [sh3Spec, h01.symm, m1Block], by omega⟩
    · rcases (by omega : m = 2 * n + sh3A n i.val + 2 ∨ m = 2 * n + sh3A n i.val + 3 ∨
        m = 2 * n + sh3A n i.val + 4 ∨ m = 2 * n + sh3A n i.val + 5) with rfl | rfl | rfl | rfl
      · exact ⟨d₁, i, 0, 1, -((2 * n + sh3A n i.val + 2 : ℕ) : ℤ),
          by simp [sh3Spec, h01.symm, m1Block], by omega⟩
      · exact ⟨d₁, i, 1, 0, -((2 * n + sh3A n i.val + 3 : ℕ) : ℤ),
          by simp [sh3Spec, h01.symm, m1Block], by omega⟩
      · exact ⟨d₂, i, 0, 1, -((2 * n + sh3A n i.val + 4 : ℕ) : ℤ),
          by simp [sh3Spec, h02.symm, h12.symm, m2Block], by omega⟩
      · exact ⟨d₂, i, 1, 0, -((2 * n + sh3A n i.val + 5 : ℕ) : ℤ),
          by simp [sh3Spec, h02.symm, h12.symm, m2Block], by omega⟩
    · rcases (by omega : m = 4 * n + sh3A n i.val + 3 ∨ m = 4 * n + sh3A n i.val + 4 ∨
        m = 4 * n + sh3A n i.val + 5 ∨ m = 4 * n + sh3A n i.val + 6) with rfl | rfl | rfl | rfl
      · exact ⟨d₂, i, 0, 0, ((4 * n + sh3A n i.val + 3 : ℕ) : ℤ),
          by simp [sh3Spec, h02.symm, h12.symm, m2Block], by omega⟩
      · exact ⟨d₁, i, 1, 1, ((4 * n + sh3A n i.val + 4 : ℕ) : ℤ),
          by simp [sh3Spec, h01.symm, m1Block], by omega⟩
      · exact ⟨d₀, i, 1, 1, -((4 * n + sh3A n i.val + 5 : ℕ) : ℤ),
          by simp [sh3Spec, m0Block], by omega⟩
      · exact ⟨d₂, i, 1, 1, ((4 * n + sh3A n i.val + 6 : ℕ) : ℤ),
          by simp [sh3Spec, h02.symm, h12.symm, m2Block], by omega⟩

/-- For `4 ∣ n`, `8 ≤ n`, and pairwise distinct `d₀, d₁, d₂`, the support of
`sh3BlockArray n d₀ d₁ d₂` is `[1, 6n + 3] \ {n + 1, 3n + 2, 5n + 3}`. -/
theorem supportFinset_sh3BlockArray {n : ℕ} (h4 : 4 ∣ n) (hn : 8 ≤ n)
    {d₀ d₁ d₂ : Fin (n / 2)} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) :
    supportFinset (sh3BlockArray n d₀ d₁ d₂) =
      (((Finset.Icc 1 (6 * n + 3)).erase (n + 1)).erase (3 * n + 2)).erase (5 * n + 3) := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) h4)
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 8) hn
  rw [sh3BlockArray_eq_blockDiag hn]; ext m
  rw [mem_supportFinset_blockDiagArray hn2 heven, sh3Spec_mem_iff h01 h02 h12]
  rcases h4 with ⟨q, rfl⟩
  rw [exists_or, exists_or, exists_sh3A_range q m,
    exists_sh3A_shift q (2 * (4 * q) + 1) m, exists_sh3A_shift q (4 * (4 * q) + 2) m]
  simp only [Finset.mem_erase, Finset.mem_Icc]; omega

end BlockShiftable

/-! ### List overlay of partial arrays -/

section OverlayList

/-- Left-biased overlay of a list of partial `n × n` integer arrays. -/
def overlayList {n : ℕ} (L : List (Fin n → Fin n → Option ℤ)) : Fin n → Fin n → Option ℤ :=
  L.foldr overlayArray (fun _ _ ↦ none)

lemma overlayList_def {n : ℕ} (L : List (Fin n → Fin n → Option ℤ)) :
    overlayList L = L.foldr overlayArray (fun _ _ ↦ none) := rfl

@[simp] lemma overlayList_nil {n : ℕ} :
    overlayList ([] : List (Fin n → Fin n → Option ℤ)) = fun _ _ ↦ none := rfl

@[simp] lemma overlayList_cons {n : ℕ} (A : Fin n → Fin n → Option ℤ)
    (L : List (Fin n → Fin n → Option ℤ)) :
    overlayList (A :: L) = overlayArray A (overlayList L) := rfl

lemma isSome_overlayList_iff {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)} {i j : Fin n} :
    (overlayList L i j).isSome ↔ ∃ A ∈ L, (A i j).isSome := by
  induction L with | nil => simp | cons A L ih => simp [overlayList_cons, Option.isSome_or, ih]

/-- `overlayList L` is cell-disjoint on the left from `B` iff every member of `L` is
cell-disjoint from `B`. -/
theorem disjointCells_overlayList_left {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    {B : Fin n → Fin n → Option ℤ} :
    DisjointCells (overlayList L) B ↔ ∀ A ∈ L, DisjointCells A B := by
  induction L with
  | nil => simp [disjointCells_iff]
  | cons A L ih => rw [overlayList_cons, disjointCells_overlayArray_left, ih]; simp

/-- `A` is cell-disjoint from `overlayList L` iff `A` is cell-disjoint from every member of
`L`. -/
theorem disjointCells_overlayList_right {n : ℕ} {A : Fin n → Fin n → Option ℤ}
    {L : List (Fin n → Fin n → Option ℤ)} :
    DisjointCells A (overlayList L) ↔ ∀ B ∈ L, DisjointCells A B :=
  ⟨fun h B hB ↦
      disjointCells_symm ((disjointCells_overlayList_left.mp (disjointCells_symm h)) B hB),
    fun h ↦ disjointCells_symm (disjointCells_overlayList_left.mpr fun B hB ↦
      disjointCells_symm (h B hB))⟩

private lemma sum_overlayList {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : (Fin n → Fin n → Option ℤ) → M) (h0 : F (fun _ _ ↦ none) = 0)
    (hadd : ∀ A B, DisjointCells A B → F (overlayArray A B) = F A + F B)
    {L : List (Fin n → Fin n → Option ℤ)} (hL : L.Pairwise DisjointCells) :
    F (overlayList L) = (L.map F).sum := by
  induction L with
  | nil => simp [h0]
  | cons A L ih =>
    rw [List.pairwise_cons] at hL
    rw [overlayList_cons, hadd _ _ (disjointCells_overlayList_right.mpr hL.1), ih hL.2,
      List.map_cons, List.sum_cons]

/-- Additivity of `rowCount` over `overlayList` for pairwise cell-disjoint arrays. -/
theorem rowCount_overlayList {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    (hL : L.Pairwise DisjointCells) (i : Fin n) :
    rowCount (overlayList L) i = (L.map fun A ↦ rowCount A i).sum :=
  sum_overlayList (fun A ↦ rowCount A i) (rowCount_none i)
    (fun _ _ h ↦ rowCount_overlayArray h i) hL

/-- Additivity of `colCount` over `overlayList` for pairwise cell-disjoint arrays. -/
theorem colCount_overlayList {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    (hL : L.Pairwise DisjointCells) (j : Fin n) :
    colCount (overlayList L) j = (L.map fun A ↦ colCount A j).sum :=
  sum_overlayList (fun A ↦ colCount A j) (colCount_none j)
    (fun _ _ h ↦ colCount_overlayArray h j) hL

/-- Additivity of `rowSum` over `overlayList` for pairwise cell-disjoint arrays. -/
theorem rowSum_overlayList {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    (hL : L.Pairwise DisjointCells) (i : Fin n) :
    rowSum (overlayList L) i = (L.map fun A ↦ rowSum A i).sum :=
  sum_overlayList (fun A ↦ rowSum A i) (rowSum_none i)
    (fun _ _ h ↦ rowSum_overlayArray h i) hL

/-- Additivity of `colSum` over `overlayList` for pairwise cell-disjoint arrays. -/
theorem colSum_overlayList {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    (hL : L.Pairwise DisjointCells) (j : Fin n) :
    colSum (overlayList L) j = (L.map fun A ↦ colSum A j).sum :=
  sum_overlayList (fun A ↦ colSum A j) (colSum_none j)
    (fun _ _ h ↦ colSum_overlayArray h j) hL

/-- Support finset of `overlayList` for pairwise cell-disjoint arrays. -/
theorem supportFinset_overlayList {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    (hL : L.Pairwise DisjointCells) :
    supportFinset (overlayList L) = L.foldr (fun A s ↦ supportFinset A ∪ s) ∅ := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.pairwise_cons] at hL
    rw [overlayList_cons, supportFinset_overlayArray (disjointCells_overlayList_right.mpr hL.1),
      ih hL.2]; rfl

/-- Membership characterization for `supportFinset (overlayList L)` when `L` is pairwise
cell-disjoint. -/
theorem mem_supportFinset_overlayList {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    (hL : L.Pairwise DisjointCells) {m : ℕ} :
    m ∈ supportFinset (overlayList L) ↔ ∃ A ∈ L, m ∈ supportFinset A := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.pairwise_cons] at hL
    rw [overlayList_cons, supportFinset_overlayArray (disjointCells_overlayList_right.mpr hL.1),
      Finset.mem_union, ih hL.2]; simp

end OverlayList
end HeffterArray

