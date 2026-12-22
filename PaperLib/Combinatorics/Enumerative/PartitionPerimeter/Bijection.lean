module

public import PaperLib.Combinatorics.Enumerative.PartitionPerimeter.Basic
public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Order.Interval.Finset.Nat

/-!
# The Composition--Partition Perimeter Bijection

This module constructs the canonical bijection between integer compositions of `k` and integer
partitions (of arbitrary size `m`) having perimeter `k`:

1. **Forward map (`Composition.toPartitionRowLens`, `Composition.toPartition`,
   `Composition.toSigmaPartition`)**: Recursively builds a weakly decreasing list of positive row
   lengths from the tail of `c.blocks`, recovers its partial-sum and adjacent-difference
   identities, and verifies perimeter conservation `c.toPartition.perimeter = k`.
2. **Inverse map (`Nat.Partition.toComposition`)**: Sends a partition `p` with sorted parts
   `w := p.parts.sort (· ≥ ·)` to the composition whose blocks record the step differences
   `w[i] - w[i + 1] + 1` followed by the smallest part `w[L - 1]`.
3. **Bijection (`Composition.perimeterEquiv`)**: Proves the two-sided inverse identities
   `Nat.Partition.toSigmaPartition_toComposition` and `Composition.toComposition_toSigmaPartition`
   (together with `Composition.toComposition_toPartition`), packaging them into the equivalence
   `Composition.perimeterEquiv`.

## Main declarations

- `Composition.toPartitionRowLens`, `Composition.toPartitionRowLens_def`,
  `Composition.length_toPartitionRowLens`, `Composition.toPartitionRowLens_zero`,
  `Composition.pos_of_mem_toPartitionRowLens`, `Composition.toPartitionRowLens_sortedGE`,
  `Composition.getElem_toPartitionRowLens`, `Composition.getElem_toPartitionRowLens_sub_succ`,
  `Composition.getElem_toPartitionRowLens_last`, `Composition.toPartitionRowLens_head?`,
  `Composition.getElem_toPartitionRowLens_zero_add_length_sub_one`: forward row-length list and
  its length, positivity, sortedness, partial-sum, and adjacent-difference properties.
- `Composition.toPartitionSize`, `Composition.toPartitionSize_def`,
  `Composition.toPartitionSize_zero`, `Composition.toPartition`, `Composition.toPartition_parts`,
  `Composition.toPartition_parts_sort`, `Composition.card_toPartition_parts`,
  `Composition.toSigmaPartition`, `Composition.toSigmaPartition_def`,
  `Composition.toSigmaPartition_fst`, `Composition.toSigmaPartition_snd_parts`,
  `Composition.perimeter_toPartition`, `Composition.perimeter_toSigmaPartition`,
  `Composition.toSigmaPartition_parts_sort`, `Composition.card_toSigmaPartition_parts`: forward
  partition and sigma-partition maps and their perimeter conservation.
- `Nat.Partition.sigma_eq_iff_parts_eq`, `Nat.Partition.toComposition`,
  `Nat.Partition.toComposition_blocks`, `Nat.Partition.toComposition_length`,
  `Nat.Partition.toComposition_blocks_getElem`, `Nat.Partition.toComposition_blocks_last`,
  `Nat.Partition.toComposition_blocks_congr`: inverse composition map and its block-level API.
- `Nat.Partition.toSigmaPartition_toComposition`, `Composition.toComposition_toSigmaPartition`,
  `Composition.toComposition_toPartition`, `Composition.perimeterEquiv`,
  `Composition.perimeterEquiv_apply`, `Composition.perimeterEquiv_symm_apply`: round-trip
  identities and canonical equivalence between `Composition k` and fixed-perimeter partitions.

## References

* Hunter Waldron, *A combinatorial proof of a partition perimeter inequality*, arXiv:2302.00645
  (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Private List Conversions Between Compositions and Sorted Partitions -/

private def rowLensAux : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    match rowLensAux (b :: t) with
    | [] => [a]
    | h :: r => (a - 1 + h) :: h :: r

private theorem rowLensAux_cons_cons (a b : ℕ) (t : List ℕ) :
    rowLensAux (a :: b :: t) =
      match rowLensAux (b :: t) with
      | [] => [a]
      | h :: r => (a - 1 + h) :: h :: r :=
  rfl

private theorem rowLensAux_length (l : List ℕ) : (rowLensAux l).length = l.length := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: t =>
    have ih := rowLensAux_length (b :: t)
    rw [rowLensAux_cons_cons]
    cases hres : rowLensAux (b :: t) with
    | nil =>
      rw [hres, List.length_nil] at ih
      simp at ih
    | cons h r =>
      rw [hres, List.length_cons] at ih
      simp [ih]

private theorem rowLensAux_cons_exists (a b : ℕ) (t : List ℕ) :
    ∃ h r, rowLensAux (b :: t) = h :: r ∧
      rowLensAux (a :: b :: t) = (a - 1 + h) :: h :: r := by
  have hlen := rowLensAux_length (b :: t)
  cases hres : rowLensAux (b :: t) with
  | nil =>
    rw [hres, List.length_nil] at hlen
    simp at hlen
  | cons h r =>
    exact ⟨h, r, rfl, by rw [rowLensAux_cons_cons, hres]⟩

private theorem foldr_rowLens_eq (f : ℕ → List ℕ → List ℕ) (hf0 : ∀ a, f a [] = [a])
    (hfc : ∀ a h r, f a (h :: r) = (a - 1 + h) :: h :: r) (l : List ℕ) :
    l.foldr f [] = rowLensAux l := by
  match l with
  | [] => rfl
  | [a] => simp [hf0, rowLensAux]
  | a :: b :: t =>
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    have ih := foldr_rowLens_eq f hf0 hfc (b :: t)
    rw [List.foldr_cons, ih, hres, hfc, hrec]

private theorem rowLensAux_pos :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → ∀ x ∈ rowLensAux l, 0 < x
  | [], _, x, hx => by simp [rowLensAux] at hx
  | [a], hl, x, hx => by
    simp only [rowLensAux, List.mem_singleton] at hx
    rw [hx]
    exact hl a List.mem_cons_self
  | a :: b :: t, hl, x, hx => by
    have htail := rowLensAux_pos (b :: t) fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    rw [hrec] at hx
    rw [hres] at htail
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hh : 0 < h := htail h List.mem_cons_self
      omega
    · exact htail x hx'

private theorem rowLensAux_sortedGE :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → (rowLensAux l).SortedGE
  | [], _ => List.sortedGE_nil
  | [_], _ => List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩
  | a :: b :: t, hl => by
    have htail_pos : ∀ y ∈ b :: t, 0 < y := fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
    have ih := rowLensAux_sortedGE (b :: t) htail_pos
    have ha : 0 < a := hl a List.mem_cons_self
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    rw [hres] at ih
    rw [hrec]
    refine List.sortedGE_cons.mpr ⟨fun y hy ↦ ?_, ih⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ((List.sortedGE_cons.mp ih).1 y hy').trans (by omega)

private theorem sum_Ico_shift (f : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Finset.Ico (a + 1) (b + 1), f j = ∑ j ∈ Finset.Ico a b, f (j + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Ico] at hj
    have : j - 1 + 1 = j := by omega
    rw [this]

private theorem rowLensAux_getElem_eq_sum (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) (i : ℕ)
    (hi : i < l.length) :
    (rowLensAux l)[i]'(rowLensAux_length l ▸ hi) =
      1 + ∑ j ∈ Finset.Ico i l.length, (l.getD j 0 - 1) := by
  match l with
  | [] => simp at hi
  | [a] =>
    have ha : 0 < a := hl a List.mem_cons_self
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [rowLensAux]
    omega
  | a :: b :: t =>
    have htail_pos : ∀ y ∈ b :: t, 0 < y := fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
    have hpos_r := rowLensAux_pos (b :: t) htail_pos
    have ha : 0 < a := hl a List.mem_cons_self
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    have hh : 0 < h := hpos_r h (hres ▸ List.mem_cons_self)
    cases i with
    | zero =>
      have ih0 := rowLensAux_getElem_eq_sum (b :: t) htail_pos 0 (by simp)
      simp only [hres, List.getElem_cons_zero] at ih0
      have hsum_split :
          ∑ j ∈ Finset.Ico 0 (a :: b :: t).length, ((a :: b :: t).getD j 0 - 1) =
            ((a :: b :: t).getD 0 0 - 1) +
              ∑ j ∈ Finset.Ico 1 (a :: b :: t).length, ((a :: b :: t).getD j 0 - 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by simp)]
      have hshift :
          ∑ j ∈ Finset.Ico 1 (a :: b :: t).length, ((a :: b :: t).getD j 0 - 1) =
            ∑ j ∈ Finset.Ico 0 (b :: t).length, ((b :: t).getD j 0 - 1) := by
        rw [List.length_cons,
          sum_Ico_shift (fun j ↦ (a :: b :: t).getD j 0 - 1) 0 (b :: t).length]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      simp only [hrec, List.getElem_cons_zero]
      rw [hsum_split, hshift]
      simp only [List.getD_cons_zero]
      omega
    | succ i' =>
      have hi' : i' < (b :: t).length := by simpa [List.length_cons] using hi
      have ih := rowLensAux_getElem_eq_sum (b :: t) htail_pos i' hi'
      have hshift :
          ∑ j ∈ Finset.Ico (i' + 1) (a :: b :: t).length, ((a :: b :: t).getD j 0 - 1) =
            ∑ j ∈ Finset.Ico i' (b :: t).length, ((b :: t).getD j 0 - 1) := by
        rw [List.length_cons,
          sum_Ico_shift (fun j ↦ (a :: b :: t).getD j 0 - 1) i' (b :: t).length]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      simp only [hrec, List.getElem_cons_succ, hshift]
      simpa [hres] using ih

private theorem rowLensAux_getElem_sub_succ (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) (i : ℕ)
    (hi : i + 1 < l.length) :
    (rowLensAux l)[i]'(rowLensAux_length l ▸ Nat.lt_of_succ_lt hi) -
      (rowLensAux l)[i + 1]'(rowLensAux_length l ▸ hi) + 1 = l[i]'(Nat.lt_of_succ_lt hi) := by
  match l with
  | [] => simp at hi
  | [_] => simp at hi
  | a :: b :: t =>
    have htail_pos : ∀ y ∈ b :: t, 0 < y := fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
    have ha : 0 < a := hl a List.mem_cons_self
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    cases i with
    | zero =>
      simp only [hrec, List.getElem_cons_zero, List.getElem_cons_succ]
      omega
    | succ i' =>
      have hi' : i' + 1 < (b :: t).length := by simpa [List.length_cons] using hi
      have ih := rowLensAux_getElem_sub_succ (b :: t) htail_pos i' hi'
      simp only [hrec, List.getElem_cons_succ]
      simpa [hres] using ih

private theorem rowLensAux_getElem_last :
    ∀ (l : List ℕ) (hne : l ≠ []),
      (rowLensAux l)[l.length - 1]'(by
          rw [rowLensAux_length]
          exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
        l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | a :: b :: t, _ => by
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    have ih := rowLensAux_getElem_last (b :: t) (List.cons_ne_nil b t)
    simp only [hrec, List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
    simpa [hres] using ih

private theorem rowLensAux_head_add_length_sub_one (l : List ℕ) (hl : ∀ x ∈ l, 0 < x)
    (hne : l ≠ []) :
    (rowLensAux l)[0]'(rowLensAux_length l ▸ List.length_pos_of_ne_nil hne) + l.length - 1 =
      l.sum := by
  match l with
  | [] => exact absurd rfl hne
  | [a] => simp [rowLensAux]
  | a :: b :: t =>
    have htail_pos : ∀ y ∈ b :: t, 0 < y := fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
    have hpos_r := rowLensAux_pos (b :: t) htail_pos
    have ha : 0 < a := hl a List.mem_cons_self
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    have hh : 0 < h := hpos_r h (hres ▸ List.mem_cons_self)
    have ih := rowLensAux_head_add_length_sub_one (b :: t) htail_pos (List.cons_ne_nil b t)
    simp only [hres, List.getElem_cons_zero, List.length_cons, List.sum_cons] at ih
    simp only [hrec, List.getElem_cons_zero, List.length_cons, List.sum_cons]
    omega

private def blocksOfRowLens : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: t => (a - b + 1) :: blocksOfRowLens (b :: t)

private theorem blocksOfRowLens_eq_zipWith (w : List ℕ) :
    blocksOfRowLens w = w.zipWith (fun a b ↦ a - b + 1) w.tail ++ w.getLast?.toList := by
  match w with
  | [] => rfl
  | [a] => rfl
  | a :: b :: t =>
    have ih := blocksOfRowLens_eq_zipWith (b :: t)
    simp only [blocksOfRowLens, List.tail_cons, List.zipWith_cons_cons, List.getLast?_cons_cons,
      List.cons_append]
    congr 1

private theorem blocksOfRowLens_length (w : List ℕ) :
    (blocksOfRowLens w).length = w.length := by
  match w with
  | [] => rfl
  | [a] => rfl
  | a :: b :: t =>
    simp [blocksOfRowLens, blocksOfRowLens_length (b :: t)]

private theorem blocksOfRowLens_pos :
    ∀ w : List ℕ, (∀ x ∈ w, 0 < x) → ∀ x ∈ blocksOfRowLens w, 0 < x
  | [], _, x, hx => by simp [blocksOfRowLens] at hx
  | [a], hw, x, hx => by
    simp only [blocksOfRowLens, List.mem_singleton] at hx
    rw [hx]
    exact hw a List.mem_cons_self
  | a :: b :: t, hw, x, hx => by
    simp only [blocksOfRowLens, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · exact blocksOfRowLens_pos (b :: t) (fun y hy ↦ hw y (List.mem_cons_of_mem a hy)) x hx'

private theorem blocksOfRowLens_sum_ne_nil (w : List ℕ) (hs : w.SortedGE) (hne : w ≠ []) :
    (blocksOfRowLens w).sum = w[0]'(List.length_pos_of_ne_nil hne) + w.length - 1 := by
  match w with
  | [] => exact absurd rfl hne
  | [a] => simp [blocksOfRowLens]
  | a :: b :: t =>
    have hba : b ≤ a := hs.pairwise.rel_head_tail List.mem_cons_self
    have ih := blocksOfRowLens_sum_ne_nil (b :: t) hs.pairwise.tail.sortedGE
      (List.cons_ne_nil b t)
    simp only [blocksOfRowLens, List.sum_cons, List.getElem_cons_zero, List.length_cons] at ih ⊢
    omega

private theorem blocksOfRowLens_rowLensAux (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) :
    blocksOfRowLens (rowLensAux l) = l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: t =>
    have htail_pos : ∀ y ∈ b :: t, 0 < y := fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
    have ha : 0 < a := hl a List.mem_cons_self
    have ih := blocksOfRowLens_rowLensAux (b :: t) htail_pos
    obtain ⟨h, r, hres, hrec⟩ := rowLensAux_cons_exists a b t
    rw [hrec, blocksOfRowLens]
    have hhead : a - 1 + h - h + 1 = a := by omega
    rw [hhead]
    congr 1
    simpa [hres] using ih

private theorem rowLensAux_blocksOfRowLens (w : List ℕ) (hs : w.SortedGE) :
    rowLensAux (blocksOfRowLens w) = w := by
  match w with
  | [] => rfl
  | [a] => rfl
  | a :: b :: t =>
    have hba : b ≤ a := hs.pairwise.rel_head_tail List.mem_cons_self
    have ih := rowLensAux_blocksOfRowLens (b :: t) hs.pairwise.tail.sortedGE
    have hlen := blocksOfRowLens_length (b :: t)
    simp only [blocksOfRowLens]
    cases hres : blocksOfRowLens (b :: t) with
    | nil =>
      rw [hres, List.length_nil] at hlen
      simp at hlen
    | cons u us =>
      rw [rowLensAux_cons_cons, ← hres, ih]
      dsimp only
      have hfirst : a - b + 1 - 1 + b = a := by omega
      rw [hfirst]

/-! ### Forward Map from Compositions to Fixed-Perimeter Partitions -/

namespace Composition

/-- Given a composition `c : Composition k`, recursively build the weakly decreasing list of
positive row lengths `c.toPartitionRowLens` from the tail of `c.blocks`. -/
def toPartitionRowLens {k : ℕ} (c : Composition k) : List ℕ :=
  c.blocks.foldr (fun a r ↦ match r with | [] => [a] | h :: _ => (a - 1 + h) :: r) []

/-- Definitional unfolding of `Composition.toPartitionRowLens`. -/
theorem toPartitionRowLens_def {k : ℕ} (c : Composition k) :
    c.toPartitionRowLens =
      c.blocks.foldr (fun a r ↦ match r with | [] => [a] | h :: _ => (a - 1 + h) :: r) [] := by
  rfl

private theorem toPartitionRowLens_eq_aux {k : ℕ} (c : Composition k) :
    c.toPartitionRowLens = rowLensAux c.blocks := by
  rw [toPartitionRowLens_def]
  refine foldr_rowLens_eq _ ?_ ?_ c.blocks
  · intro a
    rfl
  · intro a h r
    rfl

/-- The row-length list `c.toPartitionRowLens` has the same length as `c.blocks`. -/
@[simp]
theorem length_toPartitionRowLens {k : ℕ} (c : Composition k) :
    c.toPartitionRowLens.length = c.length := by
  rw [toPartitionRowLens_eq_aux, rowLensAux_length, blocks_length]

/-- For a composition of `0`, `toPartitionRowLens` is the empty list. -/
@[simp]
theorem toPartitionRowLens_zero (c : Composition 0) : c.toPartitionRowLens = [] := by
  rw [toPartitionRowLens_eq_aux, c.blocks_eq_nil.mpr rfl, rowLensAux]

/-- Every entry of `c.toPartitionRowLens` is strictly positive. -/
theorem pos_of_mem_toPartitionRowLens {k : ℕ} (c : Composition k) {x : ℕ}
    (hx : x ∈ c.toPartitionRowLens) : 0 < x := by
  rw [toPartitionRowLens_eq_aux] at hx
  exact rowLensAux_pos c.blocks (fun y hy ↦ c.blocks_pos hy) x hx

/-- The row-length list `c.toPartitionRowLens` is weakly decreasing. -/
theorem toPartitionRowLens_sortedGE {k : ℕ} (c : Composition k) :
    c.toPartitionRowLens.SortedGE := by
  rw [toPartitionRowLens_eq_aux]
  exact rowLensAux_sortedGE c.blocks (fun y hy ↦ c.blocks_pos hy)

/-- Each entry `c.toPartitionRowLens[i]` equals `1` plus the sum of `c.blocks[j] - 1` over all
`j` in `Finset.Ico i c.length`. -/
theorem getElem_toPartitionRowLens {k : ℕ} (c : Composition k) {i : ℕ} (hi : i < c.length) :
    c.toPartitionRowLens[i]'(c.length_toPartitionRowLens.symm ▸ hi) =
      1 + ∑ j ∈ Finset.Ico i c.length, (c.blocks.getD j 0 - 1) := by
  simpa [toPartitionRowLens_eq_aux] using
    rowLensAux_getElem_eq_sum c.blocks (fun y hy ↦ c.blocks_pos hy) i hi

/-- Adjacent difference identity: for `i + 1 < c.length`,
`c.toPartitionRowLens[i] - c.toPartitionRowLens[i + 1] + 1 = c.blocks[i]`. -/
theorem getElem_toPartitionRowLens_sub_succ {k : ℕ} (c : Composition k) {i : ℕ}
    (hi : i + 1 < c.length) :
    c.toPartitionRowLens[i]'(c.length_toPartitionRowLens.symm ▸ Nat.lt_of_succ_lt hi) -
        c.toPartitionRowLens[i + 1]'(c.length_toPartitionRowLens.symm ▸ hi) + 1 =
      c.blocks[i]'(Nat.lt_of_succ_lt hi) := by
  simpa [toPartitionRowLens_eq_aux] using
    rowLensAux_getElem_sub_succ c.blocks (fun y hy ↦ c.blocks_pos hy) i hi

/-- For `0 < k`, the last entry of `c.toPartitionRowLens` equals the last block of `c`. -/
theorem getElem_toPartitionRowLens_last {k : ℕ} (hk : 0 < k) (c : Composition k) :
    c.toPartitionRowLens[c.length - 1]'(by
        rw [c.length_toPartitionRowLens]
        exact Nat.sub_lt (c.length_pos_of_pos hk) Nat.one_pos) =
      c.blocks[c.length - 1]'(Nat.sub_lt (c.length_pos_of_pos hk) Nat.one_pos) := by
  have hne : c.blocks ≠ [] := by
    rw [ne_eq, c.blocks_eq_nil]
    exact hk.ne'
  simpa [toPartitionRowLens_eq_aux] using rowLensAux_getElem_last c.blocks hne

/-- For `0 < k`, `c.toPartitionRowLens.head?` is `some` of its zeroth entry. -/
theorem toPartitionRowLens_head? {k : ℕ} (hk : 0 < k) (c : Composition k) :
    c.toPartitionRowLens.head? =
      some (c.toPartitionRowLens[0]'(c.length_toPartitionRowLens.symm ▸
        c.length_pos_of_pos hk)) := by
  have hlen : 0 < c.toPartitionRowLens.length :=
    c.length_toPartitionRowLens.symm ▸ c.length_pos_of_pos hk
  rcases List.exists_cons_of_length_pos hlen with ⟨x, xs, hxs⟩
  simp [hxs]

/-- For `0 < k`, the first row length plus `c.length - 1` recovers `k`. -/
theorem getElem_toPartitionRowLens_zero_add_length_sub_one {k : ℕ} (hk : 0 < k)
    (c : Composition k) :
    c.toPartitionRowLens[0]'(c.length_toPartitionRowLens.symm ▸ c.length_pos_of_pos hk) +
      c.length - 1 = k := by
  have hne : c.blocks ≠ [] := by
    rw [ne_eq, c.blocks_eq_nil]
    exact hk.ne'
  simpa [toPartitionRowLens_eq_aux, c.blocks_sum] using
    rowLensAux_head_add_length_sub_one c.blocks (fun y hy ↦ c.blocks_pos hy) hne

/-- The integer partitioned by `c.toPartition`, equal to `c.toPartitionRowLens.sum`. -/
def toPartitionSize {k : ℕ} (c : Composition k) : ℕ :=
  c.toPartitionRowLens.sum

/-- Definitional unfolding of `Composition.toPartitionSize`. -/
theorem toPartitionSize_def {k : ℕ} (c : Composition k) :
    c.toPartitionSize = c.toPartitionRowLens.sum := by
  rfl

/-- For a composition of `0`, the associated partition size is `0`. -/
@[simp]
theorem toPartitionSize_zero (c : Composition 0) : c.toPartitionSize = 0 := by
  rw [toPartitionSize_def, toPartitionRowLens_zero, List.sum_nil]

/-- The integer partition of `c.toPartitionSize` associated with a composition `c`. -/
def toPartition {k : ℕ} (c : Composition k) : Nat.Partition c.toPartitionSize where
  parts := (c.toPartitionRowLens : Multiset ℕ)
  parts_pos hx := c.pos_of_mem_toPartitionRowLens (Multiset.mem_coe.mp hx)
  parts_sum := by rw [Multiset.sum_coe, toPartitionSize_def]

/-- The multiset of parts of `c.toPartition` is `c.toPartitionRowLens`. -/
@[simp]
theorem toPartition_parts {k : ℕ} (c : Composition k) :
    c.toPartition.parts = (c.toPartitionRowLens : Multiset ℕ) := by
  rfl

/-- Sorting the parts of `c.toPartition` in weakly decreasing order recovers
`c.toPartitionRowLens`. -/
theorem toPartition_parts_sort {k : ℕ} (c : Composition k) :
    c.toPartition.parts.sort (· ≥ ·) = c.toPartitionRowLens := by
  rw [toPartition_parts, Multiset.coe_sort,
    List.mergeSort_eq_self _ c.toPartitionRowLens_sortedGE.pairwise]

/-- The number of parts of `c.toPartition` equals `c.length`. -/
theorem card_toPartition_parts {k : ℕ} (c : Composition k) :
    c.toPartition.parts.card = c.length := by
  rw [toPartition_parts, Multiset.coe_card, length_toPartitionRowLens]

/-- The dependent pair `⟨c.toPartitionSize, c.toPartition⟩` of a composition `c`. -/
def toSigmaPartition {k : ℕ} (c : Composition k) : Σ m : ℕ, Nat.Partition m :=
  ⟨c.toPartitionSize, c.toPartition⟩

/-- Definitional unfolding of `Composition.toSigmaPartition`. -/
theorem toSigmaPartition_def {k : ℕ} (c : Composition k) :
    c.toSigmaPartition = ⟨c.toPartitionSize, c.toPartition⟩ := by
  rfl

/-- The first component of `c.toSigmaPartition` is `c.toPartitionSize`. -/
@[simp]
theorem toSigmaPartition_fst {k : ℕ} (c : Composition k) :
    c.toSigmaPartition.1 = c.toPartitionSize := by
  rfl

/-- The parts of `c.toSigmaPartition.2` are `(c.toPartitionRowLens : Multiset ℕ)`. -/
theorem toSigmaPartition_snd_parts {k : ℕ} (c : Composition k) :
    c.toSigmaPartition.2.parts = (c.toPartitionRowLens : Multiset ℕ) := by
  rfl

/-- The partition `c.toPartition` has perimeter `k`. -/
@[simp]
theorem perimeter_toPartition {k : ℕ} (c : Composition k) : c.toPartition.perimeter = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.Partition.perimeter_eq_zero_iff, toPartitionSize_zero]
  · have hlargest : c.toPartition.largestPart =
        c.toPartitionRowLens[0]'(c.length_toPartitionRowLens.symm ▸ c.length_pos_of_pos hk) := by
      rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.rowLen_ofPartition,
        toPartition_parts_sort, List.getD_eq_getElem]
    rw [Nat.Partition.perimeter_eq_largestPart_add_card_sub_one, hlargest, card_toPartition_parts]
    exact c.getElem_toPartitionRowLens_zero_add_length_sub_one hk

/-- The sigma partition `c.toSigmaPartition` has perimeter `k`. -/
@[simp]
theorem perimeter_toSigmaPartition {k : ℕ} (c : Composition k) :
    c.toSigmaPartition.2.perimeter = k := by
  change c.toPartition.perimeter = k
  exact c.perimeter_toPartition

/-- Sorting the parts of `c.toSigmaPartition.2` recovers `c.toPartitionRowLens`. -/
theorem toSigmaPartition_parts_sort {k : ℕ} (c : Composition k) :
    c.toSigmaPartition.2.parts.sort (· ≥ ·) = c.toPartitionRowLens := by
  change c.toPartition.parts.sort (· ≥ ·) = c.toPartitionRowLens
  exact c.toPartition_parts_sort

/-- The number of parts of `c.toSigmaPartition.2` equals `c.length`. -/
theorem card_toSigmaPartition_parts {k : ℕ} (c : Composition k) :
    c.toSigmaPartition.2.parts.card = c.length := by
  change c.toPartition.parts.card = c.length
  exact c.card_toPartition_parts

end Composition

/-! ### Inverse Map and the Partition Perimeter Bijection -/

namespace Nat.Partition

/-- Two dependent pairs `Σ m : ℕ, Nat.Partition m` are equal if and only if their underlying
multisets of parts coincide. -/
theorem sigma_eq_iff_parts_eq {x y : Σ m : ℕ, Nat.Partition m} :
    x = y ↔ x.2.parts = y.2.parts := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  rcases x with ⟨m₁, p₁⟩
  rcases y with ⟨m₂, p₂⟩
  have hm : m₁ = m₂ := by
    rw [← p₁.parts_sum, ← p₂.parts_sum, h]
  subst hm
  congr 1
  exact Nat.Partition.ext h

/-- The inverse composition `p.toComposition : Composition p.perimeter` obtained from the
decreasingly sorted parts `w := p.parts.sort (· ≥ ·)` by sending `[] ↦ []`, `[a] ↦ [a]`, and
`a :: b :: t ↦ (a - b + 1) :: aux (b :: t)`. -/
def toComposition {m : ℕ} (p : m.Partition) : Composition p.perimeter where
  blocks := blocksOfRowLens (p.parts.sort (· ≥ ·))
  blocks_pos hi :=
    blocksOfRowLens_pos _ (fun x hx ↦ p.parts_pos ((Multiset.mem_sort _).mp hx)) _ hi
  blocks_sum := by
    set w := p.parts.sort (· ≥ ·)
    have hw : w = p.parts.sort (· ≥ ·) := rfl
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [w, blocksOfRowLens]
    · have hne : w ≠ [] := by
        intro h
        have hcard : p.parts.card = 0 := by
          rw [← Multiset.length_sort (s := p.parts) (r := (· ≥ ·)), ← hw, h, List.length_nil]
        have hpos : 0 < p.parts.card :=
          Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, p.largestPart_mem_parts hm⟩
        omega
      have hs : w.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
      rw [blocksOfRowLens_sum_ne_nil w hs hne]
      have hw0 : w[0]'(List.length_pos_of_ne_nil hne) = p.largestPart := by
        have hlen : 0 < (p.parts.sort (· ≥ ·)).length := by
          rw [← hw]
          exact List.length_pos_of_ne_nil hne
        rw [p.largestPart_eq_rowLen_zero, YoungDiagram.rowLen_ofPartition,
          List.getD_eq_getElem _ _ hlen]
      rw [hw0, hw, Multiset.length_sort, ← p.perimeter_eq_largestPart_add_card_sub_one]

/-- Explicit characterization of the block list of `p.toComposition` in terms of
`w := p.parts.sort (· ≥ ·)`. -/
theorem toComposition_blocks {m : ℕ} (p : m.Partition) :
    p.toComposition.blocks =
      (p.parts.sort (· ≥ ·)).zipWith (fun a b ↦ a - b + 1) (p.parts.sort (· ≥ ·)).tail ++
        (p.parts.sort (· ≥ ·)).getLast?.toList := by
  exact blocksOfRowLens_eq_zipWith (p.parts.sort (· ≥ ·))

private theorem toComposition_blocks_eq_aux {m : ℕ} (p : m.Partition) :
    p.toComposition.blocks = blocksOfRowLens (p.parts.sort (· ≥ ·)) := by
  rfl

/-- The length of `p.toComposition` equals the number of parts of `p`. -/
@[simp]
theorem toComposition_length {m : ℕ} (p : m.Partition) :
    p.toComposition.length = p.parts.card := by
  change p.toComposition.blocks.length = p.parts.card
  rw [toComposition_blocks_eq_aux, blocksOfRowLens_length, Multiset.length_sort]

/-- For `i + 1 < p.parts.card`, the `i`-th block of `p.toComposition` equals
`w[i] - w[i + 1] + 1`, where `w := p.parts.sort (· ≥ ·)`. -/
theorem toComposition_blocks_getElem {m : ℕ} (p : m.Partition) {i : ℕ}
    (hi : i + 1 < p.parts.card) :
    p.toComposition.blocks[i]'(by
        rw [Composition.blocks_length, p.toComposition_length]
        exact Nat.lt_of_succ_lt hi) =
      (p.parts.sort (· ≥ ·))[i]'(by rw [Multiset.length_sort]; exact Nat.lt_of_succ_lt hi) -
        (p.parts.sort (· ≥ ·))[i + 1]'(by rw [Multiset.length_sort]; exact hi) + 1 := by
  have haux : ∀ (w : List ℕ) (i : ℕ) (hi : i + 1 < w.length),
      (blocksOfRowLens w)[i]'(blocksOfRowLens_length w ▸ Nat.lt_of_succ_lt hi) =
        w[i]'(Nat.lt_of_succ_lt hi) - w[i + 1]'hi + 1 := by
    intro w
    induction w with
    | nil => intro i hi; simp at hi
    | cons a t ih =>
      intro i hi
      cases t with
      | nil => simp at hi
      | cons b t' =>
        cases i with
        | zero => simp [blocksOfRowLens]
        | succ i' =>
          have hi' : i' + 1 < (b :: t').length := by simpa using hi
          simpa [blocksOfRowLens] using ih i' hi'
  exact haux (p.parts.sort (· ≥ ·)) i (by simpa [Multiset.length_sort] using hi)

/-- For `0 < m`, the last block of `p.toComposition` equals the smallest sorted part of `p`. -/
theorem toComposition_blocks_last {m : ℕ} (hm : 0 < m) (p : m.Partition) :
    p.toComposition.blocks[p.parts.card - 1]'(by
        rw [Composition.blocks_length, p.toComposition_length]
        exact Nat.sub_lt
          (Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, p.largestPart_mem_parts hm⟩)
          Nat.one_pos) =
      (p.parts.sort (· ≥ ·))[p.parts.card - 1]'(by
        rw [Multiset.length_sort]
        exact Nat.sub_lt
          (Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, p.largestPart_mem_parts hm⟩)
          Nat.one_pos) := by
  have haux : ∀ (w : List ℕ) (hne : w ≠ []),
      (blocksOfRowLens w)[w.length - 1]'(by
          rw [blocksOfRowLens_length]
          exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
        w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
    intro w
    induction w with
    | nil => intro hne; exact absurd rfl hne
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' =>
        simpa [blocksOfRowLens] using ih (List.cons_ne_nil b t')
  have hne : p.parts.sort (· ≥ ·) ≠ [] := by
    intro h
    have hcard : p.parts.card = 0 := by
      rw [← Multiset.length_sort (s := p.parts) (r := (· ≥ ·)), h, List.length_nil]
    have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, p.largestPart_mem_parts hm⟩
    omega
  simpa [toComposition_blocks_eq_aux, Multiset.length_sort] using haux (p.parts.sort (· ≥ ·)) hne

/-- Congruence of `toComposition.blocks` across equal dependent pairs of partitions. -/
theorem toComposition_blocks_congr {m₁ m₂ : ℕ} {p₁ : m₁.Partition}
    {p₂ : m₂.Partition} (h : (⟨m₁, p₁⟩ : Σ m : ℕ, Nat.Partition m) = ⟨m₂, p₂⟩) :
    p₁.toComposition.blocks = p₂.toComposition.blocks := by
  cases h
  rfl

/-- Round-trip identity from partitions to compositions and back. -/
@[simp]
theorem toSigmaPartition_toComposition {m : ℕ} (p : m.Partition) :
    p.toComposition.toSigmaPartition = ⟨m, p⟩ := by
  rw [sigma_eq_iff_parts_eq, Composition.toSigmaPartition_snd_parts,
    Composition.toPartitionRowLens_eq_aux, toComposition_blocks_eq_aux,
    rowLensAux_blocksOfRowLens _ ((Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE),
    Multiset.sort_eq]

end Nat.Partition

namespace Composition

private theorem cast_toSigmaPartition {m k : ℕ} (c : Composition m) (h : m = k) :
    (c.cast h).toSigmaPartition = c.toSigmaPartition := by
  subst h
  rfl

/-- Round-trip identity from compositions to sigma partitions and back. -/
@[simp]
theorem toComposition_toSigmaPartition {k : ℕ} (c : Composition k) :
    c.toSigmaPartition.2.toComposition.cast c.perimeter_toSigmaPartition = c := by
  ext1
  rw [Composition.cast_blocks, Nat.Partition.toComposition_blocks_eq_aux,
    c.toSigmaPartition_parts_sort, c.toPartitionRowLens_eq_aux]
  exact blocksOfRowLens_rowLensAux c.blocks (fun y hy ↦ c.blocks_pos hy)

/-- Round-trip identity from compositions to partitions and back. -/
@[simp]
theorem toComposition_toPartition {k : ℕ} (c : Composition k) :
    c.toPartition.toComposition.cast c.perimeter_toPartition = c :=
  c.toComposition_toSigmaPartition

/-- Canonical equivalence between compositions of `k` and integer partitions of perimeter `k`. -/
def perimeterEquiv (k : ℕ) :
    Composition k ≃ { p : Σ m : ℕ, Nat.Partition m // p.2.perimeter = k } where
  toFun c := ⟨c.toSigmaPartition, c.perimeter_toSigmaPartition⟩
  invFun p := p.val.2.toComposition.cast p.property
  left_inv c := c.toComposition_toSigmaPartition
  right_inv := by
    rintro ⟨⟨m, p⟩, hp⟩
    ext1
    dsimp only
    rw [cast_toSigmaPartition, Nat.Partition.toSigmaPartition_toComposition]

/-- Evaluation of `Composition.perimeterEquiv` on a composition `c`. -/
@[simp]
theorem perimeterEquiv_apply (k : ℕ) (c : Composition k) :
    perimeterEquiv k c = ⟨c.toSigmaPartition, c.perimeter_toSigmaPartition⟩ := by
  rfl

/-- Evaluation of `(Composition.perimeterEquiv k).symm` on a fixed-perimeter partition. -/
@[simp]
theorem perimeterEquiv_symm_apply (k : ℕ)
    (p : { p : Σ m : ℕ, Nat.Partition m // p.2.perimeter = k }) :
    (perimeterEquiv k).symm p = p.val.2.toComposition.cast p.property := by
  rfl

end Composition
