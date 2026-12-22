module

public import PaperLib.Combinatorics.HeffterArray.Necessary
public import PaperLib.Combinatorics.HeffterArray.ShiftExtension

import PaperLib.Combinatorics.HeffterArray.EvenBlock
import PaperLib.Combinatorics.HeffterArray.FiveDiagonal
import PaperLib.Combinatorics.HeffterArray.ThreeDiagonal

import Mathlib.Tactic.Ring

/-!
# Diagonal Existence Characterization for Integer Relative Heffter Arrays `H_k(n; k)`

Unconditional formalization of the Costa–Morini–Pasotti–Pellegrini (2020) characterization of
diagonal integer relative Heffter arrays `H_k(n; k)` for `3 ≤ k ≤ n`:
- Case-by-case shifted overlay constructions realizing `IsIntRelativeHeffterArrayInt n k k`:
  - `k % 4 = 0` (`4 ≤ k ≤ n`) via shifted `sh1Array`;
  - `k % 4 = 2` with `Even n` (`6 ≤ k ≤ n`) via `heffter6Even` and shifted `sh1BlockArray`;
  - `k % 4 = 3` with `n % 4 = 0 ∨ n % 4 = 3` (`3 ≤ k ≤ n`) via `heffter3Mod0`/`heffter3Mod3` and
    shifted `sh2Array`;
  - `k % 4 = 1` with `n % 4 = 3` (`5 ≤ k ≤ n`) via `heffter5Mod3` and non-wrapping shifted
    `sh2Array` layers;
  - `k % 4 = 1` with `4 ∣ n` (`9 ≤ k ≤ n`) via `heffter3Mod0`, shifted `sh3BlockArray`, and
    shifted `sh2BlockArray`.
- Full necessary-and-sufficient characterization `exists_intRelativeHeffterArray_diag_iff_ne_five`
  for `3 ≤ k ≤ n` with `k ≠ 5`, together with
  `exists_intRelativeHeffterArray_five_of_mod_four_eq_three` for `k = 5, n % 4 = 3`, concrete
  positive witness (`n = k = 4`), and sharpness counterexamples (`n = 7, k = 6` and `n = 6, k = 5`).

## Main declarations

- `HeffterArray.exists_intRelativeHeffterArrayInt_mod_four_zero`,
  `HeffterArray.exists_intRelativeHeffterArrayInt_mod_four_two`,
  `HeffterArray.exists_intRelativeHeffterArrayInt_mod_four_three`,
  `HeffterArray.exists_intRelativeHeffterArrayInt_mod_four_one_mod_three`,
  `HeffterArray.exists_intRelativeHeffterArrayInt_mod_four_one_mod_zero`.
- `HeffterArray.exists_intRelativeHeffterArray_diag_of_ne_five`,
  `HeffterArray.exists_intRelativeHeffterArray_diag_iff_ne_five`,
  `HeffterArray.exists_intRelativeHeffterArray_five_of_mod_four_eq_three`.
- `HeffterArray.exists_intRelativeHeffterArray_four_four`,
  `HeffterArray.not_exists_intRelativeHeffterArray_seven_six`,
  `HeffterArray.not_exists_intRelativeHeffterArray_six_five`.

## References

* Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
  $\mathrm{H}_k(n;k)$*, arXiv:2609.24399 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace HeffterArray

open scoped Finset

/-! ### Shared shifted-layer chain and diagonal helpers -/

section Helpers

private lemma exists_overlayChain_of_shifted {n k₀ q : ℕ} (hk : 0 < k₀ + 4 * q)
    (base : List (Fin n → Fin n → Option ℤ))
    (x : ℕ → ℕ) (blk : ℕ → Fin n → Fin n → Option ℤ)
    (hbasePair : base.Pairwise DisjointCells)
    (hstepBase : ∀ j < q, ∀ B ∈ base, DisjointCells (blk j) B)
    (hstepPair : ∀ j < q, ∀ i < j, DisjointCells (blk j) (blk i))
    (hbaseRowC : ∀ i : Fin n, (base.map fun B ↦ rowCount B i).sum = k₀)
    (hbaseColC : ∀ c : Fin n, (base.map fun B ↦ colCount B c).sum = k₀)
    (hbal : ∀ j < q, IsBalancedShiftable 2 (blk j))
    (hrow0 : ∀ j < q, ∀ i : Fin n, rowSum (blk j) i = 0)
    (hcol0 : ∀ j < q, ∀ c : Fin n, colSum (blk j) c = 0)
    (hbaseNz : ∀ B ∈ base, ∀ i c z, B i c = some z → z ≠ 0)
    (hbaseRowS : ∀ B ∈ base, ∀ i : Fin n, rowSum B i = 0)
    (hbaseColS : ∀ B ∈ base, ∀ c : Fin n, colSum B c = 0)
    (hbaseSupp : supportFinset (overlayList base) = allowedSupport n k₀ k₀)
    (hstepSupp : ∀ j < q,
      allowedSupport n (k₀ + 4 * j) (k₀ + 4 * j) ∪
          (supportFinset (blk j)).image (· + x j) =
        allowedSupport n (k₀ + 4 * (j + 1)) (k₀ + 4 * (j + 1))) :
    ∃ B, IsIntRelativeHeffterArrayInt n (k₀ + 4 * q) (k₀ + 4 * q) B := by
  refine ⟨overlayList (overlayChain base (fun j ↦ shiftArray (x j) (blk j)) q), ?_⟩
  refine isIntRelativeHeffterArrayInt_overlayChain hk hbasePair
    (fun j hj B hB ↦ (disjointCells_shiftArray_left (x j) (blk j) B).mpr (hstepBase j hj B hB))
    (fun j hj i hij ↦ ((disjointCells_shiftArray_left (x j) (blk j) _).trans
      (disjointCells_shiftArray_right (x i) (blk j) (blk i))).mpr (hstepPair j hj i hij))
    hbaseRowC hbaseColC
    (fun j hj i ↦ by rw [rowCount_shiftArray, (hbal j hj).rowCount_eq i])
    (fun j hj c ↦ by rw [colCount_shiftArray, (hbal j hj).colCount_eq c])
    hbaseNz
    (fun j hj i c z hz ↦ (isBalancedShiftable_shiftArray (hbal j hj) (x j)).1 i c z hz)
    hbaseRowS hbaseColS
    (fun j hj i ↦ rowSum_shiftArray_eq_zero (hbal j hj) (x j) (hrow0 j hj i))
    (fun j hj c ↦ colSum_shiftArray_eq_zero (hbal j hj) (x j) (hcol0 j hj c))
    hbaseSupp
    (fun j hj ↦ by rw [supportFinset_shiftArray]; exact hstepSupp j hj)

private lemma exists_overlayChain_single_base {n k₀ q : ℕ} (hk : 0 < k₀ + 4 * q)
    (A : Fin n → Fin n → Option ℤ) (hA : IsIntRelativeHeffterArrayInt n k₀ k₀ A)
    (x : ℕ → ℕ) (blk : ℕ → Fin n → Fin n → Option ℤ)
    (hstepA : ∀ j < q, DisjointCells (blk j) A)
    (hstepPair : ∀ j < q, ∀ i < j, DisjointCells (blk j) (blk i))
    (hbal : ∀ j < q, IsBalancedShiftable 2 (blk j))
    (hrow0 : ∀ j < q, ∀ i : Fin n, rowSum (blk j) i = 0)
    (hcol0 : ∀ j < q, ∀ c : Fin n, colSum (blk j) c = 0)
    (hstepSupp : ∀ j < q,
      allowedSupport n (k₀ + 4 * j) (k₀ + 4 * j) ∪
          (supportFinset (blk j)).image (· + x j) =
        allowedSupport n (k₀ + 4 * (j + 1)) (k₀ + 4 * (j + 1))) :
    ∃ B, IsIntRelativeHeffterArrayInt n (k₀ + 4 * q) (k₀ + 4 * q) B := by
  have hbaseSupp : supportFinset (overlayList [A]) = allowedSupport n k₀ k₀ := by
    have hov : overlayList [A] = A := by
      ext r c; simp [overlayList_cons, overlayArray_apply]
    rw [hov, hA.2.2.2.2.2.1]
  refine exists_overlayChain_of_shifted hk [A] x blk (List.pairwise_singleton _ _)
    (fun j hj B hB ↦ by rcases List.mem_singleton.mp hB with rfl; exact hstepA j hj)
    hstepPair
    (fun i ↦ by simp [hA.2.2.1 i])
    (fun c ↦ by simp [hA.2.2.2.1 c])
    hbal hrow0 hcol0
    (fun B hB i c z hz ↦ by
      rcases List.mem_singleton.mp hB with rfl; exact hA.2.2.2.2.1 i c z hz)
    (fun B hB i ↦ by rcases List.mem_singleton.mp hB with rfl; exact hA.2.2.2.2.2.2.1 i)
    (fun B hB c ↦ by rcases List.mem_singleton.mp hB with rfl; exact hA.2.2.2.2.2.2.2 c)
    hbaseSupp hstepSupp

private lemma fin_val_one_lt {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m).val = 1 := by
  change 1 % m = 1; exact Nat.mod_eq_of_lt hm

private lemma fin_val_two_lt {m : ℕ} [NeZero m] (hm : 3 ≤ m) : (2 : Fin m).val = 2 := by
  change 2 % m = 2; exact Nat.mod_eq_of_lt hm

private lemma fin_val_three_lt {m : ℕ} [NeZero m] (hm : 4 ≤ m) : (3 : Fin m).val = 3 := by
  change 3 % m = 3; exact Nat.mod_eq_of_lt hm

private lemma heffter6Even_blockDiagIdx_mem {n : ℕ} (heven : Even n) (hn : 6 ≤ n) {r c : Fin n}
    (h : (heffter6Even n r c).isSome) :
    have : NeZero (n / 2) := ⟨by omega⟩
    blockDiagIdx n (by omega) r c ∈ ({0, 1, 2} : Finset (Fin (n / 2))) := by
  have : NeZero (n / 2) := ⟨by omega⟩
  have hmem := heffter6Even_mem_blockDiags heven hn h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rw [blockDiagIdx_eq_of_even (by omega) heven]
  rcases hmem with h0 | h1 | h2
  · left; exact Fin.ext (by rw [Fin.val_zero]; exact congrArg Fin.val h0)
  · right; left; exact Fin.ext (by rw [fin_val_one_lt (by omega)]; exact congrArg Fin.val h1)
  · right; right; exact Fin.ext (by rw [fin_val_two_lt (by omega)]; exact congrArg Fin.val h2)

private lemma fin_neg_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (-1 : Fin m).val = m - 1 := by
  rw [Fin.val_neg]
  have h1 : (1 : Fin m).val = 1 := fin_val_one_lt hm
  split_ifs with h
  · rw [h, Fin.val_zero] at h1; omega
  · rw [h1]

private lemma fin_mk_add_one_val {n a : ℕ} [NeZero n] (ha : a < n) (hsum : a + 1 < n) :
    ((⟨a, ha⟩ + (1 : Fin n) : Fin n)).val = a + 1 := by
  rw [Fin.val_add, fin_val_one_lt (by omega)]; exact Nat.mod_eq_of_lt hsum

private lemma fin_mk_ne_of_val_ne {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun h ↦ hne (congrArg Fin.val h)

private lemma disjointCells_of_fin_pred {n : ℕ} {A B : Fin n → Fin n → Option ℤ}
    (P Q : Fin n → Prop) (hA : ∀ r c : Fin n, (A r c).isSome → P (c - r))
    (hB : ∀ r c : Fin n, (B r c).isSome → Q (c - r)) (hdisj : ∀ d, P d → Q d → False) :
    DisjointCells A B := by
  refine disjointCells_iff.mpr fun r c ↦ ?_
  by_contra hnot; push Not at hnot
  exact hdisj (c - r)
    (hA r c (Option.isSome_iff_ne_none.mpr hnot.1))
    (hB r c (Option.isSome_iff_ne_none.mpr hnot.2))

private lemma disjointCells_of_block_pred {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin n → Fin n → Option ℤ} (P Q : Fin (n / 2) → Prop)
    (hA : ∀ r c : Fin n, (A r c).isSome → P (blockDiagIdx n hn r c))
    (hB : ∀ r c : Fin n, (B r c).isSome → Q (blockDiagIdx n hn r c))
    (hdisj : ∀ d, P d → Q d → False) : DisjointCells A B := by
  refine disjointCells_iff.mpr fun r c ↦ ?_
  by_contra hnot; push Not at hnot
  exact hdisj (blockDiagIdx n hn r c)
    (hA r c (Option.isSome_iff_ne_none.mpr hnot.1))
    (hB r c (Option.isSome_iff_ne_none.mpr hnot.2))

end Helpers

/-! ### Constructions for each residue class `(k % 4, n % 4)` -/

section CaseConstructions

/-- Integer relative Heffter array `H_k(n; k)` when `k % 4 = 0` and `4 ≤ k ≤ n`. -/
theorem exists_intRelativeHeffterArrayInt_mod_four_zero {n k : ℕ} (hk4 : k % 4 = 0)
    (hk : 4 ≤ k) (hkn : k ≤ n) :
    ∃ B, IsIntRelativeHeffterArrayInt n k k B := by
  let q := k / 4
  have hq : k = 0 + 4 * q := by omega
  have hn4 : 4 ≤ n := by omega
  have hv : NeZero n := ⟨by omega⟩
  rw [hq]
  let blk : ℕ → Fin n → Fin n → Option ℤ := fun j ↦
    if hj : j < q then sh1Array n ⟨4 * j, by omega⟩ else fun _ _ ↦ none
  have hdiags : ∀ j (hj : j < q) (r c : Fin n),
      (blk j r c).isSome → 4 * j ≤ (c - r).val ∧ (c - r).val ≤ 4 * j + 3 := by
    intro j hj r c hrc
    simp only [blk, hj, ↓reduceDIte] at hrc
    have hmem := sh1Array_mem_diags ⟨4 * j, by omega⟩ hrc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1' | h2' | h3'
    · rw [h0]; dsimp only; omega
    · rw [h1', Fin.val_add, fin_val_one_lt (by omega)]; dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [h2', Fin.val_add, fin_val_two_lt (by omega)]; dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [h3', Fin.val_add, fin_val_three_lt hn4]; dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine exists_overlayChain_of_shifted (by omega) [] (fun j ↦ j * (4 * n + 2)) blk
    List.Pairwise.nil (fun _ _ _ hB ↦ by simp at hB)
    (fun j hj i hij ↦ disjointCells_of_fin_pred
      (fun d ↦ 4 * j ≤ d.val ∧ d.val ≤ 4 * j + 3)
      (fun d ↦ 4 * i ≤ d.val ∧ d.val ≤ 4 * i + 3)
      (hdiags j hj) (hdiags i (lt_trans hij hj)) fun _ _ _ ↦ by omega)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun j hj ↦ by simpa [blk, hj] using isBalancedShiftable_sh1Array hn4 ⟨4 * j, by omega⟩)
    (fun j hj r ↦ by simpa [blk, hj] using rowSum_sh1Array hn4 ⟨4 * j, by omega⟩ r)
    (fun j hj c ↦ by simpa [blk, hj] using colSum_sh1Array hn4 ⟨4 * j, by omega⟩ c)
    (fun _ hB ↦ by simp at hB) (fun _ hB ↦ by simp at hB) (fun _ hB ↦ by simp at hB)
    (by simp) (fun j hj ↦ ?_)
  have hblk : blk j = sh1Array n ⟨4 * j, by omega⟩ := by simp [blk, hj]
  rw [hblk, supportFinset_sh1Array hn4 ⟨4 * j, by omega⟩,
    show j * (4 * n + 2) = (2 * j) * (2 * n + 1) by ring,
    show 0 + 4 * j = 2 * (2 * j) by ring, show 0 + 4 * (j + 1) = 2 * (2 * j) + 4 by ring]
  exact allowedSupport_diag_even_add_four n (2 * j)

/-- Integer relative Heffter array `H_k(n; k)` when `k % 4 = 2`, `Even n`, and `6 ≤ k ≤ n`. -/
theorem exists_intRelativeHeffterArrayInt_mod_four_two {n k : ℕ} (hk4 : k % 4 = 2)
    (hk : 6 ≤ k) (hkn : k ≤ n) (heven : Even n) :
    ∃ B, IsIntRelativeHeffterArrayInt n k k B := by
  let q := (k - 6) / 4
  have hq : k = 6 + 4 * q := by omega
  have hn6 : 6 ≤ n := by omega
  have hhm : 3 + 2 * q ≤ n / 2 := by rcases heven with ⟨m, rfl⟩; omega
  have hvm : NeZero (n / 2) := ⟨by omega⟩
  rw [hq]
  let blk : ℕ → Fin n → Fin n → Option ℤ := fun j ↦
    if hj : j < q then
      sh1BlockArray n ⟨3 + 2 * j, by omega⟩ ⟨4 + 2 * j, by omega⟩
    else fun _ _ ↦ none
  have hdiags : ∀ j (hj : j < q) (r c : Fin n),
      (blk j r c).isSome →
        (blockDiagIdx n (by omega) r c).val = 3 + 2 * j ∨
          (blockDiagIdx n (by omega) r c).val = 4 + 2 * j := by
    intro j hj r c hrc
    simp only [blk, hj, ↓reduceDIte] at hrc
    have hmem := sh1BlockArray_mem_blockDiags (by omega)
      ⟨3 + 2 * j, by omega⟩ ⟨4 + 2 * j, by omega⟩ hrc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · left; rw [h0]
    · right; rw [h1]
  have hbaseDiags : ∀ r c : Fin n, (heffter6Even n r c).isSome →
      (blockDiagIdx n (by omega) r c).val ≤ 2 := by
    intro r c hrc
    have h2 := heffter6Even_blockDiagIdx_mem heven hn6 hrc
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h0 | h1 | h2'
    · rw [h0, Fin.val_zero]; omega
    · rw [h1, fin_val_one_lt (by omega)]; omega
    · rw [h2', fin_val_two_lt (by omega)]
  refine exists_overlayChain_single_base (by omega) (heffter6Even n)
    (isIntRelativeHeffterArrayInt_heffter6Even heven hn6)
    (fun j ↦ (6 * n + 3) + j * (4 * n + 2)) blk
    (fun j hj ↦ disjointCells_of_block_pred (by omega)
      (fun d ↦ d.val = 3 + 2 * j ∨ d.val = 4 + 2 * j) (fun d ↦ d.val ≤ 2)
      (hdiags j hj) hbaseDiags fun _ _ _ ↦ by omega)
    (fun j hj i hij ↦ disjointCells_of_block_pred (by omega)
      (fun d ↦ d.val = 3 + 2 * j ∨ d.val = 4 + 2 * j)
      (fun d ↦ d.val = 3 + 2 * i ∨ d.val = 4 + 2 * i)
      (hdiags j hj) (hdiags i (lt_trans hij hj)) fun _ _ _ ↦ by omega)
    (fun j hj ↦ ?_) (fun j hj r ↦ ?_) (fun j hj c ↦ ?_) (fun j hj ↦ ?_)
  · have hne : (⟨3 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨4 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    simpa [blk, hj] using isBalancedShiftable_sh1BlockArray heven (by omega) hne
  · have hne : (⟨3 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨4 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    simpa [blk, hj] using rowSum_sh1BlockArray heven (by omega) hne r
  · have hne : (⟨3 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨4 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    simpa [blk, hj] using colSum_sh1BlockArray heven (by omega) hne c
  · have hne : (⟨3 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨4 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    have hblk : blk j = sh1BlockArray n ⟨3 + 2 * j, by omega⟩ ⟨4 + 2 * j, by omega⟩ := by
      simp [blk, hj]
    rw [hblk, supportFinset_sh1BlockArray heven (by omega) hne,
      show (6 * n + 3) + j * (4 * n + 2) = (3 + 2 * j) * (2 * n + 1) by ring,
      show 6 + 4 * j = 2 * (3 + 2 * j) by ring,
      show 6 + 4 * (j + 1) = 2 * (3 + 2 * j) + 4 by ring]
    exact allowedSupport_diag_even_add_four n (3 + 2 * j)

/-- Integer relative Heffter array `H_k(n; k)` when `k % 4 = 3`, `3 ≤ k ≤ n`, and
`n % 4 = 0 ∨ n % 4 = 3`. -/
theorem exists_intRelativeHeffterArrayInt_mod_four_three {n k : ℕ} (hk4 : k % 4 = 3)
    (hk : 3 ≤ k) (hkn : k ≤ n) (hn4 : n % 4 = 0 ∨ n % 4 = 3) :
    ∃ B, IsIntRelativeHeffterArrayInt n k k B := by
  let q := (k - 3) / 4
  have hq : k = 3 + 4 * q := by omega
  have hqn : 3 + 4 * q ≤ n := hq ▸ hkn
  have hkn3 : 3 ≤ n := le_trans hk hkn
  have hv : NeZero n := ⟨by omega⟩
  let base3 := if n % 4 = 0 then heffter3Mod0 n else heffter3Mod3 n
  have hbase : IsIntRelativeHeffterArrayInt n 3 3 base3 := by
    rcases hn4 with h0 | h3
    · simpa [base3, h0] using isIntRelativeHeffterArrayInt_heffter3Mod0 (by omega) (by omega)
    · simpa [base3, h3] using isIntRelativeHeffterArrayInt_heffter3Mod3 h3 (by omega)
  have hbaseDiags : ∀ r c : Fin n, (base3 r c).isSome →
      (c - r).val = 0 ∨ (c - r).val = 1 ∨ (c - r).val = n - 1 := by
    intro r c hrc
    have hmem : c - r ∈ ({0, 1, -1} : Finset (Fin n)) := by
      rcases hn4 with h0 | h3
      · simp only [base3, h0, ↓reduceIte] at hrc; exact heffter3Mod0_mem_diags hrc
      · simp only [base3, h3, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte] at hrc
        exact heffter3Mod3_mem_diags hrc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | hm1
    · left; rw [h0, Fin.val_zero]
    · right; left; rw [h1, fin_val_one_lt (by omega)]
    · right; right; rw [hm1, fin_neg_one_val (by omega)]
  rw [hq]
  let blk : ℕ → Fin n → Fin n → Option ℤ := fun j ↦
    if hj : j < q then sh2Array n ⟨2 + 4 * j, by omega⟩ ⟨4 + 4 * j, by omega⟩
    else fun _ _ ↦ none
  have hdiags : ∀ j (hj : j < q) (r c : Fin n),
      (blk j r c).isSome → 2 + 4 * j ≤ (c - r).val ∧ (c - r).val ≤ 5 + 4 * j := by
    intro j hj r c hrc
    simp only [blk, hj, ↓reduceDIte] at hrc
    have hmem := sh2Array_mem_diags ⟨2 + 4 * j, by omega⟩ ⟨4 + 4 * j, by omega⟩ hrc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ha | ha1 | hc | hc1
    · rw [ha]; dsimp only; omega
    · rw [ha1, fin_mk_add_one_val (by omega) (by omega)]; omega
    · rw [hc]; dsimp only; omega
    · rw [hc1, fin_mk_add_one_val (by omega) (by omega)]; omega
  have hdistinct : ∀ j (hj : j < q),
      let a : Fin n := ⟨2 + 4 * j, by omega⟩
      let c : Fin n := ⟨4 + 4 * j, by omega⟩
      a ≠ c ∧ a ≠ c + 1 ∧ a + 1 ≠ c ∧ a + 1 ≠ c + 1 := by
    intro j hj a c
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv' := congrArg Fin.val h
    · dsimp [a, c] at hv'; omega
    · rw [fin_mk_add_one_val (by omega) (by omega)] at hv'; dsimp [a] at hv'; omega
    · rw [fin_mk_add_one_val (by omega) (by omega)] at hv'; dsimp [c] at hv'; omega
    · rw [fin_mk_add_one_val (by omega) (by omega),
        fin_mk_add_one_val (by omega) (by omega)] at hv'; omega
  refine exists_overlayChain_single_base (by omega) base3 hbase
    (fun j ↦ (3 * n + 1) + j * (4 * n + 2)) blk
    (fun j hj ↦ disjointCells_of_fin_pred
      (fun d ↦ 2 + 4 * j ≤ d.val ∧ d.val ≤ 5 + 4 * j)
      (fun d ↦ d.val = 0 ∨ d.val = 1 ∨ d.val = n - 1)
      (hdiags j hj) hbaseDiags fun _ _ _ ↦ by omega)
    (fun j hj i hij ↦ disjointCells_of_fin_pred
      (fun d ↦ 2 + 4 * j ≤ d.val ∧ d.val ≤ 5 + 4 * j)
      (fun d ↦ 2 + 4 * i ≤ d.val ∧ d.val ≤ 5 + 4 * i)
      (hdiags j hj) (hdiags i (lt_trans hij hj)) fun _ _ _ ↦ by omega)
    (fun j hj ↦ ?_) (fun j hj r ↦ ?_) (fun j hj c ↦ ?_) (fun j hj ↦ ?_)
  · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
    simpa [blk, hj] using isBalancedShiftable_sh2Array (by omega) h0 h1 h2 h3
  · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
    simpa [blk, hj] using rowSum_sh2Array (by omega) h0 h1 h2 h3 r
  · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
    simpa [blk, hj] using colSum_sh2Array (by omega) h0 h1 h2 h3 c
  · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
    have hblk : blk j = sh2Array n ⟨2 + 4 * j, by omega⟩ ⟨4 + 4 * j, by omega⟩ := by
      simp [blk, hj]
    rw [hblk, supportFinset_sh2Array (by omega) h0 h1 h2 h3,
      show (3 * n + 1) + j * (4 * n + 2) = (2 * j + 1) * (2 * n + 1) + n by ring,
      show 3 + 4 * j = 2 * (2 * j + 1) + 1 by ring,
      show 3 + 4 * (j + 1) = 2 * (2 * j + 1) + 5 by ring]
    exact allowedSupport_diag_odd_add_four n (2 * j + 1)

private def mod3PairStart (m t : ℕ) : ℕ :=
  if t < m + 1 then m + 1 + 2 * t
  else if t < m + 1 + (m - 2) / 2 then 2 + 2 * (t - (m + 1))
  else 3 * m + 4 + 2 * (t - (m + 1 + (m - 2) / 2))

private lemma mod3PairStart_bounds {m t : ℕ} (hm : 2 ≤ m) (ht : t < 2 * m - 2) :
    let s := mod3PairStart m t
    2 ≤ s ∧ s + 1 ≤ 4 * m + 1 ∧
      s ≠ m ∧ s + 1 ≠ m ∧ s ≠ 3 * m + 3 ∧ s + 1 ≠ 3 * m + 3 := by
  dsimp only [mod3PairStart]
  split_ifs with h1 h2 <;> omega

private lemma mod3PairStart_disjoint {m t₁ t₂ : ℕ} (hm : 2 ≤ m)
    (_ht₁ : t₁ < 2 * m - 2) (_ht₂ : t₂ < 2 * m - 2) (hne : t₁ ≠ t₂) :
    let s₁ := mod3PairStart m t₁
    let s₂ := mod3PairStart m t₂
    s₁ ≠ s₂ ∧ s₁ ≠ s₂ + 1 ∧ s₁ + 1 ≠ s₂ ∧ s₁ + 1 ≠ s₂ + 1 := by
  dsimp only [mod3PairStart]
  split_ifs with a1 a2 b1 b2 <;> omega

/-- Integer relative Heffter array `H_k(n; k)` when `k % 4 = 1`, `n % 4 = 3`, and `5 ≤ k ≤ n`. -/
theorem exists_intRelativeHeffterArrayInt_mod_four_one_mod_three {n k : ℕ} (hk4 : k % 4 = 1)
    (hk : 5 ≤ k) (hkn : k ≤ n) (hn4 : n % 4 = 3) :
    ∃ B, IsIntRelativeHeffterArrayInt n k k B := by
  rcases eq_or_ne k 5 with rfl | hne5
  · exact ⟨heffter5Mod3 n, isIntRelativeHeffterArrayInt_heffter5Mod3 hn4 (by omega)⟩
  · let q := (k - 5) / 4
    have hqpos : 1 ≤ q := by omega
    have hq : k = 5 + 4 * q := by omega
    have hn11 : 11 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨(n - 3) / 4, by omega⟩
    have hm : 2 ≤ m := by omega
    have hqm : 2 * q ≤ 2 * m - 2 := by omega
    have hv : NeZero (4 * m + 3) := ⟨by omega⟩
    have hmod : (4 * m + 3) % 4 = 3 := by omega
    have hdivm : (4 * m + 3 - 3) / 4 = m := by omega
    rw [hq]
    let blk : ℕ → Fin (4 * m + 3) → Fin (4 * m + 3) → Option ℤ := fun j ↦
      if hj : j < q then
        let s₁ := mod3PairStart m (2 * j)
        let s₂ := mod3PairStart m (2 * j + 1)
        have hs₁ := mod3PairStart_bounds hm (by omega : 2 * j < 2 * m - 2)
        have hs₂ := mod3PairStart_bounds hm (by omega : 2 * j + 1 < 2 * m - 2)
        sh2Array (4 * m + 3) ⟨s₁, by omega⟩ ⟨s₂, by omega⟩
      else fun _ _ ↦ none
    have hpairVals : ∀ j (hj : j < q) (r c : Fin (4 * m + 3)), (blk j r c).isSome →
        ∃ t : ℕ, t ∈ Finset.Icc (2 * j) (2 * j + 1) ∧
          ((c - r).val = mod3PairStart m t ∨ (c - r).val = mod3PairStart m t + 1) := by
      intro j hj r c hrc
      simp only [blk, hj, ↓reduceDIte] at hrc
      have hmem := sh2Array_mem_diags _ _ hrc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hs₁ := mod3PairStart_bounds hm (by omega : 2 * j < 2 * m - 2)
      have hs₂ := mod3PairStart_bounds hm (by omega : 2 * j + 1 < 2 * m - 2)
      rcases hmem with ha | ha1 | hc | hc1
      · exact ⟨2 * j, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl (by rw [ha])⟩
      · exact ⟨2 * j, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          Or.inr (ha1 ▸ fin_mk_add_one_val (by omega) (by omega))⟩
      · exact ⟨2 * j + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Or.inl (by rw [hc])⟩
      · exact ⟨2 * j + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
          Or.inr (hc1 ▸ fin_mk_add_one_val (by omega) (by omega))⟩
    have hdistinct : ∀ j (hj : j < q),
        let hs₁ := mod3PairStart_bounds hm (by omega : 2 * j < 2 * m - 2)
        let hs₂ := mod3PairStart_bounds hm (by omega : 2 * j + 1 < 2 * m - 2)
        let a : Fin (4 * m + 3) := ⟨mod3PairStart m (2 * j), by omega⟩
        let c : Fin (4 * m + 3) := ⟨mod3PairStart m (2 * j + 1), by omega⟩
        a ≠ c ∧ a ≠ c + 1 ∧ a + 1 ≠ c ∧ a + 1 ≠ c + 1 := by
      intro j hj _ _ a c
      have hs₁ := mod3PairStart_bounds hm (by omega : 2 * j < 2 * m - 2)
      have hs₂ := mod3PairStart_bounds hm (by omega : 2 * j + 1 < 2 * m - 2)
      obtain ⟨d0, d1, d2, d3⟩ := mod3PairStart_disjoint hm
        (by omega : 2 * j < 2 * m - 2) (by omega : 2 * j + 1 < 2 * m - 2) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv' := congrArg Fin.val h
      · exact d0 hv'
      · rw [fin_mk_add_one_val (by omega) (by omega)] at hv'; exact d1 hv'
      · rw [fin_mk_add_one_val (by omega) (by omega)] at hv'; exact d2 hv'
      · rw [fin_mk_add_one_val (by omega) (by omega),
          fin_mk_add_one_val (by omega) (by omega)] at hv'; exact d3 hv'
    refine exists_overlayChain_single_base (by omega) (heffter5Mod3 (4 * m + 3))
      (isIntRelativeHeffterArrayInt_heffter5Mod3 hmod (by omega))
      (fun j ↦ (5 * (4 * m + 3) + 2) + j * (4 * (4 * m + 3) + 2)) blk
      (fun j hj ↦ disjointCells_of_fin_pred
        (fun d ↦ ∃ t ∈ Finset.Icc (2 * j) (2 * j + 1),
          d.val = mod3PairStart m t ∨ d.val = mod3PairStart m t + 1)
        (fun d ↦ d.val = 0 ∨ d.val = 1 ∨ d.val = m ∨ d.val = 4 * m + 2 ∨ d.val = 3 * m + 3)
        (hpairVals j hj)
        (fun r c hrc ↦ by
          have hdiag := heffter5Mod3_mem_diags hn11 hmod hrc
          have h1 : (1 : Fin (4 * m + 3)).val = 1 := fin_val_one_lt (by omega)
          have hm1 : (-1 : Fin (4 * m + 3)).val = 4 * m + 2 := fin_neg_one_val (by omega)
          have hdm0 : (⟨(4 * m + 3 - 3) / 4, by omega⟩ : Fin (4 * m + 3)) ≠ 0 :=
            Fin.ne_of_val_ne (by dsimp only; rw [Fin.val_zero]; omega)
          have hmdm : (-⟨(4 * m + 3 - 3) / 4, by omega⟩ : Fin (4 * m + 3)).val = 3 * m + 3 := by
            rw [Fin.val_neg]; split_ifs with h
            · exact (hdm0 h).elim
            · dsimp only; omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hdiag
          rcases hdiag with h0 | h1' | hm' | hneg1 | hnegm
          · left; rw [h0, Fin.val_zero]
          · right; left; rw [h1', h1]
          · right; right; left; have hv' := congrArg Fin.val hm'; dsimp only at hv'; omega
          · right; right; right; left; rw [hneg1, hm1]
          · right; right; right; right; have hv' := congrArg Fin.val hnegm; omega)
        fun d ⟨t, ht, hv1⟩ h2 ↦ by
          simp only [Finset.mem_Icc] at ht
          have hsb := mod3PairStart_bounds hm (by omega : t < 2 * m - 2)
          omega)
      (fun j hj i hij ↦ disjointCells_of_fin_pred
        (fun d ↦ ∃ t ∈ Finset.Icc (2 * j) (2 * j + 1),
          d.val = mod3PairStart m t ∨ d.val = mod3PairStart m t + 1)
        (fun d ↦ ∃ t ∈ Finset.Icc (2 * i) (2 * i + 1),
          d.val = mod3PairStart m t ∨ d.val = mod3PairStart m t + 1)
        (hpairVals j hj) (hpairVals i (lt_trans hij hj))
        fun _ ⟨t₁, ht₁, hv1⟩ ⟨t₂, ht₂, hv2⟩ ↦ by
          simp only [Finset.mem_Icc] at ht₁ ht₂
          obtain ⟨d0, d1, d2, d3⟩ := mod3PairStart_disjoint hm
            (by omega : t₁ < 2 * m - 2) (by omega : t₂ < 2 * m - 2) (by omega)
          rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;>
            exact absurd (h1.symm.trans h2) (by assumption))
      (fun j hj ↦ ?_) (fun j hj r ↦ ?_) (fun j hj c ↦ ?_) (fun j hj ↦ ?_)
    · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
      simpa [blk, hj] using isBalancedShiftable_sh2Array (by omega) h0 h1 h2 h3
    · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
      simpa [blk, hj] using rowSum_sh2Array (by omega) h0 h1 h2 h3 r
    · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
      simpa [blk, hj] using colSum_sh2Array (by omega) h0 h1 h2 h3 c
    · rcases hdistinct j hj with ⟨h0, h1, h2, h3⟩
      have hs₁ := mod3PairStart_bounds hm (by omega : 2 * j < 2 * m - 2)
      have hs₂ := mod3PairStart_bounds hm (by omega : 2 * j + 1 < 2 * m - 2)
      have hblk : blk j = sh2Array (4 * m + 3)
          ⟨mod3PairStart m (2 * j), by omega⟩ ⟨mod3PairStart m (2 * j + 1), by omega⟩ := by
        simp [blk, hj]
      rw [hblk, supportFinset_sh2Array (by omega) h0 h1 h2 h3,
        show (5 * (4 * m + 3) + 2) + j * (4 * (4 * m + 3) + 2) =
          (2 * j + 2) * (2 * (4 * m + 3) + 1) + (4 * m + 3) by ring,
        show 5 + 4 * j = 2 * (2 * j + 2) + 1 by ring,
        show 5 + 4 * (j + 1) = 2 * (2 * j + 2) + 5 by ring]
      exact allowedSupport_diag_odd_add_four (4 * m + 3) (2 * j + 2)

/-- Integer relative Heffter array `H_k(n; k)` when `k % 4 = 1`, `4 ∣ n`, and `9 ≤ k ≤ n`. -/
theorem exists_intRelativeHeffterArrayInt_mod_four_one_mod_zero {n k : ℕ} (hk4 : k % 4 = 1)
    (hk : 9 ≤ k) (hkn : k ≤ n) (hn4 : 4 ∣ n) :
    ∃ B, IsIntRelativeHeffterArrayInt n k k B := by
  let q := (k - 9) / 4
  have hq : k = 9 + 4 * q := by omega
  have hn12 : 12 ≤ n := by omega
  have hqhalf : 6 + 2 * q ≤ n / 2 := by omega
  have hvn : NeZero n := ⟨by omega⟩
  have hvm : NeZero (n / 2) := ⟨by omega⟩
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) hn4)
  let A₃ := heffter3Mod0 n
  have hA₃ : IsIntRelativeHeffterArrayInt n 3 3 A₃ :=
    isIntRelativeHeffterArrayInt_heffter3Mod0 hn4 (by omega)
  let sh3 := shiftArray (3 * n + 1) (sh3BlockArray n ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩)
  have h23 : (⟨2, by omega⟩ : Fin (n / 2)) ≠ ⟨3, by omega⟩ :=
    fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
  have h24 : (⟨2, by omega⟩ : Fin (n / 2)) ≠ ⟨4, by omega⟩ :=
    fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
  have h34 : (⟨3, by omega⟩ : Fin (n / 2)) ≠ ⟨4, by omega⟩ :=
    fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
  have hsh3bal : IsBalancedShiftable 3
      (sh3BlockArray n ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩) :=
    isBalancedShiftable_sh3BlockArray hn4 (by omega) h23 h24 h34
  have hA₃b : ∀ r c : Fin n, (A₃ r c).isSome →
      (blockDiagIdx n (by omega) r c).val = 0 ∨
        (blockDiagIdx n (by omega) r c).val = 1 ∨
        (blockDiagIdx n (by omega) r c).val = n / 2 - 1 := by
    intro r c hrc
    have hmem := blockDiagIdx_mem_three_diags heven (by omega) (heffter3Mod0_mem_diags hrc)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | hm1
    · left; rw [h0, Fin.val_zero]
    · right; left; rw [h1, fin_val_one_lt (by omega)]
    · right; right; rw [hm1, fin_neg_one_val (by omega)]
  have hsh3b : ∀ r c : Fin n, (sh3 r c).isSome →
      2 ≤ (blockDiagIdx n (by omega) r c).val ∧ (blockDiagIdx n (by omega) r c).val ≤ 4 := by
    intro r c hrc
    have hs : (sh3BlockArray n ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ r c).isSome := by
      simpa [sh3, shiftArray_apply] using hrc
    have hbd := sh3BlockArray_mem_blockDiags (by omega)
      ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbd
    rcases hbd with h2 | h3 | h4
    · rw [h2]; dsimp only; omega
    · rw [h3]; dsimp only; omega
    · rw [h4]; dsimp only; omega
  have hsh3A₃ : DisjointCells sh3 A₃ :=
    disjointCells_of_block_pred (by omega)
      (fun d ↦ 2 ≤ d.val ∧ d.val ≤ 4) (fun d ↦ d.val = 0 ∨ d.val = 1 ∨ d.val = n / 2 - 1)
      hsh3b hA₃b fun _ _ _ ↦ by omega
  rw [hq]
  let blk : ℕ → Fin n → Fin n → Option ℤ := fun j ↦
    if hj : j < q then sh2BlockArray n ⟨5 + 2 * j, by omega⟩ ⟨6 + 2 * j, by omega⟩
    else fun _ _ ↦ none
  have hdiags : ∀ j (hj : j < q) (r c : Fin n), (blk j r c).isSome →
      (blockDiagIdx n (by omega) r c).val = 5 + 2 * j ∨
        (blockDiagIdx n (by omega) r c).val = 6 + 2 * j := by
    intro j hj r c hrc
    simp only [blk, hj, ↓reduceDIte] at hrc
    have hmem := sh2BlockArray_mem_blockDiags (by omega)
      ⟨5 + 2 * j, by omega⟩ ⟨6 + 2 * j, by omega⟩ hrc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · left; rw [h0]
    · right; rw [h1]
  have hbaseSupp : supportFinset (overlayList [sh3, A₃]) = allowedSupport n 9 9 := by
    have hov : overlayList [sh3, A₃] = overlayArray sh3 A₃ := by
      ext r c; simp [overlayList_cons, overlayArray_apply]
    rw [hov, supportFinset_overlayArray hsh3A₃, Finset.union_comm,
      hA₃.2.2.2.2.2.1, show sh3 = shiftArray (3 * n + 1)
        (sh3BlockArray n ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩) from rfl,
      supportFinset_shiftArray, supportFinset_sh3BlockArray hn4 (by omega) h23 h24 h34]
    exact allowedSupport_diag_three_add_six n
  refine exists_overlayChain_of_shifted (by omega) [sh3, A₃]
    (fun j ↦ (9 * n + 4) + j * (4 * n + 2)) blk
    (List.pairwise_cons.mpr ⟨fun B hB ↦ by rcases List.mem_singleton.mp hB with rfl; exact hsh3A₃,
      List.pairwise_singleton _ _⟩)
    (fun j hj B hB ↦ ?_)
    (fun j hj i hij ↦ disjointCells_of_block_pred (by omega)
      (fun d ↦ d.val = 5 + 2 * j ∨ d.val = 6 + 2 * j)
      (fun d ↦ d.val = 5 + 2 * i ∨ d.val = 6 + 2 * i)
      (hdiags j hj) (hdiags i (lt_trans hij hj)) fun _ _ _ ↦ by omega)
    (fun i ↦ by simp [sh3, rowCount_shiftArray, hsh3bal.rowCount_eq, hA₃.2.2.1 i])
    (fun c ↦ by simp [sh3, colCount_shiftArray, hsh3bal.colCount_eq, hA₃.2.2.2.1 c])
    (fun j hj ↦ ?_) (fun j hj r ↦ ?_) (fun j hj c ↦ ?_)
    (fun B hB i c z hz ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact (isBalancedShiftable_shiftArray hsh3bal (3 * n + 1)).1 i c z hz
      · exact hA₃.2.2.2.2.1 i c z hz)
    (fun B hB i ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact rowSum_shiftArray_eq_zero hsh3bal (3 * n + 1)
          (rowSum_sh3BlockArray hn4 (by omega) h23 h24 h34 i)
      · exact hA₃.2.2.2.2.2.2.1 i)
    (fun B hB c ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact colSum_shiftArray_eq_zero hsh3bal (3 * n + 1)
          (colSum_sh3BlockArray hn4 (by omega) h23 h24 h34 c)
      · exact hA₃.2.2.2.2.2.2.2 c)
    hbaseSupp (fun j hj ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact disjointCells_of_block_pred (by omega)
        (fun d ↦ d.val = 5 + 2 * j ∨ d.val = 6 + 2 * j) (fun d ↦ 2 ≤ d.val ∧ d.val ≤ 4)
        (hdiags j hj) hsh3b fun _ _ _ ↦ by omega
    · exact disjointCells_of_block_pred (by omega)
        (fun d ↦ d.val = 5 + 2 * j ∨ d.val = 6 + 2 * j)
        (fun d ↦ d.val = 0 ∨ d.val = 1 ∨ d.val = n / 2 - 1)
        (hdiags j hj) hA₃b fun _ _ _ ↦ by omega
  · have hne : (⟨5 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨6 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    simpa [blk, hj] using isBalancedShiftable_sh2BlockArray hn4 (by omega) hne
  · have hne : (⟨5 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨6 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    simpa [blk, hj] using rowSum_sh2BlockArray hn4 (by omega) hne r
  · have hne : (⟨5 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨6 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    simpa [blk, hj] using colSum_sh2BlockArray hn4 (by omega) hne c
  · have hne : (⟨5 + 2 * j, by omega⟩ : Fin (n / 2)) ≠ ⟨6 + 2 * j, by omega⟩ :=
      fin_mk_ne_of_val_ne (by omega) (by omega) (by omega)
    have hblk : blk j = sh2BlockArray n ⟨5 + 2 * j, by omega⟩ ⟨6 + 2 * j, by omega⟩ := by
      simp [blk, hj]
    rw [hblk, supportFinset_sh2BlockArray hn4 (by omega) hne,
      show (9 * n + 4) + j * (4 * n + 2) = (2 * j + 4) * (2 * n + 1) + n by ring,
      show 9 + 4 * j = 2 * (2 * j + 4) + 1 by ring,
      show 9 + 4 * (j + 1) = 2 * (2 * j + 4) + 5 by ring]
    exact allowedSupport_diag_odd_add_four n (2 * j + 4)

end CaseConstructions

/-! ### Full diagonal existence theorems and witnesses -/

section MainCharacterization

/-- Sufficiency half of the Costa–Morini–Pasotti–Pellegrini (2020) theorem for diagonal integer
relative Heffter arrays `H_k(n; k)` when `3 ≤ k ≤ n` and `k ≠ 5`. -/
theorem exists_intRelativeHeffterArray_diag_of_ne_five {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hne5 : k ≠ 5)
    (hcond : (Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0) :
    ∃ A, IsIntRelativeHeffterArray n k k A := by
  rw [exists_isIntRelativeHeffterArray_iff_int]
  rcases hcond with ⟨hkodd, hn4⟩ | ⟨hk2, heven⟩ | hk0
  · have hkoddmod := Nat.odd_iff.mp hkodd
    have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
    rcases hk4 with h1 | h3
    · have hk9 : 9 ≤ k := by omega
      rcases hn4 with h0 | h3
      · exact exists_intRelativeHeffterArrayInt_mod_four_one_mod_zero h1 hk9 hkn (by omega)
      · exact exists_intRelativeHeffterArrayInt_mod_four_one_mod_three h1 (by omega) hkn h3
    · exact exists_intRelativeHeffterArrayInt_mod_four_three h3 hk hkn hn4
  · exact exists_intRelativeHeffterArrayInt_mod_four_two hk2 (by omega) hkn heven
  · exact exists_intRelativeHeffterArrayInt_mod_four_zero hk0 (by omega) hkn

/-- Necessary and sufficient condition for the existence of a diagonal integer relative Heffter
array `H_k(n; k)` with `3 ≤ k ≤ n` and `k ≠ 5`. -/
theorem exists_intRelativeHeffterArray_diag_iff_ne_five {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hne5 : k ≠ 5) :
    (∃ A, IsIntRelativeHeffterArray n k k A) ↔
      (Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0 :=
  ⟨fun ⟨_, hA⟩ ↦ hA.diag_necessity hk hkn,
    exists_intRelativeHeffterArray_diag_of_ne_five hk hkn hne5⟩

/-- Existence of an integer relative Heffter array `H_5(n; 5)` for all `n ≥ 5` with `n % 4 = 3`. -/
theorem exists_intRelativeHeffterArray_five_of_mod_four_eq_three {n : ℕ} (hn5 : 5 ≤ n)
    (hn3 : n % 4 = 3) : ∃ A, IsIntRelativeHeffterArray n 5 5 A :=
  ⟨_, isIntRelativeHeffterArray_heffter5Mod3 hn3 (by omega)⟩

/-- Positive base-case witness: there exists an integer relative Heffter array `H_4(4; 4)`. -/
theorem exists_intRelativeHeffterArray_four_four :
    ∃ A, IsIntRelativeHeffterArray 4 4 4 A :=
  (exists_intRelativeHeffterArray_diag_iff_ne_five (by omega) (by omega) (by omega)).mpr
    (Or.inr (Or.inr rfl))

/-- Sharpness counterexample: no integer relative Heffter array `H_6(7; 6)` exists (even `n` is
necessary when `k % 4 = 2`). -/
theorem not_exists_intRelativeHeffterArray_seven_six :
    ¬ ∃ A, IsIntRelativeHeffterArray 7 6 6 A := by
  rw [exists_intRelativeHeffterArray_diag_iff_ne_five (by omega) (by omega) (by omega)]
  rintro (⟨hodd, _⟩ | ⟨_, heven⟩ | h0)
  · exact Nat.not_odd_iff_even.mpr ⟨3, rfl⟩ hodd
  · rcases heven with ⟨u, hu⟩; omega
  · omega

/-- Sharpness counterexample: no integer relative Heffter array `H_5(6; 5)` exists. -/
theorem not_exists_intRelativeHeffterArray_six_five :
    ¬ ∃ A, IsIntRelativeHeffterArray 6 5 5 A :=
  not_exists_intRelativeHeffterArray_five_of_mod_four_eq_one_or_two (Or.inr rfl)

end MainCharacterization

end HeffterArray
