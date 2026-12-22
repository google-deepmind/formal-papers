module

public import PaperLib.Combinatorics.HeffterArray.DiagonalShift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shift-Overlay Extension Criteria and Support Arithmetic for Heffter Arrays

General machinery for extending diagonal integer relative Heffter arrays `H_k(n; k)` via
cell-disjoint overlays of shifted balanced shiftable arrays:
- Overlay extension theorem `isIntRelativeHeffterArrayInt_overlayList` unifying shifted
  constructions with and without a non-balanced base array.
- Cell-disjointness criteria `disjointCells_of_diagOffset` (by diagonal offset in `Fin n`) and
  `blockDiagIdx_mem_three_diags` (mapping single tridiagonal offsets `{0, 1, -1}` in `Fin n` into
  block-diagonal offsets `{0, 1, -1}` in `Fin (n / 2)` for even `n ≥ 4`).
- Closed-form `allowedSupport n k k` characterizations and inductive extension identities
  (`allowedSupport_diag_even_add_four`, `allowedSupport_diag_odd_add_four`,
  `allowedSupport_diag_three_add_six`) matching shifted `sh1Array`, `sh1BlockArray`, `sh2Array`,
  `sh2BlockArray`, and `sh3BlockArray` supports.

## Main declarations

- `HeffterArray.overlayList_eq_some_iff`, `HeffterArray.isIntRelativeHeffterArrayInt_overlayList`,
  `HeffterArray.overlayChain`, `HeffterArray.isIntRelativeHeffterArrayInt_overlayChain`.
- `HeffterArray.disjointCells_of_diagOffset`, `HeffterArray.blockDiagIdx_mem_three_diags`.
- `HeffterArray.relativeStep_diag`, `HeffterArray.mem_allowedSupport_diag`,
  `HeffterArray.allowedSupport_diag_zero`, `HeffterArray.allowedSupport_diag_even_add_four`,
  `HeffterArray.allowedSupport_diag_odd_add_four`,
  `HeffterArray.allowedSupport_diag_three_add_six`.

## References

* Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
  $\mathrm{H}_k(n;k)$*, arXiv:2609.24399 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace HeffterArray

open scoped Finset

/-! ### Overlay extension criterion for `IsIntRelativeHeffterArrayInt` -/

section OverlayExtension

/-- Characterization of filled entries in `overlayList L`. -/
theorem overlayList_eq_some_iff {n : ℕ} {L : List (Fin n → Fin n → Option ℤ)}
    {i j : Fin n} {z : ℤ} :
    overlayList L i j = some z → ∃ B ∈ L, B i j = some z := by
  induction L with
  | nil => simp
  | cons A L ih =>
    intro h
    rw [overlayList_cons, overlayArray_apply] at h
    cases hA : A i j with
    | some w =>
      rw [hA, Option.some_or] at h
      cases h
      exact ⟨A, List.mem_cons_self, hA⟩
    | none =>
      rw [hA, Option.none_or] at h
      obtain ⟨B, hBL, hBij⟩ := ih h
      exact ⟨B, List.mem_cons_of_mem _ hBL, hBij⟩

/-- Cell-disjointness of partial arrays from disjointness of their diagonal-offset supports in
`Fin n`. -/
theorem disjointCells_of_diagOffset {n : ℕ} {α : Type*} {A B : Fin n → Fin n → Option α}
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (hA : ∀ r c, (A r c).isSome → c - r ∈ S₁)
    (hB : ∀ r c, (B r c).isSome → c - r ∈ S₂) : DisjointCells A B := by
  intro r c
  by_contra hnot
  push Not at hnot
  exact Finset.disjoint_left.mp hdisj
    (hA r c (Option.isSome_iff_ne_none.mpr hnot.1))
    (hB r c (Option.isSome_iff_ne_none.mpr hnot.2))

/-- A list of pairwise cell-disjoint `Option ℤ` arrays with zero row and column sums, nonzero
entries, constant row and column counts `k > 0`, and combined support `allowedSupport n k k`
overlays to an integer relative Heffter array `H_k(n; k)`. -/
theorem isIntRelativeHeffterArrayInt_overlayList {n k : ℕ} (hk : 0 < k)
    {L : List (Fin n → Fin n → Option ℤ)} (hpair : L.Pairwise DisjointCells)
    (hrowC : ∀ i : Fin n, (L.map fun B ↦ rowCount B i).sum = k)
    (hcolC : ∀ j : Fin n, (L.map fun B ↦ colCount B j).sum = k)
    (hnz : ∀ B ∈ L, ∀ i j z, B i j = some z → z ≠ 0)
    (hsupp : supportFinset (overlayList L) = allowedSupport n k k)
    (hrowS : ∀ B ∈ L, ∀ i : Fin n, rowSum B i = 0)
    (hcolS : ∀ B ∈ L, ∀ j : Fin n, colSum B j = 0) :
    IsIntRelativeHeffterArrayInt n k k (overlayList L) := by
  refine ⟨hk, dvd_mul_left k (2 * n), fun i ↦ ?_, fun j ↦ ?_, fun i j z hz ↦ ?_, hsupp,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [rowCount_overlayList hpair i, hrowC i]
  · rw [colCount_overlayList hpair j, hcolC j]
  · obtain ⟨B, hBL, hBij⟩ := overlayList_eq_some_iff hz
    exact hnz B hBL i j z hBij
  · rw [rowSum_overlayList hpair i]
    exact List.sum_eq_zero fun x hx ↦ by
      obtain ⟨B, hBL, rfl⟩ := List.mem_map.mp hx
      exact hrowS B hBL i
  · rw [colSum_overlayList hpair j]
    exact List.sum_eq_zero fun x hx ↦ by
      obtain ⟨B, hBL, rfl⟩ := List.mem_map.mp hx
      exact hcolS B hBL j

/-- Prepend `q` inductive layers `step 0, ..., step (q - 1)` onto a base list `base`. -/
def overlayChain {n : ℕ} (base : List (Fin n → Fin n → Option ℤ))
    (step : ℕ → Fin n → Fin n → Option ℤ) : ℕ → List (Fin n → Fin n → Option ℤ)
  | 0 => base
  | q + 1 => step q :: overlayChain base step q

lemma overlayChain_def {n : ℕ} (base : List (Fin n → Fin n → Option ℤ))
    (step : ℕ → Fin n → Fin n → Option ℤ) (q : ℕ) :
    overlayChain base step q =
      match q with
      | 0 => base
      | r + 1 => step r :: overlayChain base step r := by
  cases q <;> rfl

@[simp] lemma overlayChain_zero {n : ℕ} (base : List (Fin n → Fin n → Option ℤ))
    (step : ℕ → Fin n → Fin n → Option ℤ) :
    overlayChain base step 0 = base := rfl

@[simp] lemma overlayChain_succ {n : ℕ} (base : List (Fin n → Fin n → Option ℤ))
    (step : ℕ → Fin n → Fin n → Option ℤ) (q : ℕ) :
    overlayChain base step (q + 1) = step q :: overlayChain base step q := rfl

private lemma mem_overlayChain_iff {n : ℕ} {base : List (Fin n → Fin n → Option ℤ)}
    {step : ℕ → Fin n → Fin n → Option ℤ} {q : ℕ} {B : Fin n → Fin n → Option ℤ} :
    B ∈ overlayChain base step q ↔ B ∈ base ∨ ∃ j < q, B = step j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [overlayChain_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | hbase | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨q, Nat.lt_succ_self q, rfl⟩
      · exact Or.inl hbase
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro (hbase | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl hbase)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
        · exact Or.inl rfl

private lemma pairwise_overlayChain {n : ℕ} {base : List (Fin n → Fin n → Option ℤ)}
    {step : ℕ → Fin n → Fin n → Option ℤ} (q : ℕ) (hbasePair : base.Pairwise DisjointCells)
    (hstepBase : ∀ j < q, ∀ B ∈ base, DisjointCells (step j) B)
    (hstepPair : ∀ j < q, ∀ i < j, DisjointCells (step j) (step i)) :
    (overlayChain base step q).Pairwise DisjointCells := by
  induction q with
  | zero => simpa using hbasePair
  | succ q ih =>
    rw [overlayChain_succ, List.pairwise_cons]
    refine ⟨fun B hB ↦ ?_, ih (fun j hj ↦ hstepBase j (Nat.lt_succ_of_lt hj))
      (fun j hj i hij ↦ hstepPair j (Nat.lt_succ_of_lt hj) i hij)⟩
    rcases mem_overlayChain_iff.mp hB with hbase | ⟨i, hi, rfl⟩
    · exact hstepBase q (Nat.lt_succ_self q) B hbase
    · exact hstepPair q (Nat.lt_succ_self q) i hi

private lemma sum_rowCount_overlayChain {n k₀ : ℕ} {base : List (Fin n → Fin n → Option ℤ)}
    {step : ℕ → Fin n → Fin n → Option ℤ} (q : ℕ) (i : Fin n)
    (hbase : (base.map fun B ↦ rowCount B i).sum = k₀)
    (hstep : ∀ j < q, rowCount (step j) i = 4) :
    ((overlayChain base step q).map fun B ↦ rowCount B i).sum = k₀ + 4 * q := by
  induction q with
  | zero => simpa using hbase
  | succ q ih =>
    rw [overlayChain_succ, List.map_cons, List.sum_cons,
      ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)), hstep q (Nat.lt_succ_self q)]
    omega

private lemma sum_colCount_overlayChain {n k₀ : ℕ} {base : List (Fin n → Fin n → Option ℤ)}
    {step : ℕ → Fin n → Fin n → Option ℤ} (q : ℕ) (c : Fin n)
    (hbase : (base.map fun B ↦ colCount B c).sum = k₀)
    (hstep : ∀ j < q, colCount (step j) c = 4) :
    ((overlayChain base step q).map fun B ↦ colCount B c).sum = k₀ + 4 * q := by
  induction q with
  | zero => simpa using hbase
  | succ q ih =>
    rw [overlayChain_succ, List.map_cons, List.sum_cons,
      ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)), hstep q (Nat.lt_succ_self q)]
    omega

private lemma supportFinset_overlayChain {n k₀ : ℕ} {base : List (Fin n → Fin n → Option ℤ)}
    {step : ℕ → Fin n → Fin n → Option ℤ} (q : ℕ) (hbasePair : base.Pairwise DisjointCells)
    (hstepBase : ∀ j < q, ∀ B ∈ base, DisjointCells (step j) B)
    (hstepPair : ∀ j < q, ∀ i < j, DisjointCells (step j) (step i))
    (hbaseSupp : supportFinset (overlayList base) = allowedSupport n k₀ k₀)
    (hstepSupp : ∀ j < q,
      allowedSupport n (k₀ + 4 * j) (k₀ + 4 * j) ∪ supportFinset (step j) =
        allowedSupport n (k₀ + 4 * (j + 1)) (k₀ + 4 * (j + 1))) :
    supportFinset (overlayList (overlayChain base step q)) =
      allowedSupport n (k₀ + 4 * q) (k₀ + 4 * q) := by
  induction q with
  | zero => simpa using hbaseSupp
  | succ q ih =>
    have hpair := pairwise_overlayChain (q + 1) hbasePair hstepBase hstepPair
    rw [overlayChain_succ, List.pairwise_cons] at hpair
    rw [overlayChain_succ, overlayList_cons,
      supportFinset_overlayArray (disjointCells_overlayList_right.mpr hpair.1),
      Finset.union_comm, ih (fun j hj ↦ hstepBase j (Nat.lt_succ_of_lt hj))
        (fun j hj i hij ↦ hstepPair j (Nat.lt_succ_of_lt hj) i hij)
        (fun j hj ↦ hstepSupp j (Nat.lt_succ_of_lt hj)),
      hstepSupp q (Nat.lt_succ_self q)]

/-- Inductive overlay extension criterion: prepending `q` mutually cell-disjoint `4`-regular
zero-sum layers `step 0, ..., step (q - 1)` onto a cell-disjoint base list `base` realizes an
integer relative Heffter array `H_{k₀ + 4q}(n; k₀ + 4q)`. -/
theorem isIntRelativeHeffterArrayInt_overlayChain {n k₀ q : ℕ} (hk : 0 < k₀ + 4 * q)
    {base : List (Fin n → Fin n → Option ℤ)} {step : ℕ → Fin n → Fin n → Option ℤ}
    (hbasePair : base.Pairwise DisjointCells)
    (hstepBase : ∀ j < q, ∀ B ∈ base, DisjointCells (step j) B)
    (hstepPair : ∀ j < q, ∀ i < j, DisjointCells (step j) (step i))
    (hbaseRowC : ∀ i : Fin n, (base.map fun B ↦ rowCount B i).sum = k₀)
    (hbaseColC : ∀ c : Fin n, (base.map fun B ↦ colCount B c).sum = k₀)
    (hstepRowC : ∀ j < q, ∀ i : Fin n, rowCount (step j) i = 4)
    (hstepColC : ∀ j < q, ∀ c : Fin n, colCount (step j) c = 4)
    (hbaseNz : ∀ B ∈ base, ∀ i c z, B i c = some z → z ≠ 0)
    (hstepNz : ∀ j < q, ∀ i c z, step j i c = some z → z ≠ 0)
    (hbaseRowS : ∀ B ∈ base, ∀ i : Fin n, rowSum B i = 0)
    (hbaseColS : ∀ B ∈ base, ∀ c : Fin n, colSum B c = 0)
    (hstepRowS : ∀ j < q, ∀ i : Fin n, rowSum (step j) i = 0)
    (hstepColS : ∀ j < q, ∀ c : Fin n, colSum (step j) c = 0)
    (hbaseSupp : supportFinset (overlayList base) = allowedSupport n k₀ k₀)
    (hstepSupp : ∀ j < q,
      allowedSupport n (k₀ + 4 * j) (k₀ + 4 * j) ∪ supportFinset (step j) =
        allowedSupport n (k₀ + 4 * (j + 1)) (k₀ + 4 * (j + 1))) :
    IsIntRelativeHeffterArrayInt n (k₀ + 4 * q) (k₀ + 4 * q)
      (overlayList (overlayChain base step q)) := by
  refine isIntRelativeHeffterArrayInt_overlayList hk
    (pairwise_overlayChain q hbasePair hstepBase hstepPair)
    (fun i ↦ sum_rowCount_overlayChain q i (hbaseRowC i) (fun j hj ↦ hstepRowC j hj i))
    (fun c ↦ sum_colCount_overlayChain q c (hbaseColC c) (fun j hj ↦ hstepColC j hj c))
    (fun B hB i c z hBic ↦ ?_)
    (supportFinset_overlayChain q hbasePair hstepBase hstepPair hbaseSupp hstepSupp)
    (fun B hB i ↦ ?_) (fun B hB c ↦ ?_)
  · rcases mem_overlayChain_iff.mp hB with hbase | ⟨j, hj, rfl⟩
    · exact hbaseNz B hbase i c z hBic
    · exact hstepNz j hj i c z hBic
  · rcases mem_overlayChain_iff.mp hB with hbase | ⟨j, hj, rfl⟩
    · exact hbaseRowS B hbase i
    · exact hstepRowS j hj i
  · rcases mem_overlayChain_iff.mp hB with hbase | ⟨j, hj, rfl⟩
    · exact hbaseColS B hbase c
    · exact hstepColS j hj c

end OverlayExtension

/-! ### Block-diagonal containment of single tridiagonal offsets -/

section BlockDiags

private lemma blockDiagIdx_add_one {n : ℕ} [NeZero n] [NeZero (n / 2)]
    (heven : Even n) (hn : 4 ≤ n) (r : Fin n) :
    blockDiagIdx n (by omega) r (r + 1) ∈ ({0, 1} : Finset (Fin (n / 2))) := by
  obtain ⟨m, hm⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hnd2 : n / 2 = m := by omega
  rw [blockDiagIdx_eq_of_even (by omega) ⟨m, hm⟩]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h1m : (1 : Fin (n / 2)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hwrap : r.val + 1 < n
  · have hcval : (r + 1).val = r.val + 1 := by
      rw [Fin.val_add, h1n, Nat.mod_eq_of_lt hwrap]
    by_cases hrp : r.val % 2 = 0
    · left
      ext
      simp only [Fin.val_sub, hcval, Fin.val_zero]
      have hdiv : (r.val + 1) / 2 = r.val / 2 := by omega
      rw [hdiv, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · right
      ext
      have hdiv : (r.val + 1) / 2 = r.val / 2 + 1 := by omega
      simp only [Fin.val_sub, hcval, hdiv]
      rw [show (n / 2) - r.val / 2 + (r.val / 2 + 1) = (n / 2) + 1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n / 2), h1m]
  · have hr_eq : r.val = 2 * m - 1 := by omega
    have hcval : (r + 1).val = 0 := by
      rw [Fin.val_add, h1n, hr_eq, show 2 * m - 1 + 1 = n by omega, Nat.mod_self]
    right
    ext
    have hrdiv : r.val / 2 = m - 1 := by omega
    simp only [Fin.val_sub, hcval, Nat.zero_div, add_zero, hnd2, hrdiv]
    rw [show m - (m - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < m), h1m]

/-- Whenever `Even n`, `4 ≤ n`, and `(r, c)` lies on one of the three single diagonals
`c - r ∈ {0, 1, -1}` in `Fin n`, its `2 × 2` block-diagonal index `blockDiagIdx` lies in
`{0, 1, -1}` in `Fin (n / 2)`. -/
theorem blockDiagIdx_mem_three_diags {n : ℕ} [NeZero n] [NeZero (n / 2)]
    (heven : Even n) (hn : 4 ≤ n) {r c : Fin n}
    (hc : c - r ∈ ({0, 1, -1} : Finset (Fin n))) :
    blockDiagIdx n (by omega) r c ∈ ({0, 1, -1} : Finset (Fin (n / 2))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  rcases hc with h0 | h1 | hm1
  · left
    have hcr : c = r := sub_eq_zero.mp h0
    subst hcr
    rw [blockDiagIdx_eq_of_even (by omega) heven, sub_self]
  · have hcr : c = r + 1 := eq_add_of_sub_eq' h1
    subst hcr
    rcases Finset.mem_insert.mp (blockDiagIdx_add_one heven hn r) with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1'))
  · have hrc : r = c + 1 := by
      have : r - c = 1 := by rw [← neg_sub c r, hm1, neg_neg]
      exact eq_add_of_sub_eq' this
    subst hrc
    have hneg : blockDiagIdx n (by omega) (c + 1) c = -blockDiagIdx n (by omega) c (c + 1) := by
      rw [blockDiagIdx_eq_of_even (by omega) heven, blockDiagIdx_eq_of_even (by omega) heven,
        neg_sub]
    rw [hneg]
    rcases Finset.mem_insert.mp (blockDiagIdx_add_one heven hn c) with h0 | h1'
    · left; rw [h0, neg_zero]
    · right; right; rw [Finset.mem_singleton.mp h1']

end BlockDiags

/-! ### Diagonal support identities -/

section SupportArithmetic

/-- For `0 < k`, the diagonal relative step `relativeStep n k k` equals `2 * n + 1`. -/
@[simp] theorem relativeStep_diag (n k : ℕ) (hk : 0 < k) : relativeStep n k k = 2 * n + 1 := by
  rw [relativeStep_def, show 2 * n * k + k = (2 * n + 1) * k by ring, Nat.mul_div_cancel _ hk]

/-- Membership characterization of `allowedSupport n k k` for `0 < k`. -/
theorem mem_allowedSupport_diag {n k m : ℕ} (hk : 0 < k) :
    m ∈ allowedSupport n k k ↔ 1 ≤ m ∧ m ≤ n * k + k / 2 ∧ ¬ (2 * n + 1) ∣ m := by
  rw [mem_allowedSupport, relativeStep_diag n k hk,
    show 2 * n * k + k = 2 * (n * k) + k by ring, Nat.mul_add_div zero_lt_two]

/-- At `k = 0`, `allowedSupport n 0 0` is empty. -/
@[simp] theorem allowedSupport_diag_zero (n : ℕ) : allowedSupport n 0 0 = ∅ := by
  ext m
  simp only [mem_allowedSupport, mul_zero, add_zero, Nat.zero_div, Finset.notMem_empty, iff_false,
    not_and]
  intro hm1 hm0
  omega

private lemma not_dvd_two_n_add_one_of_between {n m q : ℕ}
    (hlo : q * (2 * n + 1) < m) (hhi : m < (q + 2) * (2 * n + 1))
    (hne : m ≠ (q + 1) * (2 * n + 1)) : ¬ (2 * n + 1) ∣ m := by
  rintro ⟨r, rfl⟩
  rw [mul_comm (2 * n + 1) r] at hlo hhi hne
  have h1 : q < r := Nat.lt_of_mul_lt_mul_right hlo
  have h2 : r < q + 2 := Nat.lt_of_mul_lt_mul_right hhi
  have hr : r = q + 1 := by omega
  exact hne (by rw [hr])

/-- Shifting `[1, 4n + 1] \ {2n + 1}` by `c * (2n + 1)` extends `allowedSupport n (2 * c) (2 * c)`
to `allowedSupport n (2 * c + 4) (2 * c + 4)`. -/
theorem allowedSupport_diag_even_add_four (n c : ℕ) :
    allowedSupport n (2 * c) (2 * c) ∪
        ((Finset.Icc 1 (4 * n + 1)).erase (2 * n + 1)).image (· + c * (2 * n + 1)) =
      allowedSupport n (2 * c + 4) (2 * c + 4) := by
  ext m
  rw [Finset.mem_union, Finset.mem_image, mem_allowedSupport_diag (by omega : 0 < 2 * c + 4)]
  simp only [Finset.mem_erase, Finset.mem_Icc]
  have hbound : n * (2 * c + 4) + (2 * c + 4) / 2 = (c + 2) * (2 * n + 1) := by
    have : (2 * c + 4) / 2 = c + 2 := by omega
    rw [this]; ring
  rw [hbound]
  constructor
  · rintro (hm | ⟨a, ⟨hane, ha1, ha2⟩, rfl⟩)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp at hm
      · rw [mem_allowedSupport_diag (by omega : 0 < 2 * c)] at hm
        have hbc : n * (2 * c) + (2 * c) / 2 = c * (2 * n + 1) := by
          have : (2 * c) / 2 = c := by omega
          rw [this]; ring
        rw [hbc] at hm
        exact ⟨hm.1, le_trans hm.2.1 (by nlinarith), hm.2.2⟩
    · refine ⟨by omega, by nlinarith, not_dvd_two_n_add_one_of_between (q := c)
        (by nlinarith) (by nlinarith) (fun heq ↦ hane (by nlinarith))⟩
  · rintro ⟨hm1, hm2, hndvd⟩
    by_cases hle : m ≤ c * (2 * n + 1)
    · left
      rcases eq_or_ne c 0 with rfl | hc
      · omega
      · rw [mem_allowedSupport_diag (by omega : 0 < 2 * c)]
        have hbc : n * (2 * c) + (2 * c) / 2 = c * (2 * n + 1) := by
          have : (2 * c) / 2 = c := by omega
          rw [this]; ring
        rw [hbc]
        exact ⟨hm1, hle, hndvd⟩
    · right
      have hne1 : m ≠ c * (2 * n + 1) := fun h ↦ by omega
      have hne2 : m ≠ (c + 1) * (2 * n + 1) := fun h ↦ hndvd ⟨c + 1, by rw [h]; ring⟩
      have hne3 : m ≠ (c + 2) * (2 * n + 1) := fun h ↦ hndvd ⟨c + 2, by rw [h]; ring⟩
      refine ⟨m - c * (2 * n + 1), ⟨?_, ?_, ?_⟩, by omega⟩
      · have hmul1 : (c + 1) * (2 * n + 1) = c * (2 * n + 1) + 2 * n + 1 := by ring
        intro heq; apply hne2; omega
      · omega
      · have : (c + 2) * (2 * n + 1) = c * (2 * n + 1) + 4 * n + 2 := by ring
        omega

private lemma not_dvd_two_n_add_one_odd {n m c : ℕ}
    (hlo : c * (2 * n + 1) + n < m) (hhi : m ≤ (c + 2) * (2 * n + 1) + n)
    (hne1 : m ≠ (c + 1) * (2 * n + 1)) (hne2 : m ≠ (c + 2) * (2 * n + 1)) :
    ¬ (2 * n + 1) ∣ m := by
  rintro ⟨r, rfl⟩
  rw [mul_comm (2 * n + 1) r] at hlo hhi hne1 hne2
  have h1 : c < r := Nat.lt_of_mul_lt_mul_right (by omega : c * (2 * n + 1) < r * (2 * n + 1))
  have h2 : r < c + 3 := Nat.lt_of_mul_lt_mul_right (by
    have hmul : (c + 3) * (2 * n + 1) = (c + 2) * (2 * n + 1) + 2 * n + 1 := by ring
    omega : r * (2 * n + 1) < (c + 3) * (2 * n + 1))
  rcases (show r = c + 1 ∨ r = c + 2 by omega) with rfl | rfl
  · exact hne1 rfl
  · exact hne2 rfl

/-- Shifting `[1, 4n + 2] \ {n + 1, 3n + 2}` by `c * (2n + 1) + n` extends
`allowedSupport n (2 * c + 1) (2 * c + 1)` to `allowedSupport n (2 * c + 5) (2 * c + 5)`. -/
theorem allowedSupport_diag_odd_add_four (n c : ℕ) :
    allowedSupport n (2 * c + 1) (2 * c + 1) ∪
        (((Finset.Icc 1 (4 * n + 2)).erase (n + 1)).erase (3 * n + 2)).image
          (· + (c * (2 * n + 1) + n)) =
      allowedSupport n (2 * c + 5) (2 * c + 5) := by
  ext m
  rw [Finset.mem_union, Finset.mem_image,
    mem_allowedSupport_diag (by omega : 0 < 2 * c + 1),
    mem_allowedSupport_diag (by omega : 0 < 2 * c + 5)]
  simp only [Finset.mem_erase, Finset.mem_Icc]
  have hb1 : n * (2 * c + 1) + (2 * c + 1) / 2 = c * (2 * n + 1) + n := by
    have : (2 * c + 1) / 2 = c := by omega
    rw [this]; ring
  have hb2 : n * (2 * c + 5) + (2 * c + 5) / 2 = (c + 2) * (2 * n + 1) + n := by
    have : (2 * c + 5) / 2 = c + 2 := by omega
    rw [this]; ring
  rw [hb1, hb2]
  constructor
  · rintro (hm | ⟨a, ⟨hne3, hne1, ha1, ha2⟩, rfl⟩)
    · exact ⟨hm.1, le_trans hm.2.1 (by nlinarith), hm.2.2⟩
    · refine ⟨by omega, by nlinarith, not_dvd_two_n_add_one_odd (c := c) (by omega)
        (by nlinarith) ?_ ?_⟩
      · intro heq; apply hne1
        have : (c + 1) * (2 * n + 1) = (c * (2 * n + 1) + n) + (n + 1) := by ring
        omega
      · intro heq; apply hne3
        have : (c + 2) * (2 * n + 1) = (c * (2 * n + 1) + n) + (3 * n + 2) := by ring
        omega
  · rintro ⟨hm1, hm2, hndvd⟩
    by_cases hle : m ≤ c * (2 * n + 1) + n
    · exact Or.inl ⟨hm1, hle, hndvd⟩
    · right
      have hne_c1 : m ≠ (c + 1) * (2 * n + 1) := fun h ↦ hndvd ⟨c + 1, by rw [h]; ring⟩
      have hne_c2 : m ≠ (c + 2) * (2 * n + 1) := fun h ↦ hndvd ⟨c + 2, by rw [h]; ring⟩
      refine ⟨m - (c * (2 * n + 1) + n), ⟨?_, ?_, ?_, ?_⟩, by omega⟩
      · intro heq; apply hne_c2
        have : (c + 2) * (2 * n + 1) = (c * (2 * n + 1) + n) + (3 * n + 2) := by ring
        omega
      · intro heq; apply hne_c1
        have : (c + 1) * (2 * n + 1) = (c * (2 * n + 1) + n) + (n + 1) := by ring
        omega
      · omega
      · have : (c + 2) * (2 * n + 1) + n = (c * (2 * n + 1) + n) + (4 * n + 2) := by ring
        omega

/-- Shifting `[1, 6n + 3] \ {n + 1, 3n + 2, 5n + 3}` by `3n + 1` extends
`allowedSupport n 3 3` to `allowedSupport n 9 9`. -/
theorem allowedSupport_diag_three_add_six (n : ℕ) :
    allowedSupport n 3 3 ∪
        ((((Finset.Icc 1 (6 * n + 3)).erase (n + 1)).erase (3 * n + 2)).erase (5 * n + 3)).image
          (· + (3 * n + 1)) =
      allowedSupport n 9 9 := by
  ext m
  rw [Finset.mem_union, Finset.mem_image,
    mem_allowedSupport_diag (by omega : 0 < 3), mem_allowedSupport_diag (by omega : 0 < 9)]
  simp only [Finset.mem_erase, Finset.mem_Icc]
  have hb3 : n * 3 + 3 / 2 = 3 * n + 1 := by omega
  have hb9 : n * 9 + 9 / 2 = 9 * n + 4 := by omega
  rw [hb3, hb9]
  constructor
  · rintro (hm | ⟨a, ⟨hne5, hne3, hne1, ha1, ha2⟩, rfl⟩)
    · exact ⟨hm.1, le_trans hm.2.1 (by omega), hm.2.2⟩
    · refine ⟨by omega, by omega, ?_⟩
      rintro ⟨r, hr⟩
      rw [mul_comm (2 * n + 1) r] at hr
      have hlo : 1 < r := Nat.lt_of_mul_lt_mul_right (by
        have hmul : 1 * (2 * n + 1) = 2 * n + 1 := one_mul _
        omega : 1 * (2 * n + 1) < r * (2 * n + 1))
      have hhi : r < 5 := Nat.lt_of_mul_lt_mul_right (by
        have hmul : 5 * (2 * n + 1) = 10 * n + 5 := by ring
        omega : r * (2 * n + 1) < 5 * (2 * n + 1))
      rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl <;> omega
  · rintro ⟨hm1, hm2, hndvd⟩
    by_cases hle : m ≤ 3 * n + 1
    · exact Or.inl ⟨hm1, hle, hndvd⟩
    · right
      have hne4 : m ≠ 4 * n + 2 := fun h ↦ hndvd ⟨2, by rw [h]; ring⟩
      have hne6 : m ≠ 6 * n + 3 := fun h ↦ hndvd ⟨3, by rw [h]; ring⟩
      have hne8 : m ≠ 8 * n + 4 := fun h ↦ hndvd ⟨4, by rw [h]; ring⟩
      refine ⟨m - (3 * n + 1), ⟨?_, ?_, ?_, by omega, by omega⟩, by omega⟩ <;> omega

end SupportArithmetic

end HeffterArray
