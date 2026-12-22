module

public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.RimHook

/-!
# Cell-Indexed Rim-Hook Removal and the Hook–Ribbon Bijection

Removing a rim hook (border strip, ribbon) from a Young diagram `μ` is the combinatorial step
driving the Murnaghan–Nakayama character rule and $q$-core theory. While `YoungDiagram.IsRimHook`
characterizes rim-hook subdiagrams `ν ⊂ μ` geometrically by row-interval connectivity and unit
consecutive-row overlap, every rim hook of `μ` is uniquely indexed by a single cell `x ∈ μ` — the
top-left corner of the corresponding hook — whose hook length `μ.hookLength x` equals the number of
cells in the rim hook and whose leg length `μ.legLength x` equals its height:

1. **Cell-indexed rim-hook removal (`YoungDiagram.removeRimHook`, `YoungDiagram.rimHookCells`)**:
   explicit row-length construction `YoungDiagram.removeRimHookRowLen` producing a subdiagram
   `μ.removeRimHook x ≤ μ` with skew cell set `μ.rimHookCells x`.
2. **Rim-hook validity, height, and hook-length cardinality**: for every `x ∈ μ`,
   `μ.IsRimHook (μ.removeRimHook x)` holds with occupied row interval
   `Finset.Icc x.1 (μ.colLen x.2 - 1)`, height `μ.legLength x`, and removed cell count
   `(μ.rimHookCells x).card = μ.hookLength x` (`(μ.removeRimHook x).card + μ.hookLength x =
   μ.card`), specializing at corners to `YoungDiagram.erase`.
3. **Explicit choice-free Hook–Ribbon Bijection (`YoungDiagram.cellsEquivRimHook`)**: explicit
   inverse `YoungDiagram.rimHookTopLeftCell` sending `⟨ν, h⟩` to `(a, ν.rowLen b)` where `a` and `b`
   are the minimum and maximum of `μ.rimHookRows ν`.
4. **Finite enumeration and size-filtered bijection (`YoungDiagram.rimHookSubdiagrams`,
   `YoungDiagram.cellsHookLengthEquivRimHook`)**: `μ.rimHookSubdiagrams` enumerates all rim-hook
   subdiagrams of `μ` with cardinality `μ.card`, and restricting to size `q` bijects cells of hook
   length `q` with rim-hook subdiagrams of codimension `q`.

## Main declarations

- `YoungDiagram.removeRimHookRowLen`, `YoungDiagram.removeRimHook`, `YoungDiagram.rimHookCells`:
  cell-indexed rim-hook removal and removed skew cell set.
- `YoungDiagram.isRimHook_removeRimHook`, `YoungDiagram.rimHookRows_removeRimHook`,
  `YoungDiagram.rimHookHeight_removeRimHook`, `YoungDiagram.card_removeRimHook_add_hookLength`,
  `YoungDiagram.card_rimHookCells_eq_hookLength`: rim-hook validity, occupied rows, leg-length
  height, and hook-length cardinality formulas.
- `YoungDiagram.IsCorner.removeRimHook_eq_erase`,
  `YoungDiagram.IsCorner.rimHookCells_eq_singleton`: specialization of rim-hook removal to corner
  erasure.
- `YoungDiagram.rimHookTopLeftCell`, `YoungDiagram.removeRimHook_rimHookTopLeftCell`,
  `YoungDiagram.rimHookTopLeftCell_removeRimHook`, `YoungDiagram.cellsEquivRimHook`: explicit
  choice-free Hook–Ribbon Bijection `μ.cells ≃ {ν : YoungDiagram // μ.IsRimHook ν}`.
- `YoungDiagram.injOn_removeRimHook`, `YoungDiagram.rimHookSubdiagrams`,
  `YoungDiagram.rimHookSubdiagrams_eq_image`, `YoungDiagram.mem_rimHookSubdiagrams`,
  `YoungDiagram.card_rimHookSubdiagrams`, `YoungDiagram.cellsHookLengthEquivRimHook`,
  `YoungDiagram.card_filter_rimHookSubdiagrams_eq_card_filter_hookLength`,
  `YoungDiagram.exists_isRimHook_card_add_iff_exists_hookLength`: finite enumeration of rim hooks
  and multiplicity equivalence by hook length.
- `YoungDiagram.isRimHook_singletonSecondRow_one_bot`,
  `YoungDiagram.not_isRimHook_singletonSecondRow_one_indiscrete_one`: concrete positive and
  negative witnesses on the hook shape `(2, 1)`.
-/

public section

namespace YoungDiagram

/-! ### Cell-indexed rim-hook removal -/

/-- Candidate `i`-th row length after removing from `μ` the rim hook indexed by `x`: rows above
`x.1` and rows at or below `μ.colLen x.2` keep `μ.rowLen i`, intermediate rows `x.1 ≤ i` with
`i + 1 < μ.colLen x.2` take length `μ.rowLen (i + 1) - 1`, and the bottom row
`i + 1 = μ.colLen x.2` takes length `x.2`. -/
def removeRimHookRowLen (μ : YoungDiagram) (x : ℕ × ℕ) (i : ℕ) : ℕ :=
  if i < x.1 then μ.rowLen i
  else if i + 1 < μ.colLen x.2 then μ.rowLen (i + 1) - 1
  else if i + 1 = μ.colLen x.2 then x.2
  else μ.rowLen i

/-- Explicit piecewise formula for `YoungDiagram.removeRimHookRowLen`. -/
theorem removeRimHookRowLen_def (μ : YoungDiagram) (x : ℕ × ℕ) (i : ℕ) :
    μ.removeRimHookRowLen x i =
      if i < x.1 then μ.rowLen i
      else if i + 1 < μ.colLen x.2 then μ.rowLen (i + 1) - 1
      else if i + 1 = μ.colLen x.2 then x.2
      else μ.rowLen i :=
  (rfl)

/-- For `x ∈ μ`, the sequence `μ.removeRimHookRowLen x` is weakly decreasing. -/
theorem removeRimHookRowLen_anti {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    Antitone (μ.removeRimHookRowLen x) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hx_col : x.1 < μ.colLen x.2 := mem_iff_lt_colLen.mp hx
  have hx_row : x.2 < μ.rowLen x.1 := mem_iff_lt_rowLen.mp hx
  have hanti1 : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  have hanti2 : μ.rowLen (i + 1 + 1) ≤ μ.rowLen (i + 1) :=
    μ.rowLen_anti (i + 1) (i + 1 + 1) (Nat.le_succ (i + 1))
  have h_in : i + 1 < μ.colLen x.2 → x.2 < μ.rowLen (i + 1) :=
    fun h ↦ mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  have h_out : μ.colLen x.2 ≤ i + 1 → μ.rowLen (i + 1) ≤ x.2 :=
    fun h ↦ not_lt.mp fun hr ↦ (not_lt.mpr h) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hr))
  have hi_eq : i + 1 = x.1 → μ.rowLen (i + 1) = μ.rowLen x.1 := fun h ↦ congrArg μ.rowLen h
  rw [removeRimHookRowLen_def, removeRimHookRowLen_def]
  split_ifs <;> omega

/-- For `x ∈ μ`, restricting `μ.removeRimHookRowLen x` to `Fin (μ.colLen 0)` is antitone. -/
theorem removeRimHookRowLen_anti_fin {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    Antitone (fun i : Fin (μ.colLen 0) ↦ μ.removeRimHookRowLen x i) :=
  fun _ _ hij ↦ removeRimHookRowLen_anti hx hij

/-- **Cell-indexed rim-hook removal.** When `x ∈ μ`, `μ.removeRimHook x` is the Young diagram whose
row lengths are `μ.removeRimHookRowLen x`; when `x ∉ μ`, `μ.removeRimHook x = μ`. -/
def removeRimHook (μ : YoungDiagram) (x : ℕ × ℕ) : YoungDiagram :=
  if hx : x ∈ μ then
    ofRowLensFin (fun i : Fin (μ.colLen 0) ↦ μ.removeRimHookRowLen x i)
      (removeRimHookRowLen_anti_fin hx)
  else μ

/-- Explicit conditional formula for `YoungDiagram.removeRimHook`. -/
theorem removeRimHook_def (μ : YoungDiagram) (x : ℕ × ℕ) :
    μ.removeRimHook x =
      if hx : x ∈ μ then
        ofRowLensFin (fun i : Fin (μ.colLen 0) ↦ μ.removeRimHookRowLen x i)
          (removeRimHookRowLen_anti_fin hx)
      else μ :=
  (rfl)

/-- When `x ∉ μ`, cell-indexed rim-hook removal `μ.removeRimHook x` leaves `μ` unchanged. -/
@[simp, grind =]
theorem removeRimHook_of_notMem {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∉ μ) :
    μ.removeRimHook x = μ :=
  dite_eq_right hx

-- Not `@[simp]`: `simp` already proves this via `removeRimHook_of_notMem` and `notMem_bot`.
/-- Removing any rim hook from the empty Young diagram `⊥` yields `⊥`. -/
@[grind =]
theorem removeRimHook_bot (x : ℕ × ℕ) : (⊥ : YoungDiagram).removeRimHook x = ⊥ :=
  removeRimHook_of_notMem (notMem_bot x)

/-- For every cell `x ∈ μ`, the `i`-th row length of `μ.removeRimHook x` is
`μ.removeRimHookRowLen x i`. -/
@[simp, grind =]
theorem rowLen_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) (i : ℕ) :
    (μ.removeRimHook x).rowLen i = μ.removeRimHookRowLen x i := by
  rw [removeRimHook_def, dite_eq_left hx]
  by_cases hi : i < μ.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi' : μ.colLen 0 ≤ i := Nat.not_lt.mp hi
    have hcol : μ.colLen x.2 ≤ μ.colLen 0 := μ.colLen_anti 0 x.2 x.2.zero_le
    have hx_col : x.1 < μ.colLen x.2 := mem_iff_lt_colLen.mp hx
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ hi', removeRimHookRowLen_def]
    split_ifs
    · omega
    · omega
    · omega
    · exact (rowLen_eq_zero_iff.mpr hi').symm

private theorem removeRimHookRowLen_le_rowLen (μ : YoungDiagram) (x : ℕ × ℕ) (i : ℕ) :
    μ.removeRimHookRowLen x i ≤ μ.rowLen i := by
  have hanti : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  have h_in : i < μ.colLen x.2 → x.2 < μ.rowLen i :=
    fun h ↦ mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  rw [removeRimHookRowLen_def]
  split_ifs <;> omega

private theorem removeRimHookRowLen_lt_rowLen_iff {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ)
    (i : ℕ) : μ.removeRimHookRowLen x i < μ.rowLen i ↔ x.1 ≤ i ∧ i ≤ μ.colLen x.2 - 1 := by
  have hx_col : x.1 < μ.colLen x.2 := mem_iff_lt_colLen.mp hx
  have hanti : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  have h_in_succ : i + 1 < μ.colLen x.2 → x.2 < μ.rowLen (i + 1) :=
    fun h ↦ mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  have h_in_self : i < μ.colLen x.2 → x.2 < μ.rowLen i :=
    fun h ↦ mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  rw [removeRimHookRowLen_def]
  split_ifs <;> omega

/-- Removing a rim hook always produces a subdiagram of `μ`. -/
theorem removeRimHook_le (μ : YoungDiagram) (x : ℕ × ℕ) : μ.removeRimHook x ≤ μ := by
  by_cases hx : x ∈ μ
  · exact le_of_forall_rowLen_le fun i ↦ by
      rw [rowLen_removeRimHook hx]
      exact μ.removeRimHookRowLen_le_rowLen x i
  · rw [removeRimHook_of_notMem hx]

/-- The finite set of cells of the rim hook removed by `x`: `μ.cells \ (μ.removeRimHook x).cells`
when `x ∈ μ`, and `∅` when `x ∉ μ`. -/
def rimHookCells (μ : YoungDiagram) (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if x ∈ μ then μ.cells \ (μ.removeRimHook x).cells else ∅

/-- Explicit conditional formula for `YoungDiagram.rimHookCells`. -/
theorem rimHookCells_def (μ : YoungDiagram) (x : ℕ × ℕ) :
    μ.rimHookCells x = if x ∈ μ then μ.cells \ (μ.removeRimHook x).cells else ∅ :=
  (rfl)

/-- When `x ∉ μ`, the removed rim-hook cell set `μ.rimHookCells x` is empty. -/
@[simp, grind =]
theorem rimHookCells_of_notMem {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∉ μ) :
    μ.rimHookCells x = ∅ :=
  ite_eq_right hx

-- Not `@[simp]`: `simp` already proves this via `rimHookCells_of_notMem` and `notMem_bot`.
/-- The removed rim-hook cell set of the empty Young diagram `⊥` is empty for every `x`. -/
@[grind =]
theorem rimHookCells_bot (x : ℕ × ℕ) : (⊥ : YoungDiagram).rimHookCells x = ∅ :=
  rimHookCells_of_notMem (notMem_bot x)

/-- Cell membership in `μ.rimHookCells x`: `c` lies in the removed rim hook if and only if
`x ∈ μ`, `c ∈ μ`, and `c ∉ μ.removeRimHook x`. -/
@[simp, grind =]
theorem mem_rimHookCells {μ : YoungDiagram} {x c : ℕ × ℕ} :
    c ∈ μ.rimHookCells x ↔ x ∈ μ ∧ c ∈ μ ∧ c ∉ μ.removeRimHook x := by
  rw [rimHookCells_def]
  by_cases hx : x ∈ μ
  · simp [hx]
  · simp [hx]

/-! ### Rim-hook validity, occupied rows, height, and cardinality -/

/-- For `x ∈ μ`, the rows met by `μ / (μ.removeRimHook x)` form the contiguous interval
`Finset.Icc x.1 (μ.colLen x.2 - 1)`. -/
@[simp, grind =]
theorem rimHookRows_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    μ.rimHookRows (μ.removeRimHook x) = Finset.Icc x.1 (μ.colLen x.2 - 1) := by
  ext i
  rw [mem_rimHookRows, rowLen_removeRimHook hx, removeRimHookRowLen_lt_rowLen_iff hx,
    Finset.mem_Icc]

/-- For `x ∈ μ`, the height of the rim hook `μ / (μ.removeRimHook x)` equals the leg length
`μ.legLength x`. -/
@[simp, grind =]
theorem rimHookHeight_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    μ.rimHookHeight (μ.removeRimHook x) = μ.legLength x := by
  rw [rimHookHeight_eq_sub (rimHookRows_removeRimHook hx), legLength_def]
  omega

/-- **Rim-hook validity of cell-indexed removal.** For every cell `x ∈ μ`, the skew shape
`μ / (μ.removeRimHook x)` is a rim hook of `μ`. -/
theorem isRimHook_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    μ.IsRimHook (μ.removeRimHook x) where
  le := μ.removeRimHook_le x
  ne := fun hEq ↦ by
    have hx_col : x.1 < μ.colLen x.2 := mem_iff_lt_colLen.mp hx
    have hlt : (μ.removeRimHook x).rowLen x.1 < μ.rowLen x.1 := by
      rw [rowLen_removeRimHook hx, removeRimHookRowLen_lt_rowLen_iff hx]
      omega
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  ordConnected := by
    have hset : {i | (μ.removeRimHook x).rowLen i < μ.rowLen i} =
        Set.Icc x.1 (μ.colLen x.2 - 1) := by
      ext i
      simp only [Set.mem_ofPred_eq, rowLen_removeRimHook hx,
        removeRimHookRowLen_lt_rowLen_iff hx, Set.mem_Icc]
    rw [hset]
    exact Set.ordConnected_Icc
  rowLen_succ := fun i hi hi' ↦ by
    rw [rowLen_removeRimHook hx, removeRimHookRowLen_lt_rowLen_iff hx] at hi hi'
    have h_in : x.2 < μ.rowLen (i + 1) :=
      mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : i + 1 < μ.colLen x.2))
    rw [rowLen_removeRimHook hx, removeRimHookRowLen_def]
    split_ifs <;> omega

/-- **Additive hook-length cardinality formula.** For `x ∈ μ`, removing the rim hook indexed by `x`
decreases the diagram size by `μ.hookLength x`: `(μ.removeRimHook x).card + μ.hookLength x =
μ.card`. -/
@[simp, grind =]
theorem card_removeRimHook_add_hookLength {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    (μ.removeRimHook x).card + μ.hookLength x = μ.card := by
  have hx_col : x.1 < μ.colLen x.2 := mem_iff_lt_colLen.mp hx
  have hx_row : x.2 < μ.rowLen x.1 := mem_iff_lt_rowLen.mp hx
  have hcard := (isRimHook_removeRimHook hx).card_add_rowLen (rimHookRows_removeRimHook hx)
  have hbot : (μ.removeRimHook x).rowLen (μ.colLen x.2 - 1) = x.2 := by
    rw [rowLen_removeRimHook hx, removeRimHookRowLen_def]
    split_ifs <;> omega
  rw [hbot] at hcard
  rw [hookLength_def, armLength_def, legLength_def]
  omega

/-- **Rim-hook cardinality equals hook length.** For `x ∈ μ`, the removed rim-hook cell set
`μ.rimHookCells x` has cardinality `μ.hookLength x`. -/
@[simp, grind =]
theorem card_rimHookCells_eq_hookLength {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    (μ.rimHookCells x).card = μ.hookLength x := by
  have hsub : (μ.removeRimHook x).cells ⊆ μ.cells := cells_subset_iff.mpr (μ.removeRimHook_le x)
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hcard := card_removeRimHook_add_hookLength hx
  rw [YoungDiagram.card, YoungDiagram.card] at hcard
  rw [rimHookCells_def, ite_eq_left hx]
  omega

/-! ### Explicit choice-free Hook–Ribbon Bijection -/

private theorem rimHookRows_eq_Icc_min'_max' {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    μ.rimHookRows ν =
      Finset.Icc ((μ.rimHookRows ν).min' h.rimHookRows_nonempty)
        ((μ.rimHookRows ν).max' h.rimHookRows_nonempty) := by
  obtain ⟨a, b, hab, hIcc⟩ := h.exists_rimHookRows_eq_Icc
  rw [(Finset.min'_eq_iff _ _ a).mpr (by simp +contextual [hIcc, hab]),
    (Finset.max'_eq_iff _ _ b).mpr (by simp +contextual [hIcc, hab]), hIcc]

/-- For any rim hook `μ / ν`, the grid point `(a, ν.rowLen b)` built from the minimum `a` and
maximum `b` of `μ.rimHookRows ν` belongs to `μ`. -/
theorem rimHookTopLeftCell_mem {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    ((μ.rimHookRows ν).min' h.rimHookRows_nonempty,
      ν.rowLen ((μ.rimHookRows ν).max' h.rimHookRows_nonempty)) ∈ μ := by
  set hne := h.rimHookRows_nonempty
  set a := (μ.rimHookRows ν).min' hne
  set b := (μ.rimHookRows ν).max' hne
  have hab : a ≤ b := Finset.min'_le _ _ ((μ.rimHookRows ν).max'_mem hne)
  have hb : ν.rowLen b < μ.rowLen b := mem_rimHookRows.mp ((μ.rimHookRows ν).max'_mem hne)
  exact mem_iff_lt_rowLen.mpr (hb.trans_le (μ.rowLen_anti a b hab))

/-- **Inverse map of the Hook–Ribbon Bijection.** To a rim-hook subdiagram `ν` of `μ` (`h :
μ.IsRimHook ν`) this associates the cell `(a, ν.rowLen b) ∈ μ.cells`, where `a` and `b` are the
minimum and maximum row indices in `μ.rimHookRows ν`. -/
def rimHookTopLeftCell {μ ν : YoungDiagram} (h : μ.IsRimHook ν) : μ.cells :=
  ⟨((μ.rimHookRows ν).min' h.rimHookRows_nonempty,
    ν.rowLen ((μ.rimHookRows ν).max' h.rimHookRows_nonempty)),
    (mem_cells _).mpr (rimHookTopLeftCell_mem h)⟩

/-- Explicit subtype formula for `YoungDiagram.rimHookTopLeftCell`. -/
theorem rimHookTopLeftCell_def {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    rimHookTopLeftCell h =
      ⟨((μ.rimHookRows ν).min' h.rimHookRows_nonempty,
        ν.rowLen ((μ.rimHookRows ν).max' h.rimHookRows_nonempty)),
        (mem_cells _).mpr (rimHookTopLeftCell_mem h)⟩ :=
  (rfl)

/-- Coercion of `YoungDiagram.rimHookTopLeftCell` to `ℕ × ℕ` as
`((μ.rimHookRows ν).min' _, ν.rowLen ((μ.rimHookRows ν).max' _))`. -/
@[grind =]
theorem rimHookTopLeftCell_coe {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    (rimHookTopLeftCell h : ℕ × ℕ) =
      ((μ.rimHookRows ν).min' h.rimHookRows_nonempty,
        ν.rowLen ((μ.rimHookRows ν).max' h.rimHookRows_nonempty)) :=
  (rfl)

/-- Removing the rim hook indexed by `rimHookTopLeftCell h` recovers `ν`. -/
@[simp, grind =]
theorem removeRimHook_rimHookTopLeftCell {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    μ.removeRimHook (rimHookTopLeftCell h) = ν := by
  set hne := h.rimHookRows_nonempty
  set a := (μ.rimHookRows ν).min' hne
  set b := (μ.rimHookRows ν).max' hne
  set c := ν.rowLen b
  have hab_eq : μ.rimHookRows ν = Finset.Icc a b := rimHookRows_eq_Icc_min'_max' h
  have hab : a ≤ b := h.le_of_rimHookRows_eq_Icc hab_eq
  have hx : (a, c) ∈ μ := rimHookTopLeftCell_mem h
  have hbc : c < μ.rowLen b := rowLen_lt_of_rimHookRows_eq_Icc hab_eq hab le_rfl
  have hcol_lb : b + 1 ≤ μ.colLen c := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hbc)
  have hb1_not : b + 1 ∉ μ.rimHookRows ν := by
    rw [hab_eq, Finset.mem_Icc]
    omega
  have hb1_eq : ν.rowLen (b + 1) = μ.rowLen (b + 1) :=
    rowLen_eq_of_notMem_rimHookRows h.le hb1_not
  have hb1_le : μ.rowLen (b + 1) ≤ c := by
    rw [← hb1_eq]
    exact ν.rowLen_anti b (b + 1) (Nat.le_succ b)
  have hcol_ub : μ.colLen c ≤ b + 1 :=
    not_lt.mp fun hlt ↦ (not_lt.mpr hb1_le) (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt))
  have hcol : μ.colLen c = b + 1 := le_antisymm hcol_ub hcol_lb
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rimHookTopLeftCell_coe, rowLen_removeRimHook hx, removeRimHookRowLen_def]
  dsimp only
  rw [hcol]
  rcases lt_or_ge i a with hia | hai
  · rw [ite_eq_left hia]
    exact (rowLen_eq_of_notMem_rimHookRows h.le (by rw [hab_eq, Finset.mem_Icc]; omega)).symm
  · rw [ite_eq_right (by omega : ¬ i < a)]
    rcases lt_trichotomy i b with hib | hi_eq | hbi
    · rw [ite_eq_left (by omega : i + 1 < b + 1)]
      have hstep := h.rowLen_succ i (rowLen_lt_of_rimHookRows_eq_Icc hab_eq hai hib.le)
        (rowLen_lt_of_rimHookRows_eq_Icc hab_eq (by omega) hib)
      omega
    · subst hi_eq
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    · rw [ite_eq_right (by omega : ¬ i + 1 < b + 1), ite_eq_right (by omega : i + 1 ≠ b + 1)]
      exact (rowLen_eq_of_notMem_rimHookRows h.le (by rw [hab_eq, Finset.mem_Icc]; omega)).symm

/-- Reading the top-left hook cell back off `μ.removeRimHook x` recovers `x` for every `x ∈ μ`. -/
@[simp, grind =]
theorem rimHookTopLeftCell_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    (rimHookTopLeftCell (isRimHook_removeRimHook hx) : ℕ × ℕ) = x := by
  have hx_col : x.1 < μ.colLen x.2 := mem_iff_lt_colLen.mp hx
  have hle : x.1 ≤ μ.colLen x.2 - 1 := by omega
  have hrows := rimHookRows_removeRimHook hx
  set hne := (isRimHook_removeRimHook hx).rimHookRows_nonempty
  have hmin : (μ.rimHookRows (μ.removeRimHook x)).min' hne = x.1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.min'_le _ _ ?_
      rw [hrows, Finset.mem_Icc]
      exact ⟨le_rfl, hle⟩
    · have hmem : (μ.rimHookRows (μ.removeRimHook x)).min' hne ∈
          Finset.Icc x.1 (μ.colLen x.2 - 1) :=
        hrows ▸ (μ.rimHookRows (μ.removeRimHook x)).min'_mem hne
      exact (Finset.mem_Icc.mp hmem).1
  have hmax : (μ.rimHookRows (μ.removeRimHook x)).max' hne = μ.colLen x.2 - 1 := by
    refine le_antisymm ?_ ?_
    · have hmem : (μ.rimHookRows (μ.removeRimHook x)).max' hne ∈
          Finset.Icc x.1 (μ.colLen x.2 - 1) :=
        hrows ▸ (μ.rimHookRows (μ.removeRimHook x)).max'_mem hne
      exact (Finset.mem_Icc.mp hmem).2
    · refine Finset.le_max' _ _ ?_
      rw [hrows, Finset.mem_Icc]
      exact ⟨hle, le_rfl⟩
  rw [rimHookTopLeftCell_coe, hmin, hmax, rowLen_removeRimHook hx, removeRimHookRowLen_def]
  ext
  · rfl
  · dsimp only
    split_ifs <;> omega

/-- **The Hook–Ribbon Bijection.** Explicit choice-free equivalence between the cells of a Young
diagram `μ` and the rim-hook subdiagrams `{ν : YoungDiagram // μ.IsRimHook ν}`, pairing `x ∈ μ`
with `μ.removeRimHook x` and `ν` with `rimHookTopLeftCell`. -/
def cellsEquivRimHook (μ : YoungDiagram) : μ.cells ≃ {ν : YoungDiagram // μ.IsRimHook ν} where
  toFun x := ⟨μ.removeRimHook x.val, isRimHook_removeRimHook ((mem_cells _).mp x.property)⟩
  invFun ν := rimHookTopLeftCell ν.property
  left_inv x := Subtype.ext (rimHookTopLeftCell_removeRimHook ((mem_cells _).mp x.property))
  right_inv ν := Subtype.ext (removeRimHook_rimHookTopLeftCell ν.property)

/-- Forward evaluation of `YoungDiagram.cellsEquivRimHook`: sending `x ∈ μ.cells` yields the
rim-hook subdiagram `μ.removeRimHook x.1`. -/
@[simp, grind =]
theorem cellsEquivRimHook_apply (μ : YoungDiagram) (x : μ.cells) :
    (μ.cellsEquivRimHook x : YoungDiagram) = μ.removeRimHook x.val :=
  (rfl)

/-- Inverse evaluation of `YoungDiagram.cellsEquivRimHook`: sending a rim-hook subdiagram `ν`
recovers its top-left hook cell `rimHookTopLeftCell ν.2`. -/
@[simp, grind =]
theorem cellsEquivRimHook_symm_apply (μ : YoungDiagram) (ν : {ν : YoungDiagram // μ.IsRimHook ν}) :
    μ.cellsEquivRimHook.symm ν = rimHookTopLeftCell ν.property :=
  (rfl)

/-! ### Finite enumeration of rim-hook subdiagrams and size-filtered bijection -/

/-- Cell-indexed rim-hook removal is injective on `μ.cells`. -/
theorem injOn_removeRimHook (μ : YoungDiagram) :
    Set.InjOn μ.removeRimHook (μ.cells : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  have heq : μ.cellsEquivRimHook ⟨x, hx⟩ = μ.cellsEquivRimHook ⟨y, hy⟩ := Subtype.ext hxy
  exact congrArg Subtype.val (μ.cellsEquivRimHook.injective heq)

/-- The finite set of all rim-hook subdiagrams of `μ`, realized without `DecidableEq` by mapping
`μ.cells.attach` along the injective map `x ↦ μ.removeRimHook x.1`. -/
def rimHookSubdiagrams (μ : YoungDiagram) : Finset YoungDiagram :=
  μ.cells.attach.map
    ⟨fun x ↦ μ.removeRimHook x.val,
      fun x y hxy ↦ Subtype.ext (μ.injOn_removeRimHook x.property y.property hxy)⟩

/-- Explicit `Finset.map` formula for `YoungDiagram.rimHookSubdiagrams`. -/
theorem rimHookSubdiagrams_def (μ : YoungDiagram) :
    μ.rimHookSubdiagrams =
      μ.cells.attach.map
        ⟨fun x ↦ μ.removeRimHook x.val,
          fun x y hxy ↦ Subtype.ext (μ.injOn_removeRimHook x.property y.property hxy)⟩ :=
  (rfl)

/-- Under `DecidableEq YoungDiagram`, `μ.rimHookSubdiagrams` coincides with
`μ.cells.image μ.removeRimHook`. -/
theorem rimHookSubdiagrams_eq_image [DecidableEq YoungDiagram] (μ : YoungDiagram) :
    μ.rimHookSubdiagrams = μ.cells.image μ.removeRimHook := by
  ext ν
  simp [rimHookSubdiagrams_def]

/-- The empty Young diagram `⊥` has no rim-hook subdiagrams. -/
@[simp, grind =]
theorem rimHookSubdiagrams_bot : (⊥ : YoungDiagram).rimHookSubdiagrams = ∅ := by
  simp [rimHookSubdiagrams_def]

/-- A diagram `ν` belongs to `μ.rimHookSubdiagrams` if and only if `μ.IsRimHook ν`. -/
@[simp, grind =]
theorem mem_rimHookSubdiagrams {μ ν : YoungDiagram} :
    ν ∈ μ.rimHookSubdiagrams ↔ μ.IsRimHook ν := by
  rw [rimHookSubdiagrams_def, Finset.mem_map]
  refine ⟨?_, fun h ↦ ⟨rimHookTopLeftCell h, Finset.mem_attach _ _,
    removeRimHook_rimHookTopLeftCell h⟩⟩
  rintro ⟨x, -, rfl⟩
  exact isRimHook_removeRimHook ((mem_cells _).mp x.property)

/-- Every Young diagram `μ` has `μ.card` rim-hook subdiagrams. -/
@[simp, grind =]
theorem card_rimHookSubdiagrams (μ : YoungDiagram) : μ.rimHookSubdiagrams.card = μ.card := by
  rw [rimHookSubdiagrams_def, Finset.card_map, Finset.card_attach, ← YoungDiagram.card]

/-- **Size-filtered Hook–Ribbon Bijection.** For every `q : ℕ`, restricting `μ.removeRimHook`
establishes an explicit equivalence between cells of `μ` of hook length `q` and rim-hook
subdiagrams `ν ∈ μ.rimHookSubdiagrams` satisfying `ν.card + q = μ.card`. -/
def cellsHookLengthEquivRimHook (μ : YoungDiagram) (q : ℕ) :
    {x ∈ μ.cells | μ.hookLength x = q} ≃
      {ν ∈ μ.rimHookSubdiagrams | ν.card + q = μ.card} where
  toFun x :=
    ⟨μ.removeRimHook x.val, by
      obtain ⟨hx, hq⟩ := Finset.mem_filter.mp x.property
      have hcard := card_removeRimHook_add_hookLength ((mem_cells _).mp hx)
      exact Finset.mem_filter.mpr ⟨mem_rimHookSubdiagrams.mpr
        (isRimHook_removeRimHook ((mem_cells _).mp hx)), by omega⟩⟩
  invFun ν :=
    let hrim : μ.IsRimHook ν.val := mem_rimHookSubdiagrams.mp (Finset.mem_filter.mp ν.property).1
    ⟨(rimHookTopLeftCell hrim).val, by
      refine Finset.mem_filter.mpr ⟨(rimHookTopLeftCell hrim).property, ?_⟩
      have hcard := card_removeRimHook_add_hookLength
        ((mem_cells _).mp (rimHookTopLeftCell hrim).property)
      rw [removeRimHook_rimHookTopLeftCell hrim] at hcard
      have hνq := (Finset.mem_filter.mp ν.property).2
      omega⟩
  left_inv x := Subtype.ext
    (rimHookTopLeftCell_removeRimHook ((mem_cells _).mp (Finset.mem_filter.mp x.property).1))
  right_inv ν := Subtype.ext
    (removeRimHook_rimHookTopLeftCell (mem_rimHookSubdiagrams.mp
      (Finset.mem_filter.mp ν.property).1))

/-- Forward evaluation of `YoungDiagram.cellsHookLengthEquivRimHook`: sending a cell `x` of hook
length `q` yields the rim-hook subdiagram `μ.removeRimHook x.1`. -/
@[simp, grind =]
theorem cellsHookLengthEquivRimHook_apply (μ : YoungDiagram) (q : ℕ)
    (x : {x ∈ μ.cells | μ.hookLength x = q}) :
    (μ.cellsHookLengthEquivRimHook q x : YoungDiagram) = μ.removeRimHook x.val :=
  (rfl)

/-- Inverse evaluation of `YoungDiagram.cellsHookLengthEquivRimHook`: sending a rim-hook subdiagram
`ν` of codimension `q` recovers its top-left hook cell. -/
@[simp, grind =]
theorem cellsHookLengthEquivRimHook_symm_apply (μ : YoungDiagram) (q : ℕ)
    (ν : {ν ∈ μ.rimHookSubdiagrams | ν.card + q = μ.card}) :
    ((μ.cellsHookLengthEquivRimHook q).symm ν : ℕ × ℕ) =
      (rimHookTopLeftCell (mem_rimHookSubdiagrams.mp (Finset.mem_filter.mp ν.property).1) : ℕ × ℕ)
        :=
  (rfl)

/-- **Hook-length multiplicity equals rim-hook multiplicity.** For every `q : ℕ`, the number of
rim-hook subdiagrams `ν` of `μ` with `ν.card + q = μ.card` equals the number of cells of `μ` of
hook length `q`. -/
theorem card_filter_rimHookSubdiagrams_eq_card_filter_hookLength (μ : YoungDiagram) (q : ℕ) :
    ({ν ∈ μ.rimHookSubdiagrams | ν.card + q = μ.card}).card =
      ({x ∈ μ.cells | μ.hookLength x = q}).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (μ.cellsHookLengthEquivRimHook q).symm

/-- A Young diagram `μ` admits a rim hook of size `q` if and only if `μ` contains a cell of hook
length `q`. -/
theorem exists_isRimHook_card_add_iff_exists_hookLength (μ : YoungDiagram) (q : ℕ) :
    (∃ ν, μ.IsRimHook ν ∧ ν.card + q = μ.card) ↔ ∃ x ∈ μ, μ.hookLength x = q := by
  have hcard := μ.card_filter_rimHookSubdiagrams_eq_card_filter_hookLength q
  have hpos : ({ν ∈ μ.rimHookSubdiagrams | ν.card + q = μ.card}).Nonempty ↔
      ({x ∈ μ.cells | μ.hookLength x = q}).Nonempty := by
    rw [← Finset.card_pos, hcard, Finset.card_pos]
  simpa [Finset.Nonempty] using hpos

/-! ### Corner specialization and non-vacuity witnesses -/

/-- At a corner `x` of `μ`, `μ.removeRimHook x` coincides with single-cell corner erasure
`μ.erase x`. -/
theorem IsCorner.removeRimHook_eq_erase {μ : YoungDiagram} {x : ℕ × ℕ} (hc : μ.IsCorner x) :
    μ.removeRimHook x = μ.erase x := by
  have hrow := hc.rowLen_eq_snd_add_one
  have hcol := hc.colLen_eq_fst_add_one
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_removeRimHook hc.mem, hc.rowLen_erase, removeRimHookRowLen_def]
  rcases lt_trichotomy i x.1 with hlt | rfl | hgt
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- At a corner `x` of `μ`, the removed rim-hook cell set is the singleton `{x}`. -/
@[simp, grind =]
theorem IsCorner.rimHookCells_eq_singleton {μ : YoungDiagram} {x : ℕ × ℕ} (hc : μ.IsCorner x) :
    μ.rimHookCells x = {x} := by
  rw [rimHookCells_def, ite_eq_left hc.mem, hc.removeRimHook_eq_erase, hc.cells_erase]
  ext d
  simp only [Finset.mem_sdiff, Finset.mem_erase, mem_cells, Finset.mem_singleton]
  exact ⟨fun ⟨hd, hnot⟩ ↦ by by_contra hne; exact hnot ⟨hne, hd⟩,
    fun h ↦ by subst h; exact ⟨hc.mem, fun ⟨hne, _⟩ ↦ hne rfl⟩⟩

private theorem colLen_rowLen_singletonSecondRow_one :
    let μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
    μ.colLen 0 = 2 ∧ μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 1 := by
  refine ⟨?_, ?_, rowLen_ofPartition_singletonSecondRow_one 1⟩
  · rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  · rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rfl

/-- Positive multi-cell rim-hook witness: on the three-box hook diagram `(2, 1)`, the empty
subdiagram `⊥` is a rim-hook subdiagram (obtained by removing the root hook at `(0, 0)`). -/
theorem isRimHook_singletonSecondRow_one_bot :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).IsRimHook ⊥ := by
  set μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  obtain ⟨hcol0, hrow0, hrow1⟩ : μ.colLen 0 = 2 ∧ μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 1 :=
    colLen_rowLen_singletonSecondRow_one
  have h00 : (0, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
  have hrem : μ.removeRimHook (0, 0) = ⊥ := by
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_removeRimHook h00, removeRimHookRowLen_def, rowLen_bot]
    dsimp only
    rcases i with _ | _ | i
    · rw [hcol0, hrow1]; decide
    · rw [hcol0]; decide
    · rw [hcol0]
      split_ifs
      · omega
      · omega
      · omega
      · exact rowLen_eq_zero_iff.mpr (by omega)
  exact hrem ▸ isRimHook_removeRimHook h00

/-- Negative rim-hook witness on a nonempty strict subdiagram: `(1) < (2, 1)`, yet `(2, 1) / (1)`
is not a rim hook because its skew cell set `{(0, 1), (1, 0)}` is disconnected. -/
theorem not_isRimHook_singletonSecondRow_one_indiscrete_one :
    ofPartition (Nat.Partition.indiscrete 1) <
        ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1) ∧
      ¬ (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).IsRimHook
          (ofPartition (Nat.Partition.indiscrete 1)) := by
  set μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  set ν := ofPartition (Nat.Partition.indiscrete 1)
  obtain ⟨_, hrowμ0, hrowμ1⟩ : μ.colLen 0 = 2 ∧ μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 1 :=
    colLen_rowLen_singletonSecondRow_one
  have hcolν : ν.colLen 0 ≤ 1 := colLen_ofPartition_indiscrete_le_one 1
  have hrowν0 : ν.rowLen 0 = 1 := by
    rw [← card_eq_rowLen_of_colLen_le_one hcolν, card_ofPartition]
  have hrowν1 : ν.rowLen 1 = 0 := rowLen_eq_zero_iff.mpr hcolν
  have hle : ν ≤ μ := by
    refine le_of_forall_rowLen_le fun i ↦ ?_
    rcases i with _ | i
    · omega
    · rw [rowLen_eq_zero_iff.mpr (hcolν.trans (by omega : 1 ≤ i + 1))]
      exact Nat.zero_le _
  refine ⟨lt_of_le_of_ne hle (fun hEq ↦ by have := congrArg (fun d ↦ d.rowLen 0) hEq; omega),
    fun hrim ↦ ?_⟩
  have hstep := hrim.rowLen_succ 0 (by omega) (by change ν.rowLen 1 < μ.rowLen 1; omega)
  change μ.rowLen 1 = ν.rowLen 0 + 1 at hstep
  omega

end YoungDiagram
