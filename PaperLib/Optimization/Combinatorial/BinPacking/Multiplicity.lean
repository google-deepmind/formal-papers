module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Find

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic

/-!
# One-Dimensional Bin Packing and Multi-Type Multiplicity Bin Packing

Reusable discrete optimization infrastructure for one-dimensional bin packing over `ℕ`,
covering both explicit item-list packings (`IsListBinPacking`, `minListBins`) and aggregated
multi-type multiplicity packings (`multiBinLoad`, `IsMultiBinPacking`, `minMultiBins`):

1. **List-based 1D bin packing**: `IsListBinPacking L items bins` asserts that every bin is
   nonempty, has item sum at most `L`, and that `bins.flatten` is a permutation of `items`. We
   establish characterization, empty/singleton/cons/concatenation rules, permutation invariance in
   both items and bins, capacity monotonicity, and the exact feasibility criterion
   `∀ x ∈ items, x ≤ L`.
2. **Aggregate volume relaxation and `minListBins`**: total item sum satisfies
   `items.sum ≤ bins.length * L`, yielding the continuous ceiling lower bound
   `(items.sum + L - 1) / L ≤ bins.length` for `0 < L`, together with the guarded minimum bin count
   `minListBins L items` and its specification, optimality, permutation invariance, capacity
   antitonicity, and volume lower bounds.
3. **Strict integrality / aggregation gap witnesses**:
   - Homogeneous witness (`L = 3`, `items = [2, 2, 2]`): total volume `6 = 2 * 3` has ceiling lower
     bound `2`, whereas `minListBins 3 [2, 2, 2] = 3`.
   - Heterogeneous two-size witness (`L = 6`, `items = [3, 4, 4]`): total volume `11 ≤ 2 * 6` has
     ceiling lower bound `2`, whereas `minListBins 6 [3, 4, 4] = 3`.
4. **Multi-type multiplicity bin packing**: for a finite item-type alphabet `M` with lengths
   `ℓ : M → ℕ` and demands `q : M → ℕ`, we define bin load `multiBinLoad ℓ b = ∑ m, ℓ m * b m`,
   feasibility `IsMultiBinPacking L ℓ q bins`, minimum bin count `minMultiBins L ℓ q`, the
   aggregate volume bound `(∑ m, ℓ m * q m) ≤ bins.length * L`, the feasibility characterization
   `∀ m, 0 < q m → ℓ m ≤ L`, and exact closed-form single-type feasibility and optimality via
   `⌈q m₀ / ⌊L / ℓ m₀⌋⌉` bins.

All declarations are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.IsListBinPacking`: validity predicate for list-based 1D bin packings.
- `PaperLib.Optimization.minListBins`: minimum number of capacity-`L` bins for a list instance.
- `PaperLib.Optimization.singleTypeMultiPacking`: canonical optimal single-type packing.
- `PaperLib.Optimization.multiBinLoad`: total item-size load of a multiplicity bin pattern.
- `PaperLib.Optimization.IsMultiBinPacking`: validity predicate for multi-type bin packings.
- `PaperLib.Optimization.minMultiBins`: minimum capacity-`L` bin count for multi-type demand.

## Main results

- **List-based 1D bin packing**: `PaperLib.Optimization.isListBinPacking_def`,
  `PaperLib.Optimization.isListBinPacking_iff`, `PaperLib.Optimization.isListBinPacking_nil`,
  `PaperLib.Optimization.isListBinPacking_nil_left_iff`,
  `PaperLib.Optimization.isListBinPacking_nil_right_iff`,
  `PaperLib.Optimization.isListBinPacking_singleton_bin`,
  `PaperLib.Optimization.isListBinPacking_singleton_iff`,
  `PaperLib.Optimization.IsListBinPacking.cons_bin`,
  `PaperLib.Optimization.IsListBinPacking.cons_singleton`,
  `PaperLib.Optimization.isListBinPacking_map_singleton`,
  `PaperLib.Optimization.IsListBinPacking.perm`,
  `PaperLib.Optimization.IsListBinPacking.perm_items`,
  `PaperLib.Optimization.IsListBinPacking.perm_bins`,
  `PaperLib.Optimization.IsListBinPacking.append`,
  `PaperLib.Optimization.IsListBinPacking.mono_capacity`,
  `PaperLib.Optimization.exists_isListBinPacking_iff`.
- **Volume lower bounds and `minListBins`**:
  `PaperLib.Optimization.IsListBinPacking.sum_le_length_mul`,
  `PaperLib.Optimization.IsListBinPacking.ceilDiv_le_length`,
  `PaperLib.Optimization.minListBins_def`, `PaperLib.Optimization.minListBins_spec`,
  `PaperLib.Optimization.minListBins_le_length`, `PaperLib.Optimization.minListBins_perm`,
  `PaperLib.Optimization.minListBins_anti_capacity`,
  `PaperLib.Optimization.sum_le_minListBins_mul`,
  `PaperLib.Optimization.ceilDiv_le_minListBins`.
- **Integrality gap witnesses**: `PaperLib.Optimization.minListBins_three_two_two_two`,
  `PaperLib.Optimization.ceilDiv_lt_minListBins_homogeneous`,
  `PaperLib.Optimization.minListBins_six_three_four_four`,
  `PaperLib.Optimization.ceilDiv_lt_minListBins_heterogeneous`.
- **Multi-type multiplicity bin packing**: `PaperLib.Optimization.multiBinLoad_def`,
  `PaperLib.Optimization.multiBinLoad_apply`, `PaperLib.Optimization.isMultiBinPacking_def`,
  `PaperLib.Optimization.isMultiBinPacking_iff`,
  `PaperLib.Optimization.IsMultiBinPacking.totalLoad_le_length_mul`,
  `PaperLib.Optimization.IsMultiBinPacking.ceilDiv_totalLoad_le_length`,
  `PaperLib.Optimization.exists_isMultiBinPacking_iff`,
  `PaperLib.Optimization.minMultiBins_def`, `PaperLib.Optimization.minMultiBins_spec`,
  `PaperLib.Optimization.minMultiBins_le_length`,
  `PaperLib.Optimization.totalLoad_le_minMultiBins_mul`,
  `PaperLib.Optimization.IsMultiBinPacking.single_type_ceilDiv_le_length`,
  `PaperLib.Optimization.isMultiBinPacking_singleTypeMultiPacking`,
  `PaperLib.Optimization.length_singleTypeMultiPacking`,
  `PaperLib.Optimization.minMultiBins_eq_of_single_type`.

## References

- M. R. Garey, R. L. Graham, and D. S. Johnson, *Resource constrained scheduling as generalized
  bin packing*, Journal of Combinatorial Theory, Series A (1976),
  doi:10.1016/0097-3165(76)90001-7.
- W. Fernandez de la Vega and G. S. Lueker, *Bin packing can be solved within 1 + ε in linear
  time*, Combinatorica (1981), doi:10.1007/bf02579456.
- P. H. Vance, C. Barnhart, E. L. Johnson, and G. L. Nemhauser, *Solving binary cutting stock
  problems by column generation and branch-and-bound*, Computational Optimization and
  Applications (1994), doi:10.1007/bf01300970.
* Louis Bouvier, Guillaume Dalle, Axel Parmentier, Thibaut Vidal, *Solving a Continent-Scale
  Inventory Routing Problem at Renault*, arXiv:2209.00412 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. List-based one-dimensional bin packing -/

section ListBinPacking

/-- `IsListBinPacking L items bins` states that `bins` is a valid one-dimensional bin packing of the
item-size list `items` into nonempty bins of capacity `L : ℕ`: every bin `b ∈ bins` is nonempty,
has sum `b.sum ≤ L`, and flattening `bins` yields a permutation of `items`. -/
@[expose] def IsListBinPacking (L : ℕ) (items : List ℕ) (bins : List (List ℕ)) : Prop :=
  (∀ b ∈ bins, b ≠ []) ∧ (∀ b ∈ bins, b.sum ≤ L) ∧ bins.flatten.Perm items

/-- Definitional unfolding lemma for `IsListBinPacking`. -/
theorem isListBinPacking_def (L : ℕ) (items : List ℕ) (bins : List (List ℕ)) :
    IsListBinPacking L items bins =
      ((∀ b ∈ bins, b ≠ []) ∧ (∀ b ∈ bins, b.sum ≤ L) ∧ bins.flatten.Perm items) :=
  rfl

/-- Equivalence characterizing `IsListBinPacking L items bins`. -/
@[grind =]
theorem isListBinPacking_iff {L : ℕ} {items : List ℕ} {bins : List (List ℕ)} :
    IsListBinPacking L items bins ↔
      (∀ b ∈ bins, b ≠ []) ∧ (∀ b ∈ bins, b.sum ≤ L) ∧ bins.flatten.Perm items :=
  Iff.rfl

/-- Every bin in a valid bin packing is nonempty. -/
theorem IsListBinPacking.ne_nil {L : ℕ} {items : List ℕ} {bins : List (List ℕ)} {b : List ℕ}
    (h : IsListBinPacking L items bins) (hb : b ∈ bins) : b ≠ [] :=
  h.1 b hb

/-- Every bin in a valid bin packing respects the capacity `L`. -/
theorem IsListBinPacking.sum_le {L : ℕ} {items : List ℕ} {bins : List (List ℕ)} {b : List ℕ}
    (h : IsListBinPacking L items bins) (hb : b ∈ bins) : b.sum ≤ L :=
  h.2.1 b hb

/-- Flattening a valid bin packing yields a permutation of the input items. -/
theorem IsListBinPacking.perm_flatten {L : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) : bins.flatten.Perm items :=
  h.2.2

/-- The total sum across all bins in a valid packing equals `items.sum`. -/
theorem IsListBinPacking.flatten_sum_eq {L : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) : bins.flatten.sum = items.sum :=
  h.perm_flatten.sum_eq

private lemma nat_le_sum_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · omega
    · have := ih hys
      omega

private lemma length_le_sum_map_length {bins : List (List ℕ)} (h : ∀ b ∈ bins, b ≠ []) :
    bins.length ≤ (bins.map List.length).sum := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    have hb : 1 ≤ b.length := List.length_pos_iff.mpr (h b List.mem_cons_self)
    have hbs : bs.length ≤ (bs.map List.length).sum :=
      ih (fun b' hb' ↦ h b' (List.mem_cons_of_mem b hb'))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Every packed item has size at most the bin capacity `L`. -/
theorem IsListBinPacking.item_le {L x : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) (hx : x ∈ items) : x ≤ L := by
  have hx_flat : x ∈ bins.flatten := h.perm_flatten.mem_iff.mpr hx
  rcases List.mem_flatten.mp hx_flat with ⟨b, hb, hxb⟩
  exact le_trans (nat_le_sum_of_mem hxb) (h.sum_le hb)

/-- Because every bin is nonempty, a valid bin packing uses at most `items.length` bins. -/
theorem IsListBinPacking.length_le_length {L : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) : bins.length ≤ items.length := by
  rw [← h.perm_flatten.length_eq, List.length_flatten]
  exact length_le_sum_map_length h.1

/-- The empty bin list is a valid packing of the empty item list for any capacity `L`. -/
theorem isListBinPacking_nil (L : ℕ) : IsListBinPacking L [] [] := by
  simp [isListBinPacking_iff]

/-- Packing the empty item list `[]` is valid if and only if `bins = []`. -/
theorem isListBinPacking_nil_left_iff {L : ℕ} {bins : List (List ℕ)} :
    IsListBinPacking L [] bins ↔ bins = [] := by
  constructor
  · intro h
    cases bins with
    | nil => rfl
    | cons b bs =>
      have hb_ne : b ≠ [] := h.ne_nil List.mem_cons_self
      rcases List.exists_mem_of_ne_nil b hb_ne with ⟨x, hxb⟩
      have hflat : (b :: bs).flatten = [] := h.perm_flatten.symm.nil_eq.symm
      have hx_flat : x ∈ (b :: bs).flatten := List.mem_flatten.mpr ⟨b, List.mem_cons_self, hxb⟩
      rw [hflat] at hx_flat
      simp at hx_flat
  · rintro rfl
    exact isListBinPacking_nil L

/-- Packing `items` into the empty bin list `[]` is valid if and only if `items = []`. -/
theorem isListBinPacking_nil_right_iff {L : ℕ} {items : List ℕ} :
    IsListBinPacking L items [] ↔ items = [] := by
  simp [IsListBinPacking]

/-- In a valid bin packing, the bin list is empty if and only if the item list is empty. -/
theorem IsListBinPacking.eq_nil_iff {L : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) : bins = [] ↔ items = [] := by
  constructor
  · rintro rfl
    exact isListBinPacking_nil_right_iff.mp h
  · rintro rfl
    exact isListBinPacking_nil_left_iff.mp h

/-- Packing `items` into a single bin `[b]` is valid iff `b` is nonempty, `b.sum ≤ L`, and `b` is
a permutation of `items`. -/
theorem isListBinPacking_singleton_bin {L : ℕ} {items b : List ℕ} :
    IsListBinPacking L items [b] ↔ b ≠ [] ∧ b.sum ≤ L ∧ b.Perm items := by
  simp [isListBinPacking_iff]

/-- Packing a single item `x` into `[[x]]` is valid iff `x ≤ L`. -/
theorem isListBinPacking_singleton_iff {L x : ℕ} :
    IsListBinPacking L [x] [[x]] ↔ x ≤ L := by
  simp [isListBinPacking_iff]

/-- Prepending a valid nonempty bin `b` with `b.sum ≤ L` extends a bin packing of `items` to a bin
packing of `b ++ items`. -/
theorem IsListBinPacking.cons_bin {L : ℕ} {items b : List ℕ} {bins : List (List ℕ)}
    (hb_ne : b ≠ []) (hb_le : b.sum ≤ L) (h : IsListBinPacking L items bins) :
    IsListBinPacking L (b ++ items) (b :: bins) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hb_ne
    · exact h.ne_nil hb'
  · intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hb_le
    · exact h.sum_le hb'
  · simpa using h.perm_flatten.append_left b

/-- Prepending a unit bin `[x]` with `x ≤ L` extends a bin packing of `items` to `x :: items`. -/
theorem IsListBinPacking.cons_singleton {L x : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (hx : x ≤ L) (h : IsListBinPacking L items bins) :
    IsListBinPacking L (x :: items) ([x] :: bins) := by
  simpa using h.cons_bin (b := [x]) (by simp) (by simpa using hx)

/-- Placing each item `x ∈ items` into its own singleton bin `[x]` forms a valid bin packing
whenever `∀ x ∈ items, x ≤ L`. -/
theorem isListBinPacking_map_singleton {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) :
    IsListBinPacking L items (items.map fun x ↦ [x]) := by
  induction items with
  | nil => exact isListBinPacking_nil L
  | cons x xs ih =>
    have hx : x ≤ L := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≤ L := fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    exact (ih hxs).cons_singleton hx

private lemma perm_flatten_of_perm {α : Type*} {l₁ l₂ : List (List α)} (hp : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction hp with
  | nil => simp
  | cons x _ ih => exact ih.append_left x
  | swap x y l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right l.flatten
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `IsListBinPacking` is invariant under permuting both the item list and the bin list. -/
theorem IsListBinPacking.perm {L : ℕ} {items₁ items₂ : List ℕ} {bins₁ bins₂ : List (List ℕ)}
    (h : IsListBinPacking L items₁ bins₁) (h_items : items₁.Perm items₂)
    (h_bins : bins₁.Perm bins₂) :
    IsListBinPacking L items₂ bins₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    exact h.ne_nil (h_bins.mem_iff.mpr hb)
  · intro b hb
    exact h.sum_le (h_bins.mem_iff.mpr hb)
  · exact (perm_flatten_of_perm h_bins.symm).trans (h.perm_flatten.trans h_items)

/-- `IsListBinPacking` is invariant under permuting the item list. -/
theorem IsListBinPacking.perm_items {L : ℕ} {items₁ items₂ : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items₁ bins) (h_items : items₁.Perm items₂) :
    IsListBinPacking L items₂ bins :=
  h.perm h_items (List.Perm.refl bins)

/-- `IsListBinPacking` is invariant under reordering bins. -/
theorem IsListBinPacking.perm_bins {L : ℕ} {items : List ℕ} {bins₁ bins₂ : List (List ℕ)}
    (h : IsListBinPacking L items bins₁) (h_bins : bins₁.Perm bins₂) :
    IsListBinPacking L items bins₂ :=
  h.perm (List.Perm.refl items) h_bins

/-- Concatenating two valid bin packings of capacity `L` yields a valid bin packing of the
concatenated item lists. -/
theorem IsListBinPacking.append {L : ℕ} {items₁ items₂ : List ℕ} {bins₁ bins₂ : List (List ℕ)}
    (h₁ : IsListBinPacking L items₁ bins₁) (h₂ : IsListBinPacking L items₂ bins₂) :
    IsListBinPacking L (items₁ ++ items₂) (bins₁ ++ bins₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h₁.ne_nil hb
    · exact h₂.ne_nil hb
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h₁.sum_le hb
    · exact h₂.sum_le hb
  · rw [List.flatten_append]
    exact h₁.perm_flatten.append h₂.perm_flatten

/-- Increasing the bin capacity preserves validity of any bin packing. -/
theorem IsListBinPacking.mono_capacity {L L' : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) (hLL' : L ≤ L') :
    IsListBinPacking L' items bins :=
  ⟨h.1, fun _ hb ↦ le_trans (h.sum_le hb) hLL', h.perm_flatten⟩

/-- A valid bin packing of `items` into bins of capacity `L` exists if and only if every item has
size at most `L`. -/
theorem exists_isListBinPacking_iff {L : ℕ} {items : List ℕ} :
    (∃ bins, IsListBinPacking L items bins) ↔ ∀ x ∈ items, x ≤ L := by
  constructor
  · intro ⟨_, h⟩ x hx
    exact h.item_le hx
  · intro h
    exact ⟨items.map fun x ↦ [x], isListBinPacking_map_singleton h⟩

end ListBinPacking

/-! ### 2. Aggregate volume relaxation and minimum bin count `minListBins` -/

section VolumeAndMinListBins

private lemma list_sum_le_length_mul {l : List ℕ} {L : ℕ} (h : ∀ x ∈ l, x ≤ L) :
    l.sum ≤ l.length * L := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ L := h x List.mem_cons_self
    have hxs : xs.sum ≤ xs.length * L := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private lemma ceilDiv_le_of_le_mul {s k L : ℕ} (hs : s ≤ k * L) (hL : 0 < L) :
    (s + L - 1) / L ≤ k := by
  rw [Nat.div_le_iff_le_mul_add_pred hL, mul_comm L k]
  omega

/-- **Aggregate volume inequality**: in any valid bin packing of `items` into `bins` of capacity
`L`, the total item size satisfies `items.sum ≤ bins.length * L`. -/
theorem IsListBinPacking.sum_le_length_mul {L : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) :
    items.sum ≤ bins.length * L := by
  rw [← h.flatten_sum_eq, List.sum_flatten]
  have hmap : ∀ s ∈ bins.map List.sum, s ≤ L := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨b, hb, rfl⟩
    exact h.sum_le hb
  simpa using list_sum_le_length_mul hmap

/-- **Continuous / ceiling volume lower bound**: for `0 < L`, every valid packing of `items` into
`bins` of capacity `L` uses at least `⌈items.sum / L⌉ = (items.sum + L - 1) / L` bins. -/
theorem IsListBinPacking.ceilDiv_le_length {L : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) (hL : 0 < L) :
    (items.sum + L - 1) / L ≤ bins.length :=
  ceilDiv_le_of_le_mul h.sum_le_length_mul hL

/-- `minListBins L items` is the minimum number of capacity-`L` bins required to pack `items` when
`∀ x ∈ items, x ≤ L`, and `0` when some item exceeds `L`. -/
@[expose] noncomputable def minListBins (L : ℕ) (items : List ℕ) : ℕ := by
  classical
  exact
    if h : ∀ x ∈ items, x ≤ L then
      Nat.find (p := fun k ↦ ∃ bins, IsListBinPacking L items bins ∧ bins.length = k)
        ⟨items.length, items.map fun x ↦ [x], isListBinPacking_map_singleton h, by simp⟩
    else 0

/-- Definitional unfolding lemma for `minListBins`. -/
theorem minListBins_def (L : ℕ) (items : List ℕ) :
    minListBins L items = by
      classical
      exact
        if h : ∀ x ∈ items, x ≤ L then
          Nat.find (p := fun k ↦ ∃ bins, IsListBinPacking L items bins ∧ bins.length = k)
            ⟨items.length, items.map fun x ↦ [x], isListBinPacking_map_singleton h, by simp⟩
        else 0 :=
  rfl

/-- When packing is infeasible (`¬ ∀ x ∈ items, x ≤ L`), `minListBins L items = 0`. -/
theorem minListBins_of_not_forall_le {L : ℕ} {items : List ℕ} (h : ¬ ∀ x ∈ items, x ≤ L) :
    minListBins L items = 0 := by
  classical
  simp [minListBins, h]

/-- When every item satisfies `x ≤ L`, there exists a valid bin packing of `items` using exactly
`minListBins L items` bins. -/
theorem minListBins_spec {L : ℕ} {items : List ℕ} (h : ∀ x ∈ items, x ≤ L) :
    ∃ bins, IsListBinPacking L items bins ∧ bins.length = minListBins L items := by
  classical
  unfold minListBins
  rw [dite_eq_left h]
  exact Nat.find_spec (p := fun k ↦ ∃ bins, IsListBinPacking L items bins ∧ bins.length = k) _

/-- `minListBins L items` is a lower bound on `bins.length` for every valid bin packing `bins`. -/
theorem minListBins_le_length {L : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (h : IsListBinPacking L items bins) :
    minListBins L items ≤ bins.length := by
  classical
  have hitems : ∀ x ∈ items, x ≤ L := fun x hx ↦ h.item_le hx
  unfold minListBins
  rw [dite_eq_left hitems]
  exact Nat.find_min' _ ⟨bins, h, rfl⟩

/-- Universal lower-bound characterization of `minListBins L items` on feasible instances. -/
theorem le_minListBins_iff {L k : ℕ} {items : List ℕ} (h : ∀ x ∈ items, x ≤ L) :
    k ≤ minListBins L items ↔ ∀ bins, IsListBinPacking L items bins → k ≤ bins.length := by
  constructor
  · intro hk bins hbins
    exact le_trans hk (minListBins_le_length hbins)
  · intro hall
    rcases minListBins_spec h with ⟨bins, hbins, hlen⟩
    exact hlen ▸ hall bins hbins

/-- Exact optimality characterization of `minListBins L items = k` on feasible instances. -/
theorem minListBins_eq_iff {L k : ℕ} {items : List ℕ} (h : ∀ x ∈ items, x ≤ L) :
    minListBins L items = k ↔
      (∃ bins, IsListBinPacking L items bins ∧ bins.length = k) ∧
        ∀ bins, IsListBinPacking L items bins → k ≤ bins.length := by
  constructor
  · rintro rfl
    exact ⟨minListBins_spec h, fun bins hbins ↦ minListBins_le_length hbins⟩
  · rintro ⟨⟨bins, hbins, rfl⟩, hall⟩
    exact le_antisymm (minListBins_le_length hbins) ((le_minListBins_iff h).mpr hall)

/-- Packing the empty item list requires zero bins. -/
@[simp]
theorem minListBins_nil (L : ℕ) : minListBins L [] = 0 :=
  le_antisymm (minListBins_le_length (isListBinPacking_nil L)) (Nat.zero_le _)

/-- On feasible instances, `minListBins L items = 0` if and only if `items = []`. -/
theorem minListBins_eq_zero_iff {L : ℕ} {items : List ℕ} (h : ∀ x ∈ items, x ≤ L) :
    minListBins L items = 0 ↔ items = [] := by
  constructor
  · intro h0
    rcases minListBins_spec h with ⟨bins, hbins, hlen⟩
    rw [h0, List.length_eq_zero_iff] at hlen
    subst hlen
    exact isListBinPacking_nil_right_iff.mp hbins
  · rintro rfl
    exact minListBins_nil L

/-- On nonempty feasible instances, `0 < minListBins L items`. -/
theorem minListBins_pos_of_ne_nil {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) (hne : items ≠ []) :
    0 < minListBins L items :=
  Nat.pos_of_ne_zero fun h0 ↦ hne ((minListBins_eq_zero_iff h).mp h0)

/-- `minListBins L items` never exceeds `items.length`. -/
theorem minListBins_le_length_items (L : ℕ) (items : List ℕ) :
    minListBins L items ≤ items.length := by
  by_cases h : ∀ x ∈ items, x ≤ L
  · simpa using minListBins_le_length (isListBinPacking_map_singleton h)
  · simp [minListBins_of_not_forall_le h]

/-- `minListBins` is invariant under permuting the input items. -/
theorem minListBins_perm {L : ℕ} {items₁ items₂ : List ℕ} (hp : items₁.Perm items₂) :
    minListBins L items₁ = minListBins L items₂ := by
  by_cases h₁ : ∀ x ∈ items₁, x ≤ L
  · have h₂ : ∀ x ∈ items₂, x ≤ L := fun x hx ↦ h₁ x (hp.mem_iff.mpr hx)
    refine le_antisymm ?_ ?_
    · rcases minListBins_spec h₂ with ⟨bins, hbins, hlen⟩
      exact hlen ▸ minListBins_le_length (hbins.perm_items hp.symm)
    · rcases minListBins_spec h₁ with ⟨bins, hbins, hlen⟩
      exact hlen ▸ minListBins_le_length (hbins.perm_items hp)
  · have h₂ : ¬ ∀ x ∈ items₂, x ≤ L := fun h₂ ↦ h₁ fun x hx ↦ h₂ x (hp.mem_iff.mp hx)
    rw [minListBins_of_not_forall_le h₁, minListBins_of_not_forall_le h₂]

/-- Increasing capacity from `L` to `L'` on a feasible instance cannot increase `minListBins`. -/
theorem minListBins_anti_capacity {L L' : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) (hLL' : L ≤ L') :
    minListBins L' items ≤ minListBins L items := by
  rcases minListBins_spec h with ⟨bins, hbins, hlen⟩
  exact hlen ▸ minListBins_le_length (hbins.mono_capacity hLL')

/-- Aggregate volume bound in terms of `minListBins`: `items.sum ≤ minListBins L items * L`. -/
theorem sum_le_minListBins_mul {L : ℕ} {items : List ℕ} (h : ∀ x ∈ items, x ≤ L) :
    items.sum ≤ minListBins L items * L := by
  rcases minListBins_spec h with ⟨bins, hbins, hlen⟩
  exact hlen ▸ hbins.sum_le_length_mul

/-- Ceiling volume lower bound on `minListBins`: for `0 < L` and `∀ x ∈ items, x ≤ L`,
`(items.sum + L - 1) / L ≤ minListBins L items`. -/
theorem ceilDiv_le_minListBins {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) (hL : 0 < L) :
    (items.sum + L - 1) / L ≤ minListBins L items :=
  ceilDiv_le_of_le_mul (sum_le_minListBins_mul h) hL

end VolumeAndMinListBins

/-! ### 3. Strict integrality / aggregation gap witnesses -/

section IntegralityGapWitnesses

/-- **Homogeneous integrality-gap witness**: for capacity `L = 3` and `items = [2, 2, 2]`, the
minimum number of bins is `3`, even though `[2, 2, 2].sum = 6 = 2 * 3`. -/
theorem minListBins_three_two_two_two : minListBins 3 [2, 2, 2] = 3 := by
  have hfeas : ∀ x ∈ ([2, 2, 2] : List ℕ), x ≤ 3 := by decide
  refine le_antisymm (minListBins_le_length_items 3 [2, 2, 2]) ((le_minListBins_iff hfeas).mpr ?_)
  intro bins hbins
  have hlen_le_one : ∀ b ∈ bins, b.length ≤ 1 := by
    intro b hb
    cases b with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hx_mem : x ∈ ([2, 2, 2] : List ℕ) :=
          hbins.perm_flatten.mem_iff.mp
            (List.mem_flatten.mpr ⟨x :: y :: ys, hb, List.mem_cons_self⟩)
        have hy_mem : y ∈ ([2, 2, 2] : List ℕ) :=
          hbins.perm_flatten.mem_iff.mp
            (List.mem_flatten.mpr
              ⟨x :: y :: ys, hb, List.mem_cons_of_mem x List.mem_cons_self⟩)
        have hx2 : x = 2 := by simpa using hx_mem
        have hy2 : y = 2 := by simpa using hy_mem
        have hsum : (x :: y :: ys).sum ≤ 3 := hbins.sum_le hb
        simp only [List.sum_cons, hx2, hy2] at hsum
        omega
  have hflat_len : bins.flatten.length = 3 := by
    simpa using hbins.perm_flatten.length_eq
  rw [List.length_flatten] at hflat_len
  have hsum_le := list_sum_le_length_mul (L := 1) (l := bins.map List.length) (by
    intro k hk
    rcases List.mem_map.mp hk with ⟨b, hb, rfl⟩
    exact hlen_le_one b hb)
  simp only [List.length_map, mul_one] at hsum_le
  omega

/-- Strict gap between the continuous ceiling bound `([2, 2, 2].sum + 3 - 1) / 3 = 2` and
`minListBins 3 [2, 2, 2] = 3` on a homogeneous instance with zero slack in `items.sum = 2 * 3`. -/
theorem ceilDiv_lt_minListBins_homogeneous :
    (([2, 2, 2] : List ℕ).sum + 3 - 1) / 3 < minListBins 3 [2, 2, 2] ∧
      ([2, 2, 2] : List ℕ).sum = 2 * 3 ∧
      (([2, 2, 2] : List ℕ).sum + 3 - 1) / 3 = 2 ∧
      minListBins 3 [2, 2, 2] = 3 := by
  rw [minListBins_three_two_two_two]
  decide

/-- **Heterogeneous two-size integrality-gap witness**: for capacity `L = 6` and
`items = [3, 4, 4]`, the minimum number of bins is `3`, even though `[3, 4, 4].sum = 11 ≤ 2 * 6`. -/
theorem minListBins_six_three_four_four : minListBins 6 [3, 4, 4] = 3 := by
  have hfeas : ∀ x ∈ ([3, 4, 4] : List ℕ), x ≤ 6 := by decide
  refine le_antisymm (minListBins_le_length_items 6 [3, 4, 4]) ((le_minListBins_iff hfeas).mpr ?_)
  intro bins hbins
  have hsum_eq : bins.flatten.sum = 11 := by
    simpa using hbins.flatten_sum_eq
  have hlen_eq : bins.flatten.length = 3 := by
    simpa using hbins.perm_flatten.length_eq
  have hitem_le_four : ∀ x ∈ bins.flatten, x ≤ 4 := by
    intro x hx
    have hx' : x ∈ ([3, 4, 4] : List ℕ) := hbins.perm_flatten.mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl <;> omega
  cases bins with
  | nil => simp at hlen_eq
  | cons b₁ bs₁ =>
    cases bs₁ with
    | nil =>
      have hb₁ : b₁.sum ≤ 6 := hbins.sum_le List.mem_cons_self
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsum_eq
      omega
    | cons b₂ bs₂ =>
      cases bs₂ with
      | nil =>
        have hb₁_ne : b₁ ≠ [] := hbins.ne_nil List.mem_cons_self
        have hb₂_ne : b₂ ≠ [] := hbins.ne_nil (List.mem_cons_of_mem b₁ List.mem_cons_self)
        have hb₁_pos : 1 ≤ b₁.length := List.length_pos_iff.mpr hb₁_ne
        have hb₂_pos : 1 ≤ b₂.length := List.length_pos_iff.mpr hb₂_ne
        have hb₁_sum : b₁.sum ≤ 6 := hbins.sum_le List.mem_cons_self
        have hb₂_sum : b₂.sum ≤ 6 := hbins.sum_le (List.mem_cons_of_mem b₁ List.mem_cons_self)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
          List.sum_append] at hlen_eq hsum_eq
        have h_one : b₁.length = 1 ∨ b₂.length = 1 := by omega
        rcases h_one with h1 | h2
        · rcases List.length_eq_one_iff.mp h1 with ⟨x, rfl⟩
          have hx4 : x ≤ 4 := hitem_le_four x (by simp)
          simp only [List.sum_singleton] at hsum_eq
          omega
        · rcases List.length_eq_one_iff.mp h2 with ⟨x, rfl⟩
          have hx4 : x ≤ 4 := hitem_le_four x (by simp)
          simp only [List.sum_singleton] at hsum_eq
          omega
      | cons b₃ bs₃ =>
        simp

/-- Strict gap between the continuous ceiling bound `([3, 4, 4].sum + 6 - 1) / 6 = 2` and
`minListBins 6 [3, 4, 4] = 3` on a heterogeneous two-size instance. -/
theorem ceilDiv_lt_minListBins_heterogeneous :
    (([3, 4, 4] : List ℕ).sum + 6 - 1) / 6 < minListBins 6 [3, 4, 4] ∧
      ([3, 4, 4] : List ℕ).sum = 11 ∧
      (([3, 4, 4] : List ℕ).sum + 6 - 1) / 6 = 2 ∧
      minListBins 6 [3, 4, 4] = 3 := by
  rw [minListBins_six_three_four_four]
  decide

end IntegralityGapWitnesses

/-! ### 4. Multi-type multiplicity bin packing -/

section SingleTypeConstruction

variable {M : Type*}

/-- Canonical optimal multi-bin packing when demand `q` is supported on a single item type `m₀`
with `0 < ℓ m₀ ≤ L`: `q m₀ / (L / ℓ m₀)` full bins carrying `L / ℓ m₀` copies of `m₀`, plus one
remainder bin carrying `q m₀ % (L / ℓ m₀)` copies when `q m₀ % (L / ℓ m₀) ≠ 0`. -/
@[expose] noncomputable def singleTypeMultiPacking (L : ℕ) (ℓ q : M → ℕ) (m₀ : M) :
    List (M → ℕ) := by
  classical
  let c := L / ℓ m₀
  let counts := List.replicate (q m₀ / c) c ++
    if q m₀ % c = 0 then [] else [q m₀ % c]
  exact counts.map fun k m ↦ if m = m₀ then k else 0

/-- `singleTypeMultiPacking L ℓ q m₀` has length `⌈q m₀ / ⌊L / ℓ m₀⌋⌉ = (q m₀ + c - 1) / c`
whenever `0 < ℓ m₀ ≤ L`. -/
theorem length_singleTypeMultiPacking {L : ℕ} {ℓ q : M → ℕ} {m₀ : M}
    (hpos : 0 < ℓ m₀) (hle : ℓ m₀ ≤ L) :
    (singleTypeMultiPacking L ℓ q m₀).length = (q m₀ + L / ℓ m₀ - 1) / (L / ℓ m₀) := by
  classical
  set c := L / ℓ m₀
  have hc_pos : 0 < c := Nat.div_pos hle hpos
  have hlen : (singleTypeMultiPacking L ℓ q m₀).length =
      q m₀ / c + (if q m₀ % c = 0 then 0 else 1) := by
    by_cases hrem : q m₀ % c = 0 <;> simp [singleTypeMultiPacking, c, hrem]
  rw [hlen]
  have hdiv_mod : c * (q m₀ / c) + q m₀ % c = q m₀ := Nat.div_add_mod (q m₀) c
  have hmod_lt : q m₀ % c < c := Nat.mod_lt (q m₀) hc_pos
  by_cases hrem : q m₀ % c = 0
  · simp only [hrem, ↓reduceIte, add_zero]
    have hnum : q m₀ + c - 1 = (c - 1) + c * (q m₀ / c) := by omega
    rw [hnum, Nat.add_mul_div_left _ _ hc_pos, Nat.div_eq_of_lt (by omega : c - 1 < c), zero_add]
  · simp only [hrem, ↓reduceIte]
    have hrem_pos : 0 < q m₀ % c := Nat.pos_of_ne_zero hrem
    have hnum : q m₀ + c - 1 = (q m₀ % c - 1) + c * (q m₀ / c + 1) := by
      have : c * (q m₀ / c + 1) = c * (q m₀ / c) + c := Nat.mul_succ c (q m₀ / c)
      omega
    rw [hnum, Nat.add_mul_div_left _ _ hc_pos, Nat.div_eq_of_lt (by omega : q m₀ % c - 1 < c),
      zero_add]

private lemma exists_pos_of_map_sum_pos {bins : List (M → ℕ)} {m : M}
    (hpos : 0 < (bins.map (fun b ↦ b m)).sum) : ∃ b ∈ bins, 0 < b m := by
  induction bins with
  | nil => simp at hpos
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons] at hpos
    by_cases hb : 0 < b m
    · exact ⟨b, List.mem_cons_self, hb⟩
    · rcases ih (by omega) with ⟨b', hb', hpos'⟩
      exact ⟨b', List.mem_cons_of_mem b hb', hpos'⟩

private lemma nat_sum_replicate (n x : ℕ) : (List.replicate n x).sum = n * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

end SingleTypeConstruction

section MultiBinPacking

variable {M : Type*} [Fintype M]

/-- Total size load of a multi-type bin pattern `b : M → ℕ` under item lengths `ℓ : M → ℕ`. -/
@[expose] def multiBinLoad (ℓ : M → ℕ) (b : M → ℕ) : ℕ :=
  ∑ m, ℓ m * b m

/-- Definitional unfolding lemma for `multiBinLoad`. -/
theorem multiBinLoad_def (ℓ : M → ℕ) (b : M → ℕ) :
    multiBinLoad ℓ b = ∑ m, ℓ m * b m :=
  rfl

/-- Explicit formula for `multiBinLoad ℓ b` as a finite sum over item types. -/
@[grind =]
theorem multiBinLoad_apply (ℓ : M → ℕ) (b : M → ℕ) :
    multiBinLoad ℓ b = ∑ m, ℓ m * b m :=
  rfl

/-- The load of the zero multiplicity vector is `0`. -/
theorem multiBinLoad_zero (ℓ : M → ℕ) :
    multiBinLoad ℓ (0 : M → ℕ) = 0 := by
  simp [multiBinLoad]

/-- `multiBinLoad ℓ` is additive in the bin multiplicity vector. -/
theorem multiBinLoad_add (ℓ : M → ℕ) (b₁ b₂ : M → ℕ) :
    multiBinLoad ℓ (b₁ + b₂) = multiBinLoad ℓ b₁ + multiBinLoad ℓ b₂ := by
  simp [multiBinLoad, Nat.mul_add, Finset.sum_add_distrib]

/-- `IsMultiBinPacking L ℓ q bins` states that `bins : List (M → ℕ)` packs demand multiplicities
`q : M → ℕ` of item lengths `ℓ : M → ℕ` into capacity-`L` bins: each bin has at least one item and
load at most `L`, and summing bin multiplicities for each type `m` yields `q m`. -/
@[expose] def IsMultiBinPacking (L : ℕ) (ℓ : M → ℕ) (q : M → ℕ) (bins : List (M → ℕ)) : Prop :=
  (∀ b ∈ bins, (∃ m, 0 < b m) ∧ multiBinLoad ℓ b ≤ L) ∧
    ∀ m, (bins.map (fun b ↦ b m)).sum = q m

/-- Definitional unfolding lemma for `IsMultiBinPacking`. -/
theorem isMultiBinPacking_def (L : ℕ) (ℓ : M → ℕ) (q : M → ℕ) (bins : List (M → ℕ)) :
    IsMultiBinPacking L ℓ q bins =
      ((∀ b ∈ bins, (∃ m, 0 < b m) ∧ multiBinLoad ℓ b ≤ L) ∧
        ∀ m, (bins.map (fun b ↦ b m)).sum = q m) :=
  rfl

/-- Equivalence characterizing `IsMultiBinPacking L ℓ q bins`. -/
@[grind =]
theorem isMultiBinPacking_iff {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)} :
    IsMultiBinPacking L ℓ q bins ↔
      (∀ b ∈ bins, (∃ m, 0 < b m) ∧ multiBinLoad ℓ b ≤ L) ∧
        ∀ m, (bins.map (fun b ↦ b m)).sum = q m :=
  Iff.rfl

/-- Every bin in a valid multi-bin packing contains at least one item of some type. -/
theorem IsMultiBinPacking.exists_pos {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)} {b : M → ℕ}
    (h : IsMultiBinPacking L ℓ q bins) (hb : b ∈ bins) : ∃ m, 0 < b m :=
  (h.1 b hb).1

/-- Every bin in a valid multi-bin packing has load at most `L`. -/
theorem IsMultiBinPacking.multiBinLoad_le {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)} {b : M → ℕ}
    (h : IsMultiBinPacking L ℓ q bins) (hb : b ∈ bins) : multiBinLoad ℓ b ≤ L :=
  (h.1 b hb).2

/-- In a valid multi-bin packing, the multiplicities of type `m` across all bins sum to `q m`. -/
theorem IsMultiBinPacking.sum_map_eq {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)}
    (h : IsMultiBinPacking L ℓ q bins) (m : M) : (bins.map (fun b ↦ b m)).sum = q m :=
  h.2 m

/-- The empty multi-bin list packs the zero demand vector. -/
theorem isMultiBinPacking_nil (L : ℕ) (ℓ : M → ℕ) :
    IsMultiBinPacking L ℓ (fun _ ↦ 0) [] := by
  simp [isMultiBinPacking_iff]

/-- Packing demand `q` into the empty multi-bin list `[]` is valid iff `∀ m, q m = 0`. -/
theorem isMultiBinPacking_nil_right_iff {L : ℕ} {ℓ q : M → ℕ} :
    IsMultiBinPacking L ℓ q [] ↔ ∀ m, q m = 0 := by
  simp [IsMultiBinPacking, eq_comm]

/-- In a valid multi-bin packing, `bins = []` if and only if `∀ m, q m = 0`. -/
theorem IsMultiBinPacking.eq_nil_iff {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)}
    (h : IsMultiBinPacking L ℓ q bins) : bins = [] ↔ ∀ m, q m = 0 := by
  constructor
  · rintro rfl
    exact isMultiBinPacking_nil_right_iff.mp h
  · intro hq
    cases bins with
    | nil => rfl
    | cons b bs =>
      rcases h.exists_pos List.mem_cons_self with ⟨m, hbm⟩
      have hsum := h.sum_map_eq m
      rw [hq m] at hsum
      simp only [List.map_cons, List.sum_cons] at hsum
      omega

/-- Every item type with positive demand `0 < q m` in a valid multi-bin packing satisfies
`ℓ m ≤ L`. -/
theorem IsMultiBinPacking.item_le {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)}
    (h : IsMultiBinPacking L ℓ q bins) {m : M} (hq : 0 < q m) : ℓ m ≤ L := by
  have hsum : 0 < (bins.map (fun b ↦ b m)).sum := by rw [h.sum_map_eq m]; exact hq
  rcases exists_pos_of_map_sum_pos hsum with ⟨b, hb, hbm⟩
  have hle1 : ℓ m ≤ ℓ m * b m := Nat.le_mul_of_pos_right (ℓ m) hbm
  have hle2 : ℓ m * b m ≤ multiBinLoad ℓ b := by
    rw [multiBinLoad_apply]
    exact Finset.single_le_sum (f := fun m' ↦ ℓ m' * b m') (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ m)
  exact le_trans hle1 (le_trans hle2 (h.multiBinLoad_le hb))

private lemma sum_mul_map_sum (ℓ : M → ℕ) (bins : List (M → ℕ)) :
    (∑ m, ℓ m * (bins.map (fun b ↦ b m)).sum) = (bins.map (multiBinLoad ℓ)).sum := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Finset.sum_add_distrib, ih,
      multiBinLoad_apply]

/-- **Multi-type aggregate volume bound**: for any valid multi-bin packing `bins` of capacity `L`,
`(∑ m, ℓ m * q m) ≤ bins.length * L`. -/
theorem IsMultiBinPacking.totalLoad_le_length_mul {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)}
    (h : IsMultiBinPacking L ℓ q bins) :
    (∑ m, ℓ m * q m) ≤ bins.length * L := by
  have htot : (∑ m, ℓ m * q m) = (bins.map (multiBinLoad ℓ)).sum := by
    calc
      (∑ m, ℓ m * q m) = ∑ m, ℓ m * (bins.map (fun b ↦ b m)).sum := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [h.sum_map_eq m]
      _ = (bins.map (multiBinLoad ℓ)).sum := sum_mul_map_sum ℓ bins
  rw [htot]
  have hle : ∀ x ∈ bins.map (multiBinLoad ℓ), x ≤ L := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact h.multiBinLoad_le hb
  simpa using list_sum_le_length_mul hle

/-- **Multi-type ceiling volume lower bound**: for `0 < L`, every valid multi-bin packing uses at
least `((∑ m, ℓ m * q m) + L - 1) / L` bins. -/
theorem IsMultiBinPacking.ceilDiv_totalLoad_le_length {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)}
    (h : IsMultiBinPacking L ℓ q bins) (hL : 0 < L) :
    ((∑ m, ℓ m * q m) + L - 1) / L ≤ bins.length :=
  ceilDiv_le_of_le_mul h.totalLoad_le_length_mul hL

private lemma exists_unitMultiBins {L : ℕ} {ℓ q : M → ℕ}
    (h : ∀ m, 0 < q m → ℓ m ≤ L) :
    ∃ bins, IsMultiBinPacking L ℓ q bins := by
  classical
  let singleVec : M → M → ℕ := fun m m' ↦ if m' = m then 1 else 0
  refine ⟨Finset.univ.toList.flatMap (fun m ↦ List.replicate (q m) (singleVec m)), ?_, ?_⟩
  · intro b hb
    rcases List.mem_flatMap.mp hb with ⟨m, _, hbm⟩
    have hq_ne : q m ≠ 0 := by
      intro h0
      rw [h0] at hbm
      simp at hbm
    have hb_eq : b = singleVec m := List.eq_of_mem_replicate hbm
    subst hb_eq
    refine ⟨⟨m, by simp [singleVec]⟩, ?_⟩
    have hload : multiBinLoad ℓ (singleVec m) = ℓ m := by
      rw [multiBinLoad_apply]
      refine (Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ ?_)).trans (by simp [singleVec])
      · simp [singleVec, hm']
      · exact absurd (Finset.mem_univ m) hm
    rw [hload]
    exact h m (Nat.pos_of_ne_zero hq_ne)
  · intro m₀
    have hnodup : (Finset.univ (α := M)).toList.Nodup := Finset.nodup_toList Finset.univ
    have hmem : m₀ ∈ (Finset.univ (α := M)).toList := Finset.mem_toList.mpr (Finset.mem_univ m₀)
    have haux : ∀ (l : List M), l.Nodup →
        ((l.flatMap fun m ↦ List.replicate (q m) (singleVec m)).map (fun b ↦ b m₀)).sum =
          if m₀ ∈ l then q m₀ else 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a as ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha_not_mem, hnd_as⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
          nat_sum_replicate, ih hnd_as, List.mem_cons]
        by_cases hm₀ : m₀ = a
        · subst hm₀
          simp [singleVec, ha_not_mem]
        · simp [singleVec, hm₀]
    rw [haux (Finset.univ (α := M)).toList hnodup, ite_eq_left hmem]

/-- A valid multi-bin packing of demand `q` exists if and only if every demanded item type
(`0 < q m`) has length `ℓ m ≤ L`. -/
theorem exists_isMultiBinPacking_iff {L : ℕ} {ℓ q : M → ℕ} :
    (∃ bins, IsMultiBinPacking L ℓ q bins) ↔ ∀ m, 0 < q m → ℓ m ≤ L := by
  constructor
  · intro ⟨_, h⟩ m hqm
    exact h.item_le hqm
  · exact exists_unitMultiBins

/-- `minMultiBins L ℓ q` is the minimum number of capacity-`L` bins needed to satisfy multi-type
demand `q` when `∀ m, 0 < q m → ℓ m ≤ L`, and `0` otherwise. -/
@[expose] noncomputable def minMultiBins (L : ℕ) (ℓ q : M → ℕ) : ℕ := by
  classical
  exact
    if h : ∀ m, 0 < q m → ℓ m ≤ L then
      Nat.find (p := fun k ↦ ∃ bins, IsMultiBinPacking L ℓ q bins ∧ bins.length = k)
        (let ⟨bins, hb⟩ := exists_isMultiBinPacking_iff.mpr h; ⟨bins.length, bins, hb, rfl⟩)
    else 0

/-- Definitional unfolding lemma for `minMultiBins`. -/
theorem minMultiBins_def (L : ℕ) (ℓ q : M → ℕ) :
    minMultiBins L ℓ q = by
      classical
      exact
        if h : ∀ m, 0 < q m → ℓ m ≤ L then
          Nat.find (p := fun k ↦ ∃ bins, IsMultiBinPacking L ℓ q bins ∧ bins.length = k)
            (let ⟨bins, hb⟩ := exists_isMultiBinPacking_iff.mpr h; ⟨bins.length, bins, hb, rfl⟩)
        else 0 :=
  rfl

/-- On feasible multi-type instances, `minMultiBins L ℓ q` is attained by a valid packing. -/
theorem minMultiBins_spec {L : ℕ} {ℓ q : M → ℕ} (h : ∀ m, 0 < q m → ℓ m ≤ L) :
    ∃ bins, IsMultiBinPacking L ℓ q bins ∧ bins.length = minMultiBins L ℓ q := by
  classical
  unfold minMultiBins
  rw [dite_eq_left h]
  exact Nat.find_spec (p := fun k ↦ ∃ bins, IsMultiBinPacking L ℓ q bins ∧ bins.length = k) _

/-- `minMultiBins L ℓ q` lower-bounds `bins.length` for every valid multi-bin packing `bins`. -/
theorem minMultiBins_le_length {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)}
    (h : IsMultiBinPacking L ℓ q bins) :
    minMultiBins L ℓ q ≤ bins.length := by
  classical
  have hfeas : ∀ m, 0 < q m → ℓ m ≤ L := fun m hm ↦ h.item_le hm
  unfold minMultiBins
  rw [dite_eq_left hfeas]
  exact Nat.find_min' _ ⟨bins, h, rfl⟩

/-- Aggregate volume bound in terms of `minMultiBins`:
`(∑ m, ℓ m * q m) ≤ minMultiBins L ℓ q * L`. -/
theorem totalLoad_le_minMultiBins_mul {L : ℕ} {ℓ q : M → ℕ}
    (h : ∀ m, 0 < q m → ℓ m ≤ L) :
    (∑ m, ℓ m * q m) ≤ minMultiBins L ℓ q * L := by
  rcases minMultiBins_spec h with ⟨bins, hbins, hlen⟩
  exact hlen ▸ hbins.totalLoad_le_length_mul

/-! #### Single-type exact feasibility and optimality -/

/-- **Single-type item-capacity lower bound**: for any item type `m₀` with `0 < ℓ m₀ ≤ L`, every
valid multi-bin packing uses at least `⌈q m₀ / ⌊L / ℓ m₀⌋⌉` bins, since each bin holds at most
`⌊L / ℓ m₀⌋` copies of `m₀`. -/
theorem IsMultiBinPacking.single_type_ceilDiv_le_length {L : ℕ} {ℓ q : M → ℕ} {bins : List (M → ℕ)}
    (h : IsMultiBinPacking L ℓ q bins) {m₀ : M} (hpos : 0 < ℓ m₀) (hle : ℓ m₀ ≤ L) :
    (q m₀ + L / ℓ m₀ - 1) / (L / ℓ m₀) ≤ bins.length := by
  set c := L / ℓ m₀
  have hc_pos : 0 < c := Nat.div_pos hle hpos
  have hcap : ∀ b ∈ bins, b m₀ ≤ c := by
    intro b hb
    rw [Nat.le_div_iff_mul_le hpos, mul_comm]
    have hsingle : ℓ m₀ * b m₀ ≤ multiBinLoad ℓ b := by
      rw [multiBinLoad_apply]
      exact Finset.single_le_sum (f := fun m' ↦ ℓ m' * b m') (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ m₀)
    exact le_trans hsingle (h.multiBinLoad_le hb)
  have hsum : q m₀ ≤ bins.length * c := by
    rw [← h.sum_map_eq m₀]
    have hmap : ∀ x ∈ bins.map (fun b ↦ b m₀), x ≤ c := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hcap b hb
    simpa using list_sum_le_length_mul hmap
  exact ceilDiv_le_of_le_mul hsum hc_pos

/-- **Single-type exact feasibility**: when `q` is supported on `m₀` (`∀ m, m ≠ m₀ → q m = 0`) and
`0 < ℓ m₀ ≤ L`, `singleTypeMultiPacking L ℓ q m₀` is a valid `IsMultiBinPacking L ℓ q`. -/
theorem isMultiBinPacking_singleTypeMultiPacking {L : ℕ} {ℓ q : M → ℕ} {m₀ : M}
    (hpos : 0 < ℓ m₀) (hle : ℓ m₀ ≤ L) (hsupp : ∀ m, m ≠ m₀ → q m = 0) :
    IsMultiBinPacking L ℓ q (singleTypeMultiPacking L ℓ q m₀) := by
  classical
  set c := L / ℓ m₀
  have hc_pos : 0 < c := Nat.div_pos hle hpos
  have hc_mul : ℓ m₀ * c ≤ L := Nat.mul_div_le L (ℓ m₀)
  let counts : List ℕ := List.replicate (q m₀ / c) c ++
    if q m₀ % c = 0 then [] else [q m₀ % c]
  let mkBin : ℕ → M → ℕ := fun k m ↦ if m = m₀ then k else 0
  have hdef : singleTypeMultiPacking L ℓ q m₀ = counts.map mkBin := by
    simp [singleTypeMultiPacking, c, counts, mkBin]
  rw [hdef]
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
    have hk_bounds : 0 < k ∧ k ≤ c := by
      rcases List.mem_append.mp hk with hk_full | hk_rem
      · rw [List.eq_of_mem_replicate hk_full]
        exact ⟨hc_pos, le_rfl⟩
      · by_cases hrem : q m₀ % c = 0
        · simp [hrem] at hk_rem
        · simp only [hrem, ↓reduceIte, List.mem_singleton] at hk_rem
          subst hk_rem
          exact ⟨Nat.pos_of_ne_zero hrem, le_of_lt (Nat.mod_lt (q m₀) hc_pos)⟩
    refine ⟨⟨m₀, by simp [mkBin, hk_bounds.1]⟩, ?_⟩
    have hload : multiBinLoad ℓ (mkBin k) = ℓ m₀ * k := by
      rw [multiBinLoad_apply]
      refine (Finset.sum_eq_single m₀ (fun m' _ hm' ↦ ?_) (fun hm ↦ ?_)).trans (by simp [mkBin])
      · simp [mkBin, hm']
      · exact absurd (Finset.mem_univ m₀) hm
    rw [hload]
    exact le_trans (Nat.mul_le_mul_left (ℓ m₀) hk_bounds.2) hc_mul
  · intro m
    rw [List.map_map]
    by_cases hm : m = m₀
    · subst hm
      have hfn : ((fun b : M → ℕ ↦ b m) ∘ mkBin) = id := by
        funext k
        simp [mkBin]
      rw [hfn, List.map_id]
      have hdiv_mod : (q m / c) * c + q m % c = q m := by
        rw [mul_comm]
        exact Nat.div_add_mod (q m) c
      by_cases hrem : q m % c = 0
      · simp only [counts, hrem, ↓reduceIte, List.append_nil, nat_sum_replicate]
        omega
      · simp only [counts, hrem, ↓reduceIte, List.sum_append, nat_sum_replicate, List.sum_singleton]
        omega
    · have hfn : ((fun b : M → ℕ ↦ b m) ∘ mkBin) = fun _ ↦ 0 := by
        funext k
        simp [mkBin, hm]
      rw [hfn]
      simp [hsupp m hm]

/-- **Single-type exact optimality**: when demand `q` is supported on a single item type `m₀` with
`0 < ℓ m₀ ≤ L`, the minimum number of bins equals `⌈q m₀ / ⌊L / ℓ m₀⌋⌉` (`singleTypeMultiPacking`
achieves `minMultiBins L ℓ q`). -/
theorem minMultiBins_eq_of_single_type {L : ℕ} {ℓ q : M → ℕ} {m₀ : M}
    (hpos : 0 < ℓ m₀) (hle : ℓ m₀ ≤ L) (hsupp : ∀ m, m ≠ m₀ → q m = 0) :
    minMultiBins L ℓ q = (q m₀ + L / ℓ m₀ - 1) / (L / ℓ m₀) := by
  have hpack := isMultiBinPacking_singleTypeMultiPacking hpos hle hsupp
  have hfeas : ∀ m, 0 < q m → ℓ m ≤ L := fun m hm ↦ hpack.item_le hm
  refine le_antisymm ?_ ?_
  · have hlen := minMultiBins_le_length hpack
    rwa [length_singleTypeMultiPacking hpos hle] at hlen
  · rcases minMultiBins_spec hfeas with ⟨bins, hbins, hlen⟩
    exact hlen ▸ hbins.single_type_ceilDiv_le_length hpos hle

end MultiBinPacking

end PaperLib.Optimization
