module

public import PaperLib.Combinatorics.Young.HookSum
public import PaperLib.Combinatorics.Young.RowLens

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sublists

/-!
# Wide Partitions, Latin Tableaux, and the Wide Partition Conjecture

Foundational theory of subpartitions, lower subpartitions, wide Young diagrams (`IsWide`), Latin
tableaux of prescribed shape and type (`LatinTableauOfType`, `LatinTableau`, `IsLatin`), Reiner's
theorem (`IsLatin.isWide`), integer-partition bridges (`Nat.Partition.IsWide`,
`Nat.Partition.IsLatin`), concrete positive and negative witnesses, and the Wide Partition
Conjecture on free matroids (`YoungDiagram.WPCFreeMatroidsConjecture`) following
Chow--Fan--Goemans--Vondrák (2003).

## Main declarations

- `YoungDiagram.IsSubpartition`, `YoungDiagram.IsLowerSubpartition`, `YoungDiagram.IsWide`:
  row-deletion subpartitions, top-row-erasure lower subpartitions, and wideness
  (`∀ μ, IsSubpartition μ lam → μ.Dominates μ.transpose`).
- `YoungDiagram.LatinTableauOfType`, `YoungDiagram.LatinTableau`, `YoungDiagram.IsLatin`,
  `YoungDiagram.ltCountOfType`, `YoungDiagram.ltCount`:
  Latin tableaux of shape `shape` and type `type`, canonical specialization `type = lam.transpose`,
  row-content characterization (`YoungDiagram.LatinTableau.val_mem_Icc_rowLen`,
  `YoungDiagram.LatinTableau.row_image_eq_Icc`, `YoungDiagram.LatinTableau.mkOfRowIcc`), and
  tableaux counts.
- `YoungDiagram.LatinTableau.restrictSubpartition`, `YoungDiagram.IsLatin.isSubpartition`,
  `YoungDiagram.IsLatin.isWide`:
  subpartition restriction of Latin tableaux and Reiner's theorem that every Latin Young diagram
  is wide.
- `Nat.Partition.IsWide`, `Nat.Partition.IsLatin`, `Nat.Partition.IsLatin.isWide`:
  bridges to `Nat.Partition`.
- `YoungDiagram.WPCFreeMatroidsConjecture`,
  `YoungDiagram.wpcFreeMatroidsConjecture_iff_forall_isWide`,
  `YoungDiagram.wpcFreeMatroidsConjecture_iff_partition`, `YoungDiagram.isLatin_two_two`,
  `YoungDiagram.not_isWide_four_one_one`:
  the Chow--Fan--Goemans--Vondrák wide partition conjecture on free matroids together with concrete
  positive (`(2, 2)`) and negative (`(4, 1, 1)`) witnesses.

## References

* Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes, et
  al., *Counting and constructing Latin tableaux*, arXiv:2610.29291 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace YoungDiagram

open scoped BigOperators Finset

/-! ### Subpartitions, Lower Subpartitions, and Wideness -/

/-- A Young diagram `μ` is a **subpartition** of `lam` if `μ` can be obtained by deleting some rows
of `lam`, equivalently `μ.rowLens` is a sublist of `lam.rowLens`. -/
def IsSubpartition (μ lam : YoungDiagram) : Prop :=
  List.Sublist μ.rowLens lam.rowLens

/-- Definitional characterization of `IsSubpartition μ lam` via `List.Sublist` on `rowLens`. -/
theorem isSubpartition_def (μ lam : YoungDiagram) :
    IsSubpartition μ lam ↔ List.Sublist μ.rowLens lam.rowLens :=
  Iff.rfl

/-- `IsSubpartition μ lam` holds if and only if `μ.rowLens` is a sublist of `lam.rowLens`. -/
@[grind =]
theorem isSubpartition_iff {μ lam : YoungDiagram} :
    IsSubpartition μ lam ↔ List.Sublist μ.rowLens lam.rowLens :=
  Iff.rfl

/-- Decidability instance for `IsSubpartition μ lam`. -/
instance instDecidableIsSubpartition (μ lam : YoungDiagram) : Decidable (IsSubpartition μ lam) :=
  inferInstanceAs (Decidable (List.Sublist μ.rowLens lam.rowLens))

/-- Every Young diagram is a subpartition of itself. -/
@[simp, refl]
theorem isSubpartition_refl (lam : YoungDiagram) : IsSubpartition lam lam :=
  List.Sublist.refl _

/-- Transitivity of the subpartition relation `IsSubpartition`. -/
@[trans]
theorem IsSubpartition.trans {μ ν lam : YoungDiagram} (h₁ : IsSubpartition μ ν)
    (h₂ : IsSubpartition ν lam) : IsSubpartition μ lam :=
  List.Sublist.trans h₁ h₂

/-- Antisymmetry of `IsSubpartition`: mutually subpartition diagrams are equal. -/
theorem IsSubpartition.antisymm {μ lam : YoungDiagram} (h₁ : IsSubpartition μ lam)
    (h₂ : IsSubpartition lam μ) : μ = lam := by
  have hrl : μ.rowLens = lam.rowLens := List.Sublist.antisymm h₁ h₂
  exact rowLen_injective (funext fun i ↦ by
    rw [← getD_rowLens, ← getD_rowLens, hrl])

/-- The empty Young diagram `⊥` is a subpartition of every Young diagram. -/
@[simp]
theorem bot_isSubpartition (lam : YoungDiagram) : IsSubpartition ⊥ lam := by
  rw [isSubpartition_iff, rowLens, colLen_bot, List.range_zero, List.map_nil]
  exact List.nil_sublist _

/-- The only subpartition of `⊥` is `⊥` itself. -/
@[simp]
theorem isSubpartition_bot_iff {μ : YoungDiagram} : IsSubpartition μ ⊥ ↔ μ = ⊥ :=
  ⟨fun h ↦ h.antisymm (bot_isSubpartition μ), fun h ↦ h ▸ isSubpartition_refl ⊥⟩

/-- A subpartition `μ` of `lam` has at most as many rows as `lam`. -/
theorem IsSubpartition.colLen_zero_le {μ lam : YoungDiagram} (h : IsSubpartition μ lam) :
    μ.colLen 0 ≤ lam.colLen 0 := by
  rw [← length_rowLens, ← length_rowLens]
  exact List.Sublist.length_le h

private theorem sublist_getElem_le {l₁ l₂ : List ℕ} (h : List.Sublist l₁ l₂) :
    l₂.SortedGE → ∀ (i : ℕ) (hi : i < l₁.length),
      l₁[i] ≤ l₂[i]'(hi.trans_le (List.Sublist.length_le h)) := by
  induction h with
  | slnil => intro _ i hi; simp at hi
  | cons a h ih =>
    rename_i l₁' l₂'
    intro hs i hi
    have htail : l₂'.SortedGE := hs.pairwise.tail.sortedGE
    have h1 : l₁'[i]'hi ≤ l₂'[i]'(hi.trans_le (List.Sublist.length_le h)) := ih htail i hi
    have hle : l₂'[i]'(hi.trans_le (List.Sublist.length_le h)) ≤
        (a :: l₂')[i]'(Nat.lt_succ_of_lt (hi.trans_le (List.Sublist.length_le h))) := by
      cases i with
      | zero => exact hs.pairwise.rel_head_tail (List.getElem_mem _)
      | succ i =>
        have hlt_i : i < l₂'.length := (Nat.lt_of_succ_lt hi).trans_le (List.Sublist.length_le h)
        exact List.pairwise_iff_getElem.mp htail.pairwise i (i + 1) hlt_i
          (hi.trans_le (List.Sublist.length_le h)) (Nat.lt_succ_self i)
    exact h1.trans hle
  | cons_cons a h ih =>
    rename_i l₁' l₂'
    intro hs i hi
    cases i with
    | zero => exact le_rfl
    | succ i =>
      exact ih hs.pairwise.tail.sortedGE i (Nat.succ_lt_succ_iff.mp hi)

/-- Every row of a subpartition `μ` of `lam` is at most as long as the same row of `lam`. -/
theorem IsSubpartition.rowLen_le {μ lam : YoungDiagram} (h : IsSubpartition μ lam) (i : ℕ) :
    μ.rowLen i ≤ lam.rowLen i := by
  rw [← getD_rowLens, ← getD_rowLens]
  by_cases hi : i < μ.rowLens.length
  · have hi2 : i < lam.rowLens.length := hi.trans_le (List.Sublist.length_le h)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi2]
    exact sublist_getElem_le h lam.rowLens_sorted i hi
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact Nat.zero_le _

/-- Any subpartition `μ` of `lam` is contained in `lam` as a set of cells (`μ ≤ lam`). -/
theorem IsSubpartition.le {μ lam : YoungDiagram} (h : IsSubpartition μ lam) : μ ≤ lam :=
  le_iff_forall_rowLen_le.mpr h.rowLen_le

/-- A subpartition `μ` of `lam` has at most `lam.card` boxes. -/
theorem IsSubpartition.card_le {μ lam : YoungDiagram} (h : IsSubpartition μ lam) :
    μ.card ≤ lam.card :=
  Finset.card_le_card h.le

/-- The first row of a subpartition `μ` of `lam` is at most `lam.rowLen 0`. -/
theorem IsSubpartition.rowLen_zero_le {μ lam : YoungDiagram} (h : IsSubpartition μ lam) :
    μ.rowLen 0 ≤ lam.rowLen 0 :=
  h.rowLen_le 0

private theorem sublist_exists_strictMono {α : Type*} :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ →
      ∃ g : Fin l₁.length → Fin l₂.length, StrictMono g ∧ ∀ i : Fin l₁.length, l₁[i] = l₂[g i]
  | _, _, .slnil => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | l₁, a :: l₂, .cons _ h => by
    obtain ⟨g, hg, heq⟩ := sublist_exists_strictMono h
    refine ⟨fun i ↦ (g i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hg hij), fun i ↦ ?_⟩
    exact heq i
  | a :: l₁, _ :: l₂, .cons_cons _ h => by
    obtain ⟨g, hg, heq⟩ := sublist_exists_strictMono h
    refine ⟨Fin.cases 0 (fun i ↦ (g i).succ), ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => exact Fin.succ_pos _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j => exact Fin.succ_lt_succ_iff.mpr (hg (Fin.succ_lt_succ_iff.mp hij))
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact heq i

private theorem map_strictMono_sublist_range :
    ∀ {n : ℕ} (l : List ℕ), (∀ x ∈ l, x < n) → l.Pairwise (· < ·) → List.Sublist l (List.range n)
  | 0, l, hlt, _ => by
    cases l with
    | nil => exact List.Sublist.slnil
    | cons x _ => exact absurd (hlt x (by simp)) (Nat.not_lt_zero x)
  | n + 1, l, hlt, hp => by
    by_cases hn : n ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hn
      have hl2 : l₂ = [] := by
        cases l₂ with
        | nil => rfl
        | cons y l₂' =>
          have hxy : n < y := (List.pairwise_append.mp hp).2.1.rel_head_tail List.mem_cons_self
          have hyn : y < n + 1 := hlt y (by simp)
          omega
      subst hl2
      have hlt₁ : ∀ x ∈ l₁, x < n := fun x hx ↦
        (List.pairwise_append.mp hp).2.2 x hx n List.mem_cons_self
      have hp₁ : l₁.Pairwise (· < ·) := (List.pairwise_append.mp hp).1
      rw [List.range_succ]
      exact (map_strictMono_sublist_range l₁ hlt₁ hp₁).append (.cons_cons n .slnil)
    · have hlt' : ∀ x ∈ l, x < n := fun x hx ↦ by
        have hx' := hlt x hx
        have hne : x ≠ n := fun h ↦ hn (h ▸ hx)
        omega
      rw [List.range_succ]
      simpa using (map_strictMono_sublist_range l hlt' hp).append (List.nil_sublist [n])

/-- A Young diagram `μ` is a subpartition of `lam` if and only if there is a strictly increasing
map `f : ℕ → ℕ` picking out the rows of `lam` that form `μ`. -/
theorem isSubpartition_iff_exists_strictMono {μ lam : YoungDiagram} :
    IsSubpartition μ lam ↔
      ∃ f : ℕ → ℕ, StrictMono f ∧
        ∀ i < μ.colLen 0, f i < lam.colLen 0 ∧ μ.rowLen i = lam.rowLen (f i) := by
  constructor
  · intro h
    rw [isSubpartition_iff] at h
    obtain ⟨g, hg, heq⟩ := sublist_exists_strictMono h
    refine ⟨fun i ↦ if hi : i < μ.rowLens.length then (g ⟨i, hi⟩ : ℕ) else lam.colLen 0 + i,
      ?_, ?_⟩
    · intro i j hij
      by_cases hi : i < μ.rowLens.length <;> by_cases hj : j < μ.rowLens.length
      · simp only [hi, hj, ↓reduceDIte]
        exact hg (Fin.mk_lt_mk.mpr hij)
      · simp only [hi, hj, ↓reduceDIte]
        have hlt : (g ⟨i, hi⟩ : ℕ) < lam.colLen 0 := by
          simpa [length_rowLens] using (g ⟨i, hi⟩).isLt
        omega
      · exact absurd (hij.trans hj) hi
      · simp only [hi, hj, ↓reduceDIte]
        omega
    · intro i hi
      have hi' : i < μ.rowLens.length := by simpa [length_rowLens] using hi
      simp only [hi', ↓reduceDIte]
      refine ⟨by simpa [length_rowLens] using (g ⟨i, hi'⟩).isLt, ?_⟩
      have hget := heq ⟨i, hi'⟩
      have hμ : μ.rowLens[i] = μ.rowLen i := get_rowLens (μ := μ)
      have hlam : lam.rowLens[(g ⟨i, hi'⟩ : ℕ)] = lam.rowLen (g ⟨i, hi'⟩ : ℕ) :=
        get_rowLens (μ := lam)
      rw [← hμ, ← hlam]
      exact hget
  · rintro ⟨f, hf, hspec⟩
    rw [isSubpartition_iff]
    have hidx : List.Sublist ((List.range (μ.colLen 0)).map f) (List.range (lam.colLen 0)) := by
      refine map_strictMono_sublist_range _ ?_ ?_
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact (hspec i (List.mem_range.mp hi)).1
      · exact (List.pairwise_lt_range.map _ hf)
    have hmap : ((List.range (μ.colLen 0)).map f).map lam.rowLen = μ.rowLens := by
      rw [List.map_map, rowLens]
      refine List.map_congr_left fun i hi ↦ ?_
      exact (hspec i (List.mem_range.mp hi)).2.symm
    rw [← hmap, rowLens]
    exact hidx.map lam.rowLen

/-- A Young diagram `μ` is a **lower subpartition** of `lam` if `μ` is obtained by deleting an
initial block of top rows of `lam`. -/
def IsLowerSubpartition (μ lam : YoungDiagram) : Prop :=
  ∃ k : ℕ, ∀ i : ℕ, μ.rowLen i = lam.rowLen (i + k)

/-- Definitional unfolding of `IsLowerSubpartition μ lam` via a row shift `k`. -/
theorem isLowerSubpartition_def (μ lam : YoungDiagram) :
    IsLowerSubpartition μ lam ↔ ∃ k : ℕ, ∀ i : ℕ, μ.rowLen i = lam.rowLen (i + k) :=
  Iff.rfl

/-- `IsLowerSubpartition μ lam` holds iff `μ.rowLen i = lam.rowLen (i + k)` for some `k`. -/
theorem isLowerSubpartition_iff {μ lam : YoungDiagram} :
    IsLowerSubpartition μ lam ↔ ∃ k : ℕ, ∀ i : ℕ, μ.rowLen i = lam.rowLen (i + k) :=
  Iff.rfl

/-- Lower-subpartition relation characterized by `List.drop` on `rowLens`. -/
theorem isLowerSubpartition_iff_drop {μ lam : YoungDiagram} :
    IsLowerSubpartition μ lam ↔ ∃ k : ℕ, μ.rowLens = lam.rowLens.drop k := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, List.ext_getElem ?_ ?_⟩
    · rw [length_rowLens, List.length_drop, length_rowLens]
      by_cases hkl : k ≤ lam.colLen 0
      · refine le_antisymm ?_ ?_
        · by_contra! hlt
          have hmem : (lam.colLen 0 - k, 0) ∈ μ := mem_iff_lt_colLen.mpr hlt
          have hpos : 0 < μ.rowLen (lam.colLen 0 - k) := mem_iff_lt_rowLen.mp hmem
          rw [hk] at hpos
          have hzero : lam.rowLen ((lam.colLen 0 - k) + k) = 0 :=
            rowLen_eq_zero_iff.mpr (by omega)
          omega
        · by_contra! hlt
          have hmem : (μ.colLen 0 + k, 0) ∈ lam := mem_iff_lt_colLen.mpr (by omega)
          have hpos : 0 < lam.rowLen (μ.colLen 0 + k) := mem_iff_lt_rowLen.mp hmem
          rw [← hk] at hpos
          have hzero : μ.rowLen (μ.colLen 0) = 0 := rowLen_eq_zero_iff.mpr le_rfl
          omega
      · have hk' : lam.colLen 0 ≤ k := Nat.le_of_not_ge hkl
        have hzero : μ.colLen 0 = 0 := by
          by_contra h0
          have hmem : (0, 0) ∈ μ := mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h0)
          have hpos : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp hmem
          rw [hk, rowLen_eq_zero_iff.mpr (by omega)] at hpos
          omega
        omega
    · intro i hi₁ hi₂
      rw [get_rowLens, List.getElem_drop, get_rowLens, hk, add_comm]
  · rintro ⟨k, hk⟩
    refine ⟨k, fun i ↦ ?_⟩
    rw [← getD_rowLens, ← getD_rowLens, hk, List.getD_eq_getElem?_getD,
      List.getElem?_drop, ← List.getD_eq_getElem?_getD, add_comm]

/-- `μ` is a lower subpartition of `lam` iff `μ` arises by iterating `eraseFirstRow`. -/
theorem isLowerSubpartition_iff_eraseFirstRow_iterate {μ lam : YoungDiagram} :
    IsLowerSubpartition μ lam ↔ ∃ k : ℕ, μ = (eraseFirstRow^[k]) lam := by
  have hrow : ∀ k i : ℕ, ((eraseFirstRow^[k]) lam).rowLen i = lam.rowLen (i + k) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', rowLen_eraseFirstRow, ih]
      congr 1
      omega
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, rowLen_injective (funext fun i ↦ (hk i).trans (hrow k i).symm)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, hrow k⟩

/-- Decidability instance for `IsLowerSubpartition μ lam`. -/
instance instDecidableIsLowerSubpartition (μ lam : YoungDiagram) :
    Decidable (IsLowerSubpartition μ lam) :=
  decidable_of_iff (∃ k : Fin (lam.colLen 0 + 1), μ.rowLens = lam.rowLens.drop k.val) <| by
    rw [isLowerSubpartition_iff_drop]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k.val, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hle : k ≤ lam.colLen 0
      · exact ⟨⟨k, Nat.lt_succ_of_le hle⟩, hk⟩
      · refine ⟨⟨lam.colLen 0, Nat.lt_succ_self _⟩, ?_⟩
        have hk' : lam.rowLens.length ≤ k := by
          rw [length_rowLens]
          omega
        rw [hk, List.drop_eq_nil_of_le hk',
          List.drop_eq_nil_of_le (by rw [length_rowLens])]

/-- Every Young diagram is a lower subpartition of itself. -/
@[simp, refl]
theorem isLowerSubpartition_refl (lam : YoungDiagram) : IsLowerSubpartition lam lam :=
  ⟨0, fun _ ↦ rfl⟩

/-- Transitivity of the lower-subpartition relation `IsLowerSubpartition`. -/
@[trans]
theorem IsLowerSubpartition.trans {μ ν lam : YoungDiagram} (h₁ : IsLowerSubpartition μ ν)
    (h₂ : IsLowerSubpartition ν lam) : IsLowerSubpartition μ lam := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨k₁ + k₂, fun i ↦ ?_⟩
  rw [hk₁, hk₂, add_assoc]

/-- Every lower subpartition of `lam` is a subpartition of `lam`. -/
theorem IsLowerSubpartition.isSubpartition {μ lam : YoungDiagram} (h : IsLowerSubpartition μ lam) :
    IsSubpartition μ lam := by
  obtain ⟨k, hk⟩ := isLowerSubpartition_iff_drop.mp h
  rw [isSubpartition_iff, hk]
  exact List.drop_sublist _ _

/-- Antisymmetry of `IsLowerSubpartition`: mutually lower-subpartition diagrams agree. -/
theorem IsLowerSubpartition.antisymm {μ lam : YoungDiagram} (h₁ : IsLowerSubpartition μ lam)
    (h₂ : IsLowerSubpartition lam μ) : μ = lam :=
  h₁.isSubpartition.antisymm h₂.isSubpartition

/-- The empty Young diagram `⊥` is a lower subpartition of every Young diagram. -/
@[simp]
theorem bot_isLowerSubpartition (lam : YoungDiagram) : IsLowerSubpartition ⊥ lam :=
  ⟨lam.colLen 0, fun i ↦ by
    rw [rowLen_bot, rowLen_eq_zero_iff.mpr (by omega)]⟩

/-- Deleting the top row produces a lower subpartition of `lam`. -/
theorem eraseFirstRow_isLowerSubpartition (lam : YoungDiagram) :
    IsLowerSubpartition lam.eraseFirstRow lam :=
  ⟨1, fun i ↦ rowLen_eraseFirstRow lam i⟩

/-- Deleting the top row produces a subpartition of `lam`. -/
theorem eraseFirstRow_isSubpartition (lam : YoungDiagram) :
    IsSubpartition lam.eraseFirstRow lam :=
  (eraseFirstRow_isLowerSubpartition lam).isSubpartition

/-- A Young diagram `lam` is **wide** if every subpartition `μ` of `lam` dominates its transpose
`μ.transpose`. -/
def IsWide (lam : YoungDiagram) : Prop :=
  ∀ μ : YoungDiagram, IsSubpartition μ lam → μ.Dominates μ.transpose

/-- Definitional unfolding of `IsWide lam`. -/
theorem isWide_def (lam : YoungDiagram) :
    IsWide lam ↔ ∀ μ : YoungDiagram, IsSubpartition μ lam → μ.Dominates μ.transpose :=
  Iff.rfl

/-- `lam` is wide iff every subpartition `μ` of `lam` dominates `μ.transpose`. -/
theorem isWide_iff {lam : YoungDiagram} :
    IsWide lam ↔ ∀ μ : YoungDiagram, IsSubpartition μ lam → μ.Dominates μ.transpose :=
  Iff.rfl

/-- The empty Young diagram `⊥` is wide. -/
@[simp]
theorem isWide_bot : IsWide ⊥ := fun μ hμ ↦ by
  rw [isSubpartition_bot_iff.mp hμ]
  have htr : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
  exact htr ▸ dominates_refl ⊥

/-- Every wide Young diagram dominates its transpose. -/
theorem IsWide.dominates_transpose {lam : YoungDiagram} (h : IsWide lam) :
    lam.Dominates lam.transpose :=
  h lam (isSubpartition_refl lam)

/-- In a wide Young diagram `lam`, the number of rows is at most the first-row length. -/
theorem IsWide.colLen_zero_le_rowLen_zero {lam : YoungDiagram} (h : IsWide lam) :
    lam.colLen 0 ≤ lam.rowLen 0 := by
  have hdom := h.dominates_transpose
  rw [dominates_iff] at hdom
  simpa [rowLen_transpose] using hdom 1

/-- Any subpartition of a wide Young diagram is wide. -/
theorem IsWide.isSubpartition {μ lam : YoungDiagram} (hlam : IsWide lam)
    (hμ : IsSubpartition μ lam) : IsWide μ :=
  fun ν hν ↦ hlam ν (hν.trans hμ)

/-- Any lower subpartition of a wide Young diagram is wide. -/
theorem IsWide.isLowerSubpartition {μ lam : YoungDiagram} (hlam : IsWide lam)
    (hμ : IsLowerSubpartition μ lam) : IsWide μ :=
  hlam.isSubpartition hμ.isSubpartition

/-- Erasing the top row of a wide Young diagram preserves wideness. -/
theorem IsWide.eraseFirstRow {lam : YoungDiagram} (hlam : IsWide lam) :
    IsWide lam.eraseFirstRow :=
  hlam.isSubpartition (eraseFirstRow_isSubpartition lam)

/-! ### Latin Tableaux of Prescribed Shape and Type -/

/-- A **Latin tableau** of shape `shape` and type `type` is a filling of `shape.cells` with
positive natural numbers such that each integer `k ≥ 1` appears `type.rowLen (k - 1)` times and
no integer repeats within any row or column (values outside `shape` are canonicalized to `0`). -/
@[ext]
structure LatinTableauOfType (shape type : YoungDiagram) where
  /-- Entry at cell `(i, j)` (canonicalized to `0` outside `shape`). -/
  val : ℕ → ℕ → ℕ
  /-- Entries outside `shape` are `0`. -/
  val_eq_zero_of_notMem : ∀ i j : ℕ, (i, j) ∉ shape → val i j = 0
  /-- Every entry inside `shape` is positive. -/
  val_pos_of_mem : ∀ i j : ℕ, (i, j) ∈ shape → 0 < val i j
  /-- Entries within each row of `shape` are pairwise distinct. -/
  row_injOn : ∀ i : ℕ, Set.InjOn (fun j ↦ val i j) {j | (i, j) ∈ shape}
  /-- Entries within each column of `shape` are pairwise distinct. -/
  col_injOn : ∀ j : ℕ, Set.InjOn (fun i ↦ val i j) {i | (i, j) ∈ shape}
  /-- Each symbol `k ≥ 1` appears `type.rowLen (k - 1)` times in `shape`. -/
  count_eq : ∀ k : ℕ, 0 < k → (shape.cells.filter fun c ↦ val c.1 c.2 = k).card =
    type.rowLen (k - 1)

namespace LatinTableauOfType

variable {shape type : YoungDiagram}

/-- Every cell entry inside `shape` in a `LatinTableauOfType` is positive. -/
theorem val_pos (T : LatinTableauOfType shape type) {i j : ℕ} (h : (i, j) ∈ shape) :
    0 < T.val i j :=
  T.val_pos_of_mem i j h

/-- Every cell entry in a `LatinTableauOfType shape type` is at most `type.colLen 0`. -/
theorem val_le_colLen_type (T : LatinTableauOfType shape type) {i j : ℕ} (h : (i, j) ∈ shape) :
    T.val i j ≤ type.colLen 0 := by
  by_contra! hgt
  have hpos : 0 < (shape.cells.filter fun c ↦ T.val c.1 c.2 = T.val i j).card :=
    Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨(mem_cells _).mpr h, rfl⟩⟩
  rw [T.count_eq (T.val i j) (T.val_pos h), rowLen_eq_zero_iff.mpr (by omega)] at hpos
  omega

/-- Every cell entry in `shape` lies in `1, ..., type.colLen 0`. -/
theorem val_mem_Icc_type (T : LatinTableauOfType shape type) {i j : ℕ} (h : (i, j) ∈ shape) :
    T.val i j ∈ Finset.Icc 1 (type.colLen 0) :=
  Finset.mem_Icc.mpr ⟨T.val_pos h, T.val_le_colLen_type h⟩

/-- Distinct columns in the same row of a `LatinTableauOfType` hold distinct entries. -/
theorem row_ne (T : LatinTableauOfType shape type) {i j₁ j₂ : ℕ}
    (h₁ : (i, j₁) ∈ shape) (h₂ : (i, j₂) ∈ shape) (hne : j₁ ≠ j₂) :
    T.val i j₁ ≠ T.val i j₂ :=
  fun heq ↦ hne (T.row_injOn i h₁ h₂ heq)

/-- Distinct rows in the same column of a `LatinTableauOfType` hold distinct entries. -/
theorem col_ne (T : LatinTableauOfType shape type) {i₁ i₂ j : ℕ}
    (h₁ : (i₁, j) ∈ shape) (h₂ : (i₂, j) ∈ shape) (hne : i₁ ≠ i₂) :
    T.val i₁ j ≠ T.val i₂ j :=
  fun heq ↦ hne (T.col_injOn j h₁ h₂ heq)

/-- A `LatinTableauOfType shape type` exists only when `shape.card = type.card`. -/
theorem card_eq_card_of_nonempty (T : LatinTableauOfType shape type) :
    shape.card = type.card := by
  have hmaps : ∀ c ∈ shape.cells, T.val c.1 c.2 ∈ Finset.Icc 1 (type.colLen 0) := fun c hc ↦
    T.val_mem_Icc_type ((mem_cells _).mp hc)
  change shape.cells.card = type.card
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum : ∑ k ∈ Finset.Icc 1 (type.colLen 0),
      (shape.cells.filter fun c ↦ T.val c.1 c.2 = k).card =
      ∑ k ∈ Finset.Icc 1 (type.colLen 0), type.rowLen (k - 1) :=
    Finset.sum_congr rfl fun k hk ↦ T.count_eq k (Finset.mem_Icc.mp hk).1
  rw [hsum, card_eq_sum_range_rowLen type le_rfl]
  refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
    exact Finset.mem_range.mpr (by omega)
  · rcases Finset.mem_Icc.mp hk₁ with ⟨h1₁, _⟩
    rcases Finset.mem_Icc.mp hk₂ with ⟨h1₂, _⟩
    omega
  · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hm⟩, by simp⟩

/-- Embed a `LatinTableauOfType shape type` as a function on `shape.cells`. -/
def toFunSubtype (T : LatinTableauOfType shape type) :
    shape.cells → Fin (type.colLen 0 + 1) :=
  fun c ↦ ⟨T.val c.val.1 c.val.2,
    Nat.lt_succ_of_le (T.val_le_colLen_type ((mem_cells _).mp c.property))⟩

/-- The cell-function embedding `toFunSubtype` is injective. -/
theorem toFunSubtype_injective :
    Function.Injective (toFunSubtype (shape := shape) (type := type)) := by
  intro T₁ T₂ h
  ext i j
  by_cases hij : (i, j) ∈ shape
  · have hc := congrFun h ⟨(i, j), (mem_cells _).mpr hij⟩
    exact congrArg Fin.val hc
  · rw [T₁.val_eq_zero_of_notMem i j hij, T₂.val_eq_zero_of_notMem i j hij]

/-- Decidable equality on `LatinTableauOfType shape type`. -/
instance instDecidableEq (shape type : YoungDiagram) :
    DecidableEq (LatinTableauOfType shape type) := by
  classical
  exact Function.Injective.decidableEq (toFunSubtype_injective (shape := shape) (type := type))

/-- Finiteness instance for `LatinTableauOfType shape type`. -/
noncomputable instance instFintype (shape type : YoungDiagram) :
    Fintype (LatinTableauOfType shape type) := by
  classical
  exact Fintype.ofInjective (toFunSubtype (shape := shape) (type := type))
    (toFunSubtype_injective (shape := shape) (type := type))

end LatinTableauOfType

/-- A **Latin tableau** of shape `lam` is a Latin tableau of shape `lam` and type `lam.transpose`,
so each symbol `1 ≤ k ≤ lam.rowLen 0` occurs `lam.colLen (k - 1)` times. -/
abbrev LatinTableau (lam : YoungDiagram) : Type :=
  LatinTableauOfType lam lam.transpose

/-- A Young diagram `lam` is **Latin** if it admits a Latin tableau of shape `lam` and type
`lam.transpose`. -/
def IsLatin (lam : YoungDiagram) : Prop :=
  Nonempty (LatinTableau lam)

/-- Unfolding lemma for `IsLatin`. -/
theorem isLatin_def (lam : YoungDiagram) : IsLatin lam ↔ Nonempty (LatinTableau lam) :=
  Iff.rfl

/-- A Young diagram `lam` is Latin iff `LatinTableau lam` is nonempty. -/
@[grind =]
theorem isLatin_iff {lam : YoungDiagram} : IsLatin lam ↔ Nonempty (LatinTableau lam) :=
  Iff.rfl

/-- Number of Latin tableaux of shape `shape` and type `type`. -/
noncomputable def ltCountOfType (shape type : YoungDiagram) : ℕ :=
  Fintype.card (LatinTableauOfType shape type)

/-- Definitional unfolding of `ltCountOfType`. -/
theorem ltCountOfType_def (shape type : YoungDiagram) :
    ltCountOfType shape type = Fintype.card (LatinTableauOfType shape type) :=
  (rfl)

/-- Number `LT(lam)` of Latin tableaux of shape `lam` and type `lam.transpose`. -/
noncomputable def ltCount (lam : YoungDiagram) : ℕ :=
  Fintype.card (LatinTableau lam)

/-- Definitional unfolding of `ltCount`. -/
theorem ltCount_def (lam : YoungDiagram) : ltCount lam = Fintype.card (LatinTableau lam) :=
  (rfl)

/-- A Young diagram `lam` is Latin iff `0 < ltCount lam`. -/
theorem isLatin_iff_ltCount_pos {lam : YoungDiagram} : IsLatin lam ↔ 0 < ltCount lam := by
  rw [isLatin_iff, ltCount_def, Fintype.card_pos_iff]

/-- Every cell in row `i` of a `LatinTableau lam` contains an entry in `1, ..., lam.rowLen i`. -/
theorem LatinTableau.val_mem_Icc_rowLen {lam : YoungDiagram} (T : LatinTableau lam) {i j : ℕ}
    (h : (i, j) ∈ lam) : T.val i j ∈ Finset.Icc 1 (lam.rowLen i) := by
  refine Finset.mem_Icc.mpr ⟨T.val_pos h, ?_⟩
  by_contra! hgt
  set k := lam.rowLen i
  have hi0 : i < lam.colLen 0 := lt_colLen_zero_of_mem h
  have hsum_col : (lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).card =
      (lam.cells.filter fun p ↦ p.2 < k).card := by
    have h1 : (lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).card =
        ∑ m ∈ Finset.Icc 1 k, (lam.cells.filter fun p ↦ T.val p.1 p.2 = m).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ T.val p.1 p.2) (t := Finset.Icc 1 k)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1
        ext p
        simp only [Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨hp, _, heq⟩ ↦ ⟨hp, heq⟩,
          fun ⟨hp, heq⟩ ↦ ⟨hp, heq ▸ (Finset.mem_Icc.mp hm).2, heq⟩⟩
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_mem, _⟩
        exact Finset.mem_Icc.mpr ⟨T.val_pos ((mem_cells _).mp hp_mem), by assumption⟩
    have h2 : (lam.cells.filter fun p ↦ p.2 < k).card =
        ∑ m ∈ Finset.Icc 1 k, lam.colLen (m - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ p.2 + 1) (t := Finset.Icc 1 k)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        have hfib : ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.2 + 1 = m) =
            (Finset.range (lam.colLen (m - 1))).image fun r ↦ (r, m - 1) := by
          ext ⟨r, c⟩
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_cells,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hrc, _⟩, hcm⟩
            have hce : c = m - 1 := by omega
            subst hce
            exact ⟨r, mem_iff_lt_colLen.mp hrc, rfl, rfl⟩
          · rintro ⟨r', hr', rfl, rfl⟩
            exact ⟨⟨mem_iff_lt_colLen.mpr hr', by omega⟩, by omega⟩
        rw [hfib, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_range]
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hp_lt⟩
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hp_lt⟩
    rw [h1, h2]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simpa [rowLen_transpose] using T.count_eq m (Finset.mem_Icc.mp hm).1
  have hmaps_row : ∀ p ∈ lam.cells.filter (fun p ↦ T.val p.1 p.2 ≤ k),
      p.1 ∈ Finset.range (lam.colLen 0) := fun p hp ↦
    Finset.mem_range.mpr (lt_colLen_zero_of_mem ((mem_cells _).mp (Finset.mem_filter.mp hp).1))
  have hmaps_col : ∀ p ∈ lam.cells.filter (fun p ↦ p.2 < k),
      p.1 ∈ Finset.range (lam.colLen 0) := fun p hp ↦
    Finset.mem_range.mpr (lt_colLen_zero_of_mem ((mem_cells _).mp (Finset.mem_filter.mp hp).1))
  rw [Finset.card_eq_sum_card_fiberwise hmaps_row,
    Finset.card_eq_sum_card_fiberwise hmaps_col] at hsum_col
  have hle_fib : ∀ r ∈ Finset.range (lam.colLen 0),
      ((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = r).card ≤
      ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.1 = r).card := by
    intro r _
    have hright : ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.1 = r).card =
        min k (lam.rowLen r) := by
      have hfib : ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.1 = r) =
          (Finset.range (min k (lam.rowLen r))).image fun c ↦ (r, c) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_cells,
          Prod.mk.injEq, lt_min_iff]
        constructor
        · rintro ⟨⟨hab, hbk⟩, rfl⟩
          exact ⟨b, ⟨hbk, mem_iff_lt_rowLen.mp hab⟩, rfl, rfl⟩
        · rintro ⟨c, ⟨hck, hcr⟩, rfl, rfl⟩
          exact ⟨⟨mem_iff_lt_rowLen.mpr hcr, hck⟩, rfl⟩
      rw [hfib, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_range]
    rw [hright, le_min_iff]
    constructor
    · have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ T.val p.1 p.2)
          (((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = r) :
            Set (ℕ × ℕ)) := by
        rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Finset.coe_filter, Finset.mem_filter, mem_cells, Set.mem_ofPred_eq] at h₁ h₂
        obtain ⟨⟨h₁m, _⟩, h₁r⟩ := h₁
        obtain ⟨⟨h₂m, _⟩, h₂r⟩ := h₂
        dsimp only at heq h₁r h₂r
        subst h₁r
        subst h₂r
        exact Prod.ext rfl (T.row_injOn _ h₁m h₂m heq)
      have hsub_img : (((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = r).image
          fun p ↦ T.val p.1 p.2) ⊆ Finset.Icc 1 k := by
        intro v hv
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
        have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1)
        exact Finset.mem_Icc.mpr ⟨T.val_pos ((mem_cells _).mp hp'.1), hp'.2⟩
      calc (((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = r).card)
          = (((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = r).image
              fun p ↦ T.val p.1 p.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub_img
        _ = k := Nat.card_Icc 1 k
    · have hsub_row : ((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = r) ⊆
          (Finset.range (lam.rowLen r)).image fun c ↦ (r, c) := by
        rintro ⟨a, b⟩ hp
        have hp' := Finset.mem_filter.mp hp
        have hab := (Finset.mem_filter.mp hp'.1).1
        have har : a = r := hp'.2
        subst har
        exact Finset.mem_image.mpr
          ⟨b, Finset.mem_range.mpr (mem_iff_lt_rowLen.mp ((mem_cells _).mp hab)), rfl⟩
      calc (((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = r).card)
          ≤ ((Finset.range (lam.rowLen r)).image fun c ↦ (r, c)).card :=
              Finset.card_le_card hsub_row
        _ = lam.rowLen r := by
              rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_range]
  have hstrict_i :
      ((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = i).card <
      ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.1 = i).card := by
    have hsub : ((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = i) ⊂
        (Finset.range k).image fun c ↦ (i, c) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(i, j), Finset.mem_image.mpr ⟨j,
          Finset.mem_range.mpr (mem_iff_lt_rowLen.mp h), rfl⟩,
          fun hmem ↦ ?_⟩
        have hle' := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        dsimp only at hle'
        omega
      · rintro ⟨a, b⟩ hp
        have hp' := Finset.mem_filter.mp hp
        have hab := (Finset.mem_filter.mp hp'.1).1
        have hai : a = i := hp'.2
        subst hai
        exact Finset.mem_image.mpr
          ⟨b, Finset.mem_range.mpr (mem_iff_lt_rowLen.mp ((mem_cells _).mp hab)), rfl⟩
    have hright_i : ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.1 = i).card = k := by
      have hfib : ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.1 = i) =
          (Finset.range k).image fun c ↦ (i, c) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_cells, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hab, hbk⟩, rfl⟩
          exact ⟨b, hbk, rfl, rfl⟩
        · rintro ⟨c, hck, rfl, rfl⟩
          exact ⟨⟨mem_iff_lt_rowLen.mpr hck, hck⟩, rfl⟩
      rw [hfib, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_range]
    calc (((lam.cells.filter fun p ↦ T.val p.1 p.2 ≤ k).filter fun p ↦ p.1 = i).card)
        < ((Finset.range k).image fun c ↦ (i, c)).card := Finset.card_lt_card hsub
      _ = k := by
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_range]
      _ = ((lam.cells.filter fun p ↦ p.2 < k).filter fun p ↦ p.1 = i).card := hright_i.symm
  have hsum_lt := Finset.sum_lt_sum hle_fib ⟨i, Finset.mem_range.mpr hi0, hstrict_i⟩
  omega

/-- Each row `i` of a `LatinTableau lam` contains every integer in `1, ..., lam.rowLen i`
exactly once. -/
theorem LatinTableau.row_image_eq_Icc {lam : YoungDiagram} (T : LatinTableau lam) (i : ℕ) :
    ((Finset.range (lam.rowLen i)).image fun j ↦ T.val i j) = Finset.Icc 1 (lam.rowLen i) := by
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact T.val_mem_Icc_rowLen (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
  · rw [Finset.card_image_of_injOn, Finset.card_range, Nat.card_Icc]
    · simp
    · intro j₁ hj₁ j₂ hj₂ heq
      exact T.row_injOn i (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj₁))
        (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj₂)) heq

/-- Construct a `LatinTableau lam` directly from the row-content characterization: each row `i`
maps `0, ..., lam.rowLen i - 1` into `{1, ..., lam.rowLen i}` injectively, and columns are
injective. -/
def LatinTableau.mkOfRowIcc {lam : YoungDiagram} (val : ℕ → ℕ → ℕ)
    (hzero : ∀ i j : ℕ, (i, j) ∉ lam → val i j = 0)
    (hmem : ∀ i j : ℕ, (i, j) ∈ lam → val i j ∈ Finset.Icc 1 (lam.rowLen i))
    (hrow : ∀ i : ℕ, Set.InjOn (fun j ↦ val i j) {j | (i, j) ∈ lam})
    (hcol : ∀ j : ℕ, Set.InjOn (fun i ↦ val i j) {i | (i, j) ∈ lam}) :
    LatinTableau lam where
  val := val
  val_eq_zero_of_notMem := hzero
  val_pos_of_mem i j hij := (Finset.mem_Icc.mp (hmem i j hij)).1
  row_injOn := hrow
  col_injOn := hcol
  count_eq k hk := by
    rw [rowLen_transpose]
    have hrow_iff : ∀ i, i < lam.colLen (k - 1) ↔
        ∃ j, (i, j) ∈ lam ∧ val i j = k := by
      intro i
      constructor
      · intro hi
        have hik : k ≤ lam.rowLen i := by
          have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
          omega
        have himg : ((Finset.range (lam.rowLen i)).image fun j ↦ val i j) =
            Finset.Icc 1 (lam.rowLen i) := by
          refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
            exact hmem i j (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
          · rw [Finset.card_image_of_injOn, Finset.card_range, Nat.card_Icc]
            · simp
            · intro j₁ hj₁ j₂ hj₂ heq
              exact hrow i (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj₁))
                (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj₂)) heq
        have hk_mem : k ∈ (Finset.range (lam.rowLen i)).image (fun j ↦ val i j) := by
          rw [himg]
          exact Finset.mem_Icc.mpr ⟨hk, hik⟩
        obtain ⟨j, hj, hjval⟩ := Finset.mem_image.mp hk_mem
        exact ⟨j, mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj), hjval⟩
      · rintro ⟨j, hij, rfl⟩
        have hle := (Finset.mem_Icc.mp (hmem i j hij)).2
        have hik : (i, val i j - 1) ∈ lam := mem_iff_lt_rowLen.mpr (by omega)
        exact mem_iff_lt_colLen.mp hik
    have hbij : (lam.cells.filter fun c ↦ val c.1 c.2 = k).card =
        (Finset.range (lam.colLen (k - 1))).card := by
      refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ ha ↦ ?_)
        (fun i hi ↦ ?_)
      · rcases Finset.mem_filter.mp hc with ⟨hc_mem, hc_val⟩
        exact Finset.mem_range.mpr ((hrow_iff c.1).mpr ⟨c.2, (mem_cells _).mp hc_mem, hc_val⟩)
      · rcases Finset.mem_filter.mp hc₁ with ⟨h₁, hv₁⟩
        rcases Finset.mem_filter.mp hc₂ with ⟨h₂, hv₂⟩
        have hb : c₁.2 = c₂.2 := by
          have h₁' : (c₁.1, c₁.2) ∈ lam := (mem_cells _).mp h₁
          have h₂' : (c₁.1, c₂.2) ∈ lam := ha ▸ (mem_cells _).mp h₂
          have hv₂' : val c₁.1 c₂.2 = k := ha ▸ hv₂
          exact hrow c₁.1 h₁' h₂' (hv₁.trans hv₂'.symm)
        exact Prod.ext ha hb
      · obtain ⟨j, hij, hjval⟩ := (hrow_iff i).mp (Finset.mem_range.mp hi)
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨(mem_cells _).mpr hij, hjval⟩, rfl⟩
    rw [hbij, Finset.card_range]

/-- Entry lookup for `LatinTableau.mkOfRowIcc`. -/
@[simp]
theorem LatinTableau.mkOfRowIcc_val {lam : YoungDiagram} (val : ℕ → ℕ → ℕ)
    (hzero : ∀ i j : ℕ, (i, j) ∉ lam → val i j = 0)
    (hmem : ∀ i j : ℕ, (i, j) ∈ lam → val i j ∈ Finset.Icc 1 (lam.rowLen i))
    (hrow : ∀ i : ℕ, Set.InjOn (fun j ↦ val i j) {j | (i, j) ∈ lam})
    (hcol : ∀ j : ℕ, Set.InjOn (fun i ↦ val i j) {i | (i, j) ∈ lam})
    (i j : ℕ) :
    (LatinTableau.mkOfRowIcc val hzero hmem hrow hcol).val i j = val i j :=
  (rfl)

/-! ### Subpartition Restriction and Reiner's Theorem -/

/-- Restricting a `LatinTableau lam` along a strictly increasing row-selection `f : ℕ → ℕ` for a
subpartition `μ` yields a `LatinTableau μ`. -/
noncomputable def LatinTableau.restrictSubpartition {μ lam : YoungDiagram} (T : LatinTableau lam)
    (hμ : IsSubpartition μ lam) : LatinTableau μ := by
  classical
  have hex := isSubpartition_iff_exists_strictMono.mp hμ
  let f := Classical.choose hex
  have hf : StrictMono f := (Classical.choose_spec hex).1
  have hspec : ∀ i < μ.colLen 0, f i < lam.colLen 0 ∧ μ.rowLen i = lam.rowLen (f i) :=
    (Classical.choose_spec hex).2
  refine LatinTableau.mkOfRowIcc
    (fun i j ↦ if (i, j) ∈ μ then T.val (f i) j else 0)
    (fun i j hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij)
    (fun i j hij ↦ ?_)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ ?_)
  · simp only [hij, ↓reduceIte]
    have hi0 : i < μ.colLen 0 := lt_colLen_zero_of_mem hij
    have hrow_eq : μ.rowLen i = lam.rowLen (f i) := (hspec i hi0).2
    have hmem_lam : (f i, j) ∈ lam := mem_iff_lt_rowLen.mpr
      (hrow_eq ▸ mem_iff_lt_rowLen.mp hij)
    simpa [hrow_eq] using T.val_mem_Icc_rowLen hmem_lam
  · have hj₁' : (i, j₁) ∈ μ := hj₁
    have hj₂' : (i, j₂) ∈ μ := hj₂
    simp only [hj₁', hj₂', ↓reduceIte] at heq
    have hi0 : i < μ.colLen 0 := lt_colLen_zero_of_mem hj₁'
    have hrow_eq : μ.rowLen i = lam.rowLen (f i) := (hspec i hi0).2
    have h₁ : (f i, j₁) ∈ lam := mem_iff_lt_rowLen.mpr (hrow_eq ▸ mem_iff_lt_rowLen.mp hj₁')
    have h₂ : (f i, j₂) ∈ lam := mem_iff_lt_rowLen.mpr (hrow_eq ▸ mem_iff_lt_rowLen.mp hj₂')
    exact T.row_injOn (f i) h₁ h₂ heq
  · have hi₁' : (i₁, j) ∈ μ := hi₁
    have hi₂' : (i₂, j) ∈ μ := hi₂
    simp only [hi₁', hi₂', ↓reduceIte] at heq
    have hi₁0 : i₁ < μ.colLen 0 := lt_colLen_zero_of_mem hi₁'
    have hi₂0 : i₂ < μ.colLen 0 := lt_colLen_zero_of_mem hi₂'
    have h₁ : (f i₁, j) ∈ lam := mem_iff_lt_rowLen.mpr
      ((hspec i₁ hi₁0).2 ▸ mem_iff_lt_rowLen.mp hi₁')
    have h₂ : (f i₂, j) ∈ lam := mem_iff_lt_rowLen.mpr
      ((hspec i₂ hi₂0).2 ▸ mem_iff_lt_rowLen.mp hi₂')
    exact hf.injective (T.col_injOn j h₁ h₂ heq)

/-- If `lam` is Latin and `μ` is a subpartition of `lam`, then `μ` is also Latin. -/
theorem IsLatin.isSubpartition {μ lam : YoungDiagram} (hlam : IsLatin lam)
    (hμ : IsSubpartition μ lam) : IsLatin μ :=
  let ⟨T⟩ := hlam
  ⟨T.restrictSubpartition hμ⟩

/-- **Reiner's theorem**: every Latin Young diagram is wide. -/
theorem IsLatin.isWide {lam : YoungDiagram} (hlam : IsLatin lam) : IsWide lam := by
  intro μ hμ
  obtain ⟨S⟩ := hlam.isSubpartition hμ
  rw [dominates_iff]
  intro k
  have hleft : ∑ i ∈ Finset.range k, μ.transpose.rowLen i =
      (μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).card := by
    have h1 : (μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).card =
        ∑ m ∈ Finset.Icc 1 k, (μ.cells.filter fun c ↦ S.val c.1 c.2 = m).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun c ↦ S.val c.1 c.2) (t := Finset.Icc 1 k)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1
        ext c
        simp only [Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨hc, _, heq⟩ ↦ ⟨hc, heq⟩,
          fun ⟨hc, heq⟩ ↦ ⟨hc, heq ▸ (Finset.mem_Icc.mp hm).2, heq⟩⟩
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hc_mem, hc_le⟩
        exact Finset.mem_Icc.mpr ⟨S.val_pos ((mem_cells _).mp hc_mem), hc_le⟩
    rw [h1]
    have h2 : ∑ m ∈ Finset.Icc 1 k, (μ.cells.filter fun c ↦ S.val c.1 c.2 = m).card =
        ∑ m ∈ Finset.Icc 1 k, μ.transpose.rowLen (m - 1) :=
      Finset.sum_congr rfl fun m hm ↦ S.count_eq m (Finset.mem_Icc.mp hm).1
    rw [h2]
    refine (Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
      exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_Icc.mp hm₁ with ⟨h₁, _⟩
      rcases Finset.mem_Icc.mp hm₂ with ⟨h₂, _⟩
      omega
    · refine ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩, by simp⟩
  rw [hleft, sum_range_rowLen_eq_card_filter_fst]
  have hmaps_lhs : ∀ c ∈ μ.cells.filter (fun c ↦ S.val c.1 c.2 ≤ k),
      c.2 ∈ Finset.range (μ.rowLen 0) := fun c hc ↦
    Finset.mem_range.mpr
      ((mem_iff_lt_rowLen.mp ((mem_cells _).mp (Finset.mem_filter.mp hc).1)).trans_le
        (μ.rowLen_anti 0 c.1 c.1.zero_le))
  have hmaps_rhs : ∀ c ∈ μ.cells.filter (fun c ↦ c.1 < k),
      c.2 ∈ Finset.range (μ.rowLen 0) := fun c hc ↦
    Finset.mem_range.mpr
      ((mem_iff_lt_rowLen.mp ((mem_cells _).mp (Finset.mem_filter.mp hc).1)).trans_le
        (μ.rowLen_anti 0 c.1 c.1.zero_le))
  rw [Finset.card_eq_sum_card_fiberwise hmaps_lhs,
    Finset.card_eq_sum_card_fiberwise hmaps_rhs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hfib_rhs : ((μ.cells.filter fun c ↦ c.1 < k).filter fun c ↦ c.2 = j).card =
      min k (μ.colLen j) := by
    have himg : ((μ.cells.filter fun c ↦ c.1 < k).filter fun c ↦ c.2 = j) =
        (Finset.range (min k (μ.colLen j))).image fun i ↦ (i, j) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, lt_min_iff,
        mem_cells, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, hbk⟩, rfl⟩
        exact ⟨a, ⟨hbk, mem_iff_lt_colLen.mp hab⟩, rfl, rfl⟩
      · rintro ⟨i, ⟨hik, hij⟩, rfl, rfl⟩
        exact ⟨⟨mem_iff_lt_colLen.mpr hij, hik⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_range]
  rw [hfib_rhs, le_min_iff]
  constructor
  · have hinj : Set.InjOn (fun c : ℕ × ℕ ↦ S.val c.1 c.2)
        (((μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).filter fun c ↦ c.2 = j) :
          Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Finset.coe_filter, Finset.mem_filter, mem_cells, Set.mem_ofPred_eq] at h₁ h₂
      obtain ⟨⟨h₁m, _⟩, h₁b⟩ := h₁
      obtain ⟨⟨h₂m, _⟩, h₂b⟩ := h₂
      dsimp only at heq h₁b h₂b
      subst h₁b
      subst h₂b
      exact Prod.ext (S.col_injOn _ h₁m h₂m heq) rfl
    have hsub_img : (((μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).filter fun c ↦ c.2 = j).image
        fun c ↦ S.val c.1 c.2) ⊆ Finset.Icc 1 k := by
      intro v hv
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
      have hc' := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
      exact Finset.mem_Icc.mpr ⟨S.val_pos ((mem_cells _).mp hc'.1), hc'.2⟩
    calc (((μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).filter fun c ↦ c.2 = j).card)
        = (((μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).filter fun c ↦ c.2 = j).image
            fun c ↦ S.val c.1 c.2).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub_img
      _ = k := Nat.card_Icc 1 k
  · have hsub_col : ((μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).filter fun c ↦ c.2 = j) ⊆
        (Finset.range (μ.colLen j)).image fun i ↦ (i, j) := by
      rintro ⟨a, b⟩ hc
      have hc' := Finset.mem_filter.mp hc
      have hab := (Finset.mem_filter.mp hc'.1).1
      have hbj : b = j := hc'.2
      subst hbj
      exact Finset.mem_image.mpr
        ⟨a, Finset.mem_range.mpr (mem_iff_lt_colLen.mp ((mem_cells _).mp hab)), rfl⟩
    calc (((μ.cells.filter fun c ↦ S.val c.1 c.2 ≤ k).filter fun c ↦ c.2 = j).card)
        ≤ ((Finset.range (μ.colLen j)).image fun i ↦ (i, j)).card := Finset.card_le_card hsub_col
      _ = μ.colLen j := by
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_range]

/-! ### Base Cases, Witnesses, and the Wide Partition Conjecture -/

/-- The empty Young diagram `⊥` admits a unique empty Latin tableau and is Latin. -/
@[simp]
theorem isLatin_bot : IsLatin ⊥ :=
  ⟨LatinTableau.mkOfRowIcc (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    (fun _ _ h ↦ absurd h (notMem_bot _)) (fun _ _ h ↦ absurd h (notMem_bot _))
    (fun _ _ h ↦ absurd h (notMem_bot _))⟩

/-- The empty Young diagram `⊥` has `ltCount ⊥ = 1`. -/
@[simp]
theorem ltCount_bot : ltCount ⊥ = 1 := by
  rw [ltCount_def, Fintype.card_eq_one_iff]
  refine ⟨LatinTableau.mkOfRowIcc (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    (fun _ _ h ↦ absurd h (notMem_bot _)) (fun _ _ h ↦ absurd h (notMem_bot _))
    (fun _ _ h ↦ absurd h (notMem_bot _)), fun T ↦ ?_⟩
  ext i j
  rw [T.val_eq_zero_of_notMem i j (notMem_bot _)]
  rfl

/-- Positive witness: the `2 × 2` square Young diagram `(2, 2)` is Latin (and hence wide). -/
theorem isLatin_two_two : IsLatin (ofRowLens [2, 2] (by decide)) := by
  let v : ℕ → ℕ → ℕ
    | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 1 | _, _ => 0
  refine ⟨LatinTableau.mkOfRowIcc v (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun j i₁ hi₁ i₂ hi₂ heq ↦ ?_)⟩
  · rw [mem_ofRowLens] at hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [v]
  · rw [mem_ofRowLens] at hij
    obtain ⟨hi, hj⟩ := hij
    rw [rowLen_ofRowLens ⟨i, hi⟩]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      simp_all [v] <;> simp at hi
  · simp only [Set.mem_ofPred_eq, mem_ofRowLens] at hj₁ hj₂
    rcases i with _ | _ | i <;> rcases j₁ with _ | _ | j₁ <;> rcases j₂ with _ | _ | j₂ <;>
      simp_all [v]
  · simp only [Set.mem_ofPred_eq, mem_ofRowLens] at hi₁ hi₂
    rcases j with _ | _ | j <;> rcases i₁ with _ | _ | i₁ <;> rcases i₂ with _ | _ | i₂ <;>
      simp_all [v]

/-- Negative witness: `(4, 1, 1)` is not wide because its subpartition `(1, 1)` fails to dominate
its transpose `(2)`. -/
theorem not_isWide_four_one_one : ¬ IsWide (ofRowLens [4, 1, 1] (by decide)) := by
  intro hw
  have hsub : IsSubpartition (ofRowLens [1, 1] (by decide)) (ofRowLens [4, 1, 1] (by decide)) := by
    rw [isSubpartition_iff, rowLens_ofRowLens_eq_self (by decide),
      rowLens_ofRowLens_eq_self (by decide)]
    exact List.Sublist.cons 4 (List.Sublist.refl [1, 1])
  have hle := (hw.isSubpartition hsub).colLen_zero_le_rowLen_zero
  have hrow0 : (ofRowLens [1, 1] (by decide)).rowLen 0 = 1 :=
    rowLen_ofRowLens ⟨0, by decide⟩
  have hcol0 : (ofRowLens [1, 1] (by decide)).colLen 0 = 2 := by
    rw [← length_rowLens, rowLens_ofRowLens_eq_self (by decide)]
    rfl
  omega

end YoungDiagram

namespace Nat.Partition

/-- An integer partition `p : n.Partition` is **wide** if its Young diagram is wide. -/
def IsWide {n : ℕ} (p : n.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsWide

/-- Definitional characterization of `Nat.Partition.IsWide`. -/
theorem isWide_def {n : ℕ} (p : n.Partition) :
    p.IsWide ↔ (YoungDiagram.ofPartition p).IsWide :=
  Iff.rfl

/-- An integer partition `p : n.Partition` is wide iff its Young diagram is wide. -/
@[simp, grind =]
theorem isWide_iff {n : ℕ} {p : n.Partition} :
    p.IsWide ↔ (YoungDiagram.ofPartition p).IsWide :=
  Iff.rfl

/-- An integer partition `p : n.Partition` is **Latin** if its Young diagram is Latin. -/
def IsLatin {n : ℕ} (p : n.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsLatin

/-- Definitional characterization of `Nat.Partition.IsLatin`. -/
theorem isLatin_def {n : ℕ} (p : n.Partition) :
    p.IsLatin ↔ (YoungDiagram.ofPartition p).IsLatin :=
  Iff.rfl

/-- An integer partition `p : n.Partition` is Latin iff its Young diagram is Latin. -/
@[simp, grind =]
theorem isLatin_iff {n : ℕ} {p : n.Partition} :
    p.IsLatin ↔ (YoungDiagram.ofPartition p).IsLatin :=
  Iff.rfl

/-- Every Latin integer partition is wide. -/
theorem IsLatin.isWide {n : ℕ} {p : n.Partition} (h : p.IsLatin) : p.IsWide :=
  YoungDiagram.IsLatin.isWide h

end Nat.Partition

namespace YoungDiagram

/-- **Wide Partition Conjecture on Free Matroids** (Chow--Fan--Goemans--Vondrák, *Adv. Appl. Math.*
31 (2003), 334--358): every wide Young diagram admits a Latin tableau, equivalently `lam.IsLatin ↔
lam.IsWide` for all `lam : YoungDiagram`. -/
def WPCFreeMatroidsConjecture : Prop :=
  ∀ lam : YoungDiagram, lam.IsLatin ↔ lam.IsWide

/-- Logical characterization of `WPCFreeMatroidsConjecture`. -/
theorem wpcFreeMatroidsConjecture_iff :
    WPCFreeMatroidsConjecture ↔ ∀ lam : YoungDiagram, lam.IsLatin ↔ lam.IsWide :=
  Iff.rfl

/-- Explicit propositional definition of `WPCFreeMatroidsConjecture`. -/
theorem wpcFreeMatroidsConjecture_def :
    WPCFreeMatroidsConjecture = (∀ lam : YoungDiagram, lam.IsLatin ↔ lam.IsWide) :=
  (rfl)

/-- By Reiner's theorem (`YoungDiagram.IsLatin.isWide`), `WPCFreeMatroidsConjecture` is equivalent
to the implication that every wide Young diagram is Latin. -/
theorem wpcFreeMatroidsConjecture_iff_forall_isWide :
    WPCFreeMatroidsConjecture ↔ ∀ lam : YoungDiagram, lam.IsWide → lam.IsLatin :=
  ⟨fun h lam hw ↦ (h lam).mpr hw, fun h lam ↦ ⟨IsLatin.isWide, h lam⟩⟩

/-- Equivalence between the `YoungDiagram` and `Nat.Partition` formulations of the wide partition
conjecture on free matroids. -/
theorem wpcFreeMatroidsConjecture_iff_partition :
    WPCFreeMatroidsConjecture ↔
      ∀ (n : ℕ) (p : n.Partition), p.IsLatin ↔ p.IsWide := by
  refine ⟨fun h n p ↦ h (ofPartition p), fun h lam ↦ ?_⟩
  have hp := h lam.card (lam.toPartition rfl)
  change (ofPartition (lam.toPartition rfl)).IsLatin ↔
    (ofPartition (lam.toPartition rfl)).IsWide at hp
  rwa [ofPartition_toPartition rfl] at hp

end YoungDiagram
