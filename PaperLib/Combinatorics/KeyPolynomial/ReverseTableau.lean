module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Pi
public import PaperLib.Combinatorics.KeyPolynomial.GreedyMatching
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Reverse Semistandard and Set-Valued Tableaux and Left Keys

This module develops reverse semistandard Young tableaux
(`KeyPolynomial.ReverseSemistandardTableau`), reverse set-valued tableaux
(`KeyPolynomial.ReverseSetValuedTableau`), column-$0$ deletion (`YoungDiagram.shiftLeft`), and
Willis's left-key operator via the column operation `KeyPolynomial.leftKeyStep` together with its
exact equivalence with `KeyPolynomial.greedyMatch` under the Gale suffix-count condition.

## Main declarations

- `YoungDiagram.shiftLeft`: column-$0$ deletion on Young diagrams.
- `KeyPolynomial.ReverseSemistandardTableau`,
  `KeyPolynomial.ReverseSemistandardTableau.colSet`,
  `KeyPolynomial.ReverseSemistandardTableau.descGet`,
  `KeyPolynomial.ReverseSemistandardTableau.ofColSets`,
  `KeyPolynomial.ReverseSemistandardTableau.weight`,
  `KeyPolynomial.ReverseSemistandardTableau.compWeight`,
  `KeyPolynomial.ReverseSemistandardTableau.shiftLeft`,
  `KeyPolynomial.ReverseSemistandardTableau.leftKey`: reverse semistandard Young tableaux, column
  sets, weights, column-$0$ deletion, and Willis's left key.
- `KeyPolynomial.ReverseSetValuedTableau`,
  `KeyPolynomial.ReverseSetValuedTableau.leadingTableau`,
  `KeyPolynomial.ReverseSemistandardTableau.toSetValued`,
  `KeyPolynomial.ReverseSetValuedTableau.weight`,
  `KeyPolynomial.ReverseSetValuedTableau.compWeight`,
  `KeyPolynomial.ReverseSetValuedTableau.excess`,
  `KeyPolynomial.ReverseSetValuedTableau.shiftLeft`,
  `KeyPolynomial.ReverseSetValuedTableau.leftKey`: reverse set-valued tableaux, leading tableaux,
  singleton embedding, weights, excess, and left keys.
- `KeyPolynomial.GaleNatLe`, `KeyPolynomial.leftKeyStep`,
  `KeyPolynomial.leftKeyStep_eq_greedyMatch`, `KeyPolynomial.greedyMatch_mono_left`,
  `KeyPolynomial.leftKeyStep_mono_right`: Gale order on `Finset ℕ`, Willis's column operation, and
  its greedy-matching bridge and monotonicity.

## References

* Jianping Pan, Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued
  tableaux*, arXiv:2206.08993 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Column-0 Deletion on Young Diagrams -/

namespace YoungDiagram

/-- Delete column `0` of a Young diagram `μ` and shift all remaining columns one step left. -/
@[expose]
def shiftLeft (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ 0 < c.2).image fun c ↦ (c.1, c.2 - 1)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, mem_cells] at hcell ⊢
    rcases hcell with ⟨⟨a, b⟩, ⟨hab, hb⟩, hab_eq⟩
    rcases Prod.mk.inj hab_eq with ⟨rfl, rfl⟩
    exact ⟨(i₁, j₁ + 1), ⟨μ.up_left_mem hi (by omega) hab, Nat.succ_pos j₁⟩, rfl⟩

@[simp, grind =] lemma mem_shiftLeft_iff {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ μ.shiftLeft ↔ (i, j + 1) ∈ μ := by
  simp only [← mem_cells, shiftLeft, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  refine ⟨fun ⟨⟨a, b⟩, ⟨hab, hb⟩, ha, hb'⟩ ↦ ?_,
    fun h ↦ ⟨(i, j + 1), ⟨h, Nat.succ_pos j⟩, rfl, rfl⟩⟩
  subst ha hb'; rwa [Nat.sub_add_cancel hb]

@[simp] lemma colLen_shiftLeft (μ : YoungDiagram) (j : ℕ) :
    μ.shiftLeft.colLen j = μ.colLen (j + 1) := by
  have hiff : ∀ i, i < μ.shiftLeft.colLen j ↔ i < μ.colLen (j + 1) := fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_shiftLeft_iff, mem_iff_lt_colLen]
  have h₁ := hiff (μ.shiftLeft.colLen j); have h₂ := hiff (μ.colLen (j + 1)); omega

@[simp] lemma rowLen_shiftLeft (μ : YoungDiagram) (i : ℕ) :
    μ.shiftLeft.rowLen i = μ.rowLen i - 1 := by
  have hiff : ∀ j, j < μ.shiftLeft.rowLen i ↔ j < μ.rowLen i - 1 := fun j ↦ by
    rw [← mem_iff_lt_rowLen, mem_shiftLeft_iff, mem_iff_lt_rowLen]; omega
  have h₁ := hiff (μ.shiftLeft.rowLen i); have h₂ := hiff (μ.rowLen i - 1); omega

/-- Two Young diagrams with equal column lengths in every column coincide. -/
theorem eq_of_colLen_eq {μ ν : YoungDiagram} (h : ∀ j, μ.colLen j = ν.colLen j) : μ = ν := by
  ext ⟨i, j⟩; rw [mem_cells, mem_cells, mem_iff_lt_colLen, mem_iff_lt_colLen, h j]

end YoungDiagram

namespace KeyPolynomial

/-! ### Reverse Semistandard Young Tableaux -/

/-- A reverse semistandard Young tableau (RSSYT), consisting of a `YoungDiagram` shape and an entry
function `ℕ → ℕ → ℕ` that weakly decreases left-to-right along each row, strictly decreases
top-to-bottom down each column, and vanishes outside `shape`. -/
@[ext]
structure ReverseSemistandardTableau where
  /-- The underlying Young diagram shape. -/
  shape : YoungDiagram
  /-- The cell entry function `(i, j) ↦ entry i j`, vanishing outside `shape`. -/
  entry : ℕ → ℕ → ℕ
  /-- Entries weakly decrease left-to-right along each row within `shape`. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ shape → entry i j₂ ≤ entry i j₁
  /-- Entries strictly decrease top-to-bottom down each column within `shape`. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ shape → entry i₂ j < entry i₁ j
  /-- Entries outside `shape` vanish. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ shape → entry i j = 0

namespace ReverseSemistandardTableau

private lemma subset_of_succ_subset {C : ℕ → Finset ℕ} (hsub : ∀ j, C (j + 1) ⊆ C j)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) : C j₂ ⊆ C j₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact (hsub (j₁ + d)).trans ih

/-- Entries weakly decrease left-to-right along each row of `T`. -/
theorem row_weak (T : ReverseSemistandardTableau) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hcell : (i, j₂) ∈ T.shape) : T.entry i j₂ ≤ T.entry i j₁ :=
  hj.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ T.row_weak' h hcell

/-- Entries strictly decrease top-to-bottom down each column of `T`. -/
theorem col_strict (T : ReverseSemistandardTableau) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (hcell : (i₂, j) ∈ T.shape) : T.entry i₂ j < T.entry i₁ j := T.col_strict' hi hcell

/-- Entries weakly decrease top-to-bottom down each column of `T`. -/
theorem col_weak (T : ReverseSemistandardTableau) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂)
    (hcell : (i₂, j) ∈ T.shape) : T.entry i₂ j ≤ T.entry i₁ j :=
  hi.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (T.col_strict h hcell).le

/-- Entries of `T` vanish outside `T.shape`. -/
theorem zeros (T : ReverseSemistandardTableau) {i j : ℕ} (hnot : (i, j) ∉ T.shape) :
    T.entry i j = 0 := T.zeros' hnot

/-- Two reverse semistandard Young tableaux are equal when their shapes agree and their entries
agree on all cells of the shape. -/
theorem ext_cells {T₁ T₂ : ReverseSemistandardTableau} (hsh : T₁.shape = T₂.shape)
    (hent : ∀ p ∈ T₁.shape.cells, T₁.entry p.1 p.2 = T₂.entry p.1 p.2) : T₁ = T₂ := by
  refine ReverseSemistandardTableau.ext hsh (funext fun i ↦ funext fun j ↦ ?_)
  by_cases hij : (i, j) ∈ T₁.shape
  · exact hent (i, j) (YoungDiagram.mem_cells _ |>.mpr hij)
  · rw [T₁.zeros hij, T₂.zeros (hsh ▸ hij)]

/-- Computable decidable equality on `ReverseSemistandardTableau` comparing shapes and cell
entries. -/
instance instDecidableEq : DecidableEq ReverseSemistandardTableau := fun T₁ T₂ ↦
  decidable_of_iff
    (T₁.shape.cells = T₂.shape.cells ∧
      ∀ p ∈ T₁.shape.cells, T₁.entry p.1 p.2 = T₂.entry p.1 p.2)
    ⟨fun ⟨hc, hent⟩ ↦ ext_cells (YoungDiagram.ext hc) hent,
      fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- Entrywise partial order on `ReverseSemistandardTableau` among tableaux of the same shape. -/
instance instPartialOrder : PartialOrder ReverseSemistandardTableau where
  le T₁ T₂ := T₁.shape = T₂.shape ∧ ∀ i j, T₁.entry i j ≤ T₂.entry i j
  le_refl _ := ⟨rfl, fun _ _ ↦ le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun i j ↦ (h₁.2 i j).trans (h₂.2 i j)⟩
  le_antisymm _ _ h₁ h₂ := ReverseSemistandardTableau.ext h₁.1
    (funext fun i ↦ funext fun j ↦ le_antisymm (h₁.2 i j) (h₂.2 i j))

theorem le_def {T₁ T₂ : ReverseSemistandardTableau} :
    T₁ ≤ T₂ ↔ T₁.shape = T₂.shape ∧ ∀ i j, T₁.entry i j ≤ T₂.entry i j := Iff.rfl

theorem le_iff_cells {T₁ T₂ : ReverseSemistandardTableau} :
    T₁ ≤ T₂ ↔ T₁.shape.cells = T₂.shape.cells ∧
      ∀ p ∈ T₁.shape.cells, T₁.entry p.1 p.2 ≤ T₂.entry p.1 p.2 := by
  rw [le_def, YoungDiagram.ext_iff]
  refine and_congr_right fun hcells ↦ ⟨fun h p _ ↦ h p.1 p.2, fun h i j ↦ ?_⟩
  by_cases hij : (i, j) ∈ T₁.shape
  · exact h (i, j) (YoungDiagram.mem_cells _ |>.mpr hij)
  · have hij₂ : (i, j) ∉ T₂.shape := by
      rw [← YoungDiagram.mem_cells, ← hcells, YoungDiagram.mem_cells]; exact hij
    rw [T₁.zeros hij, T₂.zeros hij₂]

/-- Computable decidability of `≤` on `ReverseSemistandardTableau`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : ReverseSemistandardTableau → ReverseSemistandardTableau → Prop) :=
  fun _ _ ↦ decidable_of_iff' _ le_iff_cells

/-- The set of entries appearing in column `j` of `T`. -/
@[expose]
def colSet (T : ReverseSemistandardTableau) (j : ℕ) : Finset ℕ :=
  (Finset.range (T.shape.colLen j)).image fun i ↦ T.entry i j

theorem colSet_def (T : ReverseSemistandardTableau) (j : ℕ) :
    T.colSet j = (Finset.range (T.shape.colLen j)).image fun i ↦ T.entry i j := rfl

private def colImage (T : ReverseSemistandardTableau) (j : ℕ) : Finset ℕ :=
  (T.shape.col j).image fun p ↦ T.entry p.1 p.2

private lemma colImage_eq_colSet (T : ReverseSemistandardTableau) (j : ℕ) :
    T.colImage j = T.colSet j := by
  ext x
  simp only [colImage, colSet_def, YoungDiagram.col_eq_prod, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_singleton, Prod.exists]
  exact ⟨fun ⟨i, _, ⟨hi, rfl⟩, hx⟩ ↦ ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ ↦ ⟨i, j, ⟨hi, rfl⟩, hx⟩⟩

@[simp, grind =] theorem mem_colSet_iff {T : ReverseSemistandardTableau} {j x : ℕ} :
    x ∈ T.colSet j ↔ ∃ i, (i, j) ∈ T.shape ∧ T.entry i j = x := by
  simp only [colSet_def, Finset.mem_image, Finset.mem_range, YoungDiagram.mem_iff_lt_colLen]

theorem mem_colSet_iff_lt_colLen {T : ReverseSemistandardTableau} {j x : ℕ} :
    x ∈ T.colSet j ↔ ∃ i < T.shape.colLen j, T.entry i j = x := by
  simp only [colSet_def, Finset.mem_image, Finset.mem_range]

private lemma injOn_entry_col (T : ReverseSemistandardTableau) (j : ℕ) :
    Set.InjOn (fun i ↦ T.entry i j) (Finset.range (T.shape.colLen j)) := by
  intro i₁ hi₁ i₂ hi₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (T.col_strict hlt (YoungDiagram.mem_iff_lt_colLen.mpr hi₂)).ne'
  · rfl
  · exact absurd heq (T.col_strict hgt (YoungDiagram.mem_iff_lt_colLen.mpr hi₁)).ne

/-- Column `j` of `T` has `T.shape.colLen j` distinct entries. -/
@[simp] theorem card_colSet (T : ReverseSemistandardTableau) (j : ℕ) :
    (T.colSet j).card = T.shape.colLen j := by
  rw [colSet_def, Finset.card_image_of_injOn (T.injOn_entry_col j), Finset.card_range]

@[simp] lemma colSet_eq_empty_of_rowLen_zero_le (T : ReverseSemistandardTableau) {j : ℕ}
    (hj : T.shape.rowLen 0 ≤ j) : T.colSet j = ∅ := by
  rw [← Finset.card_eq_zero, card_colSet]
  by_contra hpos
  have hlt := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hpos))
  omega

/-- The `i`-th largest element of `S : Finset ℕ`, or `0` when `S.card ≤ i`, defined via
kernel-reducible `Finset.max'` peeling. -/
@[expose]
def descGet : Finset ℕ → ℕ → ℕ
  | S, 0 => if h : S.Nonempty then S.max' h else 0
  | S, k + 1 => if h : S.Nonempty then descGet (S.erase (S.max' h)) k else 0

@[simp] lemma descGet_zero (S : Finset ℕ) :
    descGet S 0 = if h : S.Nonempty then S.max' h else 0 := rfl

@[simp] lemma descGet_succ (S : Finset ℕ) (i : ℕ) :
    descGet S (i + 1) = if h : S.Nonempty then descGet (S.erase (S.max' h)) i else 0 := rfl

private lemma descGet_eq_orderEmbOfFin_aux :
    ∀ (i : ℕ) (rem : Finset ℕ),
      descGet rem i =
        if hi : i < rem.card then rem.orderEmbOfFin rfl ⟨rem.card - 1 - i, by omega⟩ else 0
  | 0, rem => by
    simp only [descGet]
    by_cases hne : rem.Nonempty
    · have hc : 0 < rem.card := hne.card_pos
      rw [dite_eq_left hne, dite_eq_left hc]
      exact (Finset.orderEmbOfFin_last rfl hc).symm
    · have hc : ¬ (0 < rem.card) := by simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      rw [dite_eq_right hne, dite_eq_right hc]
  | i + 1, rem => by
    simp only [descGet]
    by_cases hne : rem.Nonempty
    · have hmax_mem : rem.max' hne ∈ rem := Finset.max'_mem rem hne
      have hcard_erase : (rem.erase (rem.max' hne)).card = rem.card - 1 :=
        Finset.card_erase_of_mem hmax_mem
      rw [dite_eq_left hne, descGet_eq_orderEmbOfFin_aux i (rem.erase (rem.max' hne))]
      by_cases hi : i + 1 < rem.card
      · have hi' : i < (rem.erase (rem.max' hne)).card := by omega
        rw [dite_eq_left hi', dite_eq_left hi]
        let m := rem.card - 1
        let f : Fin m → ℕ := fun r ↦ rem.orderEmbOfFin rfl ⟨r.val, by omega⟩
        have hf_mem : ∀ r : Fin m, f r ∈ rem.erase (rem.max' hne) := fun r ↦ by
          refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem rem rfl _⟩
          have hlast : rem.max' hne = rem.orderEmbOfFin rfl ⟨m, by omega⟩ :=
            (Finset.orderEmbOfFin_last rfl hne.card_pos).symm
          rw [hlast]
          exact ((rem.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr r.isLt)).ne
        have hf_mono : StrictMono f := fun _ _ hr ↦
          (rem.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hr)
        let idx : Fin m := ⟨rem.card - 1 - (i + 1), by omega⟩
        have huniq := congrFun (Finset.orderEmbOfFin_unique hcard_erase hf_mem hf_mono) idx
        dsimp only [f, idx] at huniq
        have h1 : (rem.erase (rem.max' hne)).orderEmbOfFin rfl
            ⟨(rem.erase (rem.max' hne)).card - 1 - i, by omega⟩ =
            (rem.erase (rem.max' hne)).orderEmbOfFin hcard_erase idx :=
          Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by dsimp only [idx]; omega)
        rw [h1, huniq]
      · have hi' : ¬ i < (rem.erase (rem.max' hne)).card := by omega
        rw [dite_eq_right hi', dite_eq_right hi]
    · have hi : ¬ i + 1 < rem.card := by
        simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      rw [dite_eq_right hne, dite_eq_right hi]

private lemma descGet_eq_orderEmbOfFin (S : Finset ℕ) (i : ℕ) :
    descGet S i =
      if hi : i < S.card then S.orderEmbOfFin rfl ⟨S.card - 1 - i, by omega⟩ else 0 :=
  descGet_eq_orderEmbOfFin_aux i S

lemma descGet_of_not_lt {S : Finset ℕ} {i : ℕ} (hi : ¬ i < S.card) : descGet S i = 0 := by
  rw [descGet_eq_orderEmbOfFin, dite_eq_right hi]

lemma descGet_mem {S : Finset ℕ} {i : ℕ} (hi : i < S.card) : descGet S i ∈ S := by
  rw [descGet_eq_orderEmbOfFin, dite_eq_left hi]; exact Finset.orderEmbOfFin_mem S rfl _

lemma descGet_strictAnti {S : Finset ℕ} {i₁ i₂ : ℕ} (h₁₂ : i₁ < i₂)
    (h₂ : i₂ < S.card) : descGet S i₂ < descGet S i₁ := by
  have h₁ : i₁ < S.card := h₁₂.trans h₂
  rw [descGet_eq_orderEmbOfFin S i₂, descGet_eq_orderEmbOfFin S i₁,
    dite_eq_left h₂, dite_eq_left h₁]
  exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

private lemma image_descGet_range (S : Finset ℕ) :
    (Finset.range S.card).image (descGet S) = S := by
  ext x; simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ descGet_mem hi, fun hx ↦ ?_⟩
  have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  rcases hmem with ⟨r, rfl⟩
  have hi : S.card - 1 - r.val < S.card := by omega
  refine ⟨S.card - 1 - r.val, hi, ?_⟩
  rw [descGet_eq_orderEmbOfFin, dite_eq_left hi]
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma descGet_le_of_subset {S₁ S₂ : Finset ℕ} (hsub : S₂ ⊆ S₁) {i : ℕ}
    (hi : i < S₂.card) : descGet S₂ i ≤ descGet S₁ i := by
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (Finset.card_le_card hsub)
  set x := descGet S₂ i
  let idx₂ : Fin S₂.card := ⟨S₂.card - 1 - i, by omega⟩
  have hS₂_ge : i + 1 ≤ (S₂.filter (x ≤ ·)).card := by
    have hsub_img : (Finset.Ici idx₂).image (S₂.orderEmbOfFin rfl) ⊆ S₂.filter (x ≤ ·) := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S₂ rfl r, ?_⟩
      have hx_eq : x = S₂.orderEmbOfFin rfl idx₂ := by
        simp only [x, descGet_eq_orderEmbOfFin, hi, dite_true, idx₂]
      exact hx_eq ▸ (S₂.orderEmbOfFin rfl).monotone (Finset.mem_Ici.mp hr)
    have hc := Finset.card_le_card hsub_img
    rw [Finset.card_image_of_injective _ (S₂.orderEmbOfFin rfl).injective, Fin.card_Ici] at hc
    dsimp only [idx₂] at hc; omega
  have hS₁_ge : i + 1 ≤ (S₁.filter (x ≤ ·)).card :=
    hS₂_ge.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  by_contra hlt; push Not at hlt
  let idx₁ : Fin S₁.card := ⟨S₁.card - 1 - i, by omega⟩
  have hS₁_sub : S₁.filter (x ≤ ·) ⊆ (Finset.Ioi idx₁).image (S₁.orderEmbOfFin rfl) := by
    intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzS₁, hxz⟩
    have hmem : z ∈ Set.range (S₁.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hzS₁
    rcases hmem with ⟨r, rfl⟩
    refine Finset.mem_image.mpr ⟨r, Finset.mem_Ioi.mpr ?_, rfl⟩
    rw [← (S₁.orderEmbOfFin rfl).lt_iff_lt]
    have hd₁ : descGet S₁ i = S₁.orderEmbOfFin rfl idx₁ := by
      simp only [descGet_eq_orderEmbOfFin, hi₁, dite_true, idx₁]
    exact (hd₁ ▸ hlt).trans_le hxz
  have hc := Finset.card_le_card hS₁_sub
  rw [Finset.card_image_of_injective _ (S₁.orderEmbOfFin rfl).injective, Fin.card_Ioi] at hc
  dsimp only [idx₁] at hc; omega

lemma entry_eq_descGet_colSet (T : ReverseSemistandardTableau) (i j : ℕ) :
    T.entry i j = descGet (T.colSet j) i := by
  set m := T.shape.colLen j
  have hm : (T.colSet j).card = m := T.card_colSet j
  by_cases hi : i < m
  · let f : Fin m → ℕ := fun r ↦ T.entry (m - 1 - r.val) j
    have hf_mem : ∀ r : Fin m, f r ∈ T.colSet j := fun r ↦
      mem_colSet_iff_lt_colLen.mpr ⟨m - 1 - r.val, by omega, rfl⟩
    have hf_mono : StrictMono f := fun _ _ hr ↦
      T.col_strict (by omega) (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hcongr := congrFun (Finset.orderEmbOfFin_unique hm hf_mem hf_mono) ⟨m - 1 - i, by omega⟩
    dsimp only [f] at hcongr
    have hsub : m - 1 - (m - 1 - i) = i := by omega
    have hi' : i < (T.colSet j).card := hm ▸ hi
    rw [descGet_eq_orderEmbOfFin, dite_eq_left hi']
    rw [hsub] at hcongr; rw [hcongr]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by dsimp only; omega)
  · rw [T.zeros (YoungDiagram.mem_iff_lt_colLen.not.mpr hi), descGet_of_not_lt (hm ▸ hi)]

/-- A reverse semistandard Young tableau is uniquely determined by its shape and its column sets,
because entries strictly decrease down each column. -/
theorem eq_of_shape_eq_of_colSet_eq {T₁ T₂ : ReverseSemistandardTableau}
    (hsh : T₁.shape = T₂.shape) (hcol : ∀ j, T₁.colSet j = T₂.colSet j) : T₁ = T₂ :=
  ReverseSemistandardTableau.ext hsh (funext fun i ↦ funext fun j ↦ by
    rw [entry_eq_descGet_colSet, entry_eq_descGet_colSet, hcol j])

/-- Construct a `ReverseSemistandardTableau` of shape `μ` from nested column sets `C j` of
cardinalities `μ.colLen j`. -/
def ofColSets (μ : YoungDiagram) (C : ℕ → Finset ℕ)
    (hcard : ∀ j, (C j).card = μ.colLen j) (hsub : ∀ j, C (j + 1) ⊆ C j) :
    ReverseSemistandardTableau where
  shape := μ
  entry i j := descGet (C j) i
  row_weak' {_ _ j₂} hj hcell := descGet_le_of_subset (subset_of_succ_subset hsub hj.le)
    ((hcard j₂).symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hcell)
  col_strict' {_ _ j} hi hcell :=
    descGet_strictAnti hi ((hcard j).symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hcell)
  zeros' {_ j} hnot :=
    descGet_of_not_lt ((hcard j).symm ▸ YoungDiagram.mem_iff_lt_colLen.not.mp hnot)

@[simp] lemma ofColSets_shape (μ : YoungDiagram) (C : ℕ → Finset ℕ)
    (hcard : ∀ j, (C j).card = μ.colLen j) (hsub : ∀ j, C (j + 1) ⊆ C j) :
    (ofColSets μ C hcard hsub).shape = μ := by rfl

@[simp] lemma colSet_ofColSets (μ : YoungDiagram) (C : ℕ → Finset ℕ)
    (hcard : ∀ j, (C j).card = μ.colLen j) (hsub : ∀ j, C (j + 1) ⊆ C j) (j : ℕ) :
    (ofColSets μ C hcard hsub).colSet j = C j := by
  change (Finset.range (μ.colLen j)).image (descGet (C j)) = C j
  rw [← hcard j, image_descGet_range]

/-- Number of cells of `T` containing the value `v`. -/
@[expose]
def weight (T : ReverseSemistandardTableau) (v : ℕ) : ℕ :=
  (T.shape.cells.filter fun p ↦ T.entry p.1 p.2 = v).card

theorem weight_def (T : ReverseSemistandardTableau) (v : ℕ) :
    T.weight v = (T.shape.cells.filter fun p ↦ T.entry p.1 p.2 = v).card := rfl

/-- Since each column of `T` has strictly decreasing entries, `T.weight v` equals the number of
columns `j < T.shape.rowLen 0` whose column set contains `v`. -/
theorem weight_eq_card_filter_colSet (T : ReverseSemistandardTableau) (v : ℕ) :
    T.weight v = ((Finset.range (T.shape.rowLen 0)).filter fun j ↦ v ∈ T.colSet j).card := by
  have hmaps : ∀ p ∈ T.shape.cells.filter (fun p ↦ T.entry p.1 p.2 = v),
      p.2 ∈ Finset.range (T.shape.rowLen 0) := fun p hp ↦ by
    have hmem : p ∈ T.shape := YoungDiagram.mem_cells _ |>.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr
      ((YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le (T.shape.rowLen_anti 0 p.1 p.1.zero_le))
  rw [weight_def, Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hv : v ∈ T.colSet j
  · rw [ite_eq_left hv]
    rcases mem_colSet_iff_lt_colLen.mp hv with ⟨i, hi, rfl⟩
    have hsing : ((T.shape.cells.filter fun p ↦ T.entry p.1 p.2 = T.entry i j).filter
        fun p ↦ p.2 = j) = {(i, j)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, hent⟩, rfl⟩
        exact ⟨T.injOn_entry_col b (Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp hab))
          (Finset.mem_range.mpr hi) hent, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨YoungDiagram.mem_iff_lt_colLen.mpr hi, rfl⟩, rfl⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right hv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hab
    exact hv (hab.2 ▸ mem_colSet_iff.mpr ⟨a, hab.1.1, hab.1.2⟩)

/-- The weak composition recording the multiplicities of `0, …, n - 1` in `T`. -/
@[expose]
def compWeight (T : ReverseSemistandardTableau) (n : ℕ) : Fin n → ℕ := fun r ↦ T.weight r.val

theorem compWeight_def (T : ReverseSemistandardTableau) (n : ℕ) :
    T.compWeight n = fun r ↦ T.weight r.val := rfl

@[simp, grind =] lemma compWeight_apply (T : ReverseSemistandardTableau) (n : ℕ) (r : Fin n) :
    T.compWeight n r = T.weight r.val := rfl

/-- When all entries of `T` inside `T.shape` are `< n`, the components of `T.compWeight n` sum to
`T.shape.card`. -/
theorem sum_compWeight_eq_card {T : ReverseSemistandardTableau} {n : ℕ}
    (h : ∀ i j, (i, j) ∈ T.shape → T.entry i j < n) :
    ∑ r : Fin n, T.compWeight n r = T.shape.card := by
  simp only [compWeight_apply, weight_def]
  rw [Fin.sum_univ_eq_sum_range (fun v ↦ (T.shape.cells.filter fun p ↦ T.entry p.1 p.2 = v).card)]
  exact (Finset.card_eq_sum_card_fiberwise fun p hp ↦
    Finset.mem_range.mpr (h p.1 p.2 (YoungDiagram.mem_cells _ |>.mp hp))).symm

/-- Delete column `0` of a reverse semistandard Young tableau `T` and shift all remaining columns
one step left. -/
@[expose]
def shiftLeft (T : ReverseSemistandardTableau) : ReverseSemistandardTableau where
  shape := T.shape.shiftLeft
  entry i j := T.entry i (j + 1)
  row_weak' hj hcell :=
    T.row_weak' (Nat.add_lt_add_right hj 1) (YoungDiagram.mem_shiftLeft_iff.mp hcell)
  col_strict' hi hcell := T.col_strict' hi (YoungDiagram.mem_shiftLeft_iff.mp hcell)
  zeros' hnot := T.zeros' fun h ↦ hnot (YoungDiagram.mem_shiftLeft_iff.mpr h)

@[simp] lemma shiftLeft_shape (T : ReverseSemistandardTableau) :
    T.shiftLeft.shape = T.shape.shiftLeft := rfl

@[simp, grind =] lemma shiftLeft_entry (T : ReverseSemistandardTableau) (i j : ℕ) :
    T.shiftLeft.entry i j = T.entry i (j + 1) := rfl

@[simp] lemma colSet_shiftLeft (T : ReverseSemistandardTableau) (j : ℕ) :
    T.shiftLeft.colSet j = T.colSet (j + 1) := by
  simp only [colSet_def, shiftLeft_shape, YoungDiagram.colLen_shiftLeft, shiftLeft_entry]

end ReverseSemistandardTableau

/-! ### Reverse Set-Valued Tableaux -/

/-- A reverse set-valued tableau (RSVT), filling each cell of a `YoungDiagram` with a nonempty
finite set of natural numbers such that rows satisfy $\min(A) \ge \max(B)$ left-to-right, columns
satisfy $\min(A) > \max(C)$ top-to-bottom, and cells outside `shape` are empty. -/
@[ext]
structure ReverseSetValuedTableau where
  /-- The underlying Young diagram shape. -/
  shape : YoungDiagram
  /-- The set-valued cell entry function `(i, j) ↦ entry i j`, empty outside `shape`. -/
  entry : ℕ → ℕ → Finset ℕ
  /-- Every cell inside `shape` contains a nonempty finite set. -/
  nonempty' : ∀ {i j : ℕ}, (i, j) ∈ shape → (entry i j).Nonempty
  /-- Entries weakly decrease left-to-right along rows: every element on the right is at most every
  element on the left. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ shape →
    ∀ a ∈ entry i j₁, ∀ b ∈ entry i j₂, b ≤ a
  /-- Entries strictly decrease top-to-bottom down columns: every element below is strictly less
  than every element above. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ shape →
    ∀ a ∈ entry i₁ j, ∀ c ∈ entry i₂ j, c < a
  /-- Cells outside `shape` carry the empty set. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ shape → entry i j = ∅

namespace ReverseSetValuedTableau

theorem nonempty (T : ReverseSetValuedTableau) {i j : ℕ} (h : (i, j) ∈ T.shape) :
    (T.entry i j).Nonempty := T.nonempty' h

theorem row_weak (T : ReverseSetValuedTableau) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (hcell : (i, j₂) ∈ T.shape) {a b : ℕ} (ha : a ∈ T.entry i j₁) (hb : b ∈ T.entry i j₂) :
    b ≤ a := T.row_weak' hj hcell a ha b hb

theorem col_strict (T : ReverseSetValuedTableau) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (hcell : (i₂, j) ∈ T.shape) {a c : ℕ} (ha : a ∈ T.entry i₁ j) (hc : c ∈ T.entry i₂ j) :
    c < a := T.col_strict' hi hcell a ha c hc

theorem zeros (T : ReverseSetValuedTableau) {i j : ℕ} (hnot : (i, j) ∉ T.shape) :
    T.entry i j = ∅ := T.zeros' hnot

theorem mem_shape_of_mem_entry (T : ReverseSetValuedTableau) {i j x : ℕ}
    (hx : x ∈ T.entry i j) : (i, j) ∈ T.shape := by
  by_contra hnot; rw [T.zeros hnot] at hx; exact Finset.notMem_empty x hx

theorem ext_cells {T₁ T₂ : ReverseSetValuedTableau} (hsh : T₁.shape = T₂.shape)
    (hent : ∀ p ∈ T₁.shape.cells, T₁.entry p.1 p.2 = T₂.entry p.1 p.2) : T₁ = T₂ := by
  refine ReverseSetValuedTableau.ext hsh (funext fun i ↦ funext fun j ↦ ?_)
  by_cases hij : (i, j) ∈ T₁.shape
  · exact hent (i, j) (YoungDiagram.mem_cells _ |>.mpr hij)
  · rw [T₁.zeros hij, T₂.zeros (hsh ▸ hij)]

/-- Computable decidable equality on `ReverseSetValuedTableau`. -/
instance instDecidableEq : DecidableEq ReverseSetValuedTableau := fun T₁ T₂ ↦
  decidable_of_iff
    (T₁.shape.cells = T₂.shape.cells ∧
      ∀ p ∈ T₁.shape.cells, T₁.entry p.1 p.2 = T₂.entry p.1 p.2)
    ⟨fun ⟨hc, hent⟩ ↦ ext_cells (YoungDiagram.ext hc) hent,
      fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- The leading reverse semistandard Young tableau `L(T)` obtained by keeping the maximum element
in each cell of `T.shape`. -/
@[expose]
def leadingTableau (T : ReverseSetValuedTableau) : ReverseSemistandardTableau where
  shape := T.shape
  entry i j := if h : (i, j) ∈ T.shape then (T.entry i j).max' (T.nonempty h) else 0
  row_weak' {i j₁ j₂} hj hcell := by
    have hcell₁ : (i, j₁) ∈ T.shape := T.shape.up_left_mem le_rfl hj.le hcell
    simp only [hcell, hcell₁, dite_true]
    exact T.row_weak hj hcell (Finset.max'_mem _ _) (Finset.max'_mem _ _)
  col_strict' {i₁ i₂ j} hi hcell := by
    have hcell₁ : (i₁, j) ∈ T.shape := T.shape.up_left_mem hi.le le_rfl hcell
    simp only [hcell, hcell₁, dite_true]
    exact T.col_strict hi hcell (Finset.max'_mem _ _) (Finset.max'_mem _ _)
  zeros' hnot := dite_eq_right hnot

@[simp] theorem leadingTableau_shape (T : ReverseSetValuedTableau) :
    T.leadingTableau.shape = T.shape := rfl

lemma leadingTableau_entry_of_mem (T : ReverseSetValuedTableau) {i j : ℕ}
    (h : (i, j) ∈ T.shape) :
    T.leadingTableau.entry i j = (T.entry i j).max' (T.nonempty h) := dite_eq_left h

lemma leadingTableau_entry_mem (T : ReverseSetValuedTableau) {i j : ℕ}
    (h : (i, j) ∈ T.shape) : T.leadingTableau.entry i j ∈ T.entry i j := by
  rw [T.leadingTableau_entry_of_mem h]; exact Finset.max'_mem _ _

lemma le_leadingTableau_entry (T : ReverseSetValuedTableau) {i j x : ℕ}
    (hx : x ∈ T.entry i j) : x ≤ T.leadingTableau.entry i j := by
  rw [T.leadingTableau_entry_of_mem (T.mem_shape_of_mem_entry hx)]; exact Finset.le_max' _ x hx

end ReverseSetValuedTableau

namespace ReverseSemistandardTableau

/-- Embed a `ReverseSemistandardTableau` as a singleton-valued `ReverseSetValuedTableau`. -/
@[expose]
def toSetValued (T : ReverseSemistandardTableau) : ReverseSetValuedTableau where
  shape := T.shape
  entry i j := if (i, j) ∈ T.shape then {T.entry i j} else ∅
  nonempty' h := by simp only [h, ite_true, Finset.singleton_nonempty]
  row_weak' {i j₁ j₂} hj hcell a ha b hb := by
    have hcell₁ : (i, j₁) ∈ T.shape := T.shape.up_left_mem le_rfl hj.le hcell
    simp only [hcell₁, ite_true, Finset.mem_singleton] at ha
    simp only [hcell, ite_true, Finset.mem_singleton] at hb
    subst ha hb; exact T.row_weak' hj hcell
  col_strict' {i₁ i₂ j} hi hcell a ha c hc := by
    have hcell₁ : (i₁, j) ∈ T.shape := T.shape.up_left_mem hi.le le_rfl hcell
    simp only [hcell₁, ite_true, Finset.mem_singleton] at ha
    simp only [hcell, ite_true, Finset.mem_singleton] at hc
    subst ha hc; exact T.col_strict' hi hcell
  zeros' hnot := ite_eq_right hnot

@[simp] lemma toSetValued_shape (T : ReverseSemistandardTableau) :
    T.toSetValued.shape = T.shape := rfl

lemma toSetValued_entry_of_mem (T : ReverseSemistandardTableau) {i j : ℕ}
    (h : (i, j) ∈ T.shape) : T.toSetValued.entry i j = {T.entry i j} := ite_eq_left h

lemma toSetValued_entry_of_notMem (T : ReverseSemistandardTableau) {i j : ℕ}
    (h : (i, j) ∉ T.shape) : T.toSetValued.entry i j = ∅ := ite_eq_right h

/-- The singleton embedding `toSetValued` is injective. -/
theorem toSetValued_injective : Function.Injective ReverseSemistandardTableau.toSetValued := by
  intro T₁ T₂ h
  have hsh : T₁.shape = T₂.shape := congrArg ReverseSetValuedTableau.shape h
  refine ext_cells hsh fun p hp ↦ ?_
  have hmem₁ : (p.1, p.2) ∈ T₁.shape := YoungDiagram.mem_cells _ |>.mp hp
  have hent := congrFun (congrFun (congrArg ReverseSetValuedTableau.entry h) p.1) p.2
  rw [T₁.toSetValued_entry_of_mem hmem₁, T₂.toSetValued_entry_of_mem (hsh ▸ hmem₁)] at hent
  exact Finset.singleton_injective hent

end ReverseSemistandardTableau

namespace ReverseSetValuedTableau

/-- Taking `leadingTableau` is a left inverse to `ReverseSemistandardTableau.toSetValued`. -/
@[simp] theorem leadingTableau_toSetValued (T : ReverseSemistandardTableau) :
    T.toSetValued.leadingTableau = T := by
  refine ReverseSemistandardTableau.ext_cells rfl fun p hp ↦ ?_
  have hmem : (p.1, p.2) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp hp
  rw [leadingTableau_entry_of_mem _ hmem]
  simp only [T.toSetValued_entry_of_mem hmem, Finset.max'_singleton]

/-- Number of cells of `T` whose entry set contains `v`. -/
@[expose]
def weight (T : ReverseSetValuedTableau) (v : ℕ) : ℕ :=
  (T.shape.cells.filter fun p ↦ v ∈ T.entry p.1 p.2).card

theorem weight_def (T : ReverseSetValuedTableau) (v : ℕ) :
    T.weight v = (T.shape.cells.filter fun p ↦ v ∈ T.entry p.1 p.2).card := rfl

/-- Weak composition weight of `T` recording appearances of `0, …, n - 1`. -/
@[expose]
def compWeight (T : ReverseSetValuedTableau) (n : ℕ) : Fin n → ℕ := fun r ↦ T.weight r.val

theorem compWeight_def (T : ReverseSetValuedTableau) (n : ℕ) :
    T.compWeight n = fun r ↦ T.weight r.val := rfl

@[simp, grind =] lemma compWeight_apply (T : ReverseSetValuedTableau) (n : ℕ) (r : Fin n) :
    T.compWeight n r = T.weight r.val := rfl

/-- Number of extra (non-leading) entries across all cells of `T`. -/
@[expose]
def excess (T : ReverseSetValuedTableau) : ℕ :=
  ∑ p ∈ T.shape.cells, ((T.entry p.1 p.2).card - 1)

theorem excess_def (T : ReverseSetValuedTableau) :
    T.excess = ∑ p ∈ T.shape.cells, ((T.entry p.1 p.2).card - 1) := rfl

/-- Singleton-valued tableaux have excess `0`. -/
@[simp] theorem excess_toSetValued (T : ReverseSemistandardTableau) : T.toSetValued.excess = 0 := by
  rw [excess_def]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hmem : (p.1, p.2) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp hp
  simp only [T.toSetValued_entry_of_mem hmem, Finset.card_singleton, Nat.sub_self]

/-- A reverse set-valued tableau has excess `0` if and only if every cell is a singleton, i.e., `T`
is the singleton embedding of its leading tableau. -/
theorem excess_eq_zero_iff {T : ReverseSetValuedTableau} :
    T.excess = 0 ↔ T = T.leadingTableau.toSetValued := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ excess_toSetValued _⟩
  rw [excess_def, Finset.sum_eq_zero_iff] at h0
  refine ext_cells rfl fun p hp ↦ ?_
  have hmem : (p.1, p.2) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp hp
  have hpos : 0 < (T.entry p.1 p.2).card := (T.nonempty hmem).card_pos
  have hsub := h0 p hp
  rcases Finset.card_eq_one.mp (by omega : (T.entry p.1 p.2).card = 1) with ⟨a, ha⟩
  have hm := T.leadingTableau_entry_mem hmem
  rw [ha, Finset.mem_singleton] at hm
  rw [T.leadingTableau.toSetValued_entry_of_mem hmem, ha, hm]

/-- Weight of `T.toSetValued` agrees with the weight of `T`. -/
@[simp] theorem compWeight_toSetValued (T : ReverseSemistandardTableau) (n : ℕ) :
    T.toSetValued.compWeight n = T.compWeight n := by
  ext r
  simp only [compWeight_apply, weight_def, ReverseSemistandardTableau.compWeight_apply,
    ReverseSemistandardTableau.weight_def, ReverseSemistandardTableau.toSetValued_shape]
  congr 1; refine Finset.filter_congr fun p hp ↦ ?_
  have hmem : (p.1, p.2) ∈ T.shape := YoungDiagram.mem_cells _ |>.mp hp
  simp only [T.toSetValued_entry_of_mem hmem, Finset.mem_singleton, eq_comm]

/-- When all entries of `T` are `< n`, the total weight `∑ r, T.compWeight n r` equals
`T.shape.card + T.excess`. -/
theorem sum_compWeight_eq_card_add_excess {T : ReverseSetValuedTableau} {n : ℕ}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    ∑ r : Fin n, T.compWeight n r = T.shape.card + T.excess := by
  have hswap : ∑ r : Fin n, T.compWeight n r = ∑ p ∈ T.shape.cells, (T.entry p.1 p.2).card := by
    simp only [compWeight_apply, weight_def, Finset.card_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun v ↦ if v ∈ T.entry p.1 p.2 then 1 else 0),
      ← Finset.card_filter]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨h p.1 p.2 x hx, hx⟩⟩
  have hcard : T.shape.card = ∑ _p ∈ T.shape.cells, (1 : ℕ) := by simp [YoungDiagram.card]
  rw [hswap, hcard, excess_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpos := (T.nonempty (YoungDiagram.mem_cells _ |>.mp hp)).card_pos
  omega

/-- Excess expressed as total weight minus shape size when all entries of `T` are `< n`. -/
theorem excess_eq_sum_compWeight_sub_card {T : ReverseSetValuedTableau} {n : ℕ}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    T.excess = (∑ r : Fin n, T.compWeight n r) - T.shape.card := by
  rw [sum_compWeight_eq_card_add_excess h, Nat.add_sub_cancel_left]

/-- Delete column `0` of a reverse set-valued tableau `T` and shift all remaining columns left. -/
@[expose]
def shiftLeft (T : ReverseSetValuedTableau) : ReverseSetValuedTableau where
  shape := T.shape.shiftLeft
  entry i j := T.entry i (j + 1)
  nonempty' h := T.nonempty (YoungDiagram.mem_shiftLeft_iff.mp h)
  row_weak' hj hcell _ ha _ hb :=
    T.row_weak (Nat.add_lt_add_right hj 1) (YoungDiagram.mem_shiftLeft_iff.mp hcell) ha hb
  col_strict' hi hcell _ ha _ hc :=
    T.col_strict hi (YoungDiagram.mem_shiftLeft_iff.mp hcell) ha hc
  zeros' hnot := T.zeros fun h ↦ hnot (YoungDiagram.mem_shiftLeft_iff.mpr h)

@[simp] lemma shiftLeft_shape (T : ReverseSetValuedTableau) :
    T.shiftLeft.shape = T.shape.shiftLeft := rfl

@[simp, grind =] lemma shiftLeft_entry (T : ReverseSetValuedTableau) (i j : ℕ) :
    T.shiftLeft.entry i j = T.entry i (j + 1) := rfl

@[simp] lemma leadingTableau_shiftLeft (T : ReverseSetValuedTableau) :
    T.shiftLeft.leadingTableau = T.leadingTableau.shiftLeft := by
  refine ReverseSemistandardTableau.ext_cells rfl fun p hp ↦ ?_
  have hmem : (p.1, p.2) ∈ T.shiftLeft.shape := YoungDiagram.mem_cells _ |>.mp hp
  rw [T.shiftLeft.leadingTableau_entry_of_mem hmem, ReverseSemistandardTableau.shiftLeft_entry,
    T.leadingTableau_entry_of_mem (YoungDiagram.mem_shiftLeft_iff.mp hmem)]
  rfl

end ReverseSetValuedTableau

/-! ### Willis Left Key and Greedy Matching Bridge -/

section LeftKeyStep

variable {n : ℕ}

/-- The Gale suffix-count condition on `Finset ℕ`: for every threshold `m : ℕ`, `S` contains at
least as many elements `≥ m` as `V`. -/
@[expose]
def GaleNatLe (V S : Finset ℕ) : Prop :=
  ∀ m : ℕ, (V.filter (m ≤ ·)).card ≤ (S.filter (m ≤ ·)).card

theorem galeNatLe_def (V S : Finset ℕ) :
    GaleNatLe V S ↔ ∀ m : ℕ, (V.filter (m ≤ ·)).card ≤ (S.filter (m ≤ ·)).card := Iff.rfl

@[simp] lemma galeNatLe_refl (S : Finset ℕ) : GaleNatLe S S := fun _ ↦ le_rfl

lemma galeNatLe_trans {A B C : Finset ℕ} (h₁ : GaleNatLe A B) (h₂ : GaleNatLe B C) :
    GaleNatLe A C := fun m ↦ (h₁ m).trans (h₂ m)

lemma galeNatLe_of_subset_left {V₁ V₂ S : Finset ℕ} (hsub : V₁ ⊆ V₂) (h : GaleNatLe V₂ S) :
    GaleNatLe V₁ S :=
  fun m ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (h m)

lemma galeNatLe_of_subset {V S : Finset ℕ} (hsub : V ⊆ S) : GaleNatLe V S :=
  galeNatLe_of_subset_left hsub (galeNatLe_refl S)

private def sortAscAux : ℕ → Finset ℕ → List ℕ
  | 0, _ => []
  | k + 1, rem =>
    if h : rem.Nonempty then
      let m := rem.min' h
      m :: sortAscAux k (rem.erase m)
    else []

private def sortAscList (S : Finset ℕ) : List ℕ := sortAscAux S.card S

private lemma sortAscAux_eq_sort :
    ∀ (k : ℕ) (rem : Finset ℕ), rem.card = k → sortAscAux k rem = rem.sort (· ≤ ·)
  | 0, rem, hc => by
    have hempty : rem = ∅ := Finset.card_eq_zero.mp hc
    subst hempty; simp [sortAscAux]
  | k + 1, rem, hc => by
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    simp only [sortAscAux, hne, dite_true]
    have hmin_mem : rem.min' hne ∈ rem := Finset.min'_mem rem hne
    have hc_erase : (rem.erase (rem.min' hne)).card = k := by
      rw [Finset.card_erase_of_mem hmin_mem, hc]; omega
    rw [sortAscAux_eq_sort k (rem.erase (rem.min' hne)) hc_erase]
    have hins : insert (rem.min' hne) (rem.erase (rem.min' hne)) = rem :=
      Finset.insert_erase hmin_mem
    have hsort_cons := Finset.sort_insert (s := rem.erase (rem.min' hne)) (· ≤ ·)
      (fun b hb ↦ Finset.min'_le rem b (Finset.mem_of_mem_erase hb)) (Finset.notMem_erase _ _)
    rw [hins] at hsort_cons
    exact hsort_cons.symm

private lemma sortAscList_eq_sort (S : Finset ℕ) : sortAscList S = S.sort (· ≤ ·) :=
  sortAscAux_eq_sort S.card S rfl

private def leftKeyStepAux : Finset ℕ → List ℕ → List ℕ
  | _, [] => []
  | rem, a :: as =>
    let cand := rem.filter (a ≤ ·)
    if h : cand.Nonempty then
      let b := cand.min' h
      b :: leftKeyStepAux (rem.filter (b < ·)) as
    else []

/-- Willis's left-key column operation $C_1 \lhd C_2$: iterate `a` in increasing order of `C₂`
(`C₂.sort (· ≤ ·)`), maintaining remaining candidates in `C₁` strictly above all previously chosen
elements and selecting the smallest candidate `b ≥ a` at each step. -/
def leftKeyStep (C₁ C₂ : Finset ℕ) : Finset ℕ :=
  (leftKeyStepAux C₁ (sortAscList C₂)).toFinset

private lemma leftKeyStep_def (C₁ C₂ : Finset ℕ) :
    leftKeyStep C₁ C₂ = (leftKeyStepAux C₁ (C₂.sort (· ≤ ·))).toFinset := by
  rw [leftKeyStep, sortAscList_eq_sort]

@[simp] lemma leftKeyStep_empty_right (C₁ : Finset ℕ) : leftKeyStep C₁ ∅ = ∅ := by
  simp [leftKeyStep_def, leftKeyStepAux]

@[simp] lemma leftKeyStep_singleton (C₁ : Finset ℕ) (a : ℕ) :
    leftKeyStep C₁ {a} =
      if h : (C₁.filter (a ≤ ·)).Nonempty then {(C₁.filter (a ≤ ·)).min' h} else ∅ := by
  simp only [leftKeyStep_def, Finset.sort_singleton, leftKeyStepAux]
  split_ifs <;> simp

private lemma mem_leftKeyStepAux_subset {rem : Finset ℕ} {as : List ℕ} :
    ∀ {x : ℕ}, x ∈ leftKeyStepAux rem as → x ∈ rem := by
  induction as generalizing rem with
  | nil => simp [leftKeyStepAux]
  | cons a as ih =>
    intro x hx; simp only [leftKeyStepAux] at hx; split_ifs at hx with hne
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
      · exact (Finset.mem_filter.mp (ih htail)).1
    · simp at hx

/-- `leftKeyStep C₁ C₂` is always a subset of `C₁`. -/
theorem leftKeyStep_subset (C₁ C₂ : Finset ℕ) : leftKeyStep C₁ C₂ ⊆ C₁ := fun _ hx ↦
  mem_leftKeyStepAux_subset (List.mem_toFinset.mp hx)

private lemma leftKeyStepAux_drop_finRange {V S : Finset (Fin n)} (h : GaleSetLe V S) :
    ∀ (d k : ℕ) (_ : k + d = V.card) (rem : Finset ℕ),
      rem ⊆ S.map Fin.valEmbedding →
      (∀ y ∈ S, y.val ∈ rem ↔ ∀ r : Fin V.card, r.val < k →
        (greedyMatch V S).orderEmbOfFin (card_greedyMatch h) r < y) →
      leftKeyStepAux rem (((List.finRange V.card).drop k).map
        (fun r ↦ (V.orderEmbOfFin rfl r).val)) =
      ((List.finRange V.card).drop k).map
        (fun r ↦ ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h) r).val) := by
  intro d; induction d with
  | zero =>
    intro k hkd rem _ _
    have hk : k = (List.finRange V.card).length := by simp [← hkd]
    simp [List.drop_of_length_le hk.ge, leftKeyStepAux]
  | succ d ih =>
    intro k hkd rem hrem_sub hrem_iff
    have hk_lt : k < V.card := by omega
    have hk_len : k < (List.finRange V.card).length := by simp [hk_lt]
    have hdrop : (List.finRange V.card).drop k =
        ⟨k, hk_lt⟩ :: (List.finRange V.card).drop (k + 1) := by
      rw [← List.getElem_cons_drop hk_len, List.getElem_finRange]; rfl
    rw [hdrop, List.map_cons, List.map_cons]
    let idx : Fin V.card := ⟨k, hk_lt⟩
    let a : Fin n := V.orderEmbOfFin rfl idx
    let b : Fin n := (greedyMatch V S).orderEmbOfFin (card_greedyMatch h) idx
    change leftKeyStepAux rem (a.val :: ((List.finRange V.card).drop (k + 1)).map _) = b.val :: _
    simp only [leftKeyStepAux]
    set cand := rem.filter (a.val ≤ ·)
    have hbS : b ∈ S :=
      greedyMatch_subset V S (Finset.orderEmbOfFin_mem (greedyMatch V S) (card_greedyMatch h) idx)
    have hb_rem : b.val ∈ rem := (hrem_iff b hbS).mpr fun r hr ↦
      ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)).strictMono (Fin.mk_lt_mk.mpr hr)
    have hb_cand : b.val ∈ cand :=
      Finset.mem_filter.mpr ⟨hb_rem, Fin.le_def.mp (greedyMatch_orderEmb_ge h idx)⟩
    have hne : cand.Nonempty := ⟨b.val, hb_cand⟩
    rw [dite_eq_left hne]
    have hmin_eq : cand.min' hne = b.val := by
      refine le_antisymm (Finset.min'_le cand b.val hb_cand) (Finset.le_min' cand hne b.val ?_)
      intro z hz; rcases Finset.mem_filter.mp hz with ⟨hz_rem, haz⟩
      rcases Finset.mem_map.mp (hrem_sub hz_rem) with ⟨y, hyS, rfl⟩
      change b.val ≤ y.val; by_contra hlt; push Not at hlt
      have hyb : y < b := Fin.lt_def.mpr hlt
      by_cases hyM : y ∈ greedyMatch V S
      · have hrange : y ∈ Set.range ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)) := by
          rw [Finset.range_orderEmbOfFin]; exact hyM
        rcases hrange with ⟨r, rfl⟩
        exact ((hrem_iff _ hyS).mp hz_rem r
          (((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)).lt_iff_lt.mp hyb)).false
      · exact greedyMatch_no_unmatched_between h hyS hyM idx ⟨Fin.le_def.mpr haz, hyb⟩
    rw [hmin_eq]; congr 1
    refine ih (k + 1) (by omega) (rem.filter (b.val < ·))
      ((Finset.filter_subset _ _).trans hrem_sub) fun y hyS ↦ ?_
    simp only [Finset.mem_filter, hrem_iff y hyS, ← Fin.lt_def]
    exact ⟨fun ⟨hprev, hby⟩ r hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hprev r)
        fun heq ↦ (Fin.ext heq : r = idx) ▸ hby,
      fun hall ↦ ⟨fun r hr ↦ hall r (Nat.lt_succ_of_lt hr), hall idx (Nat.lt_succ_self k)⟩⟩

/-- Exact equivalence between Willis's `leftKeyStep` and left-to-right `greedyMatch` under
`GaleSetLe V S`. -/
theorem leftKeyStep_eq_greedyMatch {V S : Finset (Fin n)} (h : GaleSetLe V S) :
    leftKeyStep (S.map Fin.valEmbedding) (V.map Fin.valEmbedding) =
      (greedyMatch V S).map Fin.valEmbedding := by
  have hsortV : (V.map Fin.valEmbedding).sort (· ≤ ·) =
      (List.finRange V.card).map (fun r ↦ (V.orderEmbOfFin rfl r).val) := by
    have hmono : StrictMonoOn Fin.valEmbedding (V : Set (Fin n)) := fun _ _ _ _ hab ↦ hab
    rw [← hmono.map_finsetSort, ← Finset.listMap_orderEmbOfFin_finRange V rfl, List.map_map]; rfl
  have haux := leftKeyStepAux_drop_finRange h V.card 0 (Nat.zero_add _)
    (S.map Fin.valEmbedding) (Finset.Subset.refl _) (fun y hyS ↦
      ⟨fun _ _ h0 ↦ absurd h0 (Nat.not_lt_zero _),
        fun _ ↦ Finset.mem_map_of_mem Fin.valEmbedding hyS⟩)
  simp only [List.drop_zero] at haux
  rw [leftKeyStep_def, hsortV, haux]
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_map,
    Fin.valEmbedding_apply]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨(greedyMatch V S).orderEmbOfFin (card_greedyMatch h) r,
      Finset.orderEmbOfFin_mem _ _ r, hr⟩, fun ⟨y, hyM, hy⟩ ↦ ?_⟩
  have hmem : y ∈ Set.range ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)) := by
    rw [Finset.range_orderEmbOfFin]; exact hyM
  rcases hmem with ⟨r, rfl⟩; exact ⟨r, hy⟩

/-- Running unmatched debt in `greedyMatchDebt V S m` is monotone in `V`. -/
theorem greedyMatchDebt_mono_left {V₁ V₂ S : Finset (Fin n)} (h : V₁ ⊆ V₂) (m : ℕ) :
    greedyMatchDebt V₁ S m ≤ greedyMatchDebt V₂ S m := by
  have hstep : ∀ {d₁ d₂ : ℕ} (b : Prop) [Decidable b], d₁ ≤ d₂ →
      (if b ∧ 0 < d₁ then d₁ - 1 else d₁) ≤ (if b ∧ 0 < d₂ then d₂ - 1 else d₂) := by
    intro d₁ d₂ b _ hd
    by_cases hb : b
    · simp only [hb, true_and]; split_ifs <;> omega
    · simp only [hb, false_and, ite_false]; exact hd
  induction m with
  | zero => rw [greedyMatchDebt_zero, greedyMatchDebt_zero]
  | succ m ih =>
    by_cases hm : m < n
    · rw [greedyMatchDebt_step hm, greedyMatchDebt_step hm]
      refine hstep ((⟨m, hm⟩ : Fin n) ∈ S) (Nat.add_le_add ih ?_)
      by_cases hx : (⟨m, hm⟩ : Fin n) ∈ V₁
      · simp only [hx, h hx, ite_true, le_rfl]
      · simp only [hx, ite_false, Nat.zero_le]
    · rw [greedyMatchDebt_step_of_le (Nat.le_of_not_lt hm),
        greedyMatchDebt_step_of_le (Nat.le_of_not_lt hm)]
      exact ih

/-- Greedy matching is monotone with respect to subset inclusion in the first argument. -/
theorem greedyMatch_mono_left {V₁ V₂ S : Finset (Fin n)} (h : V₁ ⊆ V₂) :
    greedyMatch V₁ S ⊆ greedyMatch V₂ S := by
  intro x hx
  rcases mem_greedyMatch_iff.mp hx with ⟨hxS, hpos⟩
  have hd := greedyMatchDebt_mono_left (S := S) h x.val
  refine mem_greedyMatch_iff.mpr ⟨hxS, ?_⟩
  by_cases hxV₁ : x ∈ V₁
  · simp only [hxV₁, h hxV₁, ite_true] at hpos ⊢; omega
  · simp only [hxV₁, ite_false] at hpos; split_ifs <;> omega

/-- When `V ⊆ S`, greedy matching fixes `V`. -/
theorem greedyMatch_of_subset {V S : Finset (Fin n)} (h : V ⊆ S) :
    greedyMatch V S = V := by
  have hd0 : ∀ m, greedyMatchDebt V S m = 0 := fun m ↦ by
    induction m with
    | zero => exact greedyMatchDebt_zero V S
    | succ m ih =>
      by_cases hm : m < n
      · rw [greedyMatchDebt_step hm, ih, Nat.zero_add]
        by_cases hxV : (⟨m, hm⟩ : Fin n) ∈ V
        · simp [hxV, h hxV]
        · simp [hxV]
      · rw [greedyMatchDebt_step_of_le (Nat.le_of_not_lt hm), ih]
  ext x; simp only [mem_greedyMatch_iff, hd0 x.val, Nat.zero_add]
  by_cases hxV : x ∈ V
  · simp [hxV, h hxV]
  · simp [hxV]

private def toFinSubset (N : ℕ) (A : Finset ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun r : Fin N ↦ r.val ∈ A

private lemma map_val_toFinSubset {N : ℕ} {A : Finset ℕ} (hA : ∀ x ∈ A, x < N) :
    (toFinSubset N A).map Fin.valEmbedding = A := by
  ext x
  simp only [toFinSubset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  exact ⟨fun ⟨_, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ⟨⟨x, hA x hx⟩, hx, rfl⟩⟩

private lemma toFinSubset_mono {N : ℕ} {A B : Finset ℕ} (hsub : A ⊆ B) :
    toFinSubset N A ⊆ toFinSubset N B :=
  fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hr).2⟩

private lemma galeSetLe_toFinSubset {N : ℕ} {V₀ S₀ : Finset ℕ}
    (hV : ∀ x ∈ V₀, x < N) (hS : ∀ x ∈ S₀, x < N) (hgale : GaleNatLe V₀ S₀) :
    GaleSetLe (toFinSubset N V₀) (toFinSubset N S₀) := by
  have hcard : ∀ (A : Finset ℕ), (∀ x ∈ A, x < N) → ∀ m : Fin N,
      ((toFinSubset N A).filter (m ≤ ·)).card = (A.filter (m.val ≤ ·)).card := fun A hAN m ↦ by
    rw [← Finset.card_map Fin.valEmbedding]; congr 1; ext x
    simp only [toFinSubset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_def, Fin.valEmbedding_apply]
    exact ⟨fun ⟨_, ⟨hrA, hmr⟩, hrx⟩ ↦ hrx ▸ ⟨hrA, hmr⟩,
      fun ⟨hxA, hmx⟩ ↦ ⟨⟨x, hAN x hxA⟩, ⟨hxA, hmx⟩, rfl⟩⟩
  rw [galeSetLe_def]; intro m; rw [hcard V₀ hV m, hcard S₀ hS m]; exact hgale m.val

private lemma lt_sup_union_add_one {A B : Finset ℕ} {x : ℕ} (hx : x ∈ A ∪ B) :
    x < (A ∪ B).sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)

/-- Under `GaleNatLe C₂ C₁`, `leftKeyStep C₁ C₂` has the same cardinality as `C₂`. -/
theorem card_leftKeyStep {C₁ C₂ : Finset ℕ} (h : GaleNatLe C₂ C₁) :
    (leftKeyStep C₁ C₂).card = C₂.card := by
  let N := (C₁ ∪ C₂).sup id + 1
  have hC₁ : ∀ x ∈ C₁, x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_left _ hx)
  have hC₂ : ∀ x ∈ C₂, x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_right _ hx)
  have hgale := galeSetLe_toFinSubset hC₂ hC₁ h
  have hrew := leftKeyStep_eq_greedyMatch hgale
  rw [map_val_toFinSubset hC₁, map_val_toFinSubset hC₂] at hrew
  rw [hrew, Finset.card_map, card_greedyMatch hgale, ← Finset.card_map Fin.valEmbedding,
    map_val_toFinSubset hC₂]

/-- When `C₂ ⊆ C₁`, Willis's column operation leaves `C₂` unchanged. -/
theorem leftKeyStep_of_subset {C₁ C₂ : Finset ℕ} (hsub : C₂ ⊆ C₁) :
    leftKeyStep C₁ C₂ = C₂ := by
  let N := (C₁ ∪ C₂).sup id + 1
  have hC₁ : ∀ x ∈ C₁, x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_left _ hx)
  have hC₂ : ∀ x ∈ C₂, x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_right _ hx)
  have hgale := galeSetLe_toFinSubset hC₂ hC₁ (galeNatLe_of_subset hsub)
  have hrew := leftKeyStep_eq_greedyMatch hgale
  rw [map_val_toFinSubset hC₁, map_val_toFinSubset hC₂] at hrew
  rw [hrew, greedyMatch_of_subset (toFinSubset_mono hsub), map_val_toFinSubset hC₂]

/-- Subset monotonicity of `leftKeyStep` in its right argument under `GaleNatLe C₂' C₁`. -/
theorem leftKeyStep_mono_right {C₁ C₂ C₂' : Finset ℕ} (hsub : C₂ ⊆ C₂')
    (hgale : GaleNatLe C₂' C₁) :
    leftKeyStep C₁ C₂ ⊆ leftKeyStep C₁ C₂' := by
  let N := (C₁ ∪ C₂').sup id + 1
  have hC₁ : ∀ x ∈ C₁, x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_left _ hx)
  have hC₂' : ∀ x ∈ C₂', x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_right _ hx)
  have hC₂ : ∀ x ∈ C₂, x < N := fun x hx ↦ hC₂' x (hsub hx)
  have hg₂' := galeSetLe_toFinSubset hC₂' hC₁ hgale
  have hg₂ := galeSetLe_toFinSubset hC₂ hC₁ (galeNatLe_of_subset_left hsub hgale)
  have hrew₁ := leftKeyStep_eq_greedyMatch hg₂
  have hrew₂ := leftKeyStep_eq_greedyMatch hg₂'
  rw [map_val_toFinSubset hC₁, map_val_toFinSubset hC₂] at hrew₁
  rw [map_val_toFinSubset hC₁, map_val_toFinSubset hC₂'] at hrew₂
  rw [hrew₁, hrew₂]
  exact Finset.map_subset_map.mpr (greedyMatch_mono_left (toFinSubset_mono hsub))

/-- Under `GaleNatLe C₂ C₁`, every sorted element of `C₂` is at most the corresponding sorted
element of `leftKeyStep C₁ C₂`. -/
theorem orderEmbOfFin_le_leftKeyStep {C₁ C₂ : Finset ℕ} (h : GaleNatLe C₂ C₁)
    (r : Fin C₂.card) :
    C₂.orderEmbOfFin rfl r ≤ (leftKeyStep C₁ C₂).orderEmbOfFin (card_leftKeyStep h) r := by
  let N := (C₁ ∪ C₂).sup id + 1
  have hC₁ : ∀ x ∈ C₁, x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_left _ hx)
  have hC₂ : ∀ x ∈ C₂, x < N := fun _ hx ↦ lt_sup_union_add_one (Finset.mem_union_right _ hx)
  let S := toFinSubset N C₁
  let V := toFinSubset N C₂
  have hgale : GaleSetLe V S := galeSetLe_toFinSubset hC₂ hC₁ h
  have hV_eq : V.map Fin.valEmbedding = C₂ := map_val_toFinSubset hC₂
  have hM_eq : (greedyMatch V S).map Fin.valEmbedding = leftKeyStep C₁ C₂ := by
    rw [← leftKeyStep_eq_greedyMatch hgale, map_val_toFinSubset hC₁, hV_eq]
  have hV_card : V.card = C₂.card := by rw [← hV_eq, Finset.card_map]
  have hM_card : (greedyMatch V S).card = C₂.card := (card_greedyMatch hgale).trans hV_card
  have hemb : ∀ (U : Finset (Fin N)) (U₀ : Finset ℕ) (_ : U.map Fin.valEmbedding = U₀)
      (hU : U.card = C₂.card) (hU₀ : U₀.card = C₂.card),
      (fun j : Fin C₂.card ↦ (U.orderEmbOfFin hU j).val) = U₀.orderEmbOfFin hU₀ :=
    fun U U₀ hmap hU hU₀ ↦ Finset.orderEmbOfFin_unique hU₀
      (fun j ↦ by
        rw [← hmap]; exact Finset.mem_map_of_mem Fin.valEmbedding (Finset.orderEmbOfFin_mem U hU j))
      (fun _ _ hj ↦ Fin.lt_def.mp ((U.orderEmbOfFin hU).strictMono hj))
  have h₁ := congrFun (hemb V C₂ hV_eq hV_card rfl) r
  have h₂ := congrFun (hemb (greedyMatch V S) (leftKeyStep C₁ C₂) hM_eq hM_card
    (card_leftKeyStep h)) r
  rw [← h₁, ← h₂]
  let rV : Fin V.card := ⟨r.val, by omega⟩
  have hge := Fin.le_def.mp (greedyMatch_orderEmb_ge hgale rV)
  have heq₁ : V.orderEmbOfFin hV_card r = V.orderEmbOfFin rfl rV :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  have heq₂ : (greedyMatch V S).orderEmbOfFin hM_card r =
      (greedyMatch V S).orderEmbOfFin (card_greedyMatch hgale) rV :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  rw [heq₁, heq₂]; exact hge

end LeftKeyStep

namespace ReverseSemistandardTableau

/-- Adjacent column sets of a reverse semistandard Young tableau satisfy `GaleNatLe` from right to
left. -/
theorem galeNatLe_colSet_succ (T : ReverseSemistandardTableau) (j : ℕ) :
    GaleNatLe (T.colSet (j + 1)) (T.colSet j) := by
  intro m
  have hcount : ∀ c, ((T.colSet c).filter (m ≤ ·)).card =
      ((Finset.range (T.shape.colLen c)).filter fun i ↦ m ≤ T.entry i c).card := fun c ↦ by
    rw [colSet_def, Finset.filter_image, Finset.card_image_of_injOn
      ((T.injOn_entry_col c).mono fun _ hx ↦ (Finset.mem_filter.mp hx).1)]
  rw [hcount (j + 1), hcount j]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1.trans_le (T.shape.colLen_anti j (j + 1) (Nat.le_succ j)),
    hi.2.trans (T.row_weak' (Nat.lt_succ_self j) (YoungDiagram.mem_iff_lt_colLen.mpr hi.1))⟩

private def leftKeyColSet (T : ReverseSemistandardTableau) (k : ℕ) : Finset ℕ :=
  (List.range k).foldr (fun j acc ↦ leftKeyStep (T.colImage j) acc) (T.colImage k)

private lemma leftKeyColSet_eq_foldr_colSet (T : ReverseSemistandardTableau) (k : ℕ) :
    leftKeyColSet T k =
      (List.range k).foldr (fun j acc ↦ leftKeyStep (T.colSet j) acc)
        (T.colSet k) := by
  simp only [leftKeyColSet, colImage_eq_colSet]

private lemma leftKeyColSet_succ (T : ReverseSemistandardTableau) (k : ℕ) :
    leftKeyColSet T (k + 1) =
      leftKeyStep (T.colSet 0) (leftKeyColSet T.shiftLeft k) := by
  simp only [leftKeyColSet_eq_foldr_colSet, List.range_succ_eq_map, List.foldr_cons,
    List.foldr_map, colSet_shiftLeft]

private lemma leftKeyColSet_subset_and_card :
    ∀ (k : ℕ) (T : ReverseSemistandardTableau),
      leftKeyColSet T k ⊆ T.colSet 0 ∧ (leftKeyColSet T k).card = T.shape.colLen k
  | 0, T => by
    rw [leftKeyColSet_eq_foldr_colSet]; exact ⟨Finset.Subset.refl _, T.card_colSet 0⟩
  | k + 1, T => by
    rcases leftKeyColSet_subset_and_card k T.shiftLeft with ⟨hsub, hcard⟩
    rw [colSet_shiftLeft] at hsub
    rw [shiftLeft_shape, YoungDiagram.colLen_shiftLeft] at hcard
    have hgale : GaleNatLe (leftKeyColSet T.shiftLeft k) (T.colSet 0) :=
      galeNatLe_of_subset_left hsub (T.galeNatLe_colSet_succ 0)
    rw [leftKeyColSet_succ]
    exact ⟨leftKeyStep_subset _ _,
      (card_leftKeyStep hgale).trans hcard⟩

private lemma leftKeyColSet_subset_succ :
    ∀ (k : ℕ) (T : ReverseSemistandardTableau),
      leftKeyColSet T (k + 1) ⊆ leftKeyColSet T k
  | 0, T => by
    have h0 : leftKeyColSet T 0 = T.colSet 0 := leftKeyColSet_eq_foldr_colSet T 0
    rw [h0]; exact (leftKeyColSet_subset_and_card 1 T).1
  | k + 1, T => by
    rw [leftKeyColSet_succ T (k + 1), leftKeyColSet_succ T k]
    have hsub₀ := (leftKeyColSet_subset_and_card k T.shiftLeft).1
    rw [colSet_shiftLeft] at hsub₀
    exact leftKeyStep_mono_right (leftKeyColSet_subset_succ k T.shiftLeft)
      (galeNatLe_of_subset_left hsub₀ (T.galeNatLe_colSet_succ 0))

/-- Willis's left key $K_-(T)$ of a reverse semistandard Young tableau `T`, whose `k`-th column is
$C_0 \lhd C_1 \lhd \dots \lhd C_k$. -/
def leftKey (T : ReverseSemistandardTableau) : ReverseSemistandardTableau :=
  ofColSets T.shape (leftKeyColSet T)
    (fun k ↦ (leftKeyColSet_subset_and_card k T).2)
    (fun k ↦ leftKeyColSet_subset_succ k T)

@[simp] theorem leftKey_shape (T : ReverseSemistandardTableau) : T.leftKey.shape = T.shape := by
  rfl

/-- Explicit fold formula for the `k`-th column set of `T.leftKey`. -/
theorem colSet_leftKey (T : ReverseSemistandardTableau) (k : ℕ) :
    T.leftKey.colSet k =
      (List.range k).foldr (fun j acc ↦ leftKeyStep (T.colSet j) acc)
        (T.colSet k) :=
  (colSet_ofColSets _ _ _ _ k).trans (leftKeyColSet_eq_foldr_colSet T k)

/-- Column `k` of `T.leftKey` is empty whenever `T.shape.rowLen 0 ≤ k`. -/
theorem colSet_leftKey_of_rowLen_zero_le (T : ReverseSemistandardTableau) {k : ℕ}
    (hk : T.shape.rowLen 0 ≤ k) : T.leftKey.colSet k = ∅ :=
  T.leftKey.colSet_eq_empty_of_rowLen_zero_le hk

/-- Adjacent column sets of `T.leftKey` satisfy `T.leftKey.colSet (k + 1) ⊆ T.leftKey.colSet k`. -/
theorem colSet_leftKey_subset_succ (T : ReverseSemistandardTableau) (k : ℕ) :
    T.leftKey.colSet (k + 1) ⊆ T.leftKey.colSet k := by
  change (ofColSets _ _ _ _).colSet (k + 1) ⊆ (ofColSets _ _ _ _).colSet k
  rw [colSet_ofColSets, colSet_ofColSets]; exact leftKeyColSet_subset_succ k T

@[simp] theorem colSet_leftKey_zero (T : ReverseSemistandardTableau) :
    T.leftKey.colSet 0 = T.colSet 0 := by rw [colSet_leftKey]; rfl

/-- Column-deletion recurrence for `T.leftKey`: column `k + 1` of `T.leftKey` is obtained by
applying `leftKeyStep (T.colSet 0)` to column `k` of `T.shiftLeft.leftKey`. -/
theorem colSet_leftKey_succ (T : ReverseSemistandardTableau) (k : ℕ) :
    T.leftKey.colSet (k + 1) =
      leftKeyStep (T.colSet 0) (T.shiftLeft.leftKey.colSet k) := by
  change (ofColSets _ _ _ _).colSet (k + 1) =
    leftKeyStep (T.colSet 0) ((ofColSets _ _ _ _).colSet k)
  rw [colSet_ofColSets, colSet_ofColSets]; exact leftKeyColSet_succ T k

theorem colSet_leftKey_subset_zero (T : ReverseSemistandardTableau) (k : ℕ) :
    T.leftKey.colSet k ⊆ T.colSet 0 := by
  change (ofColSets _ _ _ _).colSet k ⊆ T.colSet 0
  rw [colSet_ofColSets]; exact (leftKeyColSet_subset_and_card k T).1

private lemma descGet_le_leftKeyStep {C₁ C₂ : Finset ℕ} (h : GaleNatLe C₂ C₁)
    (i : ℕ) : descGet C₂ i ≤ descGet (leftKeyStep C₁ C₂) i := by
  have hcard := card_leftKeyStep h
  by_cases hi : i < C₂.card
  · have hi' : i < (leftKeyStep C₁ C₂).card := hcard ▸ hi
    rw [descGet_eq_orderEmbOfFin, descGet_eq_orderEmbOfFin, dite_eq_left hi, dite_eq_left hi']
    have hge := orderEmbOfFin_le_leftKeyStep h ⟨C₂.card - 1 - i, by omega⟩
    have heq : (leftKeyStep C₁ C₂).orderEmbOfFin rfl
        ⟨(leftKeyStep C₁ C₂).card - 1 - i, by omega⟩ =
        (leftKeyStep C₁ C₂).orderEmbOfFin hcard ⟨C₂.card - 1 - i, by omega⟩ :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by dsimp only; omega)
    rwa [heq]
  · rw [descGet_of_not_lt hi, descGet_of_not_lt (hcard ▸ hi)]

/-- Entrywise dominance `T ≤ T.leftKey` for every reverse semistandard Young tableau `T`. -/
theorem le_leftKey (T : ReverseSemistandardTableau) : T ≤ T.leftKey := by
  refine ⟨T.leftKey_shape.symm, fun i k ↦ ?_⟩
  induction k generalizing T with
  | zero =>
    rw [T.entry_eq_descGet_colSet i 0, T.leftKey.entry_eq_descGet_colSet i 0, colSet_leftKey_zero]
  | succ k ih =>
    have hih := ih T.shiftLeft
    rw [shiftLeft_entry, T.shiftLeft.leftKey.entry_eq_descGet_colSet i k] at hih
    have hsub₀ := T.shiftLeft.colSet_leftKey_subset_zero k
    rw [colSet_shiftLeft] at hsub₀
    rw [T.leftKey.entry_eq_descGet_colSet i (k + 1), colSet_leftKey_succ]
    exact hih.trans (descGet_le_leftKeyStep
      (galeNatLe_of_subset_left hsub₀ (T.galeNatLe_colSet_succ 0)) i)

/-- Whenever the columns of `K` satisfy `K.colSet (j + 1) ⊆ K.colSet j` for all `j`, membership in
`K.colSet j` is equivalent to `j < K.weight v`. -/
theorem mem_colSet_iff_lt_weight_of_nested {K : ReverseSemistandardTableau}
    (hsub : ∀ j, K.colSet (j + 1) ⊆ K.colSet j) (v j : ℕ) :
    v ∈ K.colSet j ↔ j < K.weight v := by
  let S := (Finset.range (K.shape.rowLen 0)).filter fun c ↦ v ∈ K.colSet c
  have hS_eq : Finset.range (K.weight v) = S := by
    have hcard : S.card = K.weight v := (K.weight_eq_card_filter_colSet v).symm
    rw [← hcard]
    refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [Finset.card_range])
    have hc_lt : c < S.card := Finset.mem_range.mp hc
    by_contra hc_not
    have hsub_range : S ⊆ Finset.range c := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hx_r, hxv⟩
      refine Finset.mem_range.mpr ?_
      by_contra hcx; push Not at hcx
      have hcr : c < K.shape.rowLen 0 := lt_of_le_of_lt hcx (Finset.mem_range.mp hx_r)
      exact hc_not (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hcr, subset_of_succ_subset hsub hcx hxv⟩)
    have hle := (Finset.card_le_card hsub_range).trans_eq (Finset.card_range c)
    omega
  rw [← Finset.mem_range, hS_eq]
  simp only [S, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun hv ↦ ⟨?_, hv⟩, fun h ↦ h.2⟩
  by_contra hj; push Not at hj
  rw [K.colSet_eq_empty_of_rowLen_zero_le hj] at hv
  exact Finset.notMem_empty v hv

/-- When `K.colSet (j + 1) ⊆ K.colSet j` for all `j`, `K.leftKey = K`. -/
theorem leftKey_eq_self_of_nested {K : ReverseSemistandardTableau}
    (hsub : ∀ j, K.colSet (j + 1) ⊆ K.colSet j) : K.leftKey = K := by
  refine eq_of_shape_eq_of_colSet_eq K.leftKey_shape fun k ↦ ?_
  rw [colSet_leftKey]
  have hfold : ∀ (l : List ℕ), (∀ j ∈ l, j ≤ k) →
      l.foldr (fun j acc ↦ leftKeyStep (K.colSet j) acc) (K.colSet k) =
        K.colSet k := fun l hl ↦ by
    induction l with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldr_cons]
      rw [ih fun x hx ↦ hl x (List.mem_cons_of_mem j hx)]
      exact leftKeyStep_of_subset
        (subset_of_succ_subset hsub (hl j List.mem_cons_self))
  exact hfold (List.range k) fun j hj ↦ (List.mem_range.mp hj).le

@[simp] theorem leftKey_leftKey (T : ReverseSemistandardTableau) :
    T.leftKey.leftKey = T.leftKey :=
  leftKey_eq_self_of_nested T.colSet_leftKey_subset_succ

end ReverseSemistandardTableau

namespace ReverseSetValuedTableau

/-- Willis's left key $K_-(T) = K_-(L(T))$ of a reverse set-valued tableau `T`. -/
@[expose]
def leftKey (T : ReverseSetValuedTableau) : ReverseSemistandardTableau :=
  T.leadingTableau.leftKey

theorem leftKey_def (T : ReverseSetValuedTableau) : T.leftKey = T.leadingTableau.leftKey := rfl

@[simp] theorem leftKey_shape (T : ReverseSetValuedTableau) : T.leftKey.shape = T.shape :=
  T.leadingTableau.leftKey_shape

@[simp] theorem leftKey_toSetValued (T : ReverseSemistandardTableau) :
    T.toSetValued.leftKey = T.leftKey := by
  rw [leftKey_def, leadingTableau_toSetValued]

@[simp] theorem colSet_leftKey_zero (T : ReverseSetValuedTableau) :
    T.leftKey.colSet 0 = T.leadingTableau.colSet 0 :=
  T.leadingTableau.colSet_leftKey_zero

theorem colSet_leftKey_succ (T : ReverseSetValuedTableau) (k : ℕ) :
    T.leftKey.colSet (k + 1) =
      leftKeyStep (T.leadingTableau.colSet 0) (T.shiftLeft.leftKey.colSet k) := by
  rw [leftKey_def, leftKey_def, leadingTableau_shiftLeft, T.leadingTableau.colSet_leftKey_succ]

end ReverseSetValuedTableau

end KeyPolynomial
