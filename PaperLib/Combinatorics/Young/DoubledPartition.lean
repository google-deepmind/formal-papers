module

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell

import TauCeti.Combinatorics.Young.Corner

/-!
# Strict Partitions, Signed Schubert Codes, and Doubled Young Diagrams

Strict Young diagrams (`YoungDiagram.IsStrictPartition`), bounded strict diagrams
(`YoungDiagram.StrictBoxDiagram`), Purbhoo's signed Schubert codes (`signedCode`), doubled
partitions (`doubled : StrictBoxDiagram n → BoxDiagram n (n + 1)`), orthogonal jump-pivot
anti-involution characterizations, and subdiagram box-removal interpolation.

## Main declarations

- `YoungDiagram.BoxDiagram.orderIsoAntitoneFun`, `YoungDiagram.BoxDiagram.exists_le_and_card_eq`.
- `YoungDiagram.IsStrictPartition`, `YoungDiagram.FitsInStrictBox`, `YoungDiagram.StrictBoxDiagram`,
  `YoungDiagram.StrictBoxDiagram.equivFinsetFin`, `YoungDiagram.StrictBoxDiagram.equivFinsetIcc`,
  `YoungDiagram.StrictBoxDiagram.card_strictBoxDiagram`,
  `YoungDiagram.StrictBoxDiagram.exists_le_and_card_eq`.
- `YoungDiagram.StrictBoxDiagram.signedCode`, `YoungDiagram.StrictBoxDiagram.strictAnti_signedCode`,
  `YoungDiagram.StrictBoxDiagram.image_natAbs_signedCode`,
  `YoungDiagram.StrictBoxDiagram.eq_signedCode_of_strictAnti`,
  `YoungDiagram.StrictBoxDiagram.equivSignedCode`.
- `YoungDiagram.StrictBoxDiagram.doubled`, `YoungDiagram.StrictBoxDiagram.card_doubled`,
  `YoungDiagram.StrictBoxDiagram.doubledOrderEmbedding`,
  `YoungDiagram.StrictBoxDiagram.schubertFlagIndex`, `YoungDiagram.IsOrthogonalPivotSet`,
  `YoungDiagram.StrictBoxDiagram.equivOrthogonalPivotSet`,
  `YoungDiagram.BoxDiagram.mem_range_doubled_iff_oddPivotFinset`,
  `YoungDiagram.BoxDiagram.mem_range_doubled_iff_pivotFinset`.
-/

public section

namespace YoungDiagram

/-! ### Bounded row-length order isomorphism and rectangular box-removal interpolation -/

namespace BoxDiagram

/-- Order isomorphism between `BoxDiagram k m` and antitone functions `Fin k → ℕ` bounded by `m`. -/
def orderIsoAntitoneFun (k m : ℕ) :
    BoxDiagram k m ≃o {f : Fin k → ℕ // Antitone f ∧ ∀ i : Fin k, f i ≤ m} where
  toFun lam := ⟨fun i ↦ lam.val.rowLen i.val, fun _ _ hij ↦ lam.val.rowLen_anti _ _ hij,
    fun i ↦ lam.rowLen_le i.val⟩
  invFun f := ⟨ofRowLensFin f.val f.property.1, fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le
      f.val f.property.1, by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (rowLen_ofRowLensFin_eq_zero_of_le f.val f.property.1 le_rfl).trans_le (Nat.zero_le m)
    · simpa only [rowLen_ofRowLensFin f.val f.property.1 ⟨0, hk⟩] using f.property.2 ⟨0, hk⟩⟩⟩
  left_inv lam := Subtype.ext (ofRowLensFin_rowLen lam.val lam.colLen_zero_le)
  right_inv f := Subtype.ext (funext fun i ↦ rowLen_ofRowLensFin f.val f.property.1 i)
  map_rel_iff' {lam₁ lam₂} := by
    change (∀ i : Fin k, lam₁.val.rowLen i.val ≤ lam₂.val.rowLen i.val) ↔ lam₁.val ≤ lam₂.val
    rw [le_iff_forall_rowLen_le]
    refine ⟨fun h i ↦ if hi : i < k then h ⟨i, hi⟩ else ?_, fun h i ↦ h i.val⟩
    rw [rowLen_eq_zero_iff.mpr (lam₁.colLen_zero_le.trans (not_lt.mp hi))]; exact Nat.zero_le _

@[simp, grind =] theorem coe_orderIsoAntitoneFun_apply {k m : ℕ} (lam : BoxDiagram k m)
    (i : Fin k) : (orderIsoAntitoneFun k m lam).val i = lam.val.rowLen i.val := (rfl)

@[simp, grind =] theorem coe_orderIsoAntitoneFun_symm_apply {k m : ℕ}
    (f : {f : Fin k → ℕ // Antitone f ∧ ∀ i : Fin k, f i ≤ m}) :
    ((orderIsoAntitoneFun k m).symm f).val = ofRowLensFin f.val f.property.1 := (rfl)

/-- Containment in `BoxDiagram k m` reverses pointwise comparison of `pivotEmb`. -/
@[simp] theorem pivotEmb_le_pivotEmb_iff {k m : ℕ} {lam₁ lam₂ : BoxDiagram k m} :
    (∀ i : Fin k, lam₂.pivotEmb i ≤ lam₁.pivotEmb i) ↔ lam₁ ≤ lam₂ := by
  rw [← (orderIsoAntitoneFun k m).le_iff_le]; refine forall_congr' fun i ↦ ?_
  rw [Fin.le_def, coe_pivotEmb_apply, coe_pivotEmb_apply]
  change m + i.val - lam₂.val.rowLen i.val ≤ m + i.val - lam₁.val.rowLen i.val ↔
    lam₁.val.rowLen i.val ≤ lam₂.val.rowLen i.val
  have := lam₁.rowLen_le i.val; have := lam₂.rowLen_le i.val; omega

end BoxDiagram

/-- Every Young diagram `μ` admits a subdiagram `lam ≤ μ` of any prescribed size `k ≤ μ.card`. -/
theorem exists_le_and_card_eq (μ : YoungDiagram) {k : ℕ} (hk : k ≤ μ.card) :
    ∃ lam : YoungDiagram, lam ≤ μ ∧ lam.card = k := by
  suffices ∀ n (ν : YoungDiagram), ν.card = n → k ≤ n → ∃ lam ≤ ν, lam.card = k from
    this μ.card μ rfl hk
  intro n; induction n with
  | zero => intro ν _ _; exact ⟨ν, le_rfl, by omega⟩
  | succ n ih =>
    intro ν hν hkn; rcases eq_or_lt_of_le hkn with rfl | hlt; · exact ⟨ν, le_rfl, hν⟩
    obtain ⟨c, hc⟩ := exists_isCorner (μ := ν) (by omega)
    obtain ⟨lam, hle, hcard⟩ := ih (ν.erase c) (by have := hc.card_erase; omega)
      (Nat.lt_succ_iff.mp hlt)
    exact ⟨lam, hle.trans (ν.erase_le c), hcard⟩

/-- Every `μ : BoxDiagram d m` admits a subdiagram `lam ≤ μ` of any size `k ≤ μ.1.card`. -/
theorem BoxDiagram.exists_le_and_card_eq {d m : ℕ} (μ : BoxDiagram d m) {k : ℕ}
    (hk : k ≤ μ.val.card) : ∃ lam : BoxDiagram d m, lam ≤ μ ∧ lam.val.card = k := by
  obtain ⟨lam, hle, hcard⟩ := YoungDiagram.exists_le_and_card_eq μ.val hk
  exact ⟨⟨lam, fitsInBox_iff.mpr ⟨(colLen_le_of_le hle 0).trans μ.colLen_zero_le,
    (rowLen_le_of_le hle 0).trans (μ.rowLen_le 0)⟩⟩, hle, hcard⟩

/-! ### Strict partitions and bounded strict box diagrams -/

/-- A Young diagram `σ` is a strict partition if its positive row lengths strictly decrease. -/
def IsStrictPartition (σ : YoungDiagram) : Prop :=
  ∀ i j : ℕ, i < j → 0 < σ.rowLen i → σ.rowLen j < σ.rowLen i

@[simp, grind =] theorem isStrictPartition_iff {σ : YoungDiagram} :
    σ.IsStrictPartition ↔ ∀ i j : ℕ, i < j → 0 < σ.rowLen i → σ.rowLen j < σ.rowLen i := Iff.rfl

/-- `σ` is strict iff every positive row is strictly longer than the next row. -/
theorem isStrictPartition_iff_rowLen_succ_lt {σ : YoungDiagram} :
    σ.IsStrictPartition ↔ ∀ i : ℕ, 0 < σ.rowLen i → σ.rowLen (i + 1) < σ.rowLen i :=
  ⟨fun h i hi ↦ h i (i + 1) (Nat.lt_succ_self i) hi,
    fun h i j hij hi ↦ (σ.rowLen_anti (i + 1) j hij).trans_lt (h i hi)⟩

/-- `σ` is strict iff `σ.rowLen` is strictly antitone on `Set.Iio (σ.colLen 0)`. -/
theorem isStrictPartition_iff_strictAntiOn {σ : YoungDiagram} :
    σ.IsStrictPartition ↔ StrictAntiOn σ.rowLen (Set.Iio (σ.colLen 0)) :=
  ⟨fun h i hi _ _ hij ↦ h i _ hij (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)),
    fun h i j hij hi ↦ if hj : j < σ.colLen 0 then
      h (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hi)) hj hij
    else by rw [rowLen_eq_zero_iff.mpr (not_lt.mp hj)]; exact hi⟩

/-- For a strict partition `σ`, `σ.rowLen` is strictly antitone on `Set.Iio (σ.colLen 0)`. -/
theorem IsStrictPartition.strictAntiOn {σ : YoungDiagram} (hσ : σ.IsStrictPartition) :
    StrictAntiOn σ.rowLen (Set.Iio (σ.colLen 0)) := isStrictPartition_iff_strictAntiOn.mp hσ

/-- Constructive decidability of `YoungDiagram.IsStrictPartition`. -/
instance instDecidableIsStrictPartition (σ : YoungDiagram) : Decidable σ.IsStrictPartition :=
  decidable_of_iff (∀ i < σ.colLen 0, σ.rowLen (i + 1) < σ.rowLen i) <| by
    rw [isStrictPartition_iff_rowLen_succ_lt]
    exact ⟨fun h i hi ↦ h i (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hi)),
      fun h i hi ↦ h i (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi))⟩

/-- If `σ` is strict, `i ≤ j`, and `0 < σ.rowLen j`, then `j + σ.rowLen j ≤ i + σ.rowLen i`. -/
theorem IsStrictPartition.add_rowLen_le_of_le {σ : YoungDiagram} (hσ : σ.IsStrictPartition)
    {i j : ℕ} (hij : i ≤ j) (hj : 0 < σ.rowLen j) : j + σ.rowLen j ≤ i + σ.rowLen i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hm_pos : 0 < σ.rowLen m := hj.trans_le (σ.rowLen_anti m (m + 1) (Nat.le_succ m))
    have := hσ m (m + 1) (Nat.lt_succ_self m) hm_pos; have := ih hm_pos; omega

/-- Every strict partition satisfies `σ.colLen 0 ≤ σ.rowLen 0`. -/
theorem IsStrictPartition.colLen_zero_le_rowLen_zero {σ : YoungDiagram} (hσ : σ.IsStrictPartition) :
    σ.colLen 0 ≤ σ.rowLen 0 := by
  rcases Nat.eq_zero_or_pos (σ.colLen 0) with h0 | hpos; · omega
  have hr_pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos))
  have := hσ.add_rowLen_le_of_le (Nat.zero_le (σ.colLen 0 - 1)) hr_pos; omega

/-- The empty Young diagram is a strict partition. -/
theorem isStrictPartition_bot : (⊥ : YoungDiagram).IsStrictPartition := by simp

/-- Positive non-vacuity witness for `IsStrictPartition` via the staircase `(2, 1)`. -/
theorem exists_isStrictPartition : ∃ σ : YoungDiagram, σ ≠ ⊥ ∧ σ.IsStrictPartition := by
  let hf : Antitone ![2, 1] := Fin.antitone_iff_succ_le.mpr (by decide)
  have h0 : (ofRowLensFin ![2, 1] hf).rowLen 0 = 2 := rowLen_ofRowLensFin ![2, 1] hf 0
  have h1 : (ofRowLensFin ![2, 1] hf).rowLen 1 = 1 := rowLen_ofRowLensFin ![2, 1] hf 1
  refine ⟨ofRowLensFin ![2, 1] hf, fun hbot ↦ by rw [hbot, rowLen_bot] at h0; omega,
    isStrictPartition_iff_rowLen_succ_lt.mpr fun i hi ↦ ?_⟩
  rcases i with _ | _ | i
  · rw [h0, h1]; decide
  · rw [h1, rowLen_ofRowLensFin_eq_zero_of_le ![2, 1] hf le_rfl]; decide
  · rw [rowLen_ofRowLensFin_eq_zero_of_le ![2, 1] hf (by omega)] at hi; omega

/-- Negative non-vacuity witness for `IsStrictPartition` via the `2 × 2` square. -/
theorem exists_not_isStrictPartition : ∃ σ : YoungDiagram, ¬ σ.IsStrictPartition :=
  ⟨(BoxDiagram.boxTop 2 2).val, fun h ↦ by have hlt := h 0 1 Nat.one_pos (by simp); simp at hlt⟩

/-- Removing the final cell of the last non-empty row of a non-empty strict partition preserves
`IsStrictPartition` and reduces `card` by `1`. -/
theorem IsStrictPartition.exists_erase_lt_of_pos {κ : YoungDiagram} (hκ : κ.IsStrictPartition)
    (hpos : 0 < κ.card) :
    ∃ σ : YoungDiagram, σ ≤ κ ∧ σ.IsStrictPartition ∧ σ.card + 1 = κ.card := by
  have hcol_pos : 0 < κ.colLen 0 := by
    by_contra h0; have hcard := card_eq_sum_range_rowLen κ (not_lt.mp h0)
    rw [Finset.sum_range_zero] at hcard; omega
  let r := κ.colLen 0 - 1
  have hr_pos : 0 < κ.rowLen r :=
    mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.sub_lt hcol_pos Nat.one_pos))
  have hr1 : κ.rowLen (r + 1) = 0 := rowLen_eq_zero_iff.mpr (by dsimp [r]; omega)
  let c : ℕ × ℕ := (r, κ.rowLen r - 1)
  have hcorner : IsCorner κ c := by
    rw [isCorner_def, mem_iff_lt_rowLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]; dsimp [c]; omega
  refine ⟨κ.erase c, κ.erase_le c, isStrictPartition_iff_rowLen_succ_lt.mpr fun i hi ↦ ?_,
    hcorner.card_erase⟩
  have hi_le : i ≤ r := by
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
      (hi.trans_le (rowLen_le_of_le (κ.erase_le c) i))); dsimp [r]; omega
  simp only [hcorner.rowLen_erase, c] at hi ⊢; rcases eq_or_lt_of_le hi_le with rfl | hilt
  · rw [ite_eq_left rfl] at hi ⊢
    rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)), hr1]; exact hi
  · rw [ite_eq_right (Nat.ne_of_gt hilt)] at hi ⊢
    have := hκ i (i + 1) (Nat.lt_succ_self i) hi; split_ifs <;> omega

/-- Every strict partition `κ` admits a strict subdiagram `σ ≤ κ` of any size `k ≤ κ.card`. -/
theorem IsStrictPartition.exists_le_and_isStrictPartition_and_card_eq {κ : YoungDiagram}
    (hκ : κ.IsStrictPartition) {k : ℕ} (hk : k ≤ κ.card) :
    ∃ σ : YoungDiagram, σ ≤ κ ∧ σ.IsStrictPartition ∧ σ.card = k := by
  suffices ∀ m (ν : YoungDiagram), ν.IsStrictPartition → ν.card = m → k ≤ m →
      ∃ σ ≤ ν, σ.IsStrictPartition ∧ σ.card = k from this κ.card κ hκ rfl hk
  intro m; induction m with
  | zero => intro ν hν _ _; exact ⟨ν, le_rfl, hν, by omega⟩
  | succ m ih =>
    intro ν hν hcard hkm; rcases eq_or_lt_of_le hkm with rfl | hlt; · exact ⟨ν, le_rfl, hν, hcard⟩
    obtain ⟨ν', hle, hν', hcard'⟩ := hν.exists_erase_lt_of_pos (by omega)
    obtain ⟨σ, hσ_le, hσ_s, hσ_c⟩ := ih ν' hν' (by omega) (Nat.lt_succ_iff.mp hlt)
    exact ⟨σ, hσ_le.trans hle, hσ_s, hσ_c⟩

/-- A Young diagram fits in the strict `n`-box (`Σ_n`) if it is strict and `σ.rowLen 0 ≤ n`. -/
def FitsInStrictBox (n : ℕ) (σ : YoungDiagram) : Prop := σ.IsStrictPartition ∧ σ.rowLen 0 ≤ n

@[simp, grind =] theorem fitsInStrictBox_iff {n : ℕ} {σ : YoungDiagram} :
    σ.FitsInStrictBox n ↔ σ.IsStrictPartition ∧ σ.rowLen 0 ≤ n := Iff.rfl

/-- Constructive decidability of `YoungDiagram.FitsInStrictBox`. -/
instance instDecidableFitsInStrictBox (n : ℕ) (σ : YoungDiagram) :
    Decidable (σ.FitsInStrictBox n) := decidable_of_iff _ fitsInStrictBox_iff.symm

/-- Every `σ` satisfying `FitsInStrictBox n` fits inside the `n × n` rectangle. -/
theorem FitsInStrictBox.fitsInBox {n : ℕ} {σ : YoungDiagram} (h : σ.FitsInStrictBox n) :
    σ.FitsInBox n n := fitsInBox_iff.mpr ⟨h.1.colLen_zero_le_rowLen_zero.trans h.2, h.2⟩

/-- The empty Young diagram fits inside every strict `n`-box. -/
theorem fitsInStrictBox_bot (n : ℕ) : (⊥ : YoungDiagram).FitsInStrictBox n :=
  ⟨isStrictPartition_bot, by simp⟩

/-- Negative non-vacuity witness for `YoungDiagram.FitsInStrictBox`. -/
theorem exists_not_fitsInStrictBox (n : ℕ) : ∃ σ : YoungDiagram, ¬ σ.FitsInStrictBox n :=
  ⟨(BoxDiagram.boxTop 1 (n + 1)).val, fun ⟨_, hrow⟩ ↦ by simp at hrow⟩

/-- The subtype `Σ_n` of strict Young diagrams with largest part at most `n`. -/
abbrev StrictBoxDiagram (n : ℕ) : Type := {σ : YoungDiagram // σ.FitsInStrictBox n}

namespace StrictBoxDiagram
section Basic
variable {n : ℕ}

/-- The empty strict diagram in `StrictBoxDiagram n`. -/
def bot (n : ℕ) : StrictBoxDiagram n := ⟨⊥, fitsInStrictBox_bot n⟩

@[simp, grind =] theorem coe_bot (n : ℕ) : (bot n).val = ⊥ := (rfl)

/-- `StrictBoxDiagram n` is inhabited by `bot n`. -/
instance instInhabited (n : ℕ) : Inhabited (StrictBoxDiagram n) := ⟨bot n⟩

/-- Every `σ : StrictBoxDiagram n` is a strict partition. -/
theorem isStrictPartition (σ : StrictBoxDiagram n) : σ.val.IsStrictPartition := σ.property.1

/-- The top row of `σ : StrictBoxDiagram n` has length at most `n`. -/
theorem rowLen_zero_le (σ : StrictBoxDiagram n) : σ.val.rowLen 0 ≤ n := σ.property.2

/-- Every `σ : StrictBoxDiagram n` has at most `n` non-empty rows. -/
theorem colLen_zero_le (σ : StrictBoxDiagram n) : σ.val.colLen 0 ≤ n :=
  σ.isStrictPartition.colLen_zero_le_rowLen_zero.trans σ.rowLen_zero_le

/-- Every row of `σ : StrictBoxDiagram n` has length at most `n`. -/
theorem rowLen_le (σ : StrictBoxDiagram n) (i : ℕ) : σ.val.rowLen i ≤ n :=
  (σ.val.rowLen_anti 0 i (Nat.zero_le i)).trans σ.rowLen_zero_le

/-- For every `j : Fin n`, `j + σ.1.rowLen j ≤ n`. -/
theorem add_rowLen_le (σ : StrictBoxDiagram n) (j : Fin n) : j.val + σ.val.rowLen j.val ≤ n := by
  rcases Nat.eq_zero_or_pos (σ.val.rowLen j.val) with h0 | hpos; · have := j.isLt; omega
  have := σ.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le j.val) hpos
  have := σ.rowLen_zero_le; omega

/-- Canonical inclusion of `StrictBoxDiagram n` into `BoxDiagram n n`. -/
def toBoxDiagram (σ : StrictBoxDiagram n) : BoxDiagram n n := ⟨σ.val, σ.property.fitsInBox⟩

@[simp, grind =] theorem coe_toBoxDiagram (σ : StrictBoxDiagram n) : σ.toBoxDiagram.val =
    σ.val := (rfl)

/-- Every `κ : StrictBoxDiagram n` admits a strict subdiagram `σ ≤ κ` of any size `k ≤ κ.1.card`. -/
theorem exists_le_and_card_eq (κ : StrictBoxDiagram n) {k : ℕ} (hk : k ≤ κ.val.card) :
    ∃ σ : StrictBoxDiagram n, σ ≤ κ ∧ σ.val.card = k := by
  obtain ⟨σ, hle, hstrict, hcard⟩ :=
    κ.isStrictPartition.exists_le_and_isStrictPartition_and_card_eq hk
  exact ⟨⟨σ, hstrict, (rowLen_le_of_le hle 0).trans κ.rowLen_zero_le⟩, hle, hcard⟩

/-- The `i`-th part `σ_i` of `σ : StrictBoxDiagram n` for `i : Fin n`, padded by trailing zeros. -/
def part (σ : StrictBoxDiagram n) (i : Fin n) : ℕ := σ.val.rowLen i.val

@[simp, grind =] theorem part_apply (σ : StrictBoxDiagram n) (i : Fin n) :
    σ.part i = σ.val.rowLen i.val := (rfl)

/-- `σ.part : Fin n → ℕ` is antitone. -/
theorem antitone_part (σ : StrictBoxDiagram n) : Antitone σ.part :=
  fun _ _ hij ↦ σ.val.rowLen_anti _ _ hij

/-- `σ : StrictBoxDiagram n` is uniquely determined by `σ.part : Fin n → ℕ`. -/
theorem part_injective : Function.Injective (part (n := n)) := fun σ₁ σ₂ h ↦
  Subtype.ext <| rowLen_injective <| funext fun i ↦ if hi : i < n then congrFun h ⟨i, hi⟩ else by
    rw [rowLen_eq_zero_iff.mpr (σ₁.colLen_zero_le.trans (not_lt.mp hi)),
      rowLen_eq_zero_iff.mpr (σ₂.colLen_zero_le.trans (not_lt.mp hi))]

/-- Containment in `StrictBoxDiagram n` is pointwise comparison of `part : Fin n → ℕ`. -/
theorem le_iff_forall_part_le {σ₁ σ₂ : StrictBoxDiagram n} :
    σ₁ ≤ σ₂ ↔ ∀ i : Fin n, σ₁.part i ≤ σ₂.part i := by
  change σ₁.val ≤ σ₂.val ↔ _; rw [le_iff_forall_rowLen_le]
  refine ⟨fun h i ↦ h i.val, fun h i ↦ if hi : i < n then h ⟨i, hi⟩ else ?_⟩
  rw [rowLen_eq_zero_iff.mpr (σ₁.colLen_zero_le.trans (not_lt.mp hi))]; exact Nat.zero_le _

/-- The cell weight `|σ|` of `σ : StrictBoxDiagram n`. -/
def size (σ : StrictBoxDiagram n) : ℕ := σ.val.card

@[simp, grind =] theorem size_eq_card (σ : StrictBoxDiagram n) : σ.size = σ.val.card := (rfl)

/-- The sum of the `n` parts of `σ : StrictBoxDiagram n` equals `σ.1.card`. -/
theorem sum_part_eq_card (σ : StrictBoxDiagram n) : ∑ i : Fin n, σ.part i = σ.val.card := by
  rw [card_eq_sum_range_rowLen σ.val σ.colLen_zero_le,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ σ.val.rowLen i) n]; rfl

private def ofPartFun (f : Fin n → ℕ) (hf_anti : Antitone f)
    (hf_strict : ∀ i j : Fin n, i < j → 0 < f i → f j < f i)
    (hf_le : ∀ i : Fin n, f i ≤ n) : StrictBoxDiagram n :=
  ⟨ofRowLensFin f hf_anti, fitsInStrictBox_iff.mpr ⟨isStrictPartition_iff_rowLen_succ_lt.mpr
    fun i hi ↦ by
      by_cases hin : i < n
      · rw [rowLen_ofRowLensFin f hf_anti ⟨i, hin⟩] at hi ⊢; by_cases hi1 : i + 1 < n
        · rw [rowLen_ofRowLensFin f hf_anti ⟨i + 1, hi1⟩]
          exact hf_strict ⟨i, hin⟩ ⟨i + 1, hi1⟩ (Nat.lt_succ_self i) hi
        · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf_anti (not_lt.mp hi1)]; exact hi
      · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf_anti (not_lt.mp hin)] at hi; omega, by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (rowLen_ofRowLensFin_eq_zero_of_le f hf_anti le_rfl).trans_le le_rfl
    · simpa only [rowLen_ofRowLensFin f hf_anti ⟨0, hn⟩] using hf_le ⟨0, hn⟩⟩⟩

@[simp] private theorem rowLen_ofPartFun (f : Fin n → ℕ) {hf_anti : Antitone f}
    {hf_strict : ∀ i j : Fin n, i < j → 0 < f i → f j < f i} {hf_le : ∀ i : Fin n, f i ≤ n}
    (i : Fin n) : (ofPartFun f hf_anti hf_strict hf_le).val.rowLen i.val = f i :=
  rowLen_ofRowLensFin f hf_anti i

/-! ### Subset bijection `StrictBoxDiagram n ≃ Finset (Fin n)` and cardinality `2 ^ n` -/

/-- The subset of `Fin n` encoding nonzero parts of `σ`: `k ∈ σ.partPredFinset` iff `k + 1` occurs
as a row length of `σ`. -/
def partPredFinset (σ : StrictBoxDiagram n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ ∃ i : Fin n, σ.val.rowLen i.val = k.val + 1

@[simp, grind =] theorem mem_partPredFinset_iff {σ : StrictBoxDiagram n} {k : Fin n} :
    k ∈ σ.partPredFinset ↔ ∃ i : Fin n, σ.val.rowLen i.val = k.val + 1 := by simp [partPredFinset]

/-- `σ : StrictBoxDiagram n` is uniquely determined by `σ.partPredFinset`. -/
theorem partPredFinset_injective : Function.Injective (partPredFinset (n := n)) := by
  have hstep : ∀ {σ₁ σ₂ : StrictBoxDiagram n}, σ₁.partPredFinset ⊆ σ₂.partPredFinset →
      ∀ i : ℕ, (∀ j < i, σ₁.val.rowLen j = σ₂.val.rowLen j) →
          σ₁.val.rowLen i ≤ σ₂.val.rowLen i := by
    intro σ₁ σ₂ hsub i ih; by_contra hgt; replace hgt := not_le.mp hgt
    have hpos : 0 < σ₁.val.rowLen i := Nat.zero_lt_of_lt hgt
    have hi_lt := (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hpos)).trans_le σ₁.colLen_zero_le
    have hmem : (⟨σ₁.val.rowLen i - 1, by have := σ₁.rowLen_le i; omega⟩ : Fin n) ∈
        σ₂.partPredFinset := hsub (mem_partPredFinset_iff.mpr ⟨⟨i, hi_lt⟩, by dsimp; omega⟩)
    obtain ⟨m, hm⟩ := mem_partPredFinset_iff.mp hmem
    have hm' : σ₂.val.rowLen m.val = σ₁.val.rowLen i := by rw [hm, Fin.val_mk]; omega
    rcases lt_or_ge m.val i with hmi | him
    · have := ih m.val hmi; have := σ₁.isStrictPartition m.val i hmi (by omega); omega
    · have := σ₂.val.rowLen_anti i m.val him; omega
  intro σ₁ σ₂ h; refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
  induction i using Nat.strong_induction_on with
  | ind i ih => exact le_antisymm (hstep h.le i ih) (hstep h.ge i fun j hj ↦ (ih j hj).symm)

private def rowLenOfFinsetFin (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  if hi : i.val < S.card then (S.orderEmbOfFin rfl ⟨S.card - 1 - i.val, by omega⟩).val + 1 else 0

private def ofFinsetFin (S : Finset (Fin n)) : StrictBoxDiagram n :=
  ofPartFun (rowLenOfFinsetFin S)
    (show Antitone (rowLenOfFinsetFin S) from fun i j hij ↦ by
      have hij_val : i.val ≤ j.val := hij; dsimp only [rowLenOfFinsetFin]
      by_cases hj : j.val < S.card
      · rw [dite_eq_left (hij_val.trans_lt hj), dite_eq_left hj]
        exact Nat.add_le_add_right
          (Fin.le_def.mp ((S.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega)))) 1
      · rw [dite_eq_right hj]; exact Nat.zero_le _)
    (fun i j hij hi ↦ by
      have hij_lt : i.val < j.val := hij; dsimp only [rowLenOfFinsetFin] at hi ⊢
      have his : i.val < S.card := by
        by_contra hns; rw [dite_eq_right hns] at hi; exact lt_irrefl 0 hi
      rw [dite_eq_left his]; split_ifs with hjs
      · exact Nat.add_lt_add_right
          ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) 1
      · exact Nat.succ_pos _)
    (fun i ↦ by
      dsimp only [rowLenOfFinsetFin]; split_ifs with his
      · exact (S.orderEmbOfFin rfl _).isLt
      · exact Nat.zero_le n)

private theorem partPredFinset_ofFinsetFin (S : Finset (Fin n)) :
    (ofFinsetFin S).partPredFinset = S := by
  have hcard_le : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  ext k; rw [mem_partPredFinset_iff]; simp only [ofFinsetFin, rowLen_ofPartFun]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hk ↦ ?_⟩
  · dsimp only [rowLenOfFinsetFin] at hi; split_ifs at hi with his
    exact Fin.ext (Nat.succ.inj hi) ▸ Finset.orderEmbOfFin_mem S rfl _
  · obtain ⟨idx, rfl⟩ : k ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    have hlt : S.card - 1 - idx.val < S.card := by have := idx.isLt; omega
    refine ⟨⟨S.card - 1 - idx.val, hlt.trans_le hcard_le⟩, ?_⟩
    dsimp only [rowLenOfFinsetFin]; rw [dite_eq_left hlt]
    have hidx : (⟨S.card - 1 - (S.card - 1 - idx.val), by omega⟩ : Fin S.card) = idx :=
      Fin.ext (by dsimp; have := idx.isLt; omega)
    rw [hidx]

/-- Canonical bijection between `StrictBoxDiagram n` and `Finset (Fin n)`. -/
def equivFinsetFin (n : ℕ) : StrictBoxDiagram n ≃ Finset (Fin n) where
  toFun := partPredFinset
  invFun := ofFinsetFin
  left_inv σ := partPredFinset_injective (partPredFinset_ofFinsetFin σ.partPredFinset)
  right_inv := partPredFinset_ofFinsetFin

@[simp, grind =] theorem equivFinsetFin_apply (σ : StrictBoxDiagram n) :
    equivFinsetFin n σ = σ.partPredFinset := (rfl)

/-- Explicit row-length formula for `(equivFinsetFin n).symm S`. -/
theorem rowLen_equivFinsetFin_symm (S : Finset (Fin n)) (i : Fin n) :
    ((equivFinsetFin n).symm S).val.rowLen i.val =
      if hi : i.val < S.card then (S.orderEmbOfFin rfl ⟨S.card - 1 - i.val, by omega⟩).val + 1
      else 0 := by
  change (ofFinsetFin S).val.rowLen i.val = _; rw [ofFinsetFin, rowLen_ofPartFun]; rfl

/-- Finite-type instance on `StrictBoxDiagram n` transported from `Finset (Fin n)`. -/
instance instFintype (n : ℕ) : Fintype (StrictBoxDiagram n) :=
  Fintype.ofEquiv (Finset (Fin n)) (equivFinsetFin n).symm

/-- There are `2 ^ n` strict Young diagrams fitting inside the strict `n`-box `Σ_n`. -/
@[simp] theorem card_strictBoxDiagram (n : ℕ) : Fintype.card (StrictBoxDiagram n) = 2 ^ n := by
  rw [Fintype.card_congr (equivFinsetFin n), Fintype.card_finset, Fintype.card_fin]

/-- For every `0 < n`, `StrictBoxDiagram n` is nontrivial. -/
instance instNontrivial [NeZero n] : Nontrivial (StrictBoxDiagram n) :=
  Fintype.one_lt_card_iff_nontrivial.mp <| by
    rw [card_strictBoxDiagram]; exact Nat.one_lt_two_pow NeZero.out

/-- Equivalence between `StrictBoxDiagram n` and finite subsets of `Finset.Icc 1 n`. -/
def equivFinsetIcc (n : ℕ) : StrictBoxDiagram n ≃ {S : Finset ℕ // S ⊆ Finset.Icc 1 n} :=
  (equivFinsetFin n).trans
    { toFun := fun S ↦ ⟨S.image fun k : Fin n ↦ k.val + 1, fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k.val, k.isLt⟩⟩
      invFun := fun T ↦ Finset.univ.filter fun k : Fin n ↦ k.val + 1 ∈ T.val
      left_inv := fun S ↦ by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨j, hj, hjk⟩ ↦ Fin.ext (Nat.succ.inj hjk) ▸ hj, fun hk ↦ ⟨k, hk, rfl⟩⟩
      right_inv := fun T ↦ Subtype.ext <| by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk, fun hx ↦ ?_⟩
        have hx_mem := Finset.mem_Icc.mp (T.property hx)
        exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hx_mem.1] using hx,
          Nat.sub_add_cancel hx_mem.1⟩ }

@[simp, grind =] theorem mem_equivFinsetIcc_iff {σ : StrictBoxDiagram n} {p : ℕ} :
    p ∈ (equivFinsetIcc n σ).val ↔ 0 < p ∧ ∃ i : Fin n, σ.val.rowLen i.val = p := by
  simp only [equivFinsetIcc, Equiv.trans_apply, Equiv.coe_fn_mk, Finset.mem_image,
    equivFinsetFin_apply, mem_partPredFinset_iff]
  exact ⟨fun ⟨k, ⟨i, hi⟩, hkp⟩ ↦ hkp ▸ ⟨Nat.succ_pos k.val, i, hi⟩, fun ⟨hp, i, hi⟩ ↦ by
    subst hi; have := σ.rowLen_le i.val
    exact ⟨⟨σ.val.rowLen i.val - 1, by omega⟩, ⟨i, by dsimp; omega⟩, by dsimp; omega⟩⟩

/-! ### Signed Schubert code `signedCode : Fin n → ℤ` -/

/-- Number of indices `j : Fin n` satisfying `j ≤ i` and `i < j + σ_j`. -/
def shiftedCoverCount (σ : StrictBoxDiagram n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j.val ≤ i.val ∧ i.val < j.val + σ.val.rowLen j.val).card

theorem shiftedCoverCount_def (σ : StrictBoxDiagram n) (i : Fin n) :
    σ.shiftedCoverCount i = (Finset.univ.filter fun j : Fin n ↦
      j.val ≤ i.val ∧ i.val < j.val + σ.val.rowLen j.val).card := (rfl)

/-- When `0 < σ.1.rowLen i.val`, `σ.shiftedCoverCount i = i.val + 1`. -/
theorem shiftedCoverCount_of_pos (σ : StrictBoxDiagram n) {i : Fin n}
    (hi : 0 < σ.val.rowLen i.val) :
    σ.shiftedCoverCount i = i.val + 1 := by
  rw [shiftedCoverCount_def, ← Fin.card_Iic i]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
  exact ⟨And.left, fun hji ↦ ⟨hji, by
    have := σ.isStrictPartition.add_rowLen_le_of_le hji hi; omega⟩⟩

/-- When `σ.1.rowLen i.val = 0`, `σ.shiftedCoverCount i ≤ i.val`. -/
theorem shiftedCoverCount_le_of_eq_zero (σ : StrictBoxDiagram n) {i : Fin n}
    (hi : σ.val.rowLen i.val = 0) : σ.shiftedCoverCount i ≤ i.val := by
  rw [shiftedCoverCount_def]; refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq (Fin.card_Iio i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def] at hj ⊢
  rcases eq_or_lt_of_le hj.1 with hjeq | hjlt
  · have hj' : j = i := Fin.ext hjeq; subst hj'; omega
  · exact hjlt

/-- The signed Schubert code `σ̄ : Fin n → ℤ` of `σ : StrictBoxDiagram n`, defined at `i : Fin n`
by `σ_i - (i + 1) + #{j : Fin n | j ≤ i ∧ i < j + σ_j}`. -/
def signedCode (σ : StrictBoxDiagram n) (i : Fin n) : ℤ :=
  (σ.val.rowLen i.val : ℤ) - (i.val + 1 : ℤ) + (σ.shiftedCoverCount i : ℤ)

theorem signedCode_def (σ : StrictBoxDiagram n) (i : Fin n) :
    σ.signedCode i = (σ.val.rowLen i.val : ℤ) - (i.val + 1 : ℤ) + (σ.shiftedCoverCount i : ℤ) :=
        (rfl)

/-- Explicit filter-cardinality formula for `StrictBoxDiagram.signedCode`. -/
theorem signedCode_apply (σ : StrictBoxDiagram n) (i : Fin n) :
    σ.signedCode i = (σ.val.rowLen i.val : ℤ) - (i.val + 1 : ℤ) +
      ((Finset.univ.filter fun j : Fin n ↦
        j.val ≤ i.val ∧ i.val < j.val + σ.val.rowLen j.val).card : ℤ) := (rfl)

/-- On every positive row `0 < σ.1.rowLen i`, `σ.signedCode i` equals `σ.1.rowLen i`. -/
theorem signedCode_of_pos (σ : StrictBoxDiagram n) {i : Fin n} (hi : 0 < σ.val.rowLen i.val) :
    σ.signedCode i = (σ.val.rowLen i.val : ℤ) := by
  rw [signedCode_def, shiftedCoverCount_of_pos σ hi]; omega

/-- On every empty row `σ.1.rowLen i = 0`, `σ.signedCode i` is strictly negative. -/
theorem signedCode_neg_of_eq_zero (σ : StrictBoxDiagram n) {i : Fin n}
    (hi : σ.val.rowLen i.val = 0) :
    σ.signedCode i < 0 := by
  have := shiftedCoverCount_le_of_eq_zero σ hi; rw [signedCode_def, hi]; omega

@[simp, grind =] theorem signedCode_pos_iff (σ : StrictBoxDiagram n) (i : Fin n) :
    0 < σ.signedCode i ↔ 0 < σ.val.rowLen i.val := by
  rcases Nat.eq_zero_or_pos (σ.val.rowLen i.val) with h0 | hpos
  · exact ⟨fun h ↦ absurd h (not_lt.mpr (signedCode_neg_of_eq_zero σ h0).le), by omega⟩
  · exact ⟨fun _ ↦ hpos, fun _ ↦ by rw [signedCode_of_pos σ hpos]; omega⟩

@[simp, grind =] theorem signedCode_neg_iff (σ : StrictBoxDiagram n) (i : Fin n) :
    σ.signedCode i < 0 ↔ σ.val.rowLen i.val = 0 := by
  rcases Nat.eq_zero_or_pos (σ.val.rowLen i.val) with h0 | hpos
  · exact ⟨fun _ ↦ h0, fun _ ↦ signedCode_neg_of_eq_zero σ h0⟩
  · exact ⟨fun h ↦ by rw [signedCode_of_pos σ hpos] at h; omega, by omega⟩

/-- `σ.signedCode i` is never zero. -/
theorem signedCode_ne_zero (σ : StrictBoxDiagram n) (i : Fin n) : σ.signedCode i ≠ 0 := by
  rcases Nat.eq_zero_or_pos (σ.val.rowLen i.val) with h0 | hpos
  · exact (signedCode_neg_of_eq_zero σ h0).ne
  · rw [signedCode_of_pos σ hpos]; omega

/-- The signed Schubert code `σ.signedCode : Fin n → ℤ` is strictly decreasing (`StrictAnti`). -/
theorem strictAnti_signedCode (σ : StrictBoxDiagram n) : StrictAnti σ.signedCode := by
  cases n with
  | zero => exact Subsingleton.strictAnti _
  | succ m =>
    have hneg : StrictMono (fun i : Fin (m + 1) ↦ -σ.signedCode i) :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ neg_lt_neg_iff.mpr <| by
        rcases Nat.eq_zero_or_pos (σ.val.rowLen i.succ.val) with h0 | hpos
        · have hsub : σ.shiftedCoverCount i.succ ≤ σ.shiftedCoverCount i.castSucc := by
            rw [shiftedCoverCount_def, shiftedCoverCount_def]
            refine Finset.card_le_card fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
              Fin.val_castSucc] at hj ⊢
            rcases eq_or_lt_of_le hj.1 with hjeq | hjlt
            · have hj' : j = i.succ := Fin.ext hjeq; subst hj'
              simp only [Fin.val_succ] at hj h0; omega
            · exact ⟨Nat.lt_succ_iff.mp hjlt, by omega⟩
          rw [signedCode_def, signedCode_def, h0]
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        · have hpos_i := hpos.trans_le (σ.val.rowLen_anti i.castSucc.val i.succ.val (Nat.le_succ _))
          rw [signedCode_of_pos σ hpos, signedCode_of_pos σ hpos_i]
          exact Int.ofNat_lt.mpr
            (σ.isStrictPartition i.castSucc.val i.succ.val (Nat.lt_succ_self i.val) hpos_i)
    exact fun _ _ hab ↦ neg_lt_neg_iff.mp (hneg hab)

/-- Every entry of `σ.signedCode` satisfies `(σ.signedCode i).natAbs ∈ Finset.Icc 1 n`. -/
theorem natAbs_signedCode_mem_Icc (σ : StrictBoxDiagram n) (i : Fin n) :
    (σ.signedCode i).natAbs ∈ Finset.Icc 1 n := by
  rw [Finset.mem_Icc]; rcases Nat.eq_zero_or_pos (σ.val.rowLen i.val) with h0 | hpos
  · have := shiftedCoverCount_le_of_eq_zero σ h0; have := i.isLt; rw [signedCode_def, h0]; omega
  · have := σ.rowLen_le i.val; rw [signedCode_of_pos σ hpos]; omega

/-- Bounds `-n ≤ σ.signedCode i ≤ n` for every `i : Fin n`. -/
theorem signedCode_bounds (σ : StrictBoxDiagram n) (i : Fin n) :
    -(n : ℤ) ≤ σ.signedCode i ∧ σ.signedCode i ≤ (n : ℤ) := by
  have := Finset.mem_Icc.mp (σ.natAbs_signedCode_mem_Icc i); omega

/-- `i ↦ (σ.signedCode i).natAbs` is injective on `Fin n`. -/
theorem injective_natAbs_signedCode (σ : StrictBoxDiagram n) :
    Function.Injective (fun i : Fin n ↦ (σ.signedCode i).natAbs) := by
  have hno_opp : ∀ j i : Fin n, 0 < σ.val.rowLen j.val → σ.val.rowLen i.val = 0 →
      σ.signedCode j + σ.signedCode i ≠ 0 := fun j i hj hi heq ↦ by
    rw [signedCode_of_pos σ hj, signedCode_def, hi] at heq
    by_cases hcov : i.val < j.val + σ.val.rowLen j.val
    · have hij : j.val < i.val := by
        by_contra hge; have := σ.val.rowLen_anti i.val j.val (not_lt.mp hge); omega
      have hcard : j.val + 1 ≤ σ.shiftedCoverCount i := by
        rw [← Fin.card_Iic j, shiftedCoverCount_def]; refine Finset.card_le_card fun r hr ↦ ?_
        rw [Finset.mem_Iic, Fin.le_def] at hr
        have := σ.isStrictPartition.add_rowLen_le_of_le hr hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      omega
    · have hcard : σ.shiftedCoverCount i ≤ j.val := by
        rw [shiftedCoverCount_def]
        refine (Finset.card_le_card fun r hr ↦ ?_).trans_eq (Fin.card_Iio j)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def] at hr ⊢
        by_contra hge; rcases Nat.eq_zero_or_pos (σ.val.rowLen r.val) with hr0 | hrpos; · omega
        have := σ.isStrictPartition.add_rowLen_le_of_le (not_lt.mp hge) hrpos; omega
      omega
  intro i₁ i₂ habs; rcases Int.natAbs_eq_natAbs_iff.mp habs with heq | hneg
  · exact σ.strictAnti_signedCode.injective heq
  · rcases Nat.eq_zero_or_pos (σ.val.rowLen i₁.val) with h₁ | h₁ <;>
      rcases Nat.eq_zero_or_pos (σ.val.rowLen i₂.val) with h₂ | h₂
    · have := signedCode_neg_of_eq_zero σ h₁; have := signedCode_neg_of_eq_zero σ h₂; omega
    · exact absurd (by omega) (hno_opp i₂ i₁ h₂ h₁)
    · exact absurd (by omega) (hno_opp i₁ i₂ h₁ h₂)
    · have := (σ.signedCode_pos_iff i₁).mpr h₁; have := (σ.signedCode_pos_iff i₂).mpr h₂; omega

/-- The absolute values `{|σ̄(i)| : i ∈ Fin n}` form a permutation of `Finset.Icc 1 n`. -/
@[simp] theorem image_natAbs_signedCode (σ : StrictBoxDiagram n) :
    Finset.univ.image (fun i : Fin n ↦ (σ.signedCode i).natAbs) = Finset.Icc 1 n := by
  refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
  · rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩; exact σ.natAbs_signedCode_mem_Icc i
  · rw [Finset.card_image_of_injective _ σ.injective_natAbs_signedCode, Finset.card_fin,
      Nat.card_Icc]; omega

private theorem injective_of_image_eq_Icc {f : Fin n → ℕ}
    (hf : Finset.univ.image f = Finset.Icc 1 n) : Function.Injective f := by
  have hinj := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := f)
    (by rw [hf, Nat.card_Icc, Finset.card_fin]; omega)
  exact fun _ _ h ↦ hinj (Finset.mem_coe.mpr (Finset.mem_univ _))
    (Finset.mem_coe.mpr (Finset.mem_univ _)) h

/-- Uniqueness characterization of `signedCode`: if `c : Fin n → ℤ` is strictly decreasing, agrees
with `σ.1.rowLen` on positive rows, is negative on empty rows, and has absolute-value image
`Finset.Icc 1 n`, then `c = σ.signedCode`. -/
theorem eq_signedCode_of_strictAnti (σ : StrictBoxDiagram n) {c : Fin n → ℤ}
    (hc_anti : StrictAnti c)
    (hc_pos : ∀ i : Fin n, 0 < σ.val.rowLen i.val → c i = σ.val.rowLen i.val)
    (hc_neg : ∀ i : Fin n, σ.val.rowLen i.val = 0 → c i < 0)
    (hc_abs : Finset.univ.image (fun i : Fin n ↦ (c i).natAbs) = Finset.Icc 1 n) :
    c = σ.signedCode := by
  have hc_abs_inj := injective_of_image_eq_Icc hc_abs
  have himg_eq : Finset.univ.image c = Finset.univ.image σ.signedCode := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩
      rcases Nat.eq_zero_or_pos (σ.val.rowLen i.val) with hi0 | hipos
      · have hci_neg := hc_neg i hi0
        have hmem_abs : (c i).natAbs ∈
            Finset.univ.image (fun j : Fin n ↦ (σ.signedCode j).natAbs) := by
          rw [σ.image_natAbs_signedCode, ← hc_abs]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rcases Finset.mem_image.mp hmem_abs with ⟨j, -, hj⟩
        rcases Nat.eq_zero_or_pos (σ.val.rowLen j.val) with hj0 | hjpos
        · have := σ.signedCode_neg_of_eq_zero hj0
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by omega⟩
        · have := hc_pos j hjpos; have := σ.signedCode_of_pos hjpos
          have hij : j = i := hc_abs_inj (by change (c j).natAbs = (c i).natAbs; omega)
          subst hij; omega
      · rw [hc_pos i hipos, ← σ.signedCode_of_pos hipos]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rw [Finset.card_image_of_injective _ hc_anti.injective,
        Finset.card_image_of_injective _ σ.strictAnti_signedCode.injective]
  let A := Finset.univ.image σ.signedCode
  have hA : A.card = n := by
    rw [Finset.card_image_of_injective _ σ.strictAnti_signedCode.injective, Finset.card_fin]
  let ec : Fin n ↪o ℤ := OrderEmbedding.ofStrictMono (fun i ↦ c i.rev)
    (hc_anti.comp Fin.rev_strictAnti)
  let eσ : Fin n ↪o ℤ := OrderEmbedding.ofStrictMono (fun i ↦ σ.signedCode i.rev)
    (σ.strictAnti_signedCode.comp Fin.rev_strictAnti)
  have hec : A.orderEmbOfFin hA = ec := (Finset.orderEmbOfFin_unique' hA fun i ↦ by
    change c i.rev ∈ Finset.univ.image σ.signedCode
    rw [← himg_eq]; exact Finset.mem_image_of_mem c (Finset.mem_univ _)).symm
  have heσ : A.orderEmbOfFin hA = eσ :=
    (Finset.orderEmbOfFin_unique' hA fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)).symm
  funext i; simpa only [ec, eσ, OrderEmbedding.coe_ofStrictMono, Fin.rev_rev] using
    congrFun (congrArg DFunLike.coe (hec.symm.trans heσ)) i.rev

/-- Sharpness witness for `eq_signedCode_of_strictAnti`: empty-row negativity cannot be omitted. -/
theorem exists_strictAnti_image_natAbs_ne_signedCode :
    ∃ c : Fin 1 → ℤ, StrictAnti c ∧
      (∀ i : Fin 1, 0 < (bot 1).val.rowLen i.val → c i = (bot 1).val.rowLen i.val) ∧
      Finset.univ.image (fun i : Fin 1 ↦ (c i).natAbs) = Finset.Icc 1 1 ∧
      c ≠ (bot 1).signedCode := by
  refine ⟨![1], Subsingleton.strictAnti _, fun i hi ↦ by simp [bot] at hi, by decide, fun h ↦ ?_⟩
  have h0 := congrFun h 0; have := signedCode_neg_of_eq_zero (bot 1) (i := 0) (by simp)
  simp only [Matrix.cons_val_zero] at h0; omega

private def ofSignedCode
    (c : {c : Fin n → ℤ //
      StrictAnti c ∧ Finset.univ.image (fun i : Fin n ↦ (c i).natAbs) = Finset.Icc 1 n}) :
    StrictBoxDiagram n :=
  ofPartFun (fun i ↦ if 0 < c.val i then (c.val i).natAbs else 0)
    (show Antitone (fun i ↦ if 0 < c.val i then (c.val i).natAbs else 0) from fun i j hij ↦ by
      dsimp only; by_cases hj : 0 < c.val j
      · have hle := c.property.1.antitone hij; rw [ite_eq_left
          (hj.trans_le hle), ite_eq_left hj]; omega
      · rw [ite_eq_right hj]; exact Nat.zero_le _)
    (fun i j hij hi ↦ by
      have hci : 0 < c.val i := by by_contra hnc; rw [ite_eq_right hnc] at hi; exact lt_irrefl 0 hi
      have := c.property.1 hij; rw [ite_eq_left hci] at hi ⊢; split_ifs <;> omega)
    (fun i ↦ by
      split_ifs with hci
      · have hmem := Finset.mem_image_of_mem (fun j : Fin n ↦ (c.val j).natAbs) (Finset.mem_univ i)
        rw [c.property.2] at hmem; exact (Finset.mem_Icc.mp hmem).2
      · exact Nat.zero_le n)

/-- Canonical bijection between `StrictBoxDiagram n` and strictly decreasing signed sequences
`c : Fin n → ℤ` whose absolute values form `Finset.Icc 1 n`. -/
def equivSignedCode (n : ℕ) :
    StrictBoxDiagram n ≃
      {c : Fin n → ℤ //
        StrictAnti c ∧ Finset.univ.image (fun i : Fin n ↦ (c i).natAbs) = Finset.Icc 1 n} where
  toFun σ := ⟨σ.signedCode, σ.strictAnti_signedCode, σ.image_natAbs_signedCode⟩
  invFun := ofSignedCode
  left_inv σ := part_injective <| funext fun i ↦ by
    change (ofSignedCode _).val.rowLen i.val = σ.val.rowLen i.val
    rw [ofSignedCode, rowLen_ofPartFun]; dsimp only
    rcases Nat.eq_zero_or_pos (σ.val.rowLen i.val) with h0 | hpos
    · rw [ite_eq_right (not_lt.mpr (σ.signedCode_neg_of_eq_zero h0).le), h0]
    · rw [ite_eq_left ((σ.signedCode_pos_iff i).mpr hpos), σ.signedCode_of_pos hpos,
        Int.natAbs_natCast]
  right_inv c := Subtype.ext <|
    (eq_signedCode_of_strictAnti (ofSignedCode c) c.property.1
      (fun i hi ↦ by
        rw [ofSignedCode, rowLen_ofPartFun] at hi ⊢
        have hci : 0 < c.val i := by
            by_contra hnc; rw [ite_eq_right hnc] at hi; exact lt_irrefl 0 hi
        rw [ite_eq_left hci]; omega)
      (fun i hi ↦ by
        rw [ofSignedCode, rowLen_ofPartFun] at hi
        have hmem := Finset.mem_image_of_mem (fun j : Fin n ↦ (c.val j).natAbs) (Finset.mem_univ i)
        rw [c.property.2] at hmem; have := (Finset.mem_Icc.mp hmem).1
        split_ifs at hi with hci <;> omega) c.property.2).symm

@[simp, grind =] theorem coe_equivSignedCode_apply (σ : StrictBoxDiagram n) :
    (equivSignedCode n σ).val = σ.signedCode := (rfl)

@[simp, grind =] theorem rowLen_equivSignedCode_symm_apply
    (c : {c : Fin n → ℤ //
      StrictAnti c ∧ Finset.univ.image (fun i : Fin n ↦ (c i).natAbs) = Finset.Icc 1 n})
    (i : Fin n) :
    ((equivSignedCode n).symm c).val.rowLen i.val =
        if 0 < c.val i then (c.val i).natAbs else 0 := by
  change (ofSignedCode c).val.rowLen i.val = _; rw [ofSignedCode, rowLen_ofPartFun]

/-! ### Doubled partitions `doubled : StrictBoxDiagram n → BoxDiagram n (n + 1)` -/

/-- The doubled row-length sequence `i ↦ σ_i + σ.shiftedCoverCount i` is antitone on `Fin n`. -/
theorem antitone_rowLen_add_shiftedCoverCount (σ : StrictBoxDiagram n) :
    Antitone (fun i : Fin n ↦ σ.val.rowLen i.val + σ.shiftedCoverCount i) := by
  cases n with
  | zero => exact Subsingleton.antitone _
  | succ m =>
    exact Fin.antitone_iff_succ_le.mpr fun i ↦ by
      have := σ.strictAnti_signedCode i.castSucc_lt_succ
      have h₁ := σ.signedCode_def i.castSucc; have h₂ := σ.signedCode_def i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂ ⊢; omega

/-- The doubled Young diagram `σ̃ : BoxDiagram n (n + 1)` attached to `σ : StrictBoxDiagram n`,
with row lengths `σ̃_i = σ_i + #{j : Fin n | j ≤ i ∧ i < j + σ_j} = σ̄(i) + (i + 1)`. -/
def doubled (σ : StrictBoxDiagram n) : BoxDiagram n (n + 1) :=
  ⟨ofRowLensFin (fun i : Fin n ↦ σ.val.rowLen i.val + σ.shiftedCoverCount i)
      σ.antitone_rowLen_add_shiftedCoverCount,
    fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le 1)
      · rw [rowLen_ofRowLensFin _ _ ⟨0, hn⟩]
        have hdef := σ.signedCode_def ⟨0, hn⟩; have := (σ.signedCode_bounds ⟨0, hn⟩).2
        simp only at hdef ⊢; omega⟩⟩

theorem doubled_def (σ : StrictBoxDiagram n) :
    σ.doubled.val = ofRowLensFin (fun i : Fin n ↦ σ.val.rowLen i.val + σ.shiftedCoverCount i)
      σ.antitone_rowLen_add_shiftedCoverCount := (rfl)

@[simp, grind =] theorem rowLen_doubled_of_lt (σ : StrictBoxDiagram n) {i : ℕ} (hi : i < n) :
    σ.doubled.val.rowLen i = σ.val.rowLen i + σ.shiftedCoverCount ⟨i, hi⟩ :=
  rowLen_ofRowLensFin _ σ.antitone_rowLen_add_shiftedCoverCount ⟨i, hi⟩

@[simp, grind =] theorem rowLen_doubled_of_le (σ : StrictBoxDiagram n) {i : ℕ} (hi : n ≤ i) :
    σ.doubled.val.rowLen i = 0 :=
  rowLen_ofRowLensFin_eq_zero_of_le _ σ.antitone_rowLen_add_shiftedCoverCount hi

/-- Integer relation `(σ.doubled.1.rowLen i : ℤ) = σ.signedCode i + (i + 1)` for `i : Fin n`. -/
theorem intCast_rowLen_doubled (σ : StrictBoxDiagram n) (i : Fin n) :
    (σ.doubled.val.rowLen i.val : ℤ) = σ.signedCode i + (i.val + 1 : ℤ) := by
  rw [rowLen_doubled_of_lt σ i.isLt]; simp only [Fin.eta]; have := σ.signedCode_def i; omega

@[simp] theorem doubled_bot (n : ℕ) : (bot n).doubled = ⟨⊥, fitsInBox_bot n (n + 1)⟩ := by
  refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_)); by_cases hi : i < n
  · rw [rowLen_doubled_of_lt _ hi, coe_bot, rowLen_bot, zero_add, shiftedCoverCount_def]; simp [bot]
  · rw [rowLen_doubled_of_le _ (not_lt.mp hi), rowLen_bot]

/-- Fubini sum identity `∑ i : Fin n, σ.shiftedCoverCount i = σ.1.card`. -/
theorem sum_shiftedCoverCount (σ : StrictBoxDiagram n) :
    ∑ i : Fin n, σ.shiftedCoverCount i = σ.val.card := by
  simp only [shiftedCoverCount_def, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      (∑ x : Fin n, if j.val ≤ x.val ∧ x.val < j.val + σ.val.rowLen j.val then 1 else 0) =
        σ.val.rowLen j.val := fun j ↦ by
    rw [← Finset.card_filter]; have hbound := σ.add_rowLen_le j
    have hcard : (Finset.univ.filter fun x : Fin n ↦
        j.val ≤ x.val ∧ x.val < j.val + σ.val.rowLen j.val).card =
        (Finset.Ico j.val (j.val + σ.val.rowLen j.val)).card :=
      Finset.card_bij (fun x _ ↦ x.val) (fun _ hx ↦ by simp_all [Finset.mem_Ico])
        (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, hk.2.trans_le hbound⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, hk.2⟩,
            rfl⟩
    rw [hcard, Nat.card_Ico]; omega
  simp_rw [hinner]; exact σ.sum_part_eq_card

/-- Doubling a strict diagram in `StrictBoxDiagram n` doubles its cell weight: `|σ̃| = 2 * |σ|`. -/
@[simp] theorem card_doubled (σ : StrictBoxDiagram n) : σ.doubled.val.card = 2 * σ.val.card := by
  rw [doubled_def, card_ofRowLensFin, Finset.sum_add_distrib, σ.sum_shiftedCoverCount]
  have hsum := σ.sum_part_eq_card; dsimp only [part] at hsum; omega

/-- Containment of doubled diagrams is equivalent to containment in `StrictBoxDiagram n`. -/
@[simp] theorem doubled_le_doubled_iff {σ₁ σ₂ : StrictBoxDiagram n} :
    σ₁.doubled ≤ σ₂.doubled ↔ σ₁ ≤ σ₂ := by
  refine ⟨fun h ↦ le_iff_forall_part_le.mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos (σ₁.val.rowLen i.val) with h0 | hpos
    · rw [part_apply, h0]; exact Nat.zero_le _
    · have hrow : (σ₁.doubled.val.rowLen i.val : ℤ) ≤ (σ₂.doubled.val.rowLen i.val : ℤ) :=
        Int.ofNat_le.mpr (rowLen_le_of_le h i.val)
      rw [intCast_rowLen_doubled, intCast_rowLen_doubled] at hrow
      have hcode : σ₁.signedCode i ≤ σ₂.signedCode i := by omega
      rw [σ₁.signedCode_of_pos hpos] at hcode
      have hpos₂ : 0 < σ₂.val.rowLen i.val := (σ₂.signedCode_pos_iff i).mp (by omega)
      rw [σ₂.signedCode_of_pos hpos₂] at hcode; exact Int.ofNat_le.mp hcode
  · change σ₁.doubled.val ≤ σ₂.doubled.val
    refine le_of_forall_rowLen_le fun i ↦ if hi : i < n then ?_ else by
      rw [rowLen_doubled_of_le _ (not_lt.mp hi), rowLen_doubled_of_le _ (not_lt.mp hi)]
    rw [rowLen_doubled_of_lt _ hi, rowLen_doubled_of_lt _ hi]
    refine Nat.add_le_add (rowLen_le_of_le h i) (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := rowLen_le_of_le h j.val; exact ⟨hj.1, by omega⟩

/-- Order embedding `σ ↦ σ.doubled` from `StrictBoxDiagram n` into `BoxDiagram n (n + 1)`. -/
def doubledOrderEmbedding (n : ℕ) : StrictBoxDiagram n ↪o BoxDiagram n (n + 1) :=
  OrderEmbedding.ofMapLEIff doubled fun _ _ ↦ doubled_le_doubled_iff

@[simp, grind =] theorem doubledOrderEmbedding_apply (σ : StrictBoxDiagram n) :
    doubledOrderEmbedding n σ = σ.doubled := (rfl)

/-- `StrictBoxDiagram.doubled` is injective. -/
theorem doubled_injective : Function.Injective (doubled (n := n)) :=
  (doubledOrderEmbedding n).injective

/-- `StrictBoxDiagram.doubled` is strictly monotone. -/
theorem doubled_strictMono : StrictMono (doubled (n := n)) := (doubledOrderEmbedding n).strictMono

/-! ### Orthogonal Schubert flag-index identities -/

/-- The `i`-th 0-based jump pivot of `σ.doubled` satisfies `(p_{σ̃}(i) : ℤ) = n - σ̄(i)`. -/
theorem intCast_pivotEmb_doubled (σ : StrictBoxDiagram n) (i : Fin n) :
    ((σ.doubled.pivotEmb i : ℕ) : ℤ) = (n : ℤ) - σ.signedCode i := by
  rw [BoxDiagram.coe_pivotEmb_apply]
  have := σ.doubled.rowLen_le i.val; have := σ.intCast_rowLen_doubled i; omega

/-- Guarded identity `((n + 1 - σ̃_i + i : ℕ) : ℤ) = n - σ̄(i)` for `i : Fin n`. -/
theorem intCast_sub_rowLen_doubled_add (σ : StrictBoxDiagram n) (i : Fin n) :
    ((n + 1 - σ.doubled.val.rowLen i.val + i.val : ℕ) : ℤ) = (n : ℤ) - σ.signedCode i := by
  have := σ.doubled.rowLen_le i.val; have := σ.intCast_rowLen_doubled i; omega

/-- The 1-based orthogonal Schubert flag index `1 + n - σ̄(i) ∈ {1, …, 2n + 1}` of `σ` at `i`. -/
def schubertFlagIndex (σ : StrictBoxDiagram n) (i : Fin n) : ℕ := (σ.doubled.pivotEmb i : ℕ) + 1

@[simp, grind =] theorem intCast_schubertFlagIndex (σ : StrictBoxDiagram n) (i : Fin n) :
    (σ.schubertFlagIndex i : ℤ) = 1 + (n : ℤ) - σ.signedCode i := by
  rw [schubertFlagIndex, Nat.cast_add, Nat.cast_one, σ.intCast_pivotEmb_doubled]; omega

/-- Bounds `1 ≤ σ.schubertFlagIndex i ≤ 2 * n + 1` for all `i : Fin n`. -/
theorem schubertFlagIndex_bounds (σ : StrictBoxDiagram n) (i : Fin n) :
    1 ≤ σ.schubertFlagIndex i ∧ σ.schubertFlagIndex i ≤ 2 * n + 1 := by
  have := σ.signedCode_bounds i; have := σ.intCast_schubertFlagIndex i; omega

/-- Flag-index compatibility `σ.schubertFlagIndex i = (2 * n + 1) - n - σ̃_i + (i + 1)` in `ℕ`. -/
theorem schubertFlagIndex_eq_sub_add (σ : StrictBoxDiagram n) (i : Fin n) :
    σ.schubertFlagIndex i = (2 * n + 1) - n - σ.doubled.val.rowLen i.val + (i.val + 1) := by
  have := σ.doubled.rowLen_le i.val; rw [schubertFlagIndex, BoxDiagram.coe_pivotEmb_apply]; omega

/-- `σ.schubertFlagIndex : Fin n → ℕ` is strictly increasing. -/
theorem strictMono_schubertFlagIndex (σ : StrictBoxDiagram n) : StrictMono σ.schubertFlagIndex :=
  fun _ _ hij ↦ Nat.add_lt_add_right (σ.doubled.pivotEmb.strictMono hij) 1

end Basic
end StrictBoxDiagram

/-! ### Orthogonal jump-pivot sets and range characterization of `doubled` -/

/-- A subset `S ⊆ Fin (2 * n + 1)` is an orthogonal jump-pivot set if `n ∉ S` and for every
`k ≠ n`, `k ∈ S ↔ k.rev ∉ S` (i.e. `2 * n - k ∉ S`). -/
def IsOrthogonalPivotSet {n : ℕ} (S : Finset (Fin (2 * n + 1))) : Prop :=
  (⟨n, by omega⟩ : Fin (2 * n + 1)) ∉ S ∧ ∀ k : Fin (2 * n + 1), k.val ≠ n → (k ∈ S ↔ k.rev ∉ S)

@[simp, grind =] theorem isOrthogonalPivotSet_iff {n : ℕ} {S : Finset (Fin (2 * n + 1))} :
    IsOrthogonalPivotSet S ↔ (⟨n, by omega⟩ : Fin (2 * n + 1)) ∉ S ∧
      ∀ k : Fin (2 * n + 1), k.val ≠ n → (k ∈ S ↔ k.rev ∉ S) := Iff.rfl

/-- Constructive decidability of `YoungDiagram.IsOrthogonalPivotSet`. -/
instance instDecidableIsOrthogonalPivotSet {n : ℕ} (S : Finset (Fin (2 * n + 1))) :
    Decidable (IsOrthogonalPivotSet S) := decidable_of_iff _ isOrthogonalPivotSet_iff.symm

/-- Non-vacuity positive and negative witnesses for `IsOrthogonalPivotSet` on `Fin 3`. -/
theorem exists_and_not_isOrthogonalPivotSet_one :
    Nontrivial (Fin (2 * 1 + 1)) ∧ (∃ S : Finset (Fin (2 * 1 + 1)), IsOrthogonalPivotSet S) ∧
      (∃ T : Finset (Fin (2 * 1 + 1)), ¬ IsOrthogonalPivotSet T) :=
  ⟨inferInstance, ⟨{0}, by decide⟩, ⟨{1}, by decide⟩⟩

private theorem card_filter_ne_mid_of_rev_iff {n : ℕ} {S : Finset (Fin (2 * n + 1))}
    (hrev : ∀ k : Fin (2 * n + 1), k.val ≠ n → (k ∈ S ↔ k.rev ∉ S)) :
    (S.filter fun k ↦ k.val ≠ n).card = n := by
  let mid : Fin (2 * n + 1) := ⟨n, by omega⟩
  let U := (Finset.univ : Finset (Fin (2 * n + 1))).erase mid
  let T := S.filter fun k ↦ k.val ≠ n
  have hTU : T ⊆ U := fun k hk ↦ Finset.mem_erase.mpr
    ⟨fun hkm ↦ (Finset.mem_filter.mp hk).2 (congrArg Fin.val hkm), Finset.mem_univ k⟩
  have hsdiff : U \ T = T.map ⟨Fin.rev, Fin.rev_injective⟩ := by
    ext k; simp only [U, T, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hkne, hnot⟩ ↦ ?_, fun ⟨j, ⟨hjS, hjne⟩, hjk⟩ ↦ ?_⟩
    · have hk_ne : k.val ≠ n := fun h ↦ hkne (Fin.ext h)
      refine ⟨k.rev, ⟨?_, by rw [Fin.val_rev]; have := k.isLt; omega⟩, k.rev_rev⟩
      by_contra hrevS; exact hnot ⟨(hrev k hk_ne).mpr hrevS, hk_ne⟩
    · subst hjk; have hrev_ne : j.rev.val ≠ n := by rw [Fin.val_rev]; have := j.isLt; omega
      exact ⟨fun h ↦ hrev_ne (congrArg Fin.val h), fun ⟨hrevS, _⟩ ↦ ((hrev j hjne).mp hjS) hrevS⟩
  have hsum := Finset.card_sdiff_add_card_eq_card hTU
  rw [hsdiff, Finset.card_map] at hsum; dsimp only [U, T] at hsum
  rw [Finset.card_erase_of_mem (Finset.mem_univ mid), Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Every orthogonal jump-pivot set `S ⊆ Fin (2 * n + 1)` has cardinality `n`. -/
theorem IsOrthogonalPivotSet.card_eq {n : ℕ} {S : Finset (Fin (2 * n + 1))}
    (hS : IsOrthogonalPivotSet S) : S.card = n := by
  have hfilt : S.filter (fun k ↦ k.val ≠ n) = S :=
    Finset.filter_true_of_mem fun k hk hkn ↦ hS.1 ((Fin.ext hkn : k = ⟨n, by omega⟩) ▸ hk)
  rw [← hfilt, card_filter_ne_mid_of_rev_iff hS.2]

private def signedCodeOfOrthogonalPivotSet {n : ℕ}
    (S : {S : Finset (Fin (2 * n + 1)) // IsOrthogonalPivotSet S}) :
    {c : Fin n → ℤ //
      StrictAnti c ∧ Finset.univ.image (fun i : Fin n ↦ (c i).natAbs) = Finset.Icc 1 n} :=
  let p : Fin n ↪o Fin (2 * n + 1) := S.val.orderEmbOfFin S.property.card_eq
  let c : Fin n → ℤ := fun i ↦ (n : ℤ) - (p i : ℕ)
  have hc_anti : StrictAnti c := fun _ _ hij ↦ by
    have : (p _ : ℕ) < (p _ : ℕ) := p.strictMono hij; dsimp only [c]; omega
  have hc_ne_mid : ∀ i : Fin n, (p i : ℕ) ≠ n := fun i heq ↦
    S.property.1 ((Fin.ext heq : p i =
        ⟨n, by omega⟩) ▸ Finset.orderEmbOfFin_mem S.val S.property.card_eq i)
  have hc_inj : Function.Injective (fun i : Fin n ↦ (c i).natAbs) := fun i j habs ↦ by
    rcases Int.natAbs_eq_natAbs_iff.mp habs with heq | hneg; · exact hc_anti.injective heq
    exfalso
    have hiS := Finset.orderEmbOfFin_mem S.val S.property.card_eq i
    have hjS := Finset.orderEmbOfFin_mem S.val S.property.card_eq j
    have hrev : (p i).rev = p j := Fin.ext (by
      rw [Fin.val_rev]; dsimp only [c] at hneg; have := (p i).isLt; omega)
    exact ((S.property.2 (p i) (hc_ne_mid i)).mp hiS) (hrev ▸ hjS)
  ⟨c, hc_anti, Finset.eq_of_subset_of_card_le (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
      rw [Finset.mem_Icc]; have := (p i).isLt; have := hc_ne_mid i; dsimp only [c]; omega)
    (by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin, Nat.card_Icc]; omega)⟩

namespace BoxDiagram
section OddPivot
variable {n : ℕ}

/-- The jump-pivot finset of `lam : BoxDiagram n (n + 1)` in `Fin (2 * n + 1)`. -/
def oddPivotFinset (lam : BoxDiagram n (n + 1)) : Finset (Fin (2 * n + 1)) :=
  lam.pivotFinset.map (finCongr (by omega)).toEmbedding

theorem oddPivotFinset_def (lam : BoxDiagram n (n + 1)) :
    lam.oddPivotFinset = lam.pivotFinset.map (finCongr (by omega)).toEmbedding := (rfl)

@[simp] theorem card_oddPivotFinset (lam : BoxDiagram n (n + 1)) : lam.oddPivotFinset.card = n := by
  rw [oddPivotFinset_def, Finset.card_map, lam.card_pivotFinset]

@[simp, grind =] theorem mem_oddPivotFinset_iff {lam : BoxDiagram n (n + 1)} {k : Fin (2 * n + 1)} :
    k ∈ lam.oddPivotFinset ↔ ∃ i : Fin n, (lam.pivotEmb i : ℕ) = k.val := by
  simp only [oddPivotFinset_def, Finset.mem_map, mem_pivotFinset_iff, Equiv.coe_toEmbedding,
    finCongr_apply]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, by simpa using congrArg Fin.val h⟩,
    fun ⟨i, hi⟩ ↦ ⟨lam.pivotEmb i, ⟨i, rfl⟩, Fin.ext hi⟩⟩

/-- `oddPivotFinset` is injective on `BoxDiagram n (n + 1)`. -/
theorem oddPivotFinset_injective : Function.Injective (oddPivotFinset (n := n)) := fun _ _ h ↦
  pivotFinset_injective (Finset.map_injective (finCongr (by omega)).toEmbedding h)

private theorem isOrthogonalPivotSet_oddPivotFinset_iff_pivotFinset (lam : BoxDiagram n (n + 1)) :
    IsOrthogonalPivotSet lam.oddPivotFinset ↔
      (⟨n, by omega⟩ : Fin (n + (n + 1))) ∉ lam.pivotFinset ∧
        ∀ k : Fin (n + (n + 1)), k.val ≠ n → (k ∈ lam.pivotFinset ↔ k.rev ∉ lam.pivotFinset) := by
  let e : Fin (n + (n + 1)) ≃ Fin (2 * n + 1) := finCongr (by omega)
  have hmem : ∀ x, e x ∈ lam.oddPivotFinset ↔ x ∈ lam.pivotFinset :=
    fun _ ↦ by rw [oddPivotFinset_def]; exact Finset.mem_map_equiv
  have hrev : ∀ x, (e x).rev = e x.rev := fun x ↦ Fin.ext (by simp [e, Fin.val_rev]; omega)
  rw [isOrthogonalPivotSet_iff]
  refine and_congr (not_congr (hmem ⟨n, by omega⟩)) ⟨fun h k hkne ↦ ?_, fun h k hkne ↦ ?_⟩
  · rw [← hmem k, ← hmem k.rev, ← hrev k]; exact h (e k) hkne
  · obtain ⟨x, rfl⟩ := e.surjective k; rw [hrev x, hmem x, hmem x.rev]; exact h x hkne

/-- If `k ∈ lam.pivotFinset ↔ k.rev ∉ lam.pivotFinset` holds for all `k ≠ n`, then the middle
index `n` automatically lies outside `lam.pivotFinset`. -/
theorem notMem_pivotFinset_mid_of_rev_iff (lam : BoxDiagram n (n + 1))
    (hrev : ∀ k : Fin (n + (n + 1)), k.val ≠ n →
      (k ∈ lam.pivotFinset ↔ k.rev ∉ lam.pivotFinset)) :
    (⟨n, by omega⟩ : Fin (n + (n + 1))) ∉ lam.pivotFinset := by
  let e : Fin (n + (n + 1)) ≃ Fin (2 * n + 1) := finCongr (by omega)
  have hrev_odd : ∀ k : Fin (2 * n + 1), k.val ≠ n →
      (k ∈ lam.oddPivotFinset ↔ k.rev ∉ lam.oddPivotFinset) := fun k hkne ↦ by
    obtain ⟨x, rfl⟩ := e.surjective k
    have hrev_x : (e x).rev = e x.rev := Fin.ext (by simp [e, Fin.val_rev]; omega)
    rw [hrev_x, oddPivotFinset_def, Finset.mem_map_equiv, Finset.mem_map_equiv]; exact hrev x hkne
  have hcard_ne := card_filter_ne_mid_of_rev_iff hrev_odd
  have hcard_all := lam.card_oddPivotFinset; intro hmid
  have hmid_odd : e ⟨n, by omega⟩ ∈ lam.oddPivotFinset := by
    rw [oddPivotFinset_def]; exact Finset.mem_map_equiv.mpr hmid
  have hlt : (lam.oddPivotFinset.filter fun k ↦ k.val ≠ n).card < lam.oddPivotFinset.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨e ⟨n, by omega⟩, hmid_odd, by simp [e]⟩)
  omega

/-- For every `σ : StrictBoxDiagram n`, `σ.doubled.oddPivotFinset` is an orthogonal pivot set. -/
theorem isOrthogonalPivotSet_oddPivotFinset_doubled (σ : StrictBoxDiagram n) :
    IsOrthogonalPivotSet σ.doubled.oddPivotFinset := by
  rw [isOrthogonalPivotSet_iff]; refine ⟨?_, fun k hkne ↦ ?_⟩
  · rw [mem_oddPivotFinset_iff]; rintro ⟨i, hi⟩; have := σ.intCast_pivotEmb_doubled i
    have : ((σ.doubled.pivotEmb i : ℕ) : ℤ) = (n : ℤ) := Nat.cast_inj.mpr hi
    exact σ.signedCode_ne_zero i (by omega)
  · simp only [mem_oddPivotFinset_iff, Fin.val_rev]
    refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · have := σ.intCast_pivotEmb_doubled i; have := σ.intCast_pivotEmb_doubled j
      have : ((σ.doubled.pivotEmb i : ℕ) : ℤ) = (k.val : ℤ) := Nat.cast_inj.mpr hi
      have : ((σ.doubled.pivotEmb j : ℕ) : ℤ) = 2 * (n : ℤ) - (k.val : ℤ) := by
        have := k.isLt; omega
      have hij : i = j := σ.injective_natAbs_signedCode (by
        change (σ.signedCode i).natAbs = (σ.signedCode j).natAbs; omega)
      subst hij; exact σ.signedCode_ne_zero i (by omega)
    · have hm_mem : ((n : ℤ) - (k.val : ℤ)).natAbs ∈
          Finset.univ.image (fun i : Fin n ↦ (σ.signedCode i).natAbs) := by
        rw [σ.image_natAbs_signedCode, Finset.mem_Icc]; have := k.isLt; omega
      rcases Finset.mem_image.mp hm_mem with ⟨i, -, hi_abs⟩
      have := σ.intCast_pivotEmb_doubled i; have := k.isLt
      rcases Int.natAbs_eq_natAbs_iff.mp hi_abs.symm with heq | hneg
      · exact ⟨i, (Nat.cast_inj (R := ℤ)).mp (by omega)⟩
      · exfalso; refine hnot ⟨i, (Nat.cast_inj (R := ℤ)).mp ?_⟩
        have : ((2 * n + 1 - (k.val + 1) : ℕ) : ℤ) = 2 * (n : ℤ) - (k.val : ℤ) := by omega
        omega

end OddPivot
end BoxDiagram

namespace StrictBoxDiagram

private theorem oddPivotFinset_doubled_ofOrthogonalPivotSet {n : ℕ}
    (S : {S : Finset (Fin (2 * n + 1)) // IsOrthogonalPivotSet S}) :
    ((equivSignedCode n).symm (signedCodeOfOrthogonalPivotSet S)).doubled.oddPivotFinset =
        S.val := by
  let σ := (equivSignedCode n).symm (signedCodeOfOrthogonalPivotSet S)
  have hcode : σ.signedCode = (signedCodeOfOrthogonalPivotSet S).val :=
    congrArg Subtype.val ((equivSignedCode n).apply_symm_apply _)
  have hmem : ∀ i : Fin n,
      (σ.doubled.pivotEmb i : ℕ) =
          ((S.val.orderEmbOfFin S.property.card_eq i : Fin (2 * n + 1)) : ℕ) :=
    fun i ↦ by
      have hp := σ.intCast_pivotEmb_doubled i; rw [hcode] at hp
      dsimp only [signedCodeOfOrthogonalPivotSet] at hp; exact (Nat.cast_inj (R := ℤ)).mp (by omega)
  ext k; rw [BoxDiagram.mem_oddPivotFinset_iff]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hk ↦ ?_⟩
  · exact (Fin.ext ((hmem i).symm.trans hi) : S.val.orderEmbOfFin S.property.card_eq i = k) ▸
      Finset.orderEmbOfFin_mem S.val S.property.card_eq i
  · obtain ⟨i, rfl⟩ : k ∈ Set.range (S.val.orderEmbOfFin S.property.card_eq) := by
      rwa [Finset.range_orderEmbOfFin]
    exact ⟨i, hmem i⟩

/-- Explicit canonical bijection between `StrictBoxDiagram n` and orthogonal jump-pivot sets
`{S : Finset (Fin (2 * n + 1)) // IsOrthogonalPivotSet S}`. -/
def equivOrthogonalPivotSet (n : ℕ) :
    StrictBoxDiagram n ≃ {S : Finset (Fin (2 * n + 1)) // IsOrthogonalPivotSet S} where
  toFun σ := ⟨σ.doubled.oddPivotFinset, BoxDiagram.isOrthogonalPivotSet_oddPivotFinset_doubled σ⟩
  invFun S := (equivSignedCode n).symm (signedCodeOfOrthogonalPivotSet S)
  left_inv σ := doubled_injective <| BoxDiagram.oddPivotFinset_injective <|
    oddPivotFinset_doubled_ofOrthogonalPivotSet
      ⟨σ.doubled.oddPivotFinset, BoxDiagram.isOrthogonalPivotSet_oddPivotFinset_doubled σ⟩
  right_inv S := Subtype.ext (oddPivotFinset_doubled_ofOrthogonalPivotSet S)

@[simp, grind =] theorem coe_equivOrthogonalPivotSet_apply {n : ℕ} (σ : StrictBoxDiagram n) :
    (equivOrthogonalPivotSet n σ).val = σ.doubled.oddPivotFinset := (rfl)

@[simp] theorem oddPivotFinset_doubled_equivOrthogonalPivotSet_symm {n : ℕ}
    (S : {S : Finset (Fin (2 * n + 1)) // IsOrthogonalPivotSet S}) :
    ((equivOrthogonalPivotSet n).symm S).doubled.oddPivotFinset = S.val :=
  oddPivotFinset_doubled_ofOrthogonalPivotSet S

end StrictBoxDiagram

namespace BoxDiagram

/-- Orthogonal anti-involution characterization of doubled partitions in `Fin (2 * n + 1)`:
`lam ∈ Set.range StrictBoxDiagram.doubled` iff `IsOrthogonalPivotSet lam.oddPivotFinset`. -/
theorem mem_range_doubled_iff_oddPivotFinset {n : ℕ} {lam : BoxDiagram n (n + 1)} :
    lam ∈ Set.range (StrictBoxDiagram.doubled (n := n)) ↔
      IsOrthogonalPivotSet lam.oddPivotFinset :=
  ⟨by rintro ⟨σ, rfl⟩; exact isOrthogonalPivotSet_oddPivotFinset_doubled σ, fun hS ↦
    ⟨(StrictBoxDiagram.equivOrthogonalPivotSet n).symm ⟨lam.oddPivotFinset, hS⟩,
      oddPivotFinset_injective (StrictBoxDiagram.oddPivotFinset_doubled_equivOrthogonalPivotSet_symm
        ⟨lam.oddPivotFinset, hS⟩)⟩⟩

/-- Orthogonal anti-involution characterization of doubled partitions directly in terms of
`lam.pivotFinset : Finset (Fin (n + (n + 1)))`. -/
theorem mem_range_doubled_iff_pivotFinset {n : ℕ} {lam : BoxDiagram n (n + 1)} :
    lam ∈ Set.range (StrictBoxDiagram.doubled (n := n)) ↔
      (⟨n, by omega⟩ : Fin (n + (n + 1))) ∉ lam.pivotFinset ∧
        ∀ k : Fin (n + (n + 1)), k.val ≠ n → (k ∈ lam.pivotFinset ↔ k.rev ∉ lam.pivotFinset) :=
  mem_range_doubled_iff_oddPivotFinset.trans (isOrthogonalPivotSet_oddPivotFinset_iff_pivotFinset _)

/-- Every `lam : BoxDiagram n (n + 1)` with an orthogonal pivot set is the doubled diagram of a
unique `κ : StrictBoxDiagram n`. -/
theorem existsUnique_doubled_eq_of_isOrthogonalPivotSet {n : ℕ} {lam : BoxDiagram n (n + 1)}
    (hS : IsOrthogonalPivotSet lam.oddPivotFinset) :
    ∃! κ : StrictBoxDiagram n, κ.doubled = lam := by
  obtain ⟨κ, rfl⟩ := mem_range_doubled_iff_oddPivotFinset.mpr hS
  exact ⟨κ, rfl, fun _ h ↦ StrictBoxDiagram.doubled_injective h⟩

end BoxDiagram

end YoungDiagram
