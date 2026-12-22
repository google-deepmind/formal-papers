module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod

import Mathlib.Combinatorics.Hall.Finite
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Hall Latin-Rectangle Extension and Ryser's Completion Theorem

This module formalizes the completion theory of Latin rectangles and subrectangle Latin arrays on
finite carriers, bridging Philip Hall's marriage theorem and Kőnig's bipartite edge-coloring
theorem (`Graph.IsBipartition.nonempty_edgeColoring_fin_iff`):

1. **Subrectangle Latin arrays and symbol counts (`IsSubrectLatin`, `subrectToPartial`,
   `subrectSymbolCount`)**: row/column injectivity on `R₀ ×ˢ C₀`, subtype `IsLatinRectangle` and
   `Option`-partial-square bridges, fiber bounds, sum identity, and `N_{M, R₀, univ}(x) = #R₀`.
2. **Hall's Latin-rectangle completion (`IsSubrectLatin.exists_insert_row_univ`,
   `IsSubrectLatin.exists_latinSquare_extending_univ`,
   `IsLatinRectangle.exists_latinSquare_comp_embedding`)**: single-row Hall extension, full
   completion to `LatinSquare α`, and completion along any row embedding `ι ↪ α`.
3. **Ryser's completion theorem (`LatinSquare.card_add_card_le_subrectSymbolCount_add_card`,
   `IsSubrectLatin.exists_subrectLatin_univ_of_ryser`,
   `exists_latinSquare_extending_subrect_iff`, `exists_latinSquare_extending_subrect_iff_int`)**:
   `#R₀ + #C₀ ≤ N_M(x) + Fintype.card α` via modular set-cardinality and Kőnig edge-coloring.
4. **Concrete `Fin 3` witnesses (`ryserBadSubrectFinThree`, `ryserGoodSubrectFinThree`,
   `evansSharpPartialFinThree`)**: `2 × 2` non-completable and completable subrectangles and a
   `3`-cell uncompletable partial Latin square witnessing sharpness of the `(n - 1)` Evans bound.

## Main declarations

- `IsSubrectLatin`, `isSubrectLatin_iff_isLatinRectangle_restrict`, `subrectToPartial`,
  `isPartialLatinSquare_subrectToPartial_iff`, `partialExtends_subrectToPartial_iff`: subrectangle
  Latin arrays and their equivalences with `IsLatinRectangle` and `IsPartialLatinSquare`.
- `subrectSymbolCount`, `IsSubrectLatin.subrectSymbolCount_le_card_rows`,
  `IsSubrectLatin.subrectSymbolCount_le_card_cols`, `sum_subrectSymbolCount_eq_card_mul`,
  `IsSubrectLatin.subrectSymbolCount_univ_eq`: symbol occurrence counts and fiber identities.
- `IsSubrectLatin.exists_insert_row_univ`, `IsSubrectLatin.exists_latinSquare_extending_univ`,
  `IsLatinRectangle.exists_latinSquare_comp_embedding`: Hall's single-row and full Latin-rectangle
  completion theorems.
- `LatinSquare.card_add_card_le_subrectSymbolCount_add_card`,
  `IsSubrectLatin.exists_subrectLatin_univ_of_ryser`,
  `exists_latinSquare_extending_subrect_iff`, `exists_latinSquare_extending_subrect_iff_int`:
  Ryser's necessary and sufficient completion criterion in `ℕ` and `ℤ` forms.
- `ryserBadSubrectFinThree`, `ryserGoodSubrectFinThree`, `evansSharpPartialFinThree`: concrete
  `Fin 3` subrectangle and partial Latin square completion/obstruction witnesses.

## References

* Amin Bahmanian, A. J. W. Hilton, *Ryser's Theorem for Symmetric $ρ$-latin Squares*,
  arXiv:2209.06401 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Subrectangle Latin arrays and partial-table bridge -/

section SubrectLatin

/-- An array `M : α → β → γ` is a Latin subrectangle on `R₀ ×ˢ C₀` when every row in `R₀` is
injective across `C₀` and every column in `C₀` is injective across `R₀`. -/
def IsSubrectLatin {α β γ : Type*} (R₀ : Finset α) (C₀ : Finset β) (M : α → β → γ) : Prop :=
  (∀ r ∈ R₀, ∀ c₁ ∈ C₀, ∀ c₂ ∈ C₀, M r c₁ = M r c₂ → c₁ = c₂) ∧
    ∀ r₁ ∈ R₀, ∀ r₂ ∈ R₀, ∀ c ∈ C₀, M r₁ c = M r₂ c → r₁ = r₂

/-- Characterization of `IsSubrectLatin R₀ C₀ M` by row and column injectivity on `R₀ ×ˢ C₀`. -/
@[simp, grind =]
lemma isSubrectLatin_iff {α β γ : Type*} {R₀ : Finset α} {C₀ : Finset β} {M : α → β → γ} :
    IsSubrectLatin R₀ C₀ M ↔
      (∀ r ∈ R₀, ∀ c₁ ∈ C₀, ∀ c₂ ∈ C₀, M r c₁ = M r c₂ → c₁ = c₂) ∧
        ∀ r₁ ∈ R₀, ∀ r₂ ∈ R₀, ∀ c ∈ C₀, M r₁ c = M r₂ c → r₁ = r₂ :=
  Iff.rfl

/-- Row injectivity of a Latin subrectangle across columns in `C₀`. -/
theorem IsSubrectLatin.eq_of_row_eq {α β γ : Type*} {R₀ : Finset α} {C₀ : Finset β}
    {M : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M) {r : α} (hr : r ∈ R₀) {c₁ c₂ : β}
    (hc₁ : c₁ ∈ C₀) (hc₂ : c₂ ∈ C₀) (h : M r c₁ = M r c₂) : c₁ = c₂ :=
  hM.1 r hr c₁ hc₁ c₂ hc₂ h

/-- Column injectivity of a Latin subrectangle across rows in `R₀`. -/
theorem IsSubrectLatin.eq_of_col_eq {α β γ : Type*} {R₀ : Finset α} {C₀ : Finset β}
    {M : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M) {r₁ r₂ : α} (hr₁ : r₁ ∈ R₀) (hr₂ : r₂ ∈ R₀)
    {c : β} (hc : c ∈ C₀) (h : M r₁ c = M r₂ c) : r₁ = r₂ :=
  hM.2 r₁ hr₁ r₂ hr₂ c hc h

/-- Restricting a Latin subrectangle to smaller row and column sets preserves `IsSubrectLatin`. -/
theorem IsSubrectLatin.mono {α β γ : Type*} {R₀ R₁ : Finset α} {C₀ C₁ : Finset β}
    {M : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M) (hR : R₁ ⊆ R₀) (hC : C₁ ⊆ C₀) :
    IsSubrectLatin R₁ C₁ M :=
  ⟨fun r hr c₁ hc₁ c₂ hc₂ ↦ hM.1 r (hR hr) c₁ (hC hc₁) c₂ (hC hc₂),
    fun r₁ hr₁ r₂ hr₂ c hc ↦ hM.2 r₁ (hR hr₁) r₂ (hR hr₂) c (hC hc)⟩

/-- Any array that agrees with a Latin subrectangle on `R₀ ×ˢ C₀` is also a Latin subrectangle on
`R₀ ×ˢ C₀`. -/
theorem IsSubrectLatin.congr {α β γ : Type*} {R₀ : Finset α} {C₀ : Finset β}
    {M₁ M₂ : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M₁)
    (h : ∀ r ∈ R₀, ∀ c ∈ C₀, M₁ r c = M₂ r c) : IsSubrectLatin R₀ C₀ M₂ :=
  ⟨fun r hr c₁ hc₁ c₂ hc₂ heq ↦
      hM.1 r hr c₁ hc₁ c₂ hc₂ ((h r hr c₁ hc₁).trans (heq.trans (h r hr c₂ hc₂).symm)),
    fun r₁ hr₁ r₂ hr₂ c hc heq ↦
      hM.2 r₁ hr₁ r₂ hr₂ c hc ((h r₁ hr₁ c hc).trans (heq.trans (h r₂ hr₂ c hc).symm))⟩

/-- Every array is vacuously a Latin subrectangle on an empty row set. -/
theorem isSubrectLatin_empty_left {α β γ : Type*} (C₀ : Finset β) (M : α → β → γ) :
    IsSubrectLatin ∅ C₀ M := by
  simp

/-- Every array is vacuously a Latin subrectangle on an empty column set. -/
theorem isSubrectLatin_empty_right {α β γ : Type*} (R₀ : Finset α) (M : α → β → γ) :
    IsSubrectLatin R₀ ∅ M := by
  simp

/-- Every `IsLatinRectangle` restricts to a Latin subrectangle on any `R₀ ×ˢ C₀`. -/
theorem IsLatinRectangle.isSubrectLatin {α β γ : Type*} {M : α → β → γ} (hM : IsLatinRectangle M)
    (R₀ : Finset α) (C₀ : Finset β) : IsSubrectLatin R₀ C₀ M :=
  ⟨fun r _ _ _ _ _ h ↦ hM.row_injective r h, fun _ _ _ _ c _ h ↦ hM.col_injective c h⟩

/-- Every bundled `LatinSquare` restricts to a Latin subrectangle on any `R₀ ×ˢ C₀`. -/
theorem LatinSquare.isSubrectLatin {α : Type*} (L : LatinSquare α) (R₀ C₀ : Finset α) :
    IsSubrectLatin R₀ C₀ L :=
  L.isLatinRectangle.isSubrectLatin R₀ C₀

/-- On `Finset.univ ×ˢ Finset.univ`, `IsSubrectLatin` coincides with `IsLatinRectangle`. -/
theorem isSubrectLatin_univ_iff {α β γ : Type*} [Fintype α] [Fintype β] {M : α → β → γ} :
    IsSubrectLatin Finset.univ Finset.univ M ↔ IsLatinRectangle M := by
  rw [isSubrectLatin_iff, isLatinRectangle_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r _ _ h ↦ h1 r (Finset.mem_univ _) _ (Finset.mem_univ _) _
      (Finset.mem_univ _) h, fun c _ _ h ↦ h2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) c
      (Finset.mem_univ _) h⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun r _ _ _ _ _ h ↦ h1 r h, fun _ _ _ _ c _ h ↦ h2 c h⟩⟩

/-- An array `M` is a Latin subrectangle on `R₀ ×ˢ C₀` if and only if its restriction to the
subtypes `(r : R₀) → (c : C₀) → γ` is a Latin rectangle. -/
theorem isSubrectLatin_iff_isLatinRectangle_restrict {α β γ : Type*} {R₀ : Finset α}
    {C₀ : Finset β} {M : α → β → γ} :
    IsSubrectLatin R₀ C₀ M ↔ IsLatinRectangle (fun (r : R₀) (c : C₀) ↦ M r c) := by
  rw [isSubrectLatin_iff, isLatinRectangle_iff]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun r c₁ c₂ h ↦ Subtype.ext
        (hrow r.val r.property c₁.val c₁.property c₂.val c₂.property h),
      fun c r₁ r₂ h ↦ Subtype.ext (hcol r₁.val r₁.property r₂.val r₂.property c.val c.property h)⟩
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun r hr c₁ hc₁ c₂ hc₂ h ↦
        congrArg Subtype.val (@hrow ⟨r, hr⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h),
      fun r₁ hr₁ r₂ hr₂ c hc h ↦
        congrArg Subtype.val (@hcol ⟨c, hc⟩ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h)⟩

/-- Restrict a total array `M : α → β → γ` to the `Option`-valued partial table supported on
`R₀ ×ˢ C₀`. -/
def subrectToPartial {α β γ : Type*} [DecidableEq α] [DecidableEq β] (R₀ : Finset α)
    (C₀ : Finset β) (M : α → β → γ) : α → β → Option γ :=
  fun r c ↦ if r ∈ R₀ ∧ c ∈ C₀ then some (M r c) else none

/-- Definitional unfolding of `subrectToPartial`. -/
lemma subrectToPartial_def {α β γ : Type*} [DecidableEq α] [DecidableEq β] (R₀ : Finset α)
    (C₀ : Finset β) (M : α → β → γ) :
    subrectToPartial R₀ C₀ M = fun r c ↦ if r ∈ R₀ ∧ c ∈ C₀ then some (M r c) else none :=
  rfl

/-- Evaluating `subrectToPartial R₀ C₀ M` at `(r, c)` returns `some (M r c)` on `R₀ ×ˢ C₀` and
`none` outside. -/
@[simp, grind =]
lemma subrectToPartial_apply {α β γ : Type*} [DecidableEq α] [DecidableEq β] (R₀ : Finset α)
    (C₀ : Finset β) (M : α → β → γ) (r : α) (c : β) :
    subrectToPartial R₀ C₀ M r c = if r ∈ R₀ ∧ c ∈ C₀ then some (M r c) else none :=
  rfl

/-- The partial table `subrectToPartial R₀ C₀ M` is a partial Latin square if and only if `M` is a
Latin subrectangle on `R₀ ×ˢ C₀`. -/
theorem isPartialLatinSquare_subrectToPartial_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {R₀ : Finset α} {C₀ : Finset β} {M : α → β → γ} :
    IsPartialLatinSquare (subrectToPartial R₀ C₀ M) ↔ IsSubrectLatin R₀ C₀ M := by
  rw [isPartialLatinSquare_iff, isSubrectLatin_iff]
  constructor
  · rintro ⟨hrow, hcol⟩
    exact ⟨fun r hr c₁ hc₁ c₂ hc₂ h ↦
        hrow r c₁ c₂ (M r c₁) (by simp [hr, hc₁]) (by simp [hr, hc₂, h]),
      fun r₁ hr₁ r₂ hr₂ c hc h ↦
        hcol c r₁ r₂ (M r₁ c) (by simp [hr₁, hc]) (by simp [hr₂, hc, h])⟩
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · simp only [subrectToPartial_apply] at h₁ h₂
      split_ifs at h₁ h₂ with hc₁ hc₂
      exact hrow r hc₁.1 c₁ hc₁.2 c₂ hc₂.2 ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    · simp only [subrectToPartial_apply] at h₁ h₂
      split_ifs at h₁ h₂ with hr₁ hr₂
      exact hcol r₁ hr₁.1 r₂ hr₂.1 c hr₁.2 ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)

/-- A total array `L` extends `subrectToPartial R₀ C₀ M` if and only if `L` agrees with `M` on
every cell of `R₀ ×ˢ C₀`. -/
theorem partialExtends_subrectToPartial_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {R₀ : Finset α} {C₀ : Finset β} {M L : α → β → γ} :
    PartialExtends (subrectToPartial R₀ C₀ M) L ↔ ∀ r ∈ R₀, ∀ c ∈ C₀, L r c = M r c := by
  rw [partialExtends_iff]
  constructor
  · intro h r hr c hc
    exact h r c (M r c) (by simp [hr, hc])
  · intro h r c s hs
    simp only [subrectToPartial_apply] at hs
    split_ifs at hs with hrc
    exact (h r hrc.1 c hrc.2).trans (Option.some.inj hs)

end SubrectLatin

/-! ### Symbol occurrence counts on subrectangles -/

section SymbolCount

/-- Number of cells `(r, c) ∈ R₀ ×ˢ C₀` at which `M r c = x`. -/
def subrectSymbolCount {α β γ : Type*} [DecidableEq γ] (R₀ : Finset α) (C₀ : Finset β)
    (M : α → β → γ) (x : γ) : ℕ :=
  ((R₀ ×ˢ C₀).filter (fun p ↦ M p.1 p.2 = x)).card

/-- Definitional unfolding of `subrectSymbolCount`. -/
lemma subrectSymbolCount_def {α β γ : Type*} [DecidableEq γ] (R₀ : Finset α) (C₀ : Finset β)
    (M : α → β → γ) (x : γ) :
    subrectSymbolCount R₀ C₀ M x = ((R₀ ×ˢ C₀).filter (fun p ↦ M p.1 p.2 = x)).card :=
  rfl

/-- Every symbol has occurrence count `0` on an empty row set. -/
@[simp]
lemma subrectSymbolCount_empty_left {α β γ : Type*} [DecidableEq γ] (C₀ : Finset β)
    (M : α → β → γ) (x : γ) : subrectSymbolCount ∅ C₀ M x = 0 := by
  simp [subrectSymbolCount_def]

/-- Every symbol has occurrence count `0` on an empty column set. -/
@[simp]
lemma subrectSymbolCount_empty_right {α β γ : Type*} [DecidableEq γ] (R₀ : Finset α)
    (M : α → β → γ) (x : γ) : subrectSymbolCount R₀ ∅ M x = 0 := by
  simp [subrectSymbolCount_def]

/-- `subrectSymbolCount` depends only on the values of `M` on `R₀ ×ˢ C₀`. -/
theorem subrectSymbolCount_congr {α β γ : Type*} [DecidableEq γ] {R₀ : Finset α} {C₀ : Finset β}
    {M₁ M₂ : α → β → γ} (h : ∀ r ∈ R₀, ∀ c ∈ C₀, M₁ r c = M₂ r c) (x : γ) :
    subrectSymbolCount R₀ C₀ M₁ x = subrectSymbolCount R₀ C₀ M₂ x := by
  rw [subrectSymbolCount_def, subrectSymbolCount_def]
  congr 1
  refine Finset.filter_congr fun p hp ↦ ?_
  rw [Finset.mem_product] at hp
  rw [h p.1 hp.1 p.2 hp.2]

/-- `subrectSymbolCount` is monotone in both row and column index finsets. -/
theorem subrectSymbolCount_mono {α β γ : Type*} [DecidableEq γ] {R₁ R₂ : Finset α}
    {C₁ C₂ : Finset β} (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) (M : α → β → γ) (x : γ) :
    subrectSymbolCount R₁ C₁ M x ≤ subrectSymbolCount R₂ C₂ M x := by
  rw [subrectSymbolCount_def, subrectSymbolCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hR hC))

private lemma injOn_fst_symbol_fiber {α β γ : Type*} [DecidableEq γ] {R₀ : Finset α}
    {C₀ : Finset β} {M : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M) (x : γ) :
    Set.InjOn Prod.fst (((R₀ ×ˢ C₀).filter (fun p ↦ M p.1 p.2 = x)) : Set (α × β)) := by
  intro p₁ hp₁ p₂ hp₂ hf
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  have hf' : p₁.1 = p₂.1 := hf
  refine Prod.ext hf' (hM.eq_of_row_eq hp₁.1.1 hp₁.1.2 hp₂.1.2 ?_)
  rw [hp₁.2, ← hp₂.2, hf']

private lemma injOn_snd_symbol_fiber {α β γ : Type*} [DecidableEq γ] {R₀ : Finset α}
    {C₀ : Finset β} {M : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M) (x : γ) :
    Set.InjOn Prod.snd (((R₀ ×ˢ C₀).filter (fun p ↦ M p.1 p.2 = x)) : Set (α × β)) := by
  intro p₁ hp₁ p₂ hp₂ hs
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  have hs' : p₁.2 = p₂.2 := hs
  refine Prod.ext (hM.eq_of_col_eq hp₁.1.1 hp₂.1.1 hp₁.1.2 ?_) hs'
  rw [hp₁.2, ← hp₂.2, hs']

/-- In a Latin subrectangle on `R₀ ×ˢ C₀`, each symbol `x` appears at most `R₀.card` times. -/
theorem IsSubrectLatin.subrectSymbolCount_le_card_rows {α β γ : Type*} [DecidableEq γ]
    {R₀ : Finset α} {C₀ : Finset β} {M : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M) (x : γ) :
    subrectSymbolCount R₀ C₀ M x ≤ R₀.card := by
  rw [subrectSymbolCount_def]
  exact Finset.card_le_card_of_injOn Prod.fst
    (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (injOn_fst_symbol_fiber hM x)

/-- In a Latin subrectangle on `R₀ ×ˢ C₀`, each symbol `x` appears at most `C₀.card` times. -/
theorem IsSubrectLatin.subrectSymbolCount_le_card_cols {α β γ : Type*} [DecidableEq γ]
    {R₀ : Finset α} {C₀ : Finset β} {M : α → β → γ} (hM : IsSubrectLatin R₀ C₀ M) (x : γ) :
    subrectSymbolCount R₀ C₀ M x ≤ C₀.card := by
  rw [subrectSymbolCount_def]
  exact Finset.card_le_card_of_injOn Prod.snd
    (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
    (injOn_snd_symbol_fiber hM x)

/-- Summing `subrectSymbolCount R₀ C₀ M x` over all symbols `x : γ` partitions `R₀ ×ˢ C₀` into
fibers and equals `R₀.card * C₀.card`. -/
theorem sum_subrectSymbolCount_eq_card_mul {α β γ : Type*} [Fintype γ] [DecidableEq γ]
    (R₀ : Finset α) (C₀ : Finset β) (M : α → β → γ) :
    ∑ x : γ, subrectSymbolCount R₀ C₀ M x = R₀.card * C₀.card := by
  simp_rw [subrectSymbolCount_def]
  rw [← Finset.card_product]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun p : α × β ↦ M p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- In an `R₀ ×ˢ Finset.univ` Latin subrectangle on a finite carrier `α`, every symbol `x : α`
appears once in each row of `R₀` and hence `R₀.card` times in total. -/
theorem IsSubrectLatin.subrectSymbolCount_univ_eq {α : Type*} [Fintype α] [DecidableEq α]
    {R₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ Finset.univ M) (x : α) :
    subrectSymbolCount R₀ Finset.univ M x = R₀.card := by
  apply le_antisymm (hM.subrectSymbolCount_le_card_rows x)
  let F : Finset (α × α) := (R₀ ×ˢ Finset.univ).filter (fun p ↦ M p.1 p.2 = x)
  have hrow_bij : ∀ r ∈ R₀, Function.Bijective (M r) := fun r hr ↦
    Finite.injective_iff_bijective.mp fun c₁ c₂ h ↦
      hM.eq_of_row_eq hr (Finset.mem_univ c₁) (Finset.mem_univ c₂) h
  have himage : F.image Prod.fst = R₀ := by
    ext r
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, Prod.exists]
    refine ⟨fun ⟨a, _, ⟨hr, _⟩, hEq⟩ ↦ hEq ▸ hr, fun hr ↦ ?_⟩
    obtain ⟨c, hc⟩ := (hrow_bij r hr).surjective x
    exact ⟨r, c, ⟨hr, hc⟩, rfl⟩
  calc
    R₀.card = (F.image Prod.fst).card := by rw [himage]
    _ ≤ F.card := Finset.card_image_le
    _ = subrectSymbolCount R₀ Finset.univ M x := rfl

end SymbolCount

/-! ### Hall's row-by-row extension and Latin-rectangle completion -/

section HallCompletion

/-- **Hall's single-row extension theorem**: any Latin subrectangle `M` on `R₀ ×ˢ Finset.univ`
extends to a Latin subrectangle on `(insert rStar R₀) ×ˢ Finset.univ` for any unfilled row
`rStar ∉ R₀`. -/
theorem IsSubrectLatin.exists_insert_row_univ {α : Type*} [Fintype α] [DecidableEq α]
    {R₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ Finset.univ M) {rStar : α}
    (hr : rStar ∉ R₀) :
    ∃ M' : α → α → α,
      IsSubrectLatin (insert rStar R₀) Finset.univ M' ∧ ∀ r ∈ R₀, ∀ c : α, M' r c = M r c := by
  let U : α → Finset α := fun c ↦ R₀.image (fun i ↦ M i c)
  let A : α → Finset α := fun c ↦ Finset.univ \ U c
  let k : ℕ := Fintype.card α - R₀.card
  have hr_lt : R₀.card < Fintype.card α := by
    have hins : (insert rStar R₀).card ≤ Fintype.card α := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hr] at hins
    omega
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hr_lt
  have hcard_U : ∀ c : α, (U c).card = R₀.card := fun c ↦
    Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ h ↦
      hM.eq_of_col_eq hi₁ hi₂ (Finset.mem_univ c) h
  have hcard_A : ∀ c : α, (A c).card = k := fun c ↦ by
    dsimp only [A, k]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_U c]
  have hcol_hit : ∀ x : α, (Finset.univ.filter (fun c ↦ x ∈ U c)).card = R₀.card := by
    intro x
    let F : Finset (α × α) := (R₀ ×ˢ Finset.univ).filter (fun p ↦ M p.1 p.2 = x)
    have hF_card : F.card = R₀.card := hM.subrectSymbolCount_univ_eq x
    have hF_img : F.image Prod.snd = Finset.univ.filter (fun c ↦ x ∈ U c) := by
      ext c
      simp [F, U]
    rw [← hF_img, Finset.card_image_of_injOn (injOn_snd_symbol_fiber hM x), hF_card]
  have hcol_avail : ∀ x : α, (Finset.univ.filter (fun c ↦ x ∈ A c)).card = k := by
    intro x
    have hfilt :
        Finset.univ.filter (fun c ↦ x ∈ A c) =
          Finset.univ \ Finset.univ.filter (fun c ↦ x ∈ U c) := by
      ext c
      simp [A]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcol_hit x]
  have hHall : ∀ S : Finset α, S.card ≤ (S.biUnion A).card := by
    intro S
    let Y : Finset α := S.biUnion A
    have h1 : ∑ c ∈ S, (A c).card = S.card * k := by
      simp [hcard_A]
    have h2 :
        ∑ c ∈ S, (A c).card = ∑ x ∈ Y, (S.filter (fun c ↦ x ∈ A c)).card := by
      have hAc : ∀ c ∈ S, A c = Y.filter (fun x ↦ x ∈ A c) := by
        intro c hc
        ext x
        rw [Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨Finset.mem_biUnion.mpr ⟨c, hc, hx⟩, hx⟩, And.right⟩
      calc
        ∑ c ∈ S, (A c).card = ∑ c ∈ S, (Y.filter (fun x ↦ x ∈ A c)).card :=
          Finset.sum_congr rfl fun c hc ↦ congrArg Finset.card (hAc c hc)
        _ = ∑ c ∈ S, ∑ x ∈ Y, (if x ∈ A c then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
        _ = ∑ x ∈ Y, ∑ c ∈ S, (if x ∈ A c then 1 else 0) := Finset.sum_comm
        _ = ∑ x ∈ Y, (S.filter (fun c ↦ x ∈ A c)).card :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    have h3 : ∑ x ∈ Y, (S.filter (fun c ↦ x ∈ A c)).card ≤ Y.card * k := by
      simpa using Finset.sum_le_card_nsmul Y (fun x ↦ (S.filter (fun c ↦ x ∈ A c)).card) k
        fun x _ ↦ hcol_avail x ▸
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
    exact Nat.le_of_mul_le_mul_right (h1 ▸ h2 ▸ h3) hk_pos
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hHall
  refine ⟨fun i c ↦ if i = rStar then f c else M i c, ?_, fun r hr₀ c ↦ ?_⟩
  · rw [isSubrectLatin_iff]
    refine ⟨fun r hr' c₁ _ c₂ _ heq ↦ ?_, fun r₁ hr₁ r₂ hr₂ c _ heq ↦ ?_⟩
    · by_cases hEq : r = rStar
      · simp only [hEq, ↓reduceIte] at heq
        exact hf_inj heq
      · simp only [hEq, ↓reduceIte] at heq
        have hr₀ : r ∈ R₀ := (Finset.mem_insert.mp hr').resolve_left hEq
        exact hM.eq_of_row_eq hr₀ (Finset.mem_univ c₁) (Finset.mem_univ c₂) heq
    · have hf_not_U : ∀ i ∈ R₀, f c ≠ M i c := by
        intro i hi hfc
        have hmem := hf_mem c
        simp only [A, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          not_exists, not_and] at hmem
        exact hmem i hi hfc.symm
      by_cases h1 : r₁ = rStar <;> by_cases h2 : r₂ = rStar
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte] at heq
        exact (hf_not_U r₂ ((Finset.mem_insert.mp hr₂).resolve_left h2) heq).elim
      · simp only [h1, h2, ↓reduceIte] at heq
        exact (hf_not_U r₁ ((Finset.mem_insert.mp hr₁).resolve_left h1) heq.symm).elim
      · simp only [h1, h2, ↓reduceIte] at heq
        exact hM.eq_of_col_eq ((Finset.mem_insert.mp hr₁).resolve_left h1)
          ((Finset.mem_insert.mp hr₂).resolve_left h2) (Finset.mem_univ c) heq
  · have hne : r ≠ rStar := fun h ↦ hr (h ▸ hr₀)
    simp [hne]

/-- **Hall's Latin-rectangle completion theorem**: any Latin subrectangle `M` on `R₀ ×ˢ Finset.univ`
on a finite carrier `α` extends to a bundled `LatinSquare α`. -/
theorem IsSubrectLatin.exists_latinSquare_extending_univ {α : Type*} [Fintype α]
    {R₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ Finset.univ M) :
    ∃ L : LatinSquare α, ∀ r ∈ R₀, ∀ c : α, L r c = M r c := by
  classical
  suffices ∀ n : ℕ, ∀ R : Finset α, ∀ M : α → α → α,
      (Finset.univ \ R).card = n → IsSubrectLatin R Finset.univ M →
        ∃ L : LatinSquare α, ∀ r ∈ R, ∀ c : α, L r c = M r c by
    exact this (Finset.univ \ R₀).card R₀ M rfl hM
  intro n
  induction n with
  | zero =>
    intro R M hcard hMR
    have hR : R = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact Finset.Subset.antisymm (Finset.subset_univ R) hcard
    subst hR
    have hRect : IsLatinRectangle M := isSubrectLatin_univ_iff.mp hMR
    exact ⟨LatinSquare.ofIsLatinRectangle hRect, fun _ _ _ ↦ rfl⟩
  | succ m ih =>
    intro R M hcard hMR
    have hpos : 0 < (Finset.univ \ R).card := by omega
    obtain ⟨rStar, hrStar⟩ := Finset.card_pos.mp hpos
    have hrNotMem : rStar ∉ R := (Finset.mem_sdiff.mp hrStar).2
    obtain ⟨M', hM', hext⟩ := hMR.exists_insert_row_univ hrNotMem
    have hsdiff : Finset.univ \ insert rStar R = (Finset.univ \ R).erase rStar := by
      ext x
      simp
    have hcard' : (Finset.univ \ insert rStar R).card = m := by
      rw [hsdiff, Finset.card_erase_of_mem hrStar, hcard, Nat.add_sub_cancel]
    obtain ⟨L, hL⟩ := ih (insert rStar R) M' hcard' hM'
    exact ⟨L, fun r hr c ↦ (hL r (Finset.mem_insert_of_mem hr) c).trans (hext r hr c)⟩

/-- Any Latin rectangle `R : ι → α → α` indexed along an embedding `e : ι ↪ α` into a finite
carrier `α` extends to a bundled `LatinSquare α`. -/
theorem IsLatinRectangle.exists_latinSquare_comp_embedding {ι α : Type*} [Finite α]
    {R : ι → α → α} (hR : IsLatinRectangle R) (e : ι ↪ α) :
    ∃ L : LatinSquare α, ∀ i c, L (e i) c = R i c := by
  classical
  cases nonempty_fintype α
  have : Finite ι := Finite.of_injective e e.injective
  cases nonempty_fintype ι
  let R₀ : Finset α := Finset.univ.map e
  let M : α → α → α := fun r c ↦
    if hr : ∃ i : ι, e i = r then R hr.choose c else c
  have hMe : ∀ i : ι, ∀ c : α, M (e i) c = R i c := by
    intro i c
    have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
    have hchoose : hex.choose = i := e.injective hex.choose_spec
    simp only [M, hex, ↓reduceDIte, hchoose]
  have hM : IsSubrectLatin R₀ Finset.univ M := by
    rw [isSubrectLatin_iff]
    refine ⟨fun r hr c₁ _ c₂ _ heq ↦ ?_, fun r₁ hr₁ r₂ hr₂ c _ heq ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
      rw [hMe i c₁, hMe i c₂] at heq
      exact hR.row_injective i heq
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hr₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hr₂
      rw [hMe i₁ c, hMe i₂ c] at heq
      exact congrArg e (hR.col_injective c heq)
  obtain ⟨L, hL⟩ := hM.exists_latinSquare_extending_univ
  exact ⟨L, fun i c ↦
    (hL (e i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) c).trans (hMe i c)⟩

end HallCompletion

/-! ### Ryser's Latin rectangle completion theorem via Kőnig's bipartite edge-coloring theorem -/

section Ryser

/-- **Necessity of Ryser's inequality**: in any bundled `LatinSquare α` on a finite carrier `α`,
every subrectangle `R₀ ×ˢ C₀` and every symbol `x : α` satisfy
`R₀.card + C₀.card ≤ subrectSymbolCount R₀ C₀ L x + Fintype.card α`. -/
theorem LatinSquare.card_add_card_le_subrectSymbolCount_add_card {α : Type*} [Fintype α]
    [DecidableEq α] (L : LatinSquare α) (R₀ C₀ : Finset α) (x : α) :
    R₀.card + C₀.card ≤ subrectSymbolCount R₀ C₀ L x + Fintype.card α := by
  let e : α ≃ α :=
    { toFun := fun i ↦ L.ldiv i x
      invFun := fun c ↦ L.rdiv x c
      left_inv := fun i ↦ L.rdiv_eq_iff.mpr (L.apply_ldiv i x)
      right_inv := fun c ↦ L.ldiv_eq_iff.mpr (L.apply_rdiv x c) }
  let T : Finset α := C₀.map e.symm.toEmbedding
  have hmem_T : ∀ i : α, i ∈ T ↔ L.ldiv i x ∈ C₀ := by
    intro i
    simp only [T, Finset.mem_map_equiv]
    rfl
  have hT_card : T.card = C₀.card := Finset.card_map _
  have hinter_card : (R₀ ∩ T).card = subrectSymbolCount R₀ C₀ L x := by
    rw [subrectSymbolCount_def]
    let φ : α → α × α := fun i ↦ (i, L.ldiv i x)
    have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ congrArg Prod.fst h
    have himg : (R₀ ∩ T).image φ = (R₀ ×ˢ C₀).filter (fun p ↦ L p.1 p.2 = x) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_image, Finset.mem_inter, hmem_T, φ, Prod.mk.injEq,
        Finset.mem_filter, Finset.mem_product, L.ldiv_eq_iff.symm]
      constructor
      · rintro ⟨i, ⟨hiR, hiC⟩, rfl, rfl⟩
        exact ⟨⟨hiR, hiC⟩, rfl⟩
      · rintro ⟨⟨hrR, hcC⟩, hEq⟩
        exact ⟨r, ⟨hrR, hEq ▸ hcC⟩, rfl, hEq⟩
    rw [← himg, Finset.card_image_of_injective _ hφ_inj]
  have hunion_le : (R₀ ∪ T).card ≤ Fintype.card α := Finset.card_le_univ _
  have hmod := Finset.card_union_add_card_inter R₀ T
  omega

private def ryserEdgePred {α : Type*} {R₀ : Finset α} (C₀ : Finset α) (M : α → α → α)
    (e : R₀ × α) : Prop :=
  ∀ j ∈ C₀, M e.1.val j ≠ e.2

private def ryserMissingGraph {α : Type*} (R₀ C₀ : Finset α) (M : α → α → α) :
    Graph (R₀ ⊕ α) (R₀ × α) where
  vertexSet := Set.univ
  edgeSet := {e | ryserEdgePred C₀ M e}
  IsLink e u v :=
    ryserEdgePred C₀ M e ∧
      ((u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, (h.2.imp And.symm And.symm).symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v w z ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨Sum.inl e.1, Sum.inr e.2, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma ryserMissingGraph_inc_inl_iff {α : Type*} {R₀ C₀ : Finset α} {M : α → α → α}
    (i : R₀) (e : R₀ × α) :
    (ryserMissingGraph R₀ C₀ M).Inc e (Sum.inl i) ↔ ryserEdgePred C₀ M e ∧ e.1 = i := by
  constructor
  · rintro ⟨v, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact ⟨he, (Sum.inl.inj h1).symm⟩
    · exact nomatch h1
  · rintro ⟨he, rfl⟩
    exact ⟨Sum.inr e.2, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma ryserMissingGraph_inc_inr_iff {α : Type*} {R₀ C₀ : Finset α} {M : α → α → α}
    (x : α) (e : R₀ × α) :
    (ryserMissingGraph R₀ C₀ M).Inc e (Sum.inr x) ↔ ryserEdgePred C₀ M e ∧ e.2 = x := by
  constructor
  · rintro ⟨v, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact nomatch h1
    · exact ⟨he, (Sum.inr.inj h1).symm⟩
  · rintro ⟨he, rfl⟩
    exact ⟨Sum.inl e.1, he, Or.inr ⟨rfl, rfl⟩⟩

private def ryserLeftPart {α : Type*} (R₀ C₀ : Finset α) (M : α → α → α) :
    Finset (ryserMissingGraph R₀ C₀ M).vertexSet :=
  (Finset.univ : Finset R₀).map
    ⟨fun i ↦ ⟨Sum.inl i, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩

private def ryserRightPart {α : Type*} [Fintype α] (R₀ C₀ : Finset α) (M : α → α → α) :
    Finset (ryserMissingGraph R₀ C₀ M).vertexSet :=
  (Finset.univ : Finset α).map
    ⟨fun x ↦ ⟨Sum.inr x, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩

private lemma ryserMissingGraph_isBipartition {α : Type*} [Fintype α] (R₀ C₀ : Finset α)
    (M : α → α → α) :
    (ryserMissingGraph R₀ C₀ M).IsBipartition (ryserLeftPart R₀ C₀ M)
      (ryserRightPart R₀ C₀ M) where
  disjoint := Finset.disjoint_left.mpr fun u hL hR ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hL
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hR
    have hEq : (Sum.inl i : R₀ ⊕ α) = Sum.inr x :=
      (congrArg Subtype.val hi).trans (congrArg Subtype.val hx).symm
    exact nomatch hEq
  mem_or_mem u := by
    rcases h : u.val with i | x
    · exact Or.inl (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, Subtype.ext h.symm⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, Subtype.ext h.symm⟩)
  isLink {e u v} he := by
    rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl
        ⟨Finset.mem_map.mpr ⟨e.1, Finset.mem_univ _, Subtype.ext hu.symm⟩,
          Finset.mem_map.mpr ⟨e.2, Finset.mem_univ _, Subtype.ext hv.symm⟩⟩
    · exact Or.inr
        ⟨Finset.mem_map.mpr ⟨e.2, Finset.mem_univ _, Subtype.ext hu.symm⟩,
          Finset.mem_map.mpr ⟨e.1, Finset.mem_univ _, Subtype.ext hv.symm⟩⟩

private lemma ryserMissingGraph_incidenceCount_inl {α : Type*} [Fintype α] [DecidableEq α]
    {R₀ C₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ C₀ M) (i : R₀) :
    (ryserMissingGraph R₀ C₀ M).incidenceCount (Sum.inl i) = (Finset.univ \ C₀).card := by
  rw [Graph.incidenceCount_def]
  let missRow : Finset α := Finset.univ \ C₀.image (M i.val)
  have hset :
      (ryserMissingGraph R₀ C₀ M).incidenceSet (Sum.inl i) =
        (fun x : α ↦ (i, x)) '' (missRow : Set α) := by
    ext ⟨r, x⟩
    rw [Graph.mem_incidenceSet, ryserMissingGraph_inc_inl_iff]
    simp only [missRow, ryserEdgePred, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and, Prod.mk.injEq]
    exact ⟨fun ⟨he, hr⟩ ↦ ⟨x, fun j hj ↦ hr ▸ he j hj, hr.symm, rfl⟩,
      fun ⟨y, hy, hr, hx⟩ ↦ ⟨fun j hj ↦ hr ▸ hx ▸ hy j hj, hr.symm⟩⟩
  have hinj : Function.Injective (fun x : α ↦ (i, x)) := fun _ _ h ↦ congrArg Prod.snd h
  have hcard_img : (C₀.image (M i.val)).card = C₀.card :=
    Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h ↦ hM.eq_of_row_eq i.property hc₁ hc₂ h
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  dsimp only [missRow]
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hcard_img]

private lemma ryserMissingGraph_incidenceCount_inr_le {α : Type*} [Fintype α] [DecidableEq α]
    {R₀ C₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ C₀ M)
    (hRyser : ∀ y : α, R₀.card + C₀.card ≤ subrectSymbolCount R₀ C₀ M y + Fintype.card α)
    (x : α) :
    (ryserMissingGraph R₀ C₀ M).incidenceCount (Sum.inr x) ≤ (Finset.univ \ C₀).card := by
  rw [Graph.incidenceCount_def]
  let hitCol : Finset α := R₀.filter (fun r ↦ ∃ j ∈ C₀, M r j = x)
  let missCol : Finset R₀ := Finset.univ.filter (fun r : R₀ ↦ ∀ j ∈ C₀, M r.val j ≠ x)
  have hhit : hitCol.card = subrectSymbolCount R₀ C₀ M x := by
    rw [subrectSymbolCount_def]
    let F : Finset (α × α) := (R₀ ×ˢ C₀).filter (fun p ↦ M p.1 p.2 = x)
    have hF_img : F.image Prod.fst = hitCol := by
      ext r
      simp only [F, hitCol, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, hEq⟩ ↦ ⟨hEq ▸ ha, b, hb, hEq ▸ hab⟩,
        fun ⟨hr, b, hb, hrb⟩ ↦ ⟨r, b, ⟨⟨hr, hb⟩, hrb⟩, rfl⟩⟩
    rw [← hF_img, Finset.card_image_of_injOn (injOn_fst_symbol_fiber hM x)]
  have hmiss_card : missCol.card = (R₀ \ hitCol).card := by
    have himg : missCol.image Subtype.val = R₀ \ hitCol := by
      ext r
      simp only [missCol, hitCol, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, Finset.mem_sdiff, not_exists, not_and]
      exact ⟨fun ⟨a, hr, ha, hEq⟩ ↦ ⟨hEq ▸ hr, fun _ j hj ↦ hEq ▸ ha j hj⟩,
        fun ⟨hr, ha⟩ ↦ ⟨r, hr, ha hr, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hpart : missCol.card + hitCol.card = R₀.card := by
    rw [hmiss_card, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    exact Nat.sub_add_cancel (Finset.card_le_card (Finset.filter_subset _ _))
  have hmiss_le : missCol.card ≤ (Finset.univ \ C₀).card := by
    have hsdiff : (Finset.univ \ C₀).card + C₀.card = Fintype.card α := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_le_univ C₀)
    have hr := hRyser x
    omega
  have hset :
      (ryserMissingGraph R₀ C₀ M).incidenceSet (Sum.inr x) =
        (fun r : R₀ ↦ (r, x)) '' (missCol : Set R₀) := by
    ext ⟨r, y⟩
    rw [Graph.mem_incidenceSet, ryserMissingGraph_inc_inr_iff]
    simp only [missCol, ryserEdgePred, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨he, hy⟩ ↦ ⟨r, fun j hj ↦ hy ▸ he j hj, rfl, hy.symm⟩,
      fun ⟨r', hr', hr, hy⟩ ↦ ⟨fun j hj ↦ hr ▸ hy ▸ hr' j hj, hy.symm⟩⟩
  have hinj : Function.Injective (fun r : R₀ ↦ (r, x)) := fun _ _ h ↦ congrArg Prod.fst h
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  exact hmiss_le

/-- **Horizontal Kőnig extension**: any Latin subrectangle `M` on `R₀ ×ˢ C₀` satisfying Ryser's
inequality extends horizontally across the remaining columns `Finset.univ \ C₀` to a Latin
subrectangle on `R₀ ×ˢ Finset.univ`. -/
theorem IsSubrectLatin.exists_subrectLatin_univ_of_ryser {α : Type*} [Fintype α] [DecidableEq α]
    {R₀ C₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ C₀ M)
    (hRyser : ∀ x : α, R₀.card + C₀.card ≤ subrectSymbolCount R₀ C₀ M x + Fintype.card α) :
    ∃ M' : α → α → α,
      IsSubrectLatin R₀ Finset.univ M' ∧ ∀ r ∈ R₀, ∀ c ∈ C₀, M' r c = M r c := by
  let G := ryserMissingGraph R₀ C₀ M
  let k : ℕ := (Finset.univ \ C₀).card
  have hdeg : ∀ u : R₀ ⊕ α, u ∈ G.vertexSet → G.incidenceCount u ≤ k := by
    rintro (i | x) _
    · exact (ryserMissingGraph_incidenceCount_inl hM i).le
    · exact ryserMissingGraph_incidenceCount_inr_le hM hRyser x
  obtain ⟨col⟩ :=
    (ryserMissingGraph_isBipartition R₀ C₀ M).nonempty_edgeColoring_iff_forall_incidenceCount_le.mpr
      hdeg
  let missRow : R₀ → Finset α := fun i ↦ Finset.univ \ C₀.image (M i.val)
  let edgeOf : ∀ (i : R₀) (y : missRow i), G.edgeSet := fun i y ↦
    ⟨(i, y.val), by
      have hy := y.property
      simp only [missRow, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        not_exists, not_and] at hy
      exact fun j hj ↦ hy j hj⟩
  have hedge_inl : ∀ (i : R₀) (y : missRow i), G.Inc (edgeOf i y) (Sum.inl i) := fun i y ↦
    (ryserMissingGraph_inc_inl_iff i (i, y.val)).mpr ⟨(edgeOf i y).property, rfl⟩
  have hedge_inr : ∀ (i : R₀) (y : missRow i), G.Inc (edgeOf i y) (Sum.inr y.val) := fun i y ↦
    (ryserMissingGraph_inc_inr_iff y.val (i, y.val)).mpr ⟨(edgeOf i y).property, rfl⟩
  have hrow_bij : ∀ i : R₀, Function.Bijective (fun y : missRow i ↦ col (edgeOf i y)) := by
    intro i
    have hinj : Function.Injective (fun y : missRow i ↦ col (edgeOf i y)) := by
      intro y₁ y₂ hcol
      by_contra hne
      have he_ne : edgeOf i y₁ ≠ edgeOf i y₂ := fun he ↦
        hne (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val he)))
      exact col.ne_of_inc he_ne (hedge_inl i y₁) (hedge_inl i y₂) hcol
    have hcard : Fintype.card (missRow i) = Fintype.card (Fin k) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      have hcard_img : (C₀.image (M i.val)).card = C₀.card :=
        Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h ↦ hM.eq_of_row_eq i.property hc₁ hc₂ h
      dsimp only [missRow, k]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hcard_img]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  let rowEquiv : ∀ i : R₀, missRow i ≃ Fin k := fun i ↦
    Equiv.ofBijective (fun y : missRow i ↦ col (edgeOf i y)) (hrow_bij i)
  let colEquiv : (Finset.univ \ C₀ : Finset α) ≃ Fin k := (Finset.univ \ C₀).equivFin
  let M' : α → α → α := fun r c ↦
    if hr : r ∈ R₀ then
      if hc : c ∈ C₀ then M r c
      else
        ((rowEquiv ⟨r, hr⟩).symm (colEquiv ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩⟩)).val
    else M r c
  refine ⟨M', ?_, fun r hr c hc ↦ by simp [M', hr, hc]⟩
  rw [isSubrectLatin_iff]
  refine ⟨fun r hr c₁ _ c₂ _ heq ↦ ?_, fun r₁ hr₁ r₂ hr₂ c _ heq ↦ ?_⟩
  · simp only [M', hr, ↓reduceDIte] at heq
    have hnot_C₀ : ∀ y : missRow ⟨r, hr⟩, ∀ j ∈ C₀, M r j ≠ y.val := by
      intro y j hj
      have hy := y.property
      simp only [missRow, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        not_exists, not_and] at hy
      exact hy j hj
    by_cases hc₁ : c₁ ∈ C₀ <;> by_cases hc₂ : c₂ ∈ C₀
    · simp only [hc₁, hc₂, ↓reduceDIte] at heq
      exact hM.eq_of_row_eq hr hc₁ hc₂ heq
    · simp only [hc₁, hc₂, ↓reduceDIte] at heq
      exact (hnot_C₀ _ c₁ hc₁ heq).elim
    · simp only [hc₁, hc₂, ↓reduceDIte] at heq
      exact (hnot_C₀ _ c₂ hc₂ heq.symm).elim
    · simp only [hc₁, hc₂, ↓reduceDIte] at heq
      have hsub := (rowEquiv ⟨r, hr⟩).symm.injective (Subtype.ext heq)
      exact congrArg Subtype.val (colEquiv.injective hsub)
  · simp only [M', hr₁, hr₂, ↓reduceDIte] at heq
    by_cases hc : c ∈ C₀
    · simp only [hc, ↓reduceDIte] at heq
      exact hM.eq_of_col_eq hr₁ hr₂ hc heq
    · simp only [hc, ↓reduceDIte] at heq
      let γ : Fin k := colEquiv ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩⟩
      let y₁ : missRow ⟨r₁, hr₁⟩ := (rowEquiv ⟨r₁, hr₁⟩).symm γ
      let y₂ : missRow ⟨r₂, hr₂⟩ := (rowEquiv ⟨r₂, hr₂⟩).symm γ
      have hy_eq : y₁.val = y₂.val := heq
      have hcol₁ : col (edgeOf ⟨r₁, hr₁⟩ y₁) = γ := (rowEquiv ⟨r₁, hr₁⟩).apply_symm_apply γ
      have hcol₂ : col (edgeOf ⟨r₂, hr₂⟩ y₂) = γ := (rowEquiv ⟨r₂, hr₂⟩).apply_symm_apply γ
      have hinc₂ : G.Inc (edgeOf ⟨r₂, hr₂⟩ y₂) (Sum.inr y₁.val) :=
        hy_eq ▸ hedge_inr ⟨r₂, hr₂⟩ y₂
      by_contra hne
      have he_ne : edgeOf ⟨r₁, hr₁⟩ y₁ ≠ edgeOf ⟨r₂, hr₂⟩ y₂ := fun he ↦
        hne (congrArg Subtype.val (congrArg Prod.fst (congrArg Subtype.val he)))
      exact col.ne_of_inc he_ne (hedge_inr ⟨r₁, hr₁⟩ y₁) hinc₂ (hcol₁.trans hcol₂.symm)

/-- **Ryser's Latin rectangle completion theorem**: a Latin subrectangle `M` on `R₀ ×ˢ C₀` on a
finite carrier `α` extends to a bundled `LatinSquare α` if and only if every symbol `x : α`
satisfies `R₀.card + C₀.card ≤ subrectSymbolCount R₀ C₀ M x + Fintype.card α`. -/
theorem exists_latinSquare_extending_subrect_iff {α : Type*} [Fintype α] [DecidableEq α]
    {R₀ C₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ C₀ M) :
    (∃ L : LatinSquare α, ∀ r ∈ R₀, ∀ c ∈ C₀, L r c = M r c) ↔
      ∀ x : α, R₀.card + C₀.card ≤ subrectSymbolCount R₀ C₀ M x + Fintype.card α := by
  constructor
  · rintro ⟨L, hL⟩ x
    rw [← subrectSymbolCount_congr hL x]
    exact L.card_add_card_le_subrectSymbolCount_add_card R₀ C₀ x
  · intro hRyser
    obtain ⟨M', hM', hext⟩ := hM.exists_subrectLatin_univ_of_ryser hRyser
    obtain ⟨L, hL⟩ := hM'.exists_latinSquare_extending_univ
    exact ⟨L, fun r hr c hc ↦ (hL r hr c).trans (hext r hr c hc)⟩

/-- Integer-difference formulation of **Ryser's Latin rectangle completion theorem**: a Latin
subrectangle `M` on `R₀ ×ˢ C₀` extends to a `LatinSquare α` if and only if every symbol `x : α`
occurs at least `(R₀.card : ℤ) + C₀.card - Fintype.card α` times in `M` on `R₀ ×ˢ C₀`. -/
theorem exists_latinSquare_extending_subrect_iff_int {α : Type*} [Fintype α] [DecidableEq α]
    {R₀ C₀ : Finset α} {M : α → α → α} (hM : IsSubrectLatin R₀ C₀ M) :
    (∃ L : LatinSquare α, ∀ r ∈ R₀, ∀ c ∈ C₀, L r c = M r c) ↔
      ∀ x : α,
        (R₀.card : ℤ) + C₀.card - Fintype.card α ≤ subrectSymbolCount R₀ C₀ M x := by
  rw [exists_latinSquare_extending_subrect_iff hM]
  refine forall_congr' fun x ↦ ?_
  omega

end Ryser

/-! ### Concrete `Fin 3` completion and obstruction witnesses -/

section FinThreeWitnesses

/-- Concrete `2 × 2` Latin subrectangle on `{0, 1} ×ˢ {0, 1} ⊆ Fin 3 × Fin 3` with entries
`(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 1`, `(1, 1) ↦ 0`, in which symbol `2` never occurs. -/
def ryserBadSubrectFinThree : Fin 3 → Fin 3 → Fin 3 :=
  fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `ryserBadSubrectFinThree`. -/
lemma ryserBadSubrectFinThree_def :
    ryserBadSubrectFinThree = fun i j ↦ if i = j then 0 else 1 := rfl

/-- Evaluating `ryserBadSubrectFinThree` at `(i, j)` returns `0` on the diagonal and `1` off it. -/
@[simp, grind =]
lemma ryserBadSubrectFinThree_apply (i j : Fin 3) :
    ryserBadSubrectFinThree i j = if i = j then 0 else 1 := rfl

/-- `ryserBadSubrectFinThree` is a valid Latin subrectangle on `{0, 1} ×ˢ {0, 1}`. -/
theorem isSubrectLatin_ryserBadSubrectFinThree :
    IsSubrectLatin ({0, 1} : Finset (Fin 3)) {0, 1} ryserBadSubrectFinThree := by
  rw [isSubrectLatin_iff]
  decide

/-- Symbol `2` has occurrence count `0` in `ryserBadSubrectFinThree` on `{0, 1} ×ˢ {0, 1}`. -/
@[simp]
theorem subrectSymbolCount_ryserBadSubrectFinThree_two :
    subrectSymbolCount ({0, 1} : Finset (Fin 3)) {0, 1} ryserBadSubrectFinThree 2 = 0 := by
  decide

/-- `ryserBadSubrectFinThree` admits no completion to a `LatinSquare (Fin 3)` because symbol `2`
violates Ryser's inequality `2 + 2 ≤ 0 + 3`. -/
theorem not_exists_latinSquare_extending_ryserBadSubrectFinThree :
    ¬ ∃ L : LatinSquare (Fin 3),
        ∀ r ∈ ({0, 1} : Finset (Fin 3)), ∀ c ∈ ({0, 1} : Finset (Fin 3)),
          L r c = ryserBadSubrectFinThree r c := by
  rw [exists_latinSquare_extending_subrect_iff isSubrectLatin_ryserBadSubrectFinThree]
  intro h
  have h2 := h 2
  rw [subrectSymbolCount_ryserBadSubrectFinThree_two] at h2
  revert h2
  decide

/-- Concrete `2 × 2` Latin subrectangle on `{0, 1} ×ˢ {0, 1} ⊆ Fin 3 × Fin 3` with entries
`(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 1`, `(1, 1) ↦ 2` (and `0` outside `{0, 1} ×ˢ {0, 1}`). -/
def ryserGoodSubrectFinThree : Fin 3 → Fin 3 → Fin 3 :=
  fun i j ↦ if i ≠ 2 ∧ j ≠ 2 then i + j else 0

/-- Definitional unfolding of `ryserGoodSubrectFinThree`. -/
lemma ryserGoodSubrectFinThree_def :
    ryserGoodSubrectFinThree = fun i j ↦ if i ≠ 2 ∧ j ≠ 2 then i + j else 0 := rfl

/-- Evaluating `ryserGoodSubrectFinThree` at `(i, j)` returns `i + j` on `{0, 1} ×ˢ {0, 1}` and `0`
elsewhere. -/
@[simp, grind =]
lemma ryserGoodSubrectFinThree_apply (i j : Fin 3) :
    ryserGoodSubrectFinThree i j = if i ≠ 2 ∧ j ≠ 2 then i + j else 0 := rfl

/-- `ryserGoodSubrectFinThree` is a valid Latin subrectangle on `{0, 1} ×ˢ {0, 1}`. -/
theorem isSubrectLatin_ryserGoodSubrectFinThree :
    IsSubrectLatin ({0, 1} : Finset (Fin 3)) {0, 1} ryserGoodSubrectFinThree := by
  rw [isSubrectLatin_iff]
  decide

/-- Symbol occurrence counts of `0`, `1`, and `2` in `ryserGoodSubrectFinThree` on
`{0, 1} ×ˢ {0, 1}` are `1`, `2`, and `1` respectively (all `≥ 2 + 2 - 3 = 1`). -/
theorem subrectSymbolCount_ryserGoodSubrectFinThree :
    subrectSymbolCount ({0, 1} : Finset (Fin 3)) {0, 1} ryserGoodSubrectFinThree 0 = 1 ∧
      subrectSymbolCount ({0, 1} : Finset (Fin 3)) {0, 1} ryserGoodSubrectFinThree 1 = 2 ∧
      subrectSymbolCount ({0, 1} : Finset (Fin 3)) {0, 1} ryserGoodSubrectFinThree 2 = 1 := by
  decide

/-- The cyclic addition Latin square `LatinSquare.add (Fin 3)` extends `ryserGoodSubrectFinThree`
on `{0, 1} ×ˢ {0, 1}`. -/
theorem add_extends_ryserGoodSubrectFinThree :
    ∀ r ∈ ({0, 1} : Finset (Fin 3)), ∀ c ∈ ({0, 1} : Finset (Fin 3)),
      LatinSquare.add (Fin 3) r c = ryserGoodSubrectFinThree r c := by
  intro r hr c hc
  rw [LatinSquare.add_apply, ryserGoodSubrectFinThree_apply]
  revert r c hr hc
  decide

/-- `ryserGoodSubrectFinThree` extends to a bundled `LatinSquare (Fin 3)`. -/
theorem exists_latinSquare_extending_ryserGoodSubrectFinThree :
    ∃ L : LatinSquare (Fin 3),
      ∀ r ∈ ({0, 1} : Finset (Fin 3)), ∀ c ∈ ({0, 1} : Finset (Fin 3)),
        L r c = ryserGoodSubrectFinThree r c :=
  ⟨LatinSquare.add (Fin 3), add_extends_ryserGoodSubrectFinThree⟩

/-- Positive and negative witnesses for `IsSubrectLatin` on `{0, 1} ×ˢ {0, 1}` in `Fin 3`. -/
theorem exists_isSubrectLatin_and_not_finThree :
    (∃ M : Fin 3 → Fin 3 → Fin 3, IsSubrectLatin {0, 1} {0, 1} M) ∧
      ∃ M : Fin 3 → Fin 3 → Fin 3, ¬ IsSubrectLatin {0, 1} {0, 1} M :=
  ⟨⟨ryserGoodSubrectFinThree, isSubrectLatin_ryserGoodSubrectFinThree⟩,
    ⟨fun _ _ ↦ 0, fun h ↦
      Fin.zero_ne_one
        (h.eq_of_row_eq (r := 0) (c₁ := 0) (c₂ := 1) (by decide) (by decide) (by decide) rfl)⟩⟩

/-- Concrete `3`-cell non-rectangular partial Latin square on `Fin 3` with filled entries
`(0, 0) ↦ some 0`, `(0, 1) ↦ some 1`, and `(1, 2) ↦ some 2`. -/
def evansSharpPartialFinThree : Fin 3 → Fin 3 → Option (Fin 3) :=
  fun r c ↦ if r = 0 ∧ c = 0 then some 0
    else if r = 0 ∧ c = 1 then some 1 else if r = 1 ∧ c = 2 then some 2 else none

/-- Definitional unfolding of `evansSharpPartialFinThree`. -/
lemma evansSharpPartialFinThree_def :
    evansSharpPartialFinThree = fun r c ↦ if r = 0 ∧ c = 0 then some 0
      else if r = 0 ∧ c = 1 then some 1 else if r = 1 ∧ c = 2 then some 2 else none := rfl

/-- Evaluating `evansSharpPartialFinThree` at `(r, c)`. -/
@[simp, grind =]
lemma evansSharpPartialFinThree_apply (r c : Fin 3) :
    evansSharpPartialFinThree r c = if r = 0 ∧ c = 0 then some 0
      else if r = 0 ∧ c = 1 then some 1 else if r = 1 ∧ c = 2 then some 2 else none := rfl

/-- `evansSharpPartialFinThree` is a valid partial Latin square on `Fin 3`. -/
theorem isPartialLatinSquare_evansSharpPartialFinThree :
    IsPartialLatinSquare evansSharpPartialFinThree := by
  rw [isPartialLatinSquare_iff]
  decide

/-- `evansSharpPartialFinThree` has `3` filled cells (`n = 3` on `Fin 3`). -/
theorem card_filled_evansSharpPartialFinThree :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p ↦ (evansSharpPartialFinThree p.1 p.2).isSome)).card = 3 := by
  decide

/-- Despite having only `3` filled cells and no row or column conflicts,
`evansSharpPartialFinThree` admits no completion to a `LatinSquare (Fin 3)`. -/
theorem not_exists_latinSquare_partialExtends_evansSharpPartialFinThree :
    ¬ ∃ L : LatinSquare (Fin 3), PartialExtends evansSharpPartialFinThree L := by
  rintro ⟨L, hL⟩
  rw [partialExtends_iff] at hL
  have h00 : L 0 0 = 0 := hL 0 0 0 (by decide)
  have h01 : L 0 1 = 1 := hL 0 1 1 (by decide)
  have h12 : L 1 2 = 2 := hL 1 2 2 (by decide)
  match h02 : L 0 2 with
  | 0 =>
    have hcol : (2 : Fin 3) = 0 := L.row_injective 0 (h02.trans h00.symm)
    revert hcol; decide
  | 1 =>
    have hcol : (2 : Fin 3) = 1 := L.row_injective 0 (h02.trans h01.symm)
    revert hcol; decide
  | 2 =>
    have hrow : (0 : Fin 3) = 1 := L.col_injective 2 (h02.trans h12.symm)
    revert hrow; decide

end FinThreeWitnesses
