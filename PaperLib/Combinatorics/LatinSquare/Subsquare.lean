module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import PaperLib.Combinatorics.LatinSquare.Order5
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subsquares, Intercalate Counts, Prolongation, and Paratopy of Latin Squares

This module develops four reusable topics in the combinatorial theory of Latin squares:

1. **Subsquares and restriction**: `LatinSquare.IsSubsquare`, `LatinSquare.isSubsquare_finset_iff`,
   `LatinSquare.restrictSubsquare`, and uniqueness of defining/critical set restrictions
   (`LatinSquare.IsDefiningSet.restrict_subsquare`,
   `LatinSquare.IsCriticalSet.restrict_subsquare_unique`).
2. **Intercalates and extremal counts**: `LatinSquare.IsIntercalateAt`, `LatinSquare.intercalates`,
   `LatinSquare.intercalateCount`, `LatinSquare.maxIntercalateCount`, the 4-to-1 quadruple identity
   `LatinSquare.four_mul_intercalateCount_eq_card`, isotopy and parastrophy invariance, the
   Heinrich–Wallis product bounds (`LatinSquare.intercalateCount_prod_ge`,
   `LatinSquare.maxIntercalateCount_mul_ge`), and the elementary abelian `2`-group count
   `LatinSquare.intercalateCount_add_fin_zmodTwo`.
3. **Prolongation along a transversal**: `LatinSquare.prolong` on `Option α`.
4. **Paratopy (main classes)**: `LatinSquare.Paratopic`, `LatinSquare.paratopic_equivalence`, and
   `LatinSquare.Paratopic.intercalateCount_eq`.

All proofs rely solely on standard Lean axioms.

## References

* Béla Jónás, *Distribution of rooks on a chess-board representing a Latin square partitioned by
  a subsystem*, arXiv:2208.04113 (2022) (source licensed under CC BY 4.0).
-/

namespace LatinSquare

public section

/-! ### Subsquares, restriction, and defining sets -/

section Subsquare

variable {α β : Type*}

/-- A triple `(R, C, S)` of row, column, and symbol subsets is a subsquare of `L` when `L` maps
`R × C` into `S`, every symbol in `S` occurs in every row of `R` within `C`, and every symbol in
`S` occurs in every column of `C` within `R`. -/
def IsSubsquare (L : LatinSquare α) (R C S : Set α) : Prop :=
  (∀ r ∈ R, ∀ c ∈ C, L r c ∈ S) ∧
    (∀ r ∈ R, ∀ s ∈ S, ∃ c ∈ C, L r c = s) ∧
    (∀ c ∈ C, ∀ s ∈ S, ∃ r ∈ R, L r c = s)

/-- Definitional unfolding of `LatinSquare.IsSubsquare`. -/
lemma isSubsquare_def (L : LatinSquare α) (R C S : Set α) :
    L.IsSubsquare R C S = ((∀ r ∈ R, ∀ c ∈ C, L r c ∈ S) ∧
      (∀ r ∈ R, ∀ s ∈ S, ∃ c ∈ C, L r c = s) ∧
      (∀ c ∈ C, ∀ s ∈ S, ∃ r ∈ R, L r c = s)) := by rfl

/-- Characterization of `L.IsSubsquare R C S` by closure and row/column surjectivity onto `S`. -/
@[simp] lemma isSubsquare_iff {L : LatinSquare α} {R C S : Set α} :
    L.IsSubsquare R C S ↔ (∀ r ∈ R, ∀ c ∈ C, L r c ∈ S) ∧
      (∀ r ∈ R, ∀ s ∈ S, ∃ c ∈ C, L r c = s) ∧
      (∀ c ∈ C, ∀ s ∈ S, ∃ r ∈ R, L r c = s) := Iff.rfl

/-- Finite subsets `R`, `C`, `S` of equal cardinality with `L (R × C) ⊆ S` form a subsquare. -/
theorem isSubsquare_of_finset_card {L : LatinSquare α} {R C S : Finset α}
    (hmem : ∀ r ∈ R, ∀ c ∈ C, L r c ∈ S) (hRS : R.card = S.card) (hCS : C.card = S.card) :
    L.IsSubsquare (R : Set α) (C : Set α) (S : Set α) := by
  classical
  refine isSubsquare_iff.mpr ⟨fun r hr c hc ↦ hmem r hr c hc, fun r hr s hs ↦ ?_,
    fun c hc s hs ↦ ?_⟩
  · have hsub : C.image (L r) ⊆ S := Finset.image_subset_iff.mpr fun c hc ↦ hmem r hr c hc
    have hcard : (C.image (L r)).card = S.card := by
      rw [Finset.card_image_of_injective _ (L.row_injective r), hCS]
    exact Finset.mem_image.mp ((Finset.eq_of_subset_of_card_le hsub hcard.ge).symm ▸ hs)
  · have hsub : R.image (fun r ↦ L r c) ⊆ S :=
      Finset.image_subset_iff.mpr fun r hr ↦ hmem r hr c hc
    have hcard : (R.image (fun r ↦ L r c)).card = S.card := by
      rw [Finset.card_image_of_injective _ (L.col_injective c), hRS]
    exact Finset.mem_image.mp ((Finset.eq_of_subset_of_card_le hsub hcard.ge).symm ▸ hs)

/-- For nonempty finsets `R` and `C`, `(R, C, S)` is a subsquare of `L` iff `L` maps `R × C` into
`S` and `R.card = S.card` and `C.card = S.card`. -/
theorem isSubsquare_finset_iff {L : LatinSquare α} {R C S : Finset α}
    (hR : R.Nonempty) (hC : C.Nonempty) :
    L.IsSubsquare (R : Set α) (C : Set α) (S : Set α) ↔
      (∀ r ∈ R, ∀ c ∈ C, L r c ∈ S) ∧ R.card = S.card ∧ C.card = S.card := by
  classical
  refine ⟨fun hSub ↦ ?_, fun ⟨hmem, hRS, hCS⟩ ↦ isSubsquare_of_finset_card hmem hRS hCS⟩
  rcases isSubsquare_iff.mp hSub with ⟨h1, h2, h3⟩
  rcases hC with ⟨c₀, hc₀⟩; rcases hR with ⟨r₀, hr₀⟩
  have hReq : R.image (fun r ↦ L r c₀) = S := Finset.ext fun s ↦ by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨r, hr, hL⟩ ↦ hL ▸ h1 r hr c₀ hc₀, fun hs ↦ h3 c₀ hc₀ s hs⟩
  have hCeq : C.image (L r₀) = S := Finset.ext fun s ↦ by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨c, hc, hL⟩ ↦ hL ▸ h1 r₀ hr₀ c hc, fun hs ↦ h2 r₀ hr₀ s hs⟩
  exact ⟨fun r hr c hc ↦ h1 r hr c hc,
    by rw [← hReq, Finset.card_image_of_injective _ (L.col_injective c₀)],
    by rw [← hCeq, Finset.card_image_of_injective _ (L.row_injective r₀)]⟩

/-- Restriction of a Latin square `L` to a subsquare `(R, C, S)` along bijections `eR : β ≃ R`,
`eC : β ≃ C`, and `eS : β ≃ S`. -/
def restrictSubsquare {L : LatinSquare α} {R C S : Set α}
    (hSub : L.IsSubsquare R C S) (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) : LatinSquare β where
  toFun i j := eS.symm ⟨L (eR i) (eC j), (isSubsquare_iff.mp hSub).1 _ (eR i).property _
      (eC j).property⟩
  row_bijective i := ⟨fun _ _ h ↦ eC.injective (Subtype.ext (L.row_injective (eR i)
      (congrArg Subtype.val (eS.symm.injective h)))), fun k ↦ by
    obtain ⟨c, hc, hL⟩ := (isSubsquare_iff.mp hSub).2.1 _ (eR i).property _ (eS k).property
    refine ⟨eC.symm ⟨c, hc⟩, eS.injective ?_⟩
    rw [Equiv.apply_symm_apply]; exact Subtype.ext (by simpa using hL)⟩
  col_bijective j := ⟨fun _ _ h ↦ eR.injective (Subtype.ext (L.col_injective (eC j)
      (congrArg Subtype.val (eS.symm.injective h)))), fun k ↦ by
    obtain ⟨r, hr, hL⟩ := (isSubsquare_iff.mp hSub).2.2 _ (eC j).property _ (eS k).property
    refine ⟨eR.symm ⟨r, hr⟩, eS.injective ?_⟩
    rw [Equiv.apply_symm_apply]; exact Subtype.ext (by simpa using hL)⟩

/-- Definitional unfolding of `LatinSquare.restrictSubsquare`. -/
lemma restrictSubsquare_def {L : LatinSquare α} {R C S : Set α}
    (hSub : L.IsSubsquare R C S) (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) :
    (restrictSubsquare hSub eR eC eS : β → β → β) =
      fun i j ↦ eS.symm ⟨L (eR i) (eC j), (isSubsquare_iff.mp hSub).1 _ (eR i).property _
          (eC j).property⟩ := by
  rfl

/-- Evaluating `restrictSubsquare hSub eR eC eS` at `(i, j)`. -/
@[simp, grind =] lemma restrictSubsquare_apply {L : LatinSquare α} {R C S : Set α}
    (hSub : L.IsSubsquare R C S) (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) (i j : β) :
    restrictSubsquare hSub eR eC eS i j =
      eS.symm ⟨L (eR i) (eC j), (isSubsquare_iff.mp hSub).1 _ (eR i).property _
          (eC j).property⟩ := by rfl

/-- Applying `eS` to an entry of `restrictSubsquare hSub eR eC eS` recovers `L (eR i) (eC j)`. -/
lemma val_eS_restrictSubsquare {L : LatinSquare α} {R C S : Set α}
    (hSub : L.IsSubsquare R C S) (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) (i j : β) :
    (eS (restrictSubsquare hSub eR eC eS i j) : α) = L (eR i) (eC j) := by
  simp [restrictSubsquare_apply]

private noncomputable def replaceSubsquareFun {L : LatinSquare α} {R C S : Set α}
    (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) (M : LatinSquare β) (r c : α) : α := by
  classical
  exact if h : r ∈ R ∧ c ∈ C then (eS (M (eR.symm ⟨r, h.1⟩) (eC.symm ⟨c, h.2⟩)) : α) else L r c

private lemma replaceSubsquareFun_row_bijective {L : LatinSquare α} {R C S : Set α}
    (hSub : L.IsSubsquare R C S) (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) (M : LatinSquare β)
    (r : α) : Function.Bijective (replaceSubsquareFun (L := L) eR eC eS M r) := by
  classical
  rcases isSubsquare_iff.mp hSub with ⟨h1, h2, _⟩
  by_cases hr : r ∈ R
  · refine ⟨fun c₁ c₂ h ↦ ?_, fun s ↦ ?_⟩
    · simp only [replaceSubsquareFun, hr, true_and] at h
      by_cases hc₁ : c₁ ∈ C <;> by_cases hc₂ : c₂ ∈ C <;> simp only [hc₁, hc₂, ↓reduceDIte] at h
      · exact congrArg Subtype.val
          (eC.symm.injective (M.row_injective (eR.symm ⟨r, hr⟩) (eS.injective (Subtype.ext h))))
      · obtain ⟨c', hc', hL⟩ := h2 r hr (L r c₂) (h ▸ (eS _).property)
        exact (hc₂ (L.row_injective r hL ▸ hc')).elim
      · obtain ⟨c', hc', hL⟩ := h2 r hr (L r c₁) (h.symm ▸ (eS _).property)
        exact (hc₁ (L.row_injective r hL ▸ hc')).elim
      · exact L.row_injective r h
    · by_cases hs : s ∈ S
      · obtain ⟨j, hj⟩ := M.row_surjective (eR.symm ⟨r, hr⟩) (eS.symm ⟨s, hs⟩)
        exact ⟨(eC j : α), by simp only [replaceSubsquareFun, hr,
            (eC j).property, and_self, ↓reduceDIte,
          Subtype.coe_eta, Equiv.symm_apply_apply, hj, Equiv.apply_symm_apply]⟩
      · have hc : L.ldiv r s ∉ C := fun hmem ↦ hs (L.apply_ldiv r s ▸ h1 r hr _ hmem)
        exact ⟨L.ldiv r s, by simp only [replaceSubsquareFun, hr, hc, and_false, ↓reduceDIte,
          L.apply_ldiv]⟩
  · have heq : replaceSubsquareFun (L := L) eR eC eS M r = L r :=
      funext fun c ↦ by simp [replaceSubsquareFun, hr]
    rw [heq]; exact L.row_bijective r

private lemma replaceSubsquareFun_col_bijective {L : LatinSquare α} {R C S : Set α}
    (hSub : L.IsSubsquare R C S) (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) (M : LatinSquare β)
    (c : α) : Function.Bijective (fun r ↦ replaceSubsquareFun (L := L) eR eC eS M r c) := by
  rcases isSubsquare_iff.mp hSub with ⟨h1, h2, h3⟩
  have hSubT : L.transpose.IsSubsquare C R S :=
    isSubsquare_iff.mpr ⟨fun c hc r hr ↦ h1 r hr c hc, h3, h2⟩
  have hfun : (fun r ↦ replaceSubsquareFun (L := L) eR eC eS M r c) =
      replaceSubsquareFun (L := L.transpose) eC eR eS M.transpose c := by
    classical funext r; simp only [replaceSubsquareFun, transpose_apply, and_comm]
  rw [hfun]; exact replaceSubsquareFun_row_bijective hSubT eC eR eS M.transpose c

/-- If `P` is a defining set for `L` and `(R, C, S)` is a subsquare of `L`, then any Latin square
`M` on `β` agreeing with `restrictSubsquare hSub eR eC eS` on all filled cells of `P` inside
`R × C` equals `restrictSubsquare hSub eR eC eS`. -/
theorem IsDefiningSet.restrict_subsquare {P : α → α → Option α}
    {L : LatinSquare α} {R C S : Set α} (hP : IsDefiningSet P L) (hSub : L.IsSubsquare R C S)
    (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) {M : LatinSquare β}
    (hagree : ∀ i j : β, (P (eR i) (eC j)).isSome →
      M i j = restrictSubsquare hSub eR eC eS i j) :
    M = restrictSubsquare hSub eR eC eS := by
  classical
  let L' : LatinSquare α := ⟨replaceSubsquareFun (L := L) eR eC eS M,
    replaceSubsquareFun_row_bijective hSub eR eC eS M,
    replaceSubsquareFun_col_bijective hSub eR eC eS M⟩
  have hExt : PartialExtends P L' := partialExtends_iff.mpr fun r c s hPrc ↦ by
    change replaceSubsquareFun (L := L) eR eC eS M r c = s
    by_cases hrc : r ∈ R ∧ c ∈ C
    · let i := eR.symm ⟨r, hrc.1⟩; let j := eC.symm ⟨c, hrc.2⟩
      have hi : (eR i : α) = r := congrArg Subtype.val (eR.apply_symm_apply ⟨r, hrc.1⟩)
      have hj : (eC j : α) = c := congrArg Subtype.val (eC.apply_symm_apply ⟨c, hrc.2⟩)
      have hMij := hagree i j (by rw [hi, hj, hPrc]; rfl)
      simp only [replaceSubsquareFun, hrc]
      change (eS (M i j) : α) = s
      rw [hMij, val_eS_restrictSubsquare, hi, hj]
      exact (partialExtends_iff.mp hP.2.1) r c s hPrc
    · simp only [replaceSubsquareFun, hrc]
      exact (partialExtends_iff.mp hP.2.1) r c s hPrc
  have hEq : L' = L := hP.2.2 L' hExt
  ext i j
  have hL' : L' (eR i) (eC j) = (eS (M i j) : α) := by
    change replaceSubsquareFun (L := L) eR eC eS M (eR i) (eC j) = _
    simp [replaceSubsquareFun, (eR i).property, (eC j).property]
  exact eS.injective (Subtype.ext (by
    rw [← hL', val_eS_restrictSubsquare]
    exact congrFun (congrFun (congrArg LatinSquare.toFun hEq) (eR i)) (eC j)))

/-- Corollary of `IsDefiningSet.restrict_subsquare` for a critical set `P` of `L`. -/
theorem IsCriticalSet.restrict_subsquare_unique [DecidableEq α] {P : α → α → Option α}
    {L : LatinSquare α} {R C S : Set α} (hP : IsCriticalSet P L) (hSub : L.IsSubsquare R C S)
    (eR : β ≃ R) (eC : β ≃ C) (eS : β ≃ S) {M : LatinSquare β}
    (hagree : ∀ i j : β, (P (eR i) (eC j)).isSome →
      M i j = restrictSubsquare hSub eR eC eS i j) :
    M = restrictSubsquare hSub eR eC eS :=
  hP.isDefiningSet.restrict_subsquare hSub eR eC eS hagree

end Subsquare

/-! ### Intercalates, `I(L)`, and `I(n)` -/

section Intercalate

variable {α β : Type*}

/-- `L.IsIntercalateAt r₁ r₂ c₁ c₂` holds when distinct rows `r₁ ≠ r₂` and distinct columns
`c₁ ≠ c₂` form a `2 × 2` subsquare (intercalate) of `L`. -/
def IsIntercalateAt (L : LatinSquare α) (r₁ r₂ c₁ c₂ : α) : Prop :=
  r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ L r₁ c₁ = L r₂ c₂ ∧ L r₁ c₂ = L r₂ c₁

/-- Definitional unfolding of `LatinSquare.IsIntercalateAt`. -/
lemma isIntercalateAt_def (L : LatinSquare α) (r₁ r₂ c₁ c₂ : α) :
    L.IsIntercalateAt r₁ r₂ c₁ c₂ =
      (r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ L r₁ c₁ = L r₂ c₂ ∧ L r₁ c₂ = L r₂ c₁) := by rfl

/-- Characterization of `L.IsIntercalateAt r₁ r₂ c₁ c₂`. -/
@[simp, grind =] lemma isIntercalateAt_iff {L : LatinSquare α} {r₁ r₂ c₁ c₂ : α} :
    L.IsIntercalateAt r₁ r₂ c₁ c₂ ↔
      r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ L r₁ c₁ = L r₂ c₂ ∧ L r₁ c₂ = L r₂ c₁ := Iff.rfl

/-- Decidability of `LatinSquare.IsIntercalateAt` for types with decidable equality. -/
instance instDecidableIsIntercalateAt [DecidableEq α] (L : LatinSquare α) (r₁ r₂ c₁ c₂ : α) :
    Decidable (L.IsIntercalateAt r₁ r₂ c₁ c₂) :=
  decidable_of_iff (r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧ L r₁ c₁ = L r₂ c₂ ∧ L r₁ c₂ = L r₂ c₁)
    isIntercalateAt_iff.symm

/-- `L.HasIntercalate` holds if and only if there exists an intercalate quadruple in `L`. -/
theorem hasIntercalate_iff_exists_isIntercalateAt {L : LatinSquare α} :
    L.HasIntercalate ↔ ∃ r₁ r₂ c₁ c₂ : α, L.IsIntercalateAt r₁ r₂ c₁ c₂ := by
  rw [hasIntercalate_iff]; rfl

/-- Every intercalate quadruple forms a `2 × 2` subsquare of `L`. -/
theorem IsIntercalateAt.isSubsquare {L : LatinSquare α} {r₁ r₂ c₁ c₂ : α}
    (h : L.IsIntercalateAt r₁ r₂ c₁ c₂) :
    L.IsSubsquare {r₁, r₂} {c₁, c₂} {L r₁ c₁, L r₁ c₂} := by
  rcases isIntercalateAt_iff.mp h with ⟨_, _, h1, h2⟩
  refine isSubsquare_iff.mpr ⟨by rintro r (rfl | rfl) c (rfl | rfl) <;> simp [h1, h2],
    fun r hr s hs ↦ ?_, fun c hc s hs ↦ ?_⟩
  · rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    exacts [⟨c₁, by simp, rfl⟩, ⟨c₂, by simp, rfl⟩, ⟨c₂, by simp, h1.symm⟩, ⟨c₁, by simp, h2.symm⟩]
  · rcases hc with rfl | rfl <;> rcases hs with rfl | rfl
    exacts [⟨r₁, by simp, rfl⟩, ⟨r₂, by simp, h2.symm⟩, ⟨r₂, by simp, h1.symm⟩, ⟨r₁, by simp, rfl⟩]

/-- The finset of intercalates of a finite Latin square `L`, each represented by its 4-cell set
`{(r₁, c₁), (r₁, c₂), (r₂, c₁), (r₂, c₂)}`. -/
def intercalates [Fintype α] [DecidableEq α] (L : LatinSquare α) : Finset (Finset (α × α)) :=
  (Finset.univ.filter fun q : (α × α) × (α × α) ↦
      L.IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2).image
    fun q ↦ {(q.1.1, q.2.1), (q.1.1, q.2.2), (q.1.2, q.2.1), (q.1.2, q.2.2)}

/-- Definitional unfolding of `LatinSquare.intercalates`. -/
lemma intercalates_def [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.intercalates =
      (Finset.univ.filter fun q : (α × α) × (α × α) ↦
          L.IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2).image
        fun q ↦ {(q.1.1, q.2.1), (q.1.1, q.2.2), (q.1.2, q.2.1), (q.1.2, q.2.2)} := by rfl

/-- Membership in `L.intercalates`. -/
@[simp] lemma mem_intercalates_iff [Fintype α] [DecidableEq α] {L : LatinSquare α}
    {A : Finset (α × α)} :
    A ∈ L.intercalates ↔
      ∃ r₁ r₂ c₁ c₂ : α, L.IsIntercalateAt r₁ r₂ c₁ c₂ ∧
        A = {(r₁, c₁), (r₁, c₂), (r₂, c₁), (r₂, c₂)} := by
  rw [intercalates_def, Finset.mem_image]
  exact ⟨fun ⟨⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩, hq, hA⟩ ↦
      ⟨r₁, r₂, c₁, c₂, (Finset.mem_filter.mp hq).2, hA.symm⟩,
    fun ⟨r₁, r₂, c₁, c₂, h, hA⟩ ↦
      ⟨((r₁, r₂), (c₁, c₂)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hA.symm⟩⟩

/-- The number `I(L)` of intercalates in a finite Latin square `L`. -/
def intercalateCount [Fintype α] [DecidableEq α] (L : LatinSquare α) : ℕ := L.intercalates.card

/-- Definitional unfolding of `LatinSquare.intercalateCount`. -/
lemma intercalateCount_def [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.intercalateCount = L.intercalates.card := by rfl

/-- The maximum number `I(n)` of intercalates among all Latin squares of order `n`. -/
noncomputable def maxIntercalateCount (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ L : LatinSquare (Fin n), L.intercalateCount = k}

/-- Definitional unfolding of `LatinSquare.maxIntercalateCount`. -/
lemma maxIntercalateCount_def (n : ℕ) :
    maxIntercalateCount n =
      sSup {k : ℕ | ∃ L : LatinSquare (Fin n), L.intercalateCount = k} := by rfl

private lemma pair_eq_of_insert_eq [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [(hab rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (hab rfl).elim]

/-- Every intercalate arises from exactly `4` ordered quadruples `(r₁, r₂, c₁, c₂)`, so
`4 * L.intercalateCount` equals the cardinality of the set of ordered intercalate quadruples. -/
theorem four_mul_intercalateCount_eq_card [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    4 * L.intercalateCount =
      (Finset.univ.filter fun q : (α × α) × (α × α) ↦
        L.IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2).card := by
  let Q : Finset ((α × α) × (α × α)) :=
    Finset.univ.filter fun q ↦ L.IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2
  let f : ((α × α) × (α × α)) → Finset (α × α) :=
    fun q ↦ {(q.1.1, q.2.1), (q.1.1, q.2.2), (q.1.2, q.2.1), (q.1.2, q.2.2)}
  have hfiber : ∀ A ∈ Q.image f, (Q.filter fun q ↦ f q = A).card = 4 := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩, hq₀, rfl⟩
    rcases isIntercalateAt_iff.mp (Finset.mem_filter.mp hq₀).2 with ⟨hr, hc, h1, h2⟩
    have hset : (Q.filter fun q ↦ f q = f ((r₁, r₂), (c₁, c₂))) =
        {((r₁, r₂), (c₁, c₂)), ((r₁, r₂), (c₂, c₁)),
          ((r₂, r₁), (c₁, c₂)), ((r₂, r₁), (c₂, c₁))} := by
      ext ⟨⟨r₁', r₂'⟩, ⟨c₁', c₂'⟩⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Q]
      constructor
      · rintro ⟨⟨_, hI'⟩, hfeq⟩
        rcases isIntercalateAt_iff.mp hI' with ⟨hr', hc', _, _⟩
        have hfst : ({r₁', r₂'} : Finset α) = {r₁, r₂} := by
          simpa [f, Finset.image_insert, Finset.image_singleton, Finset.insert_idem] using
            congrArg (Finset.image Prod.fst) hfeq
        have hsnd : ({c₁', c₂'} : Finset α) = {c₁, c₂} := by
          simpa [f, Finset.image_insert, Finset.image_singleton, Finset.insert_idem] using
            congrArg (Finset.image Prod.snd) hfeq
        rcases pair_eq_of_insert_eq hr' hfst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases pair_eq_of_insert_eq hc' hsnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
      · have hfe : ∀ {x₁ x₂ y₁ y₂ : α × α},
            ({x₁, x₂, y₁, y₂} : Finset _) = {x₂, x₁, y₂, y₁} := fun {_ _ _ _} ↦
          Finset.ext fun _ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hfr : ∀ {x₁ x₂ y₁ y₂ : α × α},
            ({x₁, x₂, y₁, y₂} : Finset _) = {y₁, y₂, x₁, x₂} := fun {_ _ _ _} ↦
          Finset.ext fun _ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
          ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
        · exact ⟨⟨Finset.mem_univ _, isIntercalateAt_iff.mpr ⟨hr, hc, h1, h2⟩⟩, rfl⟩
        · exact ⟨⟨Finset.mem_univ _, isIntercalateAt_iff.mpr ⟨hr, hc.symm, h2, h1⟩⟩, hfe⟩
        · exact ⟨⟨Finset.mem_univ _, isIntercalateAt_iff.mpr ⟨hr.symm, hc, h2.symm, h1.symm⟩⟩, hfr⟩
        · exact ⟨⟨Finset.mem_univ _, isIntercalateAt_iff.mpr ⟨hr.symm, hc.symm, h1.symm, h2.symm⟩⟩,
            hfe.trans hfr⟩
    rw [hset]; simp [Finset.card_insert_of_notMem, hr, hr.symm, hc, hc.symm]
  rw [intercalateCount_def, intercalates_def]
  change 4 * (Q.image f).card = Q.card
  rw [Finset.card_eq_sum_card_image f Q, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- A finite Latin square has strictly positive intercalate count iff it has an intercalate. -/
theorem intercalateCount_pos_iff_hasIntercalate [Fintype α] [DecidableEq α] {L : LatinSquare α} :
    0 < L.intercalateCount ↔ L.HasIntercalate := by
  rw [intercalateCount_def, Finset.card_pos, hasIntercalate_iff_exists_isIntercalateAt]
  exact ⟨fun ⟨_, hA⟩ ↦ by
      rcases mem_intercalates_iff.mp hA with ⟨r₁, r₂, c₁, c₂, h, _⟩; exact ⟨r₁, r₂, c₁, c₂, h⟩,
    fun ⟨r₁, r₂, c₁, c₂, h⟩ ↦ ⟨_, mem_intercalates_iff.mpr ⟨r₁, r₂, c₁, c₂, h, rfl⟩⟩⟩

/-- Isotopic Latin squares have the same intercalate count. -/
theorem Isotopism.intercalateCount_eq [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) :
    L₁.intercalateCount = L₂.intercalateCount := by
  have h4 : 4 * L₁.intercalateCount = 4 * L₂.intercalateCount := by
    rw [four_mul_intercalateCount_eq_card, four_mul_intercalateCount_eq_card]
    refine Finset.card_nbij'
      (fun q ↦ ((φ.rowEquiv q.1.1, φ.rowEquiv q.1.2), (φ.colEquiv q.2.1, φ.colEquiv q.2.2)))
      (fun q ↦ ((φ.rowEquiv.symm q.1.1, φ.rowEquiv.symm q.1.2),
        (φ.colEquiv.symm q.2.1, φ.colEquiv.symm q.2.2)))
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq ↦ by
        rcases isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2 with ⟨hr, hc, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIntercalateAt_iff.mpr
          ⟨fun h ↦ hr (φ.rowEquiv.injective h), fun h ↦ hc (φ.colEquiv.injective h),
            by rw [← φ.map_apply, ← φ.map_apply, h1], by rw [← φ.map_apply, ← φ.map_apply, h2]⟩⟩)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq ↦ by
        rcases isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2 with ⟨hr, hc, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIntercalateAt_iff.mpr
          ⟨fun h ↦ hr (φ.rowEquiv.symm.injective h), fun h ↦ hc (φ.colEquiv.symm.injective h),
            φ.symEquiv.injective (by simpa [φ.map_apply] using h1),
            φ.symEquiv.injective (by simpa [φ.map_apply] using h2)⟩⟩)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ by simp) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ by simp)
  omega

/-- Isotopy preserves `intercalateCount`. -/
theorem Isotopic.intercalateCount_eq [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (h : L₁.Isotopic L₂) :
    L₁.intercalateCount = L₂.intercalateCount := h.elim Isotopism.intercalateCount_eq

private lemma transpose_intercalateCount [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.transpose.intercalateCount = L.intercalateCount := by
  have h4 : 4 * L.transpose.intercalateCount = 4 * L.intercalateCount := by
    rw [four_mul_intercalateCount_eq_card, four_mul_intercalateCount_eq_card]
    refine Finset.card_nbij' (fun q ↦ (q.2, q.1)) (fun q ↦ (q.2, q.1))
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq ↦ by
        rcases isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2 with ⟨hr, hc, h1, h2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isIntercalateAt_iff.mpr ⟨hc, hr, h1, h2.symm⟩⟩)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq ↦ by
        rcases isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2 with ⟨hr, hc, h1, h2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isIntercalateAt_iff.mpr ⟨hc, hr, h1, h2.symm⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  omega

private lemma parastrophy_swap_one_two_intercalateCount [Fintype α] [DecidableEq α]
    (L : LatinSquare α) :
    (parastrophy (Equiv.swap 1 2) L).intercalateCount = L.intercalateCount := by
  let M := parastrophy (Equiv.swap 1 2) L
  have hM : ∀ i z, M i z = L.ldiv i z := parastrophy_swap_one_two_apply L
  have h4 : 4 * M.intercalateCount = 4 * L.intercalateCount := by
    rw [four_mul_intercalateCount_eq_card, four_mul_intercalateCount_eq_card]
    refine Finset.card_nbij' (fun q ↦ (q.1, (M q.1.1 q.2.1, M q.1.1 q.2.2)))
      (fun q ↦ (q.1, (L q.1.1 q.2.1, L q.1.1 q.2.2))) ?_ ?_
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ by simp [hM]) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ by simp [hM])
    · intro ⟨⟨r₁, r₂⟩, ⟨s₁, s₂⟩⟩ hq
      rcases isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2 with ⟨hr, hs, h1, h2⟩
      dsimp only at hr hs h1 h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIntercalateAt_iff.mpr
        ⟨hr, fun h ↦ hs (M.row_injective r₁ h),
          by dsimp only; rw [hM r₁, L.apply_ldiv, h2, hM, L.apply_ldiv],
          by dsimp only; rw [hM r₁, L.apply_ldiv, h1, hM, L.apply_ldiv]⟩⟩
    · intro ⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩ hq
      rcases isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2 with ⟨hr, hc, h1, h2⟩
      dsimp only at hr hc h1 h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIntercalateAt_iff.mpr
        ⟨hr, fun h ↦ hc (L.row_injective r₁ h),
          by dsimp only; rw [hM, hM, L.ldiv_apply, h2, L.ldiv_apply],
          by dsimp only; rw [hM, hM, L.ldiv_apply, h1, L.ldiv_apply]⟩⟩
  dsimp only [M] at h4; omega

/-- Every parastrophe (conjugate) of `L` has the same intercalate count as `L`. -/
theorem parastrophy_intercalateCount [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin 3))
    (L : LatinSquare α) : (parastrophy π L).intercalateCount = L.intercalateCount := by
  have hπ : π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨
      π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ π = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      π = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
    obtain ⟨a, ha⟩ : ∃ a, π 0 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, π 1 = b := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, π 2 = c := ⟨_, rfl⟩
    have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
      ⟨ha ▸ hb ▸ fun h ↦ absurd (π.injective h) (by decide),
       ha ▸ hc ▸ fun h ↦ absurd (π.injective h) (by decide),
       hb ▸ hc ▸ fun h ↦ absurd (π.injective h) (by decide)⟩
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals solve
      | simp at hne
      | (left; ext x; fin_cases x <;> simp [ha, hb, hc])
      | (right; left; ext x; fin_cases x <;> simp [ha, hb, hc, Equiv.swap_apply_def])
      | (right; right; left; ext x; fin_cases x <;> simp [ha, hb, hc, Equiv.swap_apply_def])
      | (right; right; right; left; ext x; fin_cases x <;> simp [ha, hb, hc, Equiv.swap_apply_def])
      | (right; right; right; right; left; ext x; fin_cases x <;>
          simp [ha, hb, hc, Equiv.swap_apply_def])
      | (right; right; right; right; right; ext x; fin_cases x <;>
          simp [ha, hb, hc, Equiv.swap_apply_def])
  rcases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [parastrophy_one, parastrophy_mul, parastrophy_swap_zero_one,
      transpose_intercalateCount, parastrophy_swap_one_two_intercalateCount]

private lemma bddAbove_intercalateCount_set (n : ℕ) :
    BddAbove {k : ℕ | ∃ L : LatinSquare (Fin n), L.intercalateCount = k} := by
  refine ⟨n ^ 4, fun k ⟨L, hk⟩ ↦ ?_⟩; subst hk
  have hle : L.intercalateCount ≤ 4 * L.intercalateCount := by omega
  rw [four_mul_intercalateCount_eq_card] at hle
  calc L.intercalateCount ≤ (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).card :=
        hle.trans (Finset.card_filter_le _ _)
    _ = n ^ 4 := by simp [pow_succ]; ring

/-- Every finite Latin square of order `n = Fintype.card α` has at most `maxIntercalateCount n`
intercalates. -/
theorem intercalateCount_le_maxIntercalateCount_card [Fintype α] [DecidableEq α]
    (L : LatinSquare α) : L.intercalateCount ≤ maxIntercalateCount (Fintype.card α) := by
  let e := Fintype.equivFin α
  let L' : LatinSquare (Fin (Fintype.card α)) := ⟨fun i j ↦ e (L (e.symm i) (e.symm j)),
    fun i ↦ e.bijective.comp ((L.row_bijective (e.symm i)).comp e.symm.bijective),
    fun j ↦ e.bijective.comp ((L.col_bijective (e.symm j)).comp e.symm.bijective)⟩
  rw [(⟨e, e, e, fun i j ↦ by simp [L']⟩ : Isotopism L L').intercalateCount_eq,
    maxIntercalateCount_def]
  exact le_csSup (bddAbove_intercalateCount_set _) ⟨L', rfl⟩

/-- The supremum `maxIntercalateCount n` is attained by some Latin square of order `n`. -/
theorem exists_latinSquare_intercalateCount_eq_maxIntercalateCount (n : ℕ) :
    ∃ L : LatinSquare (Fin n), L.intercalateCount = maxIntercalateCount n := by
  have hex : Nonempty (LatinSquare (Fin n)) := match n with
    | 0 => ⟨⟨fun i _ ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩⟩
    | m + 1 => ⟨LatinSquare.add (Fin (m + 1))⟩
  obtain ⟨L₀⟩ := hex
  have hne : {k : ℕ | ∃ L : LatinSquare (Fin n), L.intercalateCount = k}.Nonempty :=
    ⟨L₀.intercalateCount, L₀, rfl⟩
  rw [maxIntercalateCount_def]; exact Nat.sSup_mem hne (bddAbove_intercalateCount_set n)

/-- Heinrich–Wallis direct-product lower bound for intercalate counts:
`I(L₁) |β|² + I(L₂) |α|² + 4 I(L₁) I(L₂) ≤ I(L₁ × L₂)`. -/
theorem intercalateCount_prod_ge [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L₁ : LatinSquare α) (L₂ : LatinSquare β) :
    L₁.intercalateCount * (Fintype.card β) ^ 2 +
      L₂.intercalateCount * (Fintype.card α) ^ 2 +
      4 * L₁.intercalateCount * L₂.intercalateCount ≤ (L₁.prod L₂).intercalateCount := by
  let Q₁ := Finset.univ.filter fun q : (α × α) × (α × α) ↦
    L₁.IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2
  let Q₂ := Finset.univ.filter fun q : (β × β) × (β × β) ↦
    L₂.IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2
  let Q := Finset.univ.filter fun q : ((α × β) × (α × β)) × ((α × β) × (α × β)) ↦
    (L₁.prod L₂).IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2
  let fA : ((α × α) × (α × α)) × (β × β) → _ :=
    fun ⟨⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩, ⟨r, c⟩⟩ ↦ (((r₁, r), (r₂, r)), ((c₁, c), (c₂, c)))
  let fB : (α × α) × ((β × β) × (β × β)) → _ :=
    fun ⟨⟨r, c⟩, ⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩⟩ ↦ (((r, r₁), (r, r₂)), ((c, c₁), (c, c₂)))
  let fC : ((α × α) × (α × α)) × ((β × β) × (β × β)) → _ :=
    fun ⟨⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩, ⟨⟨r₁', r₂'⟩, ⟨c₁', c₂'⟩⟩⟩ ↦
      (((r₁, r₁'), (r₂, r₂')), ((c₁, c₁'), (c₂, c₂')))
  let A := (Q₁ ×ˢ (Finset.univ : Finset (β × β))).image fA
  let B := ((Finset.univ : Finset (α × α)) ×ˢ Q₂).image fB
  let C := (Q₁ ×ˢ Q₂).image fC
  have hsub : A ∪ B ∪ C ⊆ Q := fun q hq ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, isIntercalateAt_iff, Q, Q₁, Q₂, A, B, C, fA, fB, fC]
      at hq ⊢
    rcases hq with (⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, h1, rfl⟩ | ⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, h2, rfl⟩) |
        ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨h1, h2⟩, rfl⟩
    · exact ⟨fun h ↦ h1.1 (congrArg Prod.fst h), fun h ↦ h1.2.1 (congrArg Prod.fst h),
        by simp [h1.2.2.1], by simp [h1.2.2.2]⟩
    · exact ⟨fun h ↦ h2.1 (congrArg Prod.snd h), fun h ↦ h2.2.1 (congrArg Prod.snd h),
        by simp [h2.2.2.1], by simp [h2.2.2.2]⟩
    · exact ⟨fun h ↦ h1.1 (congrArg Prod.fst h), fun h ↦ h1.2.1 (congrArg Prod.fst h),
        by simp [h1.2.2.1, h2.2.2.1], by simp [h1.2.2.2, h2.2.2.2]⟩
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦ by
    rcases Finset.mem_image.mp hA with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, _, heq⟩
    simp only [fA, fB, Prod.mk.injEq] at heq
    exact (isIntercalateAt_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2).1
      (heq.1.1.1.symm.trans heq.1.2.1)
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun _ hA hC ↦ by
    rcases Finset.mem_image.mp hA with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, _, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, h2, heq⟩
    simp only [fA, fC, Prod.mk.injEq] at heq
    exact (isIntercalateAt_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2).1
      (heq.1.1.2.trans heq.1.2.2.symm)
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun _ hB hC ↦ by
    rcases Finset.mem_image.mp hB with ⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, _, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, h1, heq⟩
    simp only [fB, fC, Prod.mk.injEq] at heq
    exact (isIntercalateAt_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2).1
      (heq.1.1.1.trans heq.1.2.1.symm)
  have hfA : Function.Injective fA := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨r, c⟩⟩ ⟨⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩, ⟨r', c'⟩⟩ h; cases h; rfl
  have hfB : Function.Injective fB := by
    rintro ⟨⟨r, c⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ ⟨⟨r', c'⟩, ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩⟩ h; cases h; rfl
  have hfC : Function.Injective fC := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩⟩
      ⟨⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩, ⟨⟨c₁', c₂'⟩, ⟨d₁', d₂'⟩⟩⟩ h; cases h; rfl
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB, Finset.card_image_of_injective _ hfA,
    Finset.card_image_of_injective _ hfB, Finset.card_image_of_injective _ hfC,
    Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
    Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ← sq, ← sq] at hle
  have h1 : 4 * L₁.intercalateCount = Q₁.card := four_mul_intercalateCount_eq_card L₁
  have h2 : 4 * L₂.intercalateCount = Q₂.card := four_mul_intercalateCount_eq_card L₂
  have h12 : 4 * (L₁.prod L₂).intercalateCount = Q.card :=
    four_mul_intercalateCount_eq_card (L₁.prod L₂)
  nlinarith

/-- Multiplicative lower bound for `maxIntercalateCount`:
`I(k) l² + I(l) k² + 4 I(k) I(l) ≤ I(k l)`. -/
theorem maxIntercalateCount_mul_ge (k l : ℕ) :
    maxIntercalateCount k * l ^ 2 + maxIntercalateCount l * k ^ 2 +
      4 * maxIntercalateCount k * maxIntercalateCount l ≤ maxIntercalateCount (k * l) := by
  obtain ⟨L₁, hL₁⟩ := exists_latinSquare_intercalateCount_eq_maxIntercalateCount k
  obtain ⟨L₂, hL₂⟩ := exists_latinSquare_intercalateCount_eq_maxIntercalateCount l
  have hprod := intercalateCount_prod_ge L₁ L₂
  have hle := intercalateCount_le_maxIntercalateCount_card (L₁.prod L₂)
  simp only [Fintype.card_prod, Fintype.card_fin] at hprod hle
  rw [hL₁, hL₂] at hprod; exact hprod.trans hle

/-- Exact ordered intercalate count for the addition table of any finite elementary abelian
`2`-group `A` (where `a + a = 0` for all `a : A`). -/
theorem four_mul_intercalateCount_add_of_add_self_eq_zero {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (h2 : ∀ a : A, a + a = 0) :
    4 * (LatinSquare.add A).intercalateCount = (Fintype.card A) ^ 2 * (Fintype.card A - 1) := by
  rw [four_mul_intercalateCount_eq_card]
  let T : Finset ((A × A) × A) := (Finset.univ : Finset A).offDiag ×ˢ (Finset.univ : Finset A)
  have hbij : (Finset.univ.filter fun q : (A × A) × (A × A) ↦
      (LatinSquare.add A).IsIntercalateAt q.1.1 q.1.2 q.2.1 q.2.2).card = T.card := by
    refine Finset.card_nbij' (fun q ↦ (q.1, q.2.1)) (fun t ↦ (t.1, (t.2, t.1.1 + t.1.2 + t.2)))
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq ↦ Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _,
          (isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2).1⟩, Finset.mem_univ _⟩)
      ?_ ?_ (fun ⟨⟨_, _⟩, _⟩ _ ↦ rfl)
    · intro ⟨⟨r₁, r₂⟩, c₁⟩ ht
      have hr : r₁ ≠ r₂ := (Finset.mem_offDiag.mp (Finset.mem_product.mp ht).1).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIntercalateAt_iff.mpr ⟨hr, ?_, ?_, ?_⟩⟩
      · intro hc; dsimp only at hc
        have hzero : r₁ + r₂ = 0 := add_right_cancel (b := c₁) (by simpa [zero_add] using hc.symm)
        exact hr (by calc r₁ = (r₁ + r₂) + r₂ := by rw [add_assoc, h2 r₂, add_zero]
          _ = r₂ := by rw [hzero, zero_add])
      · dsimp only; simp only [add_apply]
        calc r₁ + c₁ = r₁ + (r₂ + r₂) + c₁ := by rw [h2 r₂, add_zero]
          _ = r₂ + (r₁ + r₂ + c₁) := by abel
      · dsimp only; simp only [add_apply]
        calc r₁ + (r₁ + r₂ + c₁) = (r₁ + r₁) + (r₂ + c₁) := by abel
          _ = r₂ + c₁ := by rw [h2 r₁, zero_add]
    · intro ⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩ hq
      have h1 : r₁ + c₁ = r₂ + c₂ := (isIntercalateAt_iff.mp (Finset.mem_filter.mp hq).2).2.2.1
      ext <;> try rfl
      calc r₁ + r₂ + c₁ = r₂ + (r₁ + c₁) := by abel
        _ = (r₂ + r₂) + c₂ := by rw [h1, add_assoc]
        _ = c₂ := by rw [h2 r₂, zero_add]
  rw [hbij, Finset.card_product, Finset.offDiag_card, Finset.card_univ]
  cases Fintype.card A with
  | zero => simp
  | succ k =>
    have hsub : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := Nat.sub_eq_of_eq_add (by ring)
    rw [hsub, Nat.add_sub_cancel]; ring

/-- Exact intercalate count formula for the elementary abelian `2`-group `Fin m → ZMod 2`:
`4 * I(LatinSquare.add (Fin m → ZMod 2)) = (2 ^ m) ^ 2 * (2 ^ m - 1)`. -/
theorem intercalateCount_add_fin_zmodTwo (m : ℕ) :
    4 * (LatinSquare.add (Fin m → ZMod 2)).intercalateCount = (2 ^ m) ^ 2 * (2 ^ m - 1) := by
  have h2 : ∀ a : Fin m → ZMod 2, a + a = 0 := fun a ↦ by
    ext i; change a i + a i = 0; generalize a i = x; fin_cases x <;> decide
  simpa [Fintype.card_pi, ZMod.card] using four_mul_intercalateCount_add_of_add_self_eq_zero h2

/-- Closed form for the intercalate count of the elementary abelian `2`-group `Fin m → ZMod 2`. -/
theorem intercalateCount_add_fin_zmodTwo_eq (m : ℕ) :
    (LatinSquare.add (Fin m → ZMod 2)).intercalateCount = (2 ^ m) ^ 2 * (2 ^ m - 1) / 4 := by
  have h := intercalateCount_add_fin_zmodTwo m; omega

end Intercalate

/-! ### Prolongation along a transversal -/

section Prolongation

variable {α : Type*} [DecidableEq α]

private noncomputable def prolongFun (L : LatinSquare α) {c : α → α} (hc : L.IsTransversal c) :
    Option α → Option α → Option α
  | some i, some j => if j = c i then none else some (L i j)
  | some i, none => some (L i (c i))
  | none, some j => some (L ((Equiv.ofBijective c hc.1).symm j) j)
  | none, none => none

private lemma prolongFun_row_bijective (L : LatinSquare α) {c : α → α} (hc : L.IsTransversal c)
    (r : Option α) : Function.Bijective (prolongFun L hc r) := by
  cases r with
  | some i =>
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂ <;> simp only [prolongFun] at h
      · rfl
      · split_ifs at h with hj₂; exact (hj₂ (L.row_injective i (Option.some.inj h)).symm).elim
      · split_ifs at h with hj₁; exact (hj₁ (L.row_injective i (Option.some.inj h))).elim
      · split_ifs at h with hj₁ hj₂
        · rw [hj₁, hj₂]
        · exact congrArg some (L.row_injective i (Option.some.inj h))
    · rcases y with _ | s
      · exact ⟨some (c i), by simp [prolongFun]⟩
      · by_cases hj : L.ldiv i s = c i
        · exact ⟨none, by simp only [prolongFun, ← hj, L.apply_ldiv]⟩
        · exact ⟨some (L.ldiv i s), by simp only [prolongFun, hj, ↓reduceIte, L.apply_ldiv]⟩
  | none =>
    let eC := Equiv.ofBijective c hc.1; let eD := Equiv.ofBijective (fun i ↦ L i (c i)) hc.2
    have hcomp : prolongFun L hc none = Option.map (eC.symm.trans eD) := funext fun x ↦ by
      rcases x with _ | j
      · rfl
      · have hcj : c (eC.symm j) = j := eC.apply_symm_apply j
        change some (L (eC.symm j) j) = some (L (eC.symm j) (c (eC.symm j))); rw [hcj]
    rw [hcomp]; exact (Equiv.optionCongr (eC.symm.trans eD)).bijective

private lemma prolongFun_col_bijective (L : LatinSquare α) {c : α → α} (hc : L.IsTransversal c)
    (col : Option α) : Function.Bijective (fun r ↦ prolongFun L hc r col) := by
  let eC := Equiv.ofBijective c hc.1
  cases col with
  | some j =>
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · rcases x₁ with _ | i₁ <;> rcases x₂ with _ | i₂ <;> simp only [prolongFun] at h
      · rfl
      · split_ifs at h with hj₂
        exact (hj₂ ((L.col_injective j (Option.some.inj h)) ▸ (eC.apply_symm_apply j).symm)).elim
      · split_ifs at h with hj₁
        exact (hj₁ ((L.col_injective j (Option.some.inj h)) ▸ (eC.apply_symm_apply j).symm)).elim
      · split_ifs at h with hj₁ hj₂
        · exact congrArg some (hc.1.1 (hj₁.symm.trans hj₂))
        · exact congrArg some (L.col_injective j (Option.some.inj h))
    · rcases y with _ | s
      · refine ⟨some (eC.symm j), ?_⟩
        have hcj : j = c (eC.symm j) := (eC.apply_symm_apply j).symm
        change (if j = c (eC.symm j) then none else some (L (eC.symm j) j)) = none
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcj h]
      · by_cases hj : j = c (L.rdiv s j)
        · refine ⟨none, ?_⟩
          have hr : eC.symm j = L.rdiv s j := eC.injective (by rw [eC.apply_symm_apply]; exact hj)
          change some (L (eC.symm j) j) = some s; rw [hr, L.apply_rdiv]
        · exact ⟨some (L.rdiv s j), by simp only [prolongFun, hj, ↓reduceIte, L.apply_rdiv]⟩
  | none =>
    let eD := Equiv.ofBijective (fun i ↦ L i (c i)) hc.2
    have hcomp : (fun r ↦ prolongFun L hc r none) = Option.map eD :=
      funext fun x ↦ by cases x <;> rfl
    rw [hcomp]; exact (Equiv.optionCongr eD).bijective

/-- Prolongation of a Latin square `L` on `α` along a transversal `c : α → α`, yielding a Latin
square on `Option α`. -/
noncomputable def prolong (L : LatinSquare α) {c : α → α} (hc : L.IsTransversal c) :
    LatinSquare (Option α) :=
  ⟨prolongFun L hc, prolongFun_row_bijective L hc, prolongFun_col_bijective L hc⟩

/-- Definitional unfolding of `LatinSquare.prolong`. -/
lemma prolong_def (L : LatinSquare α) {c : α → α} (hc : L.IsTransversal c) :
    (prolong L hc : Option α → Option α → Option α) = fun
      | some i, some j => if j = c i then none else some (L i j)
      | some i, none => some (L i (c i))
      | none, some j => some (L ((Equiv.ofBijective c hc.1).symm j) j)
      | none, none => none := by funext x y; cases x <;> cases y <;> rfl

/-- Evaluating `prolong L hc` on an interior cell `(some i, some j)`. -/
@[simp, grind =] lemma prolong_some_some (L : LatinSquare α) {c : α → α}
    (hc : L.IsTransversal c) (i j : α) :
    prolong L hc (some i) (some j) = if j = c i then none else some (L i j) := by rfl

/-- Evaluating `prolong L hc` on the border column `(some i, none)`. -/
@[simp, grind =] lemma prolong_some_none (L : LatinSquare α) {c : α → α}
    (hc : L.IsTransversal c) (i : α) : prolong L hc (some i) none = some (L i (c i)) := by rfl

/-- Evaluating `prolong L hc` on the border row `(none, some j)`. -/
@[simp, grind =] lemma prolong_none_some (L : LatinSquare α) {c : α → α}
    (hc : L.IsTransversal c) (j : α) :
    prolong L hc none (some j) = some (L ((Equiv.ofBijective c hc.1).symm j) j) := by rfl

/-- Evaluating `prolong L hc` at the corner cell `(none, none)`. -/
@[simp, grind =] lemma prolong_none_none (L : LatinSquare α) {c : α → α}
    (hc : L.IsTransversal c) : prolong L hc none none = none := by rfl

end Prolongation

/-! ### Main classes (paratopy) -/

section Paratopy

variable {α β γ : Type*}

/-- Two Latin squares `L₁` and `L₂` are paratopic (belong to the same main class) when `L₁` is
isotopic to some parastrophe of `L₂`. -/
def Paratopic (L₁ : LatinSquare α) (L₂ : LatinSquare β) : Prop :=
  ∃ π : Equiv.Perm (Fin 3), L₁.Isotopic (parastrophy π L₂)

/-- Definitional unfolding of `LatinSquare.Paratopic`. -/
lemma paratopic_def (L₁ : LatinSquare α) (L₂ : LatinSquare β) :
    L₁.Paratopic L₂ = ∃ π : Equiv.Perm (Fin 3), L₁.Isotopic (parastrophy π L₂) := by rfl

/-- Characterization of `L₁.Paratopic L₂`. -/
@[simp] lemma paratopic_iff {L₁ : LatinSquare α} {L₂ : LatinSquare β} :
    L₁.Paratopic L₂ ↔ ∃ π : Equiv.Perm (Fin 3), L₁.Isotopic (parastrophy π L₂) := Iff.rfl

/-- Applying the same parastrophy `π` to isotopic Latin squares preserves isotopy. -/
theorem Isotopic.parastrophy {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (π : Equiv.Perm (Fin 3)) (h : L₁.Isotopic L₂) :
    (LatinSquare.parastrophy π L₁).Isotopic (LatinSquare.parastrophy π L₂) := by
  rcases h with ⟨φ⟩
  let e : Fin 3 → (α ≃ β) := ![φ.rowEquiv, φ.colEquiv, φ.symEquiv]
  refine ⟨⟨e (π.symm 0), e (π.symm 1), e (π.symm 2), fun i j ↦ ?_⟩⟩
  symm; rw [parastrophy_apply_eq_iff]
  have h1 := (parastrophy_apply_eq_iff π L₁ i j (LatinSquare.parastrophy π L₁ i j)).mp rfl
  have hvec : ∀ k : Fin 3,
      ![e (π.symm 0) i, e (π.symm 1) j,
          e (π.symm 2) (LatinSquare.parastrophy π L₁ i j)] (π k) =
        e k (![i, j, LatinSquare.parastrophy π L₁ i j] (π k)) := fun k ↦ by
    have hk : ∀ m : Fin 3,
        ![e (π.symm 0) i, e (π.symm 1) j, e (π.symm 2) (LatinSquare.parastrophy π L₁ i j)] m =
          e (π.symm m) (![i, j, LatinSquare.parastrophy π L₁ i j] m) := fun m ↦ by
      fin_cases m <;> rfl
    rw [hk (π k), Equiv.symm_apply_apply]
  rw [hvec 0, hvec 1, hvec 2]
  change L₂ (φ.rowEquiv _) (φ.colEquiv _) = φ.symEquiv _
  rw [← φ.map_apply, h1]

/-- Paratopy is reflexive. -/
theorem Paratopic.refl (L : LatinSquare α) : L.Paratopic L :=
  ⟨1, by rw [parastrophy_one]; exact Isotopic.refl L⟩

/-- Paratopy is symmetric. -/
theorem Paratopic.symm {L₁ : LatinSquare α} {L₂ : LatinSquare β} (h : L₁.Paratopic L₂) :
    L₂.Paratopic L₁ := by
  rcases h with ⟨π, hIso⟩
  refine ⟨π⁻¹, ?_⟩
  have h' := hIso.symm.parastrophy π⁻¹
  rwa [← parastrophy_mul, inv_mul_cancel, parastrophy_one] at h'

/-- Paratopy is transitive. -/
theorem Paratopic.trans {L₁ : LatinSquare α} {L₂ : LatinSquare β} {L₃ : LatinSquare γ}
    (h₁₂ : L₁.Paratopic L₂) (h₂₃ : L₂.Paratopic L₃) : L₁.Paratopic L₃ := by
  rcases h₁₂ with ⟨π₁, h₁⟩; rcases h₂₃ with ⟨π₂, h₂⟩
  refine ⟨π₁ * π₂, ?_⟩
  have h₂' := h₂.parastrophy π₁
  rw [← parastrophy_mul] at h₂'; exact h₁.trans h₂'

/-- Paratopy is an equivalence relation on `LatinSquare α`. -/
theorem paratopic_equivalence (α : Type*) : Equivalence (Paratopic (α := α)) :=
  ⟨Paratopic.refl, Paratopic.symm, Paratopic.trans⟩

/-- Paratopic finite Latin squares have the same intercalate count. -/
theorem Paratopic.intercalateCount_eq [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (h : L₁.Paratopic L₂) :
    L₁.intercalateCount = L₂.intercalateCount := by
  rcases h with ⟨π, hIso⟩; rw [hIso.intercalateCount_eq, parastrophy_intercalateCount]

end Paratopy

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- The addition table of `ZMod 2` has exactly `1` intercalate. -/
theorem intercalateCount_add_zmodTwo : (LatinSquare.add (ZMod 2)).intercalateCount = 1 := by
  have h := four_mul_intercalateCount_add_of_add_self_eq_zero
    (fun a : ZMod 2 ↦ by fin_cases a <;> decide)
  rw [ZMod.card] at h; omega

/-- The addition table of `ZMod 3` has `0` intercalates. -/
theorem intercalateCount_add_zmodThree : (LatinSquare.add (ZMod 3)).intercalateCount = 0 := by
  by_contra h
  exact not_hasIntercalate_add_zmodThree
    (intercalateCount_pos_iff_hasIntercalate.mp (Nat.pos_of_ne_zero h))

/-- The two canonical order-5 isotopy representatives lie in distinct main classes, separated by
their intercalate counts. -/
theorem not_paratopic_order5Rep_zero_one : ¬ (order5Rep 0).Paratopic (order5Rep 1) := by
  intro h
  have h0 : (order5Rep 0).intercalateCount = 0 := by
    by_contra hne
    exact not_hasIntercalate_order5Rep_zero
      (intercalateCount_pos_iff_hasIntercalate.mp (Nat.pos_of_ne_zero hne))
  have h1 : 0 < (order5Rep 1).intercalateCount :=
    intercalateCount_pos_iff_hasIntercalate.mpr hasIntercalate_order5Rep_one
  have heq := h.intercalateCount_eq; omega

end Witnesses

end

end LatinSquare
