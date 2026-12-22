module

public import PaperLib.Combinatorics.LatinSquare.Order5
public import PaperLib.Combinatorics.LatinSquare.Orthogonality

import Mathlib.Tactic.FinCases

/-!
# Reduced Squares, Transversal Separation, and Isotopy Classification of Order-4 Latin Squares

Complete classification of reduced Latin squares of order `4` (`4` reduced squares on `Fin 4`) and
isotopy classes of Latin squares of order `4` (`2` isotopy classes: the cyclic group
$\mathbb{Z}/4\mathbb{Z}$ Cayley table and the Klein four-group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ Cayley table), together with general isotopy
invariance of transversals, transversal and orthogonal-mate separation of the two order-`4`
classes, and anchored isotopisms fixing column `0` and symbol `0`.

## Main declarations

- `LatinSquare.Isotopism.hasTransversal_iff`, `LatinSquare.Isotopic.hasTransversal_iff`,
  `LatinSquare.isotopicMap_refl`, `LatinSquare.isotopicMap_isotopicMap`,
  `LatinSquare.exists_isotopicMap_isReducedAt_fixing`: isotopy invariance of `HasTransversal`,
  composition laws for `isotopicMap`, and reduction at `e` via an `isotopicMap` with identity
  column permutation and symbol permutation fixing `e`.
- `LatinSquare.order4RepOneTable`, `LatinSquare.order4Rep`, `LatinSquare.order4Rep_zero_def`,
  `LatinSquare.order4Rep_one_def`, `LatinSquare.order4Rep_zero_apply`,
  `LatinSquare.order4Rep_one_apply`, `LatinSquare.isReducedAt_order4Rep`,
  `LatinSquare.transpose_order4Rep`, `LatinSquare.order4Rep_injective`: the two canonical reduced
  order-`4` isotopy representatives on `Fin 4`.
- `LatinSquare.order4ReducedTwoTable`, `LatinSquare.order4ReducedThreeTable`,
  `LatinSquare.order4Reduced`, `LatinSquare.isReducedAt_order4Reduced`,
  `LatinSquare.order4Reduced_injective`, `LatinSquare.isReducedAt_zero_iff_mem_range_order4Reduced`,
  `LatinSquare.existsUnique_eq_order4Reduced_of_isReducedAt`,
  `LatinSquare.conjIsotopism_order4Reduced_two`, `LatinSquare.conjIsotopism_order4Reduced_three`:
  the `4` reduced Latin squares on `Fin 4` and diagonal conjugations to `order4Rep 0`.
- `LatinSquare.not_hasTransversal_order4Rep_zero`,
  `LatinSquare.not_exists_orthogonal_order4Rep_zero`,
  `LatinSquare.not_hasTransversal_transpose_order4Rep_zero`,
  `LatinSquare.not_exists_row_transversal_order4Rep_zero`,
  `LatinSquare.isTransversal_order4Rep_one`, `LatinSquare.hasTransversal_order4Rep_one`,
  `LatinSquare.order4RepOneMate`, `LatinSquare.orthogonal_order4Rep_one_mate`,
  `LatinSquare.exists_orthogonal_order4Rep_one`, `LatinSquare.not_isotopic_order4Rep_zero_one`:
  transversal and orthogonal-mate separation of `order4Rep 0` and `order4Rep 1`.
- `LatinSquare.exists_isotopicMap_order4Rep_fixing_zero`,
  `LatinSquare.exists_isotopism_order4Rep_fixing_zero`, `LatinSquare.exists_isotopic_order4Rep`,
  `LatinSquare.existsUnique_isotopic_order4Rep`,
  `LatinSquare.existsUnique_isotopic_order4Rep_of_card_eq`: anchored normalization fixing column
  `0` and symbol `0` and complete order-`4` isotopy classification.

## References

* Curtis Bright, Amadou Keita, Brett Stevens, *Myrvold's Results on Orthogonal Triples of $10
  \times 10$ Latin Squares: A SAT Investigation*, arXiv:2503.10504 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace LatinSquare

/-! ### Isotopy invariance of transversals and anchored reduction -/

section IsotopyAndReduction

private theorem Isotopism.hasTransversal {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (h : L₁.HasTransversal) : L₂.HasTransversal := by
  rw [hasTransversal_iff] at h ⊢
  rcases h with ⟨c, hc⟩
  rw [isTransversal_iff] at hc
  refine ⟨fun u ↦ φ.colEquiv (c (φ.rowEquiv.symm u)), isTransversal_iff.mpr ⟨?_, ?_⟩⟩
  · exact φ.colEquiv.bijective.comp (hc.1.comp φ.rowEquiv.symm.bijective)
  · have hdiag :
        (fun u ↦ L₂ u (φ.colEquiv (c (φ.rowEquiv.symm u)))) =
          φ.symEquiv ∘ (fun x ↦ L₁ x (c x)) ∘ φ.rowEquiv.symm := by
      ext u; dsimp only [Function.comp_apply]; rw [φ.map_apply, φ.rowEquiv.apply_symm_apply]
    rw [hdiag]
    exact φ.symEquiv.bijective.comp (hc.2.comp φ.rowEquiv.symm.bijective)

/-- An isotopism between Latin squares preserves the existence of a transversal. -/
theorem Isotopism.hasTransversal_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : L₁.HasTransversal ↔ L₂.HasTransversal :=
  ⟨φ.hasTransversal, φ.symm.hasTransversal⟩

/-- Isotopic Latin squares either both admit a transversal or neither does. -/
theorem Isotopic.hasTransversal_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (h : L₁.Isotopic L₂) : L₁.HasTransversal ↔ L₂.HasTransversal :=
  let ⟨φ⟩ := h
  φ.hasTransversal_iff

/-- Applying `isotopicMap` with identity row, column, and symbol permutations returns `L`. -/
@[simp] theorem isotopicMap_refl {α : Type*} (L : LatinSquare α) :
    L.isotopicMap (Equiv.refl α) (Equiv.refl α) (Equiv.refl α) = L := by
  ext i j; simp

/-- Iterated `isotopicMap` composes the row, column, and symbol permutations via `Equiv.trans`. -/
@[simp] theorem isotopicMap_isotopicMap {α : Type*} (L : LatinSquare α)
    (σR₁ σC₁ σS₁ σR₂ σC₂ σS₂ : Equiv.Perm α) :
    (L.isotopicMap σR₁ σC₁ σS₁).isotopicMap σR₂ σC₂ σS₂ =
      L.isotopicMap (σR₁.trans σR₂) (σC₁.trans σC₂) (σS₁.trans σS₂) := by
  ext i j; simp

/-- Every Latin square `L` on `α` can be reduced at `e : α` via `isotopicMap` using the identity
column permutation and a symbol permutation fixing `e`. -/
theorem exists_isotopicMap_isReducedAt_fixing {α : Type*} (L : LatinSquare α) (e : α) :
    ∃ σR σS : Equiv.Perm α,
      σS e = e ∧ (L.isotopicMap σR (Equiv.refl α) σS).IsReducedAt e := by
  let r₀ : α := L.rdiv e e
  let σS : Equiv.Perm α := (L.rowEquiv r₀).symm
  let σR : Equiv.Perm α := (L.colEquiv e).trans σS
  have hr₀ : L r₀ e = e := L.apply_rdiv e e
  have hσSe : σS e = e := (L.rowEquiv r₀).symm_apply_eq.mpr (by rw [rowEquiv_apply, hr₀])
  refine ⟨σR, σS, hσSe, isReducedAt_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · have hσRe : σR.symm e = r₀ := by
      change (L.colEquiv e).symm ((L.rowEquiv r₀) e) = r₀; rw [rowEquiv_apply, hr₀]; rfl
    rw [isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, hσRe]
    exact (L.rowEquiv r₀).symm_apply_apply j
  · rw [isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply]
    change σS ((L.colEquiv e) ((L.colEquiv e).symm (σS.symm i))) = i
    rw [(L.colEquiv e).apply_symm_apply, σS.apply_symm_apply]

end IsotopyAndReduction

/-! ### Canonical order-4 isotopy representatives -/

section Order4Reps

/-- Raw binary table of the Klein four-group Cayley square `order4Rep 1` on `Fin 4`. -/
def order4RepOneTable : Fin 4 → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3]
  | 1 => ![1, 0, 3, 2]
  | 2 => ![2, 3, 0, 1]
  | 3 => ![3, 2, 1, 0]

/-- Definitional unfolding of `LatinSquare.order4RepOneTable`. -/
lemma order4RepOneTable_def (i : Fin 4) :
    order4RepOneTable i = match i with
      | 0 => ![0, 1, 2, 3] | 1 => ![1, 0, 3, 2] | 2 => ![2, 3, 0, 1] | 3 => ![3, 2, 1, 0] := by
  fin_cases i <;> rfl

@[simp, grind =] lemma order4RepOneTable_zero (j : Fin 4) :
    order4RepOneTable 0 j = ![0, 1, 2, 3] j := rfl

@[simp, grind =] lemma order4RepOneTable_one (j : Fin 4) :
    order4RepOneTable 1 j = ![1, 0, 3, 2] j := rfl

@[simp, grind =] lemma order4RepOneTable_two (j : Fin 4) :
    order4RepOneTable 2 j = ![2, 3, 0, 1] j := rfl

@[simp, grind =] lemma order4RepOneTable_three (j : Fin 4) :
    order4RepOneTable 3 j = ![3, 2, 1, 0] j := rfl

/-- The Klein four-group table `order4RepOneTable` satisfies `IsLatinRectangle`. -/
theorem isLatinRectangle_order4RepOneTable : IsLatinRectangle order4RepOneTable := by
  refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases j <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- The two canonical reduced order-`4` Latin squares on `Fin 4`: `order4Rep 0` is the cyclic
addition square `LatinSquare.add (Fin 4)` ($\mathbb{Z}/4\mathbb{Z}$), and `order4Rep 1` is the
Klein four-group Cayley square ($\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$). -/
def order4Rep : Fin 2 → LatinSquare (Fin 4)
  | 0 => LatinSquare.add (Fin 4)
  | 1 => LatinSquare.ofIsLatinRectangle isLatinRectangle_order4RepOneTable

/-- Definitional unfolding of `LatinSquare.order4Rep` at `0`. -/
lemma order4Rep_zero_def : order4Rep 0 = LatinSquare.add (Fin 4) := rfl

/-- Definitional unfolding of `LatinSquare.order4Rep` at `1`. -/
lemma order4Rep_one_def :
    order4Rep 1 = LatinSquare.ofIsLatinRectangle isLatinRectangle_order4RepOneTable := rfl

/-- Evaluating `order4Rep 0` at `(i, j)` returns `i + j` in `Fin 4`. -/
@[simp, grind =] lemma order4Rep_zero_apply (i j : Fin 4) : order4Rep 0 i j = i + j := rfl

/-- Evaluating `order4Rep 1` at `(i, j)` returns `order4RepOneTable i j`. -/
@[simp, grind =] lemma order4Rep_one_apply (i j : Fin 4) :
    order4Rep 1 i j = order4RepOneTable i j := rfl

/-- Both canonical order-`4` representatives `order4Rep 0` and `order4Rep 1` are reduced at `0`. -/
theorem isReducedAt_order4Rep (k : Fin 2) : (order4Rep k).IsReducedAt 0 := by
  fin_cases k
  · exact isReducedAt_zero_add
  · exact ⟨fun j ↦ by fin_cases j <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Both canonical order-`4` representatives `order4Rep 0` and `order4Rep 1` are symmetric
(`transpose = self`). -/
@[simp] theorem transpose_order4Rep (k : Fin 2) : (order4Rep k).transpose = order4Rep k := by
  fin_cases k
  · exact transpose_add
  · apply LatinSquare.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- The cyclic order-`4` representative `order4Rep 0` equals its transpose. -/
theorem transpose_order4Rep_zero : (order4Rep 0).transpose = order4Rep 0 :=
  transpose_order4Rep 0

/-- The two canonical order-`4` representatives `order4Rep 0` and `order4Rep 1` are distinct. -/
theorem order4Rep_injective : Function.Injective order4Rep := by
  intro a b hab
  have h11 : order4Rep a 1 1 = order4Rep b 1 1 := by rw [hab]
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h11 (by decide)

end Order4Reps

/-! ### Complete enumeration of the 4 reduced Latin squares of order 4 -/

section Order4Reduced

/-- Raw binary table of the third reduced order-`4` Latin square `order4Reduced 2` on `Fin 4`. -/
def order4ReducedTwoTable : Fin 4 → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3]
  | 1 => ![1, 0, 3, 2]
  | 2 => ![2, 3, 1, 0]
  | 3 => ![3, 2, 0, 1]

/-- Definitional unfolding of `LatinSquare.order4ReducedTwoTable`. -/
lemma order4ReducedTwoTable_def (i : Fin 4) :
    order4ReducedTwoTable i = match i with
      | 0 => ![0, 1, 2, 3] | 1 => ![1, 0, 3, 2] | 2 => ![2, 3, 1, 0] | 3 => ![3, 2, 0, 1] := by
  fin_cases i <;> rfl

/-- The table `order4ReducedTwoTable` satisfies `IsLatinRectangle`. -/
theorem isLatinRectangle_order4ReducedTwoTable : IsLatinRectangle order4ReducedTwoTable := by
  refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases j <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Raw binary table of the fourth reduced order-`4` Latin square `order4Reduced 3` on `Fin 4`. -/
def order4ReducedThreeTable : Fin 4 → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3]
  | 1 => ![1, 3, 0, 2]
  | 2 => ![2, 0, 3, 1]
  | 3 => ![3, 2, 1, 0]

/-- Definitional unfolding of `LatinSquare.order4ReducedThreeTable`. -/
lemma order4ReducedThreeTable_def (i : Fin 4) :
    order4ReducedThreeTable i = match i with
      | 0 => ![0, 1, 2, 3] | 1 => ![1, 3, 0, 2] | 2 => ![2, 0, 3, 1] | 3 => ![3, 2, 1, 0] := by
  fin_cases i <;> rfl

/-- The table `order4ReducedThreeTable` satisfies `IsLatinRectangle`. -/
theorem isLatinRectangle_order4ReducedThreeTable : IsLatinRectangle order4ReducedThreeTable := by
  refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · fin_cases j <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Enumeration of all `4` reduced Latin squares of order `4` normalized at `0 : Fin 4`:
`order4Reduced 0 = order4Rep 0` (cyclic $\mathbb{Z}/4\mathbb{Z}$),
`order4Reduced 1 = order4Rep 1` (Klein four-group), and `order4Reduced 2`, `order4Reduced 3` (the
two remaining reduced conjugates of `order4Rep 0`). -/
def order4Reduced : Fin 4 → LatinSquare (Fin 4)
  | 0 => order4Rep 0
  | 1 => order4Rep 1
  | 2 => LatinSquare.ofIsLatinRectangle isLatinRectangle_order4ReducedTwoTable
  | 3 => LatinSquare.ofIsLatinRectangle isLatinRectangle_order4ReducedThreeTable

/-- Definitional unfolding of `LatinSquare.order4Reduced` at `0`. -/
lemma order4Reduced_zero_def : order4Reduced 0 = order4Rep 0 := rfl

/-- Definitional unfolding of `LatinSquare.order4Reduced` at `1`. -/
lemma order4Reduced_one_def : order4Reduced 1 = order4Rep 1 := rfl

/-- Definitional unfolding of `LatinSquare.order4Reduced` at `2`. -/
lemma order4Reduced_two_def :
    order4Reduced 2 = LatinSquare.ofIsLatinRectangle isLatinRectangle_order4ReducedTwoTable := rfl

/-- Definitional unfolding of `LatinSquare.order4Reduced` at `3`. -/
lemma order4Reduced_three_def :
    order4Reduced 3 = LatinSquare.ofIsLatinRectangle isLatinRectangle_order4ReducedThreeTable := rfl

@[simp, grind =] lemma order4Reduced_zero : order4Reduced 0 = order4Rep 0 := rfl

@[simp, grind =] lemma order4Reduced_one : order4Reduced 1 = order4Rep 1 := rfl

@[simp, grind =] lemma order4Reduced_two_apply (i j : Fin 4) :
    order4Reduced 2 i j = order4ReducedTwoTable i j := rfl

@[simp, grind =] lemma order4Reduced_three_apply (i j : Fin 4) :
    order4Reduced 3 i j = order4ReducedThreeTable i j := rfl

/-- All `4` squares `order4Reduced m` (`m : Fin 4`) are reduced at `0`. -/
theorem isReducedAt_order4Reduced (m : Fin 4) : (order4Reduced m).IsReducedAt 0 := by
  fin_cases m
  · exact isReducedAt_order4Rep 0
  · exact isReducedAt_order4Rep 1
  · exact ⟨fun j ↦ by fin_cases j <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  · exact ⟨fun j ↦ by fin_cases j <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- The `4` reduced Latin squares `order4Reduced m` (`m : Fin 4`) are pairwise distinct. -/
theorem order4Reduced_injective : Function.Injective order4Reduced := by
  intro a b hab
  have hcell : ∀ i j : Fin 4, order4Reduced a i j = order4Reduced b i j :=
    fun i j ↦ by rw [hab]
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | exact absurd (hcell 1 1) (by decide)
    | exact absurd (hcell 2 2) (by decide)

/-- Diagonal conjugation by `Equiv.swap 1 2` on rows, columns, and symbols maps `order4Reduced 2`
to `order4Rep 0`. -/
theorem conjIsotopism_order4Reduced_two :
    (order4Reduced 2).conjIsotopism (Equiv.swap 1 2) = order4Rep 0 := by
  ext i j; rw [conjIsotopism_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Diagonal conjugation by `Equiv.swap 2 3` on rows, columns, and symbols maps `order4Reduced 3`
to `order4Rep 0`. -/
theorem conjIsotopism_order4Reduced_three :
    (order4Reduced 3).conjIsotopism (Equiv.swap 2 3) = order4Rep 0 := by
  ext i j; rw [conjIsotopism_apply]; fin_cases i <;> fin_cases j <;> decide

private lemma ne_of_row_eq {L : LatinSquare (Fin 4)} {r c c' v : Fin 4}
    (hc : c ≠ c') (hv : L r c' = v) : L r c ≠ v :=
  fun heq ↦ hc (L.row_injective r (heq.trans hv.symm))

private lemma ne_of_col_eq {L : LatinSquare (Fin 4)} {r r' c v : Fin 4}
    (hr : r ≠ r') (hv : L r' c = v) : L r c ≠ v :=
  fun heq ↦ hr (L.col_injective c (heq.trans hv.symm))

private lemma fin4_eq_of_ne_three (a b c d : Fin 4) {x : Fin 4}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c)
    (hcover : ∀ y : Fin 4, y = a ∨ y = b ∨ y = c ∨ y = d) : x = d := by
  rcases hcover x with rfl | rfl | rfl | rfl
  exacts [absurd rfl ha, absurd rfl hb, absurd rfl hc, rfl]

private lemma row_eq_of_first_three {L M : LatinSquare (Fin 4)} {r : Fin 4}
    (h0 : L r 0 = M r 0) (h1 : L r 1 = M r 1) (h2 : L r 2 = M r 2) (j : Fin 4) :
    L r j = M r j := by
  fin_cases j <;> dsimp only
  · exact h0
  · exact h1
  · exact h2
  · obtain ⟨c, hc⟩ := L.row_surjective r (M r 3)
    have hc3 : c = 3 := fin4_eq_of_ne_three 0 1 2 3
      (fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (M.row_injective r (h0.symm.trans (h ▸ hc))))
      (fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (M.row_injective r (h1.symm.trans (h ▸ hc))))
      (fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (M.row_injective r (h2.symm.trans (h ▸ hc))))
      (by decide)
    rwa [hc3] at hc

private lemma eq_of_isReducedAt_zero_of_cells {L M : LatinSquare (Fin 4)}
    (hL : L.IsReducedAt 0) (hM : M.IsReducedAt 0)
    (h11 : L 1 1 = M 1 1) (h12 : L 1 2 = M 1 2)
    (h21 : L 2 1 = M 2 1) (h22 : L 2 2 = M 2 2) : L = M := by
  have hr0 : ∀ j, L 0 j = M 0 j := fun j ↦ (hL.1 j).trans (hM.1 j).symm
  have hr1 : ∀ j, L 1 j = M 1 j :=
    row_eq_of_first_three ((hL.2 1).trans (hM.2 1).symm) h11 h12
  have hr2 : ∀ j, L 2 j = M 2 j :=
    row_eq_of_first_three ((hL.2 2).trans (hM.2 2).symm) h21 h22
  apply LatinSquare.ext; intro i j
  fin_cases i <;> dsimp only
  · exact hr0 j
  · exact hr1 j
  · exact hr2 j
  · obtain ⟨r, hr⟩ := L.col_surjective j (M 3 j)
    have hr3 : r = 3 := fin4_eq_of_ne_three 0 1 2 3
      (fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (M.col_injective j ((hr0 j).symm.trans (h ▸ hr))))
      (fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (M.col_injective j ((hr1 j).symm.trans (h ▸ hr))))
      (fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (M.col_injective j ((hr2 j).symm.trans (h ▸ hr))))
      (by decide)
    rwa [hr3] at hr

/-- A Latin square `L` on `Fin 4` is reduced at `0` if and only if `L = order4Reduced m` for some
`m : Fin 4`. -/
theorem isReducedAt_zero_iff_mem_range_order4Reduced (L : LatinSquare (Fin 4)) :
    L.IsReducedAt 0 ↔ ∃ m : Fin 4, L = order4Reduced m := by
  refine ⟨fun hred ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ isReducedAt_order4Reduced m⟩
  have h01 : L 0 1 = 1 := hred.1 1
  have h02 : L 0 2 = 2 := hred.1 2
  have h03 : L 0 3 = 3 := hred.1 3
  have h10 : L 1 0 = 1 := hred.2 1
  have h20 : L 2 0 = 2 := hred.2 2
  have h30 : L 3 0 = 3 := hred.2 3
  have h11_ne1 : L 1 1 ≠ 1 := ne_of_row_eq (by decide) h10
  have h11_cases : L 1 1 = 0 ∨ L 1 1 = 2 ∨ L 1 1 = 3 := by
    rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) (L 1 1) with
      h0 | h1 | h2 | h3
    exacts [Or.inl h0, absurd h1 h11_ne1, Or.inr (Or.inl h2), Or.inr (Or.inr h3)]
  rcases h11_cases with h11 | h11 | h11
  · have h12 : L 1 2 = 3 := fin4_eq_of_ne_three 0 1 2 3
      (ne_of_row_eq (by decide) h11) (ne_of_row_eq (by decide) h10)
      (ne_of_col_eq (by decide) h02) (by decide)
    have h21 : L 2 1 = 3 := fin4_eq_of_ne_three 0 1 2 3
      (ne_of_col_eq (by decide) h11) (ne_of_col_eq (by decide) h01)
      (ne_of_row_eq (by decide) h20) (by decide)
    rcases (by decide : ∀ y : Fin 4, y = 2 ∨ y = 3 ∨ y = 0 ∨ y = 1) (L 2 2) with
      h22 | h22 | h22 | h22
    · exact absurd h22 (ne_of_row_eq (by decide) h20)
    · exact absurd h22 (ne_of_row_eq (by decide) h21)
    · exact ⟨1, eq_of_isReducedAt_zero_of_cells hred (isReducedAt_order4Reduced 1)
        h11 h12 h21 h22⟩
    · exact ⟨2, eq_of_isReducedAt_zero_of_cells hred (isReducedAt_order4Reduced 2)
        h11 h12 h21 h22⟩
  · have h13 : L 1 3 = 0 := fin4_eq_of_ne_three 1 2 3 0
      (ne_of_row_eq (by decide) h10) (ne_of_row_eq (by decide) h11)
      (ne_of_col_eq (by decide) h03) (by decide)
    have h12 : L 1 2 = 3 := fin4_eq_of_ne_three 0 1 2 3
      (ne_of_row_eq (by decide) h13) (ne_of_row_eq (by decide) h10)
      (ne_of_row_eq (by decide) h11) (by decide)
    have h31 : L 3 1 = 0 := fin4_eq_of_ne_three 1 2 3 0
      (ne_of_col_eq (by decide) h01) (ne_of_col_eq (by decide) h11)
      (ne_of_row_eq (by decide) h30) (by decide)
    have h21 : L 2 1 = 3 := fin4_eq_of_ne_three 0 1 2 3
      (ne_of_col_eq (by decide) h31) (ne_of_col_eq (by decide) h01)
      (ne_of_col_eq (by decide) h11) (by decide)
    have h23 : L 2 3 = 1 := fin4_eq_of_ne_three 0 2 3 1
      (ne_of_col_eq (by decide) h13) (ne_of_row_eq (by decide) h20)
      (ne_of_row_eq (by decide) h21) (by decide)
    have h22 : L 2 2 = 0 := fin4_eq_of_ne_three 1 2 3 0
      (ne_of_row_eq (by decide) h23) (ne_of_row_eq (by decide) h20)
      (ne_of_row_eq (by decide) h21) (by decide)
    exact ⟨0, eq_of_isReducedAt_zero_of_cells hred (isReducedAt_order4Reduced 0)
      h11 h12 h21 h22⟩
  · have h12 : L 1 2 = 0 := fin4_eq_of_ne_three 1 2 3 0
      (ne_of_row_eq (by decide) h10) (ne_of_col_eq (by decide) h02)
      (ne_of_row_eq (by decide) h11) (by decide)
    have h13 : L 1 3 = 2 := fin4_eq_of_ne_three 0 1 3 2
      (ne_of_row_eq (by decide) h12) (ne_of_row_eq (by decide) h10)
      (ne_of_row_eq (by decide) h11) (by decide)
    have h21 : L 2 1 = 0 := fin4_eq_of_ne_three 1 2 3 0
      (ne_of_col_eq (by decide) h01) (ne_of_row_eq (by decide) h20)
      (ne_of_col_eq (by decide) h11) (by decide)
    have h23 : L 2 3 = 1 := fin4_eq_of_ne_three 0 2 3 1
      (ne_of_row_eq (by decide) h21) (ne_of_col_eq (by decide) h13)
      (ne_of_col_eq (by decide) h03) (by decide)
    have h22 : L 2 2 = 3 := fin4_eq_of_ne_three 0 1 2 3
      (ne_of_row_eq (by decide) h21) (ne_of_row_eq (by decide) h23)
      (ne_of_row_eq (by decide) h20) (by decide)
    exact ⟨3, eq_of_isReducedAt_zero_of_cells hred (isReducedAt_order4Reduced 3)
      h11 h12 h21 h22⟩

/-- Every Latin square `L` on `Fin 4` reduced at `0` equals `order4Reduced m` for a unique index
`m : Fin 4`. -/
theorem existsUnique_eq_order4Reduced_of_isReducedAt {L : LatinSquare (Fin 4)}
    (hL : L.IsReducedAt 0) : ∃! m : Fin 4, L = order4Reduced m := by
  obtain ⟨m, hm⟩ := (isReducedAt_zero_iff_mem_range_order4Reduced L).mp hL
  exact ⟨m, hm, fun n hn ↦ order4Reduced_injective (hn.symm.trans hm)⟩

end Order4Reduced

/-! ### Transversal and orthogonality separation of `order4Rep 0` and `order4Rep 1` -/

section TransversalSeparation

/-- The cyclic order-`4` Latin square `order4Rep 0` admits no transversal. -/
theorem not_hasTransversal_order4Rep_zero : ¬ (order4Rep 0).HasTransversal := by
  rw [order4Rep_zero_def]
  exact fun h ↦ absurd (sum_univ_eq_zero_of_hasTransversal_add h) (by decide)

/-- The cyclic order-`4` Latin square `order4Rep 0` admits no orthogonal mate. -/
theorem not_exists_orthogonal_order4Rep_zero :
    ¬ ∃ M : LatinSquare (Fin 4), (order4Rep 0).Orthogonal M :=
  fun ⟨_, hM⟩ ↦ not_hasTransversal_order4Rep_zero hM.hasTransversal

/-- The transpose of `order4Rep 0` admits no transversal. -/
theorem not_hasTransversal_transpose_order4Rep_zero :
    ¬ (order4Rep 0).transpose.HasTransversal := by
  rw [transpose_order4Rep_zero]
  exact not_hasTransversal_order4Rep_zero

/-- The cyclic order-`4` Latin square `order4Rep 0` admits no row-selection transversal
`r : Fin 4 → Fin 4` (`Function.Bijective r` with `j ↦ order4Rep 0 (r j) j` bijective). -/
theorem not_exists_row_transversal_order4Rep_zero :
    ¬ ∃ r : Fin 4 → Fin 4,
        Function.Bijective r ∧ Function.Bijective (fun j ↦ order4Rep 0 (r j) j) :=
  fun ⟨r, hr, hd⟩ ↦ not_hasTransversal_transpose_order4Rep_zero
    (hasTransversal_iff.mpr ⟨r, isTransversal_iff.mpr ⟨hr, hd⟩⟩)

/-- Explicit column-selection transversal `![0, 2, 3, 1]` of the Klein four-group square
`order4Rep 1` (with diagonal entries `![0, 3, 1, 2]`). -/
theorem isTransversal_order4Rep_one : (order4Rep 1).IsTransversal ![0, 2, 3, 1] := by
  rw [isTransversal_iff]
  refine ⟨Finite.injective_iff_bijective.mp ?_, Finite.injective_iff_bijective.mp ?_⟩ <;>
    (intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))

/-- The Klein four-group Latin square `order4Rep 1` admits a transversal. -/
theorem hasTransversal_order4Rep_one : (order4Rep 1).HasTransversal :=
  hasTransversal_iff.mpr ⟨![0, 2, 3, 1], isTransversal_order4Rep_one⟩

/-- Explicit orthogonal mate of the Klein four-group square `order4Rep 1` on `Fin 4`, obtained by
cyclicly permuting rows `1, 2, 3` of `order4Rep 1`. -/
def order4RepOneMate : LatinSquare (Fin 4) :=
  (order4Rep 1).isotopicMap ((Equiv.swap 1 2).trans (Equiv.swap 2 3))
    (Equiv.refl (Fin 4)) (Equiv.refl (Fin 4))

/-- Definitional unfolding of `LatinSquare.order4RepOneMate`. -/
lemma order4RepOneMate_def :
    order4RepOneMate =
      (order4Rep 1).isotopicMap ((Equiv.swap 1 2).trans (Equiv.swap 2 3))
        (Equiv.refl (Fin 4)) (Equiv.refl (Fin 4)) := rfl

@[simp, grind =] lemma order4RepOneMate_apply (i j : Fin 4) :
    order4RepOneMate i j = order4RepOneTable (Equiv.swap 1 2 (Equiv.swap 2 3 i)) j := rfl

/-- The Klein four-group square `order4Rep 1` is orthogonal to `order4RepOneMate`. -/
theorem orthogonal_order4Rep_one_mate : (order4Rep 1).Orthogonal order4RepOneMate := by
  rw [orthogonal_iff_injective]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  fin_cases i₁ <;> fin_cases j₁ <;> revert i₂ j₂ h <;> decide

/-- The Klein four-group Latin square `order4Rep 1` admits an orthogonal mate on `Fin 4`. -/
theorem exists_orthogonal_order4Rep_one :
    ∃ M : LatinSquare (Fin 4), (order4Rep 1).Orthogonal M :=
  ⟨order4RepOneMate, orthogonal_order4Rep_one_mate⟩

/-- The two canonical order-`4` representatives `order4Rep 0` and `order4Rep 1` are not isotopic. -/
theorem not_isotopic_order4Rep_zero_one : ¬ (order4Rep 0).Isotopic (order4Rep 1) :=
  fun h ↦ not_hasTransversal_order4Rep_zero (h.hasTransversal_iff.mpr hasTransversal_order4Rep_one)

end TransversalSeparation

/-! ### Complete isotopy classification and anchored isotopisms on `Fin 4` -/

section Order4Classification

/-- Every Latin square `L` on `Fin 4` can be transformed into `order4Rep 0` or `order4Rep 1` via
`isotopicMap σR σC σS` with `σC 0 = 0` and `σS 0 = 0`. -/
theorem exists_isotopicMap_order4Rep_fixing_zero (L : LatinSquare (Fin 4)) :
    ∃ (k : Fin 2) (σR σC σS : Equiv.Perm (Fin 4)),
      σC 0 = 0 ∧ σS 0 = 0 ∧ L.isotopicMap σR σC σS = order4Rep k := by
  obtain ⟨σR₁, σS₁, hS₁, hred⟩ := exists_isotopicMap_isReducedAt_fixing L 0
  obtain ⟨m, hm⟩ := (isReducedAt_zero_iff_mem_range_order4Reduced _).mp hred
  fin_cases m
  · exact ⟨0, σR₁, Equiv.refl _, σS₁, rfl, hS₁, hm⟩
  · exact ⟨1, σR₁, Equiv.refl _, σS₁, rfl, hS₁, hm⟩
  · let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hτ0 : τ 0 = 0 := by decide
    refine ⟨0, σR₁.trans τ, τ, σS₁.trans τ, hτ0, by simp [hS₁, hτ0], ?_⟩
    have hconj : (L.isotopicMap σR₁ (Equiv.refl _) σS₁).conjIsotopism τ = order4Rep 0 := by
      rw [hm]; exact conjIsotopism_order4Reduced_two
    simpa [conjIsotopism_def] using hconj
  · let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have hτ0 : τ 0 = 0 := by decide
    refine ⟨0, σR₁.trans τ, τ, σS₁.trans τ, hτ0, by simp [hS₁, hτ0], ?_⟩
    have hconj : (L.isotopicMap σR₁ (Equiv.refl _) σS₁).conjIsotopism τ = order4Rep 0 := by
      rw [hm]; exact conjIsotopism_order4Reduced_three
    simpa [conjIsotopism_def] using hconj

/-- Every Latin square `L` on `Fin 4` admits an isotopism `φ` to `order4Rep 0` or `order4Rep 1`
fixing column `0` (`φ.colEquiv 0 = 0`) and symbol `0` (`φ.symEquiv 0 = 0`). -/
theorem exists_isotopism_order4Rep_fixing_zero (L : LatinSquare (Fin 4)) :
    ∃ (k : Fin 2) (φ : Isotopism L (order4Rep k)),
      φ.colEquiv 0 = 0 ∧ φ.symEquiv 0 = 0 := by
  obtain ⟨k, σR, σC, σS, hC, hS, hmap⟩ := exists_isotopicMap_order4Rep_fixing_zero L
  refine ⟨k, ⟨σR, σC, σS, fun i j ↦ ?_⟩, hC, hS⟩
  rw [← hmap, isotopicMap_apply, σR.symm_apply_apply, σC.symm_apply_apply]

/-- Every Latin square of order `4` on `Fin 4` is isotopic to either `order4Rep 0` or
`order4Rep 1`. -/
theorem exists_isotopic_order4Rep (L : LatinSquare (Fin 4)) :
    ∃ k : Fin 2, L.Isotopic (order4Rep k) := by
  obtain ⟨k, φ, -, -⟩ := exists_isotopism_order4Rep_fixing_zero L
  exact ⟨k, ⟨φ⟩⟩

/-- Complete isotopy classification of Latin squares on `Fin 4`: every `L : LatinSquare (Fin 4)` is
isotopic to a unique canonical representative `order4Rep k` (`k : Fin 2`). -/
theorem existsUnique_isotopic_order4Rep (L : LatinSquare (Fin 4)) :
    ∃! k : Fin 2, L.Isotopic (order4Rep k) := by
  obtain ⟨k, hk⟩ := exists_isotopic_order4Rep L
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  have hjk : (order4Rep j).Isotopic (order4Rep k) := hj.symm.trans hk
  fin_cases j <;> fin_cases k
  exacts [rfl, absurd hjk not_isotopic_order4Rep_zero_one,
    absurd hjk.symm not_isotopic_order4Rep_zero_one, rfl]

/-- Complete isotopy classification on any `4`-element finite carrier `α`: every `L : LatinSquare α`
is isotopic to a unique canonical representative `order4Rep k` (`k : Fin 2`). -/
theorem existsUnique_isotopic_order4Rep_of_card_eq {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 4) (L : LatinSquare α) :
    ∃! k : Fin 2, L.Isotopic (order4Rep k) := by
  let e : α ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let L' : LatinSquare (Fin 4) :=
    ⟨fun i j ↦ e (L (e.symm i) (e.symm j)),
      fun i ↦ e.bijective.comp ((L.row_bijective (e.symm i)).comp e.symm.bijective),
      fun j ↦ e.bijective.comp ((L.col_bijective (e.symm j)).comp e.symm.bijective)⟩
  have hLL' : L.Isotopic L' := ⟨⟨e, e, e, fun i j ↦ by simp [L']⟩⟩
  obtain ⟨k, hk, huniq⟩ := existsUnique_isotopic_order4Rep L'
  exact ⟨k, hLL'.trans hk, fun j hj ↦ huniq j (hLL'.symm.trans hj)⟩

end Order4Classification

end LatinSquare
