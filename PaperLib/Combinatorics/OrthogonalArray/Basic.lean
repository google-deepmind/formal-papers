module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Orthogonal Arrays and Proper Orthogonal Arrays

Foundational combinatorics and algebra of finite orthogonal arrays and proper orthogonal arrays:
the strength-`t`, index-`lam` orthogonal array predicate `OrthogonalArray.IsOrthogonalArray`,
equivalence transport (`OrthogonalArray.IsOrthogonalArray.reindex`), row-count identity
`|ρ| = lam * |α| ^ t`, strength reduction (`OrthogonalArray.IsOrthogonalArray.of_le`), row
distinctness at index `1`, the bridge
`OrthogonalArray.isOrthogonalArray_two_one_iff_isOrthogonalArray3` to
`LatinSquare.IsOrthogonalArray3`, proper orthogonal arrays `OrthogonalArray.IsProperOA` with
constant row sums over an additive commutative monoid, the canonical `q ^ (m - 1) × m`
constant-row-sum construction `OrthogonalArray.constSumPOA` over `ZMod q`, row-equivalence and
hyperplane classification (`OrthogonalArray.IsProperOA.equiv_constSumPOA`,
`OrthogonalArray.IsProperOA.range_eq_range_constSumPOA`), and concrete `[Nontrivial]` binary and
ternary witnesses.

## Main declarations

- `OrthogonalArray.IsOrthogonalArray`, `OrthogonalArray.isOrthogonalArray_def`,
  `OrthogonalArray.isOrthogonalArray_iff`, `OrthogonalArray.IsOrthogonalArray.card_filter_eq`,
  `OrthogonalArray.IsOrthogonalArray.reindex`, `OrthogonalArray.isOrthogonalArray_reindex_iff`,
  `OrthogonalArray.IsOrthogonalArray.card_rows_eq`, `OrthogonalArray.IsOrthogonalArray.of_le`,
  `OrthogonalArray.IsOrthogonalArray.injective_of_index_one`,
  `OrthogonalArray.isOrthogonalArray_two_one_iff_isOrthogonalArray3`,
  `OrthogonalArray.isOrthogonalArray_two_one_iff_of_injective`,
  `OrthogonalArray.isOrthogonalArray_subtype_two_one_iff_isOrthogonalArray3`,
  `LatinSquare.isOrthogonalArray_tripleSet`: orthogonal array predicate, structural laws, and
  `LatinSquare.IsOrthogonalArray3` bridge.
- `OrthogonalArray.IsProperOA`, `OrthogonalArray.isProperOA_def`,
  `OrthogonalArray.isProperOA_iff`, `OrthogonalArray.IsProperOA.isOrthogonalArray`,
  `OrthogonalArray.IsProperOA.exists_rowSum_eq`, `OrthogonalArray.IsProperOA.injective`,
  `OrthogonalArray.IsProperOA.card_rows_eq`, `OrthogonalArray.IsProperOA.reindex`: proper
  orthogonal arrays and basic structural properties.
- `OrthogonalArray.constSumPOA`, `OrthogonalArray.constSumPOA_def`,
  `OrthogonalArray.sum_constSumPOA_row`, `OrthogonalArray.constSumPOA_injective`,
  `OrthogonalArray.range_constSumPOA`, `OrthogonalArray.existsUnique_constSumPOA_eq`,
  `OrthogonalArray.isOrthogonalArray_constSumPOA`, `OrthogonalArray.isProperOA_constSumPOA`,
  `OrthogonalArray.exists_isProperOA`, `OrthogonalArray.IsProperOA.equiv_constSumPOA`,
  `OrthogonalArray.IsProperOA.range_eq_range_constSumPOA`,
  `OrthogonalArray.IsProperOA.exists_range_eq_range_constSumPOA`: canonical constant-row-sum POA
  construction and uniqueness up to row equivalence.
- `OrthogonalArray.oaThreeTwoTwo`, `OrthogonalArray.rowSum_oaThreeTwoTwo`,
  `OrthogonalArray.isOrthogonalArray_oaThreeTwoTwo`, `OrthogonalArray.isProperOA_oaThreeTwoTwo`,
  `OrthogonalArray.oaThreeThreeTwo`, `OrthogonalArray.isOrthogonalArray_oaThreeThreeTwo`,
  `OrthogonalArray.not_isProperOA_oaThreeThreeTwo`,
  `OrthogonalArray.exists_isProperOA_and_isOrthogonalArray_not_isProperOA`: concrete binary
  `POA(3, 2, 2)` and ternary non-proper `OA(3, 3, 2)` separation witnesses.

## References

* Xianzhang Wu, Minquan Cheng, Congduan Li, Li Chen, *Design of Placement Delivery Arrays for
  Coded Caching with Small Subpacketizations and Flexible Memory Sizes*, arXiv:2106.00480 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Orthogonal arrays -/

namespace OrthogonalArray

section OrthogonalArrayDefs

/-- An array `F : ρ → ι → α` on finite row index type `ρ`, column index type `ι`, and symbol
alphabet `α` is an *orthogonal array* of strength `t` and index `lam` when for every `t`-element
column subset `S ⊆ ι` and every tuple `w : S → α`, there are `lam` rows `r : ρ` whose restriction
`fun i : S ↦ F r i` equals `w`. -/
def IsOrthogonalArray {ρ ι α : Type*} [Fintype ρ] [DecidableEq α]
    (F : ρ → ι → α) (t lam : ℕ) : Prop :=
  ∀ S : Finset ι, S.card = t → ∀ w : S → α,
    (Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w).card = lam

/-- Definitional unfolding of `IsOrthogonalArray`. -/
lemma isOrthogonalArray_def {ρ ι α : Type*} [Fintype ρ] [DecidableEq α]
    (F : ρ → ι → α) (t lam : ℕ) :
    IsOrthogonalArray F t lam ↔
      ∀ S : Finset ι, S.card = t → ∀ w : S → α,
        (Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w).card = lam :=
  Iff.rfl

/-- Characterization of `IsOrthogonalArray F t lam` by fiber cardinalities over `t`-element
column subsets. -/
@[simp, grind =]
lemma isOrthogonalArray_iff {ρ ι α : Type*} [Fintype ρ] [DecidableEq α]
    {F : ρ → ι → α} {t lam : ℕ} :
    IsOrthogonalArray F t lam ↔
      ∀ S : Finset ι, S.card = t → ∀ w : S → α,
        (Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w).card = lam :=
  Iff.rfl

/-- In an orthogonal array `F` of strength `t` and index `lam`, every `t`-tuple `w : S → α` on a
`t`-element column subset `S` occurs as the `S`-restriction of `F r` for `lam` rows `r`. -/
theorem IsOrthogonalArray.card_filter_eq {ρ ι α : Type*} [Fintype ρ] [DecidableEq α]
    {F : ρ → ι → α} {t lam : ℕ} (hF : IsOrthogonalArray F t lam)
    {S : Finset ι} (hS : S.card = t) (w : S → α) :
    (Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w).card = lam :=
  hF S hS w

/-- Equivalence transport for `IsOrthogonalArray` along bijections on rows `eρ : ρ' ≃ ρ`, columns
`eι : ι' ≃ ι`, and symbols `eα : α ≃ α'`. -/
theorem IsOrthogonalArray.reindex {ρ ρ' ι ι' α α' : Type*}
    [Fintype ρ] [Fintype ρ'] [DecidableEq α] [DecidableEq α']
    {F : ρ → ι → α} {t lam : ℕ} (hF : IsOrthogonalArray F t lam)
    (eρ : ρ' ≃ ρ) (eι : ι' ≃ ι) (eα : α ≃ α') :
    IsOrthogonalArray (fun r' i' ↦ eα (F (eρ r') (eι i'))) t lam := by
  intro S' hS' w'
  let S : Finset ι := S'.map eι.toEmbedding
  have hS : S.card = t := (Finset.card_map eι.toEmbedding).trans hS'
  let eS : S' ≃ S :=
    { toFun := fun i' ↦ ⟨eι i'.val, Finset.mem_map_of_mem eι.toEmbedding i'.property⟩
      invFun := fun i ↦ ⟨eι.symm i.val, by
        obtain ⟨i', hi', h⟩ := Finset.mem_map.mp i.property
        exact (eι.symm_apply_eq.mpr h.symm) ▸ hi'⟩
      left_inv := fun i' ↦ Subtype.ext (eι.symm_apply_apply i'.val)
      right_inv := fun i ↦ Subtype.ext (eι.apply_symm_apply i.val) }
  let w : S → α := fun i ↦ eα.symm (w' (eS.symm i))
  rw [← hF.card_filter_eq hS w]
  refine Finset.card_bij (fun r' _ ↦ eρ r') (fun r' hr' ↦ ?_)
    (fun r₁' _ r₂' _ h ↦ eρ.injective h) (fun r hr ↦ ?_)
  · rw [Finset.mem_filter] at hr' ⊢
    refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hi' := congrFun hr'.2 (eS.symm i)
    have heS : eι (eS.symm i).val = i.val := congrArg Subtype.val (eS.apply_symm_apply i)
    dsimp only [w] at hi' ⊢
    rw [heS] at hi'
    exact eα.eq_symm_apply.mpr hi'
  · rw [Finset.mem_filter] at hr
    refine ⟨eρ.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i' ↦ ?_⟩,
      eρ.apply_symm_apply r⟩
    have hi := congrFun hr.2 (eS i')
    dsimp only [w] at hi
    rw [eS.symm_apply_apply] at hi
    dsimp only
    rw [eρ.apply_symm_apply]
    exact (congrArg eα hi).trans (eα.apply_symm_apply (w' i'))

/-- Equivalence invariance of `IsOrthogonalArray` under row, column, and symbol bijections. -/
theorem isOrthogonalArray_reindex_iff {ρ ρ' ι ι' α α' : Type*}
    [Fintype ρ] [Fintype ρ'] [DecidableEq α] [DecidableEq α']
    (F : ρ → ι → α) (t lam : ℕ) (eρ : ρ' ≃ ρ) (eι : ι' ≃ ι) (eα : α ≃ α') :
    IsOrthogonalArray (fun r' i' ↦ eα (F (eρ r') (eι i'))) t lam ↔
      IsOrthogonalArray F t lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex eρ eι eα⟩
  simpa using h.reindex eρ.symm eι.symm eα.symm

/-- The number of rows of an orthogonal array `F : ρ → ι → α` of strength `t ≤ Fintype.card ι`
and index `lam` equals `lam * (Fintype.card α) ^ t`. -/
theorem IsOrthogonalArray.card_rows_eq {ρ ι α : Type*} [Fintype ρ] [Fintype ι] [Fintype α]
    [DecidableEq α] {F : ρ → ι → α} {t lam : ℕ} (hF : IsOrthogonalArray F t lam)
    (ht : t ≤ Fintype.card ι) :
    Fintype.card ρ = lam * (Fintype.card α) ^ t := by
  classical
  obtain ⟨S, -, hS⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using ht)
  have hsum :
      (Finset.univ : Finset ρ).card =
        ∑ w ∈ (Finset.univ : Finset (S → α)),
          ((Finset.univ : Finset ρ).filter fun r : ρ ↦ (fun i : S ↦ F r i) = w).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl fun w _ ↦ ?_, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hS, smul_eq_mul, mul_comm]
  convert hF.card_filter_eq hS w

/-- Strength reduction: an orthogonal array `F : ρ → ι → α` of strength `t ≤ Fintype.card ι` and
index `lam` is also an orthogonal array of strength `s ≤ t` with index
`lam * (Fintype.card α) ^ (t - s)`. -/
theorem IsOrthogonalArray.of_le {ρ ι α : Type*} [Fintype ρ] [Fintype ι] [Fintype α]
    [DecidableEq α] {F : ρ → ι → α} {s t lam : ℕ} (hF : IsOrthogonalArray F t lam)
    (hst : s ≤ t) (ht : t ≤ Fintype.card ι) :
    IsOrthogonalArray F s (lam * (Fintype.card α) ^ (t - s)) := by
  classical
  intro S hS w
  have hts : t - s ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hts
  have hdisj : Disjoint S U :=
    Finset.disjoint_left.mpr fun i hiS hiU ↦ (Finset.mem_sdiff.mp (hUsub hiU)).2 hiS
  let T : Finset ι := S ∪ U
  have hTcard : T.card = t := by
    rw [Finset.card_union_of_disjoint hdisj, hS, hUcard]
    omega
  let R : Finset ρ := Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w
  let W : Finset (T → α) :=
    Finset.univ.filter fun u : T →
        α ↦ (fun i : S ↦ u ⟨i.val, Finset.mem_union_left U i.property⟩) = w
  have hR_maps : ∀ r ∈ R, (fun i : T ↦ F r i.val) ∈ W := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, hr.2⟩
  have hsum :
      R.card = ∑ u ∈ W, (R.filter fun r : ρ ↦ (fun i : T ↦ F r i.val) = u).card :=
    Finset.card_eq_sum_card_fiberwise hR_maps
  have hfiber : ∀ u ∈ W,
      (R.filter fun r : ρ ↦ (fun i : T ↦ F r i.val) = u).card = lam := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hfilt :
        R.filter (fun r : ρ ↦ (fun i : T ↦ F r i.val) = u) =
          Finset.univ.filter (fun r : ρ ↦ (fun i : T ↦ F r i.val) = u) := by
      ext r
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨funext fun i ↦ ?_, h⟩⟩
      calc
        F r i.val = u ⟨i.val, Finset.mem_union_left U i.property⟩ := congrFun h ⟨i.val, _⟩
        _ = w i := congrFun hu.2 i
    rw [hfilt]
    exact hF.card_filter_eq hTcard u
  have hWcard : W.card = (Fintype.card α) ^ (t - s) := by
    let eW : (U → α) ≃ W :=
      { toFun := fun v ↦ ⟨fun i ↦
          if hi : i.val ∈ S then w ⟨i.val, hi⟩
          else v ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ dite_eq_left i.property⟩⟩
        invFun := fun u j ↦ u.val ⟨j.val, Finset.mem_union_right S j.property⟩
        left_inv := fun v ↦ funext fun j ↦ dite_eq_right (Finset.disjoint_right.mp hdisj j.property)
        right_inv := fun u ↦ Subtype.ext (funext fun i ↦ by
          by_cases hi : i.val ∈ S
          · exact (dite_eq_left hi).trans
              (congrFun (Finset.mem_filter.mp u.property).2 ⟨i.val, hi⟩).symm
          · exact dite_eq_right hi) }
    rw [← Fintype.card_coe W, Fintype.card_congr eW.symm, Fintype.card_fun,
      Fintype.card_coe, hUcard]
  have hR_eq : R.card = lam * (Fintype.card α) ^ (t - s) := by
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, hWcard, smul_eq_mul, mul_comm]
  convert hR_eq

/-- An orthogonal array `F : ρ → ι → α` of strength `1 ≤ t ≤ Fintype.card ι` and index `1` has
pairwise distinct rows (`Function.Injective F`). -/
theorem IsOrthogonalArray.injective_of_index_one {ρ ι α : Type*} [Fintype ρ] [Fintype ι]
    [DecidableEq α] {F : ρ → ι → α} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card ι) (hF : IsOrthogonalArray F t 1) :
    Function.Injective F := by
  intro r₁ r₂ h
  obtain ⟨S, -, hS⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using ht₂)
  have : Nonempty S := Finset.Nonempty.coe_sort (Finset.card_pos.mp (hS ▸ ht₁))
  let w : S → α := fun i ↦ F r₁ i
  have hcard : (Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w).card ≤ 1 :=
    (hF.card_filter_eq hS w).le
  have hr₁ : r₁ ∈ Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hr₂ : r₂ ∈ Finset.univ.filter fun r : ρ ↦ (fun i : S ↦ F r i) = w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ (congrFun h i.val).symm⟩
  exact Finset.card_le_one.mp hcard r₁ hr₁ r₂ hr₂

/-- A `3`-column array `F : ρ → Fin 3 → α` is an orthogonal array of strength `2` and index `1` if
and only if `F` has pairwise distinct rows (`Function.Injective F`) and its row set `Set.range F`
satisfies `LatinSquare.IsOrthogonalArray3`. -/
theorem isOrthogonalArray_two_one_iff_isOrthogonalArray3 {ρ α : Type*}
    [Fintype ρ] [DecidableEq α] (F : ρ → Fin 3 → α) :
    IsOrthogonalArray F 2 1 ↔
      Function.Injective F ∧ LatinSquare.IsOrthogonalArray3 (Set.range F) := by
  refine ⟨fun hF ↦ ⟨hF.injective_of_index_one (by decide) (by decide), ?_⟩, fun ⟨hinj, h3⟩ ↦ ?_⟩
  · rw [LatinSquare.isOrthogonalArray3_iff]
    intro i j hij a b
    let S : Finset (Fin 3) := {i, j}
    have hS : S.card = 2 := Finset.card_pair hij
    let w : S → α := fun k ↦ if k.val = i then a else b
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (hF.card_filter_eq hS w)
    have hr₀_mem : r₀ ∈ Finset.univ.filter fun r : ρ ↦ (fun k : S ↦ F r k) = w :=
      hr₀ ▸ Finset.mem_singleton_self r₀
    have hw_eq : (fun k : S ↦ F r₀ k) = w := (Finset.mem_filter.mp hr₀_mem).2
    refine ⟨F r₀, ⟨⟨r₀, rfl⟩, ?_, ?_⟩, fun t ⟨⟨r, hr⟩, hti, htj⟩ ↦ ?_⟩
    · simpa [S, w] using congrFun hw_eq ⟨i, Finset.mem_insert_self i {j}⟩
    · simpa [S, w, hij.symm] using
        congrFun hw_eq ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    · have hr_mem : r ∈ Finset.univ.filter fun r' : ρ ↦ (fun k : S ↦ F r' k) = w := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, funext fun k ↦ ?_⟩
        rcases Finset.mem_insert.mp k.property with hki | hkj
        · dsimp only [w]
          rw [ite_eq_left hki, hki, hr, hti]
        · have hkj' : k.val = j := Finset.mem_singleton.mp hkj
          dsimp only [w]
          rw [ite_eq_right (by rw [hkj']; exact hij.symm), hkj', hr, htj]
      rw [hr₀, Finset.mem_singleton] at hr_mem
      rw [← hr, hr_mem]
  · rw [isOrthogonalArray_iff]
    intro S hS w
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS
    let a : α := w ⟨i, Finset.mem_insert_self i {j}⟩
    let b : α := w ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    obtain ⟨t, ⟨⟨r₀, rfl⟩, hti, htj⟩, huniq⟩ := h3 i j hij a b
    have hfilt :
        (Finset.univ.filter fun r : ρ ↦
          (fun k : ({i, j} : Finset (Fin 3)) ↦ F r k) = w) = {r₀} := by
      ext r
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hrw⟩ ↦ ?_, fun hrr₀ ↦ ⟨Finset.mem_univ _, funext fun k ↦ ?_⟩⟩
      · have hri : F r i = a := congrFun hrw ⟨i, Finset.mem_insert_self i {j}⟩
        have hrj : F r j = b :=
          congrFun hrw ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
        exact hinj (huniq (F r) ⟨⟨r, rfl⟩, hri, hrj⟩)
      · subst hrr₀
        rcases Finset.mem_insert.mp k.property with hki | hkj
        · have hk : k = ⟨i, Finset.mem_insert_self i {j}⟩ := Subtype.ext hki
          simpa [hk, a] using hti
        · have hk : k = ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ :=
            Subtype.ext (Finset.mem_singleton.mp hkj)
          simpa [hk, b] using htj
    rw [hfilt, Finset.card_singleton]

/-- For a row-injective `3`-column array `F : ρ → Fin 3 → α`, `IsOrthogonalArray F 2 1` is
equivalent to `LatinSquare.IsOrthogonalArray3 (Set.range F)`. -/
theorem isOrthogonalArray_two_one_iff_of_injective {ρ α : Type*}
    [Fintype ρ] [DecidableEq α] {F : ρ → Fin 3 → α}
    (hF : Function.Injective F) :
    IsOrthogonalArray F 2 1 ↔ LatinSquare.IsOrthogonalArray3 (Set.range F) := by
  rw [isOrthogonalArray_two_one_iff_isOrthogonalArray3]
  exact and_iff_right hF

/-- A subset `T : Set (Fin 3 → α)` with `[Fintype T]` satisfies `LatinSquare.IsOrthogonalArray3 T`
if and only if its canonical subtype array `(t : T) ↦ t.1` satisfies `IsOrthogonalArray _ 2 1`. -/
theorem isOrthogonalArray_subtype_two_one_iff_isOrthogonalArray3 {α : Type*}
    [DecidableEq α] (T : Set (Fin 3 → α)) [Fintype T] :
    IsOrthogonalArray (fun (t : T) (i : Fin 3) ↦ t.val i) 2 1 ↔
      LatinSquare.IsOrthogonalArray3 T := by
  rw [isOrthogonalArray_two_one_iff_of_injective Subtype.coe_injective, Subtype.range_coe]

end OrthogonalArrayDefs

end OrthogonalArray

/-- The `(row, column, symbol)` triple set of any finite `LatinSquare α` forms a strength-`2`,
index-`1` orthogonal array. -/
theorem LatinSquare.isOrthogonalArray_tripleSet {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) :
    OrthogonalArray.IsOrthogonalArray
      (fun (t : {t : Fin 3 → α | L (t 0) (t 1) = t 2}) (i : Fin 3) ↦ t.val i) 2 1 :=
  (OrthogonalArray.isOrthogonalArray_subtype_two_one_iff_isOrthogonalArray3
    {t : Fin 3 → α | L (t 0) (t 1) = t 2}).mpr L.isOrthogonalArray3_tripleSet

/-! ### Proper orthogonal arrays -/

namespace OrthogonalArray

section ProperOADefs

/-- An array `F : ρ → ι → A` taking values in a finite additive commutative monoid `A` is a
*proper orthogonal array* (`POA(|ι|, |A|, |ι| - 1)`) when `F` is an orthogonal array of strength
`Fintype.card ι - 1` and index `1` and all rows of `F` have the same sum `∑ i : ι, F r i`. -/
def IsProperOA {ρ ι A : Type*} [Fintype ρ] [Fintype ι] [DecidableEq A]
    [AddCommMonoid A] (F : ρ → ι → A) : Prop :=
  IsOrthogonalArray F (Fintype.card ι - 1) 1 ∧ ∃ c : A, ∀ r : ρ, ∑ i : ι, F r i = c

/-- Definitional unfolding of `IsProperOA`. -/
lemma isProperOA_def {ρ ι A : Type*} [Fintype ρ] [Fintype ι] [DecidableEq A]
    [AddCommMonoid A] (F : ρ → ι → A) :
    IsProperOA F ↔
      IsOrthogonalArray F (Fintype.card ι - 1) 1 ∧ ∃ c : A, ∀ r : ρ, ∑ i : ι, F r i = c :=
  Iff.rfl

/-- Characterization of `IsProperOA F` as an orthogonal array of strength `Fintype.card ι - 1`
and index `1` with constant row sum. -/
@[simp, grind =]
lemma isProperOA_iff {ρ ι A : Type*} [Fintype ρ] [Fintype ι] [DecidableEq A]
    [AddCommMonoid A] {F : ρ → ι → A} :
    IsProperOA F ↔
      IsOrthogonalArray F (Fintype.card ι - 1) 1 ∧ ∃ c : A, ∀ r : ρ, ∑ i : ι, F r i = c :=
  Iff.rfl

/-- A proper orthogonal array `F : ρ → ι → A` is an orthogonal array of strength
`Fintype.card ι - 1` and index `1`. -/
theorem IsProperOA.isOrthogonalArray {ρ ι A : Type*} [Fintype ρ] [Fintype ι]
    [DecidableEq A] [AddCommMonoid A] {F : ρ → ι → A} (hF : IsProperOA F) :
    IsOrthogonalArray F (Fintype.card ι - 1) 1 :=
  hF.1

/-- Every proper orthogonal array `F : ρ → ι → A` has a constant row sum `c : A`. -/
theorem IsProperOA.exists_rowSum_eq {ρ ι A : Type*} [Fintype ρ] [Fintype ι]
    [DecidableEq A] [AddCommMonoid A] {F : ρ → ι → A} (hF : IsProperOA F) :
    ∃ c : A, ∀ r : ρ, ∑ i : ι, F r i = c :=
  hF.2

/-- A proper orthogonal array `F : ρ → ι → A` with `2 ≤ Fintype.card ι` has pairwise distinct
rows (`Function.Injective F`). -/
theorem IsProperOA.injective {ρ ι A : Type*} [Fintype ρ] [Fintype ι]
    [DecidableEq A] [AddCommMonoid A] {F : ρ → ι → A} (hF : IsProperOA F)
    (hι : 2 ≤ Fintype.card ι) :
    Function.Injective F :=
  hF.isOrthogonalArray.injective_of_index_one (by omega) (Nat.sub_le _ _)

/-- A proper orthogonal array `F : ρ → ι → A` has `(Fintype.card A) ^ (Fintype.card ι - 1)`
rows. -/
theorem IsProperOA.card_rows_eq {ρ ι A : Type*} [Fintype ρ] [Fintype ι] [Fintype A]
    [DecidableEq A] [AddCommMonoid A] {F : ρ → ι → A} (hF : IsProperOA F) :
    Fintype.card ρ = (Fintype.card A) ^ (Fintype.card ι - 1) := by
  simpa using hF.isOrthogonalArray.card_rows_eq (Nat.sub_le _ _)

/-- Transport of `IsProperOA` along bijections `eρ : ρ' ≃ ρ` on rows, `eι : ι' ≃ ι` on columns,
and an additive equivalence `eA : A ≃+ A'` on symbols. -/
theorem IsProperOA.reindex {ρ ρ' ι ι' A A' : Type*}
    [Fintype ρ] [Fintype ρ'] [Fintype ι] [Fintype ι']
    [DecidableEq A] [DecidableEq A'] [AddCommMonoid A] [AddCommMonoid A']
    {F : ρ → ι → A} (hF : IsProperOA F)
    (eρ : ρ' ≃ ρ) (eι : ι' ≃ ι) (eA : A ≃+ A') :
    IsProperOA (fun r' i' ↦ eA (F (eρ r') (eι i'))) := by
  refine ⟨?_, ?_⟩
  · have hcard : Fintype.card ι' - 1 = Fintype.card ι - 1 := by
      rw [Fintype.card_congr eι]
    rw [hcard]
    exact hF.isOrthogonalArray.reindex eρ eι eA.toEquiv
  · obtain ⟨c, hc⟩ := hF.exists_rowSum_eq
    refine ⟨eA c, fun r' ↦ ?_⟩
    rw [← map_sum, Equiv.sum_comp eι (fun i ↦ F (eρ r') i), hc (eρ r')]

end ProperOADefs

/-! ### Canonical constant-row-sum POA construction and classification -/

section ConstSumPOA

private lemma constSumRow_sum {m q : ℕ} (hm : 1 ≤ m) (x : ZMod q)
    (f : Fin (m - 1) → ZMod q) :
    ∑ i : Fin m,
      (Fin.snoc f (x - ∑ j : Fin (m - 1), f j) : Fin ((m - 1) + 1) → ZMod q)
        (finCongr (Nat.sub_add_cancel hm).symm i) = x := by
  let e : Fin m ≃ Fin ((m - 1) + 1) := finCongr (Nat.sub_add_cancel hm).symm
  let g : Fin ((m - 1) + 1) → ZMod q := Fin.snoc f (x - ∑ j : Fin (m - 1), f j)
  calc
    ∑ i : Fin m, g (e i)
      = ∑ k : Fin ((m - 1) + 1), g k := Equiv.sum_comp e g
    _ = (∑ k : Fin (m - 1), g k.castSucc) + g (Fin.last (m - 1)) := Fin.sum_univ_castSucc g
    _ = (∑ j : Fin (m - 1), f j) + (x - ∑ j : Fin (m - 1), f j) := by
        simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
    _ = x := add_sub_cancel _ x

private lemma constSumRow_inj {m q : ℕ} (hm : 1 ≤ m) (x : ZMod q) :
    Function.Injective (fun f : Fin (m - 1) → ZMod q ↦
      (Fin.snoc f (x - ∑ j : Fin (m - 1), f j) : Fin ((m - 1) + 1) → ZMod q) ∘
        finCongr (Nat.sub_add_cancel hm).symm) := fun f₁ f₂ h ↦ funext fun k ↦ by
  have hk := congrFun h ⟨k.val, by omega⟩
  have hcast :
      finCongr (Nat.sub_add_cancel hm).symm ⟨k.val, by omega⟩ = k.castSucc :=
    Fin.ext rfl
  simpa only [Function.comp_apply, hcast, Fin.snoc_castSucc] using hk

private lemma eq_constSumRow_of_sum_eq {m q : ℕ} (hm : 1 ≤ m) {x : ZMod q}
    {v : Fin m → ZMod q} (hv : ∑ i : Fin m, v i = x) :
    v =
      (Fin.snoc (fun k : Fin (m - 1) ↦ v ⟨k.val, by omega⟩)
        (x - ∑ j : Fin (m - 1), v ⟨j.val, by omega⟩) : Fin ((m - 1) + 1) → ZMod q) ∘
        finCongr (Nat.sub_add_cancel hm).symm := by
  let f : Fin (m - 1) → ZMod q := fun k ↦ v ⟨k.val, by omega⟩
  have hsum_split :
      (∑ k : Fin (m - 1), f k) + v ⟨m - 1, by omega⟩ = x := by
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
    calc
      (∑ k : Fin (m - 1), f k) + v ⟨m - 1, by omega⟩
        = (∑ k : Fin (m - 1), v (e k.castSucc)) + v (e (Fin.last (m - 1))) := rfl
      _ = ∑ j : Fin ((m - 1) + 1), v (e j) :=
          (Fin.sum_univ_castSucc (fun j : Fin ((m - 1) + 1) ↦ v (e j))).symm
      _ = ∑ i : Fin m, v i := Equiv.sum_comp e v
      _ = x := hv
  ext ⟨i, hi⟩
  by_cases hik : i < m - 1
  · have hcast :
        finCongr (Nat.sub_add_cancel hm).symm ⟨i, hi⟩ = (⟨i, hik⟩ : Fin (m - 1)).castSucc :=
      Fin.ext rfl
    simp only [Function.comp_apply, hcast, Fin.snoc_castSucc]
  · have him : i = m - 1 := by omega
    subst him
    have hlast :
        finCongr (Nat.sub_add_cancel hm).symm ⟨m - 1, hi⟩ = Fin.last (m - 1) :=
      Fin.ext rfl
    simp only [Function.comp_apply, hlast, Fin.snoc_last]
    exact eq_sub_of_add_eq' hsum_split

/-- Canonical `q ^ (m - 1) × m` array over `ZMod q` whose rows (for `2 ≤ m`) extend each
`(m - 1)`-tuple `f : Fin (m - 1) → ZMod q` by appending the check coordinate
`x - ∑ i : Fin (m - 1), f i` via `Fin.snoc`, yielding a proper orthogonal array
`POA(m, q, m - 1)` with constant row sum `x`. -/
noncomputable def constSumPOA (m q : ℕ) [NeZero q] (x : ZMod q) :
    Fin (q ^ (m - 1)) → Fin m → ZMod q :=
  if hm : 1 ≤ m then
    fun r ↦
      let f : Fin (m - 1) → ZMod q :=
        (Fintype.equivFinOfCardEq (by simp :
          Fintype.card (Fin (m - 1) → ZMod q) = q ^ (m - 1))).symm r
      (Fin.snoc f (x - ∑ j : Fin (m - 1), f j) : Fin ((m - 1) + 1) → ZMod q) ∘
        finCongr (Nat.sub_add_cancel hm).symm
  else
    fun _ i ↦ Fin.elim0 (finCongr (by omega : m = 0) i)

/-- Definitional unfolding of `OrthogonalArray.constSumPOA`. -/
lemma constSumPOA_def (m q : ℕ) [NeZero q] (x : ZMod q) :
    constSumPOA m q x =
      if hm : 1 ≤ m then
        fun r ↦
          let f : Fin (m - 1) → ZMod q :=
            (Fintype.equivFinOfCardEq (by simp :
              Fintype.card (Fin (m - 1) → ZMod q) = q ^ (m - 1))).symm r
          (Fin.snoc f (x - ∑ j : Fin (m - 1), f j) : Fin ((m - 1) + 1) → ZMod q) ∘
            finCongr (Nat.sub_add_cancel hm).symm
      else
        fun _ i ↦ Fin.elim0 (finCongr (by omega : m = 0) i) :=
  rfl

/-- Every row of `OrthogonalArray.constSumPOA m q x` (`1 ≤ m`) sums to `x`. -/
theorem sum_constSumPOA_row {m q : ℕ} [NeZero q] (hm : 1 ≤ m) (x : ZMod q)
    (r : Fin (q ^ (m - 1))) :
    ∑ i : Fin m, constSumPOA m q x r i = x := by
  simp only [constSumPOA, dite_eq_left hm]
  exact constSumRow_sum hm x _

/-- For `1 ≤ m`, the rows of `OrthogonalArray.constSumPOA m q x` are pairwise distinct. -/
theorem constSumPOA_injective {m q : ℕ} [NeZero q] (hm : 1 ≤ m) (x : ZMod q) :
    Function.Injective (constSumPOA m q x) := by
  simp only [constSumPOA, dite_eq_left hm]
  exact (constSumRow_inj hm x).comp (Fintype.equivFinOfCardEq _).symm.injective

/-- For `1 ≤ m`, the set of rows of `OrthogonalArray.constSumPOA m q x` coincides with the affine
hyperplane of all vectors in `Fin m → ZMod q` whose coordinates sum to `x`. -/
theorem range_constSumPOA {m q : ℕ} [NeZero q] (hm : 1 ≤ m) (x : ZMod q) :
    Set.range (constSumPOA m q x) = {v : Fin m → ZMod q | ∑ i : Fin m, v i = x} := by
  ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq, constSumPOA, dite_eq_left hm]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ constSumRow_sum hm x _, fun hv ↦ ?_⟩
  let e := Fintype.equivFinOfCardEq (by simp :
    Fintype.card (Fin (m - 1) → ZMod q) = q ^ (m - 1))
  refine ⟨e (fun k : Fin (m - 1) ↦ v ⟨k.val, by omega⟩), ?_⟩
  rw [e.symm_apply_apply]
  exact (eq_constSumRow_of_sum_eq hm hv).symm

/-- For `1 ≤ m`, every vector `v : Fin m → ZMod q` whose coordinates sum to `x` occurs as a
unique row of `OrthogonalArray.constSumPOA m q x`. -/
theorem existsUnique_constSumPOA_eq {m q : ℕ} [NeZero q] (hm : 1 ≤ m) (x : ZMod q)
    {v : Fin m → ZMod q} (hv : ∑ i : Fin m, v i = x) :
    ∃! r : Fin (q ^ (m - 1)), constSumPOA m q x r = v := by
  obtain ⟨r, hr⟩ := (range_constSumPOA hm x).ge hv
  exact ⟨r, hr, fun r' hr' ↦ constSumPOA_injective hm x (hr'.trans hr.symm)⟩

/-- For `2 ≤ m` and `2 ≤ q`, `OrthogonalArray.constSumPOA m q x` is an orthogonal array of
strength `m - 1` and index `1`. -/
theorem isOrthogonalArray_constSumPOA {m q : ℕ} [NeZero q] (hm : 2 ≤ m) (hq : 2 ≤ q)
    (x : ZMod q) :
    IsOrthogonalArray (constSumPOA m q x) (m - 1) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hm₁ : 1 ≤ m := by omega
  rw [isOrthogonalArray_iff]
  intro S hS w
  have hsdiff : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hsdiff
  have hmem_iff : ∀ k : Fin m, k ∈ S ↔ k ≠ j₀ := fun k ↦ by
    have hk : k ∈ Finset.univ \ S ↔ k = j₀ := by rw [hj₀, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
    exact (not_iff_comm.mp hk).symm
  have hj₀_not : j₀ ∉ S := (hmem_iff j₀).not.mpr fun h ↦ h rfl
  have herase_eq : Finset.univ.erase j₀ = S := by
    ext k
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, hmem_iff]
  let v₀ : Fin m → ZMod (k + 2) := fun i ↦
    if hi : i ∈ S then w ⟨i, hi⟩ else x - ∑ s : S, w s
  have hv₀_sum : ∑ i : Fin m, v₀ i = x := by
    rw [← Finset.add_sum_erase Finset.univ v₀ (Finset.mem_univ j₀)]
    have hj₀_val : v₀ j₀ = x - ∑ s : S, w s := dite_eq_right hj₀_not
    have herase_sum : ∑ i ∈ Finset.univ.erase j₀, v₀ i = ∑ s : S, w s := by
      rw [herase_eq, ← Finset.sum_coe_sort S v₀]
      exact Finset.sum_congr rfl fun s _ ↦ dite_eq_left s.property
    rw [hj₀_val, herase_sum, sub_add_cancel]
  obtain ⟨r₀, hr₀, hr₀_uniq⟩ := existsUnique_constSumPOA_eq hm₁ x hv₀_sum
  have hfilt :
      (Finset.univ.filter fun r : Fin ((k + 2) ^ (m - 1)) ↦
        (fun i : S ↦ constSumPOA m (k + 2) x r i) = w) = {r₀} := by
    ext r
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hrw⟩ ↦ hr₀_uniq r (funext fun i ↦ ?_), fun hrr₀ ↦ ?_⟩
    · by_cases hi : i ∈ S
      · rw [congrFun hrw ⟨i, hi⟩]
        dsimp only [v₀]
        rw [dite_eq_left hi]
      · have hij₀ : i = j₀ := not_ne_iff.mp ((hmem_iff i).not.mp hi)
        rcases hij₀.symm with rfl
        have hr_sum :
            ∑ s : Fin m, constSumPOA m (k + 2) x r s = x :=
          sum_constSumPOA_row hm₁ x r
        rw [← Finset.add_sum_erase Finset.univ (constSumPOA m (k + 2) x r)
          (Finset.mem_univ j₀)] at hr_sum
        have herase_r :
            ∑ s ∈ Finset.univ.erase j₀, constSumPOA m (k + 2) x r s = ∑ s : S, w s := by
          rw [herase_eq, ← Finset.sum_coe_sort S (constSumPOA m (k + 2) x r)]
          exact Finset.sum_congr rfl fun s _ ↦ congrFun hrw s
        rw [herase_r] at hr_sum
        dsimp only [v₀]
        rw [dite_eq_right hj₀_not]
        exact eq_sub_of_add_eq hr_sum
    · subst hrr₀
      refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
      rw [hr₀]
      exact dite_eq_left i.property
  rw [hfilt, Finset.card_singleton]

/-- For `2 ≤ m` and `2 ≤ q`, `OrthogonalArray.constSumPOA m q x` is a proper orthogonal array
`POA(m, q, m - 1)` with constant row sum `x`. -/
theorem isProperOA_constSumPOA {m q : ℕ} [NeZero q] (hm : 2 ≤ m) (hq : 2 ≤ q) (x : ZMod q) :
    IsProperOA (constSumPOA m q x) := by
  rw [isProperOA_iff, Fintype.card_fin]
  exact ⟨isOrthogonalArray_constSumPOA hm hq x, ⟨x, sum_constSumPOA_row (by omega) x⟩⟩

/-- Existence of proper orthogonal arrays: for all `2 ≤ m`, `2 ≤ q`, and `x : ZMod q`, there
exists a `q ^ (m - 1) × m` proper orthogonal array over `ZMod q` whose rows all sum to `x`. -/
theorem exists_isProperOA {m q : ℕ} [NeZero q] (hm : 2 ≤ m) (hq : 2 ≤ q) (x : ZMod q) :
    ∃ F : Fin (q ^ (m - 1)) → Fin m → ZMod q, IsProperOA F ∧ ∀ r, ∑ i, F r i = x :=
  ⟨constSumPOA m q x, isProperOA_constSumPOA hm hq x, sum_constSumPOA_row (by omega) x⟩

end ConstSumPOA

section ProperOAClassification

/-- Every proper orthogonal array `F : ρ → Fin m → ZMod q` (`2 ≤ m`, `2 ≤ q`) with constant row sum
`x` is row-equivalent via a bijection `e : ρ ≃ Fin (q ^ (m - 1))` to
`OrthogonalArray.constSumPOA m q x`. -/
theorem IsProperOA.equiv_constSumPOA {ρ : Type*} [Fintype ρ] {m q : ℕ} [NeZero q]
    {F : ρ → Fin m → ZMod q} (hF : IsProperOA F) (hm : 2 ≤ m) (hq : 2 ≤ q)
    {x : ZMod q} (hsum : ∀ r : ρ, ∑ i : Fin m, F r i = x) :
    ∃ e : ρ ≃ Fin (q ^ (m - 1)),
      ∀ (r : ρ) (i : Fin m), F r i = constSumPOA m q x (e r) i := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hm₁ : 1 ≤ m := by omega
  have hex :
      ∀ r : ρ, ∃! s : Fin ((k + 2) ^ (m - 1)),
        constSumPOA m (k + 2) x s = F r :=
    fun r ↦ existsUnique_constSumPOA_eq hm₁ x (hsum r)
  let φ : ρ → Fin ((k + 2) ^ (m - 1)) := fun r ↦ Classical.choose (hex r).exists
  have hφ_spec : ∀ r : ρ, constSumPOA m (k + 2) x (φ r) = F r :=
    fun r ↦ Classical.choose_spec (hex r).exists
  have hφ_inj : Function.Injective φ := fun r₁ r₂ h ↦ by
    have hF_eq : F r₁ = F r₂ := (hφ_spec r₁).symm.trans (h ▸ hφ_spec r₂)
    exact hF.injective (by simpa using hm) hF_eq
  have hcard : Fintype.card ρ = Fintype.card (Fin ((k + 2) ^ (m - 1))) := by
    rw [hF.card_rows_eq, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  refine ⟨Equiv.ofBijective φ hφ_bij, fun r i ↦ ?_⟩
  exact (congrFun (hφ_spec r) i).symm

/-- Every proper orthogonal array `F : ρ → Fin m → ZMod q` (`2 ≤ m`, `2 ≤ q`) with constant row sum
`x` has the exact same set of rows as `OrthogonalArray.constSumPOA m q x`. -/
theorem IsProperOA.range_eq_range_constSumPOA {ρ : Type*} [Fintype ρ] {m q : ℕ} [NeZero q]
    {F : ρ → Fin m → ZMod q} (hF : IsProperOA F) (hm : 2 ≤ m) (hq : 2 ≤ q)
    {x : ZMod q} (hsum : ∀ r : ρ, ∑ i : Fin m, F r i = x) :
    Set.range F = Set.range (constSumPOA m q x) := by
  obtain ⟨e, he⟩ := hF.equiv_constSumPOA hm hq hsum
  ext v
  simp only [Set.mem_range]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨e r, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨e.symm s, ?_⟩⟩
  · ext i
    exact (he r i).symm.trans (congrFun hr i)
  · ext i
    rw [he (e.symm s) i, e.apply_symm_apply]
    exact congrFun hs i

/-- Every proper orthogonal array `F : ρ → Fin m → ZMod q` (`2 ≤ m`, `2 ≤ q`) has the same set of
rows as `OrthogonalArray.constSumPOA m q x` for some `x : ZMod q`. -/
theorem IsProperOA.exists_range_eq_range_constSumPOA {ρ : Type*} [Fintype ρ] {m q : ℕ} [NeZero q]
    {F : ρ → Fin m → ZMod q} (hF : IsProperOA F) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    ∃ x : ZMod q, Set.range F = Set.range (constSumPOA m q x) :=
  let ⟨x, hx⟩ := hF.exists_rowSum_eq
  ⟨x, hF.range_eq_range_constSumPOA hm hq hx⟩

end ProperOAClassification

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Concrete `4 × 3` binary array `((1, 1, 0), (0, 0, 0), (1, 0, 1), (0, 1, 1))` over `ZMod 2`,
forming a proper orthogonal array `POA(3, 2, 2)` with constant row sum `0`. -/
def oaThreeTwoTwo : Fin 4 → Fin 3 → ZMod 2
  | 0 => ![1, 1, 0]
  | 1 => ![0, 0, 0]
  | 2 => ![1, 0, 1]
  | 3 => ![0, 1, 1]

/-- Every row of `OrthogonalArray.oaThreeTwoTwo` sums to `0` in `ZMod 2`. -/
theorem rowSum_oaThreeTwoTwo (r : Fin 4) : ∑ i : Fin 3, oaThreeTwoTwo r i = 0 := by
  revert r
  decide

/-- `OrthogonalArray.oaThreeTwoTwo` is an orthogonal array of strength `2` and index `1` on `3`
binary columns (`OA(3, 2, 2)`). -/
theorem isOrthogonalArray_oaThreeTwoTwo : IsOrthogonalArray oaThreeTwoTwo 2 1 := by
  rw [isOrthogonalArray_two_one_iff_isOrthogonalArray3]
  refine ⟨by decide, ?_⟩
  have hrange : Set.range oaThreeTwoTwo = (LatinSquare.add (ZMod 2)).tripleSet := by
    ext t
    simp only [Set.mem_range, LatinSquare.mem_tripleSet_iff, LatinSquare.add_apply]
    revert t
    decide
  rw [hrange]
  exact (LatinSquare.add (ZMod 2)).isOrthogonalArray3_tripleSet

/-- `OrthogonalArray.oaThreeTwoTwo` is a proper orthogonal array `POA(3, 2, 2)`. -/
theorem isProperOA_oaThreeTwoTwo : IsProperOA oaThreeTwoTwo :=
  ⟨isOrthogonalArray_oaThreeTwoTwo, ⟨0, rowSum_oaThreeTwoTwo⟩⟩

/-- Concrete `9 × 3` ternary array `((0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 2),
(1, 2, 0), (2, 0, 2), (2, 1, 0), (2, 2, 1))` over `ZMod 3`, forming an orthogonal array
`OA(3, 3, 2)` that is not a proper orthogonal array. -/
def oaThreeThreeTwo : Fin 9 → Fin 3 → ZMod 3
  | 0 => ![0, 0, 0]
  | 1 => ![0, 1, 1]
  | 2 => ![0, 2, 2]
  | 3 => ![1, 0, 1]
  | 4 => ![1, 1, 2]
  | 5 => ![1, 2, 0]
  | 6 => ![2, 0, 2]
  | 7 => ![2, 1, 0]
  | 8 => ![2, 2, 1]

/-- `OrthogonalArray.oaThreeThreeTwo` is an orthogonal array of strength `2` and index `1` on `3`
ternary columns (`OA(3, 3, 2)`). -/
theorem isOrthogonalArray_oaThreeThreeTwo : IsOrthogonalArray oaThreeThreeTwo 2 1 := by
  rw [isOrthogonalArray_two_one_iff_isOrthogonalArray3]
  refine ⟨by decide, ?_⟩
  have hrow_add : ∀ r : Fin 9, oaThreeThreeTwo r 0 + oaThreeThreeTwo r 1 = oaThreeThreeTwo r 2 := by
    decide
  have hpair :
      ∀ a b : ZMod 3,
        ∃ r : Fin 9, oaThreeThreeTwo r = ![a, b, a + b] := by
    decide
  have hrange : Set.range oaThreeThreeTwo = (LatinSquare.add (ZMod 3)).tripleSet := by
    ext t
    simp only [Set.mem_range, LatinSquare.mem_tripleSet_iff, LatinSquare.add_apply]
    refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ hrow_add r, fun ht ↦ ?_⟩
    obtain ⟨r, hr⟩ := hpair (t 0) (t 1)
    refine ⟨r, hr.trans ?_⟩
    ext ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact ht
    | _ + 3 => omega
  rw [hrange]
  exact (LatinSquare.add (ZMod 3)).isOrthogonalArray3_tripleSet

/-- `OrthogonalArray.oaThreeThreeTwo` is not a proper orthogonal array: row `0` sums to `0` while
row `1` sums to `2` in `ZMod 3`. -/
theorem not_isProperOA_oaThreeThreeTwo : ¬ IsProperOA oaThreeThreeTwo := by
  intro h
  obtain ⟨c, hc⟩ := h.exists_rowSum_eq
  have h0 : ∑ i : Fin 3, oaThreeThreeTwo 0 i = 0 := by decide
  have h1 : ∑ i : Fin 3, oaThreeThreeTwo 1 i = 2 := by decide
  have h02 : (0 : ZMod 3) = 2 := h0.symm.trans ((hc 0).trans ((hc 1).symm.trans h1))
  exact absurd h02 (by decide)

/-- On the nontrivial carrier `Fin 9 → Fin 3 → ZMod 3`, `IsProperOA` is strictly stronger than
`IsOrthogonalArray _ 2 1`: `constSumPOA 3 3 0` is a proper orthogonal array whereas
`oaThreeThreeTwo` is a strength-`2`, index-`1` orthogonal array that is not proper. -/
theorem exists_isProperOA_and_isOrthogonalArray_not_isProperOA :
    (∃ F : Fin 9 → Fin 3 → ZMod 3, IsProperOA F) ∧
      ∃ G : Fin 9 → Fin 3 → ZMod 3, IsOrthogonalArray G 2 1 ∧ ¬ IsProperOA G :=
  ⟨⟨constSumPOA 3 3 0, isProperOA_constSumPOA (by decide) (by decide) 0⟩,
    ⟨oaThreeThreeTwo, isOrthogonalArray_oaThreeThreeTwo, not_isProperOA_oaThreeThreeTwo⟩⟩

end Witnesses

end OrthogonalArray
