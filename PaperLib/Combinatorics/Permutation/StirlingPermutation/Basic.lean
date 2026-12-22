module

public import PaperLib.Combinatorics.ParkingFunction.UnitInterval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stirling Permutations

This module develops the foundational combinatorial theory of Stirling permutations of order `n`
(`PaperLib.Combinatorics.IsStirlingPermutation` and `PaperLib.Combinatorics.StirlingPermutation`),
i.e., words of length `2 * n` over `Fin n` in which every value `v : Fin n` occurs exactly twice
and every letter strictly between the two occurrences of `v` is strictly greater than `v`.

We establish the first- and second-occurrence position API (`firstPos`, `secondPos`, `IsFirstOcc`,
`IsSecondOcc`), the canonical word `canonStirling`, the parking-function embedding
`StirlingPermutation.toParking` with exact total displacement `n ^ 2`, the pair-insertion
bijection `insertPairEquiv` yielding the Gessel–Stanley double-factorial enumeration
`∏ k ∈ Finset.range n, (2 * k + 1)`, and nontrivial separating examples on `n = 2`.

## Main declarations

* `PaperLib.Combinatorics.IsStirlingPermutation`,
  `PaperLib.Combinatorics.isStirlingPermutation_def`,
  `PaperLib.Combinatorics.isStirlingPermutation_iff`,
  `PaperLib.Combinatorics.instDecidableIsStirlingPermutation`:
  decidable Stirling permutation predicate on `Fin (2 * n) → Fin n`.
* `PaperLib.Combinatorics.StirlingPermutation`,
  `PaperLib.Combinatorics.StirlingPermutation.instFunLike`,
  `PaperLib.Combinatorics.StirlingPermutation.instDecidableEq`,
  `PaperLib.Combinatorics.StirlingPermutation.instFintype`,
  `PaperLib.Combinatorics.StirlingPermutation.isStirlingPermutation`,
  `PaperLib.Combinatorics.StirlingPermutation.count_eq_two`,
  `PaperLib.Combinatorics.StirlingPermutation.stirling`:
  bundled type of Stirling permutations of order `n` with `FunLike`, `DecidableEq`, and `Fintype`.
* `PaperLib.Combinatorics.StirlingPermutation.firstPos`,
  `PaperLib.Combinatorics.StirlingPermutation.secondPos`,
  `PaperLib.Combinatorics.StirlingPermutation.apply_firstPos`,
  `PaperLib.Combinatorics.StirlingPermutation.apply_secondPos`,
  `PaperLib.Combinatorics.StirlingPermutation.firstPos_lt_secondPos`,
  `PaperLib.Combinatorics.StirlingPermutation.eq_firstPos_or_secondPos`,
  `PaperLib.Combinatorics.StirlingPermutation.firstPos_le_of_eq`,
  `PaperLib.Combinatorics.StirlingPermutation.le_secondPos_of_eq`,
  `PaperLib.Combinatorics.StirlingPermutation.firstPos_injective`,
  `PaperLib.Combinatorics.StirlingPermutation.secondPos_injective`,
  `PaperLib.Combinatorics.StirlingPermutation.lt_of_firstPos_lt_lt_secondPos`,
  `PaperLib.Combinatorics.StirlingPermutation.IsFirstOcc`,
  `PaperLib.Combinatorics.StirlingPermutation.IsSecondOcc`,
  `PaperLib.Combinatorics.StirlingPermutation.isFirstOcc_iff`,
  `PaperLib.Combinatorics.StirlingPermutation.isSecondOcc_iff`,
  `PaperLib.Combinatorics.StirlingPermutation.not_isFirstOcc_iff`,
  `PaperLib.Combinatorics.StirlingPermutation.disjoint_or_nested_of_lt`,
  `PaperLib.Combinatorics.isStirlingPermutation_iff_nested`,
  `PaperLib.Combinatorics.StirlingPermutation.secondPos_last_eq_succ_firstPos`,
  `PaperLib.Combinatorics.eq_canonStirling_zero`,
  `PaperLib.Combinatorics.eq_canonStirling_one`,
  `PaperLib.Combinatorics.isStirlingPermutation_fin2_iff`:
  first and second occurrence positions, nested-interval characterization, maximum adjacency, and
  small-order classification.
* `PaperLib.Combinatorics.canonStirling`,
  `PaperLib.Combinatorics.StirlingPermutation.toParking`,
  `PaperLib.Combinatorics.StirlingPermutation.toParking_apply`,
  `PaperLib.Combinatorics.StirlingPermutation.toParking_injective`,
  `PaperLib.Combinatorics.StirlingPermutation.isParkingFunction_toParking`,
  `PaperLib.Combinatorics.totalDisplacement_comp_equiv`,
  `PaperLib.Combinatorics.totalDisplacement_toParking`:
  canonical Stirling permutation, injective parking-function embedding, permutation invariance of
  total displacement, and exact total displacement `n ^ 2`.
* `PaperLib.Combinatorics.StirlingPermutation.insertPair`,
  `PaperLib.Combinatorics.insertPairEquiv`,
  `PaperLib.Combinatorics.card_stirlingPermutation`:
  pair-insertion equivalence and Gessel–Stanley enumeration `∏ k ∈ Finset.range n, (2 * k + 1)`.

## References

* Ira M. Gessel and Richard P. Stanley, *Stirling polynomials*, J. Combin. Theory Ser. A 24 (1978),
  no. 1, 24–33. DOI: `10.1016/0097-3165(78)90042-0`.
* Miklós Bóna, *Real zeros and normal distribution for statistics on Stirling permutations defined
  by Gessel and Stanley*, SIAM J. Discrete Math. 23 (2009), no. 1, 401–406.
  DOI: `10.1137/070702254`.
* Richard P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press,
  2011. DOI: `10.1017/cbo9781139058520`.
* Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, et
  al., *On the Lucky and Displacement Statistics of Stirling Permutations*, arXiv:2403.03280
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

open _root_.Combinatorics

/-! ### Stirling permutation predicate and structure -/

section Definition

/-- A word `w : Fin (2 * n) → Fin n` is a *Stirling permutation* of order `n` if every letter
`v : Fin n` occurs exactly twice and every letter strictly between the two occurrences of `v` is
strictly larger than `v`. -/
def IsStirlingPermutation {n : ℕ} (w : Fin (2 * n) → Fin n) : Prop :=
  (∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card = 2) ∧
    (∀ ⦃i j k : Fin (2 * n)⦄, i < j → j < k → w i = w k → w i < w j)

/-- Definitional unfolding of `PaperLib.Combinatorics.IsStirlingPermutation`. -/
theorem isStirlingPermutation_def {n : ℕ} (w : Fin (2 * n) → Fin n) :
    IsStirlingPermutation w ↔
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card = 2) ∧
        (∀ ⦃i j k : Fin (2 * n)⦄, i < j → j < k → w i = w k → w i < w j) :=
  Iff.rfl

/-- Characterization of `PaperLib.Combinatorics.IsStirlingPermutation`. -/
theorem isStirlingPermutation_iff {n : ℕ} {w : Fin (2 * n) → Fin n} :
    IsStirlingPermutation w ↔
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card = 2) ∧
        (∀ ⦃i j k : Fin (2 * n)⦄, i < j → j < k → w i = w k → w i < w j) :=
  Iff.rfl

/-- Decidability instance for `PaperLib.Combinatorics.IsStirlingPermutation`. -/
instance instDecidableIsStirlingPermutation {n : ℕ} (w : Fin (2 * n) → Fin n) :
    Decidable (IsStirlingPermutation w) :=
  decidable_of_iff
    ((∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card = 2) ∧
      (∀ i j k : Fin (2 * n), i < j → j < k → w i = w k → w i < w j))
    (Iff.trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ hij hjk hik ↦ h2 _ _ _ hij hjk hik⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ hij hjk hik ↦ h2 hij hjk hik⟩⟩
      isStirlingPermutation_iff.symm)

/-- A *Stirling permutation* of order `n`: a word `toFun : Fin (2 * n) → Fin n` in which every
letter occurs twice and all letters between the two occurrences of `v` exceed `v`. -/
@[ext]
structure StirlingPermutation (n : ℕ) where
  /-- The underlying word of length `2 * n` over `Fin n`. -/
  toFun : Fin (2 * n) → Fin n
  /-- Every letter `v : Fin n` occurs exactly twice in `toFun`. -/
  count_eq_two' : ∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ toFun i = v).card = 2
  /-- Every letter strictly between two equal letters is strictly larger. -/
  stirling' : ∀ ⦃i j k : Fin (2 * n)⦄, i < j → j < k → toFun i = toFun k → toFun i < toFun j

end Definition

namespace StirlingPermutation

section BasicAPI

/-- Function-like coercion on `PaperLib.Combinatorics.StirlingPermutation n`. -/
instance instFunLike (n : ℕ) : FunLike (StirlingPermutation n) (Fin (2 * n)) (Fin n) where
  coe := StirlingPermutation.toFun
  coe_injective _ _ h := StirlingPermutation.ext h

/-- The `toFun` field agrees with `FunLike` function application. -/
@[simp]
theorem toFun_eq_coe {n : ℕ} (w : StirlingPermutation n) :
    w.toFun = (w : Fin (2 * n) → Fin n) :=
  rfl

/-- Evaluating a coerced `StirlingPermutation.mk` recovers the underlying function. -/
@[simp, grind =]
theorem coe_mk {n : ℕ} (f : Fin (2 * n) → Fin n)
    (hc : ∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = v).card = 2)
    (hs : ∀ ⦃i j k : Fin (2 * n)⦄, i < j → j < k → f i = f k → f i < f j) :
    ⇑(StirlingPermutation.mk f hc hs) = f :=
  rfl

/-- Pointwise extensionality for `PaperLib.Combinatorics.StirlingPermutation`. -/
theorem ext_iff_apply {n : ℕ} {w₁ w₂ : StirlingPermutation n} :
    w₁ = w₂ ↔ ∀ i : Fin (2 * n), w₁ i = w₂ i :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ StirlingPermutation.ext (funext h)⟩

/-- Decidable equality on `PaperLib.Combinatorics.StirlingPermutation n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (StirlingPermutation n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.toFun = w₂.toFun)
    ⟨fun h ↦ StirlingPermutation.ext h, fun h ↦ h ▸ rfl⟩

/-- Equivalence between `StirlingPermutation n` and the subtype of words satisfying
`IsStirlingPermutation`. -/
def subtypeEquiv (n : ℕ) :
    StirlingPermutation n ≃ { w : Fin (2 * n) → Fin n // IsStirlingPermutation w } where
  toFun w := ⟨w.toFun, w.count_eq_two', w.stirling'⟩
  invFun w := ⟨w.val, w.property.1, w.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `PaperLib.Combinatorics.StirlingPermutation n`. -/
instance instFintype (n : ℕ) : Fintype (StirlingPermutation n) :=
  Fintype.ofEquiv _ (subtypeEquiv n).symm

/-- The underlying function of `w : StirlingPermutation n` satisfies `IsStirlingPermutation`. -/
theorem isStirlingPermutation {n : ℕ} (w : StirlingPermutation n) :
    IsStirlingPermutation w :=
  ⟨w.count_eq_two', w.stirling'⟩

/-- Every value `v : Fin n` occurs exactly twice in `w : StirlingPermutation n`. -/
theorem count_eq_two {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card = 2 :=
  w.count_eq_two' v

/-- Stirling property of `w`: if `i < j < k` and `w i = w k`, then `w i < w j`. -/
theorem stirling {n : ℕ} (w : StirlingPermutation n) ⦃i j k : Fin (2 * n)⦄
    (hij : i < j) (hjk : j < k) (hik : w i = w k) : w i < w j :=
  w.stirling' hij hjk hik

end BasicAPI

/-! ### First and second occurrence positions -/

section Positions

private theorem fiber_nonempty {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).Nonempty :=
  Finset.card_pos.mp (by rw [w.count_eq_two v]; exact Nat.two_pos)

/-- The index of the first occurrence of `v : Fin n` in `w : StirlingPermutation n`. -/
def firstPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) : Fin (2 * n) :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).min'
    (Finset.card_pos.mp (by rw [w.count_eq_two v]; exact Nat.two_pos))

/-- The index of the second occurrence of `v : Fin n` in `w : StirlingPermutation n`. -/
def secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) : Fin (2 * n) :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).max'
    (Finset.card_pos.mp (by rw [w.count_eq_two v]; exact Nat.two_pos))

/-- Evaluating `w` at `w.firstPos v` returns `v`. -/
@[simp, grind =]
theorem apply_firstPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w (w.firstPos v) = v := by
  have hmem : w.firstPos v ∈ Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v :=
    Finset.min'_mem _ (fiber_nonempty w v)
  exact (Finset.mem_filter.mp hmem).2

/-- Evaluating `w` at `w.secondPos v` returns `v`. -/
@[simp, grind =]
theorem apply_secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w (w.secondPos v) = v := by
  have hmem : w.secondPos v ∈ Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v :=
    Finset.max'_mem _ (fiber_nonempty w v)
  exact (Finset.mem_filter.mp hmem).2

/-- If `w i = v`, then `w.firstPos v ≤ i`. -/
theorem firstPos_le_of_eq {n : ℕ} (w : StirlingPermutation n) {i : Fin (2 * n)} {v : Fin n}
    (h : w i = v) : w.firstPos v ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

/-- If `w i = v`, then `i ≤ w.secondPos v`. -/
theorem le_secondPos_of_eq {n : ℕ} (w : StirlingPermutation n) {i : Fin (2 * n)} {v : Fin n}
    (h : w i = v) : i ≤ w.secondPos v :=
  Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

/-- The first occurrence of `v` strictly precedes the second occurrence of `v`. -/
theorem firstPos_lt_secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w.firstPos v < w.secondPos v := by
  have hle : w.firstPos v ≤ w.secondPos v := w.firstPos_le_of_eq (w.apply_secondPos v)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsub : (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v) ⊆ {w.firstPos v} := by
    intro i hi
    have h1 : w.firstPos v ≤ i := w.firstPos_le_of_eq (Finset.mem_filter.mp hi).2
    have h2 : i ≤ w.secondPos v := w.le_secondPos_of_eq (Finset.mem_filter.mp hi).2
    rw [← heq] at h2
    exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_singleton (w.firstPos v)).le
  rw [w.count_eq_two v] at hcard
  omega

/-- Any index `i` with `w i = v` equals either `w.firstPos v` or `w.secondPos v`. -/
theorem eq_firstPos_or_secondPos {n : ℕ} (w : StirlingPermutation n) {i : Fin (2 * n)}
    {v : Fin n} (h : w i = v) : i = w.firstPos v ∨ i = w.secondPos v := by
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) ↦ w j = v
  have hsub : {w.firstPos v, w.secondPos v} ⊆ S := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.apply_firstPos v⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.apply_secondPos v⟩
  have hcard_pair : ({w.firstPos v, w.secondPos v} : Finset (Fin (2 * n))).card = 2 :=
    Finset.card_pair (w.firstPos_lt_secondPos v).ne
  have heq : {w.firstPos v, w.secondPos v} = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pair, w.count_eq_two v])
  have hi : i ∈ ({w.firstPos v, w.secondPos v} : Finset (Fin (2 * n))) :=
    heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

/-- The map `v ↦ w.firstPos v` is injective. -/
theorem firstPos_injective {n : ℕ} (w : StirlingPermutation n) :
    Function.Injective w.firstPos := by
  intro v₁ v₂ h
  have := congrArg w h
  simpa only [apply_firstPos] using this

/-- The map `v ↦ w.secondPos v` is injective. -/
theorem secondPos_injective {n : ℕ} (w : StirlingPermutation n) :
    Function.Injective w.secondPos := by
  intro v₁ v₂ h
  have := congrArg w h
  simpa only [apply_secondPos] using this

/-- Every entry `w j` strictly between `w.firstPos v` and `w.secondPos v` satisfies `v < w j`. -/
theorem lt_of_firstPos_lt_lt_secondPos {n : ℕ} (w : StirlingPermutation n)
    {v : Fin n} {j : Fin (2 * n)} (h₁ : w.firstPos v < j) (h₂ : j < w.secondPos v) :
    v < w j := by
  have hst := w.stirling h₁ h₂ (by rw [w.apply_firstPos, w.apply_secondPos])
  rwa [w.apply_firstPos] at hst

/-- Index `i` is the first occurrence of its value `w i` in `w`. -/
def IsFirstOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) : Prop :=
  i = w.firstPos (w i)

/-- Index `i` is the second occurrence of its value `w i` in `w`. -/
def IsSecondOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) : Prop :=
  i = w.secondPos (w i)

/-- Characterization of `PaperLib.Combinatorics.StirlingPermutation.IsFirstOcc`. -/
@[simp, grind =]
theorem isFirstOcc_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsFirstOcc i ↔ i = w.firstPos (w i) :=
  Iff.rfl

/-- Characterization of `PaperLib.Combinatorics.StirlingPermutation.IsSecondOcc`. -/
@[simp, grind =]
theorem isSecondOcc_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsSecondOcc i ↔ i = w.secondPos (w i) :=
  Iff.rfl

/-- Decidability instance for `PaperLib.Combinatorics.StirlingPermutation.IsFirstOcc`. -/
instance instDecidableIsFirstOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    Decidable (w.IsFirstOcc i) :=
  decidable_of_iff (i = w.firstPos (w i)) (w.isFirstOcc_iff i).symm

/-- Decidability instance for `PaperLib.Combinatorics.StirlingPermutation.IsSecondOcc`. -/
instance instDecidableIsSecondOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    Decidable (w.IsSecondOcc i) :=
  decidable_of_iff (i = w.secondPos (w i)) (w.isSecondOcc_iff i).symm

/-- An index `i` is not a first occurrence if and only if it is a second occurrence. -/
theorem not_isFirstOcc_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    ¬ w.IsFirstOcc i ↔ w.IsSecondOcc i := by
  rw [isFirstOcc_iff, isSecondOcc_iff]
  constructor
  · intro hnot
    exact (w.eq_firstPos_or_secondPos (rfl : w i = w i)).resolve_left hnot
  · rintro heq hfirst
    have hlt := w.firstPos_lt_secondPos (w i)
    rw [← hfirst, ← heq] at hlt
    exact lt_irrefl i hlt

/-- `w.firstPos v` is a first occurrence. -/
theorem isFirstOcc_firstPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w.IsFirstOcc (w.firstPos v) := by
  rw [isFirstOcc_iff, apply_firstPos]

/-- `w.secondPos v` is a second occurrence. -/
theorem isSecondOcc_secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w.IsSecondOcc (w.secondPos v) := by
  rw [isSecondOcc_iff, apply_secondPos]

/-- `w.IsFirstOcc i` holds if and only if `i ≤ j` for every `j` with `w j = w i`. -/
theorem isFirstOcc_iff_forall_le {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsFirstOcc i ↔ ∀ j : Fin (2 * n), w j = w i → i ≤ j := by
  constructor
  · intro hi j hj
    rw [(w.isFirstOcc_iff i).mp hi]
    exact w.firstPos_le_of_eq hj
  · intro hforall
    rw [isFirstOcc_iff]
    exact le_antisymm (hforall (w.firstPos (w i)) (w.apply_firstPos (w i)))
      (w.firstPos_le_of_eq rfl)

/-- `w.IsSecondOcc i` holds if and only if `j ≤ i` for every `j` with `w j = w i`. -/
theorem isSecondOcc_iff_forall_le {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsSecondOcc i ↔ ∀ j : Fin (2 * n), w j = w i → j ≤ i := by
  constructor
  · intro hi j hj
    rw [(w.isSecondOcc_iff i).mp hi]
    exact w.le_secondPos_of_eq hj
  · intro hforall
    rw [isSecondOcc_iff]
    exact le_antisymm (w.le_secondPos_of_eq rfl)
      (hforall (w.secondPos (w i)) (w.apply_secondPos (w i)))

/-- **Nested-interval property**: for any symbols `b < a` in a Stirling permutation `w`, the
occurrence intervals `[w.firstPos a, w.secondPos a]` and `[w.firstPos b, w.secondPos b]` are
either disjoint or nested with the larger symbol inside. -/
theorem disjoint_or_nested_of_lt {n : ℕ} (w : StirlingPermutation n) {a b : Fin n} (hba : b < a) :
    w.secondPos a < w.firstPos b ∨ w.secondPos b < w.firstPos a ∨
      (w.firstPos b < w.firstPos a ∧ w.secondPos a < w.secondPos b) := by
  have hnot_a : ∀ j : Fin (2 * n), w.firstPos a < j → j < w.secondPos a → w j ≠ b := by
    intro j hj1 hj2 hwj
    have hgt := w.lt_of_firstPos_lt_lt_secondPos hj1 hj2
    rw [hwj] at hgt
    exact absurd hgt (not_lt_of_gt hba)
  have h1 : w.firstPos b < w.firstPos a ∨ w.secondPos a < w.firstPos b := by
    rcases lt_trichotomy (w.firstPos b) (w.firstPos a) with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      have := congrArg w heq
      rw [w.apply_firstPos, w.apply_firstPos] at this
      exact hba.ne this
    · rcases lt_trichotomy (w.firstPos b) (w.secondPos a) with hlt2 | heq2 | hgt2
      · exact absurd (w.apply_firstPos b) (hnot_a _ hgt hlt2)
      · exfalso
        have := congrArg w heq2
        rw [w.apply_firstPos, w.apply_secondPos] at this
        exact hba.ne this
      · exact Or.inr hgt2
  have h2 : w.secondPos b < w.firstPos a ∨ w.secondPos a < w.secondPos b := by
    rcases lt_trichotomy (w.secondPos b) (w.firstPos a) with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      have := congrArg w heq
      rw [w.apply_secondPos, w.apply_firstPos] at this
      exact hba.ne this
    · rcases lt_trichotomy (w.secondPos b) (w.secondPos a) with hlt2 | heq2 | hgt2
      · exact absurd (w.apply_secondPos b) (hnot_a _ hgt hlt2)
      · exfalso
        have := congrArg w heq2
        rw [w.apply_secondPos, w.apply_secondPos] at this
        exact hba.ne this
      · exact Or.inr hgt2
  have hfb_sb := w.firstPos_lt_secondPos b
  have hfa_sa := w.firstPos_lt_secondPos a
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exfalso; exact absurd (hfa_sa.trans (h1.trans (hfb_sb.trans h2))) (lt_irrefl _)
  · exact Or.inl h1

end Positions

end StirlingPermutation

/-- **Nested-interval characterization**: a double-occurrence word `w : Fin (2 * n) → Fin n` is
a Stirling permutation if and only if for every pair of distinct symbols `b < a`, their occurrence
intervals are disjoint or nested with the larger symbol inside. -/
theorem isStirlingPermutation_iff_nested {n : ℕ} (w : Fin (2 * n) → Fin n)
    (hcnt : ∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card = 2) :
    IsStirlingPermutation w ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin (2 * n)⦄, i₁ < j₁ → i₂ < j₂ →
        w i₁ = w j₁ → w i₂ = w j₂ → w i₂ < w i₁ →
        j₁ < i₂ ∨ j₂ < i₁ ∨ (i₂ < i₁ ∧ j₁ < j₂) := by
  constructor
  · intro hw i₁ j₁ i₂ j₂ h₁ h₂ hw₁ hw₂ hlt
    let w' : StirlingPermutation n := ⟨w, hcnt, hw.2⟩
    have hw'_eq : ∀ r : Fin (2 * n), w' r = w r := fun _ ↦ rfl
    have hi₁ : i₁ = w'.firstPos (w i₁) := by
      rcases w'.eq_firstPos_or_secondPos (rfl : w' i₁ = w' i₁) with h | h
      · exact h
      · exfalso
        have hle := w'.le_secondPos_of_eq (hw'_eq j₁ ▸ hw'_eq i₁ ▸ hw₁.symm)
        rw [← h] at hle
        exact not_le_of_gt h₁ hle
    have hj₁ : j₁ = w'.secondPos (w i₁) := by
      rcases w'.eq_firstPos_or_secondPos (hw'_eq j₁ ▸ hw'_eq i₁ ▸ hw₁.symm) with h | h
      · exfalso
        have hle := w'.firstPos_le_of_eq (rfl : w' i₁ = w' i₁)
        rw [← h] at hle
        exact not_le_of_gt h₁ hle
      · exact h
    have hi₂ : i₂ = w'.firstPos (w i₂) := by
      rcases w'.eq_firstPos_or_secondPos (rfl : w' i₂ = w' i₂) with h | h
      · exact h
      · exfalso
        have hle := w'.le_secondPos_of_eq (hw'_eq j₂ ▸ hw'_eq i₂ ▸ hw₂.symm)
        rw [← h] at hle
        exact not_le_of_gt h₂ hle
    have hj₂ : j₂ = w'.secondPos (w i₂) := by
      rcases w'.eq_firstPos_or_secondPos (hw'_eq j₂ ▸ hw'_eq i₂ ▸ hw₂.symm) with h | h
      · exfalso
        have hle := w'.firstPos_le_of_eq (rfl : w' i₂ = w' i₂)
        rw [← h] at hle
        exact not_le_of_gt h₂ hle
      · exact h
    rw [hi₁, hj₁, hi₂, hj₂]
    exact w'.disjoint_or_nested_of_lt hlt
  · intro hnest
    refine ⟨hcnt, fun i₁ k j₁ h₁ h₂ hik ↦ ?_⟩
    by_contra hnot
    have hle : w k ≤ w i₁ := not_lt.mp hnot
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hsub : ({i₁, k, j₁} : Finset (Fin (2 * n))) ⊆
          Finset.univ.filter fun r : Fin (2 * n) ↦ w r = w i₁ := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
        rcases hr with rfl | rfl | rfl <;> simp [heq, hik]
      have hcard : ({i₁, k, j₁} : Finset (Fin (2 * n))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h₂.ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h₁.ne, (h₁.trans h₂).ne⟩
      have hle_card := Finset.card_le_card hsub
      rw [hcard, hcnt (w i₁)] at hle_card
      omega
    · have hcard_b := hcnt (w k)
      have hother : ∃ r : Fin (2 * n), w r = w k ∧ r ≠ k := by
        by_contra hnone
        have hsub : (Finset.univ.filter fun r : Fin (2 * n) ↦ w r = w k) ⊆ {k} := by
          intro r hr
          refine Finset.mem_singleton.mpr ?_
          by_contra hrk
          exact hnone ⟨r, (Finset.mem_filter.mp hr).2, hrk⟩
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton k).le
        omega
      rcases hother with ⟨r, hrw, hrk⟩
      rcases lt_trichotomy k r with hkr | rfl | hrk_lt
      · rcases hnest (h₁.trans h₂) hkr hik hrw.symm hlt with h | h | ⟨ha, _⟩
        · exact absurd (h₂.trans h) (lt_irrefl _)
        · exact absurd ((h₁.trans hkr).trans h) (lt_irrefl _)
        · exact absurd (h₁.trans ha) (lt_irrefl _)
      · exact hrk rfl
      · rcases hnest (h₁.trans h₂) hrk_lt hik hrw (hrw.symm ▸ hlt) with h | h | ⟨_, hb⟩
        · exact absurd (h₂.trans (h.trans hrk_lt)) (lt_irrefl _)
        · exact absurd (h₁.trans h) (lt_irrefl _)
        · exact absurd (h₂.trans hb) (lt_irrefl _)

/-! ### Canonical Stirling permutation and parking-function bridge -/

section ParkingBridge

/-- The canonical Stirling permutation `0 0 1 1 ⋯ (n - 1) (n - 1)` of order `n`, given by
`i ↦ ⟨i.1 / 2, _⟩`. -/
@[expose] def canonStirling (n : ℕ) : StirlingPermutation n where
  toFun i := ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩
  count_eq_two' v := by
    let p₀ : Fin (2 * n) := ⟨2 * v.val, by omega⟩
    let p₁ : Fin (2 * n) := ⟨2 * v.val + 1, by omega⟩
    have hfilt : (Finset.univ.filter fun i : Fin (2 * n) ↦
        (⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ : Fin n) = v) = {p₀, p₁} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, p₀, p₁]
      omega
    rw [hfilt, Finset.card_pair]
    simp [Fin.ext_iff, p₀, p₁]
  stirling' _ _ _ hij hjk hik := by
    simp only [Fin.ext_iff, Fin.lt_def] at hij hjk hik ⊢
    omega

/-- Pointwise evaluation of `PaperLib.Combinatorics.canonStirling`. -/
@[simp, grind =]
theorem canonStirling_apply {n : ℕ} (i : Fin (2 * n)) :
    canonStirling n i = ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ :=
  rfl

namespace StirlingPermutation

/-- Embed a Stirling permutation `w : StirlingPermutation n` as a preference vector
`Fin (2 * n) → Fin (2 * n)` via `Fin.castLE`. -/
@[expose] def toParking {n : ℕ} (w : StirlingPermutation n) : Fin (2 * n) → Fin (2 * n) :=
  fun i ↦ Fin.castLE (Nat.le_mul_of_pos_left n Nat.zero_lt_two) (w i)

/-- Pointwise evaluation of `PaperLib.Combinatorics.StirlingPermutation.toParking`. -/
@[simp, grind =]
theorem toParking_apply {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.toParking i = Fin.castLE (Nat.le_mul_of_pos_left n Nat.zero_lt_two) (w i) :=
  rfl

/-- The parking-function embedding `w ↦ w.toParking` is injective. -/
theorem toParking_injective {n : ℕ} : Function.Injective (toParking (n := n)) := by
  intro w₁ w₂ h
  refine StirlingPermutation.ext (funext fun i ↦ Fin.ext ?_)
  have hi := congrFun h i
  simpa [toParking_apply, Fin.ext_iff] using hi

/-- Every Stirling permutation embeds into a classical parking function of length `2 * n`. -/
theorem isParkingFunction_toParking {n : ℕ} (w : StirlingPermutation n) :
    IsParkingFunction w.toParking := by
  rw [isParkingFunction_iff]
  intro j
  by_cases hj : j.val < n
  · let j' : Fin n := ⟨j.val, hj⟩
    have hdisj :
        Set.PairwiseDisjoint (Finset.Iic j' : Finset (Fin n))
          (fun v ↦ Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v) := by
      intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hbi :
        (Finset.Iic j').biUnion (fun v ↦ Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v) =
          Finset.univ.filter fun i : Fin (2 * n) ↦ w.toParking i ≤ j := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, toParking_apply, Fin.val_castLE, j']
      exact ⟨fun ⟨_, hv, hw⟩ ↦ hw ▸ hv, fun h ↦ ⟨w i, h, rfl⟩⟩
    have hcard :
        (Finset.univ.filter fun i : Fin (2 * n) ↦ w.toParking i ≤ j).card = 2 * (j.val + 1) := by
      rw [← hbi, Finset.card_biUnion hdisj]
      have hconst :
          ∑ v ∈ Finset.Iic j', (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card =
            ∑ _v ∈ Finset.Iic j', 2 :=
        Finset.sum_congr rfl fun v _ ↦ w.count_eq_two v
      rw [hconst, Finset.sum_const, smul_eq_mul, Fin.card_Iic]
      change (j.val + 1) * 2 = 2 * (j.val + 1)
      ring
    rw [hcard]
    omega
  · have huniv : (Finset.univ.filter fun i : Fin (2 * n) ↦ w.toParking i ≤ j) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def,
        toParking_apply, Fin.val_castLE]
      exact le_trans (Nat.le_of_lt (w i).isLt) (not_lt.mp hj)
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    exact j.isLt

end StirlingPermutation

/-- Total displacement of a parking function is invariant under permuting the car indices. -/
theorem totalDisplacement_comp_equiv {m : ℕ} {x : Fin m → Fin m} (hx : IsParkingFunction x)
    (σ : Equiv.Perm (Fin m)) :
    totalDisplacement ((isParkingFunction_comp_equiv x σ).mpr hx) = totalDisplacement hx := by
  rw [totalDisplacement_eq_sum_sub, totalDisplacement_eq_sum_sub]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i : Fin m ↦ (x i : ℕ))]

/-- The total parking displacement of `w.toParking` equals `n ^ 2` for every
`w : StirlingPermutation n`. -/
theorem totalDisplacement_toParking {n : ℕ} (w : StirlingPermutation n) :
    totalDisplacement w.isParkingFunction_toParking = n ^ 2 := by
  rw [totalDisplacement_eq_sum_sub]
  have hsum_w : ∑ i : Fin (2 * n), (w.toParking i : ℕ) = 2 * n.choose 2 := by
    have hfiber :
        ∑ v : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ w i = v), (w i : ℕ) =
          ∑ i : Fin (2 * n), (w i : ℕ) :=
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := w)
        (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ (w i : ℕ))
    have hval : ∑ i : Fin (2 * n), (w.toParking i : ℕ) = ∑ i : Fin (2 * n), (w i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hval, ← hfiber]
    have hterm :
        ∑ v : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ w i = v), (w i : ℕ) =
          ∑ v : Fin n, 2 * (v : ℕ) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ w i = v), (w i : ℕ) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ w i = v), (v : ℕ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, w.count_eq_two v, smul_eq_mul]
    rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id,
      Nat.choose_two_right]
  rw [hsum_w, Nat.choose_two_right, Nat.choose_two_right]
  have htwo1 : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
    have heq : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
    rw [heq, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  have htwo2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [htwo1, htwo2]
  cases n with
  | zero => simp
  | succ m =>
    have h1 : (m + 1) * (2 * (m + 1) - 1) = 2 * (m + 1) ^ 2 - (m + 1) := by
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub]
      have hmul : (m + 1) * (2 * m + 1) + (m + 1) = 2 * (m + 1) ^ 2 := by ring
      omega
    have h2 : (m + 1) * (m + 1 - 1) = (m + 1) ^ 2 - (m + 1) := by
      rw [Nat.add_sub_cancel]
      have hmul : (m + 1) * m + (m + 1) = (m + 1) ^ 2 := by ring
      omega
    have hm_le : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    rw [h1, h2]
    omega

end ParkingBridge

/-! ### Pair insertion equivalence and Gessel–Stanley enumeration -/

section Enumeration

private def gapMap {n : ℕ} (k : Fin (2 * n + 1)) (j : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  if j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩

private theorem gapMap_strictMono {n : ℕ} (k : Fin (2 * n + 1)) : StrictMono (gapMap k) := by
  intro j₁ j₂ hj
  simp only [gapMap, Fin.lt_def] at hj ⊢
  split_ifs <;> simp <;> omega

private theorem gapMap_ne_k {n : ℕ} (k : Fin (2 * n + 1)) (j : Fin (2 * n)) :
    (gapMap k j).val ≠ k.val := by
  simp only [gapMap]
  split_ifs <;> simp <;> omega

private theorem gapMap_ne_k_succ {n : ℕ} (k : Fin (2 * n + 1)) (j : Fin (2 * n)) :
    (gapMap k j).val ≠ k.val + 1 := by
  simp only [gapMap]
  split_ifs <;> simp <;> omega

private theorem gapMap_apply_lt {n : ℕ} (k : Fin (2 * n +
    1)) {j : Fin (2 * n)} (h : j.val < k.val) :
    (gapMap k j).val = j.val := by
  simp [gapMap, h]

private theorem gapMap_apply_ge {n : ℕ} (k : Fin (2 * n +
    1)) {j : Fin (2 * n)} (h : ¬ j.val < k.val) :
    (gapMap k j).val = j.val + 2 := by
  simp [gapMap, h]

private theorem eq_gapMap_or {n : ℕ} (k : Fin (2 * n + 1)) (i : Fin (2 * (n + 1))) :
    i.val = k.val ∨ i.val = k.val + 1 ∨ ∃ j : Fin (2 * n), gapMap k j = i := by
  by_cases h1 : i.val < k.val
  · refine Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ?_⟩)
    simp [gapMap, h1]
  · by_cases h2 : i.val = k.val
    · exact Or.inl h2
    · by_cases h3 : i.val = k.val + 1
      · exact Or.inr (Or.inl h3)
      · refine Or.inr (Or.inr ⟨⟨i.val - 2, by omega⟩, ?_⟩)
        have hlt : ¬ i.val - 2 < k.val := by omega
        simp [gapMap, hlt, Fin.ext_iff]
        omega

private def insertPairFun {n : ℕ} (w : Fin (2 * n) → Fin n) (k : Fin (2 * n + 1))
    (i : Fin (2 * (n + 1))) : Fin (n + 1) :=
  if _ : i.val < k.val then
    (w ⟨i.val, by omega⟩).castSucc
  else if _ : i.val < k.val + 2 then
    Fin.last n
  else
    (w ⟨i.val - 2, by omega⟩).castSucc

private theorem insertPairFun_gapMap {n : ℕ} (w : Fin (2 * n) → Fin n) (k : Fin (2 * n + 1))
    (j : Fin (2 * n)) :
    insertPairFun w k (gapMap k j) = (w j).castSucc := by
  by_cases hjk : j.val < k.val
  · have hv : (gapMap k j).val = j.val := gapMap_apply_lt k hjk
    have hlt : (gapMap k j).val < k.val := by omega
    simp only [insertPairFun]
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact congrArg Fin.castSucc (congrArg w (Fin.ext hv))
  · have hv : (gapMap k j).val = j.val + 2 := gapMap_apply_ge k hjk
    have hn1 : ¬ (gapMap k j).val < k.val := by omega
    have hn2 : ¬ (gapMap k j).val < k.val + 2 := by omega
    simp only [insertPairFun]
    rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_right_of_eq_false (eq_false hn2)]
    have hj_eq : (⟨(gapMap k j).val - 2, by
        have := k.isLt
        have := (gapMap k j).isLt
        omega⟩ : Fin (2 * n)) = j := Fin.ext (by simp [hv])
    exact congrArg Fin.castSucc (congrArg w hj_eq)

private theorem insertPairFun_k {n : ℕ} (w : Fin (2 * n) → Fin n) (k : Fin (2 * n + 1)) :
    insertPairFun w k ⟨k.val, by omega⟩ = Fin.last n := by
  simp [insertPairFun]

private theorem insertPairFun_k_succ {n : ℕ} (w : Fin (2 * n) → Fin n) (k : Fin (2 * n + 1)) :
    insertPairFun w k ⟨k.val + 1, by omega⟩ = Fin.last n := by
  have hnot : ¬ k.val + 1 < k.val := by omega
  simp [insertPairFun, hnot]

namespace StirlingPermutation

/-- Insert two adjacent copies of the largest letter `Fin.last n` into `w : StirlingPermutation n`
at gap `k : Fin (2 * n + 1)`. -/
def insertPair {n : ℕ} (w : StirlingPermutation n) (k : Fin (2 * n + 1)) :
    StirlingPermutation (n + 1) where
  toFun i :=
    if _ : i.val < k.val then
      (w ⟨i.val, by omega⟩).castSucc
    else if _ : i.val < k.val + 2 then
      Fin.last n
    else
      (w ⟨i.val - 2, by omega⟩).castSucc
  count_eq_two' v := by
    change (Finset.univ.filter fun i : Fin (2 * (n + 1)) ↦ insertPairFun w k i = v).card = 2
    induction v using Fin.lastCases with
    | last =>
      have hfilt :
          (Finset.univ.filter fun i : Fin (2 * (n + 1)) ↦
              insertPairFun w k i = Fin.last n) =
            {⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        rcases eq_gapMap_or k i with h1 | h2 | ⟨j, hj⟩
        · simp [h1, show insertPairFun w k i = Fin.last n by
            have : i = ⟨k.val, by omega⟩ := Fin.ext h1
            rw [this, insertPairFun_k]]
        · simp [h2, show insertPairFun w k i = Fin.last n by
            have : i = ⟨k.val + 1, by omega⟩ := Fin.ext h2
            rw [this, insertPairFun_k_succ]]
        · rw [← hj, insertPairFun_gapMap]
          have hne : (w j).castSucc ≠ Fin.last n := (Fin.castSucc_lt_last (w j)).ne
          have h1 := gapMap_ne_k k j
          have h2 := gapMap_ne_k_succ k j
          have hne' : (w j).val ≠ n := fun h ↦ hne (Fin.ext h)
          exact ⟨fun h ↦ False.elim (hne' h), fun h ↦ False.elim (h.elim h1 h2)⟩
      rw [hfilt, Finset.card_pair]
      simp [Fin.ext_iff]
    | cast u =>
      have hcnt : (Finset.univ.filter fun j : Fin (2 * n) ↦ w j = u).card = 2 :=
        w.count_eq_two u
      refine Eq.trans (Finset.card_bij (fun j _ ↦ gapMap k j)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ (gapMap_strictMono k).injective h) (fun i hi ↦ ?_)).symm
        hcnt
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by rw [insertPairFun_gapMap, hj.2]⟩
      · have hval : insertPairFun w k i = u.castSucc := (Finset.mem_filter.mp hi).2
        rcases eq_gapMap_or k i with h1 | h2 | ⟨j, hj⟩
        · exfalso
          have : i = ⟨k.val, by omega⟩ := Fin.ext h1
          rw [this, insertPairFun_k] at hval
          exact (Fin.castSucc_lt_last u).ne hval.symm
        · exfalso
          have : i = ⟨k.val + 1, by omega⟩ := Fin.ext h2
          rw [this, insertPairFun_k_succ] at hval
          exact (Fin.castSucc_lt_last u).ne hval.symm
        · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj⟩
          rw [← hj, insertPairFun_gapMap, Fin.castSucc_inj] at hval
          exact hval
  stirling' i₁ i₂ i₃ h₁₂ h₂₃ h₁₃ := by
    change insertPairFun w k i₁ = insertPairFun w k i₃ at h₁₃
    change insertPairFun w k i₁ < insertPairFun w k i₂
    rcases eq_gapMap_or k i₁ with h1a | h1b | ⟨j₁, rfl⟩
    · have hi₁ : i₁ = ⟨k.val, by omega⟩ := Fin.ext h1a
      rw [hi₁, insertPairFun_k] at h₁₃
      rcases eq_gapMap_or k i₃ with h3a | h3b | ⟨j₃, rfl⟩
      · have : i₁.val < i₂.val ∧ i₂.val < i₃.val := ⟨h₁₂, h₂₃⟩
        omega
      · have : i₁.val < i₂.val ∧ i₂.val < i₃.val := ⟨h₁₂, h₂₃⟩
        omega
      · rw [insertPairFun_gapMap] at h₁₃
        exact absurd h₁₃.symm (Fin.castSucc_lt_last _).ne
    · have hi₁ : i₁ = ⟨k.val + 1, by omega⟩ := Fin.ext h1b
      rw [hi₁, insertPairFun_k_succ] at h₁₃
      rcases eq_gapMap_or k i₃ with h3a | h3b | ⟨j₃, rfl⟩
      · have : i₁.val < i₂.val ∧ i₂.val < i₃.val := ⟨h₁₂, h₂₃⟩
        omega
      · have : i₁.val < i₂.val ∧ i₂.val < i₃.val := ⟨h₁₂, h₂₃⟩
        omega
      · rw [insertPairFun_gapMap] at h₁₃
        exact absurd h₁₃.symm (Fin.castSucc_lt_last _).ne
    · rcases eq_gapMap_or k i₃ with h3a | h3b | ⟨j₃, rfl⟩
      · have hi₃ : i₃ = ⟨k.val, by omega⟩ := Fin.ext h3a
        rw [insertPairFun_gapMap, hi₃, insertPairFun_k] at h₁₃
        exact absurd h₁₃ (Fin.castSucc_lt_last _).ne
      · have hi₃ : i₃ = ⟨k.val + 1, by omega⟩ := Fin.ext h3b
        rw [insertPairFun_gapMap, hi₃, insertPairFun_k_succ] at h₁₃
        exact absurd h₁₃ (Fin.castSucc_lt_last _).ne
      · rw [insertPairFun_gapMap, insertPairFun_gapMap, Fin.castSucc_inj] at h₁₃
        rw [insertPairFun_gapMap]
        rcases eq_gapMap_or k i₂ with h2a | h2b | ⟨j₂, rfl⟩
        · have hi₂ : i₂ = ⟨k.val, by omega⟩ := Fin.ext h2a
          rw [hi₂, insertPairFun_k]
          exact Fin.castSucc_lt_last _
        · have hi₂ : i₂ = ⟨k.val + 1, by omega⟩ := Fin.ext h2b
          rw [hi₂, insertPairFun_k_succ]
          exact Fin.castSucc_lt_last _
        · rw [insertPairFun_gapMap]
          have hj₁₂ : j₁ < j₂ := (gapMap_strictMono k).lt_iff_lt.mp h₁₂
          have hj₂₃ : j₂ < j₃ := (gapMap_strictMono k).lt_iff_lt.mp h₂₃
          exact Fin.castSucc_lt_castSucc_iff.mpr (w.stirling hj₁₂ hj₂₃ h₁₃)

/-- Pointwise evaluation of `insertPair` strictly before gap `k`. -/
theorem insertPair_apply_lt {n : ℕ} (w : StirlingPermutation n) (k : Fin (2 * n + 1))
    {i : Fin (2 * (n + 1))} (hi : i.val < k.val) :
    w.insertPair k i = (w ⟨i.val, by omega⟩).castSucc := by
  have hdef : w.insertPair k i = insertPairFun w k i := rfl
  rw [hdef]
  simp [insertPairFun, hi]

/-- Pointwise evaluation of `insertPair` at the first inserted copy `k`. -/
@[simp]
theorem insertPair_apply_fst {n : ℕ} (w : StirlingPermutation n) (k : Fin (2 * n + 1)) :
    w.insertPair k ⟨k.val, by omega⟩ = Fin.last n :=
  insertPairFun_k w k

/-- Pointwise evaluation of `insertPair` at the second inserted copy `k + 1`. -/
@[simp]
theorem insertPair_apply_snd {n : ℕ} (w : StirlingPermutation n) (k : Fin (2 * n + 1)) :
    w.insertPair k ⟨k.val + 1, by omega⟩ = Fin.last n :=
  insertPairFun_k_succ w k

/-- Pointwise evaluation of `insertPair` strictly after the inserted pair (`k + 2 ≤ i`). -/
theorem insertPair_apply_gt {n : ℕ} (w : StirlingPermutation n) (k : Fin (2 * n + 1))
    {i : Fin (2 * (n + 1))} (hi : k.val + 2 ≤ i.val) :
    w.insertPair k i = (w ⟨i.val - 2, by omega⟩).castSucc := by
  have hdef : w.insertPair k i = insertPairFun w k i := rfl
  rw [hdef]
  have h1 : ¬ i.val < k.val := by omega
  have h2 : ¬ i.val < k.val + 2 := by omega
  simp [insertPairFun, h1, h2]

/-- Pointwise evaluation of `insertPair` along `gapMap`. -/
private theorem insertPair_gapMap {n : ℕ} (w : StirlingPermutation n) (k : Fin (2 * n + 1))
    (j : Fin (2 * n)) :
    w.insertPair k (gapMap k j) = (w j).castSucc :=
  insertPairFun_gapMap w k j

/-- The first occurrence of `Fin.last n` in `w.insertPair k` is at index `k`. -/
@[simp]
theorem firstPos_insertPair_last {n : ℕ} (w : StirlingPermutation n) (k : Fin (2 * n + 1)) :
    (w.insertPair k).firstPos (Fin.last n) = ⟨k.val, by omega⟩ := by
  have h1 := (w.insertPair k).eq_firstPos_or_secondPos (w.insertPair_apply_fst k)
  have h2 := (w.insertPair k).eq_firstPos_or_secondPos (w.insertPair_apply_snd k)
  have hlt := (w.insertPair k).firstPos_lt_secondPos (Fin.last n)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso
    have hval1 : (⟨k.val, by omega⟩ : Fin (2 * (n + 1))).val =
        ((w.insertPair k).firstPos (Fin.last n)).val := congrArg Fin.val h1
    have hval2 : (⟨k.val + 1, by omega⟩ : Fin (2 * (n + 1))).val =
        ((w.insertPair k).firstPos (Fin.last n)).val := congrArg Fin.val h2
    simp only at hval1 hval2
    omega
  · exact h1.symm
  · rw [← h1, ← h2] at hlt
    exact absurd hlt (by simp [Fin.lt_def])
  · exfalso
    have hval1 : (⟨k.val, by omega⟩ : Fin (2 * (n + 1))).val =
        ((w.insertPair k).secondPos (Fin.last n)).val := congrArg Fin.val h1
    have hval2 : (⟨k.val + 1, by omega⟩ : Fin (2 * (n + 1))).val =
        ((w.insertPair k).secondPos (Fin.last n)).val := congrArg Fin.val h2
    simp only at hval1 hval2
    omega

/-- **Adjacency of the maximum symbol**: in any Stirling permutation of order `n + 1`, the two
occurrences of `Fin.last n` are adjacent. -/
theorem secondPos_last_eq_succ_firstPos {n : ℕ} (z : StirlingPermutation (n + 1)) :
    (z.secondPos (Fin.last n)).val = (z.firstPos (Fin.last n)).val + 1 := by
  have hlt := z.firstPos_lt_secondPos (Fin.last n)
  by_contra hne
  have hle : (z.firstPos (Fin.last n)).val + 2 ≤ (z.secondPos (Fin.last n)).val := by
    have : (z.firstPos (Fin.last n)).val < (z.secondPos (Fin.last n)).val := hlt
    omega
  let j : Fin (2 * (n + 1)) := ⟨(z.firstPos (Fin.last n)).val + 1, by omega⟩
  have hj1 : z.firstPos (Fin.last n) < j := by simp [Fin.lt_def, j]
  have hj2 : j < z.secondPos (Fin.last n) := by simp [Fin.lt_def, j]; omega
  have hgt := z.lt_of_firstPos_lt_lt_secondPos hj1 hj2
  exact not_le_of_gt hgt (Fin.le_last (z j))

end StirlingPermutation

/-- **Gessel–Stanley pair-insertion equivalence**: inserting two adjacent copies of the largest
letter `n` at one of the `2 * n + 1` gaps gives a bijection
`StirlingPermutation n × Fin (2 * n + 1) ≃ StirlingPermutation (n + 1)`. -/
def insertPairEquiv (n : ℕ) :
    StirlingPermutation n × Fin (2 * n + 1) ≃ StirlingPermutation (n + 1) where
  toFun p := p.1.insertPair p.2
  invFun z :=
    let p₁ := z.firstPos (Fin.last n)
    let p₂ := z.secondPos (Fin.last n)
    have hp₂ : p₂.val = p₁.val + 1 := z.secondPos_last_eq_succ_firstPos
    let k : Fin (2 * n + 1) := ⟨p₁.val, by omega⟩
    have hne_last : ∀ j : Fin (2 * n), z (gapMap k j) ≠ Fin.last n := fun j hj ↦ by
      rcases z.eq_firstPos_or_secondPos hj with h1 | h2
      · exact gapMap_ne_k k j (congrArg Fin.val h1)
      · exact gapMap_ne_k_succ k j ((congrArg Fin.val h2).trans hp₂)
    have hlt_n : ∀ j : Fin (2 * n), (z (gapMap k j)).val < n := fun j ↦
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (z (gapMap k j)).isLt)
        (fun h ↦ hne_last j (Fin.ext h))
    ({ toFun := fun j ↦ ⟨(z (gapMap k j)).val, hlt_n j⟩
       count_eq_two' := fun v ↦ by
         have hcnt : (Finset.univ.filter fun i : Fin (2 * (n + 1)) ↦ z i = v.castSucc).card = 2 :=
           z.count_eq_two v.castSucc
         refine Eq.trans ?_ hcnt
         refine Finset.card_bij (fun j _ ↦ gapMap k j)
           (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ (gapMap_strictMono k).injective h) (fun i hi ↦ ?_)
         · rw [Finset.mem_filter] at hj ⊢
           refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
           have hval : (⟨(z (gapMap k j)).val, hlt_n j⟩ : Fin n) = v := hj.2
           have hval_n := congrArg Fin.val hval
           exact hval_n
         · have hval : z i = v.castSucc := (Finset.mem_filter.mp hi).2
           rcases eq_gapMap_or k i with h1 | h2 | ⟨j, hj⟩
           · exfalso
             have hip : i = p₁ := Fin.ext h1
             rw [hip, z.apply_firstPos] at hval
             exact (Fin.castSucc_lt_last v).ne hval.symm
           · exfalso
             have hip : i = p₂ := Fin.ext (h2.trans hp₂.symm)
             rw [hip, z.apply_secondPos] at hval
             exact (Fin.castSucc_lt_last v).ne hval.symm
           · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.ext ?_⟩, hj⟩
             have hval' : z (gapMap k j) = v.castSucc := hj.symm ▸ hval
             have hval_n := congrArg Fin.val hval'
             exact hval_n
       stirling' := fun j₁ j₂ j₃ h₁₂ h₂₃ h₁₃ ↦ by
         have h13_val : (z (gapMap k j₁)).val = (z (gapMap k j₃)).val := by
           have := congrArg Fin.val h₁₃
           exact this
         have h13z : z (gapMap k j₁) = z (gapMap k j₃) := Fin.ext h13_val
         exact z.stirling (gapMap_strictMono k h₁₂) (gapMap_strictMono k h₂₃) h13z },
     k)
  left_inv p := by
    rcases p with ⟨w, k⟩
    dsimp only
    have hfp : (w.insertPair k).firstPos (Fin.last n) = ⟨k.val, by omega⟩ :=
      w.firstPos_insertPair_last k
    have hk : (⟨((w.insertPair k).firstPos (Fin.last n)).val, by
        have := (w.insertPair k).secondPos_last_eq_succ_firstPos
        omega⟩ : Fin (2 * n + 1)) = k := by
      ext
      simp [hfp]
    refine Prod.ext ?_ hk
    ext j
    change ((w.insertPair k) (if _ then _ else _)).val = (w j).val
    have hgap_eq :
        (if (j.val < ((⟨((w.insertPair k).firstPos (Fin.last n)).val, by
          have := (w.insertPair k).secondPos_last_eq_succ_firstPos
          omega⟩ : Fin (2 * n + 1))).val) then
          (⟨j.val, by omega⟩ : Fin (2 * (n + 1)))
        else ⟨j.val + 2, by omega⟩) = gapMap k j := by
      rw [hk]
      rfl
    rw [hgap_eq, w.insertPair_gapMap k j]
    rfl
  right_inv z := by
    dsimp only
    ext i
    let p₁ := z.firstPos (Fin.last n)
    let p₂ := z.secondPos (Fin.last n)
    have hp₂ : p₂.val = p₁.val + 1 := z.secondPos_last_eq_succ_firstPos
    let k : Fin (2 * n + 1) := ⟨p₁.val, by omega⟩
    let w' : StirlingPermutation n :=
      { toFun := fun j ↦ ⟨(z (gapMap k j)).val, lt_of_le_of_ne (Nat.lt_succ_iff.mp (z _).isLt)
          (fun h ↦ by
            have hj : z (gapMap k j) = Fin.last n := Fin.ext h
            rcases z.eq_firstPos_or_secondPos hj with h1 | h2
            · exact gapMap_ne_k k j (congrArg Fin.val h1)
            · exact gapMap_ne_k_succ k j ((congrArg Fin.val h2).trans hp₂))⟩
        count_eq_two' := fun v ↦ by
          have hcnt : (Finset.univ.filter fun i : Fin (2 * (n + 1)) ↦ z i = v.castSucc).card = 2 :=
            z.count_eq_two v.castSucc
          refine Eq.trans ?_ hcnt
          refine Finset.card_bij (fun j _ ↦ gapMap k j)
            (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ (gapMap_strictMono k).injective h) (fun i hi ↦ ?_)
          · rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
            have hval : (⟨(z (gapMap k j)).val, _⟩ : Fin n) = v := hj.2
            exact congrArg (Fin.val : Fin n → ℕ) hval
          · have hval : z i = v.castSucc := (Finset.mem_filter.mp hi).2
            rcases eq_gapMap_or k i with h1 | h2 | ⟨j, hj⟩
            · exfalso
              have hip : i = p₁ := Fin.ext h1
              rw [hip, z.apply_firstPos] at hval
              exact (Fin.castSucc_lt_last v).ne hval.symm
            · exfalso
              have hip : i = p₂ := Fin.ext (h2.trans hp₂.symm)
              rw [hip, z.apply_secondPos] at hval
              exact (Fin.castSucc_lt_last v).ne hval.symm
            · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.ext ?_⟩, hj⟩
              have hval' : z (gapMap k j) = v.castSucc := hj.symm ▸ hval
              exact congrArg (Fin.val : Fin (n + 1) → ℕ) hval'
        stirling' := fun j₁ j₂ j₃ h₁₂ h₂₃ h₁₃ ↦ by
          have h13_val : (z (gapMap k j₁)).val = (z (gapMap k j₃)).val :=
            congrArg Fin.val (a₁ := (⟨(z (gapMap k j₁)).val, _⟩ : Fin n)) h₁₃
          have h13z : z (gapMap k j₁) = z (gapMap k j₃) := Fin.ext h13_val
          exact z.stirling (gapMap_strictMono k h₁₂) (gapMap_strictMono k h₂₃) h13z }
    change ((w'.insertPair k) i : Fin (n + 1)).val = (z i).val
    rcases eq_gapMap_or k i with h1 | h2 | ⟨j, rfl⟩
    · have hik : i = ⟨k.val, by omega⟩ := Fin.ext h1
      rw [hik, StirlingPermutation.insertPair_apply_fst]
      have hz : z ⟨k.val, by omega⟩ = Fin.last n := by
        have hkp : (⟨k.val, by omega⟩ : Fin (2 * (n + 1))) = p₁ := Fin.ext rfl
        rw [hkp, z.apply_firstPos]
      rw [hz]
    · have hik : i = ⟨k.val + 1, by omega⟩ := Fin.ext h2
      rw [hik, StirlingPermutation.insertPair_apply_snd]
      have hz : z ⟨k.val + 1, by omega⟩ = Fin.last n := by
        have hkp : (⟨k.val + 1, by omega⟩ : Fin (2 * (n + 1))) = p₂ := Fin.ext hp₂.symm
        rw [hkp, z.apply_secondPos]
      rw [hz]
    · rw [StirlingPermutation.insertPair_gapMap]
      rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.insertPairEquiv`. -/
@[simp, grind =]
theorem insertPairEquiv_apply (n : ℕ) (p : StirlingPermutation n × Fin (2 * n + 1)) :
    insertPairEquiv n p = p.1.insertPair p.2 := by
  change (insertPairEquiv n).toFun p = p.1.insertPair p.2
  rfl

/-- **Gessel–Stanley enumeration**: the number of Stirling permutations of order `n` equals the
odd double factorial `∏ k ∈ Finset.range n, (2 * k + 1)`. -/
theorem card_stirlingPermutation (n : ℕ) :
    Fintype.card (StirlingPermutation n) = ∏ k ∈ Finset.range n, (2 * k + 1) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero]
    let huniq : Unique (StirlingPermutation 0) :=
      { default := canonStirling 0
        uniq := fun w ↦ StirlingPermutation.ext (funext fun i ↦ Fin.elim0 (by simpa using i)) }
    exact Fintype.card_unique
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    calc
      Fintype.card (StirlingPermutation (n + 1))
          = Fintype.card (StirlingPermutation n × Fin (2 * n + 1)) :=
            Fintype.card_congr (insertPairEquiv n).symm
      _ = Fintype.card (StirlingPermutation n) * (2 * n + 1) := by
            rw [Fintype.card_prod, Fintype.card_fin]

/-- Every Stirling permutation of order `0` equals `canonStirling 0`. -/
theorem eq_canonStirling_zero (w : StirlingPermutation 0) : w = canonStirling 0 :=
  StirlingPermutation.ext (funext fun i ↦ Fin.elim0 (by simpa using i))

/-- Every Stirling permutation of order `1` equals `canonStirling 1`. -/
theorem eq_canonStirling_one (w : StirlingPermutation 1) : w = canonStirling 1 := by
  ext i
  fin_cases i <;> simp [Fin.eq_zero]

/-- **Small-order classification for `n = 2`**: a word `w : Fin (2 * 2) → Fin 2` is a Stirling
permutation of order `2` if and only if it is one of `0011`, `0110`, or `1100`. -/
theorem isStirlingPermutation_fin2_iff (w : Fin (2 * 2) → Fin 2) :
    IsStirlingPermutation (n := 2) w ↔
      (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 1 ∧ w 3 = 1) ∨
        (w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 1 ∧ w 3 = 0) ∨
        (w 0 = 1 ∧ w 1 = 1 ∧ w 2 = 0 ∧ w 3 = 0) := by
  constructor
  · intro hw
    let w' : StirlingPermutation 2 := ⟨w, hw.1, hw.2⟩
    have hadj : (w'.secondPos 1).val = (w'.firstPos 1).val + 1 :=
      w'.secondPos_last_eq_succ_firstPos
    have : (w'.firstPos 1).val + 1 < 4 := by
      rw [← hadj]
      exact (w'.secondPos 1).isLt
    have hne : ∀ i : Fin 4, i ≠ w'.firstPos 1 → i ≠ w'.secondPos 1 → w i = 0 := by
      intro i hi1 hi2
      have hne1 : w' i ≠ (1 : Fin 2) := fun h ↦ by
        rcases w'.eq_firstPos_or_secondPos h with rfl | rfl
        · exact hi1 rfl
        · exact hi2 rfl
      by_cases hval : w i = 0
      · exact hval
      · exfalso
        apply hne1
        ext
        have hlt2 : (w i).val < 2 := (w i).isLt
        have hne0 : (w i).val ≠ 0 := fun h ↦ hval (Fin.ext h)
        change (w i).val = (1 : Fin 2).val
        simp only [Fin.val_one]
        omega
    have hfp : (w'.firstPos 1).val = 0 ∨ (w'.firstPos 1).val = 1 ∨ (w'.firstPos 1).val = 2 := by
      omega
    rcases hfp with h0 | h1 | h2
    · have hf : w'.firstPos 1 = 0 := Fin.ext h0
      have hs : w'.secondPos 1 = 1 := Fin.ext (by simp [hadj, h0])
      refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
      · exact hf ▸ w'.apply_firstPos 1
      · exact hs ▸ w'.apply_secondPos 1
      · exact hne 2 (by simp [hf, Fin.ext_iff]) (by simp [hs, Fin.ext_iff])
      · exact hne 3 (by simp [hf, Fin.ext_iff]) (by simp [hs, Fin.ext_iff])
    · have hf : w'.firstPos 1 = 1 := Fin.ext h1
      have hs : w'.secondPos 1 = 2 := Fin.ext (by simp [hadj, h1])
      refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
      · exact hne 0 (by simp [hf, Fin.ext_iff]) (by simp [hs, Fin.ext_iff])
      · exact hf ▸ w'.apply_firstPos 1
      · exact hs ▸ w'.apply_secondPos 1
      · exact hne 3 (by simp [hf, Fin.ext_iff]) (by simp [hs, Fin.ext_iff])
    · have hf : w'.firstPos 1 = 2 := Fin.ext h2
      have hs : w'.secondPos 1 = 3 := Fin.ext (by simp [hadj, h2])
      refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · exact hne 0 (by simp [hf, Fin.ext_iff]) (by simp [hs, Fin.ext_iff])
      · exact hne 1 (by simp [hf, Fin.ext_iff]) (by simp [hs, Fin.ext_iff])
      · exact hf ▸ w'.apply_firstPos 1
      · exact hs ▸ w'.apply_secondPos 1
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · have hw : w = ![0, 0, 1, 1] := by
        funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      rw [hw]
      decide
    · have hw : w = ![0, 1, 1, 0] := by
        funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      rw [hw]
      decide
    · have hw : w = ![1, 1, 0, 0] := by
        funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      rw [hw]
      decide

end Enumeration

/-! ### Nontrivial examples on `n = 2` -/

section Examples

example : IsStirlingPermutation (n := 2) (![0, 1, 1, 0] : Fin (2 * 2) → Fin 2) := by
  rw [isStirlingPermutation_iff]
  refine ⟨fun v ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
  · fin_cases v <;> decide
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

example : ¬ IsStirlingPermutation (n := 2) (![0, 1, 0, 1] : Fin (2 * 2) → Fin 2) := by
  rw [isStirlingPermutation_iff]
  rintro ⟨_, hst⟩
  have hlt := hst (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)
  exact absurd hlt (by decide)

end Examples

end PaperLib.Combinatorics
