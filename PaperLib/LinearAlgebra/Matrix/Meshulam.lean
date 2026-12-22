module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Combinatorics.Hall.Deficiency

/-!
# Lexicographic Matrix Pivots and Meshulam's Theorem on Bounded-Rank Subspaces

This module develops lexicographic echelon pivots for finite rectangular matrices and proves
Meshulam's line-cover theorem (1985) on linear subspaces of matrices of bounded rank over an
arbitrary field (finite or infinite, of any characteristic), together with its echelon dimension
identity and the characteristic-free, field-size-free Flanders dimension bound.

Given linearly ordered finite row and column index types `ι` and `κ`, every nonzero matrix
`A : Matrix ι κ k` possesses a unique lexicographically first nonzero entry
`Matrix.lexPivot A hA : ι × κ` (totalized safely via `Matrix.lexPivot? A : Option (ι × κ)`, which
returns `none` iff `A = 0`). For any submodule `W : Submodule k (Matrix ι κ k)` over a division
ring `k`, Gaussian elimination yields `(Matrix.lexPivotFinset W).card = Module.finrank k W`.

To avoid field-cardinality hypotheses (in particular over `𝔽₂`), the matching-to-rank step is
established via an exact alternating subset-sum minor identity over arbitrary commutative rings
(`Matrix.sum_neg_one_pow_card_mul_det_submatrix_of_lexPivot`): if `A₀, ..., A_{m-1}` have
lexicographic pivots `(rIdx a, cIdx a)` with `rIdx` strictly increasing and `cIdx` injective, then
`∑_{S ⊆ Fin m} (-1)^{#S} det((∑_{s ∈ S} A_s).submatrix rIdx cIdx) =
  (-1)^m ∏_{a : Fin m} A_a (rIdx a) (cIdx a)`.
Combined with Hall's deficiency / König's line-cover theorem from
`TauCeti.Combinatorics.Hall.Deficiency`, this shows that whenever every `A ∈ W` has `A.rank ≤ r`,
`Matrix.lexPivotFinset W` is covered by `R` rows and `C` columns with `R.card + C.card ≤ r`.

## Main declarations

- `Matrix.lexPivot?`, `Matrix.lexPivot`: option-valued and nonzero-guarded lexicographically first
  nonzero entry of a finite matrix, with complete characterization and algebraic laws
  (`Matrix.lexPivot?_eq_none_iff`, `Matrix.lexPivot?_eq_some_iff`, `Matrix.apply_lexPivot_ne_zero`,
  `Matrix.apply_eq_zero_of_toLex_lt_lexPivot`, `Matrix.apply_eq_zero_of_row_lt_lexPivot`,
  `Matrix.apply_eq_zero_of_col_lt_lexPivot`, `Matrix.lexPivot_eq_iff`,
  `Matrix.lexPivot_eq_iff_row_col`, `Matrix.lexPivot_smul`, `Matrix.lexPivot_add_of_toLex_lt`).
- `Matrix.lexPivotSupport`, `Matrix.lexPivotFinset`,
  `Matrix.linearIndependent_of_injective_lexPivot`, `Matrix.card_lexPivotFinset_eq_finrank`:
  the pivot set of a matrix submodule, linear independence of families with distinct pivots, and
  the echelon dimension identity `(Matrix.lexPivotFinset W).card = Module.finrank k W`.
- `Matrix.sum_neg_one_pow_card_mul_det_submatrix_of_lexPivot`,
  `Matrix.exists_finset_det_submatrix_sum_ne_zero_of_lexPivot`,
  `Matrix.exists_mem_le_rank_of_injective_lexPivot`: exact alternating subset-sum minor formula
  over commutative rings and rank lower bound for pivot matchings over integral domains and fields.
- `Matrix.exists_lexPivotFinset_lineCover`, `Matrix.exists_lexPivot_mem_lineCover`,
  `Matrix.exists_lexPivot_mem_lineCover_fin`: **Meshulam's theorem** (1985) on row/column line
  covers of pivots of bounded-rank matrix subspaces in general rectangular and `Fin n` square
  forms.
- `Matrix.card_diag_lexPivotFinset_le_of_forall_rank_le`,
  `Matrix.finrank_le_mul_max_of_forall_rank_le`, `Matrix.finrank_le_mul_card_of_forall_rank_le`:
  diagonal pivot cardinality bound and Flanders's bounded-rank dimension bound over arbitrary
  (including finite) fields.
- `Matrix.exists_alt_fin_three_lexPivotFinset_sharp`,
  `Matrix.exists_zmod_two_alt_fin_three_lineCover`,
  `Matrix.exists_zmod_two_rank_le_one_finrank_eq_three`: concrete `3 × 3` alternating-matrix and
  `ZMod 2` intended-domain and sharpness witnesses.

## References

* Jordan S. Ellenberg, *Sumsets as unions of sumsets of subsets*, arXiv:1612.01929 (2016)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Module

/-! ### Lexicographic matrix pivots -/

section LexPivotZero

private noncomputable def lexSupportFinset {ι κ k : Type*} [Zero k] [Finite ι] [Finite κ]
    (A : Matrix ι κ k) : Finset (ι ×ₗ κ) :=
  have : Finite (ι ×ₗ κ) := (Equiv.finite_iff toLex.symm).mpr inferInstance
  (Set.toFinite {p : ι ×ₗ κ | A (ofLex p).1 (ofLex p).2 ≠ 0}).toFinset

private lemma mem_lexSupportFinset_iff {ι κ k : Type*} [Zero k] [Finite ι] [Finite κ]
    {A : Matrix ι κ k} {p : ι ×ₗ κ} :
    p ∈ lexSupportFinset A ↔ A (ofLex p).1 (ofLex p).2 ≠ 0 := by
  simp [lexSupportFinset]

private lemma lexSupportFinset_nonempty_iff {ι κ k : Type*} [Zero k] [Finite ι] [Finite κ]
    {A : Matrix ι κ k} :
    (lexSupportFinset A).Nonempty ↔ A ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩ h0
    rw [mem_lexSupportFinset_iff, h0] at hp
    exact hp rfl
  · intro hA
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hA
    ext i j
    by_contra hij
    have hmem : toLex (i, j) ∈ lexSupportFinset A := mem_lexSupportFinset_iff.mpr hij
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem

variable {ι κ k : Type*} [Zero k] [Finite ι] [Finite κ] [LinearOrder ι] [LinearOrder κ]

/-- Option-valued lexicographically first nonzero entry of a finite matrix `A : Matrix ι κ k`:
returns `some (i, j)` where `toLex (i, j)` is minimal in `ι ×ₗ κ` with `A i j ≠ 0` when `A ≠ 0`,
and `none` when `A = 0`. -/
noncomputable def lexPivot? (A : Matrix ι κ k) : Option (ι × κ) :=
  if h : (lexSupportFinset A).Nonempty then
    some (ofLex ((lexSupportFinset A).min' h))
  else
    none

/-- Characterization of `Matrix.lexPivot?` as `Finset.min'` on the finite lexicographic support
when nonempty, and `none` otherwise. -/
theorem lexPivot?_def (A : Matrix ι κ k) :
    have : Finite (ι ×ₗ κ) := (Equiv.finite_iff toLex.symm).mpr inferInstance
    A.lexPivot? =
      if h : (Set.toFinite {p : ι ×ₗ κ | A (ofLex p).1 (ofLex p).2 ≠ 0}).toFinset.Nonempty then
        some (ofLex ((Set.toFinite {p : ι ×ₗ κ | A (ofLex p).1 (ofLex p).2 ≠ 0}).toFinset.min' h))
      else
        none := by
  rfl

@[simp, grind =]
theorem lexPivot?_zero : (0 : Matrix ι κ k).lexPivot? = none := by
  unfold lexPivot?
  split_ifs with h
  · exfalso
    exact (lexSupportFinset_nonempty_iff.mp h) rfl
  · rfl

@[simp, grind =]
theorem lexPivot?_eq_none_iff {A : Matrix ι κ k} : A.lexPivot? = none ↔ A = 0 := by
  unfold lexPivot?
  split_ifs with h
  · simp [lexSupportFinset_nonempty_iff.mp h]
  · simp [not_not.mp (mt lexSupportFinset_nonempty_iff.mpr h)]

@[simp, grind =]
theorem isSome_lexPivot?_iff {A : Matrix ι κ k} : A.lexPivot?.isSome ↔ A ≠ 0 := by
  rw [Option.isSome_iff_ne_none, ne_eq, lexPivot?_eq_none_iff]

/-- `A.lexPivot? = some p` if and only if `A p.1 p.2 ≠ 0` and every strictly lexicographically
smaller index pair has zero entry. -/
theorem lexPivot?_eq_some_iff {A : Matrix ι κ k} {p : ι × κ} :
    A.lexPivot? = some p ↔
      A p.1 p.2 ≠ 0 ∧ ∀ q : ι × κ, toLex q < toLex p → A q.1 q.2 = 0 := by
  unfold lexPivot?
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨mem_lexSupportFinset_iff.mp ((lexSupportFinset A).min'_mem h), fun q hq ↦ ?_⟩
      by_contra hq0
      have hmem : toLex q ∈ lexSupportFinset A := mem_lexSupportFinset_iff.mpr hq0
      exact not_lt_of_ge ((lexSupportFinset A).min'_le (toLex q) hmem) hq
    · rintro ⟨hp, hmin⟩
      have hmem : toLex p ∈ lexSupportFinset A := mem_lexSupportFinset_iff.mpr hp
      have hle1 : (lexSupportFinset A).min' h ≤ toLex p :=
        (lexSupportFinset A).min'_le (toLex p) hmem
      have hle2 : toLex p ≤ (lexSupportFinset A).min' h := by
        by_contra hlt
        rw [not_le] at hlt
        have hmem' := mem_lexSupportFinset_iff.mp ((lexSupportFinset A).min'_mem h)
        exact hmem' (hmin (ofLex ((lexSupportFinset A).min' h)) hlt)
      exact congrArg ofLex (le_antisymm hle1 hle2)
  · simp only [false_iff, not_and]
    intro hp _
    exact h ⟨toLex p, mem_lexSupportFinset_iff.mpr hp⟩

/-- The lexicographically first nonzero entry `(i, j) : ι × κ` of a nonzero matrix
`A : Matrix ι κ k`. -/
noncomputable def lexPivot (A : Matrix ι κ k) (hA : A ≠ 0) : ι × κ :=
  ofLex ((lexSupportFinset A).min' (lexSupportFinset_nonempty_iff.mpr hA))

/-- `Matrix.lexPivot?` evaluates to `some (A.lexPivot hA)` on any nonzero matrix `A`. -/
theorem lexPivot_def (A : Matrix ι κ k) (hA : A ≠ 0) :
    A.lexPivot? = some (A.lexPivot hA) := by
  unfold lexPivot? lexPivot
  have hne : (lexSupportFinset A).Nonempty := lexSupportFinset_nonempty_iff.mpr hA
  split_ifs
  rfl

@[simp]
theorem apply_lexPivot_ne_zero (A : Matrix ι κ k) (hA : A ≠ 0) :
    A (A.lexPivot hA).1 (A.lexPivot hA).2 ≠ 0 :=
  (lexPivot?_eq_some_iff.mp (A.lexPivot_def hA)).1

/-- Every entry strictly preceding `A.lexPivot hA` in lexicographic order vanishes. -/
theorem apply_eq_zero_of_toLex_lt_lexPivot {A : Matrix ι κ k} (hA : A ≠ 0) {p : ι × κ}
    (hp : toLex p < toLex (A.lexPivot hA)) : A p.1 p.2 = 0 :=
  (lexPivot?_eq_some_iff.mp (A.lexPivot_def hA)).2 p hp

/-- Every entry in a row strictly above `(A.lexPivot hA).1` vanishes. -/
theorem apply_eq_zero_of_row_lt_lexPivot {A : Matrix ι κ k} (hA : A ≠ 0) {i : ι}
    (hi : i < (A.lexPivot hA).1) (j : κ) : A i j = 0 :=
  A.apply_eq_zero_of_toLex_lt_lexPivot (p := (i, j)) hA (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi))

/-- Every entry in row `(A.lexPivot hA).1` strictly to the left of `(A.lexPivot hA).2` vanishes. -/
theorem apply_eq_zero_of_col_lt_lexPivot {A : Matrix ι κ k} (hA : A ≠ 0) {j : κ}
    (hj : j < (A.lexPivot hA).2) : A (A.lexPivot hA).1 j = 0 :=
  A.apply_eq_zero_of_toLex_lt_lexPivot (p := ((A.lexPivot hA).1, j)) hA
    (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hj⟩))

/-- `toLex (A.lexPivot hA)` is less than or equal to `toLex (i, j)` for every nonzero entry
`A i j ≠ 0`. -/
theorem toLex_lexPivot_le_of_ne_zero {A : Matrix ι κ k} (hA : A ≠ 0) {i : ι} {j : κ}
    (hij : A i j ≠ 0) : toLex (A.lexPivot hA) ≤ toLex (i, j) := by
  by_contra hlt
  exact hij (A.apply_eq_zero_of_toLex_lt_lexPivot (p := (i, j)) hA (not_le.mp hlt))

/-- Lexicographic minimality characterization of `Matrix.lexPivot`. -/
theorem lexPivot_eq_iff {A : Matrix ι κ k} (hA : A ≠ 0) {p : ι × κ} :
    A.lexPivot hA = p ↔
      A p.1 p.2 ≠ 0 ∧ ∀ q : ι × κ, toLex q < toLex p → A q.1 q.2 = 0 := by
  rw [← Option.some_inj, ← A.lexPivot_def hA, lexPivot?_eq_some_iff]

/-- Row-and-column characterization of `Matrix.lexPivot`. -/
theorem lexPivot_eq_iff_row_col {A : Matrix ι κ k} (hA : A ≠ 0) {i : ι} {j : κ} :
    A.lexPivot hA = (i, j) ↔
      A i j ≠ 0 ∧ (∀ i' < i, ∀ j', A i' j' = 0) ∧ ∀ j' < j, A i j' = 0 := by
  rw [lexPivot_eq_iff]
  refine ⟨fun ⟨hij, hlt⟩ ↦ ⟨hij, fun i' hi' j' ↦
    hlt (i', j') (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi')),
    fun j' hj' ↦ hlt (i, j') (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hj'⟩))⟩,
    fun ⟨hij, hrow, hcol⟩ ↦ ⟨hij, fun ⟨i', j'⟩ hq ↦ ?_⟩⟩
  rcases Prod.Lex.toLex_lt_toLex.mp hq with hi' | ⟨rfl, hj'⟩
  · exact hrow i' hi' j'
  · exact hcol j' hj'

@[simp, grind =]
theorem lexPivot_single {i : ι} {j : κ} {c : k} (hc : c ≠ 0)
    (hsingle : Matrix.single i j c ≠ 0) :
    (Matrix.single i j c).lexPivot hsingle = (i, j) := by
  rw [lexPivot_eq_iff_row_col]
  refine ⟨by rw [single_apply_same]; exact hc, fun i' hi' j' ↦ ?_, fun j' hj' ↦ ?_⟩
  · rw [Matrix.single_apply]
    split_ifs with h
    · exact absurd h.1 (ne_of_lt hi').symm
    · rfl
  · rw [Matrix.single_apply]
    split_ifs with h
    · exact absurd h.2 (ne_of_lt hj').symm
    · rfl

end LexPivotZero

section LexPivotAlgebra

variable {ι κ : Type*} [Finite ι] [Finite κ] [LinearOrder ι] [LinearOrder κ]

@[simp, grind =]
theorem lexPivot_neg {k : Type*} [SubtractionMonoid k] {A : Matrix ι κ k}
    (hA : A ≠ 0) (hneg : -A ≠ 0) :
    (-A).lexPivot hneg = A.lexPivot hA := by
  rw [lexPivot_eq_iff]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [Matrix.neg_apply, neg_ne_zero]
    exact A.apply_lexPivot_ne_zero hA
  · rw [Matrix.neg_apply, A.apply_eq_zero_of_toLex_lt_lexPivot hA hq, neg_zero]

/-- Nonzero scalar multiplication over a semiring without zero divisors preserves `lexPivot`. -/
@[simp, grind =]
theorem lexPivot_smul {k : Type*} [Semiring k] [NoZeroDivisors k] {c : k} {A : Matrix ι κ k}
    (hc : c ≠ 0) (hA : A ≠ 0) (hcA : c • A ≠ 0) :
    (c • A).lexPivot hcA = A.lexPivot hA := by
  rw [lexPivot_eq_iff]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc (A.apply_lexPivot_ne_zero hA)
  · rw [Matrix.smul_apply, A.apply_eq_zero_of_toLex_lt_lexPivot hA hq, smul_zero]

/-- Adding a matrix with strictly larger lexicographic pivot preserves nonzeroness. -/
theorem add_ne_zero_of_toLex_lexPivot_lt {k : Type*} [AddZeroClass k] {A B : Matrix ι κ k}
    (hA : A ≠ 0) (hB : B ≠ 0) (hlt : toLex (A.lexPivot hA) < toLex (B.lexPivot hB)) :
    A + B ≠ 0 := by
  intro h0
  have hp := congrArg (fun M : Matrix ι κ k ↦ M (A.lexPivot hA).1 (A.lexPivot hA).2) h0
  rw [Matrix.add_apply, B.apply_eq_zero_of_toLex_lt_lexPivot hB hlt, add_zero,
    Matrix.zero_apply] at hp
  exact A.apply_lexPivot_ne_zero hA hp

/-- Adding a matrix with strictly larger lexicographic pivot leaves the pivot unchanged. -/
theorem lexPivot_add_of_toLex_lt {k : Type*} [AddZeroClass k] {A B : Matrix ι κ k}
    (hA : A ≠ 0) (hB : B ≠ 0) (hlt : toLex (A.lexPivot hA) < toLex (B.lexPivot hB))
    (hAB : A + B ≠ 0) :
    (A + B).lexPivot hAB = A.lexPivot hA := by
  rw [lexPivot_eq_iff]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [Matrix.add_apply, B.apply_eq_zero_of_toLex_lt_lexPivot hB hlt, add_zero]
    exact A.apply_lexPivot_ne_zero hA
  · rw [Matrix.add_apply, A.apply_eq_zero_of_toLex_lt_lexPivot hA hq,
      B.apply_eq_zero_of_toLex_lt_lexPivot hB (hq.trans hlt), add_zero]

end LexPivotAlgebra

/-! ### Subspace pivot sets and the echelon dimension identity -/

section SubspacePivots

variable {ι κ : Type*} [Finite ι] [Finite κ] [LinearOrder ι] [LinearOrder κ]

/-- The set of lexicographic pivots realized by nonzero matrices in a submodule `W`. -/
def lexPivotSupport {k : Type*} [Semiring k] (W : Submodule k (Matrix ι κ k)) : Set (ι × κ) :=
  {p | ∃ A ∈ W, ∃ hA : A ≠ 0, A.lexPivot hA = p}

/-- Unfolds `Matrix.lexPivotSupport`. -/
theorem lexPivotSupport_def {k : Type*} [Semiring k] (W : Submodule k (Matrix ι κ k)) :
    lexPivotSupport W = {p | ∃ A ∈ W, ∃ hA : A ≠ 0, A.lexPivot hA = p} := by
  unfold lexPivotSupport
  rfl

@[simp, grind =]
theorem mem_lexPivotSupport_iff {k : Type*} [Semiring k] {W : Submodule k (Matrix ι κ k)}
    {p : ι × κ} :
    p ∈ lexPivotSupport W ↔ ∃ A ∈ W, ∃ hA : A ≠ 0, A.lexPivot hA = p := by
  rw [lexPivotSupport_def]
  rfl

/-- The finite set of lexicographic pivots realized by nonzero matrices in a submodule `W`. -/
noncomputable def lexPivotFinset {k : Type*} [Semiring k]
    (W : Submodule k (Matrix ι κ k)) : Finset (ι × κ) :=
  (Set.toFinite (lexPivotSupport W)).toFinset

/-- Unfolds `Matrix.lexPivotFinset` as the `toFinset` of `Matrix.lexPivotSupport`. -/
theorem lexPivotFinset_def {k : Type*} [Semiring k] (W : Submodule k (Matrix ι κ k)) :
    lexPivotFinset W = (Set.toFinite (lexPivotSupport W)).toFinset := by
  rfl

@[simp, grind =]
theorem mem_lexPivotFinset_iff {k : Type*} [Semiring k] {W : Submodule k (Matrix ι κ k)}
    {p : ι × κ} :
    p ∈ lexPivotFinset W ↔ ∃ A ∈ W, ∃ hA : A ≠ 0, A.lexPivot hA = p := by
  simp [lexPivotFinset_def]

@[simp, grind =]
theorem coe_lexPivotFinset {k : Type*} [Semiring k] (W : Submodule k (Matrix ι κ k)) :
    (lexPivotFinset W : Set (ι × κ)) = lexPivotSupport W := by
  ext p
  simp

/-- Any nonzero matrix `A ∈ W` has its lexicographic pivot in `Matrix.lexPivotFinset W`. -/
theorem lexPivot_mem_lexPivotFinset {k : Type*} [Semiring k] {W : Submodule k (Matrix ι κ k)}
    {A : Matrix ι κ k} (hAW : A ∈ W) (hA : A ≠ 0) :
    A.lexPivot hA ∈ lexPivotFinset W :=
  mem_lexPivotFinset_iff.mpr ⟨A, hAW, hA, rfl⟩

@[simp, grind =]
theorem lexPivotFinset_bot {k : Type*} [Semiring k] :
    lexPivotFinset (⊥ : Submodule k (Matrix ι κ k)) = ∅ := by
  ext p
  simp only [mem_lexPivotFinset_iff, Submodule.mem_bot, Finset.notMem_empty, iff_false]
  rintro ⟨A, rfl, hA, -⟩
  exact hA rfl

@[gcongr]
theorem lexPivotFinset_mono {k : Type*} [Semiring k] {W₁ W₂ : Submodule k (Matrix ι κ k)}
    (h : W₁ ≤ W₂) : lexPivotFinset W₁ ⊆ lexPivotFinset W₂ := by
  intro p hp
  obtain ⟨A, hAW, hA, rfl⟩ := mem_lexPivotFinset_iff.mp hp
  exact lexPivot_mem_lexPivotFinset (h hAW) hA

/-- Any family of nonzero matrices with pairwise distinct lexicographic pivots is linearly
independent over a ring without zero divisors. -/
theorem linearIndependent_of_injective_lexPivot {k α : Type*} [Ring k] [NoZeroDivisors k]
    {f : α → Matrix ι κ k} (hf0 : ∀ a, f a ≠ 0)
    (hinj : Function.Injective (fun a ↦ (f a).lexPivot (hf0 a))) :
    LinearIndependent k f := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl0
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
  let pivMap : α ↪ ι ×ₗ κ :=
    ⟨fun a ↦ toLex ((f a).lexPivot (hf0 a)), fun a b hab ↦ hinj (toLex.injective hab)⟩
  let S : Finset (ι ×ₗ κ) := l.support.map pivMap
  have hS : S.Nonempty := hsupp.map
  let pmin : ι ×ₗ κ := S.min' hS
  have hpmin : pmin ∈ S := S.min'_mem hS
  obtain ⟨a₀, ha₀_supp, ha₀_eq⟩ := Finset.mem_map.mp hpmin
  have hval : (∑ b ∈ l.support, l b * f b ((f a₀).lexPivot (hf0 a₀)).1
      ((f a₀).lexPivot (hf0 a₀)).2) = 0 := by
    have h0 := congrArg (fun M : Matrix ι κ k ↦
      M ((f a₀).lexPivot (hf0 a₀)).1 ((f a₀).lexPivot (hf0 a₀)).2) hl
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] using h0
  rw [Finset.sum_eq_single a₀] at hval
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₀_supp)
      ((f a₀).apply_lexPivot_ne_zero (hf0 a₀)) hval
  · intro b hb hba₀
    have hbS : pivMap b ∈ S := Finset.mem_map.mpr ⟨b, hb, rfl⟩
    have hle : pmin ≤ pivMap b := S.min'_le (pivMap b) hbS
    have hne : pmin ≠ pivMap b := by
      rw [← ha₀_eq]
      exact fun heq ↦ hba₀ (pivMap.injective heq).symm
    have hlt : toLex ((f a₀).lexPivot (hf0 a₀)) < toLex ((f b).lexPivot (hf0 b)) := by
      have hlt' : pivMap a₀ < pivMap b := ha₀_eq.symm ▸ lt_of_le_of_ne hle hne
      exact hlt'
    rw [(f b).apply_eq_zero_of_toLex_lt_lexPivot (hf0 b) hlt, mul_zero]
  · intro ha₀
    exact absurd ha₀_supp ha₀

private lemma mem_span_pivotBasis_aux {k : Type*} [DivisionRing k]
    [Fintype (ι ×ₗ κ)]
    (W : Submodule k (Matrix ι κ k))
    (g : lexPivotFinset W → W)
    (hg0 : ∀ p, (g p : Matrix ι κ k) ≠ 0)
    (hgpiv : ∀ p : lexPivotFinset W, (g p : Matrix ι κ k).lexPivot (hg0 p) = p.val) :
    ∀ n : ℕ, ∀ B : W,
      (∀ hB : (B : Matrix ι κ k) ≠ 0,
        (Finset.univ.filter fun q : ι ×ₗ κ ↦
          toLex ((B : Matrix ι κ k).lexPivot hB) ≤ q).card ≤ n) →
      B ∈ Submodule.span k (Set.range g)
  | 0, B, hcard => by
      by_cases hB : (B : Matrix ι κ k) = 0
      · have hB0 : B = 0 := Subtype.ext hB
        rw [hB0]
        exact Submodule.zero_mem _
      · exfalso
        have hmem : toLex ((B : Matrix ι κ k).lexPivot hB) ∈
            Finset.univ.filter (fun q : ι ×ₗ κ ↦ toLex ((B : Matrix ι κ k).lexPivot hB) ≤ q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have hpos : 0 < (Finset.univ.filter
            fun q : ι ×ₗ κ ↦ toLex ((B : Matrix ι κ k).lexPivot hB) ≤ q).card :=
          Finset.card_pos.mpr ⟨_, hmem⟩
        exact Nat.not_lt_zero _ (hpos.trans_le (hcard hB))
  | n + 1, B, hcard => by
      by_cases hB : (B : Matrix ι κ k) = 0
      · have hB0 : B = 0 := Subtype.ext hB
        rw [hB0]
        exact Submodule.zero_mem _
      · let p₀ : lexPivotFinset W :=
          ⟨(B : Matrix ι κ k).lexPivot hB, lexPivot_mem_lexPivotFinset B.property hB⟩
        let c : k :=
          (B : Matrix ι κ k) p₀.val.1 p₀.val.2 * ((g p₀ : Matrix ι κ k) p₀.val.1 p₀.val.2)⁻¹
        let B' : W := B - c • g p₀
        have hg_ne : (g p₀ : Matrix ι κ k) p₀.val.1 p₀.val.2 ≠ 0 := by
          have hne := (g p₀ : Matrix ι κ k).apply_lexPivot_ne_zero (hg0 p₀)
          rwa [hgpiv p₀] at hne
        have hB'_p₀ : (B' : Matrix ι κ k) p₀.val.1 p₀.val.2 = 0 := by
          change (B : Matrix ι κ k) p₀.val.1 p₀.val.2 -
            c * (g p₀ : Matrix ι κ k) p₀.val.1 p₀.val.2 = 0
          dsimp only [c]
          rw [mul_assoc, inv_mul_cancel₀ hg_ne, mul_one, sub_self]
        have hB'_lt : ∀ q : ι × κ, toLex q < toLex p₀.val →
            (B' : Matrix ι κ k) q.1 q.2 = 0 := by
          intro q hq
          have hBq : (B : Matrix ι κ k) q.1 q.2 = 0 :=
            (B : Matrix ι κ k).apply_eq_zero_of_toLex_lt_lexPivot hB hq
          have hgq : (g p₀ : Matrix ι κ k) q.1 q.2 = 0 := by
            refine (g p₀ : Matrix ι κ k).apply_eq_zero_of_toLex_lt_lexPivot (hg0 p₀) ?_
            simpa only [hgpiv p₀] using hq
          change (B : Matrix ι κ k) q.1 q.2 - c * (g p₀ : Matrix ι κ k) q.1 q.2 = 0
          rw [hBq, hgq, mul_zero, sub_zero]
        have hB'_mem : B' ∈ Submodule.span k (Set.range g) := by
          refine mem_span_pivotBasis_aux W g hg0 hgpiv n B' fun hB' ↦ ?_
          have hp₀_lt : toLex p₀.val < toLex ((B' : Matrix ι κ k).lexPivot hB') := by
            rcases lt_trichotomy (toLex p₀.val) (toLex ((B' : Matrix ι κ k).lexPivot hB')) with
              hlt | heq | hgt
            · exact hlt
            · exfalso
              have hpiv_eq : (B' : Matrix ι κ k).lexPivot hB' = p₀.val := toLex.injective heq.symm
              exact (B' : Matrix ι κ k).apply_lexPivot_ne_zero hB' (hpiv_eq ▸ hB'_p₀)
            · exfalso
              exact (B' : Matrix ι κ k).apply_lexPivot_ne_zero hB'
                (hB'_lt ((B' : Matrix ι κ k).lexPivot hB') hgt)
          have hssub :
              (Finset.univ.filter fun q : ι ×ₗ κ ↦
                toLex ((B' : Matrix ι κ k).lexPivot hB') ≤ q) ⊂
                (Finset.univ.filter fun q : ι ×ₗ κ ↦ toLex p₀.val ≤ q) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun q hq ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ q, hp₀_lt.le.trans (Finset.mem_filter.mp hq).2⟩, fun heq ↦ ?_⟩
            have hmem : toLex p₀.val ∈ Finset.univ.filter (fun q : ι ×ₗ κ ↦ toLex p₀.val ≤ q) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
            rw [← heq] at hmem
            exact not_le_of_gt hp₀_lt (Finset.mem_filter.mp hmem).2
          have hlt_card := Finset.card_lt_card hssub
          have hle_card := hcard hB
          change _ ≤ n
          dsimp only [p₀] at hlt_card
          omega
        have hcg : c • g p₀ ∈ Submodule.span k (Set.range g) :=
          Submodule.smul_mem _ c (Submodule.subset_span ⟨p₀, rfl⟩)
        have hBeq : B = B' + c • g p₀ := (sub_add_cancel B (c • g p₀)).symm
        rw [hBeq]
        exact Submodule.add_mem _ hB'_mem hcg

/-- **Echelon pivot dimension identity**: over any division ring `k`, the cardinality of
`Matrix.lexPivotFinset W` equals `Module.finrank k W`. -/
theorem card_lexPivotFinset_eq_finrank {k : Type*} [DivisionRing k]
    (W : Submodule k (Matrix ι κ k)) :
    (lexPivotFinset W).card = finrank k W := by
  have : Finite (ι ×ₗ κ) := (Equiv.finite_iff toLex.symm).mpr inferInstance
  let _ : Fintype (ι ×ₗ κ) := Fintype.ofFinite (ι ×ₗ κ)
  have hex : ∀ p : lexPivotFinset W, ∃ A : W, ∃ hA : (A : Matrix ι κ k) ≠ 0,
      (A : Matrix ι κ k).lexPivot hA = p.val := by
    rintro ⟨p, hp⟩
    obtain ⟨A, hAW, hA, hpiv⟩ := mem_lexPivotFinset_iff.mp hp
    exact ⟨⟨A, hAW⟩, hA, hpiv⟩
  choose g hg0 hgpiv using hex
  have hli_ambient : LinearIndependent k (fun p : lexPivotFinset W ↦ (g p : Matrix ι κ k)) :=
    linearIndependent_of_injective_lexPivot hg0 fun p q hpq ↦ by
      apply Subtype.ext
      have hp' := hgpiv p
      have hq' := hgpiv q
      exact hp'.symm.trans (hpq.trans hq')
  have hli : LinearIndependent k g := by
    have hcomp : (fun p ↦ (g p : Matrix ι κ k)) = W.subtype ∘ g := rfl
    rw [hcomp] at hli_ambient
    exact hli_ambient.of_comp W.subtype
  have htop : ⊤ ≤ Submodule.span k (Set.range g) := fun B _ ↦
    mem_span_pivotBasis_aux W g hg0 hgpiv (Fintype.card (ι ×ₗ κ)) B
      fun _ ↦ Finset.card_le_univ _
  let hb : Basis (lexPivotFinset W) k W := Basis.mk hli htop
  rw [finrank_eq_card_basis hb, Fintype.card_coe]

end SubspacePivots

/-! ### Alternating subset-sum minor identity and matching rank bound -/

section AlternatingMinor

private lemma sum_neg_one_pow_card_of_subset {R : Type*} [CommRing R] {m : ℕ}
    (I : Finset (Fin m)) :
    (∑ S : Finset (Fin m), (-1 : R) ^ S.card * (if I ⊆ S then 1 else 0)) =
      if I = Finset.univ then (-1 : R) ^ m else 0 := by
  have hprod := Finset.prod_add (fun x : Fin m ↦ (-1 : R))
    (fun x : Fin m ↦ if x ∈ I then (0 : R) else 1) (Finset.univ : Finset (Fin m))
  rw [Finset.powerset_univ] at hprod
  have hrhs :
      (∑ S : Finset (Fin m), (∏ x ∈ S, (-1 : R)) *
          ∏ x ∈ Finset.univ \ S, (if x ∈ I then (0 : R) else 1)) =
        ∑ S : Finset (Fin m), (-1 : R) ^ S.card * (if I ⊆ S then 1 else 0) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const]
    congr 1
    split_ifs with hIS
    · refine Finset.prod_eq_one fun x hx ↦ ?_
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have hxI : x ∉ I := fun h ↦ hxS (hIS h)
      simp [hxI]
    · rw [Finset.not_subset] at hIS
      obtain ⟨x, hxI, hxS⟩ := hIS
      exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩) (by simp [hxI])
  rw [← hrhs, ← hprod]
  split_ifs with hI
  · subst hI
    simp [Finset.prod_const, Fintype.card_fin]
  · have hex : ∃ x : Fin m, x ∉ I := by
      by_contra hall
      push Not at hall
      exact hI (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨x, hx⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

private lemma eq_id_of_surjective_of_le {m : ℕ} {f : Fin m → Fin m}
    (hsurj : Function.Surjective f) (hle : ∀ a : Fin m, f a ≤ a) :
    ∀ a : Fin m, f a = a := by
  have hbij : Function.Bijective f := Finite.surjective_iff_bijective.mp hsurj
  let e : Fin m ≃ Fin m := Equiv.ofBijective f hbij
  have hsum : ∑ a : Fin m, (f a : ℕ) = ∑ a : Fin m, (a : ℕ) :=
    Equiv.sum_comp e (fun x : Fin m ↦ (x : ℕ))
  have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun a : Fin m ↦ (f a : ℕ)) (g := fun a : Fin m ↦ (a : ℕ))
    (fun a _ ↦ Fin.le_def.mp (hle a))).mp hsum
  exact fun a ↦ Fin.ext (hall a (Finset.mem_univ a))

private lemma det_eq_prod_diag_of_upperTriangular {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (hM : ∀ a b : Fin m, b < a → M a b = 0) :
    M.det = ∏ a : Fin m, M a a := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ _ hσ1
    have hzero : ∃ a : Fin m, a < σ a := by
      by_contra hall
      push Not at hall
      exact hσ1 (Equiv.ext (eq_id_of_surjective_of_le σ.surjective hall))
    obtain ⟨a, ha⟩ := hzero
    have hprod0 : (∏ i : Fin m, M (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (hM (σ a) a ha)
    rw [hprod0, mul_zero]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

private lemma prod_apply_perm_eq_prod_inv {R : Type*} [CommMonoid R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (σ : Equiv.Perm (Fin m)) :
    (∏ a : Fin m, M (σ a) a) = ∏ a : Fin m, M a (σ⁻¹ a) := by
  simpa using (Equiv.prod_comp σ⁻¹ fun a ↦ M (σ a) a).symm

private lemma sum_neg_one_pow_card_mul_det_sum {R : Type*} [CommRing R] {m : ℕ}
    (B : Fin m → Matrix (Fin m) (Fin m) R)
    (hB : ∀ a s : Fin m, a < s → ∀ b : Fin m, B s a b = 0) :
    (∑ S : Finset (Fin m), (-1 : R) ^ S.card * (∑ s ∈ S, B s).det) =
      (-1 : R) ^ m * (Matrix.of fun a b ↦ B a a b).det := by
  have hexpand : ∀ S : Finset (Fin m),
      (∑ s ∈ S, B s).det =
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) *
          ∑ f : Fin m → Fin m,
            (if Finset.univ.image f ⊆ S then (1 : R) else 0) *
              ∏ a : Fin m, B (f a) a (σ⁻¹ a) := by
    intro S
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [prod_apply_perm_eq_prod_inv]
    have hprod_eq : (∏ a : Fin m, (∑ s ∈ S, B s) a (σ⁻¹ a)) =
        ∏ a : Fin m, ∑ s : Fin m, (if s ∈ S then B s a (σ⁻¹ a) else 0) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Matrix.sum_apply, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hprod_eq, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with hfS
    · rw [one_mul]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hfa : f a ∈ S := hfS (Finset.mem_image_of_mem f (Finset.mem_univ a))
      simp [hfa]
    · rw [zero_mul]
      rw [Finset.not_subset] at hfS
      obtain ⟨_, hx, hxS⟩ := hfS
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hxS])
  have hLHS :
      (∑ S : Finset (Fin m), (-1 : R) ^ S.card * (∑ s ∈ S, B s).det) =
        ∑ σ : Equiv.Perm (Fin m),
          ∑ S : Finset (Fin m),
            (-1 : R) ^ S.card *
              (((Equiv.Perm.sign σ : ℤ) : R) *
                ∑ f : Fin m → Fin m,
                  (if Finset.univ.image f ⊆ S then (1 : R) else 0) *
                    ∏ a : Fin m, B (f a) a (σ⁻¹ a)) := by
    simp_rw [hexpand, Finset.mul_sum]
    exact Finset.sum_comm
  have hRHS : (-1 : R) ^ m * (Matrix.of fun a b ↦ B a a b).det =
      ∑ σ : Equiv.Perm (Fin m), (-1 : R) ^ m *
        (((Equiv.Perm.sign σ : ℤ) : R) * ∏ a : Fin m, B a a (σ⁻¹ a)) := by
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [prod_apply_perm_eq_prod_inv]
    simp only [of_apply]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hswap :
      (∑ S : Finset (Fin m),
          (-1 : R) ^ S.card *
            (((Equiv.Perm.sign σ : ℤ) : R) *
              ∑ f : Fin m → Fin m,
                (if Finset.univ.image f ⊆ S then (1 : R) else 0) *
                  ∏ a : Fin m, B (f a) a (σ⁻¹ a))) =
        ((Equiv.Perm.sign σ : ℤ) : R) *
          ∑ f : Fin m → Fin m,
            (∑ S : Finset (Fin m), (-1 : R) ^ S.card *
              (if Finset.univ.image f ⊆ S then (1 : R) else 0)) *
            ∏ a : Fin m, B (f a) a (σ⁻¹ a) := by
    have h1 :
        (∑ S : Finset (Fin m),
            (-1 : R) ^ S.card *
              (((Equiv.Perm.sign σ : ℤ) : R) *
                ∑ f : Fin m → Fin m,
                  (if Finset.univ.image f ⊆ S then (1 : R) else 0) *
                    ∏ a : Fin m, B (f a) a (σ⁻¹ a))) =
          ∑ S : Finset (Fin m), ∑ f : Fin m → Fin m,
            ((Equiv.Perm.sign σ : ℤ) : R) *
              ((-1 : R) ^ S.card * (if Finset.univ.image f ⊆ S then (1 : R) else 0) *
                ∏ a : Fin m, B (f a) a (σ⁻¹ a)) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  rw [hswap]
  have hf_sum :
      (∑ f : Fin m → Fin m,
          (∑ S : Finset (Fin m), (-1 : R) ^ S.card *
            (if Finset.univ.image f ⊆ S then (1 : R) else 0)) *
          ∏ a : Fin m, B (f a) a (σ⁻¹ a)) =
        (-1 : R) ^ m * ∏ a : Fin m, B a a (σ⁻¹ a) := by
    rw [Finset.sum_eq_single (id : Fin m → Fin m)]
    · rw [sum_neg_one_pow_card_of_subset]
      have hid_univ : Finset.univ.image (id : Fin m → Fin m) = Finset.univ := by simp
      simp [hid_univ]
    · intro f _ hfid
      rw [sum_neg_one_pow_card_of_subset]
      split_ifs with hfuniv
      · have hsurj : Function.Surjective f := fun y ↦ by
          have hy : y ∈ Finset.univ.image f := by rw [hfuniv]; exact Finset.mem_univ y
          obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy
          exact ⟨x, hx⟩
        have hgt : ∃ a : Fin m, a < f a := by
          by_contra hall
          push Not at hall
          exact hfid (funext (eq_id_of_surjective_of_le hsurj hall))
        obtain ⟨a, ha⟩ := hgt
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (hB a (f a) ha (σ⁻¹ a)), mul_zero]
      · rw [zero_mul]
    · intro hid
      exact absurd (Finset.mem_univ _) hid
  rw [hf_sum]
  exact (mul_left_comm _ _ _).symm

/-- **Alternating subset-sum minor identity**: for nonzero matrices `A₀, ..., A_{m-1}` over a
commutative ring `k` whose lexicographic pivots `(rIdx a, cIdx a)` have strictly increasing rows
`rIdx` and pairwise distinct columns `cIdx`, the signed alternating sum of `(rIdx, cIdx)`-minors of
all subset sums equals `(-1)^m` times the product of the pivot entries. -/
theorem sum_neg_one_pow_card_mul_det_submatrix_of_lexPivot
    {ι κ k : Type*} [CommRing k] [Finite ι] [Finite κ] [LinearOrder ι] [LinearOrder κ]
    {m : ℕ} {rIdx : Fin m → ι} {cIdx : Fin m → κ} (hr : StrictMono rIdx)
    (hc : Function.Injective cIdx) (A : Fin m → Matrix ι κ k) (hA : ∀ a, A a ≠ 0)
    (hpiv : ∀ a, (A a).lexPivot (hA a) = (rIdx a, cIdx a)) :
    (∑ S : Finset (Fin m), (-1 : k) ^ S.card * ((∑ s ∈ S, A s).submatrix rIdx cIdx).det) =
      (-1 : k) ^ m * ∏ a : Fin m, A a (rIdx a) (cIdx a) := by
  let B : Fin m → Matrix (Fin m) (Fin m) k := fun s ↦ (A s).submatrix rIdx cIdx
  have hsub : ∀ S : Finset (Fin m), (∑ s ∈ S, A s).submatrix rIdx cIdx = ∑ s ∈ S, B s := fun S ↦ by
    ext a b
    simp [B, Matrix.sum_apply]
  simp_rw [hsub]
  have hB : ∀ a s : Fin m, a < s → ∀ b : Fin m, B s a b = 0 := fun a s has b ↦ by
    change A s (rIdx a) (cIdx b) = 0
    refine (A s).apply_eq_zero_of_row_lt_lexPivot (hA s) ?_ (cIdx b)
    rw [hpiv s]
    exact hr has
  rw [sum_neg_one_pow_card_mul_det_sum B hB]
  congr 1
  let M : Matrix (Fin m) (Fin m) k := Matrix.of fun a b ↦ A a (rIdx a) (cIdx b)
  change M.det = ∏ a : Fin m, A a (rIdx a) (cIdx a)
  let J : Finset κ := Finset.univ.image cIdx
  have hJcard : J.card = m := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_fin]
  let eJ : Fin m ↪o κ := J.orderEmbOfFin hJcard
  have hcard_eq : Fintype.card (Fin m) = Fintype.card J := by
    rw [Fintype.card_fin, Fintype.card_coe, hJcard]
  let f₁ : Fin m → J := fun a ↦ ⟨cIdx a, Finset.mem_image_of_mem cIdx (Finset.mem_univ a)⟩
  have hf₁_bij : Function.Bijective f₁ :=
    (Fintype.bijective_iff_injective_and_card f₁).mpr
      ⟨fun a b hab ↦ hc (congrArg Subtype.val hab), hcard_eq⟩
  let f₂ : Fin m → J := fun a ↦ ⟨eJ a, J.orderEmbOfFin_mem hJcard a⟩
  have hf₂_bij : Function.Bijective f₂ :=
    (Fintype.bijective_iff_injective_and_card f₂).mpr
      ⟨fun a b hab ↦ eJ.injective (congrArg Subtype.val hab), hcard_eq⟩
  let τ : Equiv.Perm (Fin m) := (Equiv.ofBijective f₂ hf₂_bij).trans
    (Equiv.ofBijective f₁ hf₁_bij).symm
  have hτ_col : ∀ a : Fin m, cIdx (τ a) = eJ a := fun a ↦ by
    have happ := (Equiv.ofBijective f₁ hf₁_bij).apply_symm_apply (f₂ a)
    exact congrArg Subtype.val happ
  rw [← Matrix.det_reindex_self τ.symm M]
  have htri : ∀ a b : Fin m, b < a → (M.reindex τ.symm τ.symm) a b = 0 := fun a b hba ↦ by
    change A (τ a) (rIdx (τ a)) (cIdx (τ b)) = 0
    have hlt_col : cIdx (τ b) < ((A (τ a)).lexPivot (hA (τ a))).2 := by
      rw [hpiv (τ a), hτ_col b, hτ_col a]
      exact eJ.strictMono hba
    have hrow_eq : rIdx (τ a) = ((A (τ a)).lexPivot (hA (τ a))).1 := by
      rw [hpiv (τ a)]
    rw [hrow_eq]
    exact (A (τ a)).apply_eq_zero_of_col_lt_lexPivot (hA (τ a)) hlt_col
  rw [det_eq_prod_diag_of_upperTriangular _ htri]
  change (∏ a : Fin m, A (τ a) (rIdx (τ a)) (cIdx (τ a))) = ∏ a : Fin m, A a (rIdx a) (cIdx a)
  exact Equiv.prod_comp τ fun a ↦ A a (rIdx a) (cIdx a)

/-- Over an integral domain `k`, if `A₀, ..., A_{m-1}` have lexicographic pivots `(rIdx a, cIdx a)`
with strictly increasing rows and injective columns, then some subset sum `∑_{s ∈ S} A_s` has
nonzero `(rIdx, cIdx)`-minor. -/
theorem exists_finset_det_submatrix_sum_ne_zero_of_lexPivot
    {ι κ k : Type*} [CommRing k] [IsDomain k] [Finite ι] [Finite κ]
    [LinearOrder ι] [LinearOrder κ]
    {m : ℕ} {rIdx : Fin m → ι} {cIdx : Fin m → κ} (hr : StrictMono rIdx)
    (hc : Function.Injective cIdx) (A : Fin m → Matrix ι κ k) (hA : ∀ a, A a ≠ 0)
    (hpiv : ∀ a, (A a).lexPivot (hA a) = (rIdx a, cIdx a)) :
    ∃ S : Finset (Fin m), ((∑ s ∈ S, A s).submatrix rIdx cIdx).det ≠ 0 := by
  have hsum := sum_neg_one_pow_card_mul_det_submatrix_of_lexPivot hr hc A hA hpiv
  have hrhs_ne : (-1 : k) ^ m * ∏ a : Fin m, A a (rIdx a) (cIdx a) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
    have hne := (A a).apply_lexPivot_ne_zero (hA a)
    rwa [hpiv a] at hne
  by_contra hall
  push Not at hall
  have hzero :
      (∑ S : Finset (Fin m), (-1 : k) ^ S.card * ((∑ s ∈ S, A s).submatrix rIdx cIdx).det) = 0 :=
    Finset.sum_eq_zero fun S _ ↦ by rw [hall S, mul_zero]
  exact hrhs_ne (hsum ▸ hzero)

/-- Any partial injective pivot matching `(i, f i) ∈ lexPivotFinset W` on `D : Finset ι` forces the
existence of a matrix `B ∈ W` of rank at least `D.card`. -/
theorem exists_mem_le_rank_of_injective_lexPivot
    {ι κ k : Type*} [CommRing k] [IsDomain k] [Finite ι] [Finite κ]
    [LinearOrder ι] [LinearOrder κ] {W : Submodule k (Matrix ι κ k)}
    (D : Finset ι) {f : D → κ} (hf : Function.Injective f)
    (hpiv : ∀ i : D, (i.val, f i) ∈ lexPivotFinset W) :
    ∃ B ∈ W, D.card ≤ B.rank := by
  let eD : Fin D.card ↪o ι := D.orderEmbOfFin rfl
  let dIdx : Fin D.card → D := fun a ↦ ⟨eD a, D.orderEmbOfFin_mem rfl a⟩
  have hdIdx_inj : Function.Injective dIdx := fun a b hab ↦
    eD.injective (congrArg Subtype.val hab)
  let rIdx : Fin D.card → ι := fun a ↦ eD a
  let cIdx : Fin D.card → κ := fun a ↦ f (dIdx a)
  have hex : ∀ a : Fin D.card, ∃ M : Matrix ι κ k,
      M ∈ W ∧ ∃ hM : M ≠ 0, M.lexPivot hM = (rIdx a, cIdx a) :=
    fun a ↦ mem_lexPivotFinset_iff.mp (hpiv (dIdx a))
  choose A hAW hA hApiv using hex
  obtain ⟨S, hdet⟩ := exists_finset_det_submatrix_sum_ne_zero_of_lexPivot
    (rIdx := rIdx) (cIdx := cIdx) eD.strictMono (hf.comp hdIdx_inj) A hA hApiv
  refine ⟨∑ s ∈ S, A s, W.sum_mem fun s _ ↦ hAW s, ?_⟩
  calc D.card
      = (((∑ s ∈ S, A s).submatrix rIdx cIdx)).rank := by
        rw [rank_of_det_ne_zero hdet, Fintype.card_fin]
    _ ≤ (∑ s ∈ S, A s).rank := rank_submatrix_le (∑ s ∈ S, A s) rIdx cIdx

end AlternatingMinor

/-! ### Meshulam's line-cover theorem and corollaries -/

section MeshulamTheorem

/-- **Meshulam's line-cover theorem** (`lexPivotFinset` form, 1985): over any field `k` (finite or
infinite, of any characteristic), if every matrix in a subspace `W ≤ Matrix ι κ k` has rank at most
`r`, then `Matrix.lexPivotFinset W` is covered by `R` rows and `C` columns satisfying
`R.card + C.card ≤ r`. -/
theorem exists_lexPivotFinset_lineCover {ι κ k : Type*} [Field k] [Finite ι] [Finite κ]
    [LinearOrder ι] [LinearOrder κ] {W : Submodule k (Matrix ι κ k)} {r : ℕ}
    (hr : ∀ A ∈ W, A.rank ≤ r) :
    ∃ (R : Finset ι) (C : Finset κ),
      R.card + C.card ≤ r ∧ ∀ p ∈ lexPivotFinset W, p.1 ∈ R ∨ p.2 ∈ C := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  let t : ι → Finset κ := fun i ↦ Finset.univ.filter fun j ↦ (i, j) ∈ lexPivotFinset W
  obtain ⟨D, S, f, hf, hft, hcard, -⟩ :=
    Finset.exists_partialInjective_card_add_card_eq_card_add_card_biUnion t
  have hpiv : ∀ i : D, (i.val, f i) ∈ lexPivotFinset W := fun i ↦
    (Finset.mem_filter.mp (hft i)).2
  obtain ⟨B, hBW, hD_le⟩ := exists_mem_le_rank_of_injective_lexPivot D hf hpiv
  have hD_le_r : D.card ≤ r := hD_le.trans (hr B hBW)
  let R : Finset ι := Finset.univ \ S
  let C : Finset κ := S.biUnion t
  have hC : C.card = (S.biUnion t).card := rfl
  have hRS : R.card + S.card = Fintype.card ι := by
    simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  refine ⟨R, C, by omega, fun p hp ↦ ?_⟩
  by_cases hpS : p.1 ∈ S
  · exact Or.inr (Finset.mem_biUnion.mpr ⟨p.1, hpS,
      Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hp⟩⟩)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p.1, hpS⟩)

/-- **Meshulam's line-cover theorem** (elementwise pivot form): over any field `k`, if every matrix
in a subspace `W ≤ Matrix ι κ k` has rank at most `r`, then there exist `R : Finset ι` and
`C : Finset κ` with `R.card + C.card ≤ r` such that every nonzero `A ∈ W` has its lexicographic
pivot in row set `R` or column set `C`. -/
theorem exists_lexPivot_mem_lineCover {ι κ k : Type*} [Field k] [Finite ι] [Finite κ]
    [LinearOrder ι] [LinearOrder κ] {W : Submodule k (Matrix ι κ k)} {r : ℕ}
    (hr : ∀ A ∈ W, A.rank ≤ r) :
    ∃ (R : Finset ι) (C : Finset κ),
      R.card + C.card ≤ r ∧
      ∀ A ∈ W, ∀ hA : A ≠ 0, (A.lexPivot hA).1 ∈ R ∨ (A.lexPivot hA).2 ∈ C := by
  obtain ⟨R, C, hrc, hcov⟩ := exists_lexPivotFinset_lineCover hr
  exact ⟨R, C, hrc, fun A hAW hA ↦ hcov (A.lexPivot hA) (lexPivot_mem_lexPivotFinset hAW hA)⟩

/-- **Meshulam's line-cover theorem** on square `Fin n × Fin n` matrices over any field `k`. -/
theorem exists_lexPivot_mem_lineCover_fin {k : Type*} [Field k] {n r : ℕ}
    {W : Submodule k (Matrix (Fin n) (Fin n) k)} (hr : ∀ A ∈ W, A.rank ≤ r) :
    ∃ R C : Finset (Fin n),
      R.card + C.card ≤ r ∧
      ∀ A ∈ W, ∀ hA : A ≠ 0, (A.lexPivot hA).1 ∈ R ∨ (A.lexPivot hA).2 ∈ C :=
  exists_lexPivot_mem_lineCover hr

/-- In any square matrix subspace `W ≤ Matrix ι ι k` of rank at most `r` over a field `k`, at most
`r` diagonal positions `(i, i)` occur as lexicographic pivots of nonzero matrices in `W`. -/
theorem card_diag_lexPivotFinset_le_of_forall_rank_le {ι k : Type*} [Field k] [Fintype ι]
    [LinearOrder ι] {W : Submodule k (Matrix ι ι k)} {r : ℕ}
    (hr : ∀ A ∈ W, A.rank ≤ r) :
    (Finset.univ.filter fun i : ι ↦ (i, i) ∈ lexPivotFinset W).card ≤ r := by
  obtain ⟨R, C, hrc, hcov⟩ := exists_lexPivotFinset_lineCover hr
  have hsub : (Finset.univ.filter fun i : ι ↦ (i, i) ∈ lexPivotFinset W) ⊆ R ∪ C := by
    intro i hi
    rw [Finset.mem_union]
    exact hcov (i, i) (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le R C).trans hrc)

/-- **Flanders's dimension bound over arbitrary fields** (deduced from Meshulam's theorem without
infinite-field hypotheses): for any field `k` (finite or infinite) and any subspace
`W ≤ Matrix ι κ k` whose matrices all have rank at most `r`,
`Module.finrank k W ≤ r * max (Fintype.card ι) (Fintype.card κ)`. -/
theorem finrank_le_mul_max_of_forall_rank_le {ι κ k : Type*} [Field k] [Fintype ι] [Fintype κ]
    {W : Submodule k (Matrix ι κ k)} {r : ℕ} (hr : ∀ A ∈ W, A.rank ≤ r) :
    finrank k W ≤ r * max (Fintype.card ι) (Fintype.card κ) := by
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let e : Matrix ι κ k ≃ₗ[k] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) k :=
    Matrix.reindexLinearEquiv k k eι eκ
  let W' : Submodule k (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) k) :=
    W.map e.toLinearMap
  have hW'_rank : ∀ A ∈ W', A.rank ≤ r := by
    rintro _ ⟨M, hM, rfl⟩
    change (M.reindex eι eκ).rank ≤ r
    rw [rank_reindex]
    exact hr M hM
  rw [← e.finrank_map_eq W, ← card_lexPivotFinset_eq_finrank W']
  obtain ⟨R, C, hrc, hcov⟩ := exists_lexPivotFinset_lineCover hW'_rank
  have hsub : lexPivotFinset W' ⊆
      R ×ˢ (Finset.univ : Finset (Fin (Fintype.card κ))) ∪
        (Finset.univ : Finset (Fin (Fintype.card ι))) ×ˢ C := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    rcases hcov p hp with hR | hC
    · exact Or.inl ⟨hR, Finset.mem_univ p.2⟩
    · exact Or.inr ⟨Finset.mem_univ p.1, hC⟩
  have hcard_le : (lexPivotFinset W').card ≤
      R.card * Fintype.card κ + Fintype.card ι * C.card := by
    calc (lexPivotFinset W').card
        ≤ (R ×ˢ (Finset.univ : Finset (Fin (Fintype.card κ))) ∪
            (Finset.univ : Finset (Fin (Fintype.card ι))) ×ˢ C).card := Finset.card_le_card hsub
      _ ≤ (R ×ˢ (Finset.univ : Finset (Fin (Fintype.card κ)))).card +
            ((Finset.univ : Finset (Fin (Fintype.card ι))) ×ˢ C).card := Finset.card_union_le _ _
      _ = R.card * Fintype.card κ + Fintype.card ι * C.card := by
          simp [Finset.card_product]
  have hmax₁ : R.card * Fintype.card κ ≤ R.card * max (Fintype.card ι) (Fintype.card κ) :=
    Nat.mul_le_mul_left R.card (le_max_right _ _)
  have hmax₂ : Fintype.card ι * C.card ≤ C.card * max (Fintype.card ι) (Fintype.card κ) := by
    rw [mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left C.card (le_max_left _ _)
  calc (lexPivotFinset W').card
      ≤ R.card * max (Fintype.card ι) (Fintype.card κ) +
          C.card * max (Fintype.card ι) (Fintype.card κ) :=
        hcard_le.trans (Nat.add_le_add hmax₁ hmax₂)
    _ = (R.card + C.card) * max (Fintype.card ι) (Fintype.card κ) := (Nat.add_mul _ _ _).symm
    _ ≤ r * max (Fintype.card ι) (Fintype.card κ) := Nat.mul_le_mul_right _ hrc

/-- Square specialization of `Matrix.finrank_le_mul_max_of_forall_rank_le` over any field `k`:
if every matrix in `W ≤ Matrix ι ι k` has rank at most `r`, then
`Module.finrank k W ≤ r * Fintype.card ι`. -/
theorem finrank_le_mul_card_of_forall_rank_le {ι k : Type*} [Field k] [Fintype ι]
    {W : Submodule k (Matrix ι ι k)} {r : ℕ} (hr : ∀ A ∈ W, A.rank ≤ r) :
    finrank k W ≤ r * Fintype.card ι := by
  simpa only [max_self] using finrank_le_mul_max_of_forall_rank_le hr

end MeshulamTheorem

/-! ### Concrete alternating and characteristic-2 sharpness witnesses -/

section Witnesses

private def altBasisThree {k : Type*} [Ring k] : Fin 3 → Matrix (Fin 3) (Fin 3) k
  | 0 => Matrix.single 0 1 1 - Matrix.single 1 0 1
  | 1 => Matrix.single 0 2 1 - Matrix.single 2 0 1
  | 2 => Matrix.single 1 2 1 - Matrix.single 2 1 1

private def altSubmoduleThree (k : Type*) [Ring k] : Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  Submodule.span k (Set.range (altBasisThree (k := k)))

private lemma altBasisThree_ne_zero {k : Type*} [Ring k] [Nontrivial k] (t : Fin 3) :
    altBasisThree (k := k) t ≠ 0 := by
  fin_cases t
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M 0 1) h
    simp [altBasisThree] at h01
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M 0 2) h
    simp [altBasisThree] at h02
  · intro h
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M 1 2) h
    simp [altBasisThree] at h12

private lemma lexPivot_altBasisThree {k : Type*} [Ring k] [Nontrivial k] :
    ((altBasisThree (k := k) 0).lexPivot (altBasisThree_ne_zero 0) = (0, 1)) ∧
    ((altBasisThree (k := k) 1).lexPivot (altBasisThree_ne_zero 1) = (0, 2)) ∧
    ((altBasisThree (k := k) 2).lexPivot (altBasisThree_ne_zero 2) = (1, 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lexPivot_eq_iff_row_col]
    refine ⟨by simp [altBasisThree], fun i' hi' _ ↦ absurd hi' (Fin.not_lt_zero i'),
      fun j' hj' ↦ ?_⟩
    have hj0 : j' = 0 := by omega
    subst hj0
    simp [altBasisThree]
  · rw [lexPivot_eq_iff_row_col]
    refine ⟨by simp [altBasisThree], fun i' hi' _ ↦ absurd hi' (Fin.not_lt_zero i'),
      fun j' hj' ↦ ?_⟩
    fin_cases j'
    · simp [altBasisThree]
    · simp [altBasisThree]
    · simp at hj'
  · rw [lexPivot_eq_iff_row_col]
    refine ⟨by simp [altBasisThree], fun i' hi' j' ↦ ?_, fun j' hj' ↦ ?_⟩
    · have hi0 : i' = 0 := by omega
      subst hi0
      fin_cases j' <;> simp [altBasisThree]
    · fin_cases j'
      · simp [altBasisThree]
      · simp [altBasisThree]
      · simp at hj'

private lemma det_eq_zero_of_mem_altSubmoduleThree {k : Type*} [CommRing k]
    {A : Matrix (Fin 3) (Fin 3) k} (hA : A ∈ altSubmoduleThree k) :
    A.det = 0 := by
  have hmem : A ∈ Submodule.span k
      ({altBasisThree 0, altBasisThree 1, altBasisThree 2} : Set (Matrix (Fin 3) (Fin 3) k)) := by
    have hset : Set.range (altBasisThree (k := k)) =
        {altBasisThree 0, altBasisThree 1, altBasisThree 2} := by
      ext M
      constructor
      · rintro ⟨t, rfl⟩
        fin_cases t <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rwa [altSubmoduleThree, hset] at hA
  rw [Submodule.mem_span_insert] at hmem
  obtain ⟨a, B₁, hB₁, rfl⟩ := hmem
  rw [Submodule.mem_span_insert] at hB₁
  obtain ⟨b, B₂, hB₂, rfl⟩ := hB₁
  rw [Submodule.mem_span_singleton] at hB₂
  obtain ⟨c, rfl⟩ := hB₂
  rw [Matrix.det_fin_three]
  simp [altBasisThree]
  ring

/-- **Alternating `3 × 3` positive and sharpness witness** over any field `k`: the `3`-dimensional
subspace of alternating `3 × 3` matrices has rank at most `2` on every element, realizes pivot set
`{(0, 1), (0, 2), (1, 2)}` (covered by `2` lines), and admits no line cover of size `≤ 1`. -/
theorem exists_alt_fin_three_lexPivotFinset_sharp (k : Type*) [Field k] :
    ∃ W : Submodule k (Matrix (Fin 3) (Fin 3) k),
      finrank k W = 3 ∧
      (∀ A ∈ W, A.rank ≤ 2) ∧
      lexPivotFinset W = {(0, 1), (0, 2), (1, 2)} ∧
      (∃ R C : Finset (Fin 3),
        R.card + C.card = 2 ∧ ∀ p ∈ lexPivotFinset W, p.1 ∈ R ∨ p.2 ∈ C) ∧
      ∀ R C : Finset (Fin 3),
        (∀ p ∈ lexPivotFinset W, p.1 ∈ R ∨ p.2 ∈ C) → 2 ≤ R.card + C.card := by
  let W := altSubmoduleThree k
  obtain ⟨hp0, hp1, hp2⟩ := lexPivot_altBasisThree (k := k)
  have hmem_piv : ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) ⊆ lexPivotFinset W := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [← hp0]
      exact lexPivot_mem_lexPivotFinset
        (Submodule.subset_span (Set.mem_range_self 0)) (altBasisThree_ne_zero 0)
    · rw [← hp1]
      exact lexPivot_mem_lexPivotFinset
        (Submodule.subset_span (Set.mem_range_self 1)) (altBasisThree_ne_zero 1)
    · rw [← hp2]
      exact lexPivot_mem_lexPivotFinset
        (Submodule.subset_span (Set.mem_range_self 2)) (altBasisThree_ne_zero 2)
  have hli : LinearIndependent k (altBasisThree (k := k)) := by
    refine linearIndependent_of_injective_lexPivot altBasisThree_ne_zero fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all
  have hdim : finrank k W = 3 := by
    change finrank k (Submodule.span k (Set.range (altBasisThree (k := k)))) = 3
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hpiv_eq : lexPivotFinset W = {(0, 1), (0, 2), (1, 2)} := by
    refine (Finset.eq_of_subset_of_card_le hmem_piv ?_).symm
    rw [card_lexPivotFinset_eq_finrank W, hdim]
    decide
  have hrank_le : ∀ A ∈ W, A.rank ≤ 2 := fun A hA ↦ by
    have hdet0 := det_eq_zero_of_mem_altSubmoduleThree hA
    have hle : A.rank ≤ 3 := by simpa using A.rank_le_card_height
    have hne : A.rank ≠ 3 := fun hr3 ↦ by
      have hrn : A.rank + finrank k (LinearMap.ker A.mulVecLin) = 3 := by
        simpa [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] using
          A.mulVecLin.finrank_range_add_finrank_ker
      have hker0 : finrank k (LinearMap.ker A.mulVecLin) = 0 := by omega
      have hinj : Function.Injective A.mulVec := by
        change Function.Injective A.mulVecLin
        rw [← LinearMap.ker_eq_bot]
        exact Submodule.finrank_eq_zero.mp hker0
      have hunit : IsUnit A := mulVec_injective_iff_isUnit.mp hinj
      exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hunit) hdet0
    omega
  refine ⟨W, hdim, hrank_le, hpiv_eq, ⟨{0, 1}, ∅, by decide, ?_⟩, ?_⟩
  · rw [hpiv_eq]
    decide
  · rw [hpiv_eq]
    intro R C hcov
    by_contra hlt
    have h01 := hcov (0, 1) (by simp)
    have h02 := hcov (0, 2) (by simp)
    have h12 := hcov (1, 2) (by simp)
    rcases h01 with h0R | h1C
    · have hRpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨0, h0R⟩
      have hC0 : C.card = 0 := by omega
      have hCemp : C = ∅ := Finset.card_eq_zero.mp hC0
      rw [hCemp] at h12
      have h1R : (1 : Fin 3) ∈ R := h12.resolve_right (Finset.notMem_empty 2)
      have hR2 : 2 ≤ R.card := Finset.one_lt_card.mpr ⟨0, h0R, 1, h1R, by decide⟩
      omega
    · have hCpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨1, h1C⟩
      have hR0 : R.card = 0 := by omega
      have hRemp : R = ∅ := Finset.card_eq_zero.mp hR0
      rw [hRemp] at h02
      have h2C : (2 : Fin 3) ∈ C := h02.resolve_left (Finset.notMem_empty 0)
      have hC2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨1, h1C, 2, h2C, by decide⟩
      omega

/-- Characteristic-`2` instantiation of `exists_alt_fin_three_lexPivotFinset_sharp` over
`ZMod 2`. -/
theorem exists_zmod_two_alt_fin_three_lineCover :
    ∃ W : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)),
      finrank (ZMod 2) W = 3 ∧
      (∀ A ∈ W, A.rank ≤ 2) ∧
      lexPivotFinset W = {(0, 1), (0, 2), (1, 2)} ∧
      ∀ R C : Finset (Fin 3),
        (∀ p ∈ lexPivotFinset W, p.1 ∈ R ∨ p.2 ∈ C) → 2 ≤ R.card + C.card := by
  obtain ⟨W, hdim, hr, hpiv, -, hsharp⟩ := exists_alt_fin_three_lexPivotFinset_sharp (ZMod 2)
  exact ⟨W, hdim, hr, hpiv, hsharp⟩

/-- Finite-field sharpness witness over `ZMod 2` for `Matrix.finrank_le_mul_max_of_forall_rank_le`:
a subspace of `Matrix (Fin 2) (Fin 3) (ZMod 2)` of rank at most `1` attaining dimension
`3 = 1 * max 2 3`. -/
theorem exists_zmod_two_rank_le_one_finrank_eq_three :
    ∃ W : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 3) (ZMod 2)),
      (∀ A ∈ W, A.rank ≤ 1) ∧ finrank (ZMod 2) W = 3 := by
  let emb : (Fin 3 → ZMod 2) →ₗ[ZMod 2] Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ if i = 0 then v j else 0
      map_add' := fun u v ↦ by ext i j; by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c v ↦ by ext i j; by_cases hi : i = 0 <;> simp [hi] }
  have hemb_inj : Function.Injective emb := fun u v huv ↦ by
    ext j
    have hj := congrArg (fun M : Matrix (Fin 2) (Fin 3) (ZMod 2) ↦ M 0 j) huv
    simpa [emb] using hj
  let lineMap : ZMod 2 →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) (Pi.single 0 1)
  refine ⟨LinearMap.range emb, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    have hsub : LinearMap.range (emb v).mulVecLin ≤ LinearMap.range lineMap := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(emb v).mulVecLin x 0, ?_⟩
      ext i
      fin_cases i <;> simp [lineMap, emb, mulVec, dotProduct]
    calc (emb v).rank
        = finrank (ZMod 2) (LinearMap.range (emb v).mulVecLin) :=
          (Matrix.finrank_range_mulVecLin _).symm
      _ ≤ finrank (ZMod 2) (LinearMap.range lineMap) := Submodule.finrank_mono hsub
      _ ≤ finrank (ZMod 2) (ZMod 2) := LinearMap.finrank_range_le lineMap
      _ = 1 := Module.finrank_self (ZMod 2)
  · rw [LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]

end Witnesses

end Matrix
