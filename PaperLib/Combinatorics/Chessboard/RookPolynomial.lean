module

public import PaperLib.Combinatorics.Enumerative.NonNestingRook.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Classical Rook Polynomials, Permanents, and Staircase Fibonacci Polynomials

This module develops the classical rook theory of finite 0-indexed boards `B : Finset (ℕ × ℕ)`,
establishing the matrix-permanent bridge, Stanley's complement inclusion-exclusion formula,
board isomorphisms, and the identification of rook polynomials on staircase-shaped boards with
Fibonacci rook polynomials (OEIS A011973):

1. **Classical rook placements and rook polynomials**: `Combinatorics.rookPlacements`,
   `Combinatorics.rookNumber`, and `Combinatorics.rookPoly R B` over any semiring `R`, with
   coefficient extraction (`Combinatorics.coeff_rookPoly`), coefficient-ring base change
   (`Combinatorics.map_rookPoly`), and empty/singleton evaluations.
2. **Riordan cell-deletion recursion and disjoint board factorization**: the single-cell deletion
   recurrence `Combinatorics.rookPoly_eq_X_mul_filter_add_erase`, row/column disjointness
   `Combinatorics.AreDisjointBoards`, binary product factorization
   `Combinatorics.rookPoly_union_eq_mul_of_areDisjointBoards`, and finite family factorization
   `Combinatorics.rookPoly_biUnion_eq_prod`.
3. **Coordinate symmetries and board isomorphism**: invariance under coordinate-wise injective
   maps (`Combinatorics.rookPoly_image_prodMap`), transposition
   (`Combinatorics.rookPoly_transposeBoard`), coordinate shifts
   (`Combinatorics.rookPoly_shiftBoard`), and the equivalence relation `Combinatorics.IsBoardIso`.
4. **Permanent bridge and Stanley's complement formula**: the `n × n` grid
   `Combinatorics.squareGrid`, the `(0, 1)`-indicator matrix `Combinatorics.boardMatrix`, the
   permanent identity `Combinatorics.rookNumber_eq_permanent_boardMatrix` (and
   `Combinatorics.coeff_rookPoly_eq_permanent_boardMatrix`), and Stanley's inclusion-exclusion
   identity `Combinatorics.rookNumber_eq_sum_neg_one_pow_mul_coeff_compl`.
5. **Fibonacci rook polynomials and staircase boards**: `Polynomial.fibonacciRookPoly`, evaluation
   at `1` to shifted Fibonacci numbers `Nat.fib (n + 2)`, explicit binomial coefficients, the four
   staircase families `Combinatorics.staircaseO`, `Combinatorics.staircaseOT`,
   `Combinatorics.staircaseE`, `Combinatorics.staircaseET`, the predicate
   `Combinatorics.IsStaircaseBoard`, the identification
   `Combinatorics.rookPoly_staircase_eq_fibonacciRookPoly`, and concrete small-board witnesses.

## Main declarations

- `Combinatorics.rookPlacements`, `Combinatorics.rookNumber`, `Combinatorics.rookPoly`,
  `Combinatorics.rookPoly_eq_sum_rookNumber`, `Combinatorics.coeff_rookPoly`,
  `Combinatorics.map_rookPoly`, `Combinatorics.rookPoly_empty`, `Combinatorics.rookPoly_singleton`.
- `Combinatorics.rookPoly_eq_X_mul_filter_add_erase`, `Combinatorics.AreDisjointBoards`,
  `Combinatorics.rookPoly_union_eq_mul_of_areDisjointBoards`,
  `Combinatorics.rookPoly_biUnion_eq_prod`.
- `Combinatorics.rookPoly_image_prodMap`, `Combinatorics.rookPoly_transposeBoard`,
  `Combinatorics.rookPoly_shiftBoard`, `Combinatorics.IsBoardIso`.
- `Combinatorics.squareGrid`, `Combinatorics.boardMatrix`,
  `Combinatorics.rookNumber_eq_permanent_boardMatrix`,
  `Combinatorics.coeff_rookPoly_eq_permanent_boardMatrix`,
  `Combinatorics.rookNumber_eq_sum_neg_one_pow_mul_coeff_compl`.
- `Polynomial.fibonacciRookPoly`, `Polynomial.coeff_fibonacciRookPoly`,
  `Polynomial.eval_one_fibonacciRookPoly`, `Combinatorics.staircaseO`,
  `Combinatorics.staircaseOT`, `Combinatorics.staircaseE`, `Combinatorics.staircaseET`,
  `Combinatorics.IsStaircaseBoard`, `Combinatorics.rookPoly_staircase_eq_fibonacciRookPoly`.

## References

* Peter Kagey, *Ranking and Unranking Restricted Permutations*, arXiv:2210.17021 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

/-! ### Section 1: Classical rook placements and rook polynomials -/

namespace Combinatorics

open PaperLib.Combinatorics

/-- The finite set of all non-attacking rook placements on a finite board `B : Finset (ℕ × ℕ)`. -/
def rookPlacements (B : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  B.powerset.filter (IsNonAttackingRookPlacement B)

/-- Definitional unfolding of `Combinatorics.rookPlacements`. -/
theorem rookPlacements_def (B : Finset (ℕ × ℕ)) :
    rookPlacements B = B.powerset.filter (IsNonAttackingRookPlacement B) :=
  rfl

@[simp, grind =]
theorem mem_rookPlacements {B ρ : Finset (ℕ × ℕ)} :
    ρ ∈ rookPlacements B ↔ IsNonAttackingRookPlacement B ρ := by
  rw [rookPlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isNonAttackingRookPlacement_iff.mp h).1, h⟩⟩

/-- The `k`-th **rook number** of `B`: the count of `k`-rook non-attacking placements on `B`. -/
def rookNumber (B : Finset (ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((rookPlacements B).filter fun ρ ↦ ρ.card = k).card

/-- Definitional unfolding of `Combinatorics.rookNumber`. -/
theorem rookNumber_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    rookNumber B k = ((rookPlacements B).filter fun ρ ↦ ρ.card = k).card :=
  rfl

@[simp]
theorem rookNumber_zero (B : Finset (ℕ × ℕ)) : rookNumber B 0 = 1 := by
  rw [rookNumber_def]
  have h : (rookPlacements B).filter (fun ρ ↦ ρ.card = 0) = {∅} := by
    ext ρ
    simp only [Finset.mem_filter, mem_rookPlacements, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isNonAttackingRookPlacement_empty B, h⟩⟩
  rw [h, Finset.card_singleton]

/-- There are no non-attacking placements of more than `B.card` rooks on `B`. -/
theorem rookNumber_eq_zero_of_card_lt {B : Finset (ℕ × ℕ)} {k : ℕ} (hk : B.card < k) :
    rookNumber B k = 0 := by
  rw [rookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ρ hρ hcard
  have hle := Finset.card_le_card (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hρ)).1
  omega

/-- The rook numbers of the empty board are `1` at `k = 0` and `0` otherwise. -/
@[simp]
theorem rookNumber_empty (k : ℕ) : rookNumber ∅ k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact rookNumber_zero ∅
  · exact rookNumber_eq_zero_of_card_lt (by simp; omega)

/-- The **rook polynomial** $p_B(X) = \sum_{\rho \in \mathrm{NA}(B)} X^{|\rho|}$ over a semiring
`R`. -/
noncomputable def rookPoly (R : Type*) [Semiring R] (B : Finset (ℕ × ℕ)) : R[X] :=
  ∑ ρ ∈ rookPlacements B, Polynomial.X ^ ρ.card

/-- Definitional unfolding of `Combinatorics.rookPoly`. -/
theorem rookPoly_def (R : Type*) [Semiring R] (B : Finset (ℕ × ℕ)) :
    rookPoly R B = ∑ ρ ∈ rookPlacements B, Polynomial.X ^ ρ.card :=
  rfl

/-- Expansion of `rookPoly R B` in the monomial basis by rook cardinality. -/
theorem rookPoly_eq_sum_rookNumber (R : Type*) [Semiring R] (B : Finset (ℕ × ℕ)) :
    rookPoly R B =
      ∑ k ∈ Finset.range (B.card + 1), (rookNumber B k : R[X]) * Polynomial.X ^ k := by
  rw [rookPoly_def]
  have hmaps : ∀ ρ ∈ rookPlacements B, ρ.card ∈ Finset.range (B.card + 1) := fun ρ hρ ↦
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (Finset.card_le_card (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hρ)).1))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ ρ ∈ (rookPlacements B).filter (fun ρ ↦ ρ.card = k), (Polynomial.X : R[X]) ^ ρ.card
      = ∑ _ρ ∈ (rookPlacements B).filter (fun ρ ↦ ρ.card = k), (Polynomial.X : R[X]) ^ k :=
        Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]
    _ = (rookNumber B k : R[X]) * Polynomial.X ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, rookNumber_def]

/-- The coefficient of `X ^ k` in `rookPoly R B` is `rookNumber B k` cast to `R`. -/
@[simp]
theorem coeff_rookPoly (R : Type*) [Semiring R] (B : Finset (ℕ × ℕ)) (k : ℕ) :
    (rookPoly R B).coeff k = (rookNumber B k : R) := by
  rw [rookPoly_def]
  change Polynomial.lcoeff R k (∑ ρ ∈ rookPlacements B, Polynomial.X ^ ρ.card) = _
  rw [map_sum]
  have hsum :
      ∑ ρ ∈ rookPlacements B, Polynomial.lcoeff R k (Polynomial.X ^ ρ.card) =
        ∑ ρ ∈ rookPlacements B, if ρ.card = k then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    change (Polynomial.X ^ ρ.card : R[X]).coeff k = _
    rw [Polynomial.coeff_X_pow]
    by_cases h : k = ρ.card
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hsum, Finset.sum_boole, rookNumber_def]

/-- Mapping coefficients along a semiring homomorphism preserves rook polynomials. -/
@[simp]
theorem map_rookPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (B : Finset (ℕ × ℕ)) :
    (rookPoly R B).map f = rookPoly S B := by
  simp [rookPoly_def, Polynomial.map_sum]

/-- The rook polynomial of the empty board is `1`. -/
@[simp]
theorem rookPoly_empty (R : Type*) [Semiring R] : rookPoly R ∅ = 1 := by
  rw [rookPoly_def]
  have h : rookPlacements ∅ = {∅} := by
    ext ρ
    simp only [mem_rookPlacements, isNonAttackingRookPlacement_iff, Finset.mem_singleton]
    exact ⟨fun hρ ↦ Finset.subset_empty.mp hρ.1, fun hρ ↦ hρ ▸ isNonAttackingRookPlacement_empty ∅⟩
  rw [h, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- The rook polynomial of a singleton board `{c}` is `1 + X`. -/
@[simp]
theorem rookPoly_singleton (R : Type*) [Semiring R] (c : ℕ × ℕ) :
    rookPoly R {c} = 1 + Polynomial.X := by
  rw [rookPoly_def]
  have h : rookPlacements {c} = {∅, {c}} := by
    ext ρ
    simp only [mem_rookPlacements, isNonAttackingRookPlacement_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hρ ↦ Finset.subset_singleton_iff.mp hρ.1, ?_⟩
    rintro (rfl | rfl)
    · exact isNonAttackingRookPlacement_empty _
    · simp
  rw [h, Finset.sum_pair (by simp), Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]

/-- The constant term of `rookPoly R B` is `1`. -/
theorem coeff_rookPoly_zero (R : Type*) [Semiring R] (B : Finset (ℕ × ℕ)) :
    (rookPoly R B).coeff 0 = 1 := by
  rw [coeff_rookPoly, rookNumber_zero, Nat.cast_one]

/-- Over a nontrivial semiring, every rook polynomial is nonzero (its constant term is `1`). -/
theorem rookPoly_ne_zero (R : Type*) [Semiring R] [Nontrivial R] (B : Finset (ℕ × ℕ)) :
    rookPoly R B ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) h
  rw [coeff_rookPoly_zero, Polynomial.coeff_zero] at h0
  exact one_ne_zero h0

/-- A cardinality-preserving equivalence between classical rook placements yields identical rook
polynomials. -/
theorem rookPoly_eq_of_equiv (R : Type*) [Semiring R] {B₁ B₂ : Finset (ℕ × ℕ)}
    (e : {ρ // ρ ∈ rookPlacements B₁} ≃ {ρ // ρ ∈ rookPlacements B₂})
    (hcard : ∀ x, (e x).val.card = x.val.card) :
    rookPoly R B₁ = rookPoly R B₂ := by
  rw [rookPoly_def, rookPoly_def, ← Finset.sum_coe_sort (rookPlacements B₁),
    ← Finset.sum_coe_sort (rookPlacements B₂)]
  exact Fintype.sum_equiv e (fun x ↦ Polynomial.X ^ x.val.card) (fun x ↦ Polynomial.X ^ x.val.card)
    fun x ↦ by rw [hcard x]

/-- A cardinality-preserving equivalence between classical rook placements yields equal rook
numbers. -/
theorem rookNumber_eq_of_equiv {B₁ B₂ : Finset (ℕ × ℕ)}
    (e : {ρ // ρ ∈ rookPlacements B₁} ≃ {ρ // ρ ∈ rookPlacements B₂})
    (hcard : ∀ x, (e x).val.card = x.val.card) (k : ℕ) :
    rookNumber B₁ k = rookNumber B₂ k := by
  have h := congrArg (fun p : ℕ[X] ↦ p.coeff k) (rookPoly_eq_of_equiv ℕ e hcard)
  rw [coeff_rookPoly, coeff_rookPoly] at h
  exact_mod_cast h

/-! ### Section 2: Riordan cell-deletion recursion and disjoint board factorization -/

private theorem sum_filter_mem_rookPlacements (R : Type*) [Semiring R]
    {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ B) :
    ∑ ρ ∈ (rookPlacements B).filter (fun ρ ↦ c ∈ ρ), (Polynomial.X : R[X]) ^ ρ.card =
      Polynomial.X * rookPoly R (B.filter fun d ↦ d.1 ≠ c.1 ∧ d.2 ≠ c.2) := by
  rw [rookPoly_def, Finset.mul_sum]
  refine Finset.sum_nbij' (fun ρ ↦ ρ.erase c) (fun τ ↦ insert c τ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff] at hρ
    rw [mem_rookPlacements, isNonAttackingRookPlacement_iff]
    refine ⟨fun d hd ↦ ?_, fun d₁ hd₁ d₂ hd₂ hne ↦
      hρ.1.2 d₁ (Finset.mem_of_mem_erase hd₁) d₂ (Finset.mem_of_mem_erase hd₂) hne⟩
    obtain ⟨hne, hdρ⟩ := Finset.mem_erase.mp hd
    exact Finset.mem_filter.mpr ⟨hρ.1.1 hdρ, hρ.1.2 d hdρ c hρ.2 hne⟩
  · intro τ hτ
    rw [mem_rookPlacements, isNonAttackingRookPlacement_iff] at hτ
    rw [Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff]
    refine ⟨⟨Finset.insert_subset hc (hτ.1.trans (Finset.filter_subset _ _)),
      fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩, Finset.mem_insert_self c τ⟩
    rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hc₂ with rfl | h2
    · exact (hne rfl).elim
    · have hf := (Finset.mem_filter.mp (hτ.1 h2)).2
      exact ⟨hf.1.symm, hf.2.symm⟩
    · exact (Finset.mem_filter.mp (hτ.1 h1)).2
    · exact hτ.2 c₁ h1 c₂ h2 hne
  · intro ρ hρ; exact Finset.insert_erase (Finset.mem_filter.mp hρ).2
  · intro τ hτ
    have hcnot : c ∉ τ := fun hcτ ↦
      (Finset.mem_filter.mp ((isNonAttackingRookPlacement_iff.mp
        (mem_rookPlacements.mp hτ)).1 hcτ)).2.1 rfl
    exact Finset.erase_insert hcnot
  · intro ρ hρ; rw [← Finset.card_erase_add_one (Finset.mem_filter.mp hρ).2, pow_succ']

/-- **Riordan cell-deletion recursion**: for any cell `c ∈ B`, placements on `B` split into those
including `c` (leaving cells outside `c`'s row and column) and those avoiding `c` (`B.erase c`). -/
theorem rookPoly_eq_X_mul_filter_add_erase (R : Type*) [Semiring R]
    {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ B) :
    rookPoly R B =
      Polynomial.X * rookPoly R (B.filter fun d ↦ d.1 ≠ c.1 ∧ d.2 ≠ c.2) +
        rookPoly R (B.erase c) := by
  rw [rookPoly_def, ← Finset.sum_filter_add_sum_filter_not _ (fun ρ ↦ c ∈ ρ),
    sum_filter_mem_rookPlacements R hc]
  congr 1; rw [rookPoly_def]; congr 1; ext ρ
  simp only [Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff,
    Finset.subset_erase]
  exact ⟨fun ⟨⟨hsub, hna⟩, hnot⟩ ↦ ⟨⟨hsub, hnot⟩, hna⟩,
    fun ⟨⟨hsub, hnot⟩, hna⟩ ↦ ⟨⟨hsub, hna⟩, hnot⟩⟩

/-- Two boards `B₁, B₂ : Finset (ℕ × ℕ)` are **rook-disjoint** if no cell of `B₁` shares a row or
column with any cell of `B₂`. -/
def AreDisjointBoards (B₁ B₂ : Finset (ℕ × ℕ)) : Prop :=
  ∀ c₁ ∈ B₁, ∀ c₂ ∈ B₂, c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2

/-- Definitional unfolding of `Combinatorics.AreDisjointBoards`. -/
theorem areDisjointBoards_def (B₁ B₂ : Finset (ℕ × ℕ)) :
    AreDisjointBoards B₁ B₂ ↔ ∀ c₁ ∈ B₁, ∀ c₂ ∈ B₂, c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 :=
  Iff.rfl

@[simp, grind =]
theorem areDisjointBoards_iff {B₁ B₂ : Finset (ℕ × ℕ)} :
    AreDisjointBoards B₁ B₂ ↔ ∀ c₁ ∈ B₁, ∀ c₂ ∈ B₂, c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 :=
  Iff.rfl

/-- Decidability of `Combinatorics.AreDisjointBoards`. -/
instance instDecidableAreDisjointBoards (B₁ B₂ : Finset (ℕ × ℕ)) :
    Decidable (AreDisjointBoards B₁ B₂) :=
  inferInstanceAs (Decidable (∀ c₁ ∈ B₁, ∀ c₂ ∈ B₂, c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2))

/-- Symmetry of `Combinatorics.AreDisjointBoards`. -/
theorem AreDisjointBoards.symm {B₁ B₂ : Finset (ℕ × ℕ)} (h : AreDisjointBoards B₁ B₂) :
    AreDisjointBoards B₂ B₁ :=
  fun c₂ hc₂ c₁ hc₁ ↦ ⟨(h c₁ hc₁ c₂ hc₂).1.symm, (h c₁ hc₁ c₂ hc₂).2.symm⟩

/-- Rook-disjoint boards are disjoint as finsets. -/
theorem AreDisjointBoards.disjoint {B₁ B₂ : Finset (ℕ × ℕ)} (h : AreDisjointBoards B₁ B₂) :
    Disjoint B₁ B₂ :=
  Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ (h c hc₁ c hc₂).1 rfl

/-- Every board is rook-disjoint from the empty board on the left. -/
theorem areDisjointBoards_empty_left (B : Finset (ℕ × ℕ)) : AreDisjointBoards ∅ B := by simp

/-- Every board is rook-disjoint from the empty board on the right. -/
theorem areDisjointBoards_empty_right (B : Finset (ℕ × ℕ)) : AreDisjointBoards B ∅ := by simp

/-- Disjointness against a finite union `s.biUnion bs` holds iff it holds against each member. -/
theorem areDisjointBoards_biUnion_right {ι : Type*} (B : Finset (ℕ × ℕ)) (s : Finset ι)
    (bs : ι → Finset (ℕ × ℕ)) :
    AreDisjointBoards B (s.biUnion bs) ↔ ∀ i ∈ s, AreDisjointBoards B (bs i) := by
  simp only [areDisjointBoards_iff, Finset.mem_biUnion]
  exact ⟨fun h i hi c₁ hc₁ c₂ hc₂ ↦ h c₁ hc₁ c₂ ⟨i, hi, hc₂⟩,
    fun h c₁ hc₁ c₂ ⟨i, hi, hc₂⟩ ↦ h i hi c₁ hc₁ c₂ hc₂⟩

/-- Bijection factoring classical rook placements on two disjoint boards `B₁ ∪ B₂` into
independent pairs of placements on `B₁` and `B₂`. -/
def rookPlacementsUnionEquivProd {B₁ B₂ : Finset (ℕ × ℕ)} (h : AreDisjointBoards B₁ B₂) :
    {ρ // ρ ∈ rookPlacements (B₁ ∪ B₂)} ≃
      {ρ₁ // ρ₁ ∈ rookPlacements B₁} × {ρ₂ // ρ₂ ∈ rookPlacements B₂} where
  toFun ρ :=
    (⟨ρ.val ∩ B₁, by
        have hρ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)
        exact mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
          ⟨Finset.inter_subset_right, fun c₁ hc₁ c₂ hc₂ hne ↦
            hρ.2 c₁ (Finset.mem_of_mem_inter_left hc₁)
              c₂ (Finset.mem_of_mem_inter_left hc₂) hne⟩)⟩,
      ⟨ρ.val ∩ B₂, by
        have hρ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)
        exact mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
          ⟨Finset.inter_subset_right, fun c₁ hc₁ c₂ hc₂ hne ↦
            hρ.2 c₁ (Finset.mem_of_mem_inter_left hc₁)
              c₂ (Finset.mem_of_mem_inter_left hc₂) hne⟩)⟩)
  invFun p :=
    ⟨p.1.val ∪ p.2.val, by
      have h₁ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp p.1.property)
      have h₂ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp p.2.property)
      refine mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
        ⟨Finset.union_subset_union h₁.1 h₂.1, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩)
      rcases Finset.mem_union.mp hc₁ with h1 | h1 <;> rcases Finset.mem_union.mp hc₂ with h2 | h2
      · exact h₁.2 c₁ h1 c₂ h2 hne
      · exact h c₁ (h₁.1 h1) c₂ (h₂.1 h2)
      · exact h.symm c₁ (h₂.1 h1) c₂ (h₁.1 h2)
      · exact h₂.2 c₁ h1 c₂ h2 hne⟩
  left_inv ρ := Subtype.ext <| by
    dsimp only; rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr
      (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)).1
  right_inv p := by
    have hdisj : Disjoint B₁ B₂ := h.disjoint
    have h₁ := (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp p.1.property)).1
    have h₂ := (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp p.2.property)).1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only; rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h₂), Finset.union_empty]
    · dsimp only; rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₂,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h₁), Finset.empty_union]

@[simp]
theorem rookPlacementsUnionEquivProd_apply {B₁ B₂ : Finset (ℕ × ℕ)}
    (h : AreDisjointBoards B₁ B₂) (ρ : {ρ // ρ ∈ rookPlacements (B₁ ∪ B₂)}) :
    ((rookPlacementsUnionEquivProd h ρ).1.val, (rookPlacementsUnionEquivProd h ρ).2.val) =
      (ρ.val ∩ B₁, ρ.val ∩ B₂) :=
  rfl

@[simp]
theorem rookPlacementsUnionEquivProd_symm_apply {B₁ B₂ : Finset (ℕ × ℕ)}
    (h : AreDisjointBoards B₁ B₂)
    (p : {ρ₁ // ρ₁ ∈ rookPlacements B₁} × {ρ₂ // ρ₂ ∈ rookPlacements B₂}) :
    ((rookPlacementsUnionEquivProd h).symm p).val = p.1.val ∪ p.2.val :=
  rfl

/-- **Disjoint board factorization**: if no cell of `B₁` shares a row or column with any cell of
`B₂`, then `rookPoly R (B₁ ∪ B₂) = rookPoly R B₁ * rookPoly R B₂`. -/
theorem rookPoly_union_eq_mul_of_areDisjointBoards (R : Type*) [Semiring R]
    {B₁ B₂ : Finset (ℕ × ℕ)} (h : AreDisjointBoards B₁ B₂) :
    rookPoly R (B₁ ∪ B₂) = rookPoly R B₁ * rookPoly R B₂ := by
  have hdisj : Disjoint B₁ B₂ := h.disjoint
  rw [rookPoly_def, rookPoly_def, rookPoly_def,
    ← Finset.sum_coe_sort (rookPlacements (B₁ ∪ B₂)),
    ← Finset.sum_coe_sort (rookPlacements B₁),
    ← Finset.sum_coe_sort (rookPlacements B₂),
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (rookPlacementsUnionEquivProd h) _ _ fun ρ ↦ ?_
  have hsub := (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)).1
  have hcard : ρ.val.card = (ρ.val ∩ B₁).card + (ρ.val ∩ B₂).card := by
    rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  simp only [rookPlacementsUnionEquivProd, Equiv.coe_fn_mk, hcard, pow_add]

/-- **Multi-block disjoint board factorization**: for any finite pairwise rook-disjoint family of
boards indexed by `s : Finset ι`, `rookPoly R (s.biUnion bs) = ∏ i ∈ s, rookPoly R (bs i)`. -/
theorem rookPoly_biUnion_eq_prod (R : Type*) [CommSemiring R] {ι : Type*}
    (s : Finset ι) (bs : ι → Finset (ℕ × ℕ))
    (h : (s : Set ι).Pairwise fun i j ↦ AreDisjointBoards (bs i) (bs j)) :
    rookPoly R (s.biUnion bs) = ∏ i ∈ s, rookPoly R (bs i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.coe_cons, Set.pairwise_insert] at h
    have hdisj : AreDisjointBoards (bs a) (t.biUnion bs) :=
      (areDisjointBoards_biUnion_right (bs a) t bs).mpr fun j hj ↦
        (h.2 j hj fun heq ↦ ha (heq ▸ hj)).1
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.prod_insert ha,
      rookPoly_union_eq_mul_of_areDisjointBoards R hdisj, ih h.1]

/-! ### Section 3: Coordinate symmetries and board isomorphism -/

private theorem injOn_prodMap_of_injOn {B : Finset (ℕ × ℕ)} {f g : ℕ → ℕ}
    (hf : Set.InjOn f (B.image Prod.fst)) (hg : Set.InjOn g (B.image Prod.snd)) :
    Set.InjOn (Prod.map f g) B := by
  intro p hp q hq hpq
  obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
  exact Prod.ext
    (hf (Finset.mem_image_of_mem Prod.fst hp) (Finset.mem_image_of_mem Prod.fst hq) h1)
    (hg (Finset.mem_image_of_mem Prod.snd hp) (Finset.mem_image_of_mem Prod.snd hq) h2)

/-- Bijection between classical rook placements on `B` and on `B.image (Prod.map f g)` when `f`
and `g` are injective on the row and column coordinates of `B`, respectively. -/
def rookPlacementsProdMapEquiv {B : Finset (ℕ × ℕ)} {f g : ℕ → ℕ}
    (hf : Set.InjOn f (B.image Prod.fst)) (hg : Set.InjOn g (B.image Prod.snd)) :
    {ρ // ρ ∈ rookPlacements B} ≃ {ρ // ρ ∈ rookPlacements (B.image (Prod.map f g))} where
  toFun ρ :=
    ⟨ρ.val.image (Prod.map f g), by
      have hρ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)
      refine mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
        ⟨Finset.image_subset_image hρ.1, fun d₁ hd₁ d₂ hd₂ hne ↦ ?_⟩)
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hd₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hd₂
      have hrc := hρ.2 c₁ hc₁ c₂ hc₂ fun h ↦ hne (congrArg (Prod.map f g) h)
      refine ⟨fun h1 ↦ hrc.1 (hf (Finset.mem_image_of_mem Prod.fst (hρ.1 hc₁))
          (Finset.mem_image_of_mem Prod.fst (hρ.1 hc₂)) h1),
        fun h2 ↦ hrc.2 (hg (Finset.mem_image_of_mem Prod.snd (hρ.1 hc₁))
          (Finset.mem_image_of_mem Prod.snd (hρ.1 hc₂)) h2)⟩⟩
  invFun τ :=
    ⟨B.filter fun c ↦ Prod.map f g c ∈ τ.val, by
      have hτ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp τ.property)
      refine mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
        ⟨Finset.filter_subset _ _, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩)
      have hf1 := Finset.mem_filter.mp hc₁
      have hf2 := Finset.mem_filter.mp hc₂
      have hne' : Prod.map f g c₁ ≠ Prod.map f g c₂ :=
        fun h ↦ hne (injOn_prodMap_of_injOn hf hg hf1.1 hf2.1 h)
      have hrc := hτ.2 _ hf1.2 _ hf2.2 hne'
      exact ⟨fun h1 ↦ hrc.1 (congrArg f h1), fun h2 ↦ hrc.2 (congrArg g h2)⟩⟩
  left_inv ρ := Subtype.ext <| by
    have hsub := (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)).1
    ext c; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨hcB, d, hdρ, hd⟩ ↦ (injOn_prodMap_of_injOn hf hg (hsub hdρ) hcB hd) ▸ hdρ,
      fun hcρ ↦ ⟨hsub hcρ, c, hcρ, rfl⟩⟩
  right_inv τ := Subtype.ext <| by
    have hsub := (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp τ.property)).1
    ext d; simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨c, ⟨_, hfc⟩, hc⟩ ↦ hc ▸ hfc, fun hdτ ↦ by
      obtain ⟨c, hcB, hc⟩ := Finset.mem_image.mp (hsub hdτ)
      exact ⟨c, ⟨hcB, hc ▸ hdτ⟩, hc⟩⟩

@[simp]
theorem rookPlacementsProdMapEquiv_apply {B : Finset (ℕ × ℕ)} {f g : ℕ → ℕ}
    (hf : Set.InjOn f (B.image Prod.fst)) (hg : Set.InjOn g (B.image Prod.snd))
    (ρ : {ρ // ρ ∈ rookPlacements B}) :
    (rookPlacementsProdMapEquiv hf hg ρ).val = ρ.val.image (Prod.map f g) :=
  rfl

/-- Applying arbitrary row-injective and column-injective maps `f, g : ℕ → ℕ` preserves the rook
polynomial of `B`. -/
theorem rookPoly_image_prodMap (R : Type*) [Semiring R] {B : Finset (ℕ × ℕ)} {f g : ℕ → ℕ}
    (hf : Set.InjOn f (B.image Prod.fst)) (hg : Set.InjOn g (B.image Prod.snd)) :
    rookPoly R (B.image (Prod.map f g)) = rookPoly R B := by
  symm
  refine rookPoly_eq_of_equiv R (rookPlacementsProdMapEquiv hf hg) fun ρ ↦ ?_
  have hsub := (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)).1
  exact Finset.card_image_of_injOn ((injOn_prodMap_of_injOn hf hg).mono hsub)

/-- Bijection between classical rook placements on `B` and on `transposeBoard B`. -/
def rookPlacementsTransposeEquiv (B : Finset (ℕ × ℕ)) :
    {ρ // ρ ∈ rookPlacements B} ≃ {ρ // ρ ∈ rookPlacements (transposeBoard B)} where
  toFun ρ :=
    ⟨transposeBoard ρ.val, by
      have hρ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp ρ.property)
      refine mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
        ⟨fun c hc ↦ mem_transposeBoard.mpr (hρ.1 (mem_transposeBoard.mp hc)),
          fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩)
      have hrc := hρ.2 c₁.swap (mem_transposeBoard.mp hc₁) c₂.swap (mem_transposeBoard.mp hc₂)
        (fun h ↦ hne (Prod.swap_injective h))
      exact ⟨hrc.2, hrc.1⟩⟩
  invFun τ :=
    ⟨transposeBoard τ.val, by
      have hτ := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp τ.property)
      refine mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
        ⟨fun c hc ↦ by simpa using hτ.1 (mem_transposeBoard.mp hc),
          fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩)
      have hrc := hτ.2 c₁.swap (mem_transposeBoard.mp hc₁) c₂.swap (mem_transposeBoard.mp hc₂)
        (fun h ↦ hne (Prod.swap_injective h))
      exact ⟨hrc.2, hrc.1⟩⟩
  left_inv ρ := Subtype.ext (transposeBoard_transposeBoard ρ.val)
  right_inv τ := Subtype.ext (transposeBoard_transposeBoard τ.val)

@[simp]
theorem rookPlacementsTransposeEquiv_apply (B : Finset (ℕ × ℕ)) (ρ : {ρ // ρ ∈ rookPlacements B}) :
    (rookPlacementsTransposeEquiv B ρ).val = transposeBoard ρ.val :=
  rfl

@[simp]
theorem rookPlacementsTransposeEquiv_symm_apply (B : Finset (ℕ × ℕ))
    (τ : {τ // τ ∈ rookPlacements (transposeBoard B)}) :
    ((rookPlacementsTransposeEquiv B).symm τ).val = transposeBoard τ.val :=
  rfl

/-- Transposing a board preserves its rook polynomial. -/
@[simp]
theorem rookPoly_transposeBoard (R : Type*) [Semiring R] (B : Finset (ℕ × ℕ)) :
    rookPoly R (transposeBoard B) = rookPoly R B :=
  (rookPoly_eq_of_equiv R (rookPlacementsTransposeEquiv B) fun ρ ↦ card_transposeBoard ρ.val).symm

/-- Shifting a board by `(dr, dc)` preserves its rook polynomial. -/
@[simp]
theorem rookPoly_shiftBoard (R : Type*) [Semiring R] (dr dc : ℕ) (B : Finset (ℕ × ℕ)) :
    rookPoly R (shiftBoard dr dc B) = rookPoly R B := by
  have h : shiftBoard dr dc B = B.image (Prod.map (· + dr) (· + dc)) := by
    ext ⟨r, c⟩
    simp only [mem_shiftBoard_iff, Finset.mem_image, Prod.map_apply, Prod.mk.injEq, Prod.exists]
    exact ⟨fun ⟨hr, hc, hmem⟩ ↦ ⟨r - dr, c - dc, hmem, by omega, by omega⟩,
      fun ⟨a, b, hmem, ha, hb⟩ ↦ ⟨by omega, by omega, by simpa [← ha, ← hb] using hmem⟩⟩
  rw [h]
  exact rookPoly_image_prodMap R
    (fun a₁ _ a₂ _ h1 ↦ Nat.add_right_cancel h1)
    (fun b₁ _ b₂ _ h2 ↦ Nat.add_right_cancel h2)

/-- Two finite boards `B₁, B₂ : Finset (ℕ × ℕ)` are **isomorphic** if `B₂` arises from `B₁` by
applying maps `f, g : ℕ → ℕ` that are injective on the row and column coordinates of `B₁`,
respectively. -/
def IsBoardIso (B₁ B₂ : Finset (ℕ × ℕ)) : Prop :=
  ∃ f g : ℕ → ℕ, Set.InjOn f (B₁.image Prod.fst) ∧ Set.InjOn g (B₁.image Prod.snd) ∧
    B₂ = B₁.image fun p ↦ (f p.1, g p.2)

/-- Definitional unfolding of `Combinatorics.IsBoardIso`. -/
theorem isBoardIso_def (B₁ B₂ : Finset (ℕ × ℕ)) :
    IsBoardIso B₁ B₂ ↔
      ∃ f g : ℕ → ℕ, Set.InjOn f (B₁.image Prod.fst) ∧ Set.InjOn g (B₁.image Prod.snd) ∧
        B₂ = B₁.image fun p ↦ (f p.1, g p.2) :=
  Iff.rfl

/-- Reflexivity of `Combinatorics.IsBoardIso`. -/
theorem IsBoardIso.refl (B : Finset (ℕ × ℕ)) : IsBoardIso B B :=
  ⟨id, id, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h, by simp⟩

/-- Symmetry of `Combinatorics.IsBoardIso`. -/
theorem IsBoardIso.symm {B₁ B₂ : Finset (ℕ × ℕ)} (h : IsBoardIso B₁ B₂) : IsBoardIso B₂ B₁ := by
  classical
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  refine ⟨Function.invFunOn f (B₁.image Prod.fst), Function.invFunOn g (B₁.image Prod.snd),
    ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ f '' (B₁.image Prod.fst : Set ℕ) := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p.1, Finset.mem_image_of_mem Prod.fst hp, rfl⟩
    have hy' : y ∈ f '' (B₁.image Prod.fst : Set ℕ) := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p.1, Finset.mem_image_of_mem Prod.fst hp, rfl⟩
    rw [← Function.invFunOn_eq hx', ← Function.invFunOn_eq hy', hxy]
  · intro x hx y hy hxy
    have hx' : x ∈ g '' (B₁.image Prod.snd : Set ℕ) := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p.2, Finset.mem_image_of_mem Prod.snd hp, rfl⟩
    have hy' : y ∈ g '' (B₁.image Prod.snd : Set ℕ) := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p.2, Finset.mem_image_of_mem Prod.snd hp, rfl⟩
    rw [← Function.invFunOn_eq hx', ← Function.invFunOn_eq hy', hxy]
  · ext ⟨a, b⟩
    simp only [Finset.mem_image]
    constructor
    · intro hab
      refine ⟨(f a, g b), ⟨(a, b), hab, rfl⟩, ?_⟩
      exact Prod.ext (hf.leftInvOn_invFunOn (Finset.mem_image_of_mem Prod.fst hab))
        (hg.leftInvOn_invFunOn (Finset.mem_image_of_mem Prod.snd hab))
    · rintro ⟨q, hq, hqd⟩
      obtain ⟨p, hp, rfl⟩ := hq
      have h1 : Function.invFunOn f (B₁.image Prod.fst) (f p.1) = a := (Prod.mk.inj hqd).1
      have h2 : Function.invFunOn g (B₁.image Prod.snd) (g p.2) = b := (Prod.mk.inj hqd).2
      rw [hf.leftInvOn_invFunOn (Finset.mem_image_of_mem Prod.fst hp)] at h1
      rw [hg.leftInvOn_invFunOn (Finset.mem_image_of_mem Prod.snd hp)] at h2
      exact h1 ▸ h2 ▸ hp

/-- Transitivity of `Combinatorics.IsBoardIso`. -/
theorem IsBoardIso.trans {B₁ B₂ B₃ : Finset (ℕ × ℕ)} (h₁₂ : IsBoardIso B₁ B₂)
    (h₂₃ : IsBoardIso B₂ B₃) : IsBoardIso B₁ B₃ := by
  obtain ⟨f₁, g₁, hf₁, hg₁, rfl⟩ := h₁₂
  obtain ⟨f₂, g₂, hf₂, hg₂, rfl⟩ := h₂₃
  refine ⟨f₂ ∘ f₁, g₂ ∘ g₁, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp hy
    exact hf₁ hx hy (hf₂ (Finset.mem_image.mpr ⟨(f₁ p.1, g₁ p.2),
      Finset.mem_image_of_mem _ hp, hpx ▸ rfl⟩)
      (Finset.mem_image.mpr ⟨(f₁ q.1, g₁ q.2), Finset.mem_image_of_mem _ hq, hqy ▸ rfl⟩) hxy)
  · intro x hx y hy hxy
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp hy
    exact hg₁ hx hy (hg₂ (Finset.mem_image.mpr ⟨(f₁ p.1, g₁ p.2),
      Finset.mem_image_of_mem _ hp, hpx ▸ rfl⟩)
      (Finset.mem_image.mpr ⟨(f₁ q.1, g₁ q.2), Finset.mem_image_of_mem _ hq, hqy ▸ rfl⟩) hxy)
  · rw [Finset.image_image]; rfl

/-- Isomorphic boards have the same number of cells. -/
theorem IsBoardIso.card_eq {B₁ B₂ : Finset (ℕ × ℕ)} (h : IsBoardIso B₁ B₂) :
    B₁.card = B₂.card := by
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  exact (Finset.card_image_of_injOn (injOn_prodMap_of_injOn hf hg)).symm

/-- Isomorphic boards have identical rook polynomials over every semiring `R`. -/
theorem IsBoardIso.rookPoly_eq (R : Type*) [Semiring R] {B₁ B₂ : Finset (ℕ × ℕ)}
    (h : IsBoardIso B₁ B₂) : rookPoly R B₁ = rookPoly R B₂ := by
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  exact (rookPoly_image_prodMap R hf hg).symm

/-- Isomorphic boards have identical rook numbers. -/
theorem IsBoardIso.rookNumber_eq {B₁ B₂ : Finset (ℕ × ℕ)} (h : IsBoardIso B₁ B₂) (k : ℕ) :
    rookNumber B₁ k = rookNumber B₂ k := by
  have hpoly := congrArg (fun p : ℕ[X] ↦ p.coeff k) (h.rookPoly_eq ℕ)
  rw [coeff_rookPoly, coeff_rookPoly] at hpoly
  exact_mod_cast hpoly

/-- Coordinate shifts realize board isomorphisms. -/
theorem isBoardIso_shiftBoard (dr dc : ℕ) (B : Finset (ℕ × ℕ)) :
    IsBoardIso B (shiftBoard dr dc B) :=
  ⟨(· + dr), (· + dc), fun _ _ _ _ h ↦ Nat.add_right_cancel h,
    fun _ _ _ _ h ↦ Nat.add_right_cancel h, shiftBoard_def dr dc B⟩

/-- Transposition preserves `Combinatorics.IsBoardIso`. -/
theorem IsBoardIso.transpose {B₁ B₂ : Finset (ℕ × ℕ)} (h : IsBoardIso B₁ B₂) :
    IsBoardIso (transposeBoard B₁) (transposeBoard B₂) := by
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  refine ⟨g, f, ?_, ?_, ?_⟩
  · have himg : (transposeBoard B₁).image Prod.fst = B₁.image Prod.snd := by
      ext x; simp only [Finset.mem_image, mem_transposeBoard, Prod.exists]
      exact ⟨fun ⟨a, b, hab, ha⟩ ↦ ⟨b, a, hab, ha⟩, fun ⟨a, b, hab, hb⟩ ↦ ⟨b, a, hab, hb⟩⟩
    rwa [himg]
  · have himg : (transposeBoard B₁).image Prod.snd = B₁.image Prod.fst := by
      ext y; simp only [Finset.mem_image, mem_transposeBoard, Prod.exists]
      exact ⟨fun ⟨a, b, hab, hb⟩ ↦ ⟨b, a, hab, hb⟩, fun ⟨a, b, hab, ha⟩ ↦ ⟨b, a, hab, ha⟩⟩
    rwa [himg]
  · ext ⟨x, y⟩
    simp only [mem_transposeBoard, Finset.mem_image, Prod.swap, Prod.mk.injEq, Prod.exists]
    exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ⟨b, a, hab, hb, ha⟩,
      fun ⟨a, b, hab, hb, ha⟩ ↦ ⟨b, a, hab, ha, hb⟩⟩

/-! ### Section 4: Permanent bridge and Stanley's complement formula -/

/-- The `n × n` square chessboard `{0, ..., n - 1} × {0, ..., n - 1}`. -/
def squareGrid (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range n ×ˢ Finset.range n

/-- Definitional unfolding of `Combinatorics.squareGrid`. -/
theorem squareGrid_def (n : ℕ) : squareGrid n = Finset.range n ×ˢ Finset.range n := rfl

@[simp, grind =]
theorem mem_squareGrid_iff {n : ℕ} {c : ℕ × ℕ} :
    c ∈ squareGrid n ↔ c.1 < n ∧ c.2 < n := by
  rw [squareGrid_def, Finset.mem_product, Finset.mem_range, Finset.mem_range]

@[simp]
theorem card_squareGrid (n : ℕ) : (squareGrid n).card = n * n := by
  rw [squareGrid_def, Finset.card_product, Finset.card_range]

/-- The `(0, 1)`-indicator matrix of a board `B : Finset (ℕ × ℕ)` inside `Fin n × Fin n`. -/
def boardMatrix (R : Type*) [Semiring R] (n : ℕ) (B : Finset (ℕ × ℕ)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i.val, j.val) ∈ B then 1 else 0

/-- Definitional unfolding of `Combinatorics.boardMatrix`. -/
theorem boardMatrix_def (R : Type*) [Semiring R] (n : ℕ) (B : Finset (ℕ × ℕ)) :
    boardMatrix R n B = Matrix.of fun i j ↦ if (i.val, j.val) ∈ B then 1 else 0 :=
  rfl

@[simp]
theorem boardMatrix_apply (R : Type*) [Semiring R] (n : ℕ) (B : Finset (ℕ × ℕ)) (i j : Fin n) :
    boardMatrix R n B i j = if (i.val, j.val) ∈ B then 1 else 0 :=
  rfl

private theorem mem_permImage {n : ℕ} {σ : Equiv.Perm (Fin n)} {c : ℕ × ℕ} :
    c ∈ Finset.univ.image (fun i : Fin n ↦ ((σ i).val, i.val)) ↔
        ∃ i : Fin n, ((σ i).val, i.val) = c :=
  Finset.mem_image.trans ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

private theorem isNonAttackingRookPlacement_permImage {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsNonAttackingRookPlacement (squareGrid n)
      (Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val)) := by
  refine isNonAttackingRookPlacement_iff.mpr ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_permImage.mp hc
    exact mem_squareGrid_iff.mpr ⟨(σ i).isLt, i.isLt⟩
  · obtain ⟨i₁, rfl⟩ := mem_permImage.mp hc₁
    obtain ⟨i₂, rfl⟩ := mem_permImage.mp hc₂
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    exact ⟨fun h1 ↦ hi (σ.injective (Fin.ext h1)), fun h2 ↦ hi (Fin.ext h2)⟩

/-- Canonical bijection between permutations `Equiv.Perm (Fin n)` and full `n`-rook placements
on `squareGrid n`. -/
noncomputable def permEquivRookPlacementsSquare (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {ρ // ρ ∈ (rookPlacements (squareGrid n)).filter fun ρ ↦ ρ.card = n} :=
  Equiv.ofBijective
    (fun σ ↦ ⟨Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val), Finset.mem_filter.mpr
      ⟨mem_rookPlacements.mpr (isNonAttackingRookPlacement_iff.mpr
        ⟨fun c hc ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
          exact mem_squareGrid_iff.mpr ⟨(σ i).isLt, i.isLt⟩,
          fun c₁ hc₁ c₂ hc₂ hne ↦ by
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hc₁
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hc₂
            have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
            exact ⟨fun h1 ↦ hi (σ.injective (Fin.ext h1)), fun h2 ↦ hi (Fin.ext h2)⟩⟩),
        by rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦ Fin.ext (Prod.mk.inj h).2,
          Finset.card_fin]⟩⟩)
    ⟨fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ by
        have heq := congrArg Subtype.val h
        dsimp only at heq
        have hmem : ((σ₁ i).val, i.val) ∈ Finset.univ.image (fun j : Fin n ↦
            ((σ₂ j).val, j.val)) := by
          rw [← heq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hij : j = i := Fin.ext (Prod.mk.inj hj).2
        subst hij
        exact Fin.ext (Prod.mk.inj hj).1.symm,
      by
        classical
        rintro ⟨ρ, hρ⟩
        rw [Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff] at hρ
        rcases hρ with ⟨⟨hsub, hna⟩, hcard⟩
        have hcols : ρ.image Prod.snd = Finset.range n := by
          refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_range.mpr (mem_squareGrid_iff.mp (hsub hc)).2
          · rw [Finset.card_range, ← hcard]
            refine (Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h2 ↦ ?_).ge
            exact by_contra fun hne ↦ (hna c₁ hc₁ c₂ hc₂ hne).2 h2
        have hcol_ex : ∀ i : Fin n, ∃ c ∈ ρ, c.2 = i.val := fun i ↦
          Finset.mem_image.mp (hcols ▸ Finset.mem_range.mpr i.isLt)
        choose f hf_mem hf_snd using hcol_ex
        have hf_inj : Function.Injective (fun i : Fin n ↦
            (⟨(f i).1, (mem_squareGrid_iff.mp (hsub (hf_mem i))).1⟩ : Fin n)) := by
          intro i₁ i₂ h1
          have hfeq : f i₁ = f i₂ := by_contra fun hne ↦
            (hna (f i₁) (hf_mem i₁) (f i₂) (hf_mem i₂) hne).1 (Fin.mk.inj h1)
          exact Fin.ext ((hf_snd i₁).symm.trans (congrArg Prod.snd hfeq |>.trans (hf_snd i₂)))
        let σ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hf_inj)
        refine ⟨σ, Subtype.ext ?_⟩
        ext ⟨a, b⟩
        rw [Finset.mem_image]
        constructor
        · rintro ⟨i, _, hi⟩
          have hfi : ((σ i).val, i.val) = f i := Prod.ext rfl (hf_snd i).symm
          rw [← hi, hfi]; exact hf_mem i
        · intro hmem
          have hb : b < n := (mem_squareGrid_iff.mp (hsub hmem)).2
          refine ⟨⟨b, hb⟩, Finset.mem_univ _, ?_⟩
          have hfeq : f ⟨b, hb⟩ = (a, b) := by_contra fun hne ↦
            (hna (f ⟨b, hb⟩) (hf_mem ⟨b, hb⟩) (a, b) hmem hne).2 (hf_snd ⟨b, hb⟩)
          have hσb : (σ ⟨b, hb⟩).val = (f ⟨b, hb⟩).1 := rfl
          exact Prod.ext (hσb.trans (congrArg Prod.fst hfeq)) rfl⟩

@[simp]
theorem permEquivRookPlacementsSquare_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permEquivRookPlacementsSquare n σ).val =
        Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val) :=
  rfl

/-- **Permanent bridge**: for any board `B ⊆ squareGrid n`, the `n`-th rook number `rookNumber B n`
equals the permanent of the `(0, 1)`-indicator matrix `boardMatrix ℕ n B`. -/
theorem rookNumber_eq_permanent_boardMatrix {n : ℕ} {B : Finset (ℕ × ℕ)} (hB : B ⊆ squareGrid n) :
    rookNumber B n = (boardMatrix ℕ n B).permanent := by
  rw [rookNumber_def, Matrix.permanent]
  have hpart :
      (rookPlacements B).filter (fun ρ ↦ ρ.card = n) =
        ((rookPlacements (squareGrid n)).filter (fun ρ ↦ ρ.card = n)).filter (fun ρ ↦ ρ ⊆ B) := by
    ext ρ
    simp only [Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, hc⟩ ↦ ⟨⟨⟨h1.trans hB, h2⟩, hc⟩, h1⟩,
      fun ⟨⟨⟨_, h2⟩, hc⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, hc⟩⟩
  rw [hpart, Finset.card_filter,
    ← Finset.sum_coe_sort ((rookPlacements (squareGrid n)).filter fun ρ ↦ ρ.card = n)]
  symm
  refine Fintype.sum_equiv (permEquivRookPlacementsSquare n) _ _ fun σ ↦ ?_
  rw [permEquivRookPlacementsSquare_apply]
  have hsub : (Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val)) ⊆ B ↔
      ∀ i : Fin n, ((σ i).val, i.val) ∈ B := by simp [Finset.subset_iff]
  by_cases h : ∀ i : Fin n, ((σ i).val, i.val) ∈ B
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (hsub.mpr h)).elim]
    exact Finset.prod_eq_one fun i _ ↦ by simp [h i]
  · rw [ite_eq_right_iff.mpr fun hs ↦ (h (hsub.mp hs)).elim]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Over any commutative semiring `R`, the coefficient of `X ^ n` in `rookPoly R B` for
`B ⊆ squareGrid n` equals the permanent of `boardMatrix R n B`. -/
theorem coeff_rookPoly_eq_permanent_boardMatrix (R : Type*) [CommSemiring R] {n : ℕ}
    {B : Finset (ℕ × ℕ)} (hB : B ⊆ squareGrid n) :
    (rookPoly R B).coeff n = (boardMatrix R n B).permanent := by
  rw [coeff_rookPoly, rookNumber_eq_permanent_boardMatrix hB, Matrix.permanent, Matrix.permanent]
  push_cast
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp [boardMatrix_apply]

private lemma card_le_of_mem_rookPlacements_squareGrid {n : ℕ} {τ : Finset (ℕ × ℕ)}
    (hτ : τ ∈ rookPlacements (squareGrid n)) : τ.card ≤ n := by
  have hna := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hτ)
  have himg : (τ.image Prod.snd).card = τ.card :=
    Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h2 ↦
      by_contra fun hne ↦ (hna.2 c₁ hc₁ c₂ hc₂ hne).2 h2
  have hsub : τ.image Prod.snd ⊆ Finset.range n := fun j hj ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (mem_squareGrid_iff.mp (hna.1 hc)).2
  calc
    τ.card = (τ.image Prod.snd).card := himg.symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

private theorem card_perm_containing {n : ℕ} {τ : Finset (ℕ × ℕ)}
    (hτ : τ ∈ rookPlacements (squareGrid n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      τ ⊆ Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val)).card = (n - τ.card).factorial := by
  classical
  have hna := isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hτ)
  let cols : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ∃ a, (a, i.val) ∈ τ
  let rows : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ ∃ i, (a.val, i) ∈ τ
  have hcol_ex : ∀ i ∈ cols, ∃ a, (a, i.val) ∈ τ := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hrow_ex : ∀ a ∈ rows, ∃ j, (a.val, j) ∈ τ := fun _ ha ↦ (Finset.mem_filter.mp ha).2
  have hcols_card : cols.card = τ.card := by
    refine Finset.card_bij (fun i hi ↦ ((hcol_ex i hi).choose, i.val))
      (fun i hi ↦ (hcol_ex i hi).choose_spec) (fun _ _ _ _ h ↦ Fin.ext (Prod.mk.inj h).2)
      fun c hc ↦ ?_
    have hi : ⟨c.2, (mem_squareGrid_iff.mp (hna.1 hc)).2⟩ ∈ cols :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.1, hc⟩
    exact ⟨_, hi, by_contra fun hne ↦ (hna.2 _ (hcol_ex _ hi).choose_spec c hc hne).2 rfl⟩
  have hrows_card : rows.card = τ.card := by
    refine Finset.card_bij (fun a ha ↦ (a.val, (hrow_ex a ha).choose))
      (fun a ha ↦ (hrow_ex a ha).choose_spec) (fun _ _ _ _ h ↦ Fin.ext (Prod.mk.inj h).1)
      fun c hc ↦ ?_
    have ha : ⟨c.1, (mem_squareGrid_iff.mp (hna.1 hc)).1⟩ ∈ rows :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2, hc⟩
    exact ⟨_, ha, by_contra fun hne ↦ (hna.2 _ (hrow_ex _ ha).choose_spec c hc hne).1 rfl⟩
  let fCol : ↥cols → ↥rows := fun i ↦
    ⟨⟨(hcol_ex i.val i.property).choose,
        (mem_squareGrid_iff.mp (hna.1 (hcol_ex i.val i.property).choose_spec)).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.val.val, (hcol_ex i.val i.property).choose_spec⟩⟩
  let fRow : ↥rows → ↥cols := fun a ↦
    ⟨⟨(hrow_ex a.val a.property).choose,
        (mem_squareGrid_iff.mp (hna.1 (hrow_ex a.val a.property).choose_spec)).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val.val, (hrow_ex a.val a.property).choose_spec⟩⟩
  let eτ : ↥cols ≃ ↥rows :=
    { toFun := fCol
      invFun := fRow
      left_inv := fun i ↦ Subtype.ext <| Fin.ext <| by_contra fun hne ↦ by
        have h1 := (hrow_ex (fCol i).val (fCol i).property).choose_spec
        have h2 := (hcol_ex i.val i.property).choose_spec
        have hc1 : (fCol i).val.val = (hcol_ex i.val i.property).choose := rfl
        have hc2 : (fRow (fCol i)).val.val = (hrow_ex (fCol i).val (fCol i).property).choose := rfl
        exact (hna.2 _ h1 _ h2 fun h ↦ hne (hc2.trans (Prod.mk.inj h).2)).1 hc1.symm
      right_inv := fun a ↦ Subtype.ext <| Fin.ext <| by_contra fun hne ↦ by
        have h1 := (hcol_ex (fRow a).val (fRow a).property).choose_spec
        have h2 := (hrow_ex a.val a.property).choose_spec
        have hc1 : (fRow a).val.val = (hrow_ex a.val a.property).choose := rfl
        have hc2 : (fCol (fRow a)).val.val = (hcol_ex (fRow a).val (fRow a).property).choose := rfl
        exact (hna.2 _ h1 _ h2 fun h ↦ hne (hc2.trans (Prod.mk.inj h).1)).2 hc1.symm }
  have heτ_mem : ∀ i : ↥cols, ((eτ i).val.val, i.val.val) ∈ τ :=
    fun i ↦ (hcol_ex i.val i.property).choose_spec
  have heq_cond : ∀ σ : Equiv.Perm (Fin n),
      (τ ⊆ Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val)) ↔
        ∀ i : ↥cols, σ i.val = (eτ i).val := by
    intro σ
    refine ⟨fun hsub i ↦ ?_, fun hσ c hc ↦ ?_⟩
    · obtain ⟨j, hj⟩ := mem_permImage.mp (hsub (heτ_mem i))
      have hij : j = i.val := Fin.ext (Prod.mk.inj hj).2
      subst hij; exact Fin.ext (Prod.mk.inj hj).1
    · have hc2 : c.2 < n := (mem_squareGrid_iff.mp (hna.1 hc)).2
      have hi : ⟨c.2, hc2⟩ ∈ cols := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.1, hc⟩
      have hce : ((eτ ⟨⟨c.2, hc2⟩, hi⟩).val.val, c.2) = c := by_contra fun hne ↦
        (hna.2 _ (heτ_mem ⟨⟨c.2, hc2⟩, hi⟩) c hc hne).2 rfl
      refine mem_permImage.mpr ⟨⟨c.2, hc2⟩, ?_⟩
      rw [hσ ⟨⟨c.2, hc2⟩, hi⟩]; exact hce
  let ePerm : {σ : Equiv.Perm (Fin n) // ∀ i : ↥cols, σ i.val = (eτ i).val} ≃
      (↥(colsᶜ) ≃ ↥(rowsᶜ)) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        { toFun := fun x ↦ ⟨σ x.val, Finset.mem_compl.mpr fun hx ↦ by
            have hxi : σ (eτ.symm ⟨σ x.val, hx⟩).val = σ x.val :=
              (hσ _).trans (congrArg (fun a : ↥rows ↦ a.val) (eτ.apply_symm_apply ⟨σ x.val, hx⟩))
            exact (Finset.mem_compl.mp x.property) (σ.injective hxi ▸
                (eτ.symm ⟨σ x.val, hx⟩).property)⟩
          invFun := fun y ↦ ⟨σ.symm y.val, Finset.mem_compl.mpr fun hy ↦
            (Finset.mem_compl.mp y.property) (((σ.apply_symm_apply y.val).symm.trans
              (hσ ⟨σ.symm y.val, hy⟩)) ▸ (eτ ⟨σ.symm y.val, hy⟩).property)⟩
          left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
          right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.val) }
      invFun := fun g ↦
        ⟨{
            toFun := fun x ↦
              if hx : x ∈ cols then (eτ ⟨x, hx⟩).val else (g ⟨x, Finset.mem_compl.mpr hx⟩).val
            invFun := fun y ↦
              if hy : y ∈ rows then (eτ.symm ⟨y, hy⟩).val
              else (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).val
            left_inv := fun x ↦ by
              dsimp only
              split_ifs with hx hy hy
              · exact congrArg (fun i : ↥cols ↦ i.val) (eτ.symm_apply_apply ⟨x, hx⟩)
              · exact absurd (eτ ⟨x, hx⟩).property hy
              · exact absurd hy (Finset.mem_compl.mp (g ⟨x, Finset.mem_compl.mpr hx⟩).property)
              · exact congrArg (fun u : ↥(colsᶜ) ↦ u.val)
                  (g.symm_apply_apply ⟨x, Finset.mem_compl.mpr hx⟩)
            right_inv := fun y ↦ by
              dsimp only
              split_ifs with hy hx hx
              · exact congrArg (fun a : ↥rows ↦ a.val) (eτ.apply_symm_apply ⟨y, hy⟩)
              · exact absurd (eτ.symm ⟨y, hy⟩).property hx
              · exact absurd hx (Finset.mem_compl.mp (g.symm ⟨y, Finset.mem_compl.mpr hy⟩).property)
              · exact congrArg (fun v : ↥(rowsᶜ) ↦ v.val)
                  (g.apply_symm_apply ⟨y, Finset.mem_compl.mpr hy⟩) },
          fun i ↦ by
            change (if hx : i.val ∈ cols then (eτ ⟨i.val, hx⟩).val
              else (g ⟨i.val, Finset.mem_compl.mpr hx⟩).val) = (eτ i).val
            split_ifs with hi
            · rfl
            · exact absurd i.property hi⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        change (if hx : x ∈ cols then (eτ ⟨x, hx⟩).val else σ x) = σ x
        split_ifs with hx
        · exact (hσ ⟨x, hx⟩).symm
        · rfl
      right_inv := fun g ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        change (if hx : x.val ∈ cols then (eτ ⟨x.val, hx⟩).val
          else (g ⟨x.val, Finset.mem_compl.mpr hx⟩).val) = (g x).val
        split_ifs with hx
        · exact absurd hx (Finset.mem_compl.mp x.property)
        · rfl }
  have hcard_compl : Fintype.card ↥(colsᶜ) = n - τ.card ∧ Fintype.card ↥(rowsᶜ) = n - τ.card := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcols_card, hrows_card,
      and_self]
  let eqv : ↥(colsᶜ) ≃ ↥(rowsᶜ) := Fintype.equivOfCardEq (hcard_compl.1.trans hcard_compl.2.symm)
  calc
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        τ ⊆ Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val)).card
      = Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i : ↥cols, σ i.val = (eτ i).val} := by
        rw [← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.subtypeEquivRight heq_cond)
    _ = Fintype.card (↥(colsᶜ) ≃ ↥(rowsᶜ)) := Fintype.card_congr ePerm
    _ = Fintype.card (Equiv.Perm ↥(colsᶜ)) :=
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eqv.symm)
    _ = (n - τ.card).factorial := by rw [Fintype.card_perm, hcard_compl.1]

/-- **Stanley's complement inclusion-exclusion formula**: for any board `B ⊆ squareGrid n`, the
full `n`-rook number `rookNumber B n` equals the alternating factorial-weighted sum of the rook
coefficients of the complementary board `squareGrid n \ B`. -/
theorem rookNumber_eq_sum_neg_one_pow_mul_coeff_compl {n : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : B ⊆ squareGrid n) :
    (rookNumber B n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * (rookPoly ℤ (squareGrid n \ B)).coeff k * ((n - k).factorial : ℤ) := by
  classical
  let Bc : Finset (ℕ × ℕ) := squareGrid n \ B
  have hBc_sub : Bc ⊆ squareGrid n := Finset.sdiff_subset
  have hperm := congrArg (Nat.cast : ℕ → ℤ) (rookNumber_eq_permanent_boardMatrix hB)
  rw [Matrix.permanent] at hperm
  push_cast at hperm
  have hstep1 :
      (rookNumber B n : ℤ) =
        ∑ σ : Equiv.Perm (Fin n),
          ∑ s : Finset (Fin n),
            (-1 : ℤ) ^ s.card * (if ∀ i ∈ s, ((σ i).val, i.val) ∈ Bc then 1 else 0) := by
    rw [hperm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod :
        (∏ i : Fin n, (boardMatrix ℕ n B (σ i) i : ℤ)) =
          ∏ i : Fin n, (-(if ((σ i).val, i.val) ∈ Bc then (1 : ℤ) else 0) + 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hgrid : ((σ i).val, i.val) ∈ squareGrid n := mem_squareGrid_iff.mpr ⟨(σ i).isLt, i.isLt⟩
      simp only [boardMatrix_apply, Bc, Finset.mem_sdiff, hgrid, true_and]
      split_ifs <;> norm_num
    rw [hprod, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    congr 1
    by_cases hs : ∀ i ∈ s, ((σ i).val, i.val) ∈ Bc
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hs).elim]
      exact Finset.prod_eq_one fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot (hs i hi)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
      push Not at hs
      obtain ⟨i, hi, hnot⟩ := hs
      exact Finset.prod_eq_zero hi (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
  have hstep2 (σ : Equiv.Perm (Fin n)) :
      ∑ s : Finset (Fin n),
        (-1 : ℤ) ^ s.card * (if ∀ i ∈ s, ((σ i).val, i.val) ∈ Bc then 1 else 0) =
        ∑ τ ∈ (rookPlacements Bc).filter
          (fun τ ↦ τ ⊆ Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val)),
          (-1 : ℤ) ^ τ.card := by
    have hfilt :
        (∑ s : Finset (Fin n),
          (-1 : ℤ) ^ s.card * (if ∀ i ∈ s, ((σ i).val, i.val) ∈ Bc then 1 else 0)) =
          ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ ∀ i ∈ s, ((σ i).val, i.val) ∈ Bc),
            (-1 : ℤ) ^ s.card := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> ring
    rw [hfilt]
    have hf_inj : Function.Injective (fun i : Fin n ↦ ((σ i).val, i.val)) :=
      fun i₁ i₂ h ↦ Fin.ext (Prod.mk.inj h).2
    refine Finset.sum_bij (fun s _ ↦ s.image fun i : Fin n ↦ ((σ i).val, i.val)) ?_ ?_ ?_ ?_
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨mem_rookPlacements.mpr ?_,
        Finset.image_subset_image (Finset.subset_univ s)⟩
      exact isNonAttackingRookPlacement_iff.mpr ⟨Finset.image_subset_iff.mpr hs',
        (isNonAttackingRookPlacement_iff.mp ((isNonAttackingRookPlacement_permImage σ).subset
          (Finset.image_subset_image (Finset.subset_univ s)))).2⟩
    · intro s₁ _ s₂ _ h; exact Finset.image_injective hf_inj h
    · intro τ hτ
      have hτf := Finset.mem_filter.mp hτ
      have hsub_Bc := (isNonAttackingRookPlacement_iff.mp (mem_rookPlacements.mp hτf.1)).1
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ ((σ i).val, i.val) ∈ τ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
          hsub_Bc (Finset.mem_filter.mp hi).2⟩, ?_⟩
      ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hc ↦ by
        obtain ⟨i, hi⟩ := mem_permImage.mp (hτf.2 hc); exact ⟨i, hi.symm ▸ hc, hi⟩⟩
    · intro s _; rw [Finset.card_image_of_injective s hf_inj]
  have hstep3 :
      (rookNumber B n : ℤ) =
        ∑ τ ∈ rookPlacements Bc, (-1 : ℤ) ^ τ.card * ((n - τ.card).factorial : ℤ) := by
    rw [hstep1]
    simp_rw [hstep2, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ_sq : τ ∈ rookPlacements (squareGrid n) :=
      mem_rookPlacements.mpr ((mem_rookPlacements.mp hτ).mono_board hBc_sub)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      card_perm_containing hτ_sq]
  rw [hstep3]
  have hmaps : ∀ τ ∈ rookPlacements Bc, τ.card ∈ Finset.range (n + 1) := fun τ hτ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (card_le_of_mem_rookPlacements_squareGrid
      (mem_rookPlacements.mpr ((mem_rookPlacements.mp hτ).mono_board hBc_sub))))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ τ ∈ (rookPlacements Bc).filter (fun τ ↦ τ.card = k),
        (-1 : ℤ) ^ τ.card * ((n - τ.card).factorial : ℤ)
      = ∑ _τ ∈ (rookPlacements Bc).filter (fun τ ↦ τ.card = k),
          (-1 : ℤ) ^ k * ((n - k).factorial : ℤ) :=
        Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]
    _ = (-1 : ℤ) ^ k * (rookPoly ℤ Bc).coeff k * ((n - k).factorial : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, coeff_rookPoly, rookNumber_def]; ring

/-! ### Section 5: Fibonacci rook polynomials and staircase boards -/

end Combinatorics

namespace Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The **Fibonacci rook polynomials** `F_n(X) ∈ R[X]` (coefficients OEIS A011973), defined
recursively by `F_0(X) = 1`, `F_1(X) = 1 + X`, and `F_{n+2}(X) = X * F_n(X) + F_{n+1}(X)`. -/
noncomputable def fibonacciRookPoly : ℕ → R[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => X * fibonacciRookPoly n + fibonacciRookPoly (n + 1)

@[simp, grind =]
theorem fibonacciRookPoly_zero : fibonacciRookPoly R 0 = 1 := rfl

@[simp, grind =]
theorem fibonacciRookPoly_one : fibonacciRookPoly R 1 = 1 + X := rfl

@[simp, grind =]
theorem fibonacciRookPoly_add_two (n : ℕ) :
    fibonacciRookPoly R (n + 2) = X * fibonacciRookPoly R n + fibonacciRookPoly R (n + 1) := rfl

/-- The second Fibonacci rook polynomial is `1 + 2 * X`. -/
theorem fibonacciRookPoly_two : fibonacciRookPoly R 2 = 1 + 2 * X := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, fibonacciRookPoly_add_two, fibonacciRookPoly_zero,
    fibonacciRookPoly_one, mul_one, add_comm X, add_assoc, ← two_mul]

/-- The third Fibonacci rook polynomial is `1 + 3 * X + X ^ 2`. -/
theorem fibonacciRookPoly_three : fibonacciRookPoly R 3 = 1 + 3 * X + X ^ 2 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, fibonacciRookPoly_add_two, fibonacciRookPoly_one,
    fibonacciRookPoly_two, mul_add, mul_one, ← sq]
  have h3 : (X : R[X]) + 2 * X = 3 * X := by
    rw [show (3 : R[X]) = 1 + 2 by norm_num, add_mul, one_mul]
  calc
    X + X ^ 2 + (1 + 2 * X) = 1 + (X + 2 * X) + X ^ 2 := by abel
    _ = 1 + 3 * X + X ^ 2 := by rw [h3]

end Semiring

@[simp]
theorem map_fibonacciRookPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (fibonacciRookPoly R n).map f = fibonacciRookPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => simp [ih0, ih1]

/-- Evaluating `fibonacciRookPoly R n` at `1` yields `Nat.fib (n + 2)` cast into `R`. -/
@[simp]
theorem eval_one_fibonacciRookPoly (R : Type*) [Semiring R] (n : ℕ) :
    (fibonacciRookPoly R n).eval 1 = (Nat.fib (n + 2) : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Nat.fib_add_two, one_add_one_eq_two]
  | more n ih0 ih1 =>
    have hfib : Nat.fib (n + 2) + Nat.fib (n + 1 + 2) = Nat.fib (n + 2 + 2) := by
      rw [show n + 2 + 2 = (n + 2) + 2 from rfl, Nat.fib_add_two (n := n + 2)]
    rw [fibonacciRookPoly_add_two, eval_add, (commute_X _).eq, eval_mul_X, ih0, ih1, mul_one,
      ← Nat.cast_add, hfib]

/-- Explicit binomial coefficient formula for `Polynomial.fibonacciRookPoly`: the coefficient of
`X ^ k` in `fibonacciRookPoly R n` is `(n + 1 - k).choose k` (which vanishes for `2 * k > n + 1`).
-/
theorem coeff_fibonacciRookPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (fibonacciRookPoly R n).coeff k = ((n + 1 - k).choose k : R) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [fibonacciRookPoly_zero]
    cases k with
    | zero => simp
    | succ m =>
      rw [coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        show 0 + 1 - (m + 1) = 0 by omega, Nat.choose_eq_zero_of_lt (Nat.succ_pos m),
        Nat.cast_zero]
  | one =>
    rw [fibonacciRookPoly_one, coeff_add]
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp [coeff_one]
      | succ j =>
        rw [coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)),
          coeff_X, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero,
          show 1 + 1 - (j + 2) = 0 by omega, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  | more n ih0 ih1 =>
    rw [fibonacciRookPoly_add_two, coeff_add]
    cases k with
    | zero => rw [coeff_X_mul_zero, zero_add, ih1 0]; simp
    | succ m =>
      rw [coeff_X_mul, ih0 m, ih1 (m + 1), ← Nat.cast_add,
        show n + 1 + 1 - (m + 1) = n + 1 - m by omega,
        ← Nat.choose_succ_succ (n + 1 - m) m, Nat.succ_eq_add_one]
      by_cases hm : m ≤ n + 1
      · rw [show n + 1 - m + 1 = n + 2 + 1 - (m + 1) by omega]
      · have h1 : n + 1 - m + 1 < m + 1 := by omega
        have h2 : n + 2 + 1 - (m + 1) < m + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

end Polynomial

namespace Combinatorics

open PaperLib.Combinatorics

/-- The 0-indexed odd staircase board `staircaseO m` of `2 * m - 1` cells, consisting of `(i, i)`
for `i < m` and `(i, i + 1)` for `i < m - 1`. -/
def staircaseO (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m).image fun i ↦ (i, i)) ∪ ((Finset.range (m - 1)).image fun i ↦ (i, i + 1))

/-- The transposed odd staircase board `staircaseOT m = transposeBoard (staircaseO m)`. -/
def staircaseOT (m : ℕ) : Finset (ℕ × ℕ) :=
  transposeBoard (staircaseO m)

/-- The 0-indexed even staircase board `staircaseE m` of `2 * m` cells, consisting of `(i, i)`
for `i < m` and `(i + 1, i)` for `i < m`. -/
def staircaseE (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m).image fun i ↦ (i, i)) ∪ ((Finset.range m).image fun i ↦ (i + 1, i))

/-- The transposed even staircase board `staircaseET m = transposeBoard (staircaseE m)`. -/
def staircaseET (m : ℕ) : Finset (ℕ × ℕ) :=
  transposeBoard (staircaseE m)

/-- Definitional unfolding of `Combinatorics.staircaseO`. -/
theorem staircaseO_def (m : ℕ) :
    staircaseO m = ((Finset.range m).image fun i ↦ (i, i)) ∪
      ((Finset.range (m - 1)).image fun i ↦ (i, i + 1)) := rfl

/-- Definitional unfolding of `Combinatorics.staircaseOT`. -/
theorem staircaseOT_def (m : ℕ) : staircaseOT m = transposeBoard (staircaseO m) := rfl

/-- Definitional unfolding of `Combinatorics.staircaseE`. -/
theorem staircaseE_def (m : ℕ) :
    staircaseE m = ((Finset.range m).image fun i ↦ (i, i)) ∪
      ((Finset.range m).image fun i ↦ (i + 1, i)) := rfl

/-- Definitional unfolding of `Combinatorics.staircaseET`. -/
theorem staircaseET_def (m : ℕ) : staircaseET m = transposeBoard (staircaseE m) := rfl

@[simp, grind =]
theorem mem_staircaseO_iff {m : ℕ} {c : ℕ × ℕ} :
    c ∈ staircaseO m ↔ (c.1 < m ∧ c.1 = c.2) ∨ (c.1 < m - 1 ∧ c.2 = c.1 + 1) := by
  rw [staircaseO_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨Finset.mem_range.mp hi, rfl⟩
    · exact Or.inr ⟨Finset.mem_range.mp hi, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨c.1, Finset.mem_range.mpr h1, Prod.ext rfl h2⟩
    · right; exact ⟨c.1, Finset.mem_range.mpr h1, Prod.ext rfl h2.symm⟩

@[simp, grind =]
theorem mem_staircaseOT_iff {m : ℕ} {c : ℕ × ℕ} :
    c ∈ staircaseOT m ↔ (c.2 < m ∧ c.2 = c.1) ∨ (c.2 < m - 1 ∧ c.1 = c.2 + 1) := by
  rw [staircaseOT_def, mem_transposeBoard, mem_staircaseO_iff]; rfl

@[simp, grind =]
theorem mem_staircaseE_iff {m : ℕ} {c : ℕ × ℕ} :
    c ∈ staircaseE m ↔ (c.1 < m ∧ c.1 = c.2) ∨ (c.2 < m ∧ c.1 = c.2 + 1) := by
  rw [staircaseE_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨Finset.mem_range.mp hi, rfl⟩
    · exact Or.inr ⟨Finset.mem_range.mp hi, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨c.1, Finset.mem_range.mpr h1, Prod.ext rfl h2⟩
    · right; exact ⟨c.2, Finset.mem_range.mpr h1, Prod.ext h2.symm rfl⟩

@[simp, grind =]
theorem mem_staircaseET_iff {m : ℕ} {c : ℕ × ℕ} :
    c ∈ staircaseET m ↔ (c.2 < m ∧ c.2 = c.1) ∨ (c.1 < m ∧ c.2 = c.1 + 1) := by
  rw [staircaseET_def, mem_transposeBoard, mem_staircaseE_iff]; rfl

@[simp]
theorem staircaseO_zero : staircaseO 0 = ∅ := by ext c; simp

@[simp]
theorem staircaseO_one : staircaseO 1 = {(0, 0)} := by
  ext ⟨a, b⟩; simp only [mem_staircaseO_iff, Finset.mem_singleton, Prod.mk.injEq]; omega

@[simp]
theorem staircaseE_zero : staircaseE 0 = ∅ := by ext c; simp

@[simp]
theorem card_staircaseO (m : ℕ) : (staircaseO m).card = 2 * m - 1 := by
  rw [staircaseO_def, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_range, Finset.card_range]
  · omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
    obtain ⟨i, _, rfl, _⟩ := h1; obtain ⟨j, _, _, hj⟩ := h2; omega

@[simp]
theorem card_staircaseOT (m : ℕ) : (staircaseOT m).card = 2 * m - 1 := by
  rw [staircaseOT_def, card_transposeBoard, card_staircaseO]

@[simp]
theorem card_staircaseE (m : ℕ) : (staircaseE m).card = 2 * m := by
  rw [staircaseE_def, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_range, two_mul]
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
  obtain ⟨i, _, rfl, _⟩ := h1; obtain ⟨j, _, _, hj⟩ := h2; omega

@[simp]
theorem card_staircaseET (m : ℕ) : (staircaseET m).card = 2 * m := by
  rw [staircaseET_def, card_transposeBoard, card_staircaseE]

/-- A finite board `B` is a **staircase board** if it is board-isomorphic to one of the four
canonical staircase shapes `staircaseO m`, `staircaseOT m`, `staircaseE m`, or `staircaseET m`. -/
def IsStaircaseBoard (B : Finset (ℕ × ℕ)) : Prop :=
  ∃ m, IsBoardIso B (staircaseO m) ∨ IsBoardIso B (staircaseOT m) ∨
    IsBoardIso B (staircaseE m) ∨ IsBoardIso B (staircaseET m)

/-- Definitional unfolding of `Combinatorics.IsStaircaseBoard`. -/
theorem isStaircaseBoard_def (B : Finset (ℕ × ℕ)) :
    IsStaircaseBoard B ↔ ∃ m, IsBoardIso B (staircaseO m) ∨ IsBoardIso B (staircaseOT m) ∨
      IsBoardIso B (staircaseE m) ∨ IsBoardIso B (staircaseET m) :=
  Iff.rfl

/-- Every odd staircase board `staircaseO m` is a staircase board. -/
theorem isStaircaseBoard_staircaseO (m : ℕ) : IsStaircaseBoard (staircaseO m) :=
  ⟨m, Or.inl (IsBoardIso.refl _)⟩

/-- Every transposed odd staircase board `staircaseOT m` is a staircase board. -/
theorem isStaircaseBoard_staircaseOT (m : ℕ) : IsStaircaseBoard (staircaseOT m) :=
  ⟨m, Or.inr (Or.inl (IsBoardIso.refl _))⟩

/-- Every even staircase board `staircaseE m` is a staircase board. -/
theorem isStaircaseBoard_staircaseE (m : ℕ) : IsStaircaseBoard (staircaseE m) :=
  ⟨m, Or.inr (Or.inr (Or.inl (IsBoardIso.refl _)))⟩

/-- Every transposed even staircase board `staircaseET m` is a staircase board. -/
theorem isStaircaseBoard_staircaseET (m : ℕ) : IsStaircaseBoard (staircaseET m) :=
  ⟨m, Or.inr (Or.inr (Or.inr (IsBoardIso.refl _)))⟩

/-- Board isomorphism preserves `Combinatorics.IsStaircaseBoard`. -/
theorem IsStaircaseBoard.isBoardIso {B₁ B₂ : Finset (ℕ × ℕ)} (hB : IsStaircaseBoard B₁)
    (hiso : IsBoardIso B₁ B₂) : IsStaircaseBoard B₂ := by
  obtain ⟨m, h | h | h | h⟩ := hB
  · exact ⟨m, Or.inl (hiso.symm.trans h)⟩
  · exact ⟨m, Or.inr (Or.inl (hiso.symm.trans h))⟩
  · exact ⟨m, Or.inr (Or.inr (Or.inl (hiso.symm.trans h)))⟩
  · exact ⟨m, Or.inr (Or.inr (Or.inr (hiso.symm.trans h)))⟩

/-- Transposition preserves `Combinatorics.IsStaircaseBoard`. -/
theorem IsStaircaseBoard.transpose {B : Finset (ℕ × ℕ)} (hB : IsStaircaseBoard B) :
    IsStaircaseBoard (transposeBoard B) := by
  obtain ⟨m, h | h | h | h⟩ := hB
  · exact ⟨m, Or.inr (Or.inl h.transpose)⟩
  · refine ⟨m, Or.inl ?_⟩
    simpa only [staircaseOT_def, transposeBoard_transposeBoard] using h.transpose
  · exact ⟨m, Or.inr (Or.inr (Or.inr h.transpose))⟩
  · refine ⟨m, Or.inr (Or.inr (Or.inl ?_))⟩
    simpa only [staircaseET_def, transposeBoard_transposeBoard] using h.transpose

private theorem filter_staircaseO_succ (m : ℕ) :
    (staircaseO (m + 1)).filter (fun d ↦ d.1 ≠ 0 ∧ d.2 ≠ 0) = shiftBoard 1 1 (staircaseO m) := by
  ext ⟨r, c⟩; simp only [Finset.mem_filter, mem_staircaseO_iff, mem_shiftBoard_iff]; omega

private theorem erase_staircaseO_succ (m : ℕ) :
    (staircaseO (m + 1)).erase (0, 0) = shiftBoard 0 1 (staircaseE m) := by
  ext ⟨r, c⟩
  simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_staircaseO_iff, mem_shiftBoard_iff,
    mem_staircaseE_iff, Nat.zero_le, Nat.sub_zero, true_and]
  omega

private theorem filter_staircaseE_succ (m : ℕ) :
    (staircaseE (m + 1)).filter (fun d ↦ d.1 ≠ 0 ∧ d.2 ≠ 0) = shiftBoard 1 1 (staircaseE m) := by
  ext ⟨r, c⟩; simp only [Finset.mem_filter, mem_staircaseE_iff, mem_shiftBoard_iff]; omega

private theorem erase_staircaseE_succ (m : ℕ) :
    (staircaseE (m + 1)).erase (0, 0) = shiftBoard 1 0 (staircaseO (m + 1)) := by
  ext ⟨r, c⟩
  simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_staircaseE_iff, mem_shiftBoard_iff,
    mem_staircaseO_iff, Nat.zero_le, Nat.sub_zero, true_and]
  omega

private theorem rookPoly_staircaseE_and_O (R : Type*) [Semiring R] (m : ℕ) :
    rookPoly R (staircaseE m) = Polynomial.fibonacciRookPoly R (2 * m) ∧
      rookPoly R (staircaseO (m + 1)) = Polynomial.fibonacciRookPoly R (2 * m + 1) := by
  induction m with
  | zero => simp [staircaseE_zero, staircaseO_one]
  | succ m ih =>
    have hE : rookPoly R (staircaseE (m + 1)) = Polynomial.fibonacciRookPoly R (2 * (m + 1)) := by
      have h00 : (0, 0) ∈ staircaseE (m + 1) := by simp
      rw [rookPoly_eq_X_mul_filter_add_erase R h00, filter_staircaseE_succ, erase_staircaseE_succ,
        rookPoly_shiftBoard, rookPoly_shiftBoard, ih.1, ih.2,
        show 2 * (m + 1) = 2 * m + 2 by omega, Polynomial.fibonacciRookPoly_add_two]
    have hO : rookPoly R (staircaseO (m + 2)) =
        Polynomial.fibonacciRookPoly R (2 * (m + 1) + 1) := by
      have h00 : (0, 0) ∈ staircaseO (m + 2) := by simp
      rw [rookPoly_eq_X_mul_filter_add_erase R h00, filter_staircaseO_succ, erase_staircaseO_succ,
        rookPoly_shiftBoard, rookPoly_shiftBoard, ih.2, hE,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        ← Polynomial.fibonacciRookPoly_add_two]
    exact ⟨hE, hO⟩

/-- The rook polynomial of any staircase board `B` equals the `B.card`-th Fibonacci rook
polynomial. -/
theorem rookPoly_staircase_eq_fibonacciRookPoly (R : Type*) [Semiring R] {B : Finset (ℕ × ℕ)}
    (hB : IsStaircaseBoard B) :
    rookPoly R B = Polynomial.fibonacciRookPoly R B.card := by
  obtain ⟨m, h | h | h | h⟩ := hB
  · rw [h.rookPoly_eq R, h.card_eq]
    cases m with
    | zero => simp
    | succ m => rw [(rookPoly_staircaseE_and_O R m).2, card_staircaseO]; congr 1
  · rw [h.rookPoly_eq R, h.card_eq, staircaseOT_def, rookPoly_transposeBoard, card_transposeBoard]
    cases m with
    | zero => simp [staircaseO_zero]
    | succ m => rw [(rookPoly_staircaseE_and_O R m).2, card_staircaseO]; congr 1
  · rw [h.rookPoly_eq R, h.card_eq, (rookPoly_staircaseE_and_O R m).1, card_staircaseE]
  · rw [h.rookPoly_eq R, h.card_eq, staircaseET_def, rookPoly_transposeBoard, card_transposeBoard,
      (rookPoly_staircaseE_and_O R m).1, card_staircaseE]

/-! ### Section 6: Concrete witnesses -/

/-- On the full `2 × 2` board, the 2-rook number is `2` (`2!`). -/
theorem rookNumber_squareGrid_two_two : rookNumber (squareGrid 2) 2 = 2 := by
  rw [rookNumber_eq_permanent_boardMatrix (Finset.Subset.refl _)]
  decide

/-- On the `2 × 2` derangement board `{(0, 1), (1, 0)}`, the 2-rook number is `1`. -/
theorem rookNumber_derangement_two :
    rookNumber ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) 2 = 1 := by
  rw [rookNumber_eq_permanent_boardMatrix (by decide)]
  decide

/-- Concrete check of `Polynomial.fibonacciRookPoly ℤ 3 = 1 + 3 * X + X ^ 2`. -/
theorem fibonacciRookPoly_int_three :
    Polynomial.fibonacciRookPoly ℤ 3 = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 :=
  Polynomial.fibonacciRookPoly_three ℤ

/-- Concrete witness that `staircaseO 2` has rook polynomial `1 + 3 * X + X ^ 2`. -/
theorem rookPoly_staircaseO_two :
    rookPoly ℤ (staircaseO 2) = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [rookPoly_staircase_eq_fibonacciRookPoly ℤ (isStaircaseBoard_staircaseO 2), card_staircaseO]
  exact fibonacciRookPoly_int_three

/-- Negative witness: `squareGrid 2` is not a staircase board (even though it has `4` cells like
`staircaseE 2`). -/
theorem not_isStaircaseBoard_squareGrid_two : ¬ IsStaircaseBoard (squareGrid 2) := by
  intro h
  have hp := congrArg (fun p : ℤ[X] ↦ p.coeff 2) (rookPoly_staircase_eq_fibonacciRookPoly ℤ h)
  rw [coeff_rookPoly, rookNumber_squareGrid_two_two, card_squareGrid,
    Polynomial.coeff_fibonacciRookPoly] at hp
  norm_num at hp

/-- Negative witness: `{(0, 0)}` and `{(0, 1)}` share row `0` and are not rook-disjoint. -/
theorem not_areDisjointBoards_row_zero :
    ¬ AreDisjointBoards ({(0, 0)} : Finset (ℕ × ℕ)) ({(0, 1)} : Finset (ℕ × ℕ)) := by
  decide

end Combinatorics
