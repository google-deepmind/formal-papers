module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Subset-Inclusion Möbius Inversion, Iterated Difference Operators, and Hit--Miss Measures

This module develops subset-inclusion Möbius inversion on finite sets together with iterated
set-union difference operators and measure-theoretic inclusion--exclusion for hit--miss events:

- **Subset-inclusion Möbius inversion on `Finset`**: alternating upper-interval sums
  `Finset.sum_powerset_filter_neg_one_pow` and `Finset.sum_powerset_filter_neg_one_pow_add`,
  predicate-filtered inversion `Finset.sum_powerset_mobius_inversion_filter`, unfiltered
  inversion `Finset.sum_powerset_mobius_inversion`, and the bidirectional transform equivalence
  `Finset.sum_powerset_mobius_iff`.
- **Set-union difference operators**: first-order `Set.diffOp` and recursive `n`-fold
  `Set.iterDiffOp`, with `@[simp, grind =]` unfolding APIs (`Set.diffOp_apply`,
  `Set.iterDiffOp_zero`, `Set.iterDiffOp_succ`), subtraction-preserving functoriality
  `Set.map_iterDiffOp`, commutativity `Set.diffOp_comm`, absorption vanishing, and the
  alternating-sum expansion `Set.iterDiffOp_eq_sum_powerset`.
- **Hit--miss filters and finite-measure inclusion--exclusion**: `Set.hitMissFilter` and its
  set-theoretic decompositions (`Set.hitMissFilter_eq_sdiff_iUnion`,
  `Set.hitMissFilter_cons_eq_sdiff`, `Set.hitMissFilter_union_subset`), measurability
  `MeasureTheory.measurableSet_hitMissFilter`, and the real and complex iterated-difference
  measure formulas `MeasureTheory.measureReal_hitMissFilter_eq_iterDiffOp` and
  `MeasureTheory.ofReal_measureReal_hitMissFilter_eq_iterDiffOp`.

## Main declarations

- `Finset.sum_powerset_filter_neg_one_pow`, `Finset.sum_powerset_filter_neg_one_pow_add`,
  `Finset.sum_powerset_filter_neg_one_pow_sub`, `Finset.sum_powerset_mobius_inversion_filter`,
  `Finset.sum_powerset_mobius_inversion`, `Finset.sum_powerset_mobius_iff`.
- `Set.diffOp`, `Set.diffOp_def`, `Set.diffOp_apply`, `Set.iterDiffOp`, `Set.iterDiffOp_zero`,
  `Set.iterDiffOp_succ`, `Set.iterDiffOp_cons`, `Set.diffOp_comm`, `Set.diffOp_sub_self`,
  `Set.diffOp_empty`, `Set.map_diffOp`, `Set.map_iterDiffOp`, `Set.iterDiffOp_add`,
  `Set.iterDiffOp_sub`, `Set.iterDiffOp_neg`, `Set.iterDiffOp_smul`,
  `Set.iterDiffOp_eq_sum_powerset`, `Set.iterDiffOp_eq_zero_of_exists_subset`.
- `Set.hitMissFilter`, `Set.hitMissFilter_def`, `Set.mem_hitMissFilter_iff`,
  `Set.hitMissFilter_zero`, `Set.hitMissFilter_eq_sdiff_iUnion`,
  `Set.hitMissFilter_union_subset`, `Set.hitMissFilter_cons_eq_sdiff`.
- `MeasureTheory.measurableSet_hitMissFilter`,
  `MeasureTheory.measureReal_hitMissFilter_eq_iterDiffOp`,
  `MeasureTheory.ofReal_measureReal_hitMissFilter_eq_iterDiffOp`,
  `MeasureTheory.measureReal_hitMissFilter_eq_sum_powerset`.

## References

* A. R. Mirotin, *On Laplace transform on semitattices*, arXiv:2512.06857 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Subset-inclusion Möbius inversion on `Finset` -/

namespace Finset

/-- Alternating cardinality sum `∑ X ∈ A.powerset with Y ⊆ X, (-1) ^ X.card` over subsets
intermediate between `Y` and `A` in a commutative ring. -/
theorem sum_powerset_filter_neg_one_pow {α R : Type*} [DecidableEq α] [CommRing R]
    {Y A : Finset α} (hYA : Y ⊆ A) :
    ∑ X ∈ A.powerset with Y ⊆ X, (-1 : R) ^ X.card =
      if Y = A then (-1 : R) ^ A.card else 0 := by
  have hfilt : (A.powerset.filter fun X ↦ Y ⊆ X) = Icc Y A := by
    ext X
    simp only [mem_filter, mem_powerset, mem_Icc]
    exact and_comm
  have hdisj : ∀ Z ∈ (A \ Y).powerset, Disjoint Y Z := fun Z hZ ↦
    disjoint_sdiff.mono_right (mem_powerset.1 hZ)
  rw [hfilt, Icc_eq_image_powerset hYA, sum_image fun U hU V hV hUV ↦ by
    rw [← union_sdiff_cancel_left (hdisj U hU), hUV, union_sdiff_cancel_left (hdisj V hV)]]
  have hterm : ∀ Z ∈ (A \ Y).powerset, (-1 : R) ^ (Y ∪ Z).card =
      (-1 : R) ^ Y.card * (-1 : R) ^ Z.card := fun Z hZ ↦ by
    rw [card_union_of_disjoint (hdisj Z hZ), pow_add]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hint := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := A \ Y))
  push_cast at hint
  rw [hint]
  have hempty : A \ Y = ∅ ↔ Y = A := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ subset_antisymm hYA h, fun h ↦ h ▸ subset_rfl⟩
  split_ifs with h1 h2 h2
  · subst h2; ring
  · exact absurd (hempty.1 h1) h2
  · exact absurd (hempty.2 h2) h1
  · ring

/-- Shifted alternating cardinality sum `∑ X ∈ A.powerset with Y ⊆ X, (-1) ^ (A.card + X.card)`
over subsets intermediate between `Y` and `A`, evaluating to `1` if `Y = A` and `0` otherwise. -/
theorem sum_powerset_filter_neg_one_pow_add {α R : Type*} [DecidableEq α] [CommRing R]
    {Y A : Finset α} (hYA : Y ⊆ A) :
    ∑ X ∈ A.powerset with Y ⊆ X, (-1 : R) ^ (A.card + X.card) =
      if Y = A then (1 : R) else 0 := by
  have hterm : ∀ X ∈ A.powerset.filter (fun X ↦ Y ⊆ X),
      (-1 : R) ^ (A.card + X.card) = (-1 : R) ^ A.card * (-1 : R) ^ X.card := fun X _ ↦
    pow_add (-1 : R) A.card X.card
  rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_filter_neg_one_pow hYA]
  split_ifs with hYA_eq
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · ring

/-- Difference-exponent alternating sum `∑ X ∈ A.powerset with Y ⊆ X, (-1) ^ (A.card - X.card)`
over subsets intermediate between `Y` and `A`, evaluating to `1` if `Y = A` and `0` otherwise. -/
theorem sum_powerset_filter_neg_one_pow_sub {α R : Type*} [DecidableEq α] [CommRing R]
    {Y A : Finset α} (hYA : Y ⊆ A) :
    ∑ X ∈ A.powerset with Y ⊆ X, (-1 : R) ^ (A.card - X.card) =
      if Y = A then (1 : R) else 0 := by
  have hterm : ∀ X ∈ A.powerset.filter (fun X ↦ Y ⊆ X),
      (-1 : R) ^ (A.card - X.card) = (-1 : R) ^ (A.card + X.card) := fun X hX ↦ by
    have hXA : X ⊆ A := mem_powerset.1 (mem_filter.1 hX).1
    have hcard : X.card ≤ A.card := card_le_card hXA
    calc
      (-1 : R) ^ (A.card - X.card)
        = (-1 : R) ^ (A.card - X.card) * ((-1 : R) ^ X.card * (-1 : R) ^ X.card) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : R) ^ ((A.card - X.card + X.card) + X.card) := by ring
      _ = (-1 : R) ^ (A.card + X.card) := by rw [Nat.sub_add_cancel hcard]
  rw [sum_congr rfl hterm]
  exact sum_powerset_filter_neg_one_pow_add hYA

/-- **Predicate-filtered subset-inclusion Möbius inversion**: for any decidable predicate `P` on
`Finset α`, any `R`-module-valued function `Φ : Finset α → E`, and any `A : Finset α` satisfying
`P A`, alternating inclusion sums recover `Φ A` from downward cumulative sums over `P`. -/
theorem sum_powerset_mobius_inversion_filter {α E R : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] (P : Finset α → Prop) [DecidablePred P]
    (Φ : Finset α → E) {A : Finset α} (hA : P A) :
    ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • (∑ Y ∈ X.powerset with P Y, Φ Y) = Φ A := by
  classical
  have hswap : ∀ X ∈ A.powerset,
      (-1 : R) ^ (A.card + X.card) • (∑ Y ∈ X.powerset with P Y, Φ Y) =
        ∑ Y ∈ A.powerset with P Y,
          if Y ⊆ X then (-1 : R) ^ (A.card + X.card) • Φ Y else 0 := fun X hX ↦ by
    rw [smul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext Y
    simp only [mem_filter, mem_powerset]
    exact ⟨fun ⟨hYX, hPY⟩ ↦ ⟨⟨hYX.trans (mem_powerset.1 hX), hPY⟩, hYX⟩,
      fun ⟨⟨_, hPY⟩, hYX⟩ ↦ ⟨hYX, hPY⟩⟩
  rw [sum_congr rfl hswap, sum_comm]
  have hinner : ∀ Y ∈ A.powerset.filter P,
      (∑ X ∈ A.powerset, if Y ⊆ X then (-1 : R) ^ (A.card + X.card) • Φ Y else 0) =
        if Y = A then Φ Y else 0 := fun Y hY ↦ by
    rw [← sum_filter, ← sum_smul,
      sum_powerset_filter_neg_one_pow_add (mem_powerset.1 (mem_filter.1 hY).1)]
    split_ifs <;> simp
  rw [sum_congr rfl hinner, sum_congr rfl fun Y _ ↦ if_congr eq_comm rfl rfl]
  exact sum_ite_eq_of_mem (A.powerset.filter P) A Φ
    (mem_filter.2 ⟨mem_powerset.2 Subset.rfl, hA⟩)

/-- **Unfiltered subset-inclusion Möbius inversion**: for any `R`-module-valued function
`Φ : Finset α → E` and any `A : Finset α`, alternating inclusion sums recover `Φ A` from the
downward cumulative sums `∑ Y ∈ X.powerset, Φ Y`. -/
theorem sum_powerset_mobius_inversion {α E R : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] (Φ : Finset α → E) (A : Finset α) :
    ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • (∑ Y ∈ X.powerset, Φ Y) = Φ A := by
  classical
  simpa using sum_powerset_mobius_inversion_filter (R := R) (fun _ ↦ True) Φ (A := A) trivial

/-- **Bidirectional subset-inclusion Möbius transform equivalence**: `Ψ` is the downward powerset
cumulative sum of `Φ` everywhere if and only if `Φ` is the alternating powerset transform of `Ψ`
everywhere. -/
theorem sum_powerset_mobius_iff {α E R : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] (Φ Ψ : Finset α → E) :
    (∀ A, Ψ A = ∑ Y ∈ A.powerset, Φ Y) ↔
      (∀ A, Φ A = ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • Ψ X) := by
  classical
  refine ⟨fun hΨ A ↦ ?_, fun hΦ A ↦ ?_⟩
  · simp_rw [hΨ]
    exact (sum_powerset_mobius_inversion (R := R) Φ A).symm
  · have hswap : ∀ X ∈ A.powerset,
        (∑ Z ∈ X.powerset, (-1 : R) ^ (X.card + Z.card) • Ψ Z) =
          ∑ Z ∈ A.powerset, if Z ⊆ X then (-1 : R) ^ (X.card + Z.card) • Ψ Z else 0 :=
        fun X hX ↦ by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext Z
      simp only [mem_filter, mem_powerset]
      exact ⟨fun hZX ↦ ⟨hZX.trans (mem_powerset.1 hX), hZX⟩, fun ⟨_, hZX⟩ ↦ hZX⟩
    have hcol : ∀ Z ∈ A.powerset,
        (∑ X ∈ A.powerset with Z ⊆ X, (-1 : R) ^ (X.card + Z.card)) =
          if Z = A then (1 : R) else 0 := fun Z hZ ↦ by
      have hterm : ∀ X ∈ A.powerset.filter (fun X ↦ Z ⊆ X),
          (-1 : R) ^ (X.card + Z.card) = (-1 : R) ^ Z.card * (-1 : R) ^ X.card := fun X _ ↦ by
        rw [add_comm, pow_add]
      rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_filter_neg_one_pow (mem_powerset.1 hZ)]
      split_ifs with hZA
      · subst hZA; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      · ring
    calc
      Ψ A = ∑ Z ∈ A.powerset, (if Z = A then (1 : R) else 0) • Ψ Z := by
            have h := sum_ite_eq_of_mem A.powerset A Ψ (mem_powerset.2 Subset.rfl)
            rw [← h]
            refine sum_congr rfl fun Z _ ↦ ?_
            by_cases hZA : Z = A
            · subst hZA; simp
            · have hAZ : A ≠ Z := Ne.symm hZA
              simp [hZA, hAZ]
      _ = ∑ Z ∈ A.powerset,
            (∑ X ∈ A.powerset with Z ⊆ X, (-1 : R) ^ (X.card + Z.card)) • Ψ Z := by
            refine sum_congr rfl fun Z hZ ↦ ?_
            rw [hcol Z hZ]
      _ = ∑ Z ∈ A.powerset,
            ∑ X ∈ A.powerset, if Z ⊆ X then (-1 : R) ^ (X.card + Z.card) • Ψ Z else 0 := by
            refine sum_congr rfl fun Z _ ↦ ?_
            rw [sum_smul, ← sum_filter]
      _ = ∑ X ∈ A.powerset,
            ∑ Z ∈ A.powerset, if Z ⊆ X then (-1 : R) ^ (X.card + Z.card) • Ψ Z else 0 :=
            sum_comm
      _ = ∑ X ∈ A.powerset, ∑ Z ∈ X.powerset, (-1 : R) ^ (X.card + Z.card) • Ψ Z := by
            refine sum_congr rfl fun X hX ↦ (hswap X hX).symm
      _ = ∑ X ∈ A.powerset, Φ X := by
            refine sum_congr rfl fun X _ ↦ (hΦ X).symm

end Finset

/-! ### 2. Set-union difference operators (`Set.diffOp` and `Set.iterDiffOp`) -/

namespace Set

/-- First-order set-union difference operator `(diffOp U φ) A = φ (A ∪ U) - φ A`. -/
def diffOp {α E : Type*} [Sub E] (U : Set α) (φ : Set α → E) (A : Set α) : E :=
  φ (A ∪ U) - φ A

/-- Function-level unfolding of `Set.diffOp`. -/
theorem diffOp_def {α E : Type*} [Sub E] (U : Set α) (φ : Set α → E) :
    diffOp U φ = fun A ↦ φ (A ∪ U) - φ A := rfl

/-- Pointwise evaluation of `Set.diffOp`. -/
@[simp, grind =]
theorem diffOp_apply {α E : Type*} [Sub E] (U : Set α) (φ : Set α → E) (A : Set α) :
    diffOp U φ A = φ (A ∪ U) - φ A := rfl

/-- Recursive `n`-fold iterated set-union difference operator along `U : Fin n → Set α`. -/
def iterDiffOp {α E : Type*} [Sub E] : {n : ℕ} → (Fin n → Set α) → (Set α → E) → Set α → E
  | 0, _, φ, A => φ A
  | _ + 1, U, φ, A => diffOp (U 0) (iterDiffOp (Fin.tail U) φ) A

/-- Zero-step evaluation of `Set.iterDiffOp`. -/
@[simp, grind =]
theorem iterDiffOp_zero {α E : Type*} [Sub E] (U : Fin 0 → Set α) (φ : Set α → E) (A : Set α) :
    iterDiffOp U φ A = φ A := rfl

/-- Successor-step evaluation of `Set.iterDiffOp` peeling off `U 0` via `Set.diffOp`. -/
@[simp, grind =]
theorem iterDiffOp_succ {α E : Type*} [Sub E] {n : ℕ} (U : Fin (n + 1) → Set α)
    (φ : Set α → E) (A : Set α) :
    iterDiffOp U φ A = diffOp (U 0) (iterDiffOp (Fin.tail U) φ) A := rfl

/-- Prepending `U₀` via `Fin.cons` applies `Set.diffOp U₀` outside `Set.iterDiffOp U`. -/
theorem iterDiffOp_cons {α E : Type*} [Sub E] {n : ℕ} (U₀ : Set α) (U : Fin n → Set α)
    (φ : Set α → E) (A : Set α) :
    iterDiffOp (Fin.cons U₀ U) φ A = diffOp U₀ (iterDiffOp U φ) A := by
  simp [iterDiffOp_succ]

/-- Any subtraction-preserving map commutes with `Set.diffOp`. -/
theorem map_diffOp {α E F : Type*} [Sub E] [Sub F] (f : E → F)
    (hf : ∀ x y, f (x - y) = f x - f y) (U : Set α) (φ : Set α → E) (A : Set α) :
    f (diffOp U φ A) = diffOp U (fun K ↦ f (φ K)) A := by
  simp only [diffOp_apply, hf]

/-- Any subtraction-preserving map commutes with `Set.iterDiffOp`. -/
theorem map_iterDiffOp {α E F : Type*} [Sub E] [Sub F] (f : E → F)
    (hf : ∀ x y, f (x - y) = f x - f y) {n : ℕ} (U : Fin n → Set α) (φ : Set α → E)
    (A : Set α) :
    f (iterDiffOp U φ A) = iterDiffOp U (fun K ↦ f (φ K)) A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
      simp only [iterDiffOp_succ, diffOp_apply, hf]
      rw [ih (Fin.tail U) (A ∪ U 0), ih (Fin.tail U) A]

/-- Taking the set-union difference along `∅` yields `0`. -/
theorem diffOp_empty {α E : Type*} [AddCommGroup E] (φ : Set α → E) (A : Set α) :
    diffOp ∅ φ A = 0 := by
  simp [diffOp_apply]

/-- Successive set-union difference operators `Set.diffOp U` and `Set.diffOp V` commute. -/
theorem diffOp_comm {α E : Type*} [AddCommGroup E] (U V : Set α) (φ : Set α → E) (A : Set α) :
    diffOp U (diffOp V φ) A = diffOp V (diffOp U φ) A := by
  simp only [diffOp_apply, union_right_comm A V U]
  abel

/-- Applying `Set.diffOp U` twice negates `Set.diffOp U`. -/
theorem diffOp_sub_self {α E : Type*} [AddCommGroup E] (U : Set α) (φ : Set α → E) (A : Set α) :
    diffOp U (diffOp U φ) A = -diffOp U φ A := by
  simp only [diffOp_apply, union_assoc, union_self]
  abel

/-- Additivity of `Set.iterDiffOp` in the set function `φ`. -/
theorem iterDiffOp_add {α E : Type*} [AddCommGroup E] {n : ℕ} (U : Fin n → Set α)
    (φ ψ : Set α → E) (A : Set α) :
    iterDiffOp U (fun K ↦ φ K + ψ K) A = iterDiffOp U φ A + iterDiffOp U ψ A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
      simp only [iterDiffOp_succ, diffOp_apply]
      rw [ih (Fin.tail U) (A ∪ U 0), ih (Fin.tail U) A]
      abel

/-- Subtractivity of `Set.iterDiffOp` in the set function `φ`. -/
theorem iterDiffOp_sub {α E : Type*} [AddCommGroup E] {n : ℕ} (U : Fin n → Set α)
    (φ ψ : Set α → E) (A : Set α) :
    iterDiffOp U (fun K ↦ φ K - ψ K) A = iterDiffOp U φ A - iterDiffOp U ψ A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
      simp only [iterDiffOp_succ, diffOp_apply]
      rw [ih (Fin.tail U) (A ∪ U 0), ih (Fin.tail U) A]
      abel

/-- Negation equivariance of `Set.iterDiffOp` in the set function `φ`. -/
theorem iterDiffOp_neg {α E : Type*} [AddCommGroup E] {n : ℕ} (U : Fin n → Set α)
    (φ : Set α → E) (A : Set α) :
    iterDiffOp U (fun K ↦ -φ K) A = -iterDiffOp U φ A :=
  (map_iterDiffOp (-·) (fun _ _ ↦ by abel) U φ A).symm

/-- Scalar-multiplication equivariance of `Set.iterDiffOp` in an `R`-module. -/
theorem iterDiffOp_smul {α E R : Type*} [Ring R] [AddCommGroup E] [Module R E] {n : ℕ}
    (r : R) (U : Fin n → Set α) (φ : Set α → E) (A : Set α) :
    iterDiffOp U (fun K ↦ r • φ K) A = r • iterDiffOp U φ A :=
  (map_iterDiffOp (r • ·) (smul_sub r) U φ A).symm

/-- **Alternating-sum expansion of `Set.iterDiffOp`**: in any `R`-module over a commutative ring,
`iterDiffOp U φ A` expands as the alternating sum over all subsets `J ⊆ Finset.univ` of
`(-1) ^ (n + J.card) • φ (A ∪ ⋃ i ∈ J, U i)`. -/
theorem iterDiffOp_eq_sum_powerset {α E R : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {n : ℕ} (U : Fin n → Set α) (φ : Set α → E) (A : Set α) :
    iterDiffOp U φ A =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : R) ^ (n + J.card) • φ (A ∪ ⋃ i ∈ J, U i) := by
  classical
  induction n generalizing A with
  | zero =>
      simp
  | succ n ih =>
      have hrec := iterDiffOp_succ U φ A
      rw [diffOp_apply, ih (Fin.tail U) (A ∪ U 0), ih (Fin.tail U) A] at hrec
      let s : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).image Fin.succ
      have h0 : (0 : Fin (n + 1)) ∉ s := by
        simp [s]
      have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert 0 s := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff, s]
        simpa [eq_comm] using Fin.eq_zero_or_eq_succ i
      rw [huniv, Finset.sum_powerset_insert h0]
      have hs_pow : s.powerset =
          (Finset.univ : Finset (Fin n)).powerset.image (Finset.image Fin.succ) :=
        Finset.powerset_image
      have hinj : Set.InjOn (Finset.image (Fin.succ : Fin n → Fin (n + 1)))
          (Finset.univ : Finset (Fin n)).powerset :=
        (Finset.image_injective (Fin.succ_injective n)).injOn
      rw [hs_pow, Finset.sum_image hinj, Finset.sum_image hinj, hrec, sub_eq_add_neg, add_comm,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun K _ ↦ ?_
        have hcard : (K.image (Fin.succ : Fin n → Fin (n + 1))).card = K.card :=
          Finset.card_image_of_injective K (Fin.succ_injective n)
        have hunion : (⋃ i ∈ K.image (Fin.succ : Fin n → Fin (n + 1)), U i) =
            ⋃ i ∈ K, Fin.tail U i := by
          ext x
          simp [Fin.tail]
        have hsign : (-1 : R) ^ (n + 1 + K.card) = -(-1 : R) ^ (n + K.card) := by
          rw [show n + 1 + K.card = (n + K.card) + 1 by omega, pow_succ, mul_neg_one]
        rw [hcard, hunion, hsign, neg_smul]
      · refine Finset.sum_congr rfl fun K _ ↦ ?_
        have h0K : (0 : Fin (n + 1)) ∉ K.image (Fin.succ : Fin n → Fin (n + 1)) := by
          simp
        have hcard : (insert (0 : Fin (n + 1)) (K.image Fin.succ)).card = K.card + 1 := by
          rw [Finset.card_insert_of_notMem h0K,
            Finset.card_image_of_injective K (Fin.succ_injective n)]
        have hunion :
            A ∪ (⋃ i ∈ insert (0 : Fin (n + 1)) (K.image (Fin.succ : Fin n → Fin (n + 1))), U i) =
              (A ∪ U 0) ∪ ⋃ i ∈ K, Fin.tail U i := by
          ext x
          simp [Fin.tail, or_assoc]
        have hsign : (-1 : R) ^ (n + 1 + (K.card + 1)) = (-1 : R) ^ (n + K.card) := by
          rw [show n + 1 + (K.card + 1) = (n + K.card) + 2 by omega, pow_add, neg_one_sq,
            mul_one]
        rw [hcard, hunion, hsign]

/-- **Absorption vanishing**: if `U i ⊆ A` for some index `i`, then `Set.iterDiffOp U φ A = 0`. -/
theorem iterDiffOp_eq_zero_of_exists_subset {α E : Type*} [AddCommGroup E] {n : ℕ}
    (U : Fin n → Set α) (φ : Set α → E) {A : Set α} (hsub : ∃ i, U i ⊆ A) :
    iterDiffOp U φ A = 0 := by
  induction n generalizing A with
  | zero =>
      obtain ⟨i, _⟩ := hsub
      exact Fin.elim0 i
  | succ n ih =>
      rw [iterDiffOp_succ, diffOp_apply]
      obtain ⟨i, hi⟩ := hsub
      cases i using Fin.cases with
      | zero =>
          rw [union_eq_self_of_subset_right hi, sub_self]
      | succ k =>
          have h1 : iterDiffOp (Fin.tail U) φ (A ∪ U 0) = 0 :=
            ih (Fin.tail U) ⟨k, hi.trans subset_union_left⟩
          have h2 : iterDiffOp (Fin.tail U) φ A = 0 :=
            ih (Fin.tail U) ⟨k, hi⟩
          rw [h1, h2, sub_zero]

end Set

/-! ### 3. Hit--miss filters and measure-theoretic inclusion--exclusion -/

namespace Set

/-- Hit--miss filter set `{ω | Disjoint (g ω) E ∧ ∀ i, (g ω ∩ G i).Nonempty}` of points `ω`
whose image `g ω` misses `E` and hits every `G i`. -/
def hitMissFilter {Ω α : Type*} (g : Ω → Set α) (E : Set α) {n : ℕ} (G : Fin n → Set α) :
    Set Ω :=
  {ω | Disjoint (g ω) E ∧ ∀ i, (g ω ∩ G i).Nonempty}

/-- Set-comprehension unfolding of `Set.hitMissFilter`. -/
theorem hitMissFilter_def {Ω α : Type*} (g : Ω → Set α) (E : Set α) {n : ℕ}
    (G : Fin n → Set α) :
    hitMissFilter g E G = {ω | Disjoint (g ω) E ∧ ∀ i, (g ω ∩ G i).Nonempty} := rfl

/-- Membership characterization of `Set.hitMissFilter`. -/
@[simp, grind =]
theorem mem_hitMissFilter_iff {Ω α : Type*} (g : Ω → Set α) (E : Set α) {n : ℕ}
    (G : Fin n → Set α) (ω : Ω) :
    ω ∈ hitMissFilter g E G ↔ Disjoint (g ω) E ∧ ∀ i, (g ω ∩ G i).Nonempty := Iff.rfl

/-- With an empty tuple of hit sets, `Set.hitMissFilter g E G` reduces to the pure miss event
`{ω | Disjoint (g ω) E}`. -/
@[simp]
theorem hitMissFilter_zero {Ω α : Type*} (g : Ω → Set α) (E : Set α) (G : Fin 0 → Set α) :
    hitMissFilter g E G = {ω | Disjoint (g ω) E} := by
  ext ω
  simp

/-- Expresses `Set.hitMissFilter g F U` as the pure miss event for `F` minus the union of pure
miss events for the hit sets `U i`. -/
theorem hitMissFilter_eq_sdiff_iUnion {Ω α : Type*} (g : Ω → Set α) (F : Set α) {n : ℕ}
    (U : Fin n → Set α) :
    hitMissFilter g F U =
      hitMissFilter g F Fin.elim0 \ ⋃ i, hitMissFilter g (U i) Fin.elim0 := by
  ext ω
  simp only [mem_hitMissFilter_iff, mem_sdiff, mem_iUnion, not_exists,
    ← not_disjoint_iff_nonempty_inter]
  exact and_congr ⟨fun h ↦ ⟨h, fun i ↦ Fin.elim0 i⟩, fun h ↦ h.1⟩
    (forall_congr' fun _ ↦ ⟨fun h hi ↦ h hi.1, fun h hi ↦ h ⟨hi, fun j ↦ Fin.elim0 j⟩⟩)

/-- Adjoining `U₀` to the miss set `F` shrinks `Set.hitMissFilter`. -/
theorem hitMissFilter_union_subset {Ω α : Type*} (g : Ω → Set α) (F U₀ : Set α) {n : ℕ}
    (U' : Fin n → Set α) :
    hitMissFilter g (F ∪ U₀) U' ⊆ hitMissFilter g F U' := by
  intro ω hω
  rw [mem_hitMissFilter_iff] at hω ⊢
  exact ⟨hω.1.mono_right subset_union_left, hω.2⟩

/-- Prepending `U₀` to the hit tuple `U'` removes `Set.hitMissFilter g (F ∪ U₀) U'` from
`Set.hitMissFilter g F U'`. -/
theorem hitMissFilter_cons_eq_sdiff {Ω α : Type*} (g : Ω → Set α) (F U₀ : Set α) {n : ℕ}
    (U' : Fin n → Set α) :
    hitMissFilter g F (Fin.cons U₀ U') =
      hitMissFilter g F U' \ hitMissFilter g (F ∪ U₀) U' := by
  ext ω
  simp only [mem_hitMissFilter_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_sdiff,
    disjoint_union_right]
  rw [← not_disjoint_iff_nonempty_inter]
  tauto

end Set

namespace MeasureTheory

/-- Measurability of `Set.hitMissFilter g F U` when `F` and every `U i` belong to a family `𝒦`
on which `{ω | Disjoint (g ω) K}` is measurable. -/
theorem measurableSet_hitMissFilter {Ω α : Type*} [MeasurableSpace Ω] (g : Ω → Set α)
    (𝒦 : Set (Set α))
    (h𝒦_meas : ∀ ⦃K : Set α⦄, K ∈ 𝒦 → MeasurableSet {ω : Ω | Disjoint (g ω) K})
    {F : Set α} (hF : F ∈ 𝒦) {n : ℕ} {U : Fin n → Set α} (hU : ∀ i, U i ∈ 𝒦) :
    MeasurableSet (Set.hitMissFilter g F U) := by
  rw [Set.hitMissFilter_eq_sdiff_iUnion]
  simp only [Set.hitMissFilter_zero]
  exact (h𝒦_meas hF).diff (MeasurableSet.iUnion fun i ↦ h𝒦_meas (hU i))

/-- **Hit--miss measure inclusion--exclusion via iterated difference operators**: for any finite
measure `μ` and union-closed family `𝒦` on which `{ω | Disjoint (g ω) K}` is measurable, the
real measure of `Set.hitMissFilter g F U` equals `(-1) ^ n` times the iterated difference
operator `Set.iterDiffOp U` applied at `F` to `K ↦ μ.real {ω | Disjoint (g ω) K}`. -/
theorem measureReal_hitMissFilter_eq_iterDiffOp {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → Set α) (𝒦 : Set (Set α))
    (h𝒦_union : ∀ ⦃A B : Set α⦄, A ∈ 𝒦 → B ∈ 𝒦 → A ∪ B ∈ 𝒦)
    (h𝒦_meas : ∀ ⦃K : Set α⦄, K ∈ 𝒦 → MeasurableSet {ω : Ω | Disjoint (g ω) K})
    {F : Set α} (hF : F ∈ 𝒦) {n : ℕ} {U : Fin n → Set α} (hU : ∀ i, U i ∈ 𝒦) :
    μ.real (Set.hitMissFilter g F U) =
      (-1 : ℝ) ^ n * Set.iterDiffOp U (fun K ↦ μ.real {ω : Ω | Disjoint (g ω) K}) F := by
  induction n generalizing F with
  | zero =>
      simp [Set.hitMissFilter_zero]
  | succ n ih =>
      have hU0 : U 0 ∈ 𝒦 := hU 0
      have hFU0 : F ∪ U 0 ∈ 𝒦 := h𝒦_union hF hU0
      have htail : ∀ i : Fin n, Fin.tail U i ∈ 𝒦 := fun i ↦ hU i.succ
      have hcons : Set.hitMissFilter g F U =
          Set.hitMissFilter g F (Fin.tail U) \ Set.hitMissFilter g (F ∪ U 0) (Fin.tail U) := by
        conv_lhs => rw [← Fin.cons_self_tail U]
        exact Set.hitMissFilter_cons_eq_sdiff g F (U 0) (Fin.tail U)
      have hsub : Set.hitMissFilter g (F ∪ U 0) (Fin.tail U) ⊆
          Set.hitMissFilter g F (Fin.tail U) :=
        Set.hitMissFilter_union_subset g F (U 0) (Fin.tail U)
      have hmeas : MeasurableSet (Set.hitMissFilter g (F ∪ U 0) (Fin.tail U)) :=
        measurableSet_hitMissFilter g 𝒦 h𝒦_meas hFU0 htail
      rw [hcons, measureReal_sdiff hsub hmeas (measure_ne_top μ _),
        ih hF htail, ih hFU0 htail]
      simp only [Set.iterDiffOp_succ, Set.diffOp_apply]
      ring

/-- Complex-cast version of `MeasureTheory.measureReal_hitMissFilter_eq_iterDiffOp` in `ℂ`. -/
theorem ofReal_measureReal_hitMissFilter_eq_iterDiffOp {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → Set α) (𝒦 : Set (Set α))
    (h𝒦_union : ∀ ⦃A B : Set α⦄, A ∈ 𝒦 → B ∈ 𝒦 → A ∪ B ∈ 𝒦)
    (h𝒦_meas : ∀ ⦃K : Set α⦄, K ∈ 𝒦 → MeasurableSet {ω : Ω | Disjoint (g ω) K})
    {F : Set α} (hF : F ∈ 𝒦) {n : ℕ} {U : Fin n → Set α} (hU : ∀ i, U i ∈ 𝒦) :
    ((μ.real (Set.hitMissFilter g F U) : ℝ) : ℂ) =
      (-1 : ℂ) ^ n *
        Set.iterDiffOp U (fun K ↦ ((μ.real {ω : Ω | Disjoint (g ω) K} : ℝ) : ℂ)) F := by
  rw [measureReal_hitMissFilter_eq_iterDiffOp μ g 𝒦 h𝒦_union h𝒦_meas hF hU]
  push_cast
  rw [Set.map_iterDiffOp Complex.ofReal Complex.ofReal_sub]

/-- **Alternating-sum inclusion--exclusion formula for `Set.hitMissFilter`**: expands
`μ.real (Set.hitMissFilter g F U)` directly as an alternating sum over all subcollections
`J ⊆ Finset.univ` of avoidance measures `μ.real {ω | Disjoint (g ω) (F ∪ ⋃ i ∈ J, U i)}`. -/
theorem measureReal_hitMissFilter_eq_sum_powerset {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → Set α) (𝒦 : Set (Set α))
    (h𝒦_union : ∀ ⦃A B : Set α⦄, A ∈ 𝒦 → B ∈ 𝒦 → A ∪ B ∈ 𝒦)
    (h𝒦_meas : ∀ ⦃K : Set α⦄, K ∈ 𝒦 → MeasurableSet {ω : Ω | Disjoint (g ω) K})
    {F : Set α} (hF : F ∈ 𝒦) {n : ℕ} {U : Fin n → Set α} (hU : ∀ i, U i ∈ 𝒦) :
    μ.real (Set.hitMissFilter g F U) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℝ) ^ J.card * μ.real {ω : Ω | Disjoint (g ω) (F ∪ ⋃ i ∈ J, U i)} := by
  rw [measureReal_hitMissFilter_eq_iterDiffOp μ g 𝒦 h𝒦_union h𝒦_meas hF hU,
    Set.iterDiffOp_eq_sum_powerset (R := ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, ← pow_add]
  have hsign : (-1 : ℝ) ^ (n + (n + J.card)) = (-1 : ℝ) ^ J.card := by
    rw [show n + (n + J.card) = J.card + 2 * n by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  rw [hsign]

end MeasureTheory

/-! ### 4. Concrete non-vacuity and benchmark witnesses -/

namespace Finset

/-- Concrete benchmark witness for `Finset.sum_powerset_mobius_inversion` on `Finset (Fin 2)`. -/
theorem sum_powerset_mobius_inversion_fin2_witness :
    ∑ X ∈ (Finset.univ : Finset (Fin 2)).powerset,
      (-1 : ℤ) ^ ((Finset.univ : Finset (Fin 2)).card + X.card) •
        (∑ Y ∈ X.powerset, (2 : ℤ) ^ Y.card) = (4 : ℤ) := by
  have h := sum_powerset_mobius_inversion (R := ℤ)
    (fun Y : Finset (Fin 2) ↦ (2 : ℤ) ^ Y.card) Finset.univ
  simpa using h

end Finset

namespace MeasureTheory

/-- Concrete two-point counting-measure witness verifying
`MeasureTheory.measureReal_hitMissFilter_eq_iterDiffOp` on non-trivial avoidance sets. -/
theorem hitMissFilter_twoPoint_witness :
    let g : Fin 2 → Set (Fin 2) := fun ω ↦ if ω = 0 then {0} else {0, 1}
    let U : Fin 2 → Set (Fin 2) := ![{0}, {1}]
    (Measure.count).real (Set.hitMissFilter g ∅ U) = 1 ∧
      (-1 : ℝ) ^ 2 *
        Set.iterDiffOp U (fun K ↦ (Measure.count).real {ω : Fin 2 | Disjoint (g ω) K}) ∅ = 1 := by
  intro g U
  have hfilter : Set.hitMissFilter g ∅ U = ({1} : Set (Fin 2)) := by
    ext ω
    fin_cases ω <;> simp [g, U]
  have hmeas : (Measure.count).real (Set.hitMissFilter g ∅ U) = 1 := by
    rw [hfilter]
    simp [Measure.real]
  have hthm := measureReal_hitMissFilter_eq_iterDiffOp Measure.count g Set.univ
    (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ MeasurableSet.of_discrete)
    (F := ∅) trivial (U := U) (fun _ ↦ trivial)
  exact ⟨hmeas, hthm.symm.trans hmeas⟩

end MeasureTheory
