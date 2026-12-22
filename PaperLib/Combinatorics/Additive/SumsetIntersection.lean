module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Iterated Product Sets, Maximal Nonbases, and Sumset Intersections

This module develops the general theory of `h`-fold iterated product sets and sumsets of nested
families of subsets, covering finite-representation criteria, full-semigroup bases and maximal
nonbases, asymptotically strictly decreasing sequences, compact Hausdorff continuity, and Lebesgue /
Borel measure continuity:

1. **Nonempty tuple products and `h`-fold product sets / sumsets (`Set.tupleMul`, `Set.tupleAdd`,
   `Set.iterMul`, `Set.iterAdd`)**: Recursive left-associated products of nonempty tuples
   `f : Fin h → M` (`h : ℕ+`) and `h`-fold pointwise product sets `iterMul h A` (additive
   `iterAdd h A`), avoiding zero-fold ambiguity, together with monotonicity, associativity
   (`iterMul_add`), finite-product/sum identifications, continuity of `tupleMul`, and compactness
   preservation (`IsCompact.iterMul`).
2. **Extended representation sets and counts (`Set.iterMulRepSet`, `Set.iterMulRepCount`)**:
   The solution fiber `{f : Fin h → M | (∀ i, f i ∈ A) ∧ tupleMul f = x}` and its `ℕ∞`-valued
   cardinality `iterMulRepCount A h x`, bridging zero/positive counts with membership in
   `iterMul h A`, finiteness (`< ⊤`), and exact singleton representation at order `1`.
3. **Full-semigroup bases, nonbases, and maximal nonbases (`Set.IsProdsetBasisOfOrder`,
   `Set.IsProdsetBasis`, `Set.IsMaximalProdsetNonbasis`)**: Order-`h` bases (`iterMul h A = univ`),
   inclusion-maximal nonbases, `Maximal` and single-element insertion characterizations, and order
   monotonicity `h₀ ≤ h` whenever a two-sided identity exists (`mono_order_of_exists_id` and
   `mono_order`).
4. **Asymptotically strictly decreasing sequences (`Filter.IsAsympStrictAnti`) and infinite
   complements**: Equivalence of `Antitone f ∧ ∃ᶠ q in atTop, f q ≠ f (q + 1)` with cofinal
   strict drops, infinite drop indices, infinite range, and non-stabilization; extraction of
   strictly decreasing subsequences; strict intersection inclusions `⋂ r, A r ⊂ A q`; ambient
   infinitude; and exact equivalence between `Aᶜ.Infinite` and representation of `A` as a strictly
   decreasing `ℕ+`-indexed intersection.
5. **Sumset / product-set intersection theorems**: Exact commutation
   `iterMul h (⋂ q, A_q q) = ⋂ q, iterMul h (A_q q)` under finite ambient representations
   (`Set.iterMul_iInter_eq_of_finite_rep`, `Set.iterMul_iInter_eq_of_repCount_lt_top`), when the
   intersection is a basis (`Set.IsProdsetBasisOfOrder.iterMul_iInter_eq*`), or for decreasing
   compact subsets of a Hausdorff topological magma (`Set.iterMul_iInter_eq_of_isCompact`) together
   with measure convergence (`MeasureTheory.measure_iterMul_iInter_eq_of_isCompact`), contrasted
   with failure `iterMul h A ≠ ⋂ q, iterMul h (A_q q)` for maximal nonbases approximated by
   asymptotically strictly decreasing supersets
   (`Set.IsMaximalProdsetNonbasis.iterMul_ne_iInter_iterMul`).
6. **Positive and sharpness witnesses (under standard Lean axioms)**: Positive compact-interval and
   Lebesgue-measure
   witness on `[0, 1 + 1 / q] ⊆ ℝ`, positive finite-representation witness on `ℕ`, non-Hausdorff
   sharpness witness on `(ℤ, ⊤)` showing `[T2Space M]` is essential, infinite-representation
   sharpness witness on `(ℤ, +)` showing finite representation is essential, and maximal nonbasis
   witness `2ℤ ⊆ ℤ` with infinite complement.

## Main declarations

* `Set.tupleMul`, `Set.tupleAdd`, `Set.iterMul`, `Set.iterAdd`: left-associated tuple
  products/sums and `h`-fold product sets/sumsets for `h : ℕ+`.
* `Set.iterMulRepSet`, `Set.iterAddRepSet`, `Set.iterMulRepCount`, `Set.iterAddRepCount`:
  `h`-fold representation sets and `ℕ∞`-valued representation counts.
* `Set.IsProdsetBasisOfOrder`, `Set.IsSumsetBasisOfOrder`, `Set.IsProdsetBasis`,
  `Set.IsSumsetBasis`, `Set.IsMaximalProdsetNonbasis`, `Set.IsMaximalSumsetNonbasis`:
  full-semigroup bases and maximal nonbases.
* `Filter.IsAsympStrictAnti`, `Set.exists_strictAnti_iInter_eq_iff_infinite_compl`:
  asymptotically strictly decreasing sequences and infinite-complement intersection.
* `Set.iterMul_iInter_eq_of_finite_rep`, `Set.iterMul_iInter_eq_of_repCount_lt_top`,
  `Set.IsProdsetBasisOfOrder.iterMul_iInter_eq`,
  `Set.IsProdsetBasisOfOrder.iterMul_iInter_eq_of_exists_id`,
  `Set.IsProdsetBasisOfOrder.iterMul_iInter_eq_of_monoid`,
  `Set.IsMaximalProdsetNonbasis.iterMul_ne_iInter_iterMul`,
  `Set.iterMul_iInter_eq_of_isCompact`, `MeasureTheory.measure_iterMul_iInter_eq_of_isCompact`:
  sumset/product-set intersection equalities, non-commutation at maximal nonbases, and measure
  convergence.
* `MeasureTheory.volume_iterAdd_iInter_Icc_zero_witness`, `Set.finite_iterAddRepSet_univ_nat`,
  `Set.iterAdd_iInter_eq_nat`, `Set.exists_antitone_isCompact_top_iterAdd_iInter_ne`,
  `Set.exists_antitone_infinite_rep_iterAdd_iInter_ne`,
  `Set.isMaximalSumsetNonbasis_even_int`: concrete standard Lean axioms positive and sharpness
  witnesses.

## References

* Melvyn B. Nathanson, *Intersections of sumsets in additive number theory*, arXiv:2512.23574
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

namespace Set

/-! ### 1. Nonempty Tuple Products/Sums and `h`-Fold Product Sets / Sumsets -/

section TupleAndIterMul

variable {M : Type*} [Mul M]

/-- Left-associated product `((f 0 * f 1) * ... ) * f (h - 1)` of a nonempty tuple `f : Fin h → M`
(`h : ℕ+`) in an arbitrary multiplicative magma. -/
@[to_additive
/-- Left-associated sum `((f 0 + f 1) + ... ) + f (h - 1)` of a nonempty tuple `f : Fin h → M`
(`h : ℕ+`) in an arbitrary additive magma. -/]
def tupleMul {h : ℕ+} (f : Fin h → M) : M :=
  PNat.recOn (p := fun k : ℕ+ ↦ (Fin k → M) → M) h (fun g ↦ g ⟨0, Nat.zero_lt_one⟩)
    (fun k ih g ↦
      ih (fun i ↦ g (Fin.cast (PNat.add_coe k 1).symm i.castSucc)) *
        g (Fin.cast (PNat.add_coe k 1).symm (Fin.last k))) f

/-- Definitional unfolding of `Set.tupleMul`. -/
@[to_additive /-- Definitional unfolding of `Set.tupleAdd`. -/]
theorem tupleMul_def {h : ℕ+} (f : Fin h → M) :
    tupleMul f =
      PNat.recOn (p := fun k : ℕ+ ↦ (Fin k → M) → M) h (fun g ↦ g ⟨0, Nat.zero_lt_one⟩)
        (fun k ih g ↦
          ih (fun i ↦ g (Fin.cast (PNat.add_coe k 1).symm i.castSucc)) *
            g (Fin.cast (PNat.add_coe k 1).symm (Fin.last k))) f :=
  rfl

/-- Base case of `Set.tupleMul` at length `1`. -/
@[to_additive (attr := simp, grind =) tupleAdd_one
/-- Base case of `Set.tupleAdd` at length `1`. -/]
theorem tupleMul_one (f : Fin (1 : ℕ+) → M) :
    tupleMul (h := 1) f = f ⟨0, Nat.zero_lt_one⟩ :=
  rfl

/-- Recursive left-associated step for `Set.tupleMul` at length `h + 1`. -/
@[to_additive (attr := simp, grind =)
/-- Recursive left-associated step for `Set.tupleAdd` at length `h + 1`. -/]
theorem tupleMul_succ {h : ℕ+} (f : Fin ↑(h + 1) → M) :
    tupleMul (h := h + 1) f =
      tupleMul (h := h) (fun i ↦ f (Fin.cast (PNat.add_coe h 1).symm i.castSucc)) *
        f (Fin.cast (PNat.add_coe h 1).symm (Fin.last h)) :=
  congrFun (PNat.recOn_succ (p := fun k : ℕ+ ↦ (Fin k → M) → M) h _ _) f

/-- In a commutative monoid, `Set.tupleMul f` agrees with the unordered finite product
`∏ i, f i`. -/
@[to_additive
/-- In an additive commutative monoid, `Set.tupleAdd f` agrees with the finite sum `∑ i, f i`. -/]
theorem tupleMul_eq_prod {N : Type*} [CommMonoid N] {h : ℕ+} (f : Fin h → N) :
    tupleMul f = ∏ i, f i := by
  induction h using PNat.recOn with
  | one =>
    rw [tupleMul_one]
    exact (Fin.prod_univ_one f).symm
  | succ h ih =>
    rw [tupleMul_succ, ih]
    let g : Fin (↑h + 1) → N := fun i ↦ f (Fin.cast (PNat.add_coe h 1).symm i)
    have hprod : ∏ i : Fin ↑(h + 1), f i = ∏ i : Fin (↑h + 1), g i :=
      (Fintype.prod_equiv (finCongr (PNat.add_coe h 1).symm) g f fun _ ↦ rfl).symm
    rw [hprod, Fin.prod_univ_castSucc]

/-- `Set.tupleMul` is continuous on the product space `Fin h → N` whenever multiplication on `N`
is continuous. -/
@[to_additive
/-- `Set.tupleAdd` is continuous on the product space `Fin h → N` whenever addition on `N` is
continuous. -/]
theorem continuous_tupleMul {N : Type*} [Mul N] [TopologicalSpace N] [ContinuousMul N]
    {h : ℕ+} : Continuous (tupleMul (M := N) (h := h)) := by
  induction h using PNat.recOn with
  | one =>
    have h1 : (tupleMul (M := N) (h := 1)) =
        fun f : Fin (1 : ℕ+) → N ↦ f ⟨0, Nat.zero_lt_one⟩ := funext tupleMul_one
    rw [h1]
    exact continuous_apply _
  | succ h ih =>
    have hfun : (tupleMul (M := N) (h := h + 1)) = fun f : Fin ↑(h + 1) → N ↦
        tupleMul (h := h) (fun i ↦ f (Fin.cast (PNat.add_coe h 1).symm i.castSucc)) *
          f (Fin.cast (PNat.add_coe h 1).symm (Fin.last h)) := funext tupleMul_succ
    rw [hfun]
    exact (ih.comp (continuous_pi fun _ ↦ continuous_apply _)).mul (continuous_apply _)

/-- The `h`-fold left-associated pointwise product set `A * A * ... * A` (`h : ℕ+` factors) of a
subset `A` in a multiplicative magma `M`. -/
@[to_additive
/-- The `h`-fold left-associated pointwise sumset `A + A + ... + A` (`h : ℕ+` summands) of a
subset `A` in an additive magma `M`. -/]
def iterMul (h : ℕ+) (A : Set M) : Set M :=
  PNat.recOn h A (fun _ prev ↦ prev * A)

/-- Definitional unfolding of `Set.iterMul`. -/
@[to_additive /-- Definitional unfolding of `Set.iterAdd`. -/]
theorem iterMul_def (h : ℕ+) (A : Set M) :
    iterMul h A = PNat.recOn h A (fun _ prev ↦ prev * A) :=
  rfl

/-- Base case `Set.iterMul 1 A = A`. -/
@[to_additive (attr := simp, grind =) iterAdd_one /-- Base case `Set.iterAdd 1 A = A`. -/]
theorem iterMul_one (A : Set M) : iterMul 1 A = A :=
  rfl

/-- Inductive step `Set.iterMul (h + 1) A = Set.iterMul h A * A`. -/
@[to_additive (attr := simp, grind =)
/-- Inductive step `Set.iterAdd (h + 1) A = Set.iterAdd h A + A`. -/]
theorem iterMul_succ (h : ℕ+) (A : Set M) : iterMul (h + 1) A = iterMul h A * A :=
  PNat.recOn_succ (p := fun _ ↦ Set M) h A (fun _ prev ↦ prev * A)

/-- The `h`-fold product set of the empty set is empty for all `h : ℕ+`. -/
@[to_additive (attr := simp)
/-- The `h`-fold sumset of the empty set is empty for all `h : ℕ+`. -/]
theorem iterMul_empty (h : ℕ+) : iterMul h (∅ : Set M) = ∅ := by
  induction h using PNat.recOn <;> simp [*]

/-- Monotonicity of `Set.iterMul h` in the base set `A`. -/
@[to_additive (attr := gcongr) /-- Monotonicity of `Set.iterAdd h` in the base set `A`. -/]
theorem iterMul_mono (h : ℕ+) {A B : Set M} (hAB : A ⊆ B) : iterMul h A ⊆ iterMul h B := by
  induction h using PNat.recOn with
  | one => simpa using hAB
  | succ h ih =>
    rw [iterMul_succ, iterMul_succ]
    exact Set.mul_subset_mul ih hAB

/-- The `h`-fold product set of a nonempty set is nonempty. -/
@[to_additive /-- The `h`-fold sumset of a nonempty set is nonempty. -/]
theorem Nonempty.iterMul {A : Set M} (hA : A.Nonempty) (h : ℕ+) : (iterMul h A).Nonempty := by
  induction h using PNat.recOn with
  | one => simpa using hA
  | succ h ih =>
    rw [iterMul_succ]
    exact ih.mul hA

/-- `Set.iterMul h A` is nonempty if and only if `A` is nonempty. -/
@[to_additive (attr := simp) /-- `Set.iterAdd h A` is nonempty if and only if `A` is nonempty. -/]
theorem iterMul_nonempty_iff (h : ℕ+) (A : Set M) : (iterMul h A).Nonempty ↔ A.Nonempty := by
  refine ⟨fun hne ↦ ?_, fun hA ↦ hA.iterMul h⟩
  induction h using PNat.recOn with
  | one => simpa using hne
  | succ h _ =>
    rw [iterMul_succ] at hne
    exact hne.of_mul_right

/-- Multiplicativity of `Set.iterMul` in the order parameter over any semigroup:
`Set.iterMul (h₁ + h₂) A = Set.iterMul h₁ A * Set.iterMul h₂ A`. -/
@[to_additive
/-- Additivity of `Set.iterAdd` in the order parameter over any additive semigroup:
`Set.iterAdd (h₁ + h₂) A = Set.iterAdd h₁ A + Set.iterAdd h₂ A`. -/]
theorem iterMul_add {S : Type*} [Semigroup S] (h₁ h₂ : ℕ+) (A : Set S) :
    iterMul (h₁ + h₂) A = iterMul h₁ A * iterMul h₂ A := by
  induction h₂ using PNat.recOn with
  | one => rw [iterMul_one, iterMul_succ]
  | succ h₂ ih => rw [← add_assoc, iterMul_succ, ih, iterMul_succ, mul_assoc]

/-- Left-peeling step `Set.iterMul (h + 1) A = A * Set.iterMul h A` over a semigroup. -/
@[to_additive
/-- Left-peeling step `Set.iterAdd (h + 1) A = A + Set.iterAdd h A` over an additive semigroup. -/]
theorem iterMul_succ' {S : Type*} [Semigroup S] (h : ℕ+) (A : Set S) :
    iterMul (h + 1) A = A * iterMul h A := by
  rw [add_comm, iterMul_add, iterMul_one]

/-- In any unital magma, the `h`-fold product set of `Set.univ` equals `Set.univ`. -/
@[to_additive
/-- In any additive unital magma, the `h`-fold sumset of `Set.univ` equals `Set.univ`. -/]
theorem iterMul_univ {N : Type*} [MulOneClass N] (h : ℕ+) :
    iterMul h (Set.univ : Set N) = Set.univ := by
  induction h using PNat.recOn with
  | one => simp
  | succ h ih =>
    rw [iterMul_succ, ih]
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, 1, trivial, mul_one x⟩⟩

/-- Tuple-product characterization of membership in `Set.iterMul h A`. -/
@[to_additive /-- Tuple-sum characterization of membership in `Set.iterAdd h A`. -/]
theorem mem_iterMul_iff_exists_tupleMul {h : ℕ+} {A : Set M} {x : M} :
    x ∈ iterMul h A ↔ ∃ f : Fin h → M, (∀ i, f i ∈ A) ∧ tupleMul f = x := by
  induction h using PNat.recOn generalizing x with
  | one =>
    rw [iterMul_one]
    constructor
    · intro hx
      exact ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩
    · rintro ⟨f, hfA, rfl⟩
      exact hfA ⟨0, Nat.zero_lt_one⟩
  | succ h ih =>
    rw [iterMul_succ, Set.mem_mul]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨f, hfA, rfl⟩ := ih.mp hy
      let g : Fin (↑h + 1) → M := Fin.snoc f z
      refine ⟨fun i ↦ g (Fin.cast (PNat.add_coe h 1) i), fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases (motive := fun j ↦ g j ∈ A) ?_ ?_ (Fin.cast (PNat.add_coe h 1) i)
        · simpa [g] using hz
        · intro j; simpa [g] using hfA j
      · rw [tupleMul_succ]
        have hhead : (fun i : Fin ↑h ↦ g (Fin.cast (PNat.add_coe h 1)
            (Fin.cast (PNat.add_coe h 1).symm i.castSucc))) = f := by
          ext i
          simp [g]
        have hlast : g (Fin.cast (PNat.add_coe h 1)
            (Fin.cast (PNat.add_coe h 1).symm (Fin.last h))) = z := by
          simp [g]
        rw [hhead, hlast]
    · rintro ⟨f, hfA, rfl⟩
      rw [tupleMul_succ]
      exact ⟨_, ih.mpr ⟨_, fun i ↦ hfA _, rfl⟩, _, hfA _, rfl⟩

/-- Finite-product characterization of membership in `Set.iterMul h A` over a commutative monoid. -/
@[to_additive
/-- Finite-sum characterization of membership in `Set.iterAdd h A` over an additive commutative
monoid. -/]
theorem mem_iterMul_iff_exists_fin_prod {N : Type*} [CommMonoid N] {h : ℕ+} {A : Set N} {x : N} :
    x ∈ iterMul h A ↔ ∃ f : Fin h → N, (∀ i, f i ∈ A) ∧ ∏ i, f i = x := by
  simp [mem_iterMul_iff_exists_tupleMul, tupleMul_eq_prod]

/-- Forward inclusion between the `h`-fold product set of an intersection and the intersection of
the `h`-fold product sets. -/
@[to_additive
/-- Forward inclusion between the `h`-fold sumset of an intersection and the intersection of the
`h`-fold sumsets. -/]
theorem iterMul_iInter_subset {ι : Sort*} (A : ι → Set M) (h : ℕ+) :
    iterMul h (⋂ q, A q) ⊆ ⋂ q, iterMul h (A q) :=
  Set.subset_iInter fun q ↦ iterMul_mono h (Set.iInter_subset A q)

/-- Compactness is preserved under `Set.iterMul h` in any topological magma with continuous
multiplication. -/
@[to_additive
/-- Compactness is preserved under `Set.iterAdd h` in any additive topological magma with
continuous addition. -/]
theorem _root_.IsCompact.iterMul [TopologicalSpace M] [ContinuousMul M] {A : Set M}
    (hA : IsCompact A) (h : ℕ+) : IsCompact (iterMul h A) := by
  induction h using PNat.recOn with
  | one => simpa using hA
  | succ h ih =>
    rw [iterMul_succ]
    exact ih.mul hA

end TupleAndIterMul

/-! ### 2. Extended `h`-Fold Representation Sets and Counts -/

section RepCounts

variable {M : Type*} [Mul M]

/-- The set of `h`-tuples `f : Fin h → M` with coordinates in `A` whose left-associated product
equals `x`. -/
@[to_additive
/-- The set of `h`-tuples `f : Fin h → M` with coordinates in `A` whose left-associated sum equals
`x`. -/]
def iterMulRepSet (A : Set M) (h : ℕ+) (x : M) : Set (Fin h → M) :=
  {f | (∀ i, f i ∈ A) ∧ tupleMul f = x}

/-- The extended `ℕ∞`-valued number of ordered `h`-tuple representations of `x` with coordinates
in `A`. -/
@[to_additive
/-- The extended `ℕ∞`-valued number of ordered `h`-tuple representations of `x` as sums
from `A`. -/]
noncomputable def iterMulRepCount (A : Set M) (h : ℕ+) (x : M) : ℕ∞ :=
  (iterMulRepSet A h x).encard

/-- Definitional unfolding of `Set.iterMulRepSet`. -/
@[to_additive /-- Definitional unfolding of `Set.iterAddRepSet`. -/]
theorem iterMulRepSet_def (A : Set M) (h : ℕ+) (x : M) :
    iterMulRepSet A h x = {f | (∀ i, f i ∈ A) ∧ tupleMul f = x} :=
  rfl

/-- Definitional unfolding of `Set.iterMulRepCount`. -/
@[to_additive /-- Definitional unfolding of `Set.iterAddRepCount`. -/]
theorem iterMulRepCount_def (A : Set M) (h : ℕ+) (x : M) :
    iterMulRepCount A h x = (iterMulRepSet A h x).encard :=
  rfl

/-- Membership characterization for `Set.iterMulRepSet`. -/
@[to_additive (attr := simp, grind =) /-- Membership characterization for `Set.iterAddRepSet`. -/]
theorem mem_iterMulRepSet_iff {A : Set M} {h : ℕ+} {x : M} {f : Fin h → M} :
    f ∈ iterMulRepSet A h x ↔ (∀ i, f i ∈ A) ∧ tupleMul f = x :=
  Iff.rfl

/-- Empty-set `h`-fold representation set is empty. -/
@[to_additive (attr := simp) /-- Empty-set `h`-fold representation set is empty. -/]
theorem iterMulRepSet_empty (h : ℕ+) (x : M) : iterMulRepSet (∅ : Set M) h x = ∅ := by
  ext f
  simp

/-- Empty-set `h`-fold representation count vanishes. -/
@[to_additive (attr := simp) /-- Empty-set `h`-fold representation count vanishes. -/]
theorem iterMulRepCount_empty (h : ℕ+) (x : M) : iterMulRepCount (∅ : Set M) h x = 0 := by
  simp [iterMulRepCount_def]

/-- Monotonicity of `Set.iterMulRepSet` in the ambient subset `A`. -/
@[to_additive /-- Monotonicity of `Set.iterAddRepSet` in the ambient subset `A`. -/]
theorem iterMulRepSet_mono {A B : Set M} (hAB : A ⊆ B) (h : ℕ+) (x : M) :
    iterMulRepSet A h x ⊆ iterMulRepSet B h x := fun _ ⟨hfA, hfx⟩ ↦
  ⟨fun i ↦ hAB (hfA i), hfx⟩

/-- Positive `h`-fold representation count is equivalent to membership in `Set.iterMul h A`. -/
@[to_additive
/-- Positive `h`-fold representation count is equivalent to membership in `Set.iterAdd h A`. -/]
theorem one_le_iterMulRepCount_iff_mem_iterMul {A : Set M} {h : ℕ+} {x : M} :
    1 ≤ iterMulRepCount A h x ↔ x ∈ iterMul h A := by
  rw [iterMulRepCount_def, Set.one_le_encard_iff_nonempty, mem_iterMul_iff_exists_tupleMul]
  rfl

/-- Vanishing `h`-fold representation count is equivalent to non-membership in `Set.iterMul h A`. -/
@[to_additive
/-- Vanishing `h`-fold representation count is equivalent to non-membership in `Set.iterAdd h A`.
-/]
theorem iterMulRepCount_eq_zero_iff_notMem_iterMul {A : Set M} {h : ℕ+} {x : M} :
    iterMulRepCount A h x = 0 ↔ x ∉ iterMul h A := by
  rw [iterMulRepCount_def, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem,
    mem_iterMul_iff_exists_tupleMul]
  simp

/-- Finite representation set is equivalent to `iterMulRepCount A h x < ⊤`. -/
@[to_additive /-- Finite representation set is equivalent to `iterAddRepCount A h x < ⊤`. -/]
theorem iterMulRepCount_lt_top_iff {A : Set M} {h : ℕ+} {x : M} :
    iterMulRepCount A h x < ⊤ ↔ (iterMulRepSet A h x).Finite := by
  rw [iterMulRepCount_def, Set.encard_lt_top_iff]

/-- Monotonicity of `Set.iterMulRepCount` in the base set `A`. -/
@[to_additive /-- Monotonicity of `Set.iterAddRepCount` in the base set `A`. -/]
theorem iterMulRepCount_mono {A B : Set M} (hAB : A ⊆ B) (h : ℕ+) (x : M) :
    iterMulRepCount A h x ≤ iterMulRepCount B h x :=
  Set.encard_le_encard (iterMulRepSet_mono hAB h x)

/-- Every element has a unique `1`-tuple representation in `Set.univ`. -/
@[to_additive iterAddRepCount_univ_one
/-- Every element has a unique `1`-tuple representation in `Set.univ`. -/]
theorem iterMulRepCount_univ_one (x : M) :
    iterMulRepCount (Set.univ : Set M) 1 x = 1 := by
  rw [iterMulRepCount_def]
  have hset : iterMulRepSet (Set.univ : Set M) 1 x = {fun _ ↦ x} := by
    ext f
    simp only [mem_iterMulRepSet_iff, Set.mem_univ, implies_true, true_and,
      Set.mem_singleton_iff]
    constructor
    · intro hf
      ext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      exact hf
    · rintro rfl
      rfl
  rw [hset, Set.encard_singleton]

end RepCounts

/-! ### 3. Full-Semigroup Bases, Nonbases, and Maximal Nonbases -/

section BasesAndNonbases

variable {M : Type*} [Mul M]

/-- A subset `A ⊆ M` is a *product-set basis of order `h`* (`h : ℕ+`) if
`Set.iterMul h A = univ`. -/
@[to_additive IsSumsetBasisOfOrder
/-- A subset `A ⊆ M` is a *sumset basis of order `h`* (`h : ℕ+`) if `Set.iterAdd h A = univ`. -/]
def IsProdsetBasisOfOrder (h : ℕ+) (A : Set M) : Prop :=
  iterMul h A = Set.univ

/-- Definitional unfolding of `Set.IsProdsetBasisOfOrder`. -/
@[to_additive isSumsetBasisOfOrder_def /-- Definitional unfolding of `Set.IsSumsetBasisOfOrder`. -/]
theorem isProdsetBasisOfOrder_def (h : ℕ+) (A : Set M) :
    IsProdsetBasisOfOrder h A = (iterMul h A = Set.univ) :=
  rfl

/-- Characterization of `Set.IsProdsetBasisOfOrder`. -/
@[to_additive (attr := simp, grind =) isSumsetBasisOfOrder_iff
/-- Characterization of `Set.IsSumsetBasisOfOrder`. -/]
theorem isProdsetBasisOfOrder_iff {h : ℕ+} {A : Set M} :
    IsProdsetBasisOfOrder h A ↔ iterMul h A = Set.univ :=
  Iff.rfl

/-- A subset `A ⊆ M` is a *product-set basis* if it is a product-set basis of some finite order
`h : ℕ+`. -/
@[to_additive IsSumsetBasis
/-- A subset `A ⊆ M` is a *sumset basis* if it is a sumset basis of some finite order `h : ℕ+`. -/]
def IsProdsetBasis (A : Set M) : Prop :=
  ∃ h : ℕ+, IsProdsetBasisOfOrder h A

/-- Definitional unfolding of `Set.IsProdsetBasis`. -/
@[to_additive isSumsetBasis_def /-- Definitional unfolding of `Set.IsSumsetBasis`. -/]
theorem isProdsetBasis_def (A : Set M) :
    IsProdsetBasis A = ∃ h : ℕ+, IsProdsetBasisOfOrder h A :=
  rfl

/-- Characterization of `Set.IsProdsetBasis`. -/
@[to_additive (attr := simp, grind =) isSumsetBasis_iff
/-- Characterization of `Set.IsSumsetBasis`. -/]
theorem isProdsetBasis_iff {A : Set M} :
    IsProdsetBasis A ↔ ∃ h : ℕ+, IsProdsetBasisOfOrder h A :=
  Iff.rfl

/-- A subset `A ⊆ M` is a *maximal product-set nonbasis of order `h`* if `A` fails to be a
product-set basis of order `h`, while every strict superset `B ⊃ A` is a product-set basis of
order `h`. -/
@[to_additive IsMaximalSumsetNonbasis
/-- A subset `A ⊆ M` is a *maximal sumset nonbasis of order `h`* if `A` fails to be a sumset
basis of order `h`, while every strict superset `B ⊃ A` is a sumset basis of order `h`. -/]
def IsMaximalProdsetNonbasis (h : ℕ+) (A : Set M) : Prop :=
  ¬ IsProdsetBasisOfOrder h A ∧ ∀ B : Set M, A ⊂ B → IsProdsetBasisOfOrder h B

/-- Definitional unfolding of `Set.IsMaximalProdsetNonbasis`. -/
@[to_additive isMaximalSumsetNonbasis_def
/-- Definitional unfolding of `Set.IsMaximalSumsetNonbasis`. -/]
theorem isMaximalProdsetNonbasis_def (h : ℕ+) (A : Set M) :
    IsMaximalProdsetNonbasis h A =
      (¬ IsProdsetBasisOfOrder h A ∧ ∀ B : Set M, A ⊂ B → IsProdsetBasisOfOrder h B) :=
  rfl

/-- Characterization of `Set.IsMaximalProdsetNonbasis`. -/
@[to_additive (attr := simp, grind =) isMaximalSumsetNonbasis_iff
/-- Characterization of `Set.IsMaximalSumsetNonbasis`. -/]
theorem isMaximalProdsetNonbasis_iff {h : ℕ+} {A : Set M} :
    IsMaximalProdsetNonbasis h A ↔
      ¬ IsProdsetBasisOfOrder h A ∧ ∀ B : Set M, A ⊂ B → IsProdsetBasisOfOrder h B :=
  Iff.rfl

/-- Upward monotonicity of `Set.IsProdsetBasisOfOrder` under set inclusion. -/
@[to_additive
/-- Upward monotonicity of `Set.IsSumsetBasisOfOrder` under set inclusion. -/]
theorem IsProdsetBasisOfOrder.mono_set {h : ℕ+} {A B : Set M}
    (hA : IsProdsetBasisOfOrder h A) (hAB : A ⊆ B) : IsProdsetBasisOfOrder h B :=
  Set.eq_univ_of_univ_subset (hA ▸ iterMul_mono h hAB)

/-- Upward monotonicity of `Set.IsProdsetBasis` under set inclusion. -/
@[to_additive
/-- Upward monotonicity of `Set.IsSumsetBasis` under set inclusion. -/]
theorem IsProdsetBasis.mono_set {A B : Set M} (hA : IsProdsetBasis A) (hAB : A ⊆ B) :
    IsProdsetBasis B :=
  let ⟨h, hh⟩ := hA
  ⟨h, hh.mono_set hAB⟩

/-- Equivalence between `Set.IsMaximalProdsetNonbasis h A` and order-theoretic maximality among
nonbases of order `h`. -/
@[to_additive isMaximalSumsetNonbasis_iff_maximal
/-- Equivalence between `Set.IsMaximalSumsetNonbasis h A` and order-theoretic maximality among
nonbases of order `h`. -/]
theorem isMaximalProdsetNonbasis_iff_maximal {h : ℕ+} {A : Set M} :
    IsMaximalProdsetNonbasis h A ↔ Maximal (fun B ↦ ¬ IsProdsetBasisOfOrder h B) A := by
  refine ⟨fun ⟨hA, hsup⟩ ↦ ⟨hA, fun B hB hAB ↦ by_contra fun hnot ↦ hB (hsup B ⟨hAB, hnot⟩)⟩,
    fun hmax ↦ ⟨hmax.prop, fun B hAB ↦ by_contra fun hB ↦ hAB.2 (hmax.2 hB hAB.1)⟩⟩

/-- Single-element insertion characterization of `Set.IsMaximalProdsetNonbasis`. -/
@[to_additive isMaximalSumsetNonbasis_iff_forall_insert
/-- Single-element insertion characterization of `Set.IsMaximalSumsetNonbasis`. -/]
theorem isMaximalProdsetNonbasis_iff_forall_insert {h : ℕ+} {A : Set M} :
    IsMaximalProdsetNonbasis h A ↔
      ¬ IsProdsetBasisOfOrder h A ∧ ∀ x ∉ A, IsProdsetBasisOfOrder h (insert x A) := by
  have hanti : ∀ ⦃s t : Set M⦄, ¬ IsProdsetBasisOfOrder h t → s ⊆ t → ¬ IsProdsetBasisOfOrder h s :=
    fun _ _ ht hst hs ↦ ht (hs.mono_set hst)
  rw [isMaximalProdsetNonbasis_iff_maximal, Set.maximal_iff_forall_insert hanti]
  simp only [not_not]

/-- Over a semigroup possessing a two-sided identity, every product-set basis of order `h₀` is
also a product-set basis of any order `h ≥ h₀`. -/
@[to_additive
/-- Over an additive semigroup possessing a two-sided zero, every sumset basis of order `h₀` is
also a sumset basis of any order `h ≥ h₀`. -/]
theorem IsProdsetBasisOfOrder.mono_order_of_exists_id {S : Type*} [Semigroup S]
    (he : ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x) {h₀ h : ℕ+} {A : Set S}
    (hA : IsProdsetBasisOfOrder h₀ A) (hh : h₀ ≤ h) : IsProdsetBasisOfOrder h A := by
  obtain ⟨e, he⟩ := he
  have he_mem : e ∈ iterMul h₀ A := by
    rw [isProdsetBasisOfOrder_iff.mp hA]
    trivial
  have hfac : ∃ b ∈ A, ∃ u : S, u * b = e := by
    induction h₀ using PNat.recOn with
    | one =>
      rw [iterMul_one] at he_mem
      exact ⟨e, he_mem, e, (he e).1⟩
    | succ k _ =>
      rw [iterMul_succ, Set.mem_mul] at he_mem
      obtain ⟨u, _, b, hbA, hub⟩ := he_mem
      exact ⟨b, hbA, u, hub⟩
  obtain ⟨b, hbA, u, hub⟩ := hfac
  have hstep : ∀ d : ℕ, IsProdsetBasisOfOrder ⟨(h₀ : ℕ) + d, Nat.add_pos_left h₀.pos d⟩ A := by
    intro d
    induction d with
    | zero =>
      have h0 : (⟨(h₀ : ℕ) + 0, Nat.add_pos_left h₀.pos 0⟩ : ℕ+) = h₀ := PNat.eq (Nat.add_zero _)
      rwa [h0]
    | succ d ih =>
      let k : ℕ+ := ⟨(h₀ : ℕ) + d, Nat.add_pos_left h₀.pos d⟩
      have hk1 : (⟨(h₀ : ℕ) + (d + 1), Nat.add_pos_left h₀.pos (d + 1)⟩ : ℕ+) = k + (1 : ℕ+) := by
        apply PNat.eq
        rw [PNat.add_coe, PNat.one_coe, PNat.mk_coe, PNat.mk_coe, Nat.add_assoc]
      rw [hk1, isProdsetBasisOfOrder_iff, iterMul_succ]
      ext x
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      refine Set.mem_mul.mpr ⟨x * u, ?_, b, hbA, ?_⟩
      · rw [isProdsetBasisOfOrder_iff.mp ih]
        trivial
      · rw [mul_assoc, hub, (he x).2]
  have hdiff : (⟨(h₀ : ℕ) + ((h : ℕ) - (h₀ : ℕ)),
      Nat.add_pos_left h₀.pos ((h : ℕ) - (h₀ : ℕ))⟩ : ℕ+) = h :=
    PNat.eq (Nat.add_sub_of_le hh)
  simpa only [hdiff] using hstep ((h : ℕ) - (h₀ : ℕ))

/-- Over any monoid, every product-set basis of order `h₀` is also a product-set basis of any order
`h ≥ h₀`. -/
@[to_additive
/-- Over any additive monoid, every sumset basis of order `h₀` is also a sumset basis of any order
`h ≥ h₀`. -/]
theorem IsProdsetBasisOfOrder.mono_order {S : Type*} [Monoid S] {h₀ h : ℕ+} {A : Set S}
    (hA : IsProdsetBasisOfOrder h₀ A) (hh : h₀ ≤ h) : IsProdsetBasisOfOrder h A :=
  hA.mono_order_of_exists_id ⟨1, fun x ↦ ⟨one_mul x, mul_one x⟩⟩ hh

end BasesAndNonbases

end Set

/-! ### 4. Asymptotically Strictly Decreasing Sequences and Infinite Complements -/

namespace Filter

section AsympStrictAnti

variable {α : Type*} [PartialOrder α]

/-- A sequence `f : ℕ+ → α` is *asymptotically strictly decreasing* (`Filter.IsAsympStrictAnti`)
if it is antitone and takes infinitely many strict drops `f q ≠ f (q + 1)`. -/
def IsAsympStrictAnti (f : ℕ+ → α) : Prop :=
  Antitone f ∧ ∃ᶠ q in Filter.atTop, f q ≠ f (q + 1)

/-- Definitional unfolding of `Filter.IsAsympStrictAnti`. -/
theorem isAsympStrictAnti_def (f : ℕ+ → α) :
    IsAsympStrictAnti f = (Antitone f ∧ ∃ᶠ q in Filter.atTop, f q ≠ f (q + 1)) :=
  rfl

/-- Logical characterization of `Filter.IsAsympStrictAnti`. -/
@[simp, grind =]
theorem isAsympStrictAnti_iff {f : ℕ+ → α} :
    IsAsympStrictAnti f ↔ Antitone f ∧ ∃ᶠ q in Filter.atTop, f q ≠ f (q + 1) :=
  Iff.rfl

/-- Cofinal-witness characterization of `Filter.IsAsympStrictAnti`. -/
theorem isAsympStrictAnti_iff_forall_exists_ge {f : ℕ+ → α} :
    IsAsympStrictAnti f ↔ Antitone f ∧ ∀ N : ℕ+, ∃ q ≥ N, f q ≠ f (q + 1) := by
  rw [isAsympStrictAnti_iff, Filter.frequently_atTop]

/-- Infinite drop-index characterization of `Filter.IsAsympStrictAnti`. -/
theorem isAsympStrictAnti_iff_infinite {f : ℕ+ → α} :
    IsAsympStrictAnti f ↔ Antitone f ∧ {q : ℕ+ | f q ≠ f (q + 1)}.Infinite := by
  rw [isAsympStrictAnti_iff]
  refine and_congr_right fun _ ↦ ?_
  have hfreq : (∃ᶠ q : ℕ+ in Filter.atTop, f q ≠ f (q + 1)) ↔
      ∃ᶠ n : ℕ in Filter.atTop, f (Nat.succPNat n) ≠ f (Nat.succPNat n + 1) := by
    simp only [Filter.frequently_atTop]
    constructor
    · intro h N
      obtain ⟨q, hqN, hq⟩ := h (Nat.succPNat N)
      refine ⟨q.natPred, ?_, ?_⟩
      · rw [← PNat.natPred_le_natPred, Nat.natPred_succPNat] at hqN
        exact hqN
      · simpa [PNat.succPNat_natPred] using hq
    · intro h N
      obtain ⟨n, hnN, hn⟩ := h N.natPred
      refine ⟨Nat.succPNat n, ?_, hn⟩
      rw [← PNat.natPred_le_natPred, Nat.natPred_succPNat]
      exact hnN
  have heq : Nat.succPNat '' {n : ℕ | f (Nat.succPNat n) ≠ f (Nat.succPNat n + 1)} =
      {q : ℕ+ | f q ≠ f (q + 1)} := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact hn
    · intro hq
      exact ⟨q.natPred, by simpa [PNat.succPNat_natPred] using hq, PNat.succPNat_natPred q⟩
  rw [hfreq, Nat.frequently_atTop_iff_infinite, ← heq,
    Set.infinite_image_iff Nat.succPNat_injective.injOn]

/-- Non-stabilization characterization of `Filter.IsAsympStrictAnti`. -/
theorem isAsympStrictAnti_iff_not_eventually_const {f : ℕ+ → α} :
    IsAsympStrictAnti f ↔ Antitone f ∧ ¬ ∃ N : ℕ+, ∀ q ≥ N, f q = f N := by
  rw [isAsympStrictAnti_iff_forall_exists_ge]
  refine and_congr_right fun hanti ↦ ⟨fun h ⟨N, hN⟩ ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨q, hqN, hq⟩ := h N
    have h1 : f q = f N := hN q hqN
    have h2 : f (q + 1) = f N := hN (q + 1) (hqN.trans (PNat.lt_add_right q 1).le)
    exact hq (h1.trans h2.symm)
  · by_contra hno
    push Not at hno
    refine h ⟨N, fun q hqN ↦ ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqN
    have hconst : ∀ m : ℕ, f ⟨(N : ℕ) + m, Nat.add_pos_left N.pos m⟩ = f N := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        let r : ℕ+ := ⟨(N : ℕ) + m, Nat.add_pos_left N.pos m⟩
        have hrN : N ≤ r := Nat.le_add_right (N : ℕ) m
        have hr1 : (⟨(N : ℕ) + (m + 1), Nat.add_pos_left N.pos (m + 1)⟩ : ℕ+) =
            r + (1 : ℕ+) := by
          apply PNat.eq
          rw [PNat.add_coe, PNat.one_coe, PNat.mk_coe, PNat.mk_coe, Nat.add_assoc]
        rw [hr1, ← hno r hrN, ih]
    have hqeq : q = ⟨(N : ℕ) + d, Nat.add_pos_left N.pos d⟩ := PNat.eq hd
    simpa [hqeq] using hconst d

/-- Every strictly decreasing sequence `f : ℕ+ → α` is asymptotically strictly decreasing. -/
theorem _root_.StrictAnti.isAsympStrictAnti {f : ℕ+ → α} (hf : StrictAnti f) :
    IsAsympStrictAnti f :=
  ⟨hf.antitone, Filter.Frequently.of_forall fun q ↦ (hf (PNat.lt_add_right q 1)).ne'⟩

/-- Every asymptotically strictly decreasing sequence admits a strictly decreasing subsequence. -/
theorem IsAsympStrictAnti.exists_strictAnti_subseq {f : ℕ+ → α} (hf : IsAsympStrictAnti f) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ StrictAnti (f ∘ φ) := by
  have hstep : ∀ q : ℕ+, ∃ r : ℕ+, q < r ∧ f r < f q := by
    intro q
    obtain ⟨k, hkq, hk⟩ := (isAsympStrictAnti_iff_forall_exists_ge.mp hf).2 q
    have hlt : f (k + 1) < f k := lt_of_le_of_ne (hf.1 (PNat.lt_add_right k 1).le) hk.symm
    exact ⟨k + 1, lt_of_le_of_lt hkq (PNat.lt_add_right k 1), lt_of_lt_of_le hlt (hf.1 hkq)⟩
  choose next hnext_gt hnext_lt using hstep
  let ψ : ℕ → ℕ+ := Nat.rec 1 (fun _ prev ↦ next prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (ψ n)
  have hψ_anti : StrictAnti (f ∘ ψ) := strictAnti_nat_of_succ_lt fun n ↦ hnext_lt (ψ n)
  exact ⟨fun k ↦ ψ k.natPred, hψ_mono.comp PNat.natPred_strictMono,
    hψ_anti.comp_strictMono PNat.natPred_strictMono⟩

/-- Infinite-range characterization of `Filter.IsAsympStrictAnti`. -/
theorem isAsympStrictAnti_iff_infinite_range {f : ℕ+ → α} :
    IsAsympStrictAnti f ↔ Antitone f ∧ (Set.range f).Infinite := by
  refine ⟨fun hf ↦ ⟨hf.1, ?_⟩, fun ⟨hanti, hrange⟩ ↦ ?_⟩
  · obtain ⟨φ, _, hstrict⟩ := hf.exists_strictAnti_subseq
    exact Set.infinite_range_of_injective hstrict.injective |>.mono
      (Set.range_comp_subset_range φ f)
  · rw [isAsympStrictAnti_iff_not_eventually_const]
    refine ⟨hanti, fun ⟨N, hN⟩ ↦ hrange ?_⟩
    have hsub : Set.range f ⊆ f '' (Set.Iic N) := by
      rintro y ⟨q, rfl⟩
      rcases le_total q N with hqN | hNq
      · exact ⟨q, Set.mem_Iic.mpr hqN, rfl⟩
      · exact ⟨N, Set.mem_Iic.mpr le_rfl, (hN q hNq).symm⟩
    have hfin_Iic : (Set.Iic N).Finite :=
      (Set.finite_Iic (N : ℕ)).preimage PNat.coe_injective.injOn
    exact (hfin_Iic.image f).subset hsub

/-- For an asymptotically strictly decreasing family of sets `A : ℕ+ → Set S`, the intersection
`⋂ r, A r` is strictly contained in `A q` for every `q : ℕ+`. -/
theorem IsAsympStrictAnti.iInter_ssubset {S : Type*} {A : ℕ+ → Set S}
    (hA : IsAsympStrictAnti A) (q : ℕ+) : (⋂ r, A r) ⊂ A q := by
  refine ⟨Set.iInter_subset A q, fun hsub ↦ ?_⟩
  refine (isAsympStrictAnti_iff_not_eventually_const.mp hA).2 ⟨q, fun r hrq ↦ ?_⟩
  exact Set.Subset.antisymm (hA.1 hrq) (hsub.trans (Set.iInter_subset A r))

/-- The ambient type of an asymptotically strictly decreasing family of subsets must be
infinite. -/
theorem IsAsympStrictAnti.infinite_ambient {S : Type*} {A : ℕ+ → Set S}
    (hA : IsAsympStrictAnti A) : Infinite S := by
  by_contra hnot
  have hfin : Finite S := not_infinite_iff_finite.mp hnot
  obtain ⟨φ, _, hstrict⟩ := hA.exists_strictAnti_subseq
  exact absurd (Set.infinite_range_of_injective hstrict.injective) (Set.toFinite _).not_infinite

end AsympStrictAnti

end Filter

namespace Set

/-- A subset `A ⊆ S` is the intersection of a strictly decreasing `ℕ+`-indexed sequence of
subsets if and only if its complement `Aᶜ` is infinite. -/
theorem exists_strictAnti_iInter_eq_iff_infinite_compl {S : Type*} (A : Set S) :
    (∃ A_q : ℕ+ → Set S, StrictAnti A_q ∧ ⋂ q, A_q q = A) ↔ Aᶜ.Infinite := by
  constructor
  · rintro ⟨A_q, hstrict, rfl⟩
    have hstep : ∀ q : ℕ+, ∃ x : S, x ∈ A_q q ∧ x ∉ A_q (q + 1) := fun q ↦
      Set.exists_of_ssubset (hstrict (PNat.lt_add_right q 1))
    choose x hx_mem hx_notMem using hstep
    have hx_compl : ∀ q : ℕ+, x q ∈ (⋂ r, A_q r)ᶜ := fun q hx_inter ↦
      hx_notMem q (Set.mem_iInter.mp hx_inter (q + 1))
    have hx_inj : Function.Injective x := by
      intro p q hpq
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exfalso
        have hmem : x q ∈ A_q (p + 1) := hstrict.antitone (PNat.add_one_le_iff.mpr hlt) (hx_mem q)
        exact hx_notMem p (hpq ▸ hmem)
      · rfl
      · exfalso
        have hmem : x p ∈ A_q (q + 1) := hstrict.antitone (PNat.add_one_le_iff.mpr hgt) (hx_mem p)
        exact hx_notMem q (hpq ▸ hmem)
    exact (Set.infinite_range_of_injective hx_inj).mono (by
      rintro y ⟨q, rfl⟩
      exact hx_compl q)
  · intro hinf
    let emb := hinf.natEmbedding Aᶜ
    let b : ℕ → S := fun k ↦ (emb k).val
    have hb_inj : Function.Injective b := fun m n hmn ↦ emb.injective (Subtype.ext hmn)
    have hb_mem : ∀ k, b k ∈ Aᶜ := fun k ↦ (emb k).property
    let A_q : ℕ+ → Set S := fun q ↦ A ∪ Set.range (fun k : ℕ ↦ b ((q : ℕ) + k))
    refine ⟨A_q, ?_, ?_⟩
    · intro p q hpq
      refine ⟨?_, ?_⟩
      · rintro x (hxA | ⟨k, rfl⟩)
        · exact Or.inl hxA
        · refine Or.inr ⟨((q : ℕ) - (p : ℕ)) + k, ?_⟩
          have hpq' : (p : ℕ) ≤ (q : ℕ) := hpq.le
          dsimp only
          congr 1
          rw [← Nat.add_assoc, Nat.add_sub_of_le hpq']
      · intro hsub
        have hmem : b (p : ℕ) ∈ A_q q := hsub (Or.inr ⟨0, by simp⟩)
        rcases hmem with hmemA | ⟨k, hk⟩
        · exact hb_mem (p : ℕ) hmemA
        · have heq := hb_inj hk
          have hpq' : (p : ℕ) < (q : ℕ) := hpq
          omega
    · refine Set.Subset.antisymm ?_ (Set.subset_iInter fun q ↦ Set.subset_union_left)
      intro x hx
      by_contra hxA
      have hx1 : x ∈ A_q 1 := Set.mem_iInter.mp hx 1
      rcases hx1 with h | ⟨k₀, rfl⟩
      · exact hxA h
      · have hxq : b ((1 : ℕ) + k₀) ∈ A_q (Nat.succPNat (1 + k₀)) :=
          Set.mem_iInter.mp hx (Nat.succPNat (1 + k₀))
        rcases hxq with hmemA | ⟨k₁, hk⟩
        · exact hb_mem _ hmemA
        · have heq := hb_inj hk
          simp only [Nat.succPNat_coe] at heq
          omega

end Set

/-! ### 5. Sumset / Product-Set Intersection Theorems -/

namespace Set

section IntersectionTheorems

variable {M : Type*} [Mul M]

/-- Under finite ambient `h`-tuple representations of every element of `M`, `Set.iterMul h`
commutes with intersections of antitone directed families. -/
@[to_additive
/-- Under finite ambient `h`-tuple representations of every element of `M`, `Set.iterAdd h`
commutes with intersections of antitone directed families. -/]
theorem iterMul_iInter_eq_of_finite_rep {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {A_q : ι → Set M} {h : ℕ+}
    (hfin : ∀ x : M, (iterMulRepSet Set.univ h x).Finite) (hanti : Antitone A_q) :
    iterMul h (⋂ q, A_q q) = ⋂ q, iterMul h (A_q q) := by
  classical
  refine Set.Subset.antisymm (iterMul_iInter_subset A_q h) fun x hx ↦ ?_
  rw [Set.mem_iInter] at hx
  by_contra hxnot
  let R : Finset (Fin h → M) := (hfin x).toFinset
  have hbad : ∀ f ∈ R, ∃ q : ι, ∃ i : Fin h, f i ∉ A_q q := by
    intro f hf
    have hf_rep : tupleMul f = x := by
      have hf' : f ∈ iterMulRepSet Set.univ h x := (hfin x).mem_toFinset.mp hf
      exact hf'.2
    by_contra hno
    push Not at hno
    exact hxnot (mem_iterMul_iff_exists_tupleMul.mpr
      ⟨f, fun i ↦ Set.mem_iInter.mpr fun q ↦ hno q i, hf_rep⟩)
  choose qf hqf using hbad
  let qset : Finset ι := R.attach.image fun f ↦ qf f.val f.property
  obtain ⟨Q, hQ⟩ := qset.exists_le
  obtain ⟨f, hfA, hfx⟩ := mem_iterMul_iff_exists_tupleMul.mp (hx Q)
  have hfR : f ∈ R := (hfin x).mem_toFinset.mpr ⟨fun _ ↦ Set.mem_univ _, hfx⟩
  have hqfQ : qf f hfR ≤ Q :=
    hQ _ (Finset.mem_image.mpr ⟨⟨f, hfR⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨i, hi_not⟩ := hqf f hfR
  exact hi_not (hanti hqfQ (hfA i))

/-- Extended-count variant of `Set.iterMul_iInter_eq_of_finite_rep` under `iterMulRepCount < ⊤`. -/
@[to_additive
/-- Extended-count variant of `Set.iterAdd_iInter_eq_of_finite_rep` under
`iterAddRepCount < ⊤`. -/]
theorem iterMul_iInter_eq_of_repCount_lt_top {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {A_q : ι → Set M} {h : ℕ+}
    (hfin : ∀ x : M, iterMulRepCount Set.univ h x < ⊤) (hanti : Antitone A_q) :
    iterMul h (⋂ q, A_q q) = ⋂ q, iterMul h (A_q q) :=
  iterMul_iInter_eq_of_finite_rep (fun x ↦ iterMulRepCount_lt_top_iff.mp (hfin x)) hanti

/-- If the intersection `⋂ q, A_q q` is already a product-set basis of order `h`, then
`Set.iterMul h` commutes with the intersection. -/
@[to_additive
/-- If the intersection `⋂ q, A_q q` is already a sumset basis of order `h`, then
`Set.iterAdd h` commutes with the intersection. -/]
theorem IsProdsetBasisOfOrder.iterMul_iInter_eq {ι : Sort*} {A_q : ι → Set M} {h : ℕ+}
    (hA : IsProdsetBasisOfOrder h (⋂ q, A_q q)) :
    iterMul h (⋂ q, A_q q) = ⋂ q, iterMul h (A_q q) := by
  have huniv : iterMul h (⋂ q, A_q q) = Set.univ := isProdsetBasisOfOrder_iff.mp hA
  refine Set.Subset.antisymm (iterMul_iInter_subset A_q h) ?_
  rw [huniv]
  exact Set.subset_univ _

/-- Over a semigroup possessing a two-sided identity, if `⋂ q, A_q q` is a product-set basis of
order `h₀`, then `Set.iterMul h` commutes with the intersection for every order `h ≥ h₀`. -/
@[to_additive
/-- Over an additive semigroup possessing a two-sided zero, if `⋂ q, A_q q` is a sumset basis of
order `h₀`, then `Set.iterAdd h` commutes with the intersection for every order `h ≥ h₀`. -/]
theorem IsProdsetBasisOfOrder.iterMul_iInter_eq_of_exists_id {S : Type*} [Semigroup S]
    (he : ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x) {ι : Sort*} {A_q : ι → Set S}
    {h₀ h : ℕ+} (hA : IsProdsetBasisOfOrder h₀ (⋂ q, A_q q)) (hh : h₀ ≤ h) :
    iterMul h (⋂ q, A_q q) = ⋂ q, iterMul h (A_q q) :=
  (hA.mono_order_of_exists_id he hh).iterMul_iInter_eq

/-- Over a monoid, if `⋂ q, A_q q` is a product-set basis of order `h₀`, then `Set.iterMul h`
commutes with the intersection for every order `h ≥ h₀`. -/
@[to_additive
/-- Over an additive monoid, if `⋂ q, A_q q` is a sumset basis of order `h₀`, then
`Set.iterAdd h` commutes with the intersection for every order `h ≥ h₀`. -/]
theorem IsProdsetBasisOfOrder.iterMul_iInter_eq_of_monoid {S : Type*} [Monoid S]
    {ι : Sort*} {A_q : ι → Set S} {h₀ h : ℕ+}
    (hA : IsProdsetBasisOfOrder h₀ (⋂ q, A_q q)) (hh : h₀ ≤ h) :
    iterMul h (⋂ q, A_q q) = ⋂ q, iterMul h (A_q q) :=
  (hA.mono_order hh).iterMul_iInter_eq

/-- At any maximal product-set nonbasis `A` of order `h`, `Set.iterMul h` fails to commute with
the intersection of any asymptotically strictly decreasing sequence `A_q` satisfying
`⋂ q, A_q q = A`. -/
@[to_additive
/-- At any maximal sumset nonbasis `A` of order `h`, `Set.iterAdd h` fails to commute with the
intersection of any asymptotically strictly decreasing sequence `A_q` satisfying
`⋂ q, A_q q = A`. -/]
theorem IsMaximalProdsetNonbasis.iterMul_ne_iInter_iterMul {h : ℕ+} {A : Set M}
    (hA : IsMaximalProdsetNonbasis h A) {A_q : ℕ+ → Set M} (hanti : IsAsympStrictAnti A_q)
    (hinter : ⋂ q, A_q q = A) :
    iterMul h A ≠ ⋂ q, iterMul h (A_q q) := by
  have hall : ∀ q : ℕ+, iterMul h (A_q q) = Set.univ := fun q ↦
    isProdsetBasisOfOrder_iff.mp (hA.2 (A_q q) (hinter ▸ hanti.iInter_ssubset q))
  have hinter_univ : (⋂ q, iterMul h (A_q q)) = Set.univ := by
    simp only [hall, Set.iInter_univ]
  rw [hinter_univ]
  exact hA.1

/-- In any Hausdorff topological magma with continuous multiplication, `Set.iterMul h` commutes with
intersections of antitone sequences of compact sets. -/
@[to_additive
/-- In any Hausdorff additive topological magma with continuous addition, `Set.iterAdd h` commutes
with intersections of antitone sequences of compact sets. -/]
theorem iterMul_iInter_eq_of_isCompact [TopologicalSpace M] [ContinuousMul M] [T2Space M]
    (h : ℕ+) {A_q : ℕ+ → Set M} (hanti : Antitone A_q) (hcomp : ∀ q, IsCompact (A_q q)) :
    iterMul h (⋂ q, A_q q) = ⋂ q, iterMul h (A_q q) := by
  refine Set.Subset.antisymm (iterMul_iInter_subset A_q h) fun x hx ↦ ?_
  rw [Set.mem_iInter] at hx
  let K : ℕ → Set (Fin h → M) := fun n ↦
    (Set.univ.pi fun _ ↦ A_q (Nat.succPNat n)) ∩ tupleMul ⁻¹' {x}
  have hK_anti : ∀ n, K (n + 1) ⊆ K n := fun n f ⟨hfA, hfx⟩ ↦
    ⟨fun i _ ↦ hanti (Nat.succPNat_le_succPNat.mpr (Nat.le_succ n)) (hfA i trivial), hfx⟩
  have hK_ne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨f, hfA, hfx⟩ := mem_iterMul_iff_exists_tupleMul.mp (hx (Nat.succPNat n))
    exact ⟨f, fun i _ ↦ hfA i, hfx⟩
  have hK_compact0 : IsCompact (K 0) :=
    (isCompact_univ_pi fun _ ↦ hcomp (Nat.succPNat 0)).inter_right
      (isClosed_singleton.preimage continuous_tupleMul)
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    (isCompact_univ_pi fun _ ↦ hcomp (Nat.succPNat n)).isClosed.inter
      (isClosed_singleton.preimage continuous_tupleMul)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne hK_compact0 hK_closed
  rw [Set.mem_iInter] at hf
  refine mem_iterMul_iff_exists_tupleMul.mpr ⟨f, fun i ↦ Set.mem_iInter.mpr fun q ↦ ?_, (hf 0).2⟩
  have hmem := (hf q.natPred).1 i trivial
  rwa [PNat.succPNat_natPred] at hmem

end IntersectionTheorems

end Set

namespace MeasureTheory

/-- Borel-measure continuity for `Set.iterMul h` of an antitone sequence of compact sets in a
Hausdorff topological magma: if `μ (Set.iterMul h (A_q q)) = θq q` and `θq → θ`, then
`μ (Set.iterMul h (⋂ q, A_q q)) = θ` and `μ.real (Set.iterMul h (⋂ q, A_q q)) = θ`. -/
@[to_additive
/-- Borel-measure continuity for `Set.iterAdd h` of an antitone sequence of compact sets in a
Hausdorff additive topological magma: if `μ (Set.iterAdd h (A_q q)) = θq q` and `θq → θ`, then
`μ (Set.iterAdd h (⋂ q, A_q q)) = θ` and `μ.real (Set.iterAdd h (⋂ q, A_q q)) = θ`. -/]
theorem measure_iterMul_iInter_eq_of_isCompact {M : Type*} [Mul M] [TopologicalSpace M]
    [ContinuousMul M] [T2Space M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] (h : ℕ+) (θ : ℝ≥0) (θq : ℕ+ → ℝ≥0)
    (htend : Tendsto θq atTop (𝓝 θ)) {A_q : ℕ+ → Set M} (hanti : Antitone A_q)
    (hcomp : ∀ q, IsCompact (A_q q))
    (hmeas : ∀ q, μ (Set.iterMul h (A_q q)) = (θq q : ℝ≥0∞)) :
    μ (Set.iterMul h (⋂ q, A_q q)) = (θ : ℝ≥0∞) ∧
      μ.real (Set.iterMul h (⋂ q, A_q q)) = (θ : ℝ) := by
  rw [Set.iterMul_iInter_eq_of_isCompact h hanti hcomp]
  have hS_anti : Antitone (fun q ↦ Set.iterMul h (A_q q)) :=
    fun _ _ hpq ↦ Set.iterMul_mono h (hanti hpq)
  have hS_meas : ∀ q, NullMeasurableSet (Set.iterMul h (A_q q)) μ := fun q ↦
    ((hcomp q).iterMul h).isClosed.measurableSet.nullMeasurableSet
  have hS_fin : ∃ q, μ (Set.iterMul h (A_q q)) ≠ ∞ :=
    ⟨1, ((hcomp 1).iterMul h).measure_lt_top.ne⟩
  have hlim1 : Tendsto (fun q ↦ μ (Set.iterMul h (A_q q))) atTop
      (𝓝 (μ (⋂ q, Set.iterMul h (A_q q)))) :=
    tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
  have hlim2 : Tendsto (fun q ↦ μ (Set.iterMul h (A_q q))) atTop (𝓝 (θ : ℝ≥0∞)) := by
    simpa only [hmeas, Function.comp_def] using
      ENNReal.continuous_coe.continuousAt.tendsto.comp htend
  have heq : μ (⋂ q, Set.iterMul h (A_q q)) = (θ : ℝ≥0∞) := tendsto_nhds_unique hlim1 hlim2
  refine ⟨heq, ?_⟩
  rw [Measure.real, heq, ENNReal.coe_toReal]

end MeasureTheory

/-! ### 6. Positive and Sharpness Witnesses (under standard Lean axioms) -/

namespace Set

section Witnesses

/-- Exact formula for the `h`-fold sumset of a closed interval `[0, a] ⊆ ℝ` (`0 ≤ a`). -/
theorem iterAdd_Icc_zero (h : ℕ+) {a : ℝ} (ha : 0 ≤ a) :
    iterAdd h (Set.Icc (0 : ℝ) a) = Set.Icc (0 : ℝ) ((h : ℝ) * a) := by
  induction h using PNat.recOn with
  | one => simp
  | succ h ih =>
    rw [iterAdd_succ, ih]
    ext x
    constructor
    · rintro ⟨u, ⟨hu0, hua⟩, v, ⟨hv0, hva⟩, rfl⟩
      refine ⟨add_nonneg hu0 hv0, ?_⟩
      have hcast : ((h + 1 : ℕ+) : ℝ) = (h : ℝ) + 1 := by
        norm_cast
      rw [hcast, add_one_mul]
      exact add_le_add hua hva
    · rintro ⟨hx0, hxb⟩
      have hcast : ((h + 1 : ℕ+) : ℝ) = (h : ℝ) + 1 := by
        norm_cast
      rw [hcast, add_one_mul] at hxb
      refine ⟨min x ((h : ℝ) * a), ⟨le_min hx0 (mul_nonneg (Nat.cast_nonneg _) ha),
        min_le_right _ _⟩, x - min x ((h : ℝ) * a), ?_, by ring⟩
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_total x ((h : ℝ) * a) with hle | hge
      · rw [min_eq_left hle, sub_self]
        exact ha
      · rw [min_eq_right hge]
        linarith

/-- Intersection of the shrinking closed intervals `[0, 1 + 1 / q]` over `q : ℕ+`. -/
theorem iInter_Icc_zero_one_add_inv :
    (⋂ q : ℕ+, Set.Icc (0 : ℝ) (1 + (q : ℝ)⁻¹)) = Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Icc]
  refine ⟨fun h ↦ ⟨(h 1).1, ?_⟩,
    fun ⟨hx0, hx1⟩ q ↦ ⟨hx0, le_add_of_le_of_nonneg hx1 (by positivity)⟩⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  have hle := (h ⟨n + 1, Nat.succ_pos n⟩).2
  have hinv : ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) := by
    rw [one_div]
    norm_cast
  have hle' : x ≤ 1 + 1 / ((n : ℝ) + 1) := hinv ▸ hle
  linarith

/-- Positive finite-representation witness on `ℕ`: every `x : ℕ` has finitely many `h`-tuple
representations in `Set.univ : Set ℕ`. -/
theorem finite_iterAddRepSet_univ_nat (h : ℕ+) (x : ℕ) :
    (iterAddRepSet (Set.univ : Set ℕ) h x).Finite := by
  have hsub : iterAddRepSet (Set.univ : Set ℕ) h x ⊆ Set.univ.pi (fun _ : Fin ↑h ↦ Set.Iic x) := by
    intro f hf
    rw [mem_iterAddRepSet_iff] at hf
    intro i _
    rw [Set.mem_Iic, ← hf.2, tupleAdd_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic x).subset hsub

/-- Over `(ℕ, +)`, `Set.iterAdd h` unconditionally commutes with intersections of antitone
directed families of subsets. -/
theorem iterAdd_iInter_eq_nat {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {A_q : ι → Set ℕ} (h : ℕ+) (hanti : Antitone A_q) :
    iterAdd h (⋂ q, A_q q) = ⋂ q, iterAdd h (A_q q) :=
  iterAdd_iInter_eq_of_finite_rep (finite_iterAddRepSet_univ_nat h) hanti

private def intTailSeq (q : ℕ+) : Set ℤ :=
  {0} ∪ {r : ℤ | (q : ℤ) ≤ |r|}

private lemma intTailSeq_anti : Antitone intTailSeq := by
  intro p q hpq r hr
  rcases hr with rfl | hr
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hpq' : (p : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hpq
    exact hpq'.trans hr

private lemma iInter_intTailSeq : (⋂ q : ℕ+, intTailSeq q) = {0} := by
  ext r
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hr
    by_contra hr0
    let q : ℕ+ := ⟨r.natAbs + 1, Nat.succ_pos _⟩
    rcases hr q with h0 | hle
    · exact hr0 h0
    · change (q : ℤ) ≤ |r| at hle
      have habs : |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
      have hq : (q : ℤ) = (r.natAbs : ℤ) + 1 := by norm_cast
      rw [habs, hq] at hle
      omega
  · rintro rfl q
    exact Or.inl rfl

private lemma iterAdd_two_intTailSeq (q : ℕ+) : iterAdd 2 (intTailSeq q) = Set.univ := by
  have htwo : (2 : ℕ+) = 1 + 1 := rfl
  rw [htwo, iterAdd_succ, iterAdd_one]
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let a : ℤ := (q : ℤ) + |x|
  let b : ℤ := x - a
  have hqpos : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have ha : a ∈ intTailSeq q := Or.inr (by
    dsimp [a]
    rw [abs_of_nonneg (add_nonneg hqpos (abs_nonneg x))]
    linarith [abs_nonneg x])
  have hb : b ∈ intTailSeq q := Or.inr (by
    dsimp [b, a]
    rw [abs_of_nonpos (by linarith [le_abs_self x])]
    linarith [le_abs_self x])
  exact Set.mem_add.mpr ⟨a, ha, b, hb, by dsimp [b]; ring⟩

/-- Sharpness witness for `Set.iterAdd_iInter_eq_of_isCompact`: `[T2Space]` is essential, as the
indiscrete topology `⊤` on `ℤ` has continuous addition and compact decreasing sets `A_q` whose
`2`-fold sumset fails to commute with the intersection. -/
theorem exists_antitone_isCompact_top_iterAdd_iInter_ne :
    ∃ (A_q : ℕ+ → Set ℤ),
      @ContinuousAdd ℤ ⊤ _ ∧ Antitone A_q ∧ (∀ q, @IsCompact ℤ ⊤ (A_q q)) ∧
        iterAdd 2 (⋂ q, A_q q) ≠ ⋂ q, iterAdd 2 (A_q q) := by
  have hc : @ContinuousAdd ℤ ⊤ _ :=
    @ContinuousAdd.mk ℤ ⊤ _ (@continuous_top (ℤ × ℤ) ℤ _ (@instTopologicalSpaceProd ℤ ℤ ⊤ ⊤))
  refine ⟨intTailSeq, hc, intTailSeq_anti, ?_, ?_⟩
  · intro q f hf hfs
    have h0 : (0 : ℤ) ∈ intTailSeq q := Or.inl rfl
    refine ⟨0, h0, ?_⟩
    have hnhds : @nhds ℤ ⊤ 0 = ⊤ := by
      rw [eq_top_iff]
      intro U hU
      rw [@mem_nhds_iff ℤ ⊤] at hU
      obtain ⟨V, hVU, hVo, hxV⟩ := hU
      rcases (@TopologicalSpace.isOpen_top_iff ℤ V).mp hVo with rfl | rfl
      · exact absurd hxV (Set.notMem_empty 0)
      · exact Filter.mem_top.mpr (Set.eq_univ_of_univ_subset hVU)
    simpa [ClusterPt, hnhds] using hf
  · rw [iInter_intTailSeq]
    have h0 : iterAdd 2 ({0} : Set ℤ) = {0} := by
      have htwo : (2 : ℕ+) = 1 + 1 := rfl
      rw [htwo, iterAdd_succ, iterAdd_one, Set.singleton_add_singleton, add_zero]
    have huniv : (⋂ q : ℕ+, iterAdd 2 (intTailSeq q)) = Set.univ := by
      simp only [iterAdd_two_intTailSeq, Set.iInter_univ]
    rw [h0, huniv]
    intro heq
    have hmem : (1 : ℤ) ∈ ({0} : Set ℤ) := heq ▸ trivial
    exact one_ne_zero (Set.mem_singleton_iff.mp hmem)

/-- Sharpness witness for `Set.iterAdd_iInter_eq_of_finite_rep`: in `(ℤ, +)`, `(0 : ℤ)` has
infinitely many `2`-tuple representations, and `intTailSeq` gives an antitone sequence with
`iterAdd 2 (⋂ q, A_q q) ≠ ⋂ q, iterAdd 2 (A_q q)`. -/
theorem exists_antitone_infinite_rep_iterAdd_iInter_ne :
    ∃ (A_q : ℕ+ → Set ℤ),
      Antitone A_q ∧ ⋂ q, A_q q = {0} ∧ (iterAddRepSet (Set.univ : Set ℤ) 2 0).Infinite ∧
        iterAdd 2 (⋂ q, A_q q) ≠ ⋂ q, iterAdd 2 (A_q q) := by
  refine ⟨intTailSeq, intTailSeq_anti, iInter_intTailSeq, ?_, ?_⟩
  · let f : ℕ → Fin ↑((1 : ℕ+) + 1) → ℤ := fun n i ↦ if i.val = 0 then (n : ℤ) else -(n : ℤ)
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have h0 := congrFun hmn ⟨0, by decide⟩
      simp only [f, ↓reduceIte] at h0
      exact Int.ofNat.inj h0
    have hf_mem : ∀ n, f n ∈ iterAddRepSet (Set.univ : Set ℤ) 2 0 := by
      intro n
      refine ⟨fun _ ↦ trivial, ?_⟩
      change tupleAdd (h := (1 : ℕ+) + 1) (f n) = 0
      rw [tupleAdd_succ, tupleAdd_one]
      simp [f]
    exact (Set.infinite_range_of_injective hf_inj).mono (by
      rintro g ⟨n, rfl⟩
      exact hf_mem n)
  · rw [iInter_intTailSeq]
    have h0 : iterAdd 2 ({0} : Set ℤ) = {0} := by
      have htwo : (2 : ℕ+) = 1 + 1 := rfl
      rw [htwo, iterAdd_succ, iterAdd_one, Set.singleton_add_singleton, add_zero]
    have huniv : (⋂ q : ℕ+, iterAdd 2 (intTailSeq q)) = Set.univ := by
      simp only [iterAdd_two_intTailSeq, Set.iInter_univ]
    rw [h0, huniv]
    intro heq
    have hmem : (1 : ℤ) ∈ ({0} : Set ℤ) := heq ▸ trivial
    exact one_ne_zero (Set.mem_singleton_iff.mp hmem)

/-- Standard Lean axioms maximal sumset nonbasis witness in `ℤ`: `{n : ℤ | Even n}` is a maximal
  sumset
nonbasis of order `2` with infinite complement, and admits a strictly decreasing approximating
sequence `A_q` whose `2`-fold sumset fails to commute with the intersection. -/
theorem isMaximalSumsetNonbasis_even_int :
    IsMaximalSumsetNonbasis 2 {n : ℤ | Even n} ∧
      ({n : ℤ | Even n}ᶜ : Set ℤ).Infinite ∧
      ∃ A_q : ℕ+ → Set ℤ, StrictAnti A_q ∧ ⋂ q, A_q q = {n : ℤ | Even n} ∧
        iterAdd 2 {n : ℤ | Even n} ≠ ⋂ q, iterAdd 2 (A_q q) := by
  have htwo : (2 : ℕ+) = 1 + 1 := rfl
  have hnot : ¬ IsSumsetBasisOfOrder 2 {n : ℤ | Even n} := by
    intro hbasis
    have h1 : (1 : ℤ) ∈ iterAdd 2 {n : ℤ | Even n} := by
      rw [isSumsetBasisOfOrder_iff] at hbasis
      exact hbasis ▸ trivial
    rw [htwo, iterAdd_succ, iterAdd_one, Set.mem_add] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    have hev : Even (1 : ℤ) := hab ▸ ha.add hb
    exact Int.not_even_one hev
  have hmax : IsMaximalSumsetNonbasis 2 {n : ℤ | Even n} := by
    rw [isMaximalSumsetNonbasis_iff_forall_insert]
    refine ⟨hnot, fun b hb ↦ ?_⟩
    rw [isSumsetBasisOfOrder_iff, htwo, iterAdd_succ, iterAdd_one]
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases Int.even_or_odd x with hx | hx
    · exact Set.mem_add.mpr ⟨x, Or.inr hx, 0, Or.inr Even.zero, add_zero x⟩
    · have hb_odd : Odd b := Int.not_even_iff_odd.mp hb
      have hdiff_even : Even (x - b) := hx.sub_odd hb_odd
      exact Set.mem_add.mpr ⟨x - b, Or.inr hdiff_even, b, Or.inl rfl, sub_add_cancel x b⟩
  have hinf : ({n : ℤ | Even n}ᶜ : Set ℤ).Infinite := by
    have hinj : Function.Injective (fun k : ℕ ↦ (2 : ℤ) * k + 1) := by
      intro m n h
      have h' : (2 : ℤ) * m + 1 = 2 * n + 1 := h
      omega
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro y ⟨k, rfl⟩
      exact Int.not_even_iff_odd.mpr ⟨k, rfl⟩)
  obtain ⟨A_q, hstrict, hinter⟩ := (exists_strictAnti_iInter_eq_iff_infinite_compl _).mpr hinf
  exact ⟨hmax, hinf, A_q, hstrict, hinter,
    hmax.iterAdd_ne_iInter_iterAdd hstrict.isAsympStrictAnti hinter⟩

end Witnesses

end Set

namespace MeasureTheory

/-- Positive compact-interval and Lebesgue-measure witness on `ℝ`: for `A_q q = [0, 1 + 1 / q]`
and any `h : ℕ+`, `Set.iterAdd h` commutes with `⋂ q, A_q q = [0, 1]` and Lebesgue measure
converges continuously to `volume (Set.iterAdd h [0, 1]) = h`. -/
theorem volume_iterAdd_iInter_Icc_zero_witness (h : ℕ+) :
    let A_q : ℕ+ → Set ℝ := fun q ↦ Set.Icc 0 (1 + (q : ℝ)⁻¹)
    Antitone A_q ∧ (∀ q, IsCompact (A_q q)) ∧ (⋂ q, A_q q) = Set.Icc 0 1 ∧
      Set.iterAdd h (⋂ q, A_q q) = ⋂ q, Set.iterAdd h (A_q q) ∧
      volume (Set.iterAdd h (⋂ q, A_q q)) = (h : ℝ≥0∞) ∧
      volume.real (Set.iterAdd h (⋂ q, A_q q)) = (h : ℝ) := by
  intro A_q
  have hanti : Antitone A_q := by
    intro p q hpq
    apply Set.Icc_subset_Icc_right
    have hpq' : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.pos
    linarith [inv_anti₀ hppos hpq']
  have hcomp : ∀ q, IsCompact (A_q q) := fun _ ↦ isCompact_Icc
  have hinter : (⋂ q, A_q q) = Set.Icc 0 1 := Set.iInter_Icc_zero_one_add_inv
  have hcomm : Set.iterAdd h (⋂ q, A_q q) = ⋂ q, Set.iterAdd h (A_q q) :=
    Set.iterAdd_iInter_eq_of_isCompact h hanti hcomp
  let θq : ℕ+ → ℝ≥0 := fun q ↦ ⟨(h : ℝ) * (1 + (q : ℝ)⁻¹), by positivity⟩
  have htend : Tendsto θq atTop (𝓝 (h : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    have hval : Tendsto (fun q : ℕ+ ↦ (q : ℕ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun n ↦
        ⟨Nat.succPNat n, fun q hq ↦ by
          rw [← PNat.coe_le_coe, Nat.succPNat_coe] at hq
          omega⟩
    have hinv : Tendsto (fun q : ℕ+ ↦ (q : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hval)
    have hlim : Tendsto (fun q : ℕ+ ↦ (h : ℝ) * (1 + (q : ℝ)⁻¹)) atTop (𝓝 ((h : ℝ) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
    have hlim' : Tendsto (fun q : ℕ+ ↦ (h : ℝ) * (1 + (q : ℝ)⁻¹)) atTop
        (𝓝 (((h : ℕ) : ℝ≥0) : ℝ)) := by
      simpa only [add_zero, mul_one, NNReal.coe_natCast] using hlim
    exact hlim'
  have hmeas : ∀ q, volume (Set.iterAdd h (A_q q)) = (θq q : ℝ≥0∞) := by
    intro q
    rw [Set.iterAdd_Icc_zero h (by positivity), Real.volume_Icc, sub_zero]
    rw [ENNReal.ofReal_eq_coe_nnreal]
    rfl
  obtain ⟨hvol, hreal⟩ := measure_iterAdd_iInter_eq_of_isCompact volume h (h : ℝ≥0) θq htend
    hanti hcomp hmeas
  exact ⟨hanti, hcomp, hinter, hcomm, by simpa using hvol, by simpa using hreal⟩

end MeasureTheory
