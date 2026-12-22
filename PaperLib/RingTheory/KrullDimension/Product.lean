module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Sum.Order
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.Order.KrullDimension

import PaperLib.RingTheory.Localization.TotalFractions
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Krull Dimension of Poset Sums, Monotone Unions, Ring Products, and Ideal Quotients

This module develops the order-theoretic and ring-theoretic calculus of Krull dimension across
disjoint and lexicographic poset sums, arbitrary unions of upper or lower sets, ideal quotients and
minimal-prime decompositions over arbitrary commutative rings, finite direct products of
commutative semirings, local-to-global localization suprema, and the Gilmer–Maroscia countable
product counterexample:

* **Poset disjoint sums, lexicographic sums, and monotone unions**:
  In a disjoint sum `α ⊕ β` of preordered sets, elements of distinct summands are mutually
  incomparable, so `Order.height` and `Order.coheight` are preserved along `Sum.inl` and `Sum.inr`
  and `Order.krullDim (α ⊕ β) = max (Order.krullDim α) (Order.krullDim β)`. In a lexicographic sum
  `α ⊕ₗ β` of nonempty preordered sets, strict chain concatenation and transition splitting give
  `Order.krullDim (α ⊕ₗ β) = Order.krullDim α + Order.krullDim β + 1`, while empty left or right
  summands collapse to the complementary factor. For any family of upper sets (or any family of
  lower sets) `s : ι → Set α`, every strict chain in `⋃ i, s i` lies entirely inside a single
  member `s i`, yielding `Order.krullDim (⋃ i, s i) = ⨆ i, Order.krullDim (s i)`. A concrete
  witness in `PrimeSpectrum ℤ` shows that mixing a lower singleton `{(0)}` and an upper singleton
  `{(2)}` raises the Krull dimension from `0` to `1`.
* **Radical, power, intersection, product, and minimal-prime quotient dimensions**:
  Identifying `PrimeSpectrum (R ⧸ I)` order-isomorphically with the upper set
  `PrimeSpectrum.zeroLocus I` shows that quotienting by `I.radical` or `I ^ n` (`n ≠ 0`) preserves
  Krull dimension (whereas at `n = 0` any proper ideal `I ≠ ⊤` satisfies
  `ringKrullDim (R ⧸ I ^ 0) = ⊥ ≠ ringKrullDim (R ⧸ I)`), that binary and finite intersections or
  products of ideals turn into maxima and suprema of quotient dimensions, and that over an
  arbitrary (not necessarily Noetherian) commutative ring `R`,
  `ringKrullDim (R ⧸ I) = ⨆ p ∈ I.minimalPrimes, ringKrullDim (R ⧸ p)` and
  `ringKrullDim R = ⨆ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p)`.
* **Finite products of commutative semirings and local-to-global suprema**:
  Upgrading `PrimeSpectrum.primeSpectrumProd` to an order isomorphism
  `PrimeSpectrum.primeSpectrumProdOrderIso :
    PrimeSpectrum (R × S) ≃o PrimeSpectrum R ⊕ PrimeSpectrum S`
  yields `ringKrullDim (R × S) = max (ringKrullDim R) (ringKrullDim S)` and
  `ringKrullDim (∀ i, R i) = ⨆ i, ringKrullDim (R i)` for finite families of commutative
  semirings, together with `Ring.KrullDimLE` characterizations. Over any commutative ring `R`,
  `ringKrullDim R` equals the supremum of `ringKrullDim (Localization.AtPrime p)` over all prime
  ideals `p` as well as over all maximal ideals `m`.
* **Gilmer–Maroscia infinite product counterexample**:
  Each truncated polynomial ring `Ring.gilmerZeroDimFactor n = ℚ[X] ⧸ (X ^ (n + 1))` has Krull
  dimension `0`, so `⨆ n : ℕ, ringKrullDim (Ring.gilmerZeroDimFactor n) = 0`, yet the countable
  direct product `∀ n : ℕ, Ring.gilmerZeroDimFactor n` contains a non-nilpotent element in its
  Jacobson radical and therefore satisfies `1 ≤ ringKrullDim (∀ n : ℕ, Ring.gilmerZeroDimFactor n)`.

## Main declarations

* `Order.height_inl`, `Order.height_inr`, `Order.coheight_inl`, `Order.coheight_inr`,
  `Order.krullDim_sum`, `Order.krullDimLE_sum_iff`: height, coheight, and Krull dimension of
  disjoint sums `α ⊕ β`.
* `Order.height_toLex_inl`, `Order.coheight_toLex_inr`, `Order.krullDim_sumLex_of_isEmpty_left`,
  `Order.krullDim_sumLex_of_isEmpty_right`, `Order.krullDim_sumLex_of_nonempty`: height, coheight,
  and Krull dimension of lexicographic sums `α ⊕ₗ β`.
* `Order.krullDim_iUnion_of_isUpperSet`, `Order.krullDim_iUnion_of_isLowerSet`,
  `Order.krullDim_union_of_isLowerSet`: Krull dimension of arbitrary unions of upper sets and
  arbitrary or binary unions of lower sets.
* `PrimeSpectrum.intBotSingleton`, `PrimeSpectrum.intSpanTwoPoint`,
  `PrimeSpectrum.intSpanTwoSingleton`, `PrimeSpectrum.isLowerSet_intBotSingleton`,
  `PrimeSpectrum.isUpperSet_intSpanTwoSingleton`, `PrimeSpectrum.krullDim_intBotSingleton`,
  `PrimeSpectrum.krullDim_intSpanTwoSingleton`,
  `PrimeSpectrum.krullDim_intBotSingleton_union_intSpanTwoSingleton`,
  `PrimeSpectrum.krullDim_intBotSingleton_union_intSpanTwoSingleton_gt_max`: mixed-direction union
  sharpness witness in `PrimeSpectrum ℤ`.
* `PrimeSpectrum.isUpperSet_zeroLocus`, `PrimeSpectrum.zeroLocus_eq_biUnion_minimalPrimes`,
  `ringKrullDim_quotient_top`, `ringKrullDim_quotient_bot`, `ringKrullDim_quotient_radical`,
  `ringKrullDim_quotient_pow_zero_ne`, `ringKrullDim_quotient_inf`,
  `ringKrullDim_quotient_mul`, `ringKrullDim_quotient_biInf_finset`, `ringKrullDim_quotient_iInf`,
  `ringKrullDim_quotient_finset_prod`, `ringKrullDim_quotient_fintype_prod`,
  `ringKrullDim_quotient_eq_iSup_minimalPrimes`, `ringKrullDim_eq_iSup_minimalPrimes`: quotient
  and minimal-prime Krull dimension formulas.
* `PrimeSpectrum.primeSpectrumProdOrderIso`, `ringKrullDim_prod`, `Ring.krullDimLE_prod_iff`,
  `ringKrullDim_pi`, `Ring.krullDimLE_pi_iff`, `ringKrullDim_eq_iSup_localization_atPrime`,
  `ringKrullDim_eq_iSup_localization_maximal`: finite semiring products and local-to-global
  suprema.
* `Ring.gilmerZeroDimFactor`, `Ring.ringKrullDim_gilmerZeroDimFactor`,
  `Ring.iSup_ringKrullDim_gilmerZeroDimFactor`,
  `Ring.one_le_ringKrullDim_pi_gilmerZeroDimFactor`,
  `Ring.ringKrullDim_pi_gilmerZeroDimFactor_ne_iSup`: Gilmer–Maroscia countable product
  counterexample.
-/

public section

/-! ### Poset disjoint sums, lexicographic sums, and monotone unions -/

namespace Order

section Sum

variable {α β : Type*} [Preorder α] [Preorder β]

/-- In a disjoint sum `α ⊕ β` of preordered sets, the height of `Sum.inl x` equals `height x`. -/
@[simp, grind =]
theorem height_inl (x : α) : height (Sum.inl x : α ⊕ β) = height x := by
  symm
  refine height_eq_of_strictMono Sum.inl Sum.inl_strictMono ?_ x
  rintro a (a' | b') h
  · exact ⟨a', Sum.inl_lt_inl_iff.mp h, rfl⟩
  · exact (Sum.not_inr_lt_inl h).elim

/-- In a disjoint sum `α ⊕ β` of preordered sets, the height of `Sum.inr y` equals `height y`. -/
@[simp, grind =]
theorem height_inr (y : β) : height (Sum.inr y : α ⊕ β) = height y := by
  symm
  refine height_eq_of_strictMono Sum.inr Sum.inr_strictMono ?_ y
  rintro b (a' | b') h
  · exact (Sum.not_inl_lt_inr h).elim
  · exact ⟨b', Sum.inr_lt_inr_iff.mp h, rfl⟩

/-- In a disjoint sum `α ⊕ β` of preordered sets, the coheight of `Sum.inl x` equals
`coheight x`. -/
@[simp, grind =]
theorem coheight_inl (x : α) : coheight (Sum.inl x : α ⊕ β) = coheight x := by
  symm
  refine coheight_eq_of_strictMono Sum.inl Sum.inl_strictMono ?_ x
  rintro a (a' | b') h
  · exact ⟨a', Sum.inl_lt_inl_iff.mp h, rfl⟩
  · exact (Sum.not_inl_lt_inr h).elim

/-- In a disjoint sum `α ⊕ β` of preordered sets, the coheight of `Sum.inr y` equals
`coheight y`. -/
@[simp, grind =]
theorem coheight_inr (y : β) : coheight (Sum.inr y : α ⊕ β) = coheight y := by
  symm
  refine coheight_eq_of_strictMono Sum.inr Sum.inr_strictMono ?_ y
  rintro b (a' | b') h
  · exact (Sum.not_inr_lt_inl h).elim
  · exact ⟨b', Sum.inr_lt_inr_iff.mp h, rfl⟩

variable (α β) in
/-- The Krull dimension of the disjoint sum `α ⊕ β` of two preordered sets is the maximum of their
Krull dimensions. -/
@[simp, grind =]
theorem krullDim_sum : krullDim (α ⊕ β) = max (krullDim α) (krullDim β) := by
  rw [krullDim_eq_iSup_height, iSup_sum]
  simp only [height_inl, height_inr, ← krullDim_eq_iSup_height]

/-- A disjoint sum `α ⊕ β` has Krull dimension at most `n` if and only if both `α` and `β` have
Krull dimension at most `n`. -/
@[simp, grind =]
theorem krullDimLE_sum_iff {n : ℕ} :
    KrullDimLE n (α ⊕ β) ↔ KrullDimLE n α ∧ KrullDimLE n β := by
  rw [krullDimLE_iff, krullDimLE_iff, krullDimLE_iff, krullDim_sum, max_le_iff]

/-- Disjoint sums preserve upper bounds `KrullDimLE n` on order Krull dimension. -/
instance instKrullDimLESum {n : ℕ} [KrullDimLE n α] [KrullDimLE n β] : KrullDimLE n (α ⊕ β) :=
  krullDimLE_sum_iff.mpr ⟨‹_›, ‹_›⟩

end Sum

section SumLex

variable {α β : Type*} [Preorder α] [Preorder β]

/-- In a lexicographic sum `α ⊕ₗ β`, the height of a left summand element `toLex (Sum.inl x)`
equals `height x`. -/
@[simp]
theorem height_toLex_inl (x : α) : height (toLex (Sum.inl x : α ⊕ β)) = height x := by
  symm
  refine height_eq_of_strictMono (toLex ∘ Sum.inl) Sum.Lex.inl_strictMono ?_ x
  intro a z h
  rcases h1 : ofLex z with a' | b'
  · have hz : z = toLex (Sum.inl a') := by rw [← h1, toLex_ofLex]
    rw [hz, Function.comp_apply] at h
    exact ⟨a', Sum.Lex.inl_lt_inl_iff.mp h, hz.symm⟩
  · have hz : z = toLex (Sum.inr b') := by rw [← h1, toLex_ofLex]
    rw [hz, Function.comp_apply] at h
    exact (Sum.Lex.not_inr_lt_inl h).elim

/-- In a lexicographic sum `α ⊕ₗ β`, the coheight of a right summand element `toLex (Sum.inr y)`
equals `coheight y`. -/
@[simp]
theorem coheight_toLex_inr (y : β) : coheight (toLex (Sum.inr y : α ⊕ β)) = coheight y := by
  symm
  refine coheight_eq_of_strictMono (toLex ∘ Sum.inr) Sum.Lex.inr_strictMono ?_ y
  intro b z h
  rcases h1 : ofLex z with a' | b'
  · have hz : z = toLex (Sum.inl a') := by rw [← h1, toLex_ofLex]
    rw [hz, Function.comp_apply] at h
    exact (Sum.Lex.not_inr_lt_inl h).elim
  · have hz : z = toLex (Sum.inr b') := by rw [← h1, toLex_ofLex]
    rw [hz, Function.comp_apply] at h
    exact ⟨b', Sum.Lex.inr_lt_inr_iff.mp h, hz.symm⟩

/-- Order isomorphism `β ≃o α ⊕ₗ β` when the left summand `α` is empty. -/
private def sumLexOrderIsoOfIsEmptyLeft [IsEmpty α] : β ≃o α ⊕ₗ β where
  toFun b := toLex (Sum.inr b)
  invFun z := (ofLex z).elim isEmptyElim id
  left_inv _ := rfl
  right_inv z := by
    rcases h : ofLex z with a | b
    · exact isEmptyElim a
    · rw [← toLex_ofLex z, h]
      rfl
  map_rel_iff' := Sum.Lex.inr_le_inr_iff

/-- Order isomorphism `α ≃o α ⊕ₗ β` when the right summand `β` is empty. -/
private def sumLexOrderIsoOfIsEmptyRight [IsEmpty β] : α ≃o α ⊕ₗ β where
  toFun a := toLex (Sum.inl a)
  invFun z := (ofLex z).elim id isEmptyElim
  left_inv _ := rfl
  right_inv z := by
    rcases h : ofLex z with a | b
    · rw [← toLex_ofLex z, h]
      rfl
    · exact isEmptyElim b
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

variable (α β) in
/-- When `α` is empty, the lexicographic sum `α ⊕ₗ β` has the same Krull dimension as `β`. -/
@[simp]
theorem krullDim_sumLex_of_isEmpty_left [IsEmpty α] : krullDim (α ⊕ₗ β) = krullDim β :=
  (krullDim_eq_of_orderIso sumLexOrderIsoOfIsEmptyLeft).symm

variable (α β) in
/-- When `β` is empty, the lexicographic sum `α ⊕ₗ β` has the same Krull dimension as `α`. -/
@[simp]
theorem krullDim_sumLex_of_isEmpty_right [IsEmpty β] : krullDim (α ⊕ₗ β) = krullDim α :=
  (krullDim_eq_of_orderIso sumLexOrderIsoOfIsEmptyRight).symm

private lemma getLeft_lt_getLeft {x y : α ⊕ₗ β} (hx : (ofLex x).isLeft)
    (hy : (ofLex y).isLeft) (hxy : x < y) :
    (ofLex x).getLeft hx < (ofLex y).getLeft hy := by
  cases x using Lex.rec with
  | h s₁ =>
    cases y using Lex.rec with
    | h s₂ =>
      rcases s₁ with a₁ | b₁
      · rcases s₂ with a₂ | b₂
        · exact Sum.Lex.inl_lt_inl_iff.mp hxy
        · simp at hy
      · simp at hx

private lemma getRight_lt_getRight {x y : α ⊕ₗ β} (hx : (ofLex x).isRight)
    (hy : (ofLex y).isRight) (hxy : x < y) :
    (ofLex x).getRight hx < (ofLex y).getRight hy := by
  cases x using Lex.rec with
  | h s₁ =>
    cases y using Lex.rec with
    | h s₂ =>
      rcases s₁ with a₁ | b₁
      · simp at hx
      · rcases s₂ with a₂ | b₂
        · simp at hy
        · exact Sum.Lex.inr_lt_inr_iff.mp hxy

/-- Extract a strict chain in `α` from a strict chain in `α ⊕ₗ β` whose entries all lie in the
left summand. -/
private def ltSeriesOfAllLeft (z : LTSeries (α ⊕ₗ β)) (hL : ∀ i, (ofLex (z i)).isLeft) :
    LTSeries α where
  length := z.length
  toFun i := (ofLex (z i)).getLeft (hL i)
  step i := getLeft_lt_getLeft (hL i.castSucc) (hL i.succ) (z.step i)

/-- Extract a strict chain in `β` from a strict chain in `α ⊕ₗ β` whose entries all lie in the
right summand. -/
private def ltSeriesOfAllRight (z : LTSeries (α ⊕ₗ β)) (hR : ∀ i, (ofLex (z i)).isRight) :
    LTSeries β where
  length := z.length
  toFun i := (ofLex (z i)).getRight (hR i)
  step i := getRight_lt_getRight (hR i.castSucc) (hR i.succ) (z.step i)

private lemma not_isRight_and_le_isLeft {x y : α ⊕ₗ β} (hxy : x ≤ y)
    (hx : (ofLex x).isRight) (hy : (ofLex y).isLeft) : False := by
  cases x using Lex.rec with
  | h s₁ =>
    cases y using Lex.rec with
    | h s₂ =>
      rcases s₁ with a | b
      · simp at hx
      · rcases s₂ with a' | b'
        · exact Sum.Lex.not_inr_le_inl hxy
        · simp at hy

private lemma ltSeries_sumLex_length_le [Nonempty α] [Nonempty β] (z : LTSeries (α ⊕ₗ β)) :
    (z.length : WithBot ℕ∞) ≤ krullDim α + krullDim β + 1 := by
  classical
  have hα0 : 0 ≤ krullDim α := krullDim_nonneg
  have hβ0 : 0 ≤ krullDim β := krullDim_nonneg
  by_cases hallL : ∀ i, (ofLex (z i)).isLeft
  · calc (z.length : WithBot ℕ∞) = (ltSeriesOfAllLeft z hallL).length := rfl
      _ ≤ krullDim α := LTSeries.length_le_krullDim (ltSeriesOfAllLeft z hallL)
      _ ≤ krullDim α + (krullDim β + 1) := le_add_of_nonneg_right (add_nonneg hβ0 zero_le_one)
      _ = krullDim α + krullDim β + 1 := (add_assoc _ _ _).symm
  · push Not at hallL
    obtain ⟨iR, hiR⟩ := hallL
    have hiR' : (ofLex (z iR)).isRight = true := by
      rcases h : ofLex (z iR) with a | b
      · simp [h] at hiR
      · rfl
    by_cases hallR : ∀ i, (ofLex (z i)).isRight
    · calc (z.length : WithBot ℕ∞) = (ltSeriesOfAllRight z hallR).length := rfl
        _ ≤ krullDim β := LTSeries.length_le_krullDim (ltSeriesOfAllRight z hallR)
        _ ≤ krullDim α + krullDim β := le_add_of_nonneg_left hα0
        _ ≤ krullDim α + krullDim β + 1 := le_add_of_nonneg_right zero_le_one
    · push Not at hallR
      obtain ⟨iL, hiL⟩ := hallR
      have hiL' : (ofLex (z iL)).isLeft = true := by
        rcases h : ofLex (z iL) with a | b
        · rfl
        · simp [h] at hiL
      let S : Finset (Fin (z.length + 1)) := Finset.univ.filter fun i ↦ (ofLex (z i)).isLeft
      have hSne : S.Nonempty := ⟨iL, by simp [S, hiL']⟩
      let r : Fin (z.length + 1) := S.max' hSne
      have hrL : (ofLex (z r)).isLeft = true := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hr_lt_iR : r < iR :=
        lt_of_not_ge fun hge ↦ not_isRight_and_le_isLeft (z.monotone hge) hiR' hrL
      have h_le_r : ∀ i ≤ r, (ofLex (z i)).isLeft = true := by
        intro i hi
        rcases h : ofLex (z i) with a | b
        · rfl
        · exact (not_isRight_and_le_isLeft (z.monotone hi) (by simp [h]) hrL).elim
      have h_gt_r : ∀ i, r < i → (ofLex (z i)).isRight = true := by
        intro i hi
        rcases h : ofLex (z i) with a | b
        · exact (not_le_of_gt hi (S.le_max' i (by simp [S, h]))).elim
        · rfl
      let r1 : Fin (z.length + 1) :=
        ⟨r.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le hr_lt_iR (Nat.lt_succ_iff.mp iR.isLt))⟩
      let p := ltSeriesOfAllLeft (z.take r) fun i ↦
        h_le_r _ (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp i.isLt))
      let q := ltSeriesOfAllRight (z.drop r1) fun i ↦
        h_gt_r _ (by simp [Fin.lt_def, r1]; omega)
      have hlen : z.length = p.length + q.length + 1 := by
        have hr_lt : r.val < z.length := lt_of_lt_of_le hr_lt_iR (Nat.lt_succ_iff.mp iR.isLt)
        simp only [p, q, ltSeriesOfAllLeft, ltSeriesOfAllRight, RelSeries.take_length,
          RelSeries.drop_length, r1]
        omega
      calc (z.length : WithBot ℕ∞)
          = (p.length : WithBot ℕ∞) + (q.length : WithBot ℕ∞) + 1 := by
            rw [hlen]; push_cast; rfl
        _ ≤ krullDim α + krullDim β + 1 := by
            gcongr
            · exact LTSeries.length_le_krullDim p
            · exact LTSeries.length_le_krullDim q

variable (α β) in
/-- For nonempty preordered sets `α` and `β`, the Krull dimension of their lexicographic sum
`α ⊕ₗ β` satisfies `krullDim (α ⊕ₗ β) = krullDim α + krullDim β + 1`. -/
@[simp]
theorem krullDim_sumLex_of_nonempty [Nonempty α] [Nonempty β] :
    krullDim (α ⊕ₗ β) = krullDim α + krullDim β + 1 := by
  refine le_antisymm (iSup_le ltSeries_sumLex_length_le) ?_
  rw [krullDim_eq_iSup_length (α := α), krullDim_eq_iSup_length (α := β),
    krullDim_eq_iSup_length (α := α ⊕ₗ β), ← WithBot.coe_one, ← WithBot.coe_add,
    ← WithBot.coe_add, WithBot.coe_le_coe, ENat.add_iSup, ENat.iSup_add]
  refine iSup_le fun q ↦ ?_
  rw [ENat.iSup_add, ENat.iSup_add]
  refine iSup_le fun p ↦ ?_
  let p' : LTSeries (α ⊕ₗ β) := p.map (toLex ∘ Sum.inl) Sum.Lex.inl_strictMono
  let q' : LTSeries (α ⊕ₗ β) := q.map (toLex ∘ Sum.inr) Sum.Lex.inr_strictMono
  have hconn : p'.last < q'.head := Sum.Lex.inl_lt_inr p.last q.head
  refine le_trans ?_ (le_iSup (fun r : LTSeries (α ⊕ₗ β) ↦ (r.length : ℕ∞)) (p'.append q' hconn))
  simp [p', q']

end SumLex

section MonotoneUnions

variable {α : Type*} [Preorder α]

/-- The Krull dimension of an arbitrary union of upper sets in a preordered set equals the supremum
of their Krull dimensions. -/
theorem krullDim_iUnion_of_isUpperSet {ι : Sort*} {s : ι → Set α}
    (hs : ∀ i, IsUpperSet (s i)) :
    krullDim (⋃ i, s i) = ⨆ i, krullDim (s i) := by
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun i ↦
    krullDim_le_of_strictMono (Set.inclusion (Set.subset_iUnion s i)) fun _ _ h ↦ h)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp p.head.property
  let q : LTSeries (s i) :=
    { length := p.length
      toFun := fun k ↦ ⟨(p k).val, hs i (p.head_le k) hi⟩
      step := fun k ↦ p.step k }
  exact le_iSup_of_le i (LTSeries.length_le_krullDim q)

/-- The Krull dimension of an arbitrary union of lower sets in a preordered set equals the supremum
of their Krull dimensions. -/
theorem krullDim_iUnion_of_isLowerSet {ι : Sort*} {s : ι → Set α}
    (hs : ∀ i, IsLowerSet (s i)) :
    krullDim (⋃ i, s i) = ⨆ i, krullDim (s i) := by
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun i ↦
    krullDim_le_of_strictMono (Set.inclusion (Set.subset_iUnion s i)) fun _ _ h ↦ h)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp p.last.property
  let q : LTSeries (s i) :=
    { length := p.length
      toFun := fun k ↦ ⟨(p k).val, hs i (p.monotone (Fin.le_last k)) hi⟩
      step := fun k ↦ p.step k }
  exact le_iSup_of_le i (LTSeries.length_le_krullDim q)

/-- The Krull dimension of the union of two lower sets in a preordered set equals the maximum of
their Krull dimensions. -/
theorem krullDim_union_of_isLowerSet {s t : Set α} (hs : IsLowerSet s) (ht : IsLowerSet t) :
    krullDim (s ∪ t : Set α) = max (krullDim s) (krullDim t) := by
  have hunion : s ∪ t = ⋃ b : Bool, cond b s t := by
    ext x; simp [Bool.exists_bool, Or.comm]
  rw [hunion, krullDim_iUnion_of_isLowerSet (Bool.forall_bool.mpr ⟨ht, hs⟩), iSup_bool_eq]
  rfl

end MonotoneUnions

end Order

/-! ### Sharpness witness for mixed-direction unions in `PrimeSpectrum ℤ` -/

namespace PrimeSpectrum

/-- The singleton subset `{(0)}` of `PrimeSpectrum ℤ` consisting of the generic point `⊥`. -/
def intBotSingleton : Set (PrimeSpectrum ℤ) :=
  {⟨⊥, Ideal.isPrime_bot⟩}

/-- Definitional unfolding of `PrimeSpectrum.intBotSingleton`. -/
theorem intBotSingleton_def :
    intBotSingleton = ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum ℤ)) := by
  rfl

/-- The closed point `(2)` of `PrimeSpectrum ℤ`. -/
def intSpanTwoPoint : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(2 : ℤ)},
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)⟩

/-- The underlying prime ideal of `PrimeSpectrum.intSpanTwoPoint` is `Ideal.span {(2 : ℤ)}`. -/
@[simp, grind =]
theorem intSpanTwoPoint_asIdeal : intSpanTwoPoint.asIdeal = Ideal.span {(2 : ℤ)} := by
  rfl

/-- The singleton subset `{(2)}` of `PrimeSpectrum ℤ` consisting of the closed point generated by
`2`. -/
def intSpanTwoSingleton : Set (PrimeSpectrum ℤ) :=
  {intSpanTwoPoint}

/-- Definitional unfolding of `PrimeSpectrum.intSpanTwoSingleton`. -/
theorem intSpanTwoSingleton_def :
    intSpanTwoSingleton = ({intSpanTwoPoint} : Set (PrimeSpectrum ℤ)) := by
  rfl

/-- In `PrimeSpectrum ℤ`, the singleton `{(0)}` is a lower set. -/
theorem isLowerSet_intBotSingleton : IsLowerSet intBotSingleton := by
  rintro p q hpq hp
  rw [intBotSingleton_def, Set.mem_singleton_iff] at hp ⊢
  subst hp
  exact le_antisymm hpq bot_le

/-- In `PrimeSpectrum ℤ`, the singleton `{(2)}` is an upper set. -/
theorem isUpperSet_intSpanTwoSingleton : IsUpperSet intSpanTwoSingleton := by
  rintro p q hpq hp
  rw [intSpanTwoSingleton_def, Set.mem_singleton_iff] at hp ⊢
  subst hp
  have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    Prime.isMaximal_span_singleton (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  exact PrimeSpectrum.ext (hmax.eq_of_le q.isPrime.ne_top hpq).symm

/-- The lower singleton `{(0)}` in `PrimeSpectrum ℤ` has Krull dimension `0`. -/
@[simp, grind =]
theorem krullDim_intBotSingleton : Order.krullDim intBotSingleton = 0 := by
  have : Nonempty intBotSingleton := ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩⟩
  have : Subsingleton intBotSingleton := Set.subsingleton_singleton.coe_sort
  exact Order.krullDim_eq_zero

/-- The upper singleton `{(2)}` in `PrimeSpectrum ℤ` has Krull dimension `0`. -/
@[simp, grind =]
theorem krullDim_intSpanTwoSingleton : Order.krullDim intSpanTwoSingleton = 0 := by
  have : Nonempty intSpanTwoSingleton := ⟨⟨intSpanTwoPoint, rfl⟩⟩
  have : Subsingleton intSpanTwoSingleton := Set.subsingleton_singleton.coe_sort
  exact Order.krullDim_eq_zero

/-- Although `{(0)}` is a lower set of Krull dimension `0` and `{(2)}` is an upper set of Krull
dimension `0`, their union in `PrimeSpectrum ℤ` has Krull dimension `1`. -/
@[simp]
theorem krullDim_intBotSingleton_union_intSpanTwoSingleton :
    Order.krullDim (intBotSingleton ∪ intSpanTwoSingleton : Set (PrimeSpectrum ℤ)) = 1 := by
  let p₀ : (intBotSingleton ∪ intSpanTwoSingleton : Set (PrimeSpectrum ℤ)) :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩, Or.inl rfl⟩
  let p₁ : (intBotSingleton ∪ intSpanTwoSingleton : Set (PrimeSpectrum ℤ)) :=
    ⟨intSpanTwoPoint, Or.inr rfl⟩
  have hlt : p₀ < p₁ := by
    change (⊥ : Ideal ℤ) < Ideal.span {(2 : ℤ)}
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.mem_span_singleton_self (2 : ℤ)
    simp at h2
  refine le_antisymm ?_ (Order.one_le_krullDim_iff.mpr ⟨p₀, p₁, hlt⟩)
  rw [Order.krullDim_le_one_iff]
  rintro ⟨x, hx⟩
  rw [intBotSingleton_def, intSpanTwoSingleton_def] at hx
  rcases hx with rfl | rfl
  · left
    rintro ⟨y, hy⟩ hy_le
    rw [intBotSingleton_def, intSpanTwoSingleton_def] at hy
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact (not_le_of_gt hlt hy_le).elim
  · right
    rintro ⟨y, hy⟩ hy_ge
    rw [intBotSingleton_def, intSpanTwoSingleton_def] at hy
    rcases hy with rfl | rfl
    · exact (not_le_of_gt hlt hy_ge).elim
    · exact le_rfl

/-- Sharpness of directional uniformity in `Order.krullDim_union_of_isUpperSet` and
`Order.krullDim_union_of_isLowerSet`: the union of a lower set and an upper set in
`PrimeSpectrum ℤ` has Krull dimension strictly larger than the maximum of their dimensions. -/
theorem krullDim_intBotSingleton_union_intSpanTwoSingleton_gt_max :
    max (Order.krullDim intBotSingleton) (Order.krullDim intSpanTwoSingleton) <
      Order.krullDim (intBotSingleton ∪ intSpanTwoSingleton : Set (PrimeSpectrum ℤ)) := by
  simp

end PrimeSpectrum

/-! ### Radical, power, intersection, product, and minimal-prime quotient dimensions -/

namespace PrimeSpectrum

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Every Zariski closed subset `PrimeSpectrum.zeroLocus s` is an upper set with respect to ideal
inclusion in `PrimeSpectrum R`. -/
theorem isUpperSet_zeroLocus (s : Set R) : IsUpperSet (zeroLocus s) :=
  fun _ _ hpq hp ↦ Set.Subset.trans hp hpq

/-- For any ideal `I` of a commutative semiring `R`, the closed locus `zeroLocus I` is the union of
the closed loci `zeroLocus p` as `p` ranges over the minimal primes of `I`. -/
theorem zeroLocus_eq_biUnion_minimalPrimes (I : Ideal R) :
    zeroLocus (I : Set R) = ⋃ p ∈ I.minimalPrimes, zeroLocus (p : Set R) := by
  ext q
  simp only [mem_zeroLocus, Set.mem_iUnion, SetLike.coe_subset_coe]
  refine ⟨fun hIq ↦ ?_, fun ⟨p, hp, hpq⟩ ↦ hp.le.trans hpq⟩
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hIq
  exact ⟨p, hp, hpq⟩

end CommSemiring

end PrimeSpectrum

section QuotientKrullDim

variable {R : Type*} [CommRing R]

variable (R) in
/-- Quotienting a commutative ring by the unit ideal `⊤` yields the zero ring of Krull dimension
`⊥`. -/
@[simp]
theorem ringKrullDim_quotient_top :
    ringKrullDim (R ⧸ (⊤ : Ideal R)) = ⊥ := by
  have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ringKrullDim_eq_bot_of_subsingleton

variable (R) in
/-- Quotienting a commutative ring by the zero ideal `⊥` preserves its Krull dimension. -/
@[simp]
theorem ringKrullDim_quotient_bot :
    ringKrullDim (R ⧸ (⊥ : Ideal R)) = ringKrullDim R :=
  ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)

/-- Passing to the quotient modulo `I.radical` preserves the Krull dimension of `R ⧸ I`. -/
@[simp]
theorem ringKrullDim_quotient_radical (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

/-- Boundary sharpness at `n = 0` for `Ideal.ringKrullDim_quotient_pow`: for every proper ideal
`I ≠ ⊤`,
`R ⧸ I ^ 0` has Krull dimension `⊥` whereas `R ⧸ I` is nontrivial, so their Krull dimensions
differ. -/
theorem ringKrullDim_quotient_pow_zero_ne {I : Ideal R} (hI : I ≠ ⊤) :
    ringKrullDim (R ⧸ I ^ 0) ≠ ringKrullDim (R ⧸ I) := by
  rw [pow_zero, Ideal.one_eq_top, ringKrullDim_quotient_top]
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact (lt_of_lt_of_le (WithBot.bot_lt_coe 0) ringKrullDim_nonneg_of_nontrivial).ne

/-- The Krull dimension of `R ⧸ (I ⊓ J)` is the maximum of `ringKrullDim (R ⧸ I)` and
`ringKrullDim (R ⧸ J)`. -/
theorem ringKrullDim_quotient_inf (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊓ J)) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, ringKrullDim_quotient,
    PrimeSpectrum.zeroLocus_inf]
  exact Order.krullDim_union_of_isUpperSet
    (PrimeSpectrum.isUpperSet_zeroLocus _) (PrimeSpectrum.isUpperSet_zeroLocus _)

/-- The Krull dimension of `R ⧸ (I * J)` is the maximum of `ringKrullDim (R ⧸ I)` and
`ringKrullDim (R ⧸ J)`. -/
theorem ringKrullDim_quotient_mul (I J : Ideal R) :
    ringKrullDim (R ⧸ (I * J)) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, ringKrullDim_quotient,
    PrimeSpectrum.zeroLocus_mul]
  exact Order.krullDim_union_of_isUpperSet
    (PrimeSpectrum.isUpperSet_zeroLocus _) (PrimeSpectrum.isUpperSet_zeroLocus _)

/-- For any finite index set `s : Finset ι` and family of ideals `I : ι → Ideal R`, the Krull
dimension of `R ⧸ ⨅ i ∈ s, I i` equals `⨆ i ∈ s, ringKrullDim (R ⧸ I i)`. -/
theorem ringKrullDim_quotient_biInf_finset {ι : Type*} (s : Finset ι) (I : ι → Ideal R) :
    ringKrullDim (R ⧸ ⨅ i ∈ s, I i) = ⨆ i ∈ s, ringKrullDim (R ⧸ I i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (⨅ i ∈ (∅ : Finset ι), I i) = ⊤ :=
      eq_top_iff.mpr (le_iInf₂ fun _ h ↦ (Finset.notMem_empty _ h).elim)
    rw [hemp, ringKrullDim_quotient_top]
    simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, ringKrullDim_quotient_inf, ih, Finset.iSup_insert]

/-- For any finite index type `ι` and family of ideals `I : ι → Ideal R`, the Krull dimension of
`R ⧸ ⨅ i, I i` equals `⨆ i, ringKrullDim (R ⧸ I i)`. -/
theorem ringKrullDim_quotient_iInf {ι : Sort*} [Finite ι] (I : ι → Ideal R) :
    ringKrullDim (R ⧸ ⨅ i, I i) = ⨆ i, ringKrullDim (R ⧸ I i) := by
  cases nonempty_fintype (PLift ι)
  have h1 : (⨅ i : ι, I i) = ⨅ x ∈ (Finset.univ : Finset (PLift ι)), I x.down := by
    rw [← Equiv.plift.iInf_comp]
    simp only [Finset.mem_univ, iInf_pos]
    rfl
  rw [h1, ringKrullDim_quotient_biInf_finset]
  simp only [Finset.mem_univ, iSup_pos]
  exact Equiv.plift.iSup_comp (g := fun i ↦ ringKrullDim (R ⧸ I i))

/-- For any finite index set `s : Finset ι` and family of ideals `I : ι → Ideal R`, the Krull
dimension of `R ⧸ ∏ i ∈ s, I i` equals `⨆ i ∈ s, ringKrullDim (R ⧸ I i)`. -/
theorem ringKrullDim_quotient_finset_prod {ι : Type*} (s : Finset ι) (I : ι → Ideal R) :
    ringKrullDim (R ⧸ ∏ i ∈ s, I i) = ⨆ i ∈ s, ringKrullDim (R ⧸ I i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, ringKrullDim_quotient_top]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ringKrullDim_quotient_mul, ih, Finset.iSup_insert]

/-- For any `Fintype` index type `ι` and family of ideals `I : ι → Ideal R`, the Krull dimension
of `R ⧸ ∏ i, I i` equals `⨆ i, ringKrullDim (R ⧸ I i)`. -/
theorem ringKrullDim_quotient_fintype_prod {ι : Type*} [Fintype ι] (I : ι → Ideal R) :
    ringKrullDim (R ⧸ ∏ i, I i) = ⨆ i, ringKrullDim (R ⧸ I i) := by
  simpa using ringKrullDim_quotient_finset_prod Finset.univ I

/-- Over an arbitrary commutative ring `R` (without Noetherian hypotheses), the Krull dimension of
`R ⧸ I` equals the supremum of `ringKrullDim (R ⧸ p)` over all minimal primes `p` of `I`. -/
theorem ringKrullDim_quotient_eq_iSup_minimalPrimes (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ⨆ p ∈ I.minimalPrimes, ringKrullDim (R ⧸ p) := by
  have hunion : PrimeSpectrum.zeroLocus (I : Set R) =
      ⋃ p : I.minimalPrimes, PrimeSpectrum.zeroLocus (p.val : Set R) := by
    rw [PrimeSpectrum.zeroLocus_eq_biUnion_minimalPrimes, Set.biUnion_eq_iUnion]
  rw [ringKrullDim_quotient, hunion,
    Order.krullDim_iUnion_of_isUpperSet (fun p ↦ PrimeSpectrum.isUpperSet_zeroLocus _),
    ← iSup_subtype'']
  exact iSup_congr fun p ↦ (ringKrullDim_quotient p.val).symm

variable (R) in
/-- Over an arbitrary commutative ring `R` (without Noetherian hypotheses), `ringKrullDim R` equals
the supremum of `ringKrullDim (R ⧸ p)` over all minimal primes `p` of `R`. -/
theorem ringKrullDim_eq_iSup_minimalPrimes :
    ringKrullDim R = ⨆ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) := by
  rw [← ringKrullDim_quotient_bot R]
  exact ringKrullDim_quotient_eq_iSup_minimalPrimes (⊥ : Ideal R)

end QuotientKrullDim

/-! ### Finite products of commutative semirings and local-to-global suprema -/

namespace PrimeSpectrum

section ProdOrderIso

variable (R S : Type*) [CommSemiring R] [CommSemiring S]

/-- The canonical bijection `PrimeSpectrum.primeSpectrumProd` between the prime spectrum of a
product of commutative semirings `R × S` and the disjoint sum `PrimeSpectrum R ⊕ PrimeSpectrum S`
is an order isomorphism. -/
noncomputable def primeSpectrumProdOrderIso :
    PrimeSpectrum (R × S) ≃o PrimeSpectrum R ⊕ PrimeSpectrum S :=
  OrderIso.symm
    { (primeSpectrumProd R S).symm with
      map_rel_iff' := by
        rintro (p | q) (p' | q')
        · simp only [← asIdeal_le_asIdeal, primeSpectrumProd_symm_inl_asIdeal, Sum.inl_le_inl_iff]
          refine ⟨fun h r hr ↦ (@h (r, 0) ⟨hr, trivial⟩).1,
            fun h ↦ Ideal.prod_mono h le_rfl⟩
        · simp only [← asIdeal_le_asIdeal, primeSpectrumProd_symm_inl_asIdeal,
            primeSpectrumProd_symm_inr_asIdeal, Sum.not_inl_le_inr, iff_false]
          intro h
          have h1 : (1 : S) ∈ q'.asIdeal := (@h (0, 1) ⟨zero_mem _, trivial⟩).2
          exact q'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        · simp only [← asIdeal_le_asIdeal, primeSpectrumProd_symm_inl_asIdeal,
            primeSpectrumProd_symm_inr_asIdeal, Sum.not_inr_le_inl, iff_false]
          intro h
          have h1 : (1 : R) ∈ p'.asIdeal := (@h (1, 0) ⟨trivial, zero_mem _⟩).1
          exact p'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        · simp only [← asIdeal_le_asIdeal, primeSpectrumProd_symm_inr_asIdeal, Sum.inr_le_inr_iff]
          refine ⟨fun h s hs ↦ (@h (0, s) ⟨trivial, hs⟩).2,
            fun h ↦ Ideal.prod_mono le_rfl h⟩ }

/-- The underlying function of `PrimeSpectrum.primeSpectrumProdOrderIso R S` is
`PrimeSpectrum.primeSpectrumProd R S`. -/
theorem primeSpectrumProdOrderIso_def :
    (primeSpectrumProdOrderIso R S : PrimeSpectrum (R × S) → PrimeSpectrum R ⊕ PrimeSpectrum S) =
      primeSpectrumProd R S := by
  ext x
  rfl

/-- The underlying equivalence of `PrimeSpectrum.primeSpectrumProdOrderIso R S` is
`PrimeSpectrum.primeSpectrumProd R S`. -/
@[simp, grind =]
theorem primeSpectrumProdOrderIso_toEquiv :
    (primeSpectrumProdOrderIso R S).toEquiv = primeSpectrumProd R S := by
  ext x
  rfl

/-- Applying `PrimeSpectrum.primeSpectrumProdOrderIso R S` agrees pointwise with
`PrimeSpectrum.primeSpectrumProd R S`. -/
@[simp, grind =]
theorem primeSpectrumProdOrderIso_apply (p : PrimeSpectrum (R × S)) :
    primeSpectrumProdOrderIso R S p = primeSpectrumProd R S p := by
  rfl

/-- Applying the inverse of `PrimeSpectrum.primeSpectrumProdOrderIso R S` agrees pointwise with
`(PrimeSpectrum.primeSpectrumProd R S).symm`. -/
theorem primeSpectrumProdOrderIso_symm_apply (x : PrimeSpectrum R ⊕ PrimeSpectrum S) :
    (primeSpectrumProdOrderIso R S).symm x = (primeSpectrumProd R S).symm x := by
  rfl

/-- On a left summand point `Sum.inl p`, the inverse of `PrimeSpectrum.primeSpectrumProdOrderIso`
yields the prime ideal `p.asIdeal.prod ⊤` of `R × S`. -/
@[simp, grind =]
theorem primeSpectrumProdOrderIso_symm_apply_inl (p : PrimeSpectrum R) :
    (primeSpectrumProdOrderIso R S).symm (Sum.inl p) =
      ⟨Ideal.prod p.asIdeal ⊤, Ideal.isPrime_ideal_prod_top⟩ := by
  cases p
  rfl

/-- On a right summand point `Sum.inr q`, the inverse of `PrimeSpectrum.primeSpectrumProdOrderIso`
yields the prime ideal `Ideal.prod ⊤ q.asIdeal` of `R × S`. -/
@[simp, grind =]
theorem primeSpectrumProdOrderIso_symm_apply_inr (q : PrimeSpectrum S) :
    (primeSpectrumProdOrderIso R S).symm (Sum.inr q) =
      ⟨Ideal.prod ⊤ q.asIdeal, Ideal.isPrime_ideal_prod_top'⟩ := by
  cases q
  rfl

end ProdOrderIso

end PrimeSpectrum

section SemiringProducts

/-- The Krull dimension of a binary product `R × S` of commutative semirings is the maximum of
`ringKrullDim R` and `ringKrullDim S`. -/
@[simp, grind =]
theorem ringKrullDim_prod (R S : Type*) [CommSemiring R] [CommSemiring S] :
    ringKrullDim (R × S) = max (ringKrullDim R) (ringKrullDim S) := by
  rw [ringKrullDim, ringKrullDim, ringKrullDim,
    Order.krullDim_eq_of_orderIso (PrimeSpectrum.primeSpectrumProdOrderIso R S),
    Order.krullDim_sum]

namespace Ring

/-- A product `R × S` of commutative semirings has Krull dimension at most `n` if and only if both
`R` and `S` have Krull dimension at most `n`. -/
theorem krullDimLE_prod_iff {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ} :
    Ring.KrullDimLE n (R × S) ↔ Ring.KrullDimLE n R ∧ Ring.KrullDimLE n S := by
  rw [Ring.krullDimLE_iff, Ring.krullDimLE_iff, Ring.krullDimLE_iff, ringKrullDim_prod, max_le_iff]

/-- Binary products of commutative semirings preserve `Ring.KrullDimLE n`. -/
instance instKrullDimLEProd {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    [Ring.KrullDimLE n R] [Ring.KrullDimLE n S] : Ring.KrullDimLE n (R × S) :=
  Ring.krullDimLE_prod_iff.mpr ⟨‹_›, ‹_›⟩

end Ring

/-- For any finite family `R : ι → Type*` of commutative semirings, the Krull dimension of the
direct product `∀ i, R i` equals `⨆ i, ringKrullDim (R i)`. -/
theorem ringKrullDim_pi {ι : Type*} [Finite ι] (R : ι → Type*) [∀ i, CommSemiring (R i)] :
    ringKrullDim (∀ i, R i) = ⨆ i, ringKrullDim (R i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.piCongrLeft' R e.symm), ih]
    exact e.iSup_comp (g := fun i ↦ ringKrullDim (R i))
  | h_empty =>
    rw [ringKrullDim_eq_bot_of_subsingleton, iSup_of_empty]
  | h_option ih =>
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.piOptionEquivProd (R := R)),
      ringKrullDim_prod, ih, iSup_option]

namespace Ring

/-- A finite product `∀ i, R i` of commutative semirings has Krull dimension at most `n` if and
only if every factor `R i` has Krull dimension at most `n`. -/
theorem krullDimLE_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, CommSemiring (R i)] {n : ℕ} :
    Ring.KrullDimLE n (∀ i, R i) ↔ ∀ i, Ring.KrullDimLE n (R i) := by
  simp_rw [Ring.krullDimLE_iff, ringKrullDim_pi, iSup_le_iff]

/-- Finite direct products of commutative semirings preserve `Ring.KrullDimLE n`. -/
instance instKrullDimLEPi {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, CommSemiring (R i)] {n : ℕ} [∀ i, Ring.KrullDimLE n (R i)] :
    Ring.KrullDimLE n (∀ i, R i) :=
  Ring.krullDimLE_pi_iff.mpr ‹_›

end Ring

end SemiringProducts

section LocalToGlobal

/-- Over an arbitrary commutative ring `R`, `ringKrullDim R` equals the supremum of
`ringKrullDim (Localization.AtPrime p.asIdeal)` over all points `p : PrimeSpectrum R`. -/
theorem ringKrullDim_eq_iSup_localization_atPrime (R : Type*) [CommRing R] :
    ringKrullDim R = ⨆ p : PrimeSpectrum R, ringKrullDim (Localization.AtPrime p.asIdeal) := by
  rw [ringKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_congr fun p ↦ ?_
  rw [← p.height_eq_orderHeight,
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal)]

/-- Over an arbitrary commutative ring `R`, `ringKrullDim R` equals the supremum of
`ringKrullDim (Localization.AtPrime m)` over all maximal ideals `m` of `R`. -/
theorem ringKrullDim_eq_iSup_localization_maximal (R : Type*) [CommRing R] :
    ringKrullDim R =
      ⨆ (m : Ideal R) (_ : m.IsMaximal), ringKrullDim (Localization.AtPrime m) := by
  refine le_antisymm ?_ (iSup₂_le fun m hm ↦ ?_)
  · refine (ringKrullDim_le_iff_isMaximal_height_le _).mpr fun m hm ↦ ?_
    have := hm.isPrime
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
    exact le_iSup₂ (f := fun (m : Ideal R) (_ : m.IsMaximal) ↦
      ringKrullDim (Localization.AtPrime m)) m hm
  · have := hm.isPrime
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
    exact Ideal.height_le_ringKrullDim_of_isPrime

end LocalToGlobal

/-! ### Gilmer–Maroscia infinite product counterexample -/

namespace Ring

/-- The `n`-th zero-dimensional Artinian factor `ℚ[X] ⧸ (X ^ (n + 1))` in the Gilmer–Maroscia
countable product counterexample. -/
abbrev gilmerZeroDimFactor (n : ℕ) : Type :=
  Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (n + 1)}

/-- Definitional unfolding of `Ring.gilmerZeroDimFactor`. -/
theorem gilmerZeroDimFactor_def (n : ℕ) :
    gilmerZeroDimFactor n =
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (n + 1)}) := rfl

/-- Every factor `gilmerZeroDimFactor n = ℚ[X] ⧸ (X ^ (n + 1))` has Krull dimension `0`. -/
theorem ringKrullDim_gilmerZeroDimFactor (n : ℕ) :
    ringKrullDim (gilmerZeroDimFactor n) = 0 := by
  change ringKrullDim (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (n + 1)}) = 0
  rw [← Ideal.span_singleton_pow, Ideal.ringKrullDim_quotient_pow _ (Nat.succ_ne_zero n)]
  have hX : (Polynomial.X : Polynomial ℚ) = Polynomial.X - Polynomial.C 0 := by simp
  rw [hX, ringKrullDim_eq_of_ringEquiv (Polynomial.quotientSpanXSubCAlgEquiv (0 : ℚ)).toRingEquiv]
  exact ringKrullDim_eq_zero_of_field ℚ

/-- The supremum of the Krull dimensions of all factors `gilmerZeroDimFactor n` (`n : ℕ`) is
`0`. -/
theorem iSup_ringKrullDim_gilmerZeroDimFactor :
    (⨆ n : ℕ, ringKrullDim (gilmerZeroDimFactor n)) = 0 := by
  simp only [ringKrullDim_gilmerZeroDimFactor, ciSup_const]

/-- Coordinatewise residue class `(X + (X ^ (n + 1)))_{n : ℕ}` in the countable product
`∀ n : ℕ, gilmerZeroDimFactor n`. -/
private noncomputable def gilmerJacobsonSeq : ∀ n : ℕ, gilmerZeroDimFactor n :=
  fun n ↦ Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (n + 1)}) Polynomial.X

private lemma not_isNilpotent_gilmerJacobsonSeq : ¬ IsNilpotent gilmerJacobsonSeq := by
  rintro ⟨k, hk⟩
  have hcoord : (gilmerJacobsonSeq ^ k) k = 0 := by rw [hk]; rfl
  rw [Pi.pow_apply, gilmerJacobsonSeq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hcoord
  have hdeg := Polynomial.natDegree_le_of_dvd hcoord (pow_ne_zero k Polynomial.X_ne_zero)
  simp only [Polynomial.natDegree_X_pow] at hdeg
  omega

private lemma isUnit_one_add_mul_gilmerJacobsonSeq
    (r : ∀ n : ℕ, gilmerZeroDimFactor n) :
    IsUnit (1 + r * gilmerJacobsonSeq) := by
  have hu : ∀ n : ℕ, IsUnit (1 + r n * gilmerJacobsonSeq n) := fun n ↦ by
    have hnil : IsNilpotent (r n * gilmerJacobsonSeq n) := by
      refine ⟨n + 1, ?_⟩
      rw [mul_pow]
      have hXn : gilmerJacobsonSeq n ^ (n + 1) = 0 := by
        rw [gilmerJacobsonSeq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      rw [hXn, mul_zero]
    exact hnil.isUnit_one_add
  exact isUnit_iff_exists_inv.mpr
    ⟨fun n ↦ ↑(hu n).unit⁻¹, funext fun n ↦ (hu n).mul_val_inv⟩

/-- Although each factor `gilmerZeroDimFactor n` has Krull dimension `0`, the countable direct
product `∀ n : ℕ, gilmerZeroDimFactor n` has Krull dimension at least `1`. -/
theorem one_le_ringKrullDim_pi_gilmerZeroDimFactor :
    1 ≤ ringKrullDim (∀ n : ℕ, gilmerZeroDimFactor n) := by
  have hx_not_nil : gilmerJacobsonSeq ∉ nilradical (∀ n : ℕ, gilmerZeroDimFactor n) :=
    not_isNilpotent_gilmerJacobsonSeq
  rw [nilradical_eq_sInf, Ideal.mem_sInf] at hx_not_nil
  push Not at hx_not_nil
  obtain ⟨p, hp, hxp⟩ := hx_not_nil
  have hp' : Ideal.IsPrime p := hp
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp'.ne_top
  have hxm : gilmerJacobsonSeq ∈ m := by
    by_contra hxm
    obtain ⟨y, z, hzm, hyz⟩ := hm.exists_inv hxm
    have hz_eq : z = 1 + (-y) * gilmerJacobsonSeq := by rw [← hyz]; ring
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hzm
      (hz_eq ▸ isUnit_one_add_mul_gilmerJacobsonSeq (-y)))
  have hlt : (⟨p, hp'⟩ : PrimeSpectrum (∀ n : ℕ, gilmerZeroDimFactor n)) < ⟨m, hm.isPrime⟩ :=
    lt_of_le_of_ne hpm fun h ↦ hxp ((show p = m from congrArg PrimeSpectrum.asIdeal h) ▸ hxm)
  exact Order.one_le_krullDim_iff.mpr ⟨⟨p, hp'⟩, ⟨m, hm.isPrime⟩, hlt⟩

/-- Failure of `ringKrullDim_pi` for infinite index types: the countable direct product
`∀ n : ℕ, gilmerZeroDimFactor n` does not have Krull dimension equal to the supremum of the Krull
dimensions of its factors. -/
theorem ringKrullDim_pi_gilmerZeroDimFactor_ne_iSup :
    ringKrullDim (∀ n : ℕ, gilmerZeroDimFactor n) ≠
      ⨆ n : ℕ, ringKrullDim (gilmerZeroDimFactor n) := by
  rw [iSup_ringKrullDim_gilmerZeroDimFactor]
  intro h
  have hle := one_le_ringKrullDim_pi_gilmerZeroDimFactor
  rw [h] at hle
  exact absurd hle (by decide)

end Ring

end
