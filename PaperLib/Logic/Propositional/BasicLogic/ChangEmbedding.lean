module

public import PaperLib.Logic.Propositional.BasicLogic.PosetProduct
public import PaperLib.Logic.Propositional.BasicLogic.Specialization
public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import Mathlib.Data.Finset.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.HahnSeries.HahnEmbedding

/-!
# Chang's Ordered Abelian Group and Finite Unit-Interval Embeddings of MV-Chains

This module develops Chang's ordered abelian group construction `ChangGroup M` for any totally
ordered, nontrivial involutive BL-algebra (MV-chain) `M`, proves that `ChangGroup M` is a linearly
ordered abelian group with distinguished strong order unit `ChangGroup.unit = (1, 0)` and
order-isomorphic positive unit segment `M ≃o Set.Icc (0 : ChangGroup M) ChangGroup.unit`, realizes
every finite subset of `ChangGroup M` strictly monotonically inside `ℝ` via Hahn's embedding theorem
(`ChangGroup.exists_addMonoidHom_strictMonoOn_finset`), and deduces Chang's finite partial-embedding
theorem into the Łukasiewicz $t$-algebra `TAlgebra TNorm.lukasiewicz` on $[0, 1]$
(`BLAlgebra.exists_unitInterval_embedding_of_finset`).

## Main declarations

- `BLAlgebra.le_blAdd_left`, `BLAlgebra.le_blAdd_right`, `BLAlgebra.mul_lt_one_of_lt_left`,
  `BLAlgebra.IsMVAlgebra.blAdd_eq_one_iff`, `BLAlgebra.IsMVAlgebra.neg_mul_add_eq`,
  `BLAlgebra.IsMVAlgebra.blAdd_mul_eq_mul_blAdd`, `BLAlgebra.IsMVAlgebra.mul_blAdd_eq_blAdd_mul`:
  fundamental arithmetic and divisibility identities for Łukasiewicz addition in involutive
  BL-algebras.
- `ChangGroup`: carrier $\mathbb{Z} \times \{x \in M \mid x < 1\}$ of Chang's ordered abelian group,
  equipped with `ChangGroup.instAddCommGroup`, `ChangGroup.instLinearOrder`, and
  `ChangGroup.instIsOrderedAddMonoid`.
- `ChangGroup.unit`, `ChangGroup.isStrongOrderUnit_unit`: distinguished strong order unit `(1, 0)`
  in `ChangGroup M`.
- `ChangGroup.embed`, `ChangGroup.orderIsoIcc`: canonical embedding `M →o ChangGroup M`,
  preservation of BL-algebra operations in terms of truncated group arithmetic, and order
  isomorphism `M ≃o Set.Icc (0 : ChangGroup M) ChangGroup.unit`.
- `ChangGroup.exists_addMonoidHom_strictMonoOn_finset`: realization of any finite subset of
  `ChangGroup M` into `ℝ` via an additive homomorphism sending `ChangGroup.unit` to `1`.
- `BLAlgebra.exists_unitInterval_embedding_of_finset`: every finite subset of an MV-chain `M` admits
  a partial order- and operation-preserving embedding into `TAlgebra TNorm.lukasiewicz`.
- `ChangGroup.exists_nontrivial_strongOrderUnit`: concrete non-vacuity witness via
  `ChangGroup (TAlgebra TNorm.lukasiewicz)`.

## References

* Andrew Lewis-Smith, *A Kripke Semantics for Hajek's BL*, arXiv:2308.04518 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section MVAlgebraArithmeticHelpers

namespace BLAlgebra

variable {M : Type*} [BLAlgebra M]

/-- In any nontrivial BL-algebra, `0 < 1`. -/
lemma zero_lt_one_of_nontrivial [Nontrivial M] : (0 : M) < 1 :=
  lt_of_le_of_ne (zero_le 1) zero_ne_one_of_nontrivial

/-- The induced Łukasiewicz sum `blAdd` is monotone in its first argument. -/
lemma blAdd_le_blAdd_left {a b : M} (h : a ≤ b) (c : M) : blAdd a c ≤ blAdd b c := by
  rw [blAdd_def, blAdd_def]
  exact neg_anti (mul_le_mul_right (neg_anti h) (neg c))

/-- The induced Łukasiewicz sum `blAdd` is monotone in its second argument. -/
lemma blAdd_le_blAdd_right (a : M) {b c : M} (h : b ≤ c) : blAdd a b ≤ blAdd a c := by
  rw [blAdd_comm a b, blAdd_comm a c]
  exact blAdd_le_blAdd_left h a

/-- Every element is bounded above by its left Łukasiewicz sum: `a ≤ blAdd a b`. -/
lemma le_blAdd_left (a b : M) : a ≤ blAdd a b := by
  rw [blAdd_def, le_neg_iff, ← mul_assoc, mul_neg_self, zero_mul]

/-- Every element is bounded above by its right Łukasiewicz sum: `b ≤ blAdd a b`. -/
lemma le_blAdd_right (a b : M) : b ≤ blAdd a b := by
  rw [blAdd_comm]
  exact le_blAdd_left b a

/-- If `a < 1` in a BL-algebra, then `a * b < 1` for every `b ∈ M`. -/
lemma mul_lt_one_of_lt_left {a : M} (ha : a < 1) (b : M) : a * b < 1 :=
  (mul_le_left a b).trans_lt ha

/-- If `b < 1` in a BL-algebra, then `a * b < 1` for every `a ∈ M`. -/
lemma mul_lt_one_of_lt_right (a : M) {b : M} (hb : b < 1) : a * b < 1 :=
  (mul_le_right a b).trans_lt hb

namespace IsMVAlgebra

/-- In an involutive BL-algebra, if `a ≠ 0`, then `neg a < 1`. -/
lemma neg_lt_one_of_ne_zero (h : IsMVAlgebra M) {a : M} (ha : a ≠ 0) : neg a < 1 :=
  lt_of_le_of_ne (le_one _) fun h1 ↦ ha (by rw [← h a, h1, neg_one])

/-- In an involutive BL-algebra, `blAdd a b = 1` if and only if `neg b ≤ a`. -/
theorem blAdd_eq_one_iff (h : IsMVAlgebra M) {a b : M} : blAdd a b = 1 ↔ neg b ≤ a := by
  rw [blAdd_def]
  constructor
  · intro h1
    have hmul : neg a * neg b = 0 := by rw [← h (neg a * neg b), h1, neg_one]
    have hle : neg a ≤ neg (neg b) := le_neg_iff.mpr hmul
    exact h.neg_le_neg_iff.mp hle
  · intro hba
    have hle : neg a ≤ neg (neg b) := h.neg_le_neg_iff.mpr hba
    rw [le_neg_iff.mp hle, neg_zero]

/-- In an involutive BL-algebra, `a ≤ b` implies `b = blAdd a (b * neg a)`. -/
theorem neg_mul_add_eq (h : IsMVAlgebra M) {a b : M} (hab : a ≤ b) :
    b = blAdd a (b * neg a) := by
  have hs := h.resid_resid_eq_sup b a
  rw [sup_eq_left.mpr hab, ← h.blAdd_neg_left, h.resid_eq_neg_mul_neg, h, blAdd_comm] at hs
  exact hs.symm

private lemma neg_mul_blAdd_eq_of_le (h : IsMVAlgebra M) {b x : M} (hx : x ≤ neg b) :
    neg b * blAdd b x = x := by
  calc
    neg b * blAdd b x = neg b * blAdd (neg (neg b)) x := by rw [h b]
    _ = neg b * (neg b ↠ x) := by rw [h.blAdd_neg_left (neg b) x]
    _ = neg b ⊓ x := (inf_eq_mul_resid (neg b) x).symm
    _ = x := inf_eq_right.mpr hx

/-- In an involutive BL-algebra, if `a ≤ neg b` and `c ≤ neg b`, then
`blAdd a b * c = a * blAdd b c`. -/
theorem blAdd_mul_eq_mul_blAdd (h : IsMVAlgebra M) {a b c : M} (ha : a ≤ neg b) (hc : c ≤ neg b) :
    blAdd a b * c = a * blAdd b c := by
  calc
    blAdd a b * c = blAdd a b * (neg b * blAdd b c) := by rw [h.neg_mul_blAdd_eq_of_le hc]
    _ = (neg b * blAdd b a) * blAdd b c := by rw [mul_left_comm, blAdd_comm a b, mul_assoc]
    _ = a * blAdd b c := by rw [h.neg_mul_blAdd_eq_of_le ha]

/-- In an involutive BL-algebra, if `neg b ≤ a` and `b ≤ neg c`, then
`blAdd (a * b) c = a * blAdd b c`. -/
theorem mul_blAdd_eq_blAdd_mul (h : IsMVAlgebra M) {a b c : M} (ha : neg b ≤ a) (hc : b ≤ neg c) :
    blAdd (a * b) c = a * blAdd b c := by
  have hcb : c ≤ neg b := by
    have h1 : neg (neg c) ≤ neg b := neg_anti hc
    rwa [h c] at h1
  have hle : blAdd (a * b) c ≤ a := by
    calc
      blAdd (a * b) c ≤ blAdd (a * b) (neg b) := blAdd_le_blAdd_right (a * b) hcb
      _ = blAdd (neg b) (a * neg (neg b)) := by rw [blAdd_comm, h b]
      _ = a := (h.neg_mul_add_eq ha).symm
  have hnab : neg a ≤ b := by
    have h1 : neg a ≤ neg (neg b) := neg_anti ha
    rwa [h b] at h1
  have hb : b = blAdd (neg a) (a * b) := by
    have h2 := h.neg_mul_add_eq hnab
    rwa [h a, mul_comm b a] at h2
  calc
    blAdd (a * b) c = a ⊓ blAdd (a * b) c := (inf_eq_right.mpr hle).symm
    _ = a * (a ↠ blAdd (a * b) c) := inf_eq_mul_resid a _
    _ = a * blAdd (neg a) (blAdd (a * b) c) := by rw [h.blAdd_neg_left]
    _ = a * blAdd (blAdd (neg a) (a * b)) c := by rw [h.blAdd_assoc]
    _ = a * blAdd b c := by rw [← hb]

end IsMVAlgebra

end BLAlgebra

end MVAlgebraArithmeticHelpers

section TAlgebraHelpers

namespace TAlgebra

open unitInterval

/-- Typeclass witness that `TAlgebra TNorm.lukasiewicz` is an involutive BL-algebra. -/
scoped instance instFactIsMVAlgebraLukasiewicz :
    Fact (BLAlgebra.IsMVAlgebra (TAlgebra TNorm.lukasiewicz)) :=
  ⟨BLAlgebra.isMVAlgebra_tAlgebra_lukasiewicz⟩

/-- Real-valued closed form for multiplication in `TAlgebra TNorm.lukasiewicz`. -/
@[grind =]
lemma coe_val_mul_lukasiewicz (x y : TAlgebra TNorm.lukasiewicz) :
    ((x * y).val : ℝ) = max 0 ((x.val : ℝ) + (y.val : ℝ) - 1) := rfl

/-- Closed-form `unitInterval` formula for residuation in `TAlgebra TNorm.lukasiewicz`. -/
theorem val_resid_lukasiewicz (x y : TAlgebra TNorm.lukasiewicz) :
    (BLAlgebra.resid x y).val =
      ⟨min 1 ((y.val : ℝ) - (x.val : ℝ) + 1),
        le_min zero_le_one (by linarith [x.val.property.2, y.val.property.1]), min_le_left _ _⟩ :=
            by
  apply Subtype.ext
  have hres := BLAlgebra.isMVAlgebra_tAlgebra_lukasiewicz.resid_eq_neg_mul_neg x y
  have hval := congrArg (fun z : TAlgebra TNorm.lukasiewicz ↦ (z.val : ℝ)) hres
  rw [BLAlgebra.neg_tAlgebra_lukasiewicz, coe_symm_eq, val_mul, TNorm.coe_lukasiewicz,
    BLAlgebra.neg_tAlgebra_lukasiewicz, coe_symm_eq] at hval
  change ((BLAlgebra.resid x y).val : ℝ) = min 1 ((y.val : ℝ) - (x.val : ℝ) + 1)
  rw [hval]
  rcases le_total (x.val : ℝ) (y.val : ℝ) with hxy | hyx
  · have hmax : max 0 ((x.val : ℝ) + (1 - (y.val : ℝ)) - 1) = 0 := max_eq_left (by linarith)
    have hmin : min 1 ((y.val : ℝ) - (x.val : ℝ) + 1) = 1 := min_eq_left (by linarith)
    rw [hmax, hmin]; ring
  · have hmax :
        max 0 ((x.val : ℝ) + (1 - (y.val : ℝ)) - 1) =
          (x.val : ℝ) + (1 - (y.val : ℝ)) - 1 :=
      max_eq_right (by linarith)
    have hmin :
        min 1 ((y.val : ℝ) - (x.val : ℝ) + 1) = (y.val : ℝ) - (x.val : ℝ) + 1 :=
      min_eq_right (by linarith)
    rw [hmax, hmin]; ring

/-- Real-valued closed form for residuation in `TAlgebra TNorm.lukasiewicz`. -/
@[grind =]
lemma coe_val_resid_lukasiewicz (x y : TAlgebra TNorm.lukasiewicz) :
    ((BLAlgebra.resid x y).val : ℝ) = min 1 ((y.val : ℝ) - (x.val : ℝ) + 1) :=
  congrArg Subtype.val (val_resid_lukasiewicz x y)

end TAlgebra

end TAlgebraHelpers

section ChangGroupConstruction

/-- Chang's ordered abelian group `ChangGroup M` associated with an involutive BL-algebra `M`,
represented as pairs `(k, x)` in `ℤ × {x : M // x < 1}`. -/
@[ext]
structure ChangGroup (M : Type*) [BLAlgebra M] where
  /-- Integer quotient coordinate `k ∈ ℤ`. -/
  quot : ℤ
  /-- Remainder coordinate `x ∈ M` strictly below `1`. -/
  remVal : M
  /-- Strict upper bound `remVal < 1`. -/
  rem_lt_one : remVal < 1

namespace ChangGroup

section GroupOperations

variable {M : Type*} [BLAlgebra M]

/-- Addition in `ChangGroup M`: `(k₁, x₁) + (k₂, x₂)` carries `1` into the integer coordinate
when `blAdd x₁ x₂ = 1`, yielding `(k₁ + k₂ + 1, x₁ * x₂)`, and otherwise gives
`(k₁ + k₂, blAdd x₁ x₂)`. -/
noncomputable instance instAdd : Add (ChangGroup M) where
  add x y := by
    classical
    exact if h : BLAlgebra.blAdd x.remVal y.remVal = 1 then
      ⟨x.quot + y.quot + 1, x.remVal * y.remVal,
        BLAlgebra.mul_lt_one_of_lt_left x.rem_lt_one y.remVal⟩
    else
      ⟨x.quot + y.quot, BLAlgebra.blAdd x.remVal y.remVal,
        lt_of_le_of_ne (BLAlgebra.le_one _) h⟩

/-- Definitional expansion of addition in `ChangGroup M`. -/
lemma add_def (x y : ChangGroup M) :
    x + y = by
      classical
      exact if h : BLAlgebra.blAdd x.remVal y.remVal = 1 then
        ⟨x.quot + y.quot + 1, x.remVal * y.remVal,
          BLAlgebra.mul_lt_one_of_lt_left x.rem_lt_one y.remVal⟩
      else
        ⟨x.quot + y.quot, BLAlgebra.blAdd x.remVal y.remVal,
          lt_of_le_of_ne (BLAlgebra.le_one _) h⟩ := rfl

/-- Evaluation of addition in `ChangGroup M` in the carry case `blAdd x.remVal y.remVal = 1`. -/
lemma add_of_blAdd_eq_one {x y : ChangGroup M} (h : BLAlgebra.blAdd x.remVal y.remVal = 1) :
    x + y = ⟨x.quot + y.quot + 1, x.remVal * y.remVal,
      BLAlgebra.mul_lt_one_of_lt_left x.rem_lt_one y.remVal⟩ := by
  classical
  change (if h' : BLAlgebra.blAdd x.remVal y.remVal = 1 then _ else _) = _
  split_ifs
  rfl

/-- Evaluation of addition in `ChangGroup M` in the non-carry case
`blAdd x.remVal y.remVal ≠ 1`. -/
lemma add_of_blAdd_ne_one {x y : ChangGroup M} (h : BLAlgebra.blAdd x.remVal y.remVal ≠ 1) :
    x + y = ⟨x.quot + y.quot, BLAlgebra.blAdd x.remVal y.remVal,
      lt_of_le_of_ne (BLAlgebra.le_one _) h⟩ := by
  classical
  change (if h' : BLAlgebra.blAdd x.remVal y.remVal = 1 then _ else _) = _
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Zero element `(0, 0)` of `ChangGroup M` when `M` is nontrivial. -/
instance instZero [Nontrivial M] : Zero (ChangGroup M) where
  zero := ⟨0, 0, BLAlgebra.zero_lt_one_of_nontrivial⟩

/-- The integer quotient coordinate of `0 : ChangGroup M` is `0`. -/
@[simp, grind =]
lemma zero_quot [Nontrivial M] : (0 : ChangGroup M).quot = 0 := rfl

/-- The remainder coordinate of `0 : ChangGroup M` is `0`. -/
@[simp, grind =]
lemma zero_remVal [Nontrivial M] : (0 : ChangGroup M).remVal = 0 := rfl

/-- Additive inverse in `ChangGroup M`: `-(k, 0) = (-k, 0)` and `-(k, x) = (-(k + 1), neg x)` for
`x ≠ 0`. -/
noncomputable instance instNeg [Fact (BLAlgebra.IsMVAlgebra M)] [Nontrivial M] :
    Neg (ChangGroup M) where
  neg x := by
    classical
    exact if h : x.remVal = 0 then
      ⟨-x.quot, 0, BLAlgebra.zero_lt_one_of_nontrivial⟩
    else
      ⟨-(x.quot + 1), BLAlgebra.neg x.remVal,
        (Fact.out : BLAlgebra.IsMVAlgebra M).neg_lt_one_of_ne_zero h⟩

/-- Definitional expansion of negation in `ChangGroup M`. -/
lemma neg_def [Fact (BLAlgebra.IsMVAlgebra M)] [Nontrivial M] (x : ChangGroup M) :
    -x = by
      classical
      exact if h : x.remVal = 0 then
        ⟨-x.quot, 0, BLAlgebra.zero_lt_one_of_nontrivial⟩
      else
        ⟨-(x.quot + 1), BLAlgebra.neg x.remVal,
          (Fact.out : BLAlgebra.IsMVAlgebra M).neg_lt_one_of_ne_zero h⟩ := rfl

/-- Evaluation of negation in `ChangGroup M` when `x.remVal = 0`. -/
lemma neg_of_remVal_eq_zero [Fact (BLAlgebra.IsMVAlgebra M)] [Nontrivial M] {x : ChangGroup M}
    (h : x.remVal = 0) : -x = ⟨-x.quot, 0, BLAlgebra.zero_lt_one_of_nontrivial⟩ := by
  classical
  change (if h' : x.remVal = 0 then _ else _) = _
  split_ifs
  rfl

/-- Evaluation of negation in `ChangGroup M` when `x.remVal ≠ 0`. -/
lemma neg_of_remVal_ne_zero [Fact (BLAlgebra.IsMVAlgebra M)] [Nontrivial M] {x : ChangGroup M}
    (h : x.remVal ≠ 0) :
    -x = ⟨-(x.quot + 1), BLAlgebra.neg x.remVal,
      (Fact.out : BLAlgebra.IsMVAlgebra M).neg_lt_one_of_ne_zero h⟩ := by
  classical
  change (if h' : x.remVal = 0 then _ else _) = _
  split_ifs with h'
  · exact absurd h' h
  · rfl

private lemma add_comm_aux (x y : ChangGroup M) : x + y = y + x := by
  by_cases h : BLAlgebra.blAdd x.remVal y.remVal = 1
  · have h' : BLAlgebra.blAdd y.remVal x.remVal = 1 := by
      rwa [BLAlgebra.blAdd_comm y.remVal x.remVal]
    rw [add_of_blAdd_eq_one h, add_of_blAdd_eq_one h']
    exact ChangGroup.ext (by ring) (mul_comm x.remVal y.remVal)
  · have h' : BLAlgebra.blAdd y.remVal x.remVal ≠ 1 := by
      rwa [BLAlgebra.blAdd_comm y.remVal x.remVal]
    rw [add_of_blAdd_ne_one h, add_of_blAdd_ne_one h']
    exact ChangGroup.ext (by ring) (BLAlgebra.blAdd_comm x.remVal y.remVal)

private lemma add_assoc_carry_nocarry [Fact (BLAlgebra.IsMVAlgebra M)]
    [Std.Total (α := M) (· ≤ ·)] (x y z : ChangGroup M)
    (hab : BLAlgebra.blAdd x.remVal y.remVal = 1)
    (hbc : BLAlgebra.blAdd y.remVal z.remVal ≠ 1) :
    (x + y) + z = x + (y + z) := by
  have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
  have hba : BLAlgebra.neg y.remVal ≤ x.remVal := hMV.blAdd_eq_one_iff.mp hab
  have hbc' : y.remVal ≤ BLAlgebra.neg z.remVal := by
    have hnot : ¬ BLAlgebra.neg z.remVal ≤ y.remVal := mt hMV.blAdd_eq_one_iff.mpr hbc
    have hle : y.remVal ≤ BLAlgebra.neg z.remVal :=
      (total_of (· ≤ ·) y.remVal (BLAlgebra.neg z.remVal)).resolve_right hnot
    exact hle
  have hmul_eq : BLAlgebra.blAdd (x.remVal * y.remVal) z.remVal =
      x.remVal * BLAlgebra.blAdd y.remVal z.remVal :=
    hMV.mul_blAdd_eq_blAdd_mul hba hbc'
  have hlhs_ne : BLAlgebra.blAdd (x.remVal * y.remVal) z.remVal ≠ 1 := by
    rw [hmul_eq]
    exact (BLAlgebra.mul_lt_one_of_lt_left x.rem_lt_one _).ne
  have hrhs_eq : BLAlgebra.blAdd x.remVal (BLAlgebra.blAdd y.remVal z.remVal) = 1 :=
    le_antisymm (BLAlgebra.le_one _)
      (hab ▸ BLAlgebra.blAdd_le_blAdd_right x.remVal (BLAlgebra.le_blAdd_left y.remVal z.remVal))
  rw [add_of_blAdd_eq_one hab, add_of_blAdd_ne_one hbc]
  rw [add_of_blAdd_ne_one hlhs_ne, add_of_blAdd_eq_one hrhs_eq]
  exact ChangGroup.ext (by dsimp only; ring) hmul_eq

private lemma add_assoc_aux [Fact (BLAlgebra.IsMVAlgebra M)] [Std.Total (α := M) (· ≤ ·)]
    (x y z : ChangGroup M) : (x + y) + z = x + (y + z) := by
  have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
  by_cases hab : BLAlgebra.blAdd x.remVal y.remVal = 1 <;>
    by_cases hbc : BLAlgebra.blAdd y.remVal z.remVal = 1
  · have hnab : BLAlgebra.neg x.remVal ≤ BLAlgebra.neg (BLAlgebra.neg y.remVal) := by
      have h1 := BLAlgebra.neg_anti (hMV.blAdd_eq_one_iff.mp hab)
      exact h1
    have hncb : BLAlgebra.neg z.remVal ≤ BLAlgebra.neg (BLAlgebra.neg y.remVal) := by
      rw [hMV y.remVal]
      exact hMV.blAdd_eq_one_iff.mp hbc
    have hneg_eq : BLAlgebra.neg (BLAlgebra.blAdd (x.remVal * y.remVal) z.remVal) =
        BLAlgebra.neg (BLAlgebra.blAdd x.remVal (y.remVal * z.remVal)) := by
      rw [BLAlgebra.blAdd_def, hMV (BLAlgebra.neg (x.remVal * y.remVal) * BLAlgebra.neg z.remVal),
        BLAlgebra.blAdd_def, hMV (BLAlgebra.neg x.remVal * BLAlgebra.neg (y.remVal * z.remVal))]
      have hxy_neg : BLAlgebra.neg (x.remVal * y.remVal) =
          BLAlgebra.blAdd (BLAlgebra.neg x.remVal) (BLAlgebra.neg y.remVal) := by
        rw [BLAlgebra.blAdd_def, hMV x.remVal, hMV y.remVal]
      have hyz_neg : BLAlgebra.neg (y.remVal * z.remVal) =
          BLAlgebra.blAdd (BLAlgebra.neg y.remVal) (BLAlgebra.neg z.remVal) := by
        rw [BLAlgebra.blAdd_def, hMV y.remVal, hMV z.remVal]
      rw [hxy_neg, hyz_neg]
      exact hMV.blAdd_mul_eq_mul_blAdd hnab hncb
    have hrem_eq : BLAlgebra.blAdd (x.remVal * y.remVal) z.remVal =
        BLAlgebra.blAdd x.remVal (y.remVal * z.remVal) := by
      rw [← hMV (BLAlgebra.blAdd (x.remVal * y.remVal) z.remVal), hneg_eq, hMV]
    rw [add_of_blAdd_eq_one hab, add_of_blAdd_eq_one hbc]
    by_cases htop : BLAlgebra.blAdd (x.remVal * y.remVal) z.remVal = 1
    · have htop' : BLAlgebra.blAdd x.remVal (y.remVal * z.remVal) = 1 := by rwa [← hrem_eq]
      rw [add_of_blAdd_eq_one htop, add_of_blAdd_eq_one htop']
      exact ChangGroup.ext (by dsimp only; ring) (mul_assoc x.remVal y.remVal z.remVal)
    · have htop' : BLAlgebra.blAdd x.remVal (y.remVal * z.remVal) ≠ 1 := by rwa [← hrem_eq]
      rw [add_of_blAdd_ne_one htop, add_of_blAdd_ne_one htop']
      exact ChangGroup.ext (by dsimp only; ring) hrem_eq
  · exact add_assoc_carry_nocarry x y z hab hbc
  · have hcb : BLAlgebra.blAdd z.remVal y.remVal = 1 := by
      rwa [BLAlgebra.blAdd_comm z.remVal y.remVal]
    have hba : BLAlgebra.blAdd y.remVal x.remVal ≠ 1 := by
      rwa [BLAlgebra.blAdd_comm y.remVal x.remVal]
    have hsym := add_assoc_carry_nocarry z y x hcb hba
    rw [add_comm_aux z y, add_comm_aux (y + z) x, add_comm_aux y x,
      add_comm_aux z (x + y)] at hsym
    exact hsym.symm
  · have ha_le : x.remVal ≤ BLAlgebra.neg y.remVal :=
      (total_of (· ≤ ·) x.remVal (BLAlgebra.neg y.remVal)).resolve_right
        (mt hMV.blAdd_eq_one_iff.mpr hab)
    have hc_le : z.remVal ≤ BLAlgebra.neg y.remVal := by
      have hnot : ¬ BLAlgebra.neg z.remVal ≤ y.remVal := mt hMV.blAdd_eq_one_iff.mpr hbc
      have hle : y.remVal ≤ BLAlgebra.neg z.remVal :=
        (total_of (· ≤ ·) y.remVal (BLAlgebra.neg z.remVal)).resolve_right hnot
      have hneg := BLAlgebra.neg_anti hle
      rwa [hMV z.remVal] at hneg
    have hassoc : BLAlgebra.blAdd (BLAlgebra.blAdd x.remVal y.remVal) z.remVal =
        BLAlgebra.blAdd x.remVal (BLAlgebra.blAdd y.remVal z.remVal) :=
      hMV.blAdd_assoc x.remVal y.remVal z.remVal
    rw [add_of_blAdd_ne_one hab, add_of_blAdd_ne_one hbc]
    by_cases htop : BLAlgebra.blAdd (BLAlgebra.blAdd x.remVal y.remVal) z.remVal = 1
    · have htop' : BLAlgebra.blAdd x.remVal (BLAlgebra.blAdd y.remVal z.remVal) = 1 := by
        rwa [← hassoc]
      rw [add_of_blAdd_eq_one htop, add_of_blAdd_eq_one htop']
      exact ChangGroup.ext (by dsimp only; ring) (hMV.blAdd_mul_eq_mul_blAdd ha_le hc_le)
    · have htop' : BLAlgebra.blAdd x.remVal (BLAlgebra.blAdd y.remVal z.remVal) ≠ 1 := by
        rwa [← hassoc]
      rw [add_of_blAdd_ne_one htop, add_of_blAdd_ne_one htop']
      exact ChangGroup.ext (by dsimp only; ring) hassoc

/-- Commutative additive group structure on `ChangGroup M` for any nontrivial MV-chain `M`. -/
noncomputable instance instAddCommGroup [Fact (BLAlgebra.IsMVAlgebra M)]
    [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] : AddCommGroup (ChangGroup M) where
  add := (· + ·)
  zero := 0
  neg := (-·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add x := by
    have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
    have hne : BLAlgebra.blAdd (0 : ChangGroup M).remVal x.remVal ≠ 1 := by
      change BLAlgebra.blAdd 0 x.remVal ≠ 1
      rw [hMV.zero_blAdd]
      exact x.rem_lt_one.ne
    rw [add_of_blAdd_ne_one hne]
    exact ChangGroup.ext (by simp) (hMV.zero_blAdd x.remVal)
  add_zero x := by
    rw [add_comm_aux]
    have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
    have hne : BLAlgebra.blAdd (0 : ChangGroup M).remVal x.remVal ≠ 1 := by
      change BLAlgebra.blAdd 0 x.remVal ≠ 1
      rw [hMV.zero_blAdd]
      exact x.rem_lt_one.ne
    rw [add_of_blAdd_ne_one hne]
    exact ChangGroup.ext (by simp) (hMV.zero_blAdd x.remVal)
  add_comm x y := by exact add_comm_aux x y
  add_assoc x y z := by exact add_assoc_aux x y z
  neg_add_cancel x := by
    have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
    by_cases hx : x.remVal = 0
    · rw [neg_of_remVal_eq_zero hx]
      have hne : BLAlgebra.blAdd (0 : M) x.remVal ≠ 1 := by
        rw [hx, hMV.zero_blAdd]
        exact BLAlgebra.zero_ne_one_of_nontrivial
      rw [add_of_blAdd_ne_one hne]
      exact ChangGroup.ext (by simp) (by simp [hx, hMV.zero_blAdd])
    · rw [neg_of_remVal_ne_zero hx]
      have heq : BLAlgebra.blAdd (BLAlgebra.neg x.remVal) x.remVal = 1 :=
        hMV.blAdd_eq_one_iff.mpr le_rfl
      rw [add_of_blAdd_eq_one heq]
      exact ChangGroup.ext (by simp) (by simp [BLAlgebra.neg_mul_self])

end GroupOperations

section LinearOrderAndMonotonicity

variable {M : Type*} [BLAlgebra M]

/-- Lexicographic linear order on `ChangGroup M`: `(k₁, x₁) ≤ (k₂, x₂)` if and only if
`k₁ < k₂`, or `k₁ = k₂` and `x₁ ≤ x₂`. -/
noncomputable instance instLinearOrder [Std.Total (α := M) (· ≤ ·)] :
    LinearOrder (ChangGroup M) where
  le x y := x.quot < y.quot ∨ (x.quot = y.quot ∧ x.remVal ≤ y.remVal)
  lt x y := x.quot < y.quot ∨ (x.quot = y.quot ∧ x.remVal < y.remVal)
  le_refl x := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := by
    rcases hxy with h1 | ⟨e1, r1⟩ <;> rcases hyz with h2 | ⟨e2, r2⟩
    · exact Or.inl (Int.lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans r1 r2⟩
  le_antisymm _ _ hxy hyx := by
    rcases hxy with h1 | ⟨e1, r1⟩ <;> rcases hyx with h2 | ⟨_, r2⟩
    · exact absurd (Int.lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (by omega)
    · exact absurd h2 (by omega)
    · exact ChangGroup.ext e1 (le_antisymm r1 r2)
  lt_iff_le_not_ge x y := by
    constructor
    · rintro (h | ⟨hq, hr⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨hq', _⟩) <;> omega
      · refine ⟨Or.inr ⟨hq, hr.le⟩, ?_⟩
        rintro (h' | ⟨_, hr'⟩)
        · omega
        · exact hr.not_ge hr'
    · rintro ⟨hxy, hyx⟩
      rcases hxy with h | ⟨hq, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨hq, lt_of_le_not_ge hr fun hge ↦ hyx (Or.inr ⟨hq.symm, hge⟩)⟩
  le_total x y := by
    rcases lt_trichotomy x.quot y.quot with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases total_of (· ≤ ·) x.remVal y.remVal with hxy | hyx
      · exact Or.inl (Or.inr ⟨heq, hxy⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hyx⟩)
    · exact Or.inr (Or.inl hgt)
  toDecidableLE := Classical.decRel _

/-- Characterization of `≤` in `ChangGroup M` via lexicographic coordinates. -/
@[grind =]
lemma le_iff [Std.Total (α := M) (· ≤ ·)] {x y : ChangGroup M} :
    x ≤ y ↔ x.quot < y.quot ∨ (x.quot = y.quot ∧ x.remVal ≤ y.remVal) := Iff.rfl

/-- Characterization of `<` in `ChangGroup M` via lexicographic coordinates. -/
@[grind =]
lemma lt_iff [Std.Total (α := M) (· ≤ ·)] {x y : ChangGroup M} :
    x < y ↔ x.quot < y.quot ∨ (x.quot = y.quot ∧ x.remVal < y.remVal) := Iff.rfl

/-- Translation invariance of the lexicographic order on `ChangGroup M`. -/
instance instIsOrderedAddMonoid [Fact (BLAlgebra.IsMVAlgebra M)]
    [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] :
    IsOrderedAddMonoid (ChangGroup M) where
  add_le_add_left a b hab c := by
    rcases le_iff.mp hab with hq | ⟨hq, hr⟩
    · by_cases hac : BLAlgebra.blAdd a.remVal c.remVal = 1 <;>
        by_cases hbc : BLAlgebra.blAdd b.remVal c.remVal = 1
      · rw [add_of_blAdd_eq_one hac, add_of_blAdd_eq_one hbc, le_iff]
        exact Or.inl (by dsimp only; omega)
      · rw [add_of_blAdd_eq_one hac, add_of_blAdd_ne_one hbc, le_iff]
        rcases eq_or_lt_of_le (show a.quot + 1 ≤ b.quot by omega) with heq | hlt
        · refine Or.inr ⟨by dsimp only; omega, ?_⟩
          dsimp only
          exact (BLAlgebra.mul_le_right a.remVal c.remVal).trans
            (BLAlgebra.le_blAdd_right b.remVal c.remVal)
        · exact Or.inl (by dsimp only; omega)
      · rw [add_of_blAdd_ne_one hac, add_of_blAdd_eq_one hbc, le_iff]
        exact Or.inl (by dsimp only; omega)
      · rw [add_of_blAdd_ne_one hac, add_of_blAdd_ne_one hbc, le_iff]
        exact Or.inl (by dsimp only; omega)
    · have hle : BLAlgebra.blAdd a.remVal c.remVal ≤ BLAlgebra.blAdd b.remVal c.remVal :=
        BLAlgebra.blAdd_le_blAdd_left hr c.remVal
      by_cases hac : BLAlgebra.blAdd a.remVal c.remVal = 1
      · have hbc : BLAlgebra.blAdd b.remVal c.remVal = 1 :=
          le_antisymm (BLAlgebra.le_one _) (hac ▸ hle)
        rw [add_of_blAdd_eq_one hac, add_of_blAdd_eq_one hbc, le_iff]
        exact Or.inr ⟨by dsimp only; rw [hq], BLAlgebra.mul_le_mul_right hr c.remVal⟩
      · by_cases hbc : BLAlgebra.blAdd b.remVal c.remVal = 1
        · rw [add_of_blAdd_ne_one hac, add_of_blAdd_eq_one hbc, le_iff]
          exact Or.inl (by dsimp only; omega)
        · rw [add_of_blAdd_ne_one hac, add_of_blAdd_ne_one hbc, le_iff]
          exact Or.inr ⟨by dsimp only; rw [hq], hle⟩

end LinearOrderAndMonotonicity

section StrongUnitAndEmbedding

variable {M : Type*} [BLAlgebra M]

/-- Distinguished strong order unit `(1, 0)` of `ChangGroup M`. -/
@[expose]
def unit [Nontrivial M] : ChangGroup M :=
  ⟨1, 0, BLAlgebra.zero_lt_one_of_nontrivial⟩

/-- The integer quotient coordinate of `ChangGroup.unit` is `1`. -/
@[simp, grind =]
lemma unit_quot [Nontrivial M] : (unit : ChangGroup M).quot = 1 := rfl

/-- The remainder coordinate of `ChangGroup.unit` is `0`. -/
@[simp, grind =]
lemma unit_remVal [Nontrivial M] : (unit : ChangGroup M).remVal = 0 := rfl

/-- Every nontrivial MV-chain produces a nontrivial Chang group (`0 ≠ unit`). -/
instance instNontrivial [Nontrivial M] : Nontrivial (ChangGroup M) where
  exists_pair_ne := ⟨0, unit, fun h ↦ by
    have hq := congrArg quot h
    simp at hq⟩

/-- Natural-number scalar multiples of `ChangGroup.unit` equal `(n, 0)`. -/
@[simp, grind =]
lemma nsmul_unit [Fact (BLAlgebra.IsMVAlgebra M)] [Std.Total (α := M) (· ≤ ·)] [Nontrivial M]
    (n : ℕ) : n • (unit : ChangGroup M) = ⟨(n : ℤ), 0, BLAlgebra.zero_lt_one_of_nontrivial⟩ := by
  induction n with
  | zero => exact ChangGroup.ext rfl rfl
  | succ k ih =>
    rw [succ_nsmul, ih]
    have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
    have hne : BLAlgebra.blAdd (0 : M) (0 : M) ≠ 1 := by
      rw [hMV.zero_blAdd]
      exact BLAlgebra.zero_ne_one_of_nontrivial
    rw [add_of_blAdd_ne_one hne]
    exact ChangGroup.ext (by push_cast; simp [unit_quot]) (hMV.zero_blAdd 0)

/-- `ChangGroup.unit = (1, 0)` is a strong order unit of `ChangGroup M`. -/
theorem isStrongOrderUnit_unit [Fact (BLAlgebra.IsMVAlgebra M)]
    [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] :
    Order.IsStrongOrderUnit (unit : ChangGroup M) := by
  refine ⟨le_iff.mpr (Or.inl Int.zero_lt_one), fun g ↦ ?_⟩
  refine ⟨|g|.quot.natAbs + 1, ?_⟩
  rw [nsmul_unit, le_iff]
  refine Or.inl ?_
  dsimp only
  omega

/-- Canonical order embedding `M →o ChangGroup M` sending `1` to `ChangGroup.unit` and every
`a < 1` to `(0, a)`. -/
@[expose]
noncomputable def embed [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] : M →o ChangGroup M where
  toFun a := by
    classical
    exact if h : a = 1 then unit else ⟨0, a, lt_of_le_of_ne (BLAlgebra.le_one a) h⟩
  monotone' a b hab := by
    classical
    dsimp only
    by_cases hb : b = 1
    · split_ifs
      · exact le_rfl
      · exact le_iff.mpr (Or.inl Int.zero_lt_one)
    · have ha : a ≠ 1 := fun ha1 ↦ hb (le_antisymm (BLAlgebra.le_one b) (ha1 ▸ hab))
      split_ifs with ha'
      · exact absurd ha' ha
      · exact le_iff.mpr (Or.inr ⟨rfl, hab⟩)

/-- Evaluation of `ChangGroup.embed` at `0` equals `0`. -/
@[simp, grind =]
lemma embed_zero [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] : embed (0 : M) = 0 := by
  classical
  change (if h : (0 : M) = 1 then _ else _) = 0
  split_ifs with h
  · exact absurd h BLAlgebra.zero_ne_one_of_nontrivial
  · rfl

/-- Evaluation of `ChangGroup.embed` at `1` equals `ChangGroup.unit`. -/
@[simp, grind =]
lemma embed_one [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] : embed (1 : M) = unit := by
  classical
  change (if h : (1 : M) = 1 then _ else _) = unit
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Evaluation of `ChangGroup.embed` on an element `a < 1` is `⟨0, a, ha⟩`. -/
lemma embed_lt_one [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] {a : M} (ha : a < 1) :
    embed a = ⟨0, a, ha⟩ := by
  classical
  change (if h : a = 1 then _ else _) = (⟨0, a, ha⟩ : ChangGroup M)
  split_ifs with h
  · exact absurd h ha.ne
  · rfl

/-- `ChangGroup.embed : M →o ChangGroup M` is strictly monotone. -/
theorem embed_strictMono [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] :
    StrictMono (embed (M := M)) := by
  intro a b hab
  by_cases hb : b = 1
  · subst hb
    rw [embed_one, embed_lt_one hab, lt_iff]
    exact Or.inl Int.zero_lt_one
  · have hb_lt : b < 1 := lt_of_le_of_ne (BLAlgebra.le_one b) hb
    have ha_lt : a < 1 := hab.trans hb_lt
    rw [embed_lt_one ha_lt, embed_lt_one hb_lt, lt_iff]
    exact Or.inr ⟨rfl, hab⟩

/-- `ChangGroup.embed` reflects and preserves `≤`. -/
@[simp, grind =]
lemma embed_le_embed_iff [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] {a b : M} :
    embed a ≤ embed b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ embed.monotone h⟩
  rcases total_of (· ≤ ·) a b with hab | hba
  · exact hab
  · by_contra hnot
    exact absurd h (not_le_of_gt (embed_strictMono (lt_of_le_not_ge hba hnot)))

/-- `ChangGroup.embed` reflects and preserves `<`. -/
@[simp, grind =]
lemma embed_lt_embed_iff [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] {a b : M} :
    embed a < embed b ↔ a < b :=
  ⟨fun h ↦ lt_of_le_not_ge (embed_le_embed_iff.mp h.le)
    (mt embed_le_embed_iff.mpr h.not_ge), fun h ↦ embed_strictMono h⟩

/-- `ChangGroup.embed` is injective. -/
@[simp, grind =]
lemma embed_inj [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] {a b : M} :
    embed a = embed b ↔ a = b :=
  ⟨fun h ↦ le_antisymm (embed_le_embed_iff.mp h.le) (embed_le_embed_iff.mp h.ge),
    congrArg embed⟩

/-- Every image `ChangGroup.embed a` is nonnegative. -/
@[simp]
lemma zero_le_embed [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] (a : M) : 0 ≤ embed a := by
  rw [← embed_zero, embed_le_embed_iff]
  exact BLAlgebra.zero_le a

/-- Every image `ChangGroup.embed a` is bounded above by `ChangGroup.unit`. -/
@[simp]
lemma embed_le_unit [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] (a : M) : embed a ≤ unit := by
  rw [← embed_one, embed_le_embed_iff]
  exact BLAlgebra.le_one a

/-- `ChangGroup.embed a < ChangGroup.unit` if and only if `a < 1`. -/
@[simp, grind =]
lemma embed_lt_unit_iff [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] {a : M} :
    embed a < unit ↔ a < 1 := by
  rw [← embed_one, embed_lt_embed_iff]

/-- Characterization of the unit interval `[0, unit]` in `ChangGroup M` as the range of
`ChangGroup.embed`. -/
theorem mem_Icc_unit_iff [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] {x : ChangGroup M} :
    x ∈ Set.Icc (0 : ChangGroup M) unit ↔ ∃ a : M, embed a = x := by
  constructor
  · rintro ⟨hx0, hxu⟩
    rcases le_iff.mp hx0 with hq0 | ⟨hq0, _⟩
    · rcases le_iff.mp hxu with hqu | ⟨hqu, hr0⟩
      · simp only [zero_quot, unit_quot] at hq0 hqu
        omega
      · refine ⟨1, ?_⟩
        rw [embed_one]
        exact ChangGroup.ext hqu.symm (le_antisymm hr0 (BLAlgebra.zero_le _)).symm
    · refine ⟨x.remVal, ?_⟩
      rw [embed_lt_one x.rem_lt_one]
      exact ChangGroup.ext hq0 rfl
  · rintro ⟨a, rfl⟩
    exact ⟨zero_le_embed a, embed_le_unit a⟩

/-- Order isomorphism between `M` and the unit interval `[0, ChangGroup.unit]` of
`ChangGroup M`. -/
@[expose]
noncomputable def orderIsoIcc [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] :
    M ≃o Set.Icc (0 : ChangGroup M) unit where
  toFun a := ⟨embed a, zero_le_embed a, embed_le_unit a⟩
  invFun x := by
    classical
    exact if x.val = unit then 1 else x.val.remVal
  left_inv a := by
    classical
    dsimp only
    by_cases ha : a = 1
    · subst ha
      split_ifs with h
      · rfl
      · exact absurd embed_one h
    · have ha_lt : a < 1 := lt_of_le_of_ne (BLAlgebra.le_one a) ha
      have hne : (⟨0, a, ha_lt⟩ : ChangGroup M) ≠ unit := fun h ↦ by
        have hq := congrArg quot h
        simp at hq
      split_ifs with h
      · exact absurd (h ▸ embed_lt_one ha_lt) hne.symm
      · rw [embed_lt_one ha_lt]
  right_inv x := by
    classical
    apply Subtype.ext
    dsimp only
    by_cases hxu : x.val = unit
    · split_ifs
      rw [embed_one, hxu]
    · split_ifs
      rcases x.property with ⟨hx0, hxu'⟩
      have hq : x.val.quot = 0 := by
        rcases le_iff.mp hx0 with h0 | ⟨h0, _⟩
        · rcases le_iff.mp hxu' with h1 | ⟨h1, hr0⟩
          · simp only [zero_quot, unit_quot] at h0 h1
            omega
          · exact absurd (ChangGroup.ext h1 (le_antisymm hr0 (BLAlgebra.zero_le _))) hxu
        · exact h0.symm
      rw [embed_lt_one x.val.rem_lt_one]
      exact ChangGroup.ext hq.symm rfl
  map_rel_iff' := embed_le_embed_iff

/-- Underlying `ChangGroup M` element of `ChangGroup.orderIsoIcc a` is `ChangGroup.embed a`. -/
@[simp, grind =]
lemma coe_orderIsoIcc_apply [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] (a : M) :
    (orderIsoIcc a : ChangGroup M) = embed a := rfl

/-- Applying `ChangGroup.embed` to `ChangGroup.orderIsoIcc.symm x` recovers `x.1`. -/
@[simp, grind =]
lemma embed_orderIsoIcc_symm [Std.Total (α := M) (· ≤ ·)] [Nontrivial M]
    (x : Set.Icc (0 : ChangGroup M) unit) : embed (orderIsoIcc.symm x) = x.val :=
  congrArg Subtype.val (orderIsoIcc.apply_symm_apply x)

/-- `ChangGroup.embed` translates residual negation into `unit - embed a`. -/
@[simp, grind =]
theorem embed_neg [Fact (BLAlgebra.IsMVAlgebra M)] [Std.Total (α := M) (· ≤ ·)] [Nontrivial M]
    (a : M) : embed (BLAlgebra.neg a) = unit - embed a := by
  have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
  symm
  rw [sub_eq_iff_eq_add]
  by_cases ha0 : a = 0
  · subst ha0
    rw [BLAlgebra.neg_zero, embed_one, embed_zero, add_zero]
  · by_cases ha1 : a = 1
    · subst ha1
      rw [BLAlgebra.neg_one, embed_zero, embed_one, zero_add]
    · have ha_lt : a < 1 := lt_of_le_of_ne (BLAlgebra.le_one a) ha1
      have hna_lt : BLAlgebra.neg a < 1 := hMV.neg_lt_one_of_ne_zero ha0
      rw [embed_lt_one ha_lt, embed_lt_one hna_lt]
      have heq : BLAlgebra.blAdd (BLAlgebra.neg a) a = 1 := hMV.blAdd_eq_one_iff.mpr le_rfl
      rw [add_of_blAdd_eq_one heq]
      exact ChangGroup.ext (by simp [unit_quot]) (by simp [unit_remVal, BLAlgebra.neg_mul_self])

/-- `ChangGroup.embed` translates the Łukasiewicz sum `blAdd a b` into
`min (embed a + embed b) unit`. -/
@[simp, grind =]
theorem embed_blAdd [Fact (BLAlgebra.IsMVAlgebra M)] [Std.Total (α := M) (· ≤ ·)] [Nontrivial M]
    (a b : M) : embed (BLAlgebra.blAdd a b) = min (embed a + embed b) unit := by
  have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
  have h1 : (1 : M) = BLAlgebra.neg 0 := BLAlgebra.neg_zero.symm
  by_cases ha : a = 1
  · subst ha
    rw [BLAlgebra.blAdd_comm, h1, BLAlgebra.blAdd_neg_zero, ← h1, embed_one]
    have hge : unit ≤ unit + embed b := le_add_of_nonneg_right (zero_le_embed b)
    exact (min_eq_right hge).symm
  · by_cases hb : b = 1
    · subst hb
      rw [h1, BLAlgebra.blAdd_neg_zero, ← h1, embed_one]
      have hge : unit ≤ embed a + unit := le_add_of_nonneg_left (zero_le_embed a)
      exact (min_eq_right hge).symm
    · have ha_lt : a < 1 := lt_of_le_of_ne (BLAlgebra.le_one a) ha
      have hb_lt : b < 1 := lt_of_le_of_ne (BLAlgebra.le_one b) hb
      rw [embed_lt_one ha_lt, embed_lt_one hb_lt]
      by_cases hsum : BLAlgebra.blAdd a b = 1
      · rw [hsum, embed_one, add_of_blAdd_eq_one hsum]
        have hge : unit ≤ (⟨0 + 0 + 1, a * b, BLAlgebra.mul_lt_one_of_lt_left ha_lt b⟩ :
            ChangGroup M) := le_iff.mpr (Or.inr ⟨rfl, BLAlgebra.zero_le _⟩)
        exact (min_eq_right hge).symm
      · have hsum_lt : BLAlgebra.blAdd a b < 1 := lt_of_le_of_ne (BLAlgebra.le_one _) hsum
        rw [embed_lt_one hsum_lt, add_of_blAdd_ne_one hsum]
        have hlt : (⟨0 + 0, BLAlgebra.blAdd a b, hsum_lt⟩ : ChangGroup M) < unit :=
          lt_iff.mpr (Or.inl Int.zero_lt_one)
        rw [min_eq_left hlt.le]
        exact ChangGroup.ext rfl rfl

/-- `ChangGroup.embed` translates monoid multiplication `a * b` into
`max (embed a + embed b - unit) 0`. -/
@[simp, grind =]
theorem embed_mul [Fact (BLAlgebra.IsMVAlgebra M)] [Std.Total (α := M) (· ≤ ·)] [Nontrivial M]
    (a b : M) : embed (a * b) = max (embed a + embed b - unit) 0 := by
  have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
  by_cases ha : a = 1
  · subst ha
    rw [one_mul, embed_one]
    have h0 : (0 : ChangGroup M) ≤ unit + embed b - unit := by
      rw [add_sub_cancel_left]
      exact zero_le_embed b
    rw [max_eq_left h0, add_sub_cancel_left]
  · by_cases hb : b = 1
    · subst hb
      rw [mul_one, embed_one, add_sub_cancel_right]
      exact (max_eq_left (zero_le_embed a)).symm
    · have ha_lt : a < 1 := lt_of_le_of_ne (BLAlgebra.le_one a) ha
      have hb_lt : b < 1 := lt_of_le_of_ne (BLAlgebra.le_one b) hb
      rw [embed_lt_one ha_lt, embed_lt_one hb_lt]
      by_cases hsum : BLAlgebra.blAdd a b = 1
      · have hab_lt : a * b < 1 := BLAlgebra.mul_lt_one_of_lt_left ha_lt b
        rw [embed_lt_one hab_lt, add_of_blAdd_eq_one hsum]
        have hsub : (⟨0 + 0 + 1, a * b, hab_lt⟩ : ChangGroup M) - unit = ⟨0, a * b, hab_lt⟩ := by
          rw [sub_eq_iff_eq_add]
          have hne0 : BLAlgebra.blAdd (a * b) 0 ≠ 1 := by
            rw [hMV.blAdd_zero]
            exact hab_lt.ne
          rw [add_of_blAdd_ne_one hne0]
          exact ChangGroup.ext (by simp [unit_quot]) (hMV.blAdd_zero (a * b)).symm
        rw [hsub]
        have hnonneg : (0 : ChangGroup M) ≤ ⟨0, a * b, hab_lt⟩ :=
          le_iff.mpr (Or.inr ⟨rfl, BLAlgebra.zero_le _⟩)
        exact (max_eq_left hnonneg).symm
      · have ha_le : a ≤ BLAlgebra.neg b :=
          (total_of (· ≤ ·) a (BLAlgebra.neg b)).resolve_right (mt hMV.blAdd_eq_one_iff.mpr hsum)
        have hab0 : a * b = 0 := BLAlgebra.le_neg_iff.mp ha_le
        rw [hab0, embed_zero, add_of_blAdd_ne_one hsum]
        have hneg : (⟨0 + 0, BLAlgebra.blAdd a b, lt_of_le_of_ne (BLAlgebra.le_one _) hsum⟩ :
            ChangGroup M) - unit ≤ 0 := by
          rw [sub_nonpos, le_iff]
          exact Or.inl Int.zero_lt_one
        exact (max_eq_right hneg).symm

/-- `ChangGroup.embed` translates residuation `a ↠ b` into
`min (unit - embed a + embed b) unit`. -/
@[simp, grind =]
theorem embed_resid [Fact (BLAlgebra.IsMVAlgebra M)] [Std.Total (α := M) (· ≤ ·)] [Nontrivial M]
    (a b : M) : embed (BLAlgebra.resid a b) = min (unit - embed a + embed b) unit := by
  have hMV : BLAlgebra.IsMVAlgebra M := Fact.out
  rw [← hMV.blAdd_neg_left a b, embed_blAdd, embed_neg]

end StrongUnitAndEmbedding

end ChangGroup

end ChangGroupConstruction

section HahnAndUnitIntervalEmbedding

section HahnRealization

open scoped HahnSeries

private lemma exists_addMonoidHom_real_strictMonoOn_finset_of_pos {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (u : G) (hu : 0 < u) (F : Finset G) :
    ∃ φ : G →+ ℝ, φ u = 1 ∧ ∀ a ∈ F, ∀ b ∈ F, a < b → φ a < φ b := by
  classical
  obtain ⟨h, hinj, -⟩ := hahnEmbedding_isOrderedAddMonoid G
  have h_pos : ∀ {d : G}, 0 < d → 0 < h d := fun hd ↦
    lt_of_le_of_ne (by simpa only [map_zero] using OrderHomClass.mono h hd.le)
      (fun heq ↦ hd.ne' (hinj (by simpa only [map_zero] using heq.symm)))
  let D : Finset G := insert u (((F ×ˢ F).image (fun p ↦ p.1 - p.2)).filter (0 < ·))
  have huD : u ∈ D := Finset.mem_insert_self u _
  have hD_pos : ∀ d ∈ D, 0 < d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hu
    · exact (Finset.mem_filter.mp hd').2
  have hD_ne : ∀ d ∈ D, (ofLex (h d)).orderTop ≠ ⊤ := fun d hd ↦
    HahnSeries.orderTop_ne_top.mpr fun heq ↦ (h_pos (hD_pos d hd)).ne' (ofLex.injective heq)
  let κ : {d : G // d ∈ D} → FiniteArchimedeanClass G := fun d ↦
    (ofLex (h d.val)).orderTop.untop (hD_ne d.val d.property)
  let K : Finset (FiniteArchimedeanClass G) := D.attach.image κ
  have hK_nonempty : K.Nonempty := ⟨κ ⟨u, huD⟩, Finset.mem_image_of_mem κ (Finset.mem_attach _ _)⟩
  let L : Finset ℝ := D.attach.image (fun d ↦ (ofLex (h d.val)).leadingCoeff)
  have hL_nonempty : L.Nonempty :=
    ⟨(ofLex (h u)).leadingCoeff,
      Finset.mem_image.mpr ⟨⟨u, huD⟩, Finset.mem_attach _ _, rfl⟩⟩
  let c_min : ℝ := L.min' hL_nonempty
  have hc_min_pos : 0 < c_min := by
    rw [Finset.lt_min'_iff]
    rintro r hr
    obtain ⟨⟨d, hd⟩, -, rfl⟩ := Finset.mem_image.mp hr
    exact HahnSeries.leadingCoeff_pos_iff.mpr (h_pos (hD_pos d hd))
  have hc_min_le : ∀ d ∈ D, c_min ≤ (ofLex (h d)).leadingCoeff := fun d hd ↦
    Finset.min'_le L _ (Finset.mem_image_of_mem _ (Finset.mem_attach D ⟨d, hd⟩))
  let A : Finset ℝ := (D ×ˢ K).image (fun p ↦ |(ofLex (h p.1)).coeff p.2|)
  have hA_nonempty : A.Nonempty :=
    ⟨|(ofLex (h u)).coeff (κ ⟨u, huD⟩)|, Finset.mem_image.mpr
      ⟨(u, κ ⟨u, huD⟩), Finset.mem_product.mpr
        ⟨huD, Finset.mem_image_of_mem κ (Finset.mem_attach _ _)⟩, rfl⟩⟩
  let M_bound : ℝ := A.max' hA_nonempty
  have hM_nonneg : 0 ≤ M_bound := by
    obtain ⟨r, hr⟩ := hA_nonempty
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
    exact (abs_nonneg _).trans (Finset.le_max' A _ hr)
  have hM_bound_le : ∀ d ∈ D, ∀ k ∈ K, |(ofLex (h d)).coeff k| ≤ M_bound := fun d hd k hk ↦
    Finset.le_max' A _ (Finset.mem_image.mpr ⟨(d, k), Finset.mem_product.mpr ⟨hd, hk⟩, rfl⟩)
  let C : ℝ := 2 + (K.card : ℝ) * M_bound / c_min
  have hC_ge_two : 2 ≤ C :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hM_nonneg) hc_min_pos.le)
  have hC_pos : 0 < C := by linarith
  have hC_ge_one : 1 ≤ C := by linarith
  let expFn : FiniteArchimedeanClass G → ℕ := fun k ↦ (K.filter (k < ·)).card
  let w : FiniteArchimedeanClass G → ℝ := fun k ↦ C ^ expFn k
  let Ψ : Lex (HahnSeries (FiniteArchimedeanClass G) ℝ) →+ ℝ :=
    { toFun x := ∑ k ∈ K, w k * (ofLex x).coeff k
      map_zero' := by simp
      map_add' x y := by
        simp only [ofLex_add, HahnSeries.coeff_add, mul_add, Finset.sum_add_distrib] }
  let φ₀ : G →+ ℝ := Ψ.comp h.toAddMonoidHom
  have hφ₀_pos : ∀ d ∈ D, 0 < φ₀ d := by
    intro d hd
    let k₀ := κ ⟨d, hd⟩
    have hk₀_mem : k₀ ∈ K := Finset.mem_image_of_mem κ (Finset.mem_attach D ⟨d, hd⟩)
    have hsplit : φ₀ d = w k₀ * (ofLex (h d)).coeff k₀ +
        ∑ k ∈ K.erase k₀, w k * (ofLex (h d)).coeff k :=
      (Finset.add_sum_erase K (fun k ↦ w k * (ofLex (h d)).coeff k) hk₀_mem).symm
    have hlead : c_min * w k₀ ≤ w k₀ * (ofLex (h d)).coeff k₀ := by
      have hcoeff : (ofLex (h d)).coeff k₀ = (ofLex (h d)).leadingCoeff :=
        HahnSeries.coeff_untop_eq_leadingCoeff (hD_ne d hd)
      rw [hcoeff, mul_comm (w k₀)]
      exact mul_le_mul_of_nonneg_right (hc_min_le d hd) (pow_nonneg hC_pos.le _)
    have hterm_bound : ∀ k ∈ K.erase k₀, C * |w k * (ofLex (h d)).coeff k| ≤ w k₀ * M_bound := by
      intro k hk
      have hk_mem : k ∈ K := (Finset.mem_erase.mp hk).2
      have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      rcases lt_trichotomy k k₀ with hlt | heq | hgt
      · have horder : (k : WithTop (FiniteArchimedeanClass G)) < (ofLex (h d)).orderTop := by
          have hk₀_top : (k₀ : WithTop (FiniteArchimedeanClass G)) = (ofLex (h d)).orderTop :=
            WithTop.coe_untop _ (hD_ne d hd)
          rwa [← hk₀_top, WithTop.coe_lt_coe]
        rw [HahnSeries.coeff_eq_zero_of_lt_orderTop horder, mul_zero, abs_zero, mul_zero]
        exact mul_nonneg (pow_nonneg hC_pos.le _) hM_nonneg
      · exact absurd heq hk_ne
      · have hsub : K.filter (k < ·) ⊂ K.filter (k₀ < ·) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨k, Finset.mem_filter.mpr ⟨hk_mem, hgt⟩, fun hmem ↦ ?_⟩
            exact (lt_irrefl k) (Finset.mem_filter.mp hmem).2
          · intro j hj
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
              hgt.trans (Finset.mem_filter.mp hj).2⟩
        have hexp : expFn k + 1 ≤ expFn k₀ := Finset.card_lt_card hsub
        have hw_le : C * w k ≤ w k₀ := by
          calc
            C * w k = C ^ (expFn k + 1) := by dsimp only [w]; rw [pow_succ']
            _ ≤ C ^ expFn k₀ := pow_le_pow_right₀ hC_ge_one hexp
        have hw_nonneg : 0 ≤ w k := pow_nonneg hC_pos.le _
        rw [abs_mul, abs_of_nonneg hw_nonneg, ← mul_assoc]
        exact mul_le_mul hw_le (hM_bound_le d hd k hk_mem) (abs_nonneg _)
          (pow_nonneg hC_pos.le _)
    have hsum_bound : C * |∑ k ∈ K.erase k₀, w k * (ofLex (h d)).coeff k| ≤
        (K.card : ℝ) * (w k₀ * M_bound) := by
      calc
        C * |∑ k ∈ K.erase k₀, w k * (ofLex (h d)).coeff k|
          ≤ C * ∑ k ∈ K.erase k₀, |w k * (ofLex (h d)).coeff k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hC_pos.le
        _ = ∑ k ∈ K.erase k₀, C * |w k * (ofLex (h d)).coeff k| := Finset.mul_sum _ _ _
        _ ≤ ∑ _k ∈ K.erase k₀, w k₀ * M_bound := Finset.sum_le_sum hterm_bound
        _ = ((K.erase k₀).card : ℝ) * (w k₀ * M_bound) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K.card : ℝ) * (w k₀ * M_bound) := by
            gcongr
            exact Finset.erase_subset k₀ K
    have hstrict : C * |∑ k ∈ K.erase k₀, w k * (ofLex (h d)).coeff k| < C * (c_min * w k₀) := by
      have hw0_pos : 0 < w k₀ := pow_pos hC_pos _
      have hC_eq : C * (c_min * w k₀) = 2 * (c_min * w k₀) + (K.card : ℝ) * (w k₀ * M_bound) := by
        dsimp only [C]
        field_simp [hc_min_pos.ne']
      have h2_pos : 0 < 2 * (c_min * w k₀) := mul_pos two_pos (mul_pos hc_min_pos hw0_pos)
      calc
        C * |∑ k ∈ K.erase k₀, w k * (ofLex (h d)).coeff k|
          ≤ (K.card : ℝ) * (w k₀ * M_bound) := hsum_bound
        _ < 2 * (c_min * w k₀) + (K.card : ℝ) * (w k₀ * M_bound) := lt_add_of_pos_left _ h2_pos
        _ = C * (c_min * w k₀) := hC_eq.symm
    have htail_lt : |∑ k ∈ K.erase k₀, w k * (ofLex (h d)).coeff k| < c_min * w k₀ :=
      lt_of_mul_lt_mul_left hstrict hC_pos.le
    have htail_gt : -(w k₀ * (ofLex (h d)).coeff k₀) <
        ∑ k ∈ K.erase k₀, w k * (ofLex (h d)).coeff k := by
      have hneg := (abs_lt.mp (htail_lt.trans_le hlead)).1
      exact hneg
    linarith
  have hφ₀_u : 0 < φ₀ u := hφ₀_pos u huD
  let φ : G →+ ℝ := (AddMonoidHom.mulLeft ((φ₀ u)⁻¹)).comp φ₀
  refine ⟨φ, ?_, ?_⟩
  · change (φ₀ u)⁻¹ * φ₀ u = 1
    exact inv_mul_cancel₀ hφ₀_u.ne'
  · intro a ha b hb hab
    have hdiff_mem : b - a ∈ D := Finset.mem_insert_of_mem <| Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, rfl⟩, sub_pos.mpr hab⟩
    have hdiff_pos : 0 < φ₀ (b - a) := hφ₀_pos (b - a) hdiff_mem
    rw [map_sub, sub_pos] at hdiff_pos
    change (φ₀ u)⁻¹ * φ₀ a < (φ₀ u)⁻¹ * φ₀ b
    exact mul_lt_mul_of_pos_left hdiff_pos (inv_pos.mpr hφ₀_u)

end HahnRealization

namespace ChangGroup

/-- Any finite subset `F` of `ChangGroup M` admits an additive group homomorphism
`φ : ChangGroup M →+ ℝ` such that `φ unit = 1` and `φ` is strictly monotone on `F`. -/
theorem exists_addMonoidHom_strictMonoOn_finset {M : Type*} [BLAlgebra M]
    [Fact (BLAlgebra.IsMVAlgebra M)] [Std.Total (α := M) (· ≤ ·)] [Nontrivial M]
    (F : Finset (ChangGroup M)) :
    ∃ φ : ChangGroup M →+ ℝ, φ unit = 1 ∧ ∀ a ∈ F, ∀ b ∈ F, a < b → φ a < φ b :=
  exists_addMonoidHom_real_strictMonoOn_finset_of_pos unit (lt_iff.mpr (Or.inl Int.zero_lt_one)) F

end ChangGroup

namespace BLAlgebra

open unitInterval

/-- **Chang's Finite Embedding Theorem**: for any totally ordered, nontrivial involutive
BL-algebra (MV-chain) `M` and any finite subset `S ⊆ M`, there exists a map
`f : M → TAlgebra TNorm.lukasiewicz` preserving `0` and `1` globally and preserving `<`, `⊓`, `⊔`,
`*`, and `↠` on `S`. -/
theorem exists_unitInterval_embedding_of_finset {M : Type*} [BLAlgebra M]
    (hMV : IsMVAlgebra M) [Std.Total (α := M) (· ≤ ·)] [Nontrivial M] (S : Finset M) :
    ∃ f : M → TAlgebra TNorm.lukasiewicz,
      f 0 = 0 ∧
      f 1 = 1 ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) ∧
      (∀ a ∈ S, ∀ b ∈ S, f (a ⊓ b) = f a ⊓ f b ∧ f (a ⊔ b) = f a ⊔ f b) ∧
      (∀ a ∈ S, ∀ b ∈ S, f (a * b) = f a * f b ∧ f (a ↠ b) = (f a ↠ f b)) := by
  classical
  let _ : Fact (IsMVAlgebra M) := ⟨hMV⟩
  let S' : Finset (ChangGroup M) :=
    insert 0 (insert ChangGroup.unit (S.image ChangGroup.embed))
  let F : Finset (ChangGroup M) := S' ∪ S'.biUnion (fun x ↦ S'.image (x + ·))
  obtain ⟨φ, hφ_unit, hφ_lt⟩ := ChangGroup.exists_addMonoidHom_strictMonoOn_finset F
  have hS'_sub : S' ⊆ F := Finset.subset_union_left
  have h0F : (0 : ChangGroup M) ∈ F := hS'_sub (Finset.mem_insert_self _ _)
  have huF : (ChangGroup.unit : ChangGroup M) ∈ F :=
    hS'_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hmemF : ∀ a ∈ S, ChangGroup.embed a ∈ F := fun a ha ↦
    hS'_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)))
  have hsumF : ∀ a ∈ S, ∀ b ∈ S, ChangGroup.embed a + ChangGroup.embed b ∈ F := fun a ha b hb ↦ by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ChangGroup.embed a, ?_, ?_⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
    · exact Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)))
  have hφ_le : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → φ x ≤ φ y := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (hφ_lt x hx y hy hlt).le
  have hφ_unit_bounds : ∀ a ∈ S, 0 ≤ φ (ChangGroup.embed a) ∧ φ (ChangGroup.embed a) ≤ 1 :=
    fun a ha ↦ by
      have h0 : φ 0 ≤ φ (ChangGroup.embed a) :=
        hφ_le 0 h0F (ChangGroup.embed a) (hmemF a ha) (ChangGroup.zero_le_embed a)
      have h1 : φ (ChangGroup.embed a) ≤ φ ChangGroup.unit :=
        hφ_le (ChangGroup.embed a) (hmemF a ha) ChangGroup.unit huF (ChangGroup.embed_le_unit a)
      rw [map_zero] at h0
      rw [hφ_unit] at h1
      exact ⟨h0, h1⟩
  let f : M → TAlgebra TNorm.lukasiewicz := fun a ↦
    ⟨⟨max 0 (min 1 (φ (ChangGroup.embed a))),
      le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩
  have hf_val : ∀ a ∈ S, ((f a).val : ℝ) = φ (ChangGroup.embed a) := fun a ha ↦ by
    obtain ⟨h0, h1⟩ := hφ_unit_bounds a ha
    change max 0 (min 1 (φ (ChangGroup.embed a))) = φ (ChangGroup.embed a)
    rw [min_eq_right h1, max_eq_right h0]
  have hf0 : f 0 = 0 := by
    apply TAlgebra.ext; apply Subtype.ext
    change max 0 (min 1 (φ (ChangGroup.embed 0))) = 0
    rw [ChangGroup.embed_zero, map_zero]
    norm_num
  have hf1 : f 1 = 1 := by
    apply TAlgebra.ext; apply Subtype.ext
    change max 0 (min 1 (φ (ChangGroup.embed 1))) = 1
    rw [ChangGroup.embed_one, hφ_unit]
    norm_num
  have hflt : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b := fun a ha b hb hab ↦ by
    rw [← TAlgebra.val_lt_val_iff, ← Subtype.coe_lt_coe, hf_val a ha, hf_val b hb]
    exact hφ_lt _ (hmemF a ha) _ (hmemF b hb) (ChangGroup.embed_lt_embed_iff.mpr hab)
  have hfle : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f a ≤ f b := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hflt a ha b hb hlt).le
  refine ⟨f, hf0, hf1, hflt, fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · rcases total_of (· ≤ ·) a b with hab | hba
    · have hfab : f a ≤ f b := hfle a ha b hb hab
      exact ⟨by rw [inf_eq_left.mpr hab, inf_eq_left.mpr hfab],
        by rw [sup_eq_right.mpr hab, sup_eq_right.mpr hfab]⟩
    · have hfba : f b ≤ f a := hfle b hb a ha hba
      exact ⟨by rw [inf_eq_right.mpr hba, inf_eq_right.mpr hfba],
        by rw [sup_eq_left.mpr hba, sup_eq_left.mpr hfba]⟩
  · refine ⟨?_, ?_⟩
    · apply TAlgebra.ext; apply Subtype.ext
      rw [TAlgebra.coe_val_mul_lukasiewicz, hf_val a ha, hf_val b hb]
      by_cases hsum : ChangGroup.embed a + ChangGroup.embed b ≤ ChangGroup.unit
      · have hle1 : φ (ChangGroup.embed a) + φ (ChangGroup.embed b) ≤ 1 := by
          have h := hφ_le _ (hsumF a ha b hb) ChangGroup.unit huF hsum
          rwa [map_add, hφ_unit] at h
        have hemul0 : ChangGroup.embed (a * b) = 0 := by
          rw [ChangGroup.embed_mul, max_eq_right (sub_nonpos.mpr hsum)]
        have hmul0 : a * b = 0 := by
          rw [← ChangGroup.embed_inj, hemul0, ChangGroup.embed_zero]
        rw [hmul0, hf0, TAlgebra.val_zero, Set.Icc.coe_zero, max_eq_left (by linarith)]
      · have hgt : ChangGroup.unit < ChangGroup.embed a + ChangGroup.embed b :=
          lt_of_not_ge hsum
        have hgt1 : 1 < φ (ChangGroup.embed a) + φ (ChangGroup.embed b) := by
          have h := hφ_lt ChangGroup.unit huF _ (hsumF a ha b hb) hgt
          rwa [map_add, hφ_unit] at h
        have hemul : ChangGroup.embed (a * b) =
            ChangGroup.embed a + ChangGroup.embed b - ChangGroup.unit := by
          rw [ChangGroup.embed_mul]
          exact max_eq_left (sub_nonneg.mpr hgt.le)
        have hφ_mul : φ (ChangGroup.embed (a * b)) =
            φ (ChangGroup.embed a) + φ (ChangGroup.embed b) - 1 := by
          rw [hemul, map_sub, map_add, hφ_unit]
        obtain ⟨_, ha1⟩ := hφ_unit_bounds a ha
        obtain ⟨_, hb1⟩ := hφ_unit_bounds b hb
        change max 0 (min 1 (φ (ChangGroup.embed (a * b)))) =
          max 0 (φ (ChangGroup.embed a) + φ (ChangGroup.embed b) - 1)
        rw [hφ_mul, min_eq_right (by linarith), max_eq_right (by linarith)]
    · by_cases hab : a ≤ b
      · rw [le_iff_resid_eq_one.mp hab, hf1, le_iff_resid_eq_one.mp (hfle a ha b hb hab)]
      · have hba : b < a := lt_of_le_not_ge ((total_of (· ≤ ·) a b).resolve_left hab) hab
        have hfba : f b < f a := hflt b hb a ha hba
        have hfba_val : ((f b).val : ℝ) < ((f a).val : ℝ) := hfba
        have heba : ChangGroup.embed b < ChangGroup.embed a := ChangGroup.embed_lt_embed_iff.mpr hba
        have heresid : ChangGroup.embed (a ↠ b) =
            ChangGroup.unit - ChangGroup.embed a + ChangGroup.embed b := by
          rw [ChangGroup.embed_resid]
          have hle :
              ChangGroup.unit - ChangGroup.embed a + ChangGroup.embed b ≤ ChangGroup.unit := by
            have hneg : ChangGroup.embed b - ChangGroup.embed a ≤ 0 := sub_nonpos.mpr heba.le
            have h1 := add_le_add_right hneg ChangGroup.unit
            rw [add_zero] at h1
            convert h1 using 1
            abel
          exact min_eq_left hle
        have hφ_resid : φ (ChangGroup.embed (a ↠ b)) =
            1 - φ (ChangGroup.embed a) + φ (ChangGroup.embed b) := by
          rw [heresid, map_add, map_sub, hφ_unit]
        obtain ⟨_, ha1⟩ := hφ_unit_bounds a ha
        obtain ⟨hb0, _⟩ := hφ_unit_bounds b hb
        apply TAlgebra.ext; apply Subtype.ext
        rw [TAlgebra.coe_val_resid_lukasiewicz, hf_val a ha, hf_val b hb]
        change max 0 (min 1 (φ (ChangGroup.embed (a ↠ b)))) =
          min 1 (φ (ChangGroup.embed b) - φ (ChangGroup.embed a) + 1)
        rw [hf_val a ha, hf_val b hb] at hfba_val
        rw [hφ_resid, min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith)]
        ring

end BLAlgebra

namespace ChangGroup

open scoped TAlgebra

/-- `ChangGroup.unit` is a strong order unit of `ChangGroup (TAlgebra TNorm.lukasiewicz)`. -/
theorem isStrongOrderUnit_unit_tAlgebra_lukasiewicz :
    Order.IsStrongOrderUnit (unit : ChangGroup (TAlgebra TNorm.lukasiewicz)) :=
  isStrongOrderUnit_unit

/-- Concrete non-vacuity witness: `ChangGroup (TAlgebra TNorm.lukasiewicz)` is a nontrivial
linearly ordered abelian group possessing a strong order unit. -/
theorem exists_nontrivial_strongOrderUnit :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (_ : Nontrivial G) (u : G), Order.IsStrongOrderUnit u :=
  ⟨ChangGroup (TAlgebra TNorm.lukasiewicz), inferInstance, inferInstance, inferInstance,
    inferInstance, unit, isStrongOrderUnit_unit_tAlgebra_lukasiewicz⟩

end ChangGroup

end HahnAndUnitIntervalEmbedding

end PaperLib
