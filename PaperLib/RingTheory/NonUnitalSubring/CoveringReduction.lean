module

public import PaperLib.GroupTheory.Coset.SubgroupCoverProduct
public import PaperLib.RingTheory.NonUnitalSubring.Covering
public import PaperLib.RingTheory.SimpleRing.Centroid
public import Mathlib.RingTheory.TwoSidedIdeal.Instances

import PaperLib.GroupTheory.Coset.Cover
import PaperLib.GroupTheory.PGroup.CoveringNumber

/-!
# Neumann–Lewin Core Reduction, Primary Decomposition, and Coprime Product Formulas

This module develops finite-quotient reduction, primary decomposition, and coprime product
formulas for substructure covering invariants of associative (not necessarily unital or
commutative) rings `[NonUnitalRing R]`:

1. **Neumann–Lewin Finite-Index Two-Sided Ideal Core Reduction**:
   - *Lewin's finite-index core lemma*: every non-unital subring `K : NonUnitalSubring R` of finite
     additive index `m = K.toAddSubgroup.index` contains a two-sided ideal `I : TwoSidedIdeal R` of
     finite additive index with `I.toAddSubgroup.relIndex K.toAddSubgroup ≤ m ^ (2 * m + m ^ 2)`
     and `I.toAddSubgroup.index ≤ m ^ (1 + 2 * m + m ^ 2)`
     (`NonUnitalSubring.exists_twoSidedIdeal_le_and_relIndex_le`), sharpened to `≤ m ^ m` and
     `≤ m ^ (1 + m)` when `K` is already a left or right ideal.
   - *Irredundant extraction and finite-quotient reduction*: combining B. H. Neumann's theorem on
     irredundant coset covers (`AddSubgroup.IsIrredundantLeftCosetCover.finiteIndex`) with Lewin's
     core lemma shows that whenever `NonUnitalSubring.coveringNumber R ≠ ⊤` (respectively
     `leftIdealCoveringNumber R ≠ ⊤`, `rightIdealCoveringNumber R ≠ ⊤`,
     `TwoSidedIdeal.coveringNumber R ≠ ⊤`), there exists a two-sided ideal `I : TwoSidedIdeal R`
     with `I.toAddSubgroup.FiniteIndex` and `Finite (R ⧸ I)` such that `R ⧸ I` has the exact same
     covering number as `R`.
2. **Primary Decomposition and Coprime-Order Product Formula**:
   - *Prime-primary two-sided ideals and ring decomposition*: `TwoSidedIdeal.primaryComponent R p`,
     distinct-prime annihilation `x * y = 0`, prime-power cardinality
     `p ^ (Nat.card R).factorization p` on finite rings, and the canonical non-unital ring
     isomorphism `TwoSidedIdeal.primaryDecomposition R`.
   - *Coprime-order product decomposition and exact `min` / `⨅` formulas*: for associative
     non-unital rings of coprime orders, every non-unital subring, left ideal, right ideal, and
     two-sided ideal of `R₁ × R₂` splits as a product of its coordinate projections, turning all
     five covering numbers into exact minima across binary products and exact infima over
     `(Nat.card R).primeFactors`.
3. **Concrete Ring Covering Witnesses and Strict Separations**:
   - `ZeroMul (ZMod p × ZMod p)` realizing `p + 1` for all five invariants, and coprime product
     `ZeroMul (ZMod 2 × ZMod 2) × ZeroMul (ZMod 3 × ZMod 3)` of order `36` realizing `3`;
   - unital ring `ZMod 2 × ZMod 2` with `NonUnitalSubring.coveringNumber = 3` and all three ideal
     covering numbers equal to `⊤`;
   - chiral `Ring.LeftColumnRing (ZMod p)` and `(Ring.LeftColumnRing (ZMod p))ᵐᵒᵖ` strictly
     separating `leftIdealCoveringNumber` and `rightIdealCoveringNumber` (`p + 1` vs. `⊤`).

## Main declarations

- `NonUnitalSubring.IsLeftIdeal.exists_twoSidedIdeal_le_and_relIndex_le`,
  `NonUnitalSubring.IsRightIdeal.exists_twoSidedIdeal_le_and_relIndex_le`,
  `NonUnitalSubring.exists_twoSidedIdeal_le_and_relIndex_le`,
  `NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_coveringNumber_quotient_eq`,
  `NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_leftIdealCoveringNumber_quotient_eq`,
  `NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_rightIdealCoveringNumber_quotient_eq`,
  `TwoSidedIdeal.exists_finiteIndex_coveringNumber_quotient_eq`.
- `TwoSidedIdeal.primaryComponent`, `TwoSidedIdeal.mem_primaryComponent`,
  `TwoSidedIdeal.toAddSubgroup_primaryComponent`,
  `TwoSidedIdeal.mul_eq_zero_of_mem_primaryComponent`, `TwoSidedIdeal.natCard_primaryComponent`,
  `TwoSidedIdeal.primaryDecomposition`, `TwoSidedIdeal.primaryDecomposition_apply`,
  `TwoSidedIdeal.primaryDecomposition_def`.
- `TwoSidedIdeal.prod`, `TwoSidedIdeal.eq_prod_map_of_coprime`,
  `NonUnitalSubring.eq_prod_map_of_coprime`, `NonUnitalSubring.coveringNumber_prod_of_coprime`,
  `NonUnitalSubring.leftIdealCoveringNumber_prod_of_coprime`,
  `NonUnitalSubring.rightIdealCoveringNumber_prod_of_coprime`,
  `TwoSidedIdeal.coveringNumber_prod_of_coprime`,
  `NonUnitalSubring.addSubgroupCoveringNumber_eq_iInf_primaryComponent`,
  `NonUnitalSubring.coveringNumber_eq_iInf_primaryComponent`,
  `NonUnitalSubring.leftIdealCoveringNumber_eq_iInf_primaryComponent`,
  `NonUnitalSubring.rightIdealCoveringNumber_eq_iInf_primaryComponent`,
  `TwoSidedIdeal.coveringNumber_eq_iInf_primaryComponent`.
- `ZeroMul.coveringNumbers_eq`, `ZeroMul.coveringNumbers_zmod_prod_zmod`,
  `ZeroMul.coveringNumbers_coprime_prod_two_three`,
  `NonUnitalSubring.coveringNumber_zmod_two_prod_zmod_two`, `Ring.LeftColumnRing`,
  `Ring.LeftColumnRing.coveringNumbers_zmod`, `Ring.LeftColumnRing.coveringNumbers_zmod_op`.

## References

* Malcolm Hoong Wai Chen, *Rings as unions of proper ideals*, arXiv:2508.05455 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise

/-! ### 1. Neumann–Lewin Finite-Index Two-Sided Ideal Core Reduction -/

section IrredundantCore

private theorem isIrredundantLeftCosetCover_zero {R : Type*} [AddGroup R] {n : ℕ}
    (H : Fin n → AddSubgroup R) (hcov : (⋃ i, (H i : Set R)) = Set.univ)
    (hirr : ∀ s : Finset (Fin n), (⋃ i ∈ s, (H i : Set R)) = Set.univ → s = Finset.univ) :
    AddSubgroup.IsIrredundantLeftCosetCover Finset.univ H (fun _ ↦ 0) := by
  rw [AddSubgroup.isIrredundantLeftCosetCover_iff]
  refine ⟨by simpa [zero_vadd] using hcov, fun j _ hsub ↦ ?_⟩
  let s : Finset (Fin n) := Finset.univ.erase j
  have hs : (⋃ i ∈ s, (H i : Set R)) = Set.univ := by
    have heq : (⋃ i ∈ s, (H i : Set R)) =
        ⋃ (i ∈ (Finset.univ : Finset (Fin n))) (_ : i ≠ j), (0 : R) +ᵥ (H i : Set R) := by
      ext x; simp [s, zero_vadd, and_comm]
    rw [heq]; exact hsub
  have hmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  have hne : s ≠ Finset.univ := fun heq ↦ by
    have hmem' : j ∈ s := heq ▸ hmem
    exact Finset.notMem_erase j Finset.univ hmem'
  exact hne (hirr s hs)

end IrredundantCore

/-- Underlying additive subgroup of a two-sided ideal `I`, coinciding definitionally with
`AddSubgroup.ofClass I`. -/
abbrev TwoSidedIdeal.toAddSubgroup {R : Type*} [NonUnitalNonAssocRing R]
    (I : TwoSidedIdeal R) : AddSubgroup R :=
  AddSubgroup.ofClass I

/-- Membership in `TwoSidedIdeal.toAddSubgroup`. -/
theorem TwoSidedIdeal.mem_toAddSubgroup {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} {x : R} : x ∈ I.toAddSubgroup ↔ x ∈ I :=
  Iff.rfl

namespace NonUnitalSubring

section LewinCore
variable {R : Type*} [NonUnitalRing R]

private theorem core_index_bounds_of_ker {K : NonUnitalSubring R} [K.toAddSubgroup.FiniteIndex]
    {I : TwoSidedIdeal R} (hIK : I.toNonUnitalSubring ≤ K) {C : Type*} [AddGroup C] [Finite C]
    (Φ : K.toAddSubgroup →+ C) (hker : I.toAddSubgroup.addSubgroupOf K.toAddSubgroup = Φ.ker) :
    I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      I.toAddSubgroup.relIndex K.toAddSubgroup ≤ Nat.card C ∧
      I.toAddSubgroup.index ≤ Nat.card C * K.toAddSubgroup.index := by
  have hIK_add : I.toAddSubgroup ≤ K.toAddSubgroup := fun _ hx ↦
    hIK (TwoSidedIdeal.mem_toNonUnitalSubring.mpr hx)
  have hinj := QuotientAddGroup.kerLift_injective Φ
  have _ : Finite (K.toAddSubgroup ⧸ Φ.ker) := Finite.of_injective _ hinj
  have hker_fi : Φ.ker.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have hrel_ne : I.toAddSubgroup.relIndex K.toAddSubgroup ≠ 0 := by
    change (I.toAddSubgroup.addSubgroupOf K.toAddSubgroup).index ≠ 0
    rw [hker]; exact hker_fi.index_ne_zero
  have hrel_le : I.toAddSubgroup.relIndex K.toAddSubgroup ≤ Nat.card C := by
    change (I.toAddSubgroup.addSubgroupOf K.toAddSubgroup).index ≤ Nat.card C
    rw [hker, AddSubgroup.index_eq_card]
    exact Nat.card_le_card_of_injective _ hinj
  have hmul := AddSubgroup.relIndex_mul_index hIK_add
  have hfi : I.toAddSubgroup.FiniteIndex :=
    ⟨by rw [← hmul]; exact mul_ne_zero hrel_ne AddSubgroup.index_ne_zero⟩
  exact ⟨hfi, @AddSubgroup.finite_quotient_of_finiteIndex R _ I.toAddSubgroup hfi, hrel_le,
    hmul ▸ Nat.mul_le_mul_right K.toAddSubgroup.index hrel_le⟩

private noncomputable def cosetRep (K : NonUnitalSubring R) : (R ⧸ K.toAddSubgroup) → R :=
  Function.surjInv (QuotientAddGroup.mk'_surjective K.toAddSubgroup)

private theorem sub_cosetRep_mem (K : NonUnitalSubring R) (x : R) :
    x - cosetRep K (QuotientAddGroup.mk' K.toAddSubgroup x) ∈ K := by
  have h0 : QuotientAddGroup.mk' K.toAddSubgroup
      (x - cosetRep K (QuotientAddGroup.mk' K.toAddSubgroup x)) = 0 := by
    rw [map_sub, cosetRep,
      Function.surjInv_eq (QuotientAddGroup.mk'_surjective K.toAddSubgroup), sub_self]
  exact (QuotientAddGroup.eq_zero_iff _).mp h0

/-- Refined one-sided Lewin core bound for finite-index left ideals: if `K : NonUnitalSubring R` is
a left ideal of finite additive index `m = K.toAddSubgroup.index`, then there exists a two-sided
ideal `I : TwoSidedIdeal R` contained in `K` of finite additive index satisfying
`I.toAddSubgroup.relIndex K.toAddSubgroup ≤ m ^ m` and
`I.toAddSubgroup.index ≤ m ^ (1 + m)`. -/
theorem IsLeftIdeal.exists_twoSidedIdeal_le_and_relIndex_le {K : NonUnitalSubring R}
    (hK : K.IsLeftIdeal) [K.toAddSubgroup.FiniteIndex] :
    ∃ I : TwoSidedIdeal R,
      I.toNonUnitalSubring ≤ K ∧ I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      I.toAddSubgroup.relIndex K.toAddSubgroup ≤
        K.toAddSubgroup.index ^ K.toAddSubgroup.index ∧
      I.toAddSubgroup.index ≤
        K.toAddSubgroup.index ^ (1 + K.toAddSubgroup.index) := by
  have _ : Finite (R ⧸ K.toAddSubgroup) := AddSubgroup.finite_quotient_of_finiteIndex
  let π := QuotientAddGroup.mk' K.toAddSubgroup
  let Φ : K.toAddSubgroup →+ (R ⧸ K.toAddSubgroup → R ⧸ K.toAddSubgroup) :=
    { toFun := fun k j ↦ π ((k : R) * cosetRep K j)
      map_zero' := by ext j; simp
      map_add' := fun k₁ k₂ ↦ by ext j; simp [add_mul] }
  let I : TwoSidedIdeal R :=
    TwoSidedIdeal.mk' {k : R | k ∈ K ∧ ∀ x : R, k * x ∈ K}
      ⟨K.zero_mem, fun _ ↦ by simp [K.zero_mem]⟩
      (fun hk₁ hk₂ ↦ ⟨K.add_mem hk₁.1 hk₂.1, fun x ↦ by
        rw [add_mul]; exact K.add_mem (hk₁.2 x) (hk₂.2 x)⟩)
      (fun hk ↦ ⟨K.neg_mem hk.1, fun x ↦ by rw [neg_mul]; exact K.neg_mem (hk.2 x)⟩)
      (fun {r k} hk ↦ ⟨hK hk.1, fun x ↦ by rw [mul_assoc]; exact hK (hk.2 x)⟩)
      (fun {k r} hk ↦ ⟨hk.2 r, fun x ↦ by rw [mul_assoc]; exact hk.2 (r * x)⟩)
  have hIK : I.toNonUnitalSubring ≤ K := fun k hk ↦
    ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ k).mp (TwoSidedIdeal.mem_toNonUnitalSubring.mp hk)).1
  have hker : I.toAddSubgroup.addSubgroupOf K.toAddSubgroup = Φ.ker := by
    ext ⟨k, hk⟩
    simp only [I, AddSubgroup.mem_addSubgroupOf, TwoSidedIdeal.mem_toAddSubgroup,
      TwoSidedIdeal.mem_mk', AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply]
    refine ⟨fun ⟨_, hall⟩ j ↦ (QuotientAddGroup.eq_zero_iff (k * cosetRep K j)).mpr (hall _),
      fun hrep ↦ ⟨hk, fun x ↦ ?_⟩⟩
    rw [show k * x = k * cosetRep K (π x) + k * (x - cosetRep K (π x)) by
      rw [← mul_add, add_sub_cancel]]
    exact K.add_mem ((QuotientAddGroup.eq_zero_iff _).mp (hrep (π x)))
      (K.mul_mem hk (sub_cosetRep_mem K x))
  obtain ⟨hfi, hfin, hrel, hidx⟩ := core_index_bounds_of_ker hIK Φ hker
  have hcard : Nat.card (R ⧸ K.toAddSubgroup → R ⧸ K.toAddSubgroup) =
      K.toAddSubgroup.index ^ K.toAddSubgroup.index := by
    rw [Nat.card_fun, ← AddSubgroup.index_eq_card]
  rw [hcard] at hrel hidx
  exact ⟨I, hIK, hfi, hfin, hrel, by rwa [add_comm, pow_succ]⟩

/-- Refined one-sided Lewin core bound for finite-index right ideals: if `K : NonUnitalSubring R`
is a right ideal of finite additive index `m = K.toAddSubgroup.index`, then there exists a
two-sided ideal `I : TwoSidedIdeal R` contained in `K` of finite additive index satisfying
`I.toAddSubgroup.relIndex K.toAddSubgroup ≤ m ^ m` and
`I.toAddSubgroup.index ≤ m ^ (1 + m)`. -/
theorem IsRightIdeal.exists_twoSidedIdeal_le_and_relIndex_le {K : NonUnitalSubring R}
    (hK : K.IsRightIdeal) [K.toAddSubgroup.FiniteIndex] :
    ∃ I : TwoSidedIdeal R,
      I.toNonUnitalSubring ≤ K ∧ I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      I.toAddSubgroup.relIndex K.toAddSubgroup ≤
        K.toAddSubgroup.index ^ K.toAddSubgroup.index ∧
      I.toAddSubgroup.index ≤
        K.toAddSubgroup.index ^ (1 + K.toAddSubgroup.index) := by
  have _ : Finite (R ⧸ K.toAddSubgroup) := AddSubgroup.finite_quotient_of_finiteIndex
  let π := QuotientAddGroup.mk' K.toAddSubgroup
  let Φ : K.toAddSubgroup →+ (R ⧸ K.toAddSubgroup → R ⧸ K.toAddSubgroup) :=
    { toFun := fun k i ↦ π (cosetRep K i * (k : R))
      map_zero' := by ext i; simp
      map_add' := fun k₁ k₂ ↦ by ext i; simp [mul_add] }
  let I : TwoSidedIdeal R :=
    TwoSidedIdeal.mk' {k : R | k ∈ K ∧ ∀ x : R, x * k ∈ K}
      ⟨K.zero_mem, fun _ ↦ by simp [K.zero_mem]⟩
      (fun hk₁ hk₂ ↦ ⟨K.add_mem hk₁.1 hk₂.1, fun x ↦ by
        rw [mul_add]; exact K.add_mem (hk₁.2 x) (hk₂.2 x)⟩)
      (fun hk ↦ ⟨K.neg_mem hk.1, fun x ↦ by rw [mul_neg]; exact K.neg_mem (hk.2 x)⟩)
      (fun {r k} hk ↦ ⟨hk.2 r, fun x ↦ by rw [← mul_assoc]; exact hk.2 (x * r)⟩)
      (fun {k r} hk ↦ ⟨hK hk.1, fun x ↦ by rw [← mul_assoc]; exact hK (hk.2 x)⟩)
  have hIK : I.toNonUnitalSubring ≤ K := fun k hk ↦
    ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ k).mp (TwoSidedIdeal.mem_toNonUnitalSubring.mp hk)).1
  have hker : I.toAddSubgroup.addSubgroupOf K.toAddSubgroup = Φ.ker := by
    ext ⟨k, hk⟩
    simp only [I, AddSubgroup.mem_addSubgroupOf, TwoSidedIdeal.mem_toAddSubgroup,
      TwoSidedIdeal.mem_mk', AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply]
    refine ⟨fun ⟨_, hall⟩ i ↦ (QuotientAddGroup.eq_zero_iff (cosetRep K i * k)).mpr (hall _),
      fun hrep ↦ ⟨hk, fun x ↦ ?_⟩⟩
    rw [show x * k = cosetRep K (π x) * k + (x - cosetRep K (π x)) * k by
      rw [← add_mul, add_sub_cancel]]
    exact K.add_mem ((QuotientAddGroup.eq_zero_iff _).mp (hrep (π x)))
      (K.mul_mem (sub_cosetRep_mem K x) hk)
  obtain ⟨hfi, hfin, hrel, hidx⟩ := core_index_bounds_of_ker hIK Φ hker
  have hcard : Nat.card (R ⧸ K.toAddSubgroup → R ⧸ K.toAddSubgroup) =
      K.toAddSubgroup.index ^ K.toAddSubgroup.index := by
    rw [Nat.card_fun, ← AddSubgroup.index_eq_card]
  rw [hcard] at hrel hidx
  exact ⟨I, hIK, hfi, hfin, hrel, by rwa [add_comm, pow_succ]⟩

/-- **Lewin's finite-index two-sided ideal core lemma**: for any associative non-unital ring `R`
and any non-unital subring `K : NonUnitalSubring R` of finite additive index
`m = K.toAddSubgroup.index`, there exists a two-sided ideal `I : TwoSidedIdeal R` contained in `K`
such that `I.toAddSubgroup.FiniteIndex`, `Finite (R ⧸ I)`,
`I.toAddSubgroup.relIndex K.toAddSubgroup ≤ m ^ (2 * m + m ^ 2)`, and
`I.toAddSubgroup.index ≤ m ^ (1 + 2 * m + m ^ 2)`. -/
theorem exists_twoSidedIdeal_le_and_relIndex_le (K : NonUnitalSubring R)
    [K.toAddSubgroup.FiniteIndex] :
    ∃ I : TwoSidedIdeal R,
      I.toNonUnitalSubring ≤ K ∧ I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      I.toAddSubgroup.relIndex K.toAddSubgroup ≤
        K.toAddSubgroup.index ^ (2 * K.toAddSubgroup.index + K.toAddSubgroup.index ^ 2) ∧
      I.toAddSubgroup.index ≤
        K.toAddSubgroup.index ^ (1 + 2 * K.toAddSubgroup.index + K.toAddSubgroup.index ^ 2) := by
  let Q := R ⧸ K.toAddSubgroup
  have _ : Finite Q := AddSubgroup.finite_quotient_of_finiteIndex
  let π : R →+ Q := QuotientAddGroup.mk' K.toAddSubgroup
  let t : Q → R := cosetRep K
  let Φ : K.toAddSubgroup →+ (Q → Q) × (Q → Q) × (Q × Q → Q) :=
    { toFun := fun k ↦
        (fun i ↦ π (t i * (k : R)), fun j ↦ π ((k : R) * t j), fun p ↦ π (t p.1 * (k : R) * t p.2))
      map_zero' := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp
      map_add' := fun k₁ k₂ ↦ by
        refine Prod.ext (by ext i; simp [mul_add])
          (Prod.ext (by ext j; simp [add_mul]) (by ext p; simp [mul_add, add_mul])) }
  let I : TwoSidedIdeal R :=
    TwoSidedIdeal.mk'
      {k : R | k ∈ K ∧ (∀ x : R, x * k ∈ K) ∧ (∀ y : R, k * y ∈ K) ∧ ∀ x y : R, x * k * y ∈ K}
      ⟨K.zero_mem, fun _ ↦ by simp [K.zero_mem], fun _ ↦ by simp [K.zero_mem],
        fun _ _ ↦ by simp [K.zero_mem]⟩
      (fun hk₁ hk₂ ↦ ⟨K.add_mem hk₁.1 hk₂.1,
        fun x ↦ by rw [mul_add]; exact K.add_mem (hk₁.2.1 x) (hk₂.2.1 x),
        fun y ↦ by rw [add_mul]; exact K.add_mem (hk₁.2.2.1 y) (hk₂.2.2.1 y),
        fun x y ↦ by rw [mul_add, add_mul]; exact K.add_mem (hk₁.2.2.2 x y) (hk₂.2.2.2 x y)⟩)
      (fun hk ↦ ⟨K.neg_mem hk.1,
        fun x ↦ by rw [mul_neg]; exact K.neg_mem (hk.2.1 x),
        fun y ↦ by rw [neg_mul]; exact K.neg_mem (hk.2.2.1 y),
        fun x y ↦ by rw [mul_neg, neg_mul]; exact K.neg_mem (hk.2.2.2 x y)⟩)
      (fun {r k} hk ↦ ⟨hk.2.1 r, fun x ↦ by rw [← mul_assoc]; exact hk.2.1 (x * r),
        fun y ↦ hk.2.2.2 r y, fun x y ↦ by rw [← mul_assoc x r k]; exact hk.2.2.2 (x * r) y⟩)
      (fun {k r} hk ↦ ⟨hk.2.2.1 r, fun x ↦ by rw [← mul_assoc]; exact hk.2.2.2 x r,
        fun y ↦ by rw [mul_assoc]; exact hk.2.2.1 (r * y),
        fun x y ↦ by rw [← mul_assoc x k r, mul_assoc (x * k) r y]; exact hk.2.2.2 x (r * y)⟩)
  have hIK : I.toNonUnitalSubring ≤ K := fun k hk ↦
    ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ k).mp (TwoSidedIdeal.mem_toNonUnitalSubring.mp hk)).1
  have hker : I.toAddSubgroup.addSubgroupOf K.toAddSubgroup = Φ.ker := by
    ext ⟨k, hk⟩
    simp only [I, AddSubgroup.mem_addSubgroupOf, TwoSidedIdeal.mem_toAddSubgroup,
      TwoSidedIdeal.mem_mk', AddMonoidHom.mem_ker, Prod.ext_iff, funext_iff, Prod.fst_zero,
      Prod.snd_zero, Pi.zero_apply, Prod.forall]
    refine ⟨fun ⟨_, hl, hr, hlr⟩ ↦
      ⟨fun i ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hl (t i)),
        fun j ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hr (t j)),
        fun i j ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hlr (t i) (t j))⟩,
      fun ⟨hl, hr, hlr⟩ ↦ ?_⟩
    have hl' : ∀ i : Q, t i * k ∈ K := fun i ↦ (QuotientAddGroup.eq_zero_iff _).mp (hl i)
    have hr' : ∀ j : Q, k * t j ∈ K := fun j ↦ (QuotientAddGroup.eq_zero_iff _).mp (hr j)
    have hlr' : ∀ i j : Q, t i * k * t j ∈ K :=
      fun i j ↦ (QuotientAddGroup.eq_zero_iff _).mp (hlr i j)
    refine ⟨hk, fun x ↦ ?_, fun y ↦ ?_, fun x y ↦ ?_⟩
    · rw [show x * k = t (π x) * k + (x - t (π x)) * k by rw [← add_mul, add_sub_cancel]]
      exact K.add_mem (hl' (π x)) (K.mul_mem (sub_cosetRep_mem K x) hk)
    · rw [show k * y = k * t (π y) + k * (y - t (π y)) by rw [← mul_add, add_sub_cancel]]
      exact K.add_mem (hr' (π y)) (K.mul_mem hk (sub_cosetRep_mem K y))
    · set a := π x; set b := π y
      have hprod : x * k * y = (t a * k * t b + (t a * k) * (y - t b)) +
          ((x - t a) * (k * t b) + ((x - t a) * k) * (y - t b)) := by
        conv_lhs => rw [(add_sub_cancel (t a) x).symm, (add_sub_cancel (t b) y).symm]
        rw [add_mul, mul_add, add_mul, add_mul, mul_assoc (x - t a) k (t b)]; abel
      rw [hprod]
      exact K.add_mem (K.add_mem (hlr' a b) (K.mul_mem (hl' a) (sub_cosetRep_mem K y)))
        (K.add_mem (K.mul_mem (sub_cosetRep_mem K x) (hr' b))
          (K.mul_mem (K.mul_mem (sub_cosetRep_mem K x) hk) (sub_cosetRep_mem K y)))
  obtain ⟨hfi, hfin, hrel, hidx⟩ := core_index_bounds_of_ker hIK Φ hker
  set m := K.toAddSubgroup.index
  have hm_eq : Nat.card Q = m := by rw [← AddSubgroup.index_eq_card]
  have hcard : Nat.card ((Q → Q) × (Q → Q) × (Q × Q → Q)) = m ^ (2 * m + m ^ 2) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_prod, hm_eq,
      ← pow_add, ← pow_add]
    congr 1; ring
  rw [hcard] at hrel hidx
  refine ⟨I, hIK, hfi, hfin, hrel, hidx.trans_eq ?_⟩
  rw [← pow_succ]; congr 1; ring

end LewinCore

section FiniteQuotientReduction
variable {R : Type*} [NonUnitalRing R]

private theorem finiteIndex_iInf_toAddSubgroup_of_irredundant {n : ℕ}
    (S : Fin n → NonUnitalSubring R) (hcov : (⋃ i, (S i : Set R)) = Set.univ)
    (hirr : ∀ s : Finset (Fin n), (⋃ i ∈ s, (S i : Set R)) = Set.univ → s = Finset.univ) :
    (⨅ i, S i).toAddSubgroup.FiniteIndex := by
  have heq : (⨅ i, S i).toAddSubgroup = ⨅ i, (S i).toAddSubgroup := by ext x; simp
  rw [heq]
  exact AddSubgroup.finiteIndex_iInf fun i ↦
    (isIrredundantLeftCosetCover_zero (fun j ↦ (S j).toAddSubgroup) hcov hirr).finiteIndex
      (Finset.mem_univ i)

private theorem subcover_eq_univ_of_card_ge {n : ℕ} {s : Finset (Fin n)} (hge : n ≤ s.card) :
    s = Finset.univ :=
  Finset.eq_univ_of_card s (by simpa using le_antisymm (by simpa using s.card_le_univ) hge)

omit [NonUnitalRing R] in
private theorem iUnion_equivFin_symm {n : ℕ} (A : Fin n → Set R) {s : Finset (Fin n)}
    (hs : (⋃ i ∈ s, A i) = Set.univ) :
    (⋃ j : Fin s.card, A (s.equivFin.symm j).val) = Set.univ := by
  ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, his, hri⟩ := Set.mem_iUnion₂.mp (hs.symm ▸ Set.mem_univ r)
  exact ⟨s.equivFin ⟨i, his⟩, by simpa using hri⟩

/-- **Neumann–Lewin finite-quotient reduction for `NonUnitalSubring.coveringNumber`**. -/
theorem exists_finiteIndex_twoSidedIdeal_coveringNumber_quotient_eq (h : coveringNumber R ≠ ⊤) :
    ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      coveringNumber (R ⧸ I) = coveringNumber R := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  have hn' : coveringNumber R = n := hn.symm
  obtain ⟨S, hproper, hcov⟩ := exists_cover_of_coveringNumber_eq_nat hn'
  have hirr : ∀ s : Finset (Fin n), (⋃ i ∈ s, (S i : Set R)) = Set.univ → s = Finset.univ := by
    intro s hs
    have hle : coveringNumber R ≤ s.card :=
      coveringNumber_le_of_cover (fun j ↦ S (s.equivFin.symm j).val) (fun _ ↦ hproper _)
        (iUnion_equivFin_symm (fun i ↦ (S i : Set R)) hs)
    rw [hn', Nat.cast_le] at hle
    exact subcover_eq_univ_of_card_ge hle
  let _ : (⨅ i, S i).toAddSubgroup.FiniteIndex :=
    finiteIndex_iInf_toAddSubgroup_of_irredundant S hcov hirr
  obtain ⟨I, hIK, hfi, hfin, -, -⟩ := exists_twoSidedIdeal_le_and_relIndex_le (⨅ i, S i)
  exact ⟨I, hfi, hfin,
    coveringNumber_quotient_eq_of_cover I hn' S hproper hcov fun i ↦ hIK.trans (iInf_le S i)⟩

/-- **Neumann–Lewin finite-quotient reduction for `NonUnitalSubring.leftIdealCoveringNumber`**. -/
theorem exists_finiteIndex_twoSidedIdeal_leftIdealCoveringNumber_quotient_eq
    (h : leftIdealCoveringNumber R ≠ ⊤) :
    ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      leftIdealCoveringNumber (R ⧸ I) = leftIdealCoveringNumber R := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  have hn' : leftIdealCoveringNumber R = n := hn.symm
  obtain ⟨L, hproper, hcov⟩ := exists_cover_of_leftIdealCoveringNumber_eq_nat hn'
  have hirr : ∀ s : Finset (Fin n), (⋃ i ∈ s, (L i : Set R)) = Set.univ → s = Finset.univ := by
    intro s hs
    have hle : leftIdealCoveringNumber R ≤ s.card :=
      leftIdealCoveringNumber_le_of_cover (fun j ↦ L (s.equivFin.symm j).val) (fun _ ↦ hproper _)
        (iUnion_equivFin_symm (fun i ↦ (L i : Set R)) hs)
    rw [hn', Nat.cast_le] at hle
    exact subcover_eq_univ_of_card_ge hle
  let _ : (⨅ i, L i).toAddSubgroup.FiniteIndex :=
    finiteIndex_iInf_toAddSubgroup_of_irredundant L hcov hirr
  obtain ⟨I, hIK, hfi, hfin, -, -⟩ := exists_twoSidedIdeal_le_and_relIndex_le (⨅ i, L i)
  exact ⟨I, hfi, hfin,
    leftIdealCoveringNumber_quotient_eq_of_cover I hn' L hproper hcov
      fun i ↦ hIK.trans (iInf_le L i)⟩

/-- **Neumann–Lewin finite-quotient reduction for `NonUnitalSubring.rightIdealCoveringNumber`**. -/
theorem exists_finiteIndex_twoSidedIdeal_rightIdealCoveringNumber_quotient_eq
    (h : rightIdealCoveringNumber R ≠ ⊤) :
    ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      rightIdealCoveringNumber (R ⧸ I) = rightIdealCoveringNumber R := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  have hn' : rightIdealCoveringNumber R = n := hn.symm
  obtain ⟨M, hproper, hcov⟩ := exists_cover_of_rightIdealCoveringNumber_eq_nat hn'
  have hirr : ∀ s : Finset (Fin n), (⋃ i ∈ s, (M i : Set R)) = Set.univ → s = Finset.univ := by
    intro s hs
    have hle : rightIdealCoveringNumber R ≤ s.card :=
      rightIdealCoveringNumber_le_of_cover (fun j ↦ M (s.equivFin.symm j).val) (fun _ ↦ hproper _)
        (iUnion_equivFin_symm (fun i ↦ (M i : Set R)) hs)
    rw [hn', Nat.cast_le] at hle
    exact subcover_eq_univ_of_card_ge hle
  let _ : (⨅ i, M i).toAddSubgroup.FiniteIndex :=
    finiteIndex_iInf_toAddSubgroup_of_irredundant M hcov hirr
  obtain ⟨I, hIK, hfi, hfin, -, -⟩ := exists_twoSidedIdeal_le_and_relIndex_le (⨅ i, M i)
  exact ⟨I, hfi, hfin,
    rightIdealCoveringNumber_quotient_eq_of_cover I hn' M hproper hcov
      fun i ↦ hIK.trans (iInf_le M i)⟩

end FiniteQuotientReduction

end NonUnitalSubring

/-! ### 2. Primary Decomposition and Coprime-Order Product Formula -/

namespace TwoSidedIdeal

/-- **Neumann–Lewin finite-quotient reduction for `TwoSidedIdeal.coveringNumber`**. -/
theorem exists_finiteIndex_coveringNumber_quotient_eq {R : Type*} [NonUnitalRing R]
    (h : coveringNumber R ≠ ⊤) :
    ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
      coveringNumber (R ⧸ I) = coveringNumber R := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  have hn' : coveringNumber R = n := hn.symm
  obtain ⟨J, hproper, hcov⟩ := exists_cover_of_coveringNumber_eq_nat hn'
  have hirr : ∀ s : Finset (Fin n), (⋃ i ∈ s, (J i : Set R)) = Set.univ → s = Finset.univ := by
    intro s hs
    have hle : coveringNumber R ≤ s.card :=
      coveringNumber_le_of_cover (fun j ↦ J (s.equivFin.symm j).val) (fun _ ↦ hproper _)
        (NonUnitalSubring.iUnion_equivFin_symm (fun i ↦ (J i : Set R)) hs)
    rw [hn', Nat.cast_le] at hle
    exact NonUnitalSubring.subcover_eq_univ_of_card_ge hle
  let I : TwoSidedIdeal R := ⨅ i, J i
  have hI_add : I.toAddSubgroup = ⨅ i, (J i).toAddSubgroup := by
    ext x; simp [I, mem_toAddSubgroup, mem_iInf]
  have hfi : I.toAddSubgroup.FiniteIndex := by
    rw [hI_add]
    exact AddSubgroup.finiteIndex_iInf fun i ↦
      (isIrredundantLeftCosetCover_zero (fun k ↦ (J k).toAddSubgroup) hcov hirr).finiteIndex
        (Finset.mem_univ i)
  exact ⟨I, hfi, @AddSubgroup.finite_quotient_of_finiteIndex R _ I.toAddSubgroup hfi,
    coveringNumber_quotient_eq_of_cover I hn' J hproper hcov fun i ↦ iInf_le J i⟩

section PrimaryComponent

/-- The `p`-primary torsion subgroup `{x : R | ∃ k : ℕ, p ^ k • x = 0}` of an associative
non-unital ring `R`, bundled as a two-sided ideal of `R`. -/
def primaryComponent (R : Type*) [NonUnitalRing R] (p : ℕ) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (AddCommGroup.primaryComponent R p : Set R)
    (AddCommGroup.primaryComponent R p).zero_mem
    (fun hx hy ↦ (AddCommGroup.primaryComponent R p).add_mem hx hy)
    (fun hx ↦ (AddCommGroup.primaryComponent R p).neg_mem hx)
    (fun {r x} hx ↦ by
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
      refine AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩
      have hmul : p ^ k • (r * x) = r * (p ^ k • x) :=
        (map_nsmul (AddMonoidHom.mulLeft r) (p ^ k) x).symm
      rw [hmul, hk, mul_zero])
    (fun {x r} hx ↦ by
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
      refine AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩
      have hmul : p ^ k • (x * r) = (p ^ k • x) * r :=
        (map_nsmul (AddMonoidHom.mulRight r) (p ^ k) x).symm
      rw [hmul, hk, zero_mul])

/-- Carrier characterization of `TwoSidedIdeal.primaryComponent`. -/
theorem primaryComponent_def (R : Type*) [NonUnitalRing R] (p : ℕ) :
    (primaryComponent R p : Set R) = (AddCommGroup.primaryComponent R p : Set R) :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership in `TwoSidedIdeal.primaryComponent R p`: `x` is annihilated by some power `p ^ k`. -/
theorem mem_primaryComponent {R : Type*} [NonUnitalRing R] {p : ℕ} {x : R} :
    x ∈ primaryComponent R p ↔ ∃ k : ℕ, p ^ k • x = 0 := by
  rw [← SetLike.mem_coe, primaryComponent_def, SetLike.mem_coe, AddCommGroup.mem_primaryComponent]

/-- The underlying additive subgroup of `TwoSidedIdeal.primaryComponent R p` is
`AddCommGroup.primaryComponent R p`. -/
@[simp]
theorem toAddSubgroup_primaryComponent (R : Type*) [NonUnitalRing R] (p : ℕ) :
    (primaryComponent R p).toAddSubgroup = AddCommGroup.primaryComponent R p := by
  ext x; rw [mem_toAddSubgroup, mem_primaryComponent, AddCommGroup.mem_primaryComponent]

/-- Elements of primary components for distinct primes annihilate each other multiplicatively:
if `p ≠ q` are primes, `x ∈ primaryComponent R p`, and `y ∈ primaryComponent R q`, then
`x * y = 0`. -/
theorem mul_eq_zero_of_mem_primaryComponent {R : Type*} [NonUnitalRing R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x y : R}
    (hx : x ∈ primaryComponent R p) (hy : y ∈ primaryComponent R q) : x * y = 0 := by
  obtain ⟨k, hk⟩ := mem_primaryComponent.mp hx
  obtain ⟨l, hl⟩ := mem_primaryComponent.mp hy
  set a := p ^ k
  set b := q ^ l
  have hcop : a.Coprime b := ((Nat.coprime_primes hp hq).mpr hpq).pow k l
  have hbez : (1 : ℤ) = (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b := by
    have hgcd := Nat.gcd_eq_gcd_ab a b
    rwa [hcop.gcd_eq_one, Nat.cast_one] at hgcd
  have hax : (a : ℤ) • (x * y) = 0 := by
    rw [natCast_zsmul]
    have hmul : a • (x * y) = (a • x) * y := (map_nsmul (AddMonoidHom.mulRight y) a x).symm
    rw [hmul, hk, zero_mul]
  have hby : (b : ℤ) • (x * y) = 0 := by
    rw [natCast_zsmul]
    have hmul : b • (x * y) = x * (b • y) := (map_nsmul (AddMonoidHom.mulLeft x) b y).symm
    rw [hmul, hl, mul_zero]
  calc x * y
      = (1 : ℤ) • (x * y) := (one_zsmul (x * y)).symm
    _ = ((a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b) • (x * y) := by rw [← hbez]
    _ = a.gcdA b • ((a : ℤ) • (x * y)) + a.gcdB b • ((b : ℤ) • (x * y)) := by
        rw [add_zsmul, mul_comm (a : ℤ), mul_comm (b : ℤ), mul_zsmul, mul_zsmul]
    _ = 0 := by rw [hax, hby, zsmul_zero, zsmul_zero, add_zero]

/-- On any finite associative non-unital ring `R`, `TwoSidedIdeal.primaryComponent R p` has
cardinality `p ^ (Nat.card R).factorization p`. -/
theorem natCard_primaryComponent (R : Type*) [NonUnitalRing R] [Finite R] {p : ℕ} (hp : p.Prime) :
    Nat.card (primaryComponent R p) = p ^ (Nat.card R).factorization p := by
  let e : primaryComponent R p ≃ AddCommGroup.primaryComponent R p :=
    Equiv.subtypeEquivRight fun _ ↦ mem_primaryComponent
  rw [Nat.card_congr e, TauCeti.AddCommGroup.natCard_primaryComponent R hp]

/-- **Primary decomposition of a finite associative non-unital ring**: every finite associative
non-unital ring `R` is canonically ring-isomorphic to the direct product of its prime-primary
two-sided ideals `TwoSidedIdeal.primaryComponent R p.1` over `p : (Nat.card R).primeFactors`, via
coordinatewise summation. -/
noncomputable def primaryDecomposition (R : Type*) [NonUnitalRing R] [Finite R] :
    (∀ p : (Nat.card R).primeFactors, primaryComponent R p.val) ≃+* R := by
  let compAddEquiv : ∀ p : (Nat.card R).primeFactors,
      primaryComponent R p.val ≃+ AddCommGroup.primaryComponent R p.val :=
    fun p ↦
      { toFun := fun x ↦ ⟨x.val, mem_primaryComponent.mp x.property⟩
        invFun := fun x ↦ ⟨x.val, mem_primaryComponent.mpr x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  let addEq : (∀ p : (Nat.card R).primeFactors, primaryComponent R p.val) ≃+ R :=
    (AddEquiv.piCongrRight compAddEquiv).trans (TauCeti.AddCommGroup.primaryDecomposition R)
  exact
    { addEq with
      map_mul' := fun x y ↦ by
        change addEq (x * y) = addEq x * addEq y
        simp only [addEq, AddEquiv.trans_apply, TauCeti.AddCommGroup.primaryDecomposition_apply,
          AddEquiv.piCongrRight_apply, compAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
          Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p]
        · rfl
        · intro q _ hqp
          exact mul_eq_zero_of_mem_primaryComponent
            (Nat.prime_of_mem_primeFactors p.property) (Nat.prime_of_mem_primeFactors q.property)
            (fun h ↦ hqp (Subtype.ext h.symm)) (x p).property (y q).property
        · intro hp_mem; exact (hp_mem (Finset.mem_univ p)).elim }

/-- `TwoSidedIdeal.primaryDecomposition R` maps a tuple to the sum of its components in `R`. -/
@[simp, grind =]
theorem primaryDecomposition_apply (R : Type*) [NonUnitalRing R] [Finite R]
    (x : ∀ p : (Nat.card R).primeFactors, primaryComponent R p.val) :
    primaryDecomposition R x = ∑ p, (x p : R) := by
  change ((AddEquiv.piCongrRight _).trans (TauCeti.AddCommGroup.primaryDecomposition R)) x = _
  simp [TauCeti.AddCommGroup.primaryDecomposition_apply]

/-- Definitional formula for `TwoSidedIdeal.primaryDecomposition`. -/
theorem primaryDecomposition_def (R : Type*) [NonUnitalRing R] [Finite R]
    (x : ∀ p : (Nat.card R).primeFactors, primaryComponent R p.val) :
    primaryDecomposition R x = ∑ p, (x p : R) :=
  primaryDecomposition_apply R x

end PrimaryComponent

section Prod
variable {R₁ R₂ : Type*} [NonUnitalRing R₁] [NonUnitalRing R₂]

/-- Cartesian product `I₁.prod I₂` of two-sided ideals `I₁ : TwoSidedIdeal R₁` and
`I₂ : TwoSidedIdeal R₂` as a two-sided ideal of `R₁ × R₂`. -/
def prod (I₁ : TwoSidedIdeal R₁) (I₂ : TwoSidedIdeal R₂) : TwoSidedIdeal (R₁ × R₂) :=
  TwoSidedIdeal.mk' ((I₁ : Set R₁) ×ˢ (I₂ : Set R₂))
    ⟨I₁.zero_mem, I₂.zero_mem⟩
    (fun hx hy ↦ ⟨I₁.add_mem hx.1 hy.1, I₂.add_mem hx.2 hy.2⟩)
    (fun hx ↦ ⟨I₁.neg_mem hx.1, I₂.neg_mem hx.2⟩)
    (fun {r x} hx ↦ ⟨I₁.mul_mem_left r.1 x.1 hx.1, I₂.mul_mem_left r.2 x.2 hx.2⟩)
    (fun {x r} hx ↦ ⟨I₁.mul_mem_right x.1 r.1 hx.1, I₂.mul_mem_right x.2 r.2 hx.2⟩)

/-- Carrier characterization of `TwoSidedIdeal.prod`. -/
theorem prod_def (I₁ : TwoSidedIdeal R₁) (I₂ : TwoSidedIdeal R₂) :
    (I₁.prod I₂ : Set (R₁ × R₂)) = (I₁ : Set R₁) ×ˢ (I₂ : Set R₂) :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Underlying set of `I₁.prod I₂`. -/
@[simp]
theorem coe_prod (I₁ : TwoSidedIdeal R₁) (I₂ : TwoSidedIdeal R₂) :
    (I₁.prod I₂ : Set (R₁ × R₂)) = (I₁ : Set R₁) ×ˢ (I₂ : Set R₂) :=
  prod_def I₁ I₂

/-- Coordinatewise membership in `I₁.prod I₂`. -/
@[simp, grind =]
theorem mem_prod {I₁ : TwoSidedIdeal R₁} {I₂ : TwoSidedIdeal R₂} {x : R₁ × R₂} :
    x ∈ I₁.prod I₂ ↔ x.1 ∈ I₁ ∧ x.2 ∈ I₂ := by
  rw [← SetLike.mem_coe, coe_prod, Set.mem_prod, SetLike.mem_coe, SetLike.mem_coe]

/-- Compatibility of `TwoSidedIdeal.prod` with `toNonUnitalSubring`. -/
@[simp]
theorem toNonUnitalSubring_prod (I₁ : TwoSidedIdeal R₁) (I₂ : TwoSidedIdeal R₂) :
    (I₁.prod I₂).toNonUnitalSubring = I₁.toNonUnitalSubring.prod I₂.toNonUnitalSubring := by
  ext x; simp [NonUnitalSubring.mem_prod]

/-- Compatibility of `TwoSidedIdeal.prod` with `toAddSubgroup`. -/
@[simp]
theorem toAddSubgroup_prod (I₁ : TwoSidedIdeal R₁) (I₂ : TwoSidedIdeal R₂) :
    (I₁.prod I₂).toAddSubgroup = I₁.toAddSubgroup.prod I₂.toAddSubgroup := by
  ext x; simp [mem_toAddSubgroup, AddSubgroup.mem_prod]

/-- `I₁.prod I₂ = ⊤` if and only if both `I₁ = ⊤` and `I₂ = ⊤`. -/
@[simp]
theorem prod_eq_top_iff {I₁ : TwoSidedIdeal R₁} {I₂ : TwoSidedIdeal R₂} :
    I₁.prod I₂ = ⊤ ↔ I₁ = ⊤ ∧ I₂ = ⊤ := by
  refine ⟨fun h ↦ ⟨eq_top_iff.mpr fun x₁ _ ↦ ?_, eq_top_iff.mpr fun x₂ _ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ eq_top_iff.mpr fun x _ ↦ mem_prod.mpr ⟨h₁ ▸ mem_top R₁, h₂ ▸ mem_top R₂⟩⟩
  · exact (mem_prod.mp (show (x₁, (0 : R₂)) ∈ I₁.prod I₂ by rw [h]; trivial)).1
  · exact (mem_prod.mp (show ((0 : R₁), x₂) ∈ I₁.prod I₂ by rw [h]; trivial)).2

/-- If `(Nat.card R₁).Coprime (Nat.card R₂)`, every two-sided ideal `I` of `R₁ × R₂` equals the
Cartesian product of its coordinate projections. -/
theorem eq_prod_map_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂))
    (I : TwoSidedIdeal (R₁ × R₂)) :
    I = (I.map (NonUnitalRingHom.fst R₁ R₂)).prod (I.map (NonUnitalRingHom.snd R₁ R₂)) := by
  have hfst_surj : Function.Surjective (NonUnitalRingHom.fst R₁ R₂) := fun x₁ ↦ ⟨(x₁, 0), rfl⟩
  have hsnd_surj : Function.Surjective (NonUnitalRingHom.snd R₁ R₂) := fun x₂ ↦ ⟨(0, x₂), rfl⟩
  have hadd := AddSubgroup.eq_prod_map_of_coprime hcop I.toAddSubgroup
  ext x
  simpa only [mem_toAddSubgroup, AddSubgroup.mem_prod, AddSubgroup.mem_map, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd, mem_prod, mem_map_iff_of_surjective hfst_surj,
    mem_map_iff_of_surjective hsnd_surj, NonUnitalRingHom.coe_fst, NonUnitalRingHom.coe_snd]
    using SetLike.ext_iff.mp hadd x

/-- Every subsingleton associative non-unital ring has two-sided ideal covering number `⊤`. -/
@[simp]
theorem coveringNumber_eq_top_of_subsingleton (Q : Type*) [NonUnitalRing Q] [Subsingleton Q] :
    coveringNumber Q = ⊤ :=
  top_unique <| (AddSubgroup.coveringNumber_eq_top_of_subsingleton (G := Q)) ▸
    (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber Q).trans
      ((NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber Q).trans
        (NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber Q))

/-- Local Cartesian rectangle splitting helper for covering sets in a product. -/
private theorem exists_fin_cover_of_prod_cover {α₁ α₂ : Type*} {n : ℕ}
    (S₁ : Fin n → Set α₁) (S₂ : Fin n → Set α₂)
    (hne : ∀ i, S₁ i ≠ Set.univ ∨ S₂ i ≠ Set.univ)
    (hcov : (⋃ i, S₁ i ×ˢ S₂ i) = Set.univ) :
    (∃ (m : ℕ) (f : Fin m → Fin n),
      m ≤ n ∧ (∀ j, S₁ (f j) ≠ Set.univ) ∧ (⋃ j, S₁ (f j)) = Set.univ) ∨
    (∃ (m : ℕ) (g : Fin m → Fin n),
      m ≤ n ∧ (∀ j, S₂ (g j) ≠ Set.univ) ∧ (⋃ j, S₂ (g j)) = Set.univ) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ S₁ i ≠ Set.univ
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ S₂ i ≠ Set.univ
  have hAB : (⋃ i ∈ A, S₁ i) = Set.univ ∨ (⋃ j ∈ B, S₂ j) = Set.univ := by
    by_contra! hnot
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_compl.mpr hnot.1
    obtain ⟨x₂, hx₂⟩ := Set.nonempty_compl.mpr hnot.2
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (x₁, x₂))
    rcases hne k with hk₁ | hk₂
    · exact hx₁ (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₁⟩, hk.1⟩)
    · exact hx₂ (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₂⟩, hk.2⟩)
  rcases hAB with hA | hB
  · left
    let e := A.equivFin
    refine ⟨A.card, fun j ↦ (e.symm j).val, by simpa using A.card_le_univ,
      fun j ↦ (Finset.mem_filter.mp (e.symm j).property).2, ?_⟩
    ext x₁; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hiA, hxi⟩ := Set.mem_iUnion₂.mp (hA.symm ▸ Set.mem_univ x₁)
    exact ⟨e ⟨i, hiA⟩, by simpa using hxi⟩
  · right
    let e := B.equivFin
    refine ⟨B.card, fun j ↦ (e.symm j).val, by simpa using B.card_le_univ,
      fun j ↦ (Finset.mem_filter.mp (e.symm j).property).2, ?_⟩
    ext x₂; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hjB, hxj⟩ := Set.mem_iUnion₂.mp (hB.symm ▸ Set.mem_univ x₂)
    exact ⟨e ⟨j, hjB⟩, by simpa using hxj⟩

/-- **Exact minimum formula for `TwoSidedIdeal.coveringNumber` on coprime-order products**. -/
theorem coveringNumber_prod_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂)) :
    coveringNumber (R₁ × R₂) = min (coveringNumber R₁) (coveringNumber R₂) := by
  refine le_antisymm
    (le_min
      (coveringNumber_le_of_surjective (NonUnitalRingHom.fst R₁ R₂) fun x ↦ ⟨(x, 0), rfl⟩)
      (coveringNumber_le_of_surjective (NonUnitalRingHom.snd R₁ R₂) fun y ↦ ⟨(0, y), rfl⟩)) ?_
  rw [le_coveringNumber_iff]
  intro n I hproper hcov
  let I₁ : Fin n → TwoSidedIdeal R₁ := fun i ↦ (I i).map (NonUnitalRingHom.fst R₁ R₂)
  let I₂ : Fin n → TwoSidedIdeal R₂ := fun i ↦ (I i).map (NonUnitalRingHom.snd R₁ R₂)
  have hsplit : ∀ i, I i = (I₁ i).prod (I₂ i) := fun i ↦ eq_prod_map_of_coprime hcop (I i)
  have hne : ∀ i, (I₁ i : Set R₁) ≠ Set.univ ∨ (I₂ i : Set R₂) ≠ Set.univ := by
    intro i; by_contra! hboth
    have htop₁ : I₁ i = ⊤ := eq_top_iff.mpr fun x _ ↦ SetLike.mem_coe.mp (hboth.1 ▸ Set.mem_univ x)
    have htop₂ : I₂ i = ⊤ := eq_top_iff.mpr fun y _ ↦ SetLike.mem_coe.mp (hboth.2 ▸ Set.mem_univ y)
    exact hproper i (by rw [hsplit i, prod_eq_top_iff]; exact ⟨htop₁, htop₂⟩)
  have hcov_prod : (⋃ i, (I₁ i : Set R₁) ×ˢ (I₂ i : Set R₂)) = Set.univ := by
    simpa only [← coe_prod, ← hsplit] using hcov
  rcases exists_fin_cover_of_prod_cover (fun i ↦ (I₁ i : Set R₁)) (fun i ↦ (I₂ i : Set R₂))
      hne hcov_prod with ⟨m, f, hmn, hprop₁, hcov₁⟩ | ⟨m, g, hmn, hprop₂, hcov₂⟩
  · refine (min_le_left _ _).trans ((coveringNumber_le_of_cover (fun j ↦ I₁ (f j))
      (fun j htop ↦ hprop₁ j (by rw [htop]; ext; simp)) hcov₁).trans (Nat.cast_le.mpr hmn))
  · refine (min_le_right _ _).trans ((coveringNumber_le_of_cover (fun j ↦ I₂ (g j))
      (fun j htop ↦ hprop₂ j (by rw [htop]; ext; simp)) hcov₂).trans (Nat.cast_le.mpr hmn))

end Prod

end TwoSidedIdeal

namespace NonUnitalSubring

section CoprimeProd
variable {R₁ R₂ : Type*} [NonUnitalRing R₁] [NonUnitalRing R₂]

/-- Coordinatewise left-ideal characterization for `S₁.prod S₂`. -/
@[simp, grind =]
theorem isLeftIdeal_prod_iff {S₁ : NonUnitalSubring R₁} {S₂ : NonUnitalSubring R₂} :
    (S₁.prod S₂).IsLeftIdeal ↔ S₁.IsLeftIdeal ∧ S₂.IsLeftIdeal := by
  refine ⟨fun h ↦ ⟨fun r₁ x₁ hx₁ ↦ ?_, fun r₂ x₂ hx₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ _ _ hx ↦ ⟨h₁ hx.1, h₂ hx.2⟩⟩
  · exact (h (r := (r₁, 0)) (x := (x₁, 0)) ⟨hx₁, S₂.zero_mem⟩).1
  · exact (h (r := (0, r₂)) (x := (0, x₂)) ⟨S₁.zero_mem, hx₂⟩).2

/-- Coordinatewise right-ideal characterization for `S₁.prod S₂`. -/
@[simp, grind =]
theorem isRightIdeal_prod_iff {S₁ : NonUnitalSubring R₁} {S₂ : NonUnitalSubring R₂} :
    (S₁.prod S₂).IsRightIdeal ↔ S₁.IsRightIdeal ∧ S₂.IsRightIdeal := by
  refine ⟨fun h ↦ ⟨fun r₁ x₁ hx₁ ↦ ?_, fun r₂ x₂ hx₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ _ _ hx ↦ ⟨h₁ hx.1, h₂ hx.2⟩⟩
  · exact (h (r := (r₁, 0)) (x := (x₁, 0)) ⟨hx₁, S₂.zero_mem⟩).1
  · exact (h (r := (0, r₂)) (x := (0, x₂)) ⟨S₁.zero_mem, hx₂⟩).2

/-- Coordinatewise two-sided ideal characterization for `S₁.prod S₂`. -/
@[grind =]
theorem isTwoSidedIdeal_prod_iff {S₁ : NonUnitalSubring R₁} {S₂ : NonUnitalSubring R₂} :
    (S₁.prod S₂).IsTwoSidedIdeal ↔ S₁.IsTwoSidedIdeal ∧ S₂.IsTwoSidedIdeal := by
  rw [isTwoSidedIdeal_iff, isTwoSidedIdeal_iff, isTwoSidedIdeal_iff, isLeftIdeal_prod_iff,
    isRightIdeal_prod_iff]
  tauto

/-- If `(Nat.card R₁).Coprime (Nat.card R₂)`, every non-unital subring `S` of `R₁ × R₂` equals the
Cartesian product of its coordinate projections. -/
theorem eq_prod_map_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂))
    (S : NonUnitalSubring (R₁ × R₂)) :
    S = (S.map (NonUnitalRingHom.fst R₁ R₂)).prod (S.map (NonUnitalRingHom.snd R₁ R₂)) := by
  have hadd := AddSubgroup.eq_prod_map_of_coprime hcop S.toAddSubgroup
  ext x
  simpa only [mem_toAddSubgroup, AddSubgroup.mem_prod, AddSubgroup.mem_map, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd, mem_prod, mem_map, NonUnitalRingHom.coe_fst,
    NonUnitalRingHom.coe_snd] using SetLike.ext_iff.mp hadd x

/-- Under `(Nat.card R₁).Coprime (Nat.card R₂)`, `S` is a left ideal iff both coordinate
projections of `S` are left ideals. -/
theorem isLeftIdeal_iff_map_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂))
    (S : NonUnitalSubring (R₁ × R₂)) :
    S.IsLeftIdeal ↔
      (S.map (NonUnitalRingHom.fst R₁ R₂)).IsLeftIdeal ∧
      (S.map (NonUnitalRingHom.snd R₁ R₂)).IsLeftIdeal := by
  conv_lhs => rw [eq_prod_map_of_coprime hcop S]
  exact isLeftIdeal_prod_iff

/-- Under `(Nat.card R₁).Coprime (Nat.card R₂)`, `S` is a right ideal iff both coordinate
projections of `S` are right ideals. -/
theorem isRightIdeal_iff_map_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂))
    (S : NonUnitalSubring (R₁ × R₂)) :
    S.IsRightIdeal ↔
      (S.map (NonUnitalRingHom.fst R₁ R₂)).IsRightIdeal ∧
      (S.map (NonUnitalRingHom.snd R₁ R₂)).IsRightIdeal := by
  conv_lhs => rw [eq_prod_map_of_coprime hcop S]
  exact isRightIdeal_prod_iff

/-- Subsingleton associative non-unital rings have `coveringNumber = ⊤`,
`leftIdealCoveringNumber = ⊤`, and `rightIdealCoveringNumber = ⊤`. -/
theorem coveringNumbers_eq_top_of_subsingleton (Q : Type*) [NonUnitalRing Q] [Subsingleton Q] :
    coveringNumber Q = ⊤ ∧
      leftIdealCoveringNumber Q = ⊤ ∧
      rightIdealCoveringNumber Q = ⊤ := by
  have h1 : coveringNumber Q = ⊤ :=
    top_unique <| (AddSubgroup.coveringNumber_eq_top_of_subsingleton (G := Q)) ▸
      addSubgroupCoveringNumber_le_coveringNumber Q
  exact ⟨h1, top_unique (h1 ▸ coveringNumber_le_leftIdealCoveringNumber Q),
    top_unique (h1 ▸ coveringNumber_le_rightIdealCoveringNumber Q)⟩

/-- **Exact minimum formula for `NonUnitalSubring.coveringNumber` on coprime-order products**. -/
theorem coveringNumber_prod_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂)) :
    coveringNumber (R₁ × R₂) = min (coveringNumber R₁) (coveringNumber R₂) := by
  refine le_antisymm
    (le_min
      (coveringNumber_le_of_surjective (NonUnitalRingHom.fst R₁ R₂) fun x ↦ ⟨(x, 0), rfl⟩)
      (coveringNumber_le_of_surjective (NonUnitalRingHom.snd R₁ R₂) fun y ↦ ⟨(0, y), rfl⟩)) ?_
  rw [le_coveringNumber_iff]
  intro n S hproper hcov
  let S₁ : Fin n → NonUnitalSubring R₁ := fun i ↦ (S i).map (NonUnitalRingHom.fst R₁ R₂)
  let S₂ : Fin n → NonUnitalSubring R₂ := fun i ↦ (S i).map (NonUnitalRingHom.snd R₁ R₂)
  have hsplit : ∀ i, S i = (S₁ i).prod (S₂ i) := fun i ↦ eq_prod_map_of_coprime hcop (S i)
  have hne : ∀ i, (S₁ i : Set R₁) ≠ Set.univ ∨ (S₂ i : Set R₂) ≠ Set.univ := by
    intro i; by_contra! hboth
    exact hproper i (by
      rw [hsplit i, SetLike.coe_injective (hboth.1.trans coe_top.symm),
        SetLike.coe_injective (hboth.2.trans coe_top.symm), top_prod_top])
  have hcov_prod : (⋃ i, (S₁ i : Set R₁) ×ˢ (S₂ i : Set R₂)) = Set.univ := by
    simpa only [← coe_prod, ← hsplit] using hcov
  rcases TwoSidedIdeal.exists_fin_cover_of_prod_cover (fun i ↦ (S₁ i : Set R₁))
      (fun i ↦ (S₂ i : Set R₂)) hne hcov_prod with
      ⟨m, f, hmn, hprop₁, hcov₁⟩ | ⟨m, g, hmn, hprop₂, hcov₂⟩
  · refine (min_le_left _ _).trans ((coveringNumber_le_of_cover (fun j ↦ S₁ (f j))
      (fun j htop ↦ hprop₁ j (htop ▸ coe_top)) hcov₁).trans (Nat.cast_le.mpr hmn))
  · refine (min_le_right _ _).trans ((coveringNumber_le_of_cover (fun j ↦ S₂ (g j))
      (fun j htop ↦ hprop₂ j (htop ▸ coe_top)) hcov₂).trans (Nat.cast_le.mpr hmn))

/-- **Exact minimum formula for `leftIdealCoveringNumber` on coprime-order products**. -/
theorem leftIdealCoveringNumber_prod_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂)) :
    leftIdealCoveringNumber (R₁ × R₂) =
      min (leftIdealCoveringNumber R₁) (leftIdealCoveringNumber R₂) := by
  refine le_antisymm
    (le_min
      (leftIdealCoveringNumber_le_of_surjective (NonUnitalRingHom.fst R₁ R₂)
        fun x ↦ ⟨(x, 0), rfl⟩)
      (leftIdealCoveringNumber_le_of_surjective (NonUnitalRingHom.snd R₁ R₂)
        fun y ↦ ⟨(0, y), rfl⟩)) ?_
  rw [le_leftIdealCoveringNumber_iff]
  intro n L hproper hcov
  let L₁ : Fin n → NonUnitalSubring R₁ := fun i ↦ (L i).map (NonUnitalRingHom.fst R₁ R₂)
  let L₂ : Fin n → NonUnitalSubring R₂ := fun i ↦ (L i).map (NonUnitalRingHom.snd R₁ R₂)
  have hsplit : ∀ i, L i = (L₁ i).prod (L₂ i) := fun i ↦ eq_prod_map_of_coprime hcop (L i)
  have hleft : ∀ i, (L₁ i).IsLeftIdeal ∧ (L₂ i).IsLeftIdeal :=
    fun i ↦ (isLeftIdeal_iff_map_of_coprime hcop (L i)).mp (hproper i).1
  have hne : ∀ i, (L₁ i : Set R₁) ≠ Set.univ ∨ (L₂ i : Set R₂) ≠ Set.univ := by
    intro i; by_contra! hboth
    exact (hproper i).2 (by
      rw [hsplit i, SetLike.coe_injective (hboth.1.trans coe_top.symm),
        SetLike.coe_injective (hboth.2.trans coe_top.symm), top_prod_top])
  have hcov_prod : (⋃ i, (L₁ i : Set R₁) ×ˢ (L₂ i : Set R₂)) = Set.univ := by
    simpa only [← coe_prod, ← hsplit] using hcov
  rcases TwoSidedIdeal.exists_fin_cover_of_prod_cover (fun i ↦ (L₁ i : Set R₁))
      (fun i ↦ (L₂ i : Set R₂)) hne hcov_prod with
      ⟨m, f, hmn, hprop₁, hcov₁⟩ | ⟨m, g, hmn, hprop₂, hcov₂⟩
  · refine (min_le_left _ _).trans ((leftIdealCoveringNumber_le_of_cover (fun j ↦ L₁ (f j))
      (fun j ↦ ⟨(hleft (f j)).1, fun htop ↦ hprop₁ j (htop ▸ coe_top)⟩) hcov₁).trans
        (Nat.cast_le.mpr hmn))
  · refine (min_le_right _ _).trans ((leftIdealCoveringNumber_le_of_cover (fun j ↦ L₂ (g j))
      (fun j ↦ ⟨(hleft (g j)).2, fun htop ↦ hprop₂ j (htop ▸ coe_top)⟩) hcov₂).trans
        (Nat.cast_le.mpr hmn))

/-- **Exact minimum formula for `rightIdealCoveringNumber` on coprime-order products**. -/
theorem rightIdealCoveringNumber_prod_of_coprime (hcop : (Nat.card R₁).Coprime (Nat.card R₂)) :
    rightIdealCoveringNumber (R₁ × R₂) =
      min (rightIdealCoveringNumber R₁) (rightIdealCoveringNumber R₂) := by
  have hop_cop : (Nat.card R₁ᵐᵒᵖ).Coprime (Nat.card R₂ᵐᵒᵖ) := by
    simpa [Nat.card_congr MulOpposite.opEquiv.symm] using hcop
  let prodOpEquiv : (R₁ × R₂)ᵐᵒᵖ ≃+* R₁ᵐᵒᵖ × R₂ᵐᵒᵖ :=
    ⟨⟨fun x ↦ (MulOpposite.op x.unop.1, MulOpposite.op x.unop.2),
      fun p ↦ MulOpposite.op (p.1.unop, p.2.unop), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  calc rightIdealCoveringNumber (R₁ × R₂)
      = leftIdealCoveringNumber (R₁ × R₂)ᵐᵒᵖ := (leftIdealCoveringNumber_op (R₁ × R₂)).symm
    _ = leftIdealCoveringNumber (R₁ᵐᵒᵖ × R₂ᵐᵒᵖ) := prodOpEquiv.leftIdealCoveringNumber_eq
    _ = min (leftIdealCoveringNumber R₁ᵐᵒᵖ) (leftIdealCoveringNumber R₂ᵐᵒᵖ) :=
        leftIdealCoveringNumber_prod_of_coprime hop_cop
    _ = min (rightIdealCoveringNumber R₁) (rightIdealCoveringNumber R₂) := by
        rw [leftIdealCoveringNumber_op, leftIdealCoveringNumber_op]

end CoprimeProd

section PrimaryInfimum
universe u v

private def piFinsetInsertRingEquiv {ι : Type*} [DecidableEq ι] (R : ι → Type u)
    [∀ i, NonUnitalRing (R i)] {a : ι} {t : Finset ι} (ha : a ∉ t) :
    (∀ i : ↥(insert a t), R i.val) ≃+* R a × (∀ j : ↥t, R j.val) where
  toFun f := (f ⟨a, Finset.mem_insert_self a t⟩, fun j ↦ f ⟨j.val, Finset.mem_insert_of_mem
      j.property⟩)
  invFun p i :=
    if h : i.val = a then Eq.rec (motive := fun x _ ↦ R x) p.1 h.symm
    else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
  left_inv f := by ext ⟨i, _⟩; by_cases h : i = a; · subst h; simp
                   · simp [h]
  right_inv p := by
    rcases p with ⟨x, g⟩; refine Prod.ext (by simp) (by ext ⟨j, hj⟩; simp [show j ≠ a from
      fun h ↦ ha (h ▸ hj)])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def piUnivRingEquiv {ι : Type*} [Fintype ι] (R : ι → Type u)
    [∀ i, NonUnitalRing (R i)] :
    (∀ i, R i) ≃+* (∀ i : ↥(Finset.univ : Finset ι), R i.val) :=
  ⟨⟨fun f i ↦ f i.val, fun f i ↦ f ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Generic finite-`Pi` induction for any `RingEquiv`-invariant `ℕ∞` ring functional sending
subsingletons to `⊤` and coprime binary products to `min`. -/
private theorem inv_pi_of_pairwise_coprime (κ₀ : ∀ (S : Type u), [NonUnitalRing S] → ℕ∞)
    (κ : ∀ (S : Type (max u v)), [NonUnitalRing S] → ℕ∞)
    (htop : ∀ (Q : Type (max u v)), [NonUnitalRing Q] → [Subsingleton Q] → κ Q = ⊤)
    (hequiv : ∀ {A B : Type (max u v)} [NonUnitalRing A] [NonUnitalRing B], (A ≃+* B) → κ A = κ B)
    (hprod : ∀ {A : Type u} {B : Type (max u v)} [NonUnitalRing A] [NonUnitalRing B],
      (Nat.card A).Coprime (Nat.card B) → κ (A × B) = min (κ₀ A) (κ B))
    {ι : Type v} [Finite ι] (R : ι → Type u) [∀ i, NonUnitalRing (R i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (R i)).Coprime (Nat.card (R j))) :
    κ (∀ i, R i) = ⨅ i, κ₀ (R i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, κ (∀ i : ↥s, R i.val) = ⨅ i ∈ s, κ₀ (R i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [htop (∀ i : ↥(∅ : Finset ι), R i.val)]
    | @insert a t ha ih =>
      have hcop_prod : (Nat.card (R a)).Coprime (Nat.card (∀ j : ↥t, R j.val)) := by
        rw [Nat.card_pi]
        exact Nat.Coprime.prod_right fun j _ ↦ hcop (fun h ↦ ha (h ▸ j.property))
      rw [hequiv (piFinsetInsertRingEquiv R ha), hprod hcop_prod, ih, Finset.iInf_insert]
  rw [hequiv (piUnivRingEquiv R), key Finset.univ]
  simp

private theorem pairwise_coprime_primaryComponent (R : Type u) [NonUnitalRing R] [Finite R] :
    Pairwise fun p q : (Nat.card R).primeFactors ↦
      (Nat.card (TwoSidedIdeal.primaryComponent R p.val)).Coprime
        (Nat.card (TwoSidedIdeal.primaryComponent R q.val)) := by
  intro p q hpq
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hq := Nat.prime_of_mem_primeFactors q.property
  rw [TwoSidedIdeal.natCard_primaryComponent R hp, TwoSidedIdeal.natCard_primaryComponent R hq]
  exact ((Nat.coprime_primes hp hq).mpr (Subtype.coe_ne_coe.mpr hpq)).pow _ _

/-- **Primary-component infimum formula for `AddSubgroup.coveringNumber` on finite rings**. -/
theorem addSubgroupCoveringNumber_eq_iInf_primaryComponent (R : Type u) [NonUnitalRing R]
    [Finite R] :
    AddSubgroup.coveringNumber R =
      ⨅ p : (Nat.card R).primeFactors,
        AddSubgroup.coveringNumber (TwoSidedIdeal.primaryComponent R p.val) := by
  rw [← (TwoSidedIdeal.primaryDecomposition R).toAddEquiv.addSubgroupCoveringNumber_eq]
  exact AddSubgroup.coveringNumber_pi_of_pairwise_coprime _ (pairwise_coprime_primaryComponent R)

/-- **Primary-component infimum formula for `NonUnitalSubring.coveringNumber` on finite rings**. -/
theorem coveringNumber_eq_iInf_primaryComponent (R : Type u) [NonUnitalRing R] [Finite R] :
    coveringNumber R =
      ⨅ p : (Nat.card R).primeFactors, coveringNumber (TwoSidedIdeal.primaryComponent R p.val) := by
  rw [← (TwoSidedIdeal.primaryDecomposition R).nonUnitalSubringCoveringNumber_eq]
  exact inv_pi_of_pairwise_coprime (fun S _ ↦ coveringNumber S)
    (fun S _ ↦ coveringNumber S) (fun Q _ _ ↦ (coveringNumbers_eq_top_of_subsingleton Q).1)
    (fun e ↦ e.nonUnitalSubringCoveringNumber_eq) (fun h ↦ coveringNumber_prod_of_coprime h)
    _ (pairwise_coprime_primaryComponent R)

/-- **Primary-component infimum formula for `leftIdealCoveringNumber` on finite rings**. -/
theorem leftIdealCoveringNumber_eq_iInf_primaryComponent (R : Type u) [NonUnitalRing R]
    [Finite R] :
    leftIdealCoveringNumber R =
      ⨅ p : (Nat.card R).primeFactors,
        leftIdealCoveringNumber (TwoSidedIdeal.primaryComponent R p.val) := by
  rw [← (TwoSidedIdeal.primaryDecomposition R).leftIdealCoveringNumber_eq]
  exact inv_pi_of_pairwise_coprime (fun S _ ↦ leftIdealCoveringNumber S)
    (fun S _ ↦ leftIdealCoveringNumber S)
    (fun Q _ _ ↦ (coveringNumbers_eq_top_of_subsingleton Q).2.1)
    (fun e ↦ e.leftIdealCoveringNumber_eq) (fun h ↦ leftIdealCoveringNumber_prod_of_coprime h)
    _ (pairwise_coprime_primaryComponent R)

/-- **Primary-component infimum formula for `rightIdealCoveringNumber` on finite rings**. -/
theorem rightIdealCoveringNumber_eq_iInf_primaryComponent (R : Type u) [NonUnitalRing R]
    [Finite R] :
    rightIdealCoveringNumber R =
      ⨅ p : (Nat.card R).primeFactors,
        rightIdealCoveringNumber (TwoSidedIdeal.primaryComponent R p.val) := by
  rw [← (TwoSidedIdeal.primaryDecomposition R).rightIdealCoveringNumber_eq]
  exact inv_pi_of_pairwise_coprime (fun S _ ↦ rightIdealCoveringNumber S)
    (fun S _ ↦ rightIdealCoveringNumber S)
    (fun Q _ _ ↦ (coveringNumbers_eq_top_of_subsingleton Q).2.2)
    (fun e ↦ e.rightIdealCoveringNumber_eq) (fun h ↦ rightIdealCoveringNumber_prod_of_coprime h)
    _ (pairwise_coprime_primaryComponent R)

end PrimaryInfimum

end NonUnitalSubring

namespace TwoSidedIdeal

universe u in
/-- **Primary-component infimum formula for `TwoSidedIdeal.coveringNumber` on finite rings**. -/
theorem coveringNumber_eq_iInf_primaryComponent (R : Type u) [NonUnitalRing R] [Finite R] :
    coveringNumber R =
      ⨅ p : (Nat.card R).primeFactors, coveringNumber (primaryComponent R p.val) := by
  rw [← (primaryDecomposition R).twoSidedIdealCoveringNumber_eq]
  exact NonUnitalSubring.inv_pi_of_pairwise_coprime (fun S _ ↦ coveringNumber S)
    (fun S _ ↦ coveringNumber S) (fun Q _ _ ↦ coveringNumber_eq_top_of_subsingleton Q)
    (fun e ↦ e.twoSidedIdealCoveringNumber_eq) (fun h ↦ coveringNumber_prod_of_coprime h)
    _ (NonUnitalSubring.pairwise_coprime_primaryComponent R)

end TwoSidedIdeal

/-! ### 3. Concrete Ring Covering Witnesses and Strict Separations -/

namespace ZeroMul

/-- All five substructure covering numbers of `ZeroMul A` equal `AddSubgroup.coveringNumber A`. -/
theorem coveringNumbers_eq (A : Type*) [AddCommGroup A] :
    AddSubgroup.coveringNumber (ZeroMul A) = AddSubgroup.coveringNumber A ∧
      NonUnitalSubring.coveringNumber (ZeroMul A) = AddSubgroup.coveringNumber A ∧
      NonUnitalSubring.leftIdealCoveringNumber (ZeroMul A) = AddSubgroup.coveringNumber A ∧
      NonUnitalSubring.rightIdealCoveringNumber (ZeroMul A) = AddSubgroup.coveringNumber A ∧
      TwoSidedIdeal.coveringNumber (ZeroMul A) = AddSubgroup.coveringNumber A := by
  have hadd := (toAddEquiv A).addSubgroupCoveringNumber_eq
  obtain ⟨h1, h2, h3, h4⟩ :=
    NonUnitalSubring.coveringNumber_eq_of_mul_eq_zero (R := ZeroMul A) mul_eq_zero
  exact ⟨hadd, h1.trans hadd, h2.trans hadd, h3.trans hadd, h4.trans hadd⟩

/-- **Zero-ring realization of every prime-plus-one value**: for every prime `p`, all five covering
numbers of `ZeroMul (ZMod p × ZMod p)` equal `p + 1`. -/
theorem coveringNumbers_zmod_prod_zmod (p : ℕ) [Fact p.Prime] :
    AddSubgroup.coveringNumber (ZeroMul (ZMod p × ZMod p)) = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber (ZeroMul (ZMod p × ZMod p)) = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (ZeroMul (ZMod p × ZMod p)) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (ZeroMul (ZMod p × ZMod p)) = (p + 1 : ℕ) ∧
      TwoSidedIdeal.coveringNumber (ZeroMul (ZMod p × ZMod p)) = (p + 1 : ℕ) := by
  simpa [AddSubgroup.coveringNumber_zmod_prod_zmod] using coveringNumbers_eq (ZMod p × ZMod p)

/-- **Coprime zero-ring product witness of order `36`**: for
`ZeroMul (ZMod 2 × ZMod 2) × ZeroMul (ZMod 3 × ZMod 3)`, all five covering invariants equal
`min 3 4 = 3`. -/
theorem coveringNumbers_coprime_prod_two_three :
    let Z₂ := ZeroMul (ZMod 2 × ZMod 2)
    let Z₃ := ZeroMul (ZMod 3 × ZMod 3)
    Nat.card (Z₂ × Z₃) = 36 ∧ AddSubgroup.coveringNumber (Z₂ × Z₃) = 3 ∧
      NonUnitalSubring.coveringNumber (Z₂ × Z₃) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (Z₂ × Z₃) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (Z₂ × Z₃) = 3 ∧
      TwoSidedIdeal.coveringNumber (Z₂ × Z₃) = 3 := by
  intro Z₂ Z₃
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard₂ : Nat.card Z₂ = 4 := by
    rw [Nat.card_congr (toAddEquiv (ZMod 2 × ZMod 2)).toEquiv, Nat.card_prod, Nat.card_zmod]
  have hcard₃ : Nat.card Z₃ = 9 := by
    rw [Nat.card_congr (toAddEquiv (ZMod 3 × ZMod 3)).toEquiv, Nat.card_prod, Nat.card_zmod]
  have hcop : (Nat.card Z₂).Coprime (Nat.card Z₃) := by rw [hcard₂, hcard₃]; decide
  obtain ⟨ha₂, hr₂, hl₂, hri₂, ht₂⟩ := coveringNumbers_zmod_prod_zmod 2
  obtain ⟨ha₃, hr₃, hl₃, hri₃, ht₃⟩ := coveringNumbers_zmod_prod_zmod 3
  refine ⟨by rw [Nat.card_prod, hcard₂, hcard₃],
    by rw [AddSubgroup.coveringNumber_prod_of_coprime hcop, ha₂, ha₃]; rfl,
    by rw [NonUnitalSubring.coveringNumber_prod_of_coprime hcop, hr₂, hr₃]; rfl,
    by rw [NonUnitalSubring.leftIdealCoveringNumber_prod_of_coprime hcop, hl₂, hl₃]; rfl,
    by rw [NonUnitalSubring.rightIdealCoveringNumber_prod_of_coprime hcop, hri₂, hri₃]; rfl,
    by rw [TwoSidedIdeal.coveringNumber_prod_of_coprime hcop, ht₂, ht₃]; rfl⟩

end ZeroMul

namespace NonUnitalSubring

/-- **Strict separation on unital rings**: on the coordinatewise unital product ring
`ZMod 2 × ZMod 2`, one has `NonUnitalSubring.coveringNumber (ZMod 2 × ZMod 2) = 3`, whereas
`leftIdealCoveringNumber`, `rightIdealCoveringNumber`, and `TwoSidedIdeal.coveringNumber` all
equal `⊤`. -/
theorem coveringNumber_zmod_two_prod_zmod_two :
    coveringNumber (ZMod 2 × ZMod 2) = 3 ∧ leftIdealCoveringNumber (ZMod 2 × ZMod 2) = ⊤ ∧
      rightIdealCoveringNumber (ZMod 2 × ZMod 2) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (ZMod 2 × ZMod 2) = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨le_antisymm ?_ (three_le_coveringNumber (ZMod 2 × ZMod 2)),
    leftIdealCoveringNumber_eq_top_of_ring _, rightIdealCoveringNumber_eq_top_of_ring _,
    TwoSidedIdeal.coveringNumber_eq_top_of_ring _⟩
  let S : Fin 3 → NonUnitalSubring (ZMod 2 × ZMod 2) := fun i ↦
    { AddSubgroup.zmodPlaneLine 2 i with
      mul_mem' := fun {u v} hu hv ↦ by
        change u ∈ AddSubgroup.zmodPlaneLine 2 i at hu
        change v ∈ AddSubgroup.zmodPlaneLine 2 i at hv
        change u * v ∈ AddSubgroup.zmodPlaneLine 2 i
        rw [AddSubgroup.mem_zmodPlaneLine_iff] at hu hv ⊢; fin_cases i <;> simp_all }
  refine coveringNumber_le_of_cover S (fun i htop ↦ AddSubgroup.zmodPlaneLine_ne_top 2 i
    (congrArg NonUnitalSubring.toAddSubgroup htop)) (AddSubgroup.iUnion_zmodPlaneLine 2)

end NonUnitalSubring

namespace Ring

/-- Associative non-unital left-column ring on `R × R` with coordinatewise addition and
multiplication `(x₁, y₁) * (x₂, y₂) := (x₁ * x₂, y₁ * x₂)` (isomorphic over a unital ring `R` to
the left ideal of `2 × 2` matrices with vanishing second column). -/
structure LeftColumnRing (R : Type*) where
  /-- First coordinate. -/
  fst : R
  /-- Second coordinate. -/
  snd : R

namespace LeftColumnRing

/-- Extensionality for `Ring.LeftColumnRing R`. -/
@[ext] theorem ext {R : Type*} {u v : LeftColumnRing R} (h₁ : u.fst = v.fst)
    (h₂ : u.snd = v.snd) : u = v := by cases u; cases v; congr

/-- Canonical bijection with `R × R`. -/
def toProdEquiv (R : Type*) : LeftColumnRing R ≃ R × R :=
  ⟨fun u ↦ (u.fst, u.snd), fun p ↦ ⟨p.1, p.2⟩, fun u ↦ by cases u; rfl, fun _ ↦ rfl⟩

/-- Evaluating `Ring.LeftColumnRing.toProdEquiv` extracts `(u.fst, u.snd)`. -/
@[simp, grind =] theorem toProdEquiv_apply (R : Type*) (u : LeftColumnRing R) :
    toProdEquiv R u = (u.fst, u.snd) := by rfl

/-- Definitional expansion of `Ring.LeftColumnRing.toProdEquiv`. -/
theorem toProdEquiv_def (R : Type*) :
    (toProdEquiv R : LeftColumnRing R → R × R) = fun u ↦ (u.fst, u.snd) := by rfl

/-- `Ring.LeftColumnRing R` inherits nontriviality from `R`. -/
instance instNontrivial {R : Type*} [Nontrivial R] : Nontrivial (LeftColumnRing R) :=
  (toProdEquiv R).nontrivial

/-- `Ring.LeftColumnRing R` inherits finiteness from `R`. -/
instance instFinite {R : Type*} [Finite R] : Finite (LeftColumnRing R) :=
  Finite.of_equiv (R × R) (toProdEquiv R).symm

section RingOps
variable {R : Type*} [NonUnitalRing R]

instance instZero : Zero (LeftColumnRing R) := ⟨⟨0, 0⟩⟩

instance instAdd : Add (LeftColumnRing R) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

instance instNeg : Neg (LeftColumnRing R) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

instance instSub : Sub (LeftColumnRing R) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

instance instSMulNat : SMul ℕ (LeftColumnRing R) := ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩

instance instSMulInt : SMul ℤ (LeftColumnRing R) := ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩

instance instMul : Mul (LeftColumnRing R) := ⟨fun u v ↦ ⟨u.fst * v.fst, u.snd * v.fst⟩⟩

@[simp, grind =] theorem fst_zero : (0 : LeftColumnRing R).fst = 0 := by rfl

@[simp, grind =] theorem snd_zero : (0 : LeftColumnRing R).snd = 0 := by rfl

@[simp, grind =] theorem fst_add (u v : LeftColumnRing R) : (u + v).fst = u.fst + v.fst := by rfl

@[simp, grind =] theorem snd_add (u v : LeftColumnRing R) : (u + v).snd = u.snd + v.snd := by rfl

@[simp, grind =] theorem fst_neg (u : LeftColumnRing R) : (-u).fst = -u.fst := by rfl

@[simp, grind =] theorem snd_neg (u : LeftColumnRing R) : (-u).snd = -u.snd := by rfl

@[simp, grind =] theorem fst_sub (u v : LeftColumnRing R) : (u - v).fst = u.fst - v.fst := by rfl

@[simp, grind =] theorem snd_sub (u v : LeftColumnRing R) : (u - v).snd = u.snd - v.snd := by rfl

@[simp, grind =] theorem fst_nsmul (n : ℕ) (u : LeftColumnRing R) :
    (n • u).fst = n • u.fst := by rfl

@[simp, grind =] theorem snd_nsmul (n : ℕ) (u : LeftColumnRing R) :
    (n • u).snd = n • u.snd := by rfl

@[simp, grind =] theorem fst_mul (u v : LeftColumnRing R) : (u * v).fst = u.fst * v.fst := by rfl

@[simp, grind =] theorem snd_mul (u v : LeftColumnRing R) : (u * v).snd = u.snd * v.fst := by rfl

instance instNonUnitalRing : NonUnitalRing (LeftColumnRing R) where
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  add_comm x y := by ext <;> exact add_comm _ _
  left_distrib _ _ _ := by ext <;> exact mul_add _ _ _
  right_distrib _ _ _ := by ext <;> exact add_mul _ _ _
  zero_mul _ := by ext <;> exact zero_mul _
  mul_zero _ := by ext <;> exact mul_zero _
  mul_assoc _ _ _ := by ext <;> exact mul_assoc _ _ _

variable (R) in
/-- Canonical additive isomorphism `Ring.LeftColumnRing R ≃+ R × R`. -/
def toProdAddEquiv : LeftColumnRing R ≃+ R × R := { toProdEquiv R with map_add' := fun _ _ ↦ rfl }

variable (R) in
/-- Evaluating `Ring.LeftColumnRing.toProdAddEquiv` extracts `(u.fst, u.snd)`. -/
@[simp, grind =] theorem toProdAddEquiv_apply (u : LeftColumnRing R) :
    toProdAddEquiv R u = (u.fst, u.snd) := by rfl

variable (R) in
/-- Definitional expansion of `Ring.LeftColumnRing.toProdAddEquiv`. -/
theorem toProdAddEquiv_def :
    (toProdAddEquiv R : LeftColumnRing R → R × R) = fun u ↦ (u.fst, u.snd) := by rfl

end RingOps

/-- Over any unital ring `S`, `⟨1, 0⟩` is a right multiplicative identity of `LeftColumnRing S`. -/
theorem mul_right_id {S : Type*} [_root_.Ring S] (u : LeftColumnRing S) : u * ⟨1, 0⟩ = u := by
  ext <;> simp

/-- **Strict chiral separation on `Ring.LeftColumnRing (ZMod p)`**: for every prime `p`,
`AddSubgroup.coveringNumber`, `NonUnitalSubring.coveringNumber`, and
`NonUnitalSubring.rightIdealCoveringNumber` all equal `p + 1`, whereas
`NonUnitalSubring.leftIdealCoveringNumber` and `TwoSidedIdeal.coveringNumber` equal `⊤`. -/
theorem coveringNumbers_zmod (p : ℕ) [Fact p.Prime] :
    AddSubgroup.coveringNumber (LeftColumnRing (ZMod p)) = (p + 1 : ℕ) ∧
      NonUnitalSubring.coveringNumber (LeftColumnRing (ZMod p)) = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (LeftColumnRing (ZMod p)) = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (LeftColumnRing (ZMod p)) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (LeftColumnRing (ZMod p)) = ⊤ := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have hadd : AddSubgroup.coveringNumber (LeftColumnRing (ZMod p)) = (p + 1 : ℕ) := by
    rw [(toProdAddEquiv (ZMod p)).addSubgroupCoveringNumber_eq,
      AddSubgroup.coveringNumber_zmod_prod_zmod p]
  obtain ⟨hl_top, ht_top⟩ := NonUnitalSubring.leftIdealCoveringNumber_eq_top_of_exists_right_id
    (R := LeftColumnRing (ZMod p)) ⟨⟨1, 0⟩, mul_right_id⟩
  have hmul : ∀ u v : LeftColumnRing (ZMod p), u * v = v.fst.val • u := by
    intro u v; ext <;> simp [nsmul_eq_mul, mul_comm]
  have hright_le : NonUnitalSubring.rightIdealCoveringNumber (LeftColumnRing (ZMod p)) ≤
      AddSubgroup.coveringNumber (LeftColumnRing (ZMod p)) := by
    rw [AddSubgroup.le_coveringNumber_iff]; intro n H hproper hcov
    let M : Fin n → NonUnitalSubring (LeftColumnRing (ZMod p)) := fun i ↦
      { H i with mul_mem' := fun {u v} hu _ ↦ by rw [hmul]; exact (H i).nsmul_mem hu v.fst.val }
    refine NonUnitalSubring.rightIdealCoveringNumber_le_of_cover M (fun i ↦ ⟨fun {r u} hu ↦ by
      rw [hmul]; exact (H i).nsmul_mem hu r.fst.val,
      fun htop ↦ hproper i (congrArg NonUnitalSubring.toAddSubgroup htop)⟩) hcov
  have h1 := NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber (LeftColumnRing (ZMod p))
  have h2 := NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber (LeftColumnRing (ZMod p))
  have hright_eq : NonUnitalSubring.rightIdealCoveringNumber (LeftColumnRing (ZMod p)) =
      (p + 1 : ℕ) := (le_antisymm hright_le (h1.trans h2)).trans hadd
  exact ⟨hadd, le_antisymm (h2.trans_eq hright_eq) (hadd ▸ h1), hright_eq, hl_top, ht_top⟩

/-- **Dual chiral separation on `(Ring.LeftColumnRing (ZMod p))ᵐᵒᵖ`**: for every prime `p`,
`NonUnitalSubring.coveringNumber` and `NonUnitalSubring.leftIdealCoveringNumber` equal `p + 1`,
whereas `NonUnitalSubring.rightIdealCoveringNumber` and `TwoSidedIdeal.coveringNumber` equal `⊤`. -/
theorem coveringNumbers_zmod_op (p : ℕ) [Fact p.Prime] :
    NonUnitalSubring.coveringNumber (LeftColumnRing (ZMod p))ᵐᵒᵖ = (p + 1 : ℕ) ∧
      NonUnitalSubring.leftIdealCoveringNumber (LeftColumnRing (ZMod p))ᵐᵒᵖ = (p + 1 : ℕ) ∧
      NonUnitalSubring.rightIdealCoveringNumber (LeftColumnRing (ZMod p))ᵐᵒᵖ = ⊤ ∧
      TwoSidedIdeal.coveringNumber (LeftColumnRing (ZMod p))ᵐᵒᵖ = ⊤ := by
  obtain ⟨_, hring, hright, hleft, htwo⟩ := coveringNumbers_zmod p
  simp [hring, hright, hleft, htwo]

end LeftColumnRing

end Ring
