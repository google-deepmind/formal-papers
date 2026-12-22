/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.LaurentSeries.PowerSubSelf

/-!
# Existential Definability of the Laurent Series Valuation Ring over Finite Fields

Over any finite field `F` of cardinality `q = Nat.card F`, the formal power series valuation
subring `F⟦X⟧` inside the formal Laurent series field `F⸨X⸩ = LaurentSeries F` is existentially
definable in the language of rings `FirstOrder.Language.ring` without parameters via the
Anscombe–Koenigsmann formula
`∃ c y w, c ^ q = c ∧ w * (y ^ q - y - 1) = 1 ∧ x = c + 1 + w`.

Every result in this module is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `FirstOrder.Ring.laurentValuationRingFormula`: the parameter-free existential `Language.ring`
  formula defining `F⟦X⟧` inside `LaurentSeries F` when instantiated at `q = Nat.card F`.

## Main results

- `LaurentSeries.nonneg_order_iff_nonneg_orderTop`,
  `LaurentSeries.mem_range_ofPowerSeries_iff_nonneg_orderTop`,
  `LaurentSeries.mem_range_ofPowerSeries_iff_nonneg_order`,
  `LaurentSeries.mem_valuationSubring_iff_mem_range_ofPowerSeries`,
  `LaurentSeries.mem_valuationSubring_iff_nonneg_order`: characterizations of `R⟦X⟧` inside
  `LaurentSeries R` by nonnegativity of `order` and `orderTop` and by membership in the
  `X`-adic valuation subring.
- `LaurentSeries.exists_pow_card_sub_self_eq`: Artin–Schreier Hensel solvability of
  `y ^ Nat.card F - y = z` in `LaurentSeries F` for all `z` with `(1 : WithTop ℤ) ≤ z.orderTop`.
- `LaurentSeries.nonneg_order_iff_exists_pow_card`,
  `LaurentSeries.mem_range_ofPowerSeries_iff_exists_pow_card`,
  `LaurentSeries.mem_valuationSubring_iff_exists_pow_card`: algebraic parameter-free existential
  characterization of `F⟦X⟧` inside `LaurentSeries F` over any finite field `F`.
- `FirstOrder.Ring.laurentValuationRingFormula_def`,
  `FirstOrder.Ring.isExistential_laurentValuationRingFormula`,
  `FirstOrder.Ring.realize_laurentValuationRingFormula`: existential complexity and semantic
  realization of `FirstOrder.Ring.laurentValuationRingFormula` in any compatible ring.
- `FirstOrder.Ring.realize_laurentValuationRingFormula_iff`,
  `FirstOrder.Ring.realize_laurentValuationRingFormula_iff_nonneg_order`,
  `FirstOrder.Ring.realize_laurentValuationRingFormula_iff_mem_valuationSubring`,
  `FirstOrder.Ring.realize_laurentValuationRingFormula_compatibleRingOfRing`,
  `FirstOrder.Ring.exists_isExistential_laurentValuationRing`,
  `FirstOrder.Ring.exists_isExistential_laurentValuationRing_compatibleRingOfRing`,
  `FirstOrder.Ring.definable₁_range_ofPowerSeries`,
  `FirstOrder.Ring.definable₁_laurentValuationSubring`: first-order existential realization and
  parameter-free definability theorems over any finite field `F`.
- `FirstOrder.Ring.realize_laurentValuationRingFormula_single_one`,
  `FirstOrder.Ring.not_realize_laurentValuationRingFormula_single_neg_one`,
  `FirstOrder.Ring.realize_laurentValuationRingFormula_single_one_zmod_two`,
  `FirstOrder.Ring.not_realize_laurentValuationRingFormula_single_neg_one_zmod_two`: positive and
  negative concrete evaluations on `X` and `X⁻¹`.

## References

- S. Anscombe and J. Koenigsmann, *An existential $\emptyset$-definition of
  $\mathbb{F}_q[\![t]\!]$ in $\mathbb{F}_q(\!(t)\!)$* (2014), Journal of Symbolic Logic 79(4),
  1336–1343.
- [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago, No.
  VIII, 2nd ed., Hermann, Paris, Ch. II, §§1–4, MR354618.
- [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Cambridge University Press, Ch. 1–2, doi:10.1017/cbo9781139015417.
* Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete
  subgroups*, arXiv:2408.13900 (2024) (source licensed under CC BY 4.0).

## Tags

Laurent series, valuation ring, existential definability, Artin-Schreier, finite field, model theory
-/

public section

open scoped FirstOrder PowerSeries WithZero

namespace LaurentSeries

/-! ### 1. Valuation Ring Characterizations -/

section OrderCharacterizations

/-- A formal Laurent series `x` has nonnegative `ℤ`-valued order if and only if its
`WithTop ℤ`-valued order `x.orderTop` is nonnegative (including `x = 0`, where `x.order = 0`
and `x.orderTop = ⊤`). -/
theorem nonneg_order_iff_nonneg_orderTop {R : Type*} [Zero R] (x : LaurentSeries R) :
    0 ≤ x.order ↔ (0 : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.zero_le_orderTop_iff.symm

/-- A formal Laurent series over a semiring `R` lies in the image of `R⟦X⟧` under
`HahnSeries.ofPowerSeries ℤ R` if and only if its `orderTop` is nonnegative. -/
theorem mem_range_ofPowerSeries_iff_nonneg_orderTop {R : Type*} [Semiring R]
    (x : LaurentSeries R) :
    x ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) ↔ (0 : WithTop ℤ) ≤ x.orderTop := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    have hj' : j < 0 := WithTop.coe_lt_coe.mp hj
    change ((f : R⟦X⟧) : LaurentSeries R).coeff j = 0
    rw [PowerSeries.coeff_coe, ite_eq_left_iff]
    exact fun h ↦ absurd hj' h
  · intro hx
    have hord : 0 ≤ x.order := (nonneg_order_iff_nonneg_orderTop x).mpr hx
    exact ⟨PowerSeries.X ^ x.order.toNat * x.powerSeriesPart,
      X_order_mul_powerSeriesPart (Int.toNat_of_nonneg hord)⟩

/-- A formal Laurent series over a semiring `R` lies in the image of `R⟦X⟧` under
`HahnSeries.ofPowerSeries ℤ R` if and only if its `ℤ`-valued `order` is nonnegative. -/
theorem mem_range_ofPowerSeries_iff_nonneg_order {R : Type*} [Semiring R]
    (x : LaurentSeries R) :
    x ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) ↔ 0 ≤ x.order :=
  (mem_range_ofPowerSeries_iff_nonneg_orderTop x).trans
    (nonneg_order_iff_nonneg_orderTop x).symm

/-- Over a field `K`, membership in the `X`-adic valuation subring of `LaurentSeries K`
coincides with membership in the image of `K⟦X⟧` under `HahnSeries.ofPowerSeries ℤ K`. -/
theorem mem_valuationSubring_iff_mem_range_ofPowerSeries {K : Type*} [Field K]
    (x : LaurentSeries K) :
    x ∈ (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring ↔
      x ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  rw [Valuation.mem_valuationSubring_iff, val_le_one_iff_eq_coe]
  rfl

/-- Over a field `K`, a formal Laurent series belongs to the `X`-adic valuation subring if and
only if its `ℤ`-valued `order` is nonnegative. -/
theorem mem_valuationSubring_iff_nonneg_order {K : Type*} [Field K] (x : LaurentSeries K) :
    x ∈ (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring ↔ 0 ≤ x.order :=
  (mem_valuationSubring_iff_mem_range_ofPowerSeries x).trans
    (mem_range_ofPowerSeries_iff_nonneg_order x)

end OrderCharacterizations

/-! ### 2. Artin–Schreier Hensel Solvability and Existential Characterization -/

section FiniteField

private noncomputable def frobeniusEnd (F : Type*) [Field F] [Finite F] :
    LaurentSeries F →ₐ[F] LaurentSeries F :=
  let _ : Fintype F := Fintype.ofFinite F
  FiniteField.frobeniusAlgHom F (LaurentSeries F)

private lemma frobeniusEnd_apply {F : Type*} [Field F] [Finite F] (x : LaurentSeries F) :
    frobeniusEnd F x = x ^ Nat.card F := by
  let _ : Fintype F := Fintype.ofFinite F
  dsimp only [frobeniusEnd]
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

private lemma add_pow_card {F : Type*} [Field F] [Finite F] (x y : LaurentSeries F) :
    (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
  simp only [← frobeniusEnd_apply, map_add]

private lemma neg_pow_card {F : Type*} [Field F] [Finite F] (x : LaurentSeries F) :
    (-x) ^ Nat.card F = -(x ^ Nat.card F) := by
  simp only [← frobeniusEnd_apply, map_neg]

private lemma sum_pow_card {F ι : Type*} [Field F] [Finite F] (s : Finset ι)
    (f : ι → LaurentSeries F) :
    (∑ i ∈ s, f i) ^ Nat.card F = ∑ i ∈ s, f i ^ Nat.card F := by
  simp only [← frobeniusEnd_apply, map_sum]

private lemma C_pow_card {F : Type*} [Field F] [Finite F] (a : F) :
    (HahnSeries.C a : LaurentSeries F) ^ Nat.card F = HahnSeries.C a := by
  rw [← frobeniusEnd_apply, ← algebraMap_apply, AlgHom.commutes]

private lemma ne_zero_and_order_eq_of_orderTop_eq_coe {R : Type*} [Zero R]
    {x : LaurentSeries R} {n : ℤ} (hx : x.orderTop = (n : WithTop ℤ)) :
    x ≠ 0 ∧ x.order = n := by
  have hne : x ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, hx]
    exact WithTop.coe_ne_top
  have hord : x.order = n := WithTop.coe_injective <| by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, hx]
  exact ⟨hne, hord⟩

private lemma one_le_orderTop_sub_C_coeff_zero {R : Type*} [Ring R] {y : LaurentSeries R}
    (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (1 : WithTop ℤ) ≤ (y - HahnSeries.C (y.coeff 0)).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj1 : j < 1 := WithTop.coe_lt_coe.mp hj
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · have hyj : y.coeff j = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj0).trans_le hy)
    rw [hyj, HahnSeries.coeff_single_of_ne hj0.ne, sub_zero]
  · rw [HahnSeries.coeff_single_same, sub_self]

private lemma natCast_le_orderTop_pow_of_one_le {R : Type*} [Semiring R] {z : LaurentSeries R}
    (hz : (1 : WithTop ℤ) ≤ z.orderTop) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ (z ^ n).orderTop := by
  have h1 : n • (1 : WithTop ℤ) ≤ n • z.orderTop := nsmul_le_nsmul_right hz n
  have h2 : n • (1 : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one]
  exact (h2 ▸ h1).trans HahnSeries.orderTop_nsmul_le_orderTop_pow

/-- Over a finite field `F` of cardinality `q = Nat.card F`, every formal Laurent series
`z : LaurentSeries F` of strictly positive order (`(1 : WithTop ℤ) ≤ z.orderTop`) admits a
solution `y : LaurentSeries F` to the Artin–Schreier equation `y ^ q - y = z`. -/
theorem exists_pow_card_sub_self_eq {F : Type*} [Field F] [Finite F] {z : LaurentSeries F}
    (hz : (1 : WithTop ℤ) ≤ z.orderTop) :
    ∃ y : LaurentSeries F, y ^ Nat.card F - y = z := by
  set q := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq1 : 1 ≤ q := by omega
  by_cases hz0 : z = 0
  · refine ⟨0, ?_⟩
    rw [hz0, zero_pow (by omega), sub_zero]
  · -- Step 1: Build the summable family `s k = -(z ^ (q ^ k))` and record its order/tail bounds.
    have hz_ord : 0 ≤ z.order :=
      (nonneg_order_iff_nonneg_orderTop z).mpr ((zero_le_one' (WithTop ℤ)).trans hz)
    have hz_pos : (0 : WithTop ℤ) < z.orderTop :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hz
    let s : HahnSeries.SummableFamily ℤ F ℕ :=
      { toFun := fun k ↦ -(z ^ (q ^ k))
        isPWO_iUnion_support' :=
          (HahnSeries.SummableFamily.isPWO_iUnion_support_powers hz_ord).mono <|
            Set.iUnion_subset fun k ↦ by
              rw [HahnSeries.support_neg]
              exact Set.subset_iUnion (fun n : ℕ ↦ (z ^ n).support) (q ^ k)
        finite_co_support' := fun g ↦ by
          have hfin := HahnSeries.SummableFamily.pow_finite_co_support hz_pos g
          exact (hfin.preimage (Nat.pow_right_injective hq2).injOn).subset fun k hk ↦ by
            simpa [HahnSeries.coeff_neg] using hk }
    have hs_apply (k : ℕ) : s k = -(z ^ (q ^ k)) := rfl
    have hs_orderTop : ∀ k : ℕ, (((q ^ k : ℕ) : ℤ) : WithTop ℤ) ≤ (s k).orderTop := by
      intro k
      rw [hs_apply, HahnSeries.orderTop_neg]
      exact natCast_le_orderTop_pow_of_one_le hz (q ^ k)
    have hs_coeff_eq_sum : ∀ (M : ℕ) (i : ℤ), i < ((q ^ M : ℕ) : ℤ) →
        s.hsum.coeff i = (∑ k ∈ Finset.range M, s k).coeff i := by
      intro M i hi
      rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset, HahnSeries.coeff_sum]
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hkM
      have hMk : M ≤ k := Nat.le_of_not_lt hkM
      have hpow : q ^ M ≤ q ^ k := Nat.pow_le_pow_right hq1 hMk
      have hilt : (i : WithTop ℤ) < (s k).orderTop := by
        refine lt_of_lt_of_le ?_ (hs_orderTop k)
        exact WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hi (Nat.cast_le.mpr hpow))
      exact hk (HahnSeries.coeff_eq_zero_of_lt_orderTop hilt)
    -- Step 2: Split `s.hsum = y_lt + y_ge` at cutoff `q ^ K > g` so `y_ge ^ q` vanishes at `g`.
    refine ⟨s.hsum, ?_⟩
    ext g
    let K : ℕ := g.toNat + 1
    have hgK : g < ((q ^ K : ℕ) : ℤ) := by
      have hK_lt : K < q ^ K := lt_of_lt_of_le K.lt_two_pow_self (Nat.pow_le_pow_left hq2 K)
      omega
    let y_lt : LaurentSeries F := ∑ k ∈ Finset.range K, s k
    let y_ge : LaurentSeries F := s.hsum - y_lt
    have hy_split : s.hsum = y_lt + y_ge := (add_sub_cancel y_lt s.hsum).symm
    have hy_ge_ord : (((q ^ K : ℕ) : ℤ) : WithTop ℤ) ≤ y_ge.orderTop := by
      rw [HahnSeries.le_orderTop_iff_forall]
      intro i hi
      have hi' : i < ((q ^ K : ℕ) : ℤ) := WithTop.coe_lt_coe.mp hi
      rw [HahnSeries.coeff_sub, hs_coeff_eq_sum K i hi', sub_self]
    have hy_ge_pow_ord : (((q ^ K : ℕ) : ℤ) : WithTop ℤ) ≤ (y_ge ^ q).orderTop := by
      have h1 : (((q ^ K : ℕ) : ℤ) : WithTop ℤ) ≤ q • (((q ^ K : ℕ) : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_nsmul, nsmul_eq_mul]
        exact WithTop.coe_le_coe.mpr (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq1))
      exact (h1.trans (nsmul_le_nsmul_right hy_ge_ord q)).trans
        HahnSeries.orderTop_nsmul_le_orderTop_pow
    have hy_ge_pow_coeff : (y_ge ^ q).coeff g = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hgK).trans_le hy_ge_pow_ord)
    -- Step 3: Apply Frobenius linearity on `y_lt ^ q` and telescope the finite sum at degree `g`.
    have hy_lt_pow : y_lt ^ q = ∑ k ∈ Finset.range K, s (k + 1) := by
      rw [sum_pow_card]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hs_apply, hs_apply, neg_pow_card, ← pow_mul, pow_succ]
    have hgK1 : g < ((q ^ (K + 1) : ℕ) : ℤ) :=
      lt_of_lt_of_le hgK (Nat.cast_le.mpr (Nat.pow_le_pow_right hq1 (Nat.le_succ K)))
    have htele : y_lt ^ q - ∑ k ∈ Finset.range (K + 1), s k = z := by
      rw [hy_lt_pow, Finset.sum_range_succ' s K, sub_add_eq_sub_sub, sub_self, zero_sub, hs_apply,
        neg_neg, pow_zero, pow_one]
    rw [HahnSeries.coeff_sub, hy_split, add_pow_card, HahnSeries.coeff_add, hy_ge_pow_coeff,
      add_zero, ← hy_split, hs_coeff_eq_sum (K + 1) g hgK1, ← HahnSeries.coeff_sub, htele]

private lemma order_pow_card_sub_self_sub_one_nonpos {F : Type*} [Field F] [Finite F]
    (y : LaurentSeries F) :
    (y ^ Nat.card F - y - 1).order ≤ 0 := by
  set q := Nat.card F
  have hq2 : 1 < q := Finite.one_lt_card
  rcases lt_or_ge y.order 0 with hy_neg | hy_ord_nonneg
  · have hsub1 : (y ^ q - y).orderTop = ((q : ℤ) * y.order : ℤ) :=
      TauCeti.laurentSeries_orderTop_pow_sub_self_of_order_neg hq2 hy_neg
    have hlt : (y ^ q - y).orderTop < (1 : LaurentSeries F).orderTop := by
      rw [hsub1, HahnSeries.orderTop_one]
      exact WithTop.coe_lt_coe.mpr (by nlinarith)
    have hsub_ordTop : (y ^ q - y - 1).orderTop = (((q : ℤ) * y.order : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_sub hlt, hsub1]
    have hsub_ord := (ne_zero_and_order_eq_of_orderTop_eq_coe hsub_ordTop).2
    nlinarith
  · have hy_nonneg : (0 : WithTop ℤ) ≤ y.orderTop :=
      (nonneg_order_iff_nonneg_orderTop y).mp hy_ord_nonneg
    set u : LaurentSeries F := y - HahnSeries.C (y.coeff 0)
    have hu : (1 : WithTop ℤ) ≤ u.orderTop := one_le_orderTop_sub_C_coeff_zero hy_nonneg
    have hy_eq : y = HahnSeries.C (y.coeff 0) + u := (add_sub_cancel _ _).symm
    have hyq_sub : y ^ q - y = u ^ q - u := by
      rw [hy_eq, add_pow_card, C_pow_card]
      ring
    have huq : (1 : WithTop ℤ) ≤ (u ^ q).orderTop :=
      le_trans (by exact_mod_cast hq2.le) (natCast_le_orderTop_pow_of_one_le hu q)
    have hdiff : (1 : WithTop ℤ) ≤ (y ^ q - y).orderTop := by
      rw [hyq_sub]
      exact (le_min huq hu).trans HahnSeries.min_orderTop_le_orderTop_sub
    have hlt : (1 : LaurentSeries F).orderTop < (y ^ q - y).orderTop := by
      rw [HahnSeries.orderTop_one]
      exact (WithTop.coe_lt_coe.mpr zero_lt_one).trans_le hdiff
    have hsub_ordTop : (y ^ q - y - 1).orderTop = ((0 : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.orderTop_neg, neg_sub, HahnSeries.orderTop_sub hlt,
        HahnSeries.orderTop_one]
      rfl
    exact (ne_zero_and_order_eq_of_orderTop_eq_coe hsub_ordTop).2.le

/-- Anscombe–Koenigsmann parameter-free algebraic characterization of nonnegative valuation in
`LaurentSeries F` over any finite field `F`: `0 ≤ x.order` if and only if there exist
`c y w : LaurentSeries F` with `c ^ Nat.card F = c`, `w * (y ^ Nat.card F - y - 1) = 1`, and
`x = c + 1 + w`. -/
theorem nonneg_order_iff_exists_pow_card {F : Type*} [Field F] [Finite F]
    (x : LaurentSeries F) :
    0 ≤ x.order ↔
      ∃ c y w : LaurentSeries F,
        c ^ Nat.card F = c ∧ w * (y ^ Nat.card F - y - 1) = 1 ∧ x = c + 1 + w := by
  set q := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  constructor
  · -- Forward direction: decompose `x = c + m` (`c = C (x.coeff 0)`) and solve for `y` via Hensel.
    intro hx
    have hx_top : (0 : WithTop ℤ) ≤ x.orderTop :=
      (nonneg_order_iff_nonneg_orderTop x).mp hx
    let c : LaurentSeries F := HahnSeries.C (x.coeff 0)
    let m : LaurentSeries F := x - c
    have hc : c ^ q = c := C_pow_card (x.coeff 0)
    have hm : (1 : WithTop ℤ) ≤ m.orderTop := one_le_orderTop_sub_C_coeff_zero hx_top
    let w : LaurentSeries F := m - 1
    have hw_ordTop : w.orderTop = ((0 : ℤ) : WithTop ℤ) := by
      have hlt : (1 : LaurentSeries F).orderTop < m.orderTop := by
        rw [HahnSeries.orderTop_one]
        exact (WithTop.coe_lt_coe.mpr zero_lt_one).trans_le hm
      rw [show w = -(1 - m) by ring, HahnSeries.orderTop_neg, HahnSeries.orderTop_sub hlt,
        HahnSeries.orderTop_one]
      rfl
    obtain ⟨hw_ne, hw_ord⟩ := ne_zero_and_order_eq_of_orderTop_eq_coe hw_ordTop
    let z : LaurentSeries F := w⁻¹ + 1
    have hwz : w * z = m := by
      dsimp only [z, w]
      rw [mul_add, mul_inv_cancel₀ hw_ne, mul_one]
      ring
    have hz_ordTop : (1 : WithTop ℤ) ≤ z.orderTop := by
      by_cases hz0 : z = 0
      · rw [hz0, HahnSeries.orderTop_zero]
        exact le_top
      · have hm_ne : m ≠ 0 := by
          rw [← hwz]
          exact mul_ne_zero hw_ne hz0
        have hm_ord : 1 ≤ m.order := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hm_ne] at hm
          exact WithTop.coe_le_coe.mp hm
        have hz_ord : 1 ≤ z.order := by
          have hmul := HahnSeries.order_mul hw_ne hz0
          rw [hwz, hw_ord, zero_add] at hmul
          exact hmul ▸ hm_ord
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hz0]
        exact WithTop.coe_le_coe.mpr hz_ord
    obtain ⟨y, hy⟩ := exists_pow_card_sub_self_eq hz_ordTop
    refine ⟨c, y, w, hc, ?_, ?_⟩
    · rw [hy]
      dsimp only [z]
      rw [add_sub_cancel_right, mul_inv_cancel₀ hw_ne]
    · dsimp only [w, m]
      ring
  · -- Converse direction: `c ^ q = c` and `w (y ^ q - y - 1) = 1` force `0 ≤ c.order, w.order`.
    rintro ⟨c, y, w, hc, hw, rfl⟩
    have hc_ord : 0 ≤ c.order := by
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hpow : (c ^ q).order = (q : ℤ) * c.order := by
          rw [HahnSeries.order_pow, nsmul_eq_mul]
        rw [hc] at hpow
        have hzero : ((q : ℤ) - 1) * c.order = 0 := by linarith
        have hq_ne : (q : ℤ) - 1 ≠ 0 := by
          have : (2 : ℤ) ≤ q := by exact_mod_cast hq2
          omega
        exact ((mul_eq_zero.mp hzero).resolve_left hq_ne).ge
    have hc_top : (0 : WithTop ℤ) ≤ c.orderTop :=
      (nonneg_order_iff_nonneg_orderTop c).mp hc_ord
    have hw_ne : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
    have hy_ne : y ^ q - y - 1 ≠ 0 := right_ne_zero_of_mul_eq_one hw
    have hmul_ord : w.order + (y ^ q - y - 1).order = 0 := by
      have h1 := HahnSeries.order_mul hw_ne hy_ne
      rw [hw, HahnSeries.order_one] at h1
      exact h1.symm
    have hy_ord : (y ^ q - y - 1).order ≤ 0 := order_pow_card_sub_self_sub_one_nonpos y
    have hw_ord : 0 ≤ w.order := by linarith
    have hw_top : (0 : WithTop ℤ) ≤ w.orderTop :=
      (nonneg_order_iff_nonneg_orderTop w).mp hw_ord
    have hone_top : (0 : WithTop ℤ) ≤ (1 : LaurentSeries F).orderTop := by
      rw [HahnSeries.orderTop_one]
    have hc1_top : (0 : WithTop ℤ) ≤ (c + 1).orderTop :=
      (le_min hc_top hone_top).trans HahnSeries.min_orderTop_le_orderTop_add
    have hsum_top : (0 : WithTop ℤ) ≤ (c + 1 + w).orderTop :=
      (le_min hc1_top hw_top).trans HahnSeries.min_orderTop_le_orderTop_add
    exact (nonneg_order_iff_nonneg_orderTop (c + 1 + w)).mpr hsum_top

/-- Over any finite field `F`, a formal Laurent series `x : LaurentSeries F` lies in the image of
`F⟦X⟧` under `HahnSeries.ofPowerSeries ℤ F` if and only if there exist `c y w : LaurentSeries F`
satisfying `c ^ Nat.card F = c`, `w * (y ^ Nat.card F - y - 1) = 1`, and `x = c + 1 + w`. -/
theorem mem_range_ofPowerSeries_iff_exists_pow_card {F : Type*} [Field F] [Finite F]
    (x : LaurentSeries F) :
    x ∈ Set.range (HahnSeries.ofPowerSeries ℤ F) ↔
      ∃ c y w : LaurentSeries F,
        c ^ Nat.card F = c ∧ w * (y ^ Nat.card F - y - 1) = 1 ∧ x = c + 1 + w :=
  (mem_range_ofPowerSeries_iff_nonneg_order x).trans (nonneg_order_iff_exists_pow_card x)

/-- Over any finite field `F`, a formal Laurent series `x : LaurentSeries F` lies in the `X`-adic
valuation subring if and only if there exist `c y w : LaurentSeries F` satisfying
`c ^ Nat.card F = c`, `w * (y ^ Nat.card F - y - 1) = 1`, and `x = c + 1 + w`. -/
theorem mem_valuationSubring_iff_exists_pow_card {F : Type*} [Field F] [Finite F]
    (x : LaurentSeries F) :
    x ∈ (Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰).valuationSubring ↔
      ∃ c y w : LaurentSeries F,
        c ^ Nat.card F = c ∧ w * (y ^ Nat.card F - y - 1) = 1 ∧ x = c + 1 + w :=
  (mem_valuationSubring_iff_nonneg_order x).trans (nonneg_order_iff_exists_pow_card x)

end FiniteField

end LaurentSeries

namespace FirstOrder.Ring

open FirstOrder.Language

/-! ### 3. Parameter-Free Existential `Language.ring` Formula -/

private lemma realize_npowRec {R α : Type*} [Ring R] [CompatibleRing R] (q : ℕ)
    (t : Language.ring.Term α) (v : α → R) :
    Term.realize v (npowRec q t) = Term.realize v t ^ q := by
  induction q with
  | zero => simp [npowRec]
  | succ k ih =>
    rw [npowRec, realize_mul, ih, pow_succ]

/-- The Anscombe–Koenigsmann parameter-free existential `Language.ring` formula in one bounded
variable (`&0`), asserting `∃ c y w, c ^ q = c ∧ w * (y ^ q - y - 1) = 1 ∧ x = c + 1 + w`.
When `q = Nat.card F` for a finite field `F`, this formula defines `F⟦X⟧` inside
`LaurentSeries F`. -/
@[expose] def laurentValuationRingFormula (q : ℕ) : Language.ring.BoundedFormula Empty 1 :=
  ∃' ∃' ∃'
    ((npowRec q (&1) =' &1) ⊓
      ((&3 * (npowRec q (&2) + -&2 + -1)) =' 1) ⊓
      (&0 =' (&1 + 1 + &3)))

/-- Definitional equation for `FirstOrder.Ring.laurentValuationRingFormula`. -/
theorem laurentValuationRingFormula_def (q : ℕ) :
    laurentValuationRingFormula q =
      ∃' ∃' ∃'
        ((npowRec q (&1) =' &1) ⊓
          ((&3 * (npowRec q (&2) + -&2 + -1)) =' 1) ⊓
          (&0 =' (&1 + 1 + &3))) := by
  rfl

/-- `FirstOrder.Ring.laurentValuationRingFormula q` is an existential (`Σ₁`) first-order formula
in `FirstOrder.Language.ring`. -/
@[simp]
theorem isExistential_laurentValuationRingFormula (q : ℕ) :
    (laurentValuationRingFormula q).IsExistential := by
  rw [laurentValuationRingFormula_def]
  refine BoundedFormula.IsExistential.ex (BoundedFormula.IsExistential.ex
    (BoundedFormula.IsExistential.ex (BoundedFormula.IsQF.isExistential ?_)))
  exact ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
    (BoundedFormula.IsAtomic.equal _ _).isQF).inf
    (BoundedFormula.IsAtomic.equal _ _).isQF

/-- Semantic realization of `FirstOrder.Ring.laurentValuationRingFormula q` in any compatible
ring `R`. -/
theorem realize_laurentValuationRingFormula (R : Type*) [Ring R] [CompatibleRing R] (q : ℕ)
    (v : Empty → R) (xs : Fin 1 → R) :
    (laurentValuationRingFormula q).Realize v xs ↔
      ∃ c y w : R, c ^ q = c ∧ w * (y ^ q - y - 1) = 1 ∧ xs 0 = c + 1 + w := by
  rw [laurentValuationRingFormula_def]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_mul, realize_add, realize_neg, realize_one,
    realize_npowRec, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine exists_congr fun c ↦ exists_congr fun y ↦ exists_congr fun w ↦ ?_
  let tup : Fin 4 → R := Fin.snoc (Fin.snoc (Fin.snoc xs c) y) w
  have h0 : tup 0 = xs 0 := by
    change tup (Fin.castSucc (Fin.castSucc (Fin.castSucc 0))) = xs 0
    simp only [tup, Fin.snoc_castSucc]
  have h1 : tup 1 = c := by
    change tup (Fin.castSucc (Fin.castSucc (Fin.last 1))) = c
    simp only [tup, Fin.snoc_castSucc, Fin.snoc_last]
  have h2 : tup 2 = y := by
    change tup (Fin.castSucc (Fin.last 2)) = y
    simp only [tup, Fin.snoc_castSucc, Fin.snoc_last]
  have h3 : tup 3 = w := by
    change tup (Fin.last 3) = w
    simp only [tup, Fin.snoc_last]
  change (tup 1 ^ q = tup 1 ∧ tup 3 * (tup 2 ^ q + -tup 2 + -1) = 1) ∧
      tup 0 = tup 1 + 1 + tup 3 ↔ _
  rw [h0, h1, h2, h3, ← sub_eq_add_neg, ← sub_eq_add_neg, and_assoc]

/-- Over any finite field `F`, `laurentValuationRingFormula (Nat.card F)` defines the formal
power series subring `Set.range (HahnSeries.ofPowerSeries ℤ F)` inside `LaurentSeries F`. -/
@[simp]
theorem realize_laurentValuationRingFormula_iff (F : Type*) [Field F] [Finite F]
    [CompatibleRing (LaurentSeries F)] (x : LaurentSeries F) :
    (laurentValuationRingFormula (Nat.card F)).Realize Empty.elim ![x] ↔
      x ∈ Set.range (HahnSeries.ofPowerSeries ℤ F) := by
  rw [realize_laurentValuationRingFormula, Matrix.cons_val_zero,
    LaurentSeries.mem_range_ofPowerSeries_iff_exists_pow_card]

/-- Over any finite field `F`, `laurentValuationRingFormula (Nat.card F)` holds at
`x : LaurentSeries F` if and only if `0 ≤ x.order`. -/
theorem realize_laurentValuationRingFormula_iff_nonneg_order (F : Type*) [Field F] [Finite F]
    [CompatibleRing (LaurentSeries F)] (x : LaurentSeries F) :
    (laurentValuationRingFormula (Nat.card F)).Realize Empty.elim ![x] ↔ 0 ≤ x.order := by
  rw [realize_laurentValuationRingFormula_iff,
    LaurentSeries.mem_range_ofPowerSeries_iff_nonneg_order]

/-- Over any finite field `F`, `laurentValuationRingFormula (Nat.card F)` holds at
`x : LaurentSeries F` if and only if `x` belongs to the `X`-adic valuation subring. -/
theorem realize_laurentValuationRingFormula_iff_mem_valuationSubring (F : Type*) [Field F]
    [Finite F] [CompatibleRing (LaurentSeries F)] (x : LaurentSeries F) :
    (laurentValuationRingFormula (Nat.card F)).Realize Empty.elim ![x] ↔
      x ∈ (Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰).valuationSubring := by
  rw [realize_laurentValuationRingFormula_iff,
    LaurentSeries.mem_valuationSubring_iff_mem_range_ofPowerSeries]

/-- Realization equivalence for `laurentValuationRingFormula (Nat.card F)` on `LaurentSeries F`
equipped directly with its canonical `Language.ring` structure `compatibleRingOfRing`. -/
theorem realize_laurentValuationRingFormula_compatibleRingOfRing {F : Type*} [Field F]
    [Finite F] (x : LaurentSeries F) :
    @BoundedFormula.Realize Language.ring (LaurentSeries F)
      (compatibleRingOfRing (LaurentSeries F)).toStructure Empty 1
      (laurentValuationRingFormula (Nat.card F)) Empty.elim ![x] ↔
      x ∈ Set.range (HahnSeries.ofPowerSeries ℤ F) := by
  let _ : CompatibleRing (LaurentSeries F) := compatibleRingOfRing (LaurentSeries F)
  exact realize_laurentValuationRingFormula_iff F x

/-- Parameter-free existential definability of `F⟦X⟧` inside `LaurentSeries F` in
`FirstOrder.Language.ring` over any finite field `F` (Anscombe–Koenigsmann). -/
theorem exists_isExistential_laurentValuationRing (F : Type*) [Field F] [Finite F]
    [CompatibleRing (LaurentSeries F)] :
    ∃ φ : Language.ring.BoundedFormula Empty 1,
      φ.IsExistential ∧
        ∀ x : LaurentSeries F,
          φ.Realize Empty.elim ![x] ↔ x ∈ Set.range (HahnSeries.ofPowerSeries ℤ F) :=
  ⟨laurentValuationRingFormula (Nat.card F),
    isExistential_laurentValuationRingFormula (Nat.card F),
    realize_laurentValuationRingFormula_iff F⟩

/-- Parameter-free existential definability of `F⟦X⟧` inside `LaurentSeries F` with respect to
the canonical `compatibleRingOfRing` structure over any finite field `F`. -/
theorem exists_isExistential_laurentValuationRing_compatibleRingOfRing (F : Type*) [Field F]
    [Finite F] :
    ∃ φ : Language.ring.BoundedFormula Empty 1,
      φ.IsExistential ∧
        ∀ x : LaurentSeries F,
          @BoundedFormula.Realize Language.ring (LaurentSeries F)
            (compatibleRingOfRing (LaurentSeries F)).toStructure Empty 1 φ Empty.elim ![x] ↔
            x ∈ Set.range (HahnSeries.ofPowerSeries ℤ F) := by
  let _ : CompatibleRing (LaurentSeries F) := compatibleRingOfRing (LaurentSeries F)
  exact exists_isExistential_laurentValuationRing F

/-- Over any finite field `F`, the formal power series subring
`Set.range (HahnSeries.ofPowerSeries ℤ F)` is `∅`-definable (`Set.Definable₁`) in
`LaurentSeries F` over `FirstOrder.Language.ring`. -/
theorem definable₁_range_ofPowerSeries (F : Type*) [Field F] [Finite F]
    [CompatibleRing (LaurentSeries F)] :
    (∅ : Set (LaurentSeries F)).Definable₁ Language.ring
      (Set.range (HahnSeries.ofPowerSeries ℤ F)) := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  let q := Nat.card F
  let ψ : Language.ring.Formula (Fin 1) :=
    ∃' ∃' ∃'
      ((npowRec q (&0) =' &0) ⊓
        ((&2 * (npowRec q (&1) + -&1 + -1)) =' 1) ⊓
        (Term.var (Sum.inl 0) =' (&0 + 1 + &2)))
  refine ⟨ψ, ?_⟩
  ext xs
  simp only [Set.mem_ofPred_eq, Formula.Realize, ψ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_mul, realize_add,
    realize_neg, realize_one, realize_npowRec, Function.comp_apply, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, LaurentSeries.mem_range_ofPowerSeries_iff_exists_pow_card]
  refine exists_congr fun c ↦ exists_congr fun y ↦ exists_congr fun w ↦ ?_
  let tup : Fin 3 → LaurentSeries F := Fin.snoc (Fin.snoc (Fin.snoc default c) y) w
  have h0 : tup 0 = c := by
    change tup (Fin.castSucc (Fin.castSucc (Fin.last 0))) = c
    simp only [tup, Fin.snoc_castSucc, Fin.snoc_last]
  have h1 : tup 1 = y := by
    change tup (Fin.castSucc (Fin.last 1)) = y
    simp only [tup, Fin.snoc_castSucc, Fin.snoc_last]
  have h2 : tup 2 = w := by
    change tup (Fin.last 2) = w
    simp only [tup, Fin.snoc_last]
  change _ ↔ (tup 0 ^ q = tup 0 ∧ tup 2 * (tup 1 ^ q + -tup 1 + -1) = 1) ∧
      xs 0 = tup 0 + 1 + tup 2
  rw [h0, h1, h2, ← sub_eq_add_neg, ← sub_eq_add_neg, and_assoc]

/-- Over any finite field `F`, the `X`-adic valuation subring of `LaurentSeries F` is
`∅`-definable (`Set.Definable₁`) over `FirstOrder.Language.ring`. -/
theorem definable₁_laurentValuationSubring (F : Type*) [Field F] [Finite F]
    [CompatibleRing (LaurentSeries F)] :
    (∅ : Set (LaurentSeries F)).Definable₁ Language.ring
      ((Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰).valuationSubring : Set (LaurentSeries F)) := by
  have heq :
      ((Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰).valuationSubring : Set (LaurentSeries F)) =
        Set.range (HahnSeries.ofPowerSeries ℤ F) := by
    ext x
    exact LaurentSeries.mem_valuationSubring_iff_mem_range_ofPowerSeries x
  rw [heq]
  exact definable₁_range_ofPowerSeries F

/-! ### 4. Non-Vacuity and Sharpness Checks -/

/-- The uniformizer `X = HahnSeries.single 1 1` in `LaurentSeries F` realizes
`laurentValuationRingFormula (Nat.card F)` over every finite field `F`. -/
theorem realize_laurentValuationRingFormula_single_one (F : Type*) [Field F] [Finite F]
    [CompatibleRing (LaurentSeries F)] :
    (laurentValuationRingFormula (Nat.card F)).Realize Empty.elim
      ![(HahnSeries.single 1 1 : LaurentSeries F)] := by
  rw [realize_laurentValuationRingFormula_iff]
  exact ⟨PowerSeries.X, HahnSeries.ofPowerSeries_X⟩

/-- The inverse uniformizer `X⁻¹ = HahnSeries.single (-1) 1` in `LaurentSeries F` does not
realize `laurentValuationRingFormula (Nat.card F)` over any finite field `F`. -/
theorem not_realize_laurentValuationRingFormula_single_neg_one (F : Type*) [Field F] [Finite F]
    [CompatibleRing (LaurentSeries F)] :
    ¬ (laurentValuationRingFormula (Nat.card F)).Realize Empty.elim
      ![(HahnSeries.single (-1) 1 : LaurentSeries F)] := by
  rw [realize_laurentValuationRingFormula_iff_nonneg_order,
    HahnSeries.order_single one_ne_zero]
  omega

/-- Concrete non-vacuity check over `𝔽₂ = ZMod 2`: `X = HahnSeries.single 1 1` realizes
`laurentValuationRingFormula 2` under the canonical `Language.ring` structure. -/
theorem realize_laurentValuationRingFormula_single_one_zmod_two :
    @BoundedFormula.Realize Language.ring (LaurentSeries (ZMod 2))
      (compatibleRingOfRing (LaurentSeries (ZMod 2))).toStructure Empty 1
      (laurentValuationRingFormula 2) Empty.elim
      ![(HahnSeries.single 1 1 : LaurentSeries (ZMod 2))] := by
  let _ : CompatibleRing (LaurentSeries (ZMod 2)) :=
    compatibleRingOfRing (LaurentSeries (ZMod 2))
  have h := realize_laurentValuationRingFormula_single_one (ZMod 2)
  rwa [Nat.card_zmod 2] at h

/-- Concrete sharpness check over `𝔽₂ = ZMod 2`: `X⁻¹ = HahnSeries.single (-1) 1` does not
realize `laurentValuationRingFormula 2` under the canonical `Language.ring` structure. -/
theorem not_realize_laurentValuationRingFormula_single_neg_one_zmod_two :
    ¬ @BoundedFormula.Realize Language.ring (LaurentSeries (ZMod 2))
      (compatibleRingOfRing (LaurentSeries (ZMod 2))).toStructure Empty 1
      (laurentValuationRingFormula 2) Empty.elim
      ![(HahnSeries.single (-1) 1 : LaurentSeries (ZMod 2))] := by
  let _ : CompatibleRing (LaurentSeries (ZMod 2)) :=
    compatibleRingOfRing (LaurentSeries (ZMod 2))
  have h := not_realize_laurentValuationRingFormula_single_neg_one (ZMod 2)
  rwa [Nat.card_zmod 2] at h

end FirstOrder.Ring
