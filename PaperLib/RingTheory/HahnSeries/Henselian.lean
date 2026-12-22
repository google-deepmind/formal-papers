module

public import PaperLib.RingTheory.HahnSeries.ValuationSubring
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.RingTheory.Henselian

import TauCeti.RingTheory.Henselian.Factorization

/-!
# Transfinite Hensel's Lemma and Henselian Hahn Valuation Rings

For any linearly ordered cancellative additive commutative monoid `Γ` and any commutative ring `R`,
this module establishes Hensel's lemma for the pair `(nonnegSubring Γ R, posOrderIdeal Γ R)` via
transfinite cut-indexed Newton approximation without archimedean, Noetherian, or
countable-cofinality hypotheses on `Γ`, deduces the Henselian local ring characterization for
`nonnegSubring Γ R`, lifts coprime monic factorizations and `n`-th roots of principal units, and
constructs non-archimedean and non-Hausdorff separating witnesses:

- **Taylor perturbation and single-monomial Newton step**:
  `HahnSeries.eval_sub_mem_posOrderIdeal_of_mem_posOrderIdeal`,
  `HahnSeries.constantCoeffRingHom_eval_add_of_mem_posOrderIdeal`,
  `HahnSeries.isUnit_eval_derivative_add_of_mem_posOrderIdeal`, `HahnSeries.newtonStep`, and
  `HahnSeries.orderTop_eval_add_newtonStep_gt`.
- **Transfinite Hensel's lemma for `(nonnegSubring Γ R, posOrderIdeal Γ R)`**
  ( (a)):
  `HahnSeries.isUnit_quotientMk_posOrderIdeal_iff`,
  `HahnSeries.existsUnique_isRoot_and_sub_mem_posOrderIdeal`, and
  `HahnSeries.instHenselianRingNonnegSubring`.
- **Henselian local ring criterion** ( (b)):
  `HahnSeries.henselianLocalRing_nonnegSubring_iff`,
  `HahnSeries.instHenselianLocalRingNonnegSubring`, and
  `HahnSeries.henselianLocalRing_nonnegSubring_of_field`.
- **Coprime monic factorizations and `n`-th roots of principal units**
  ( (c)):
  `HahnSeries.existsUnique_monic_mul_eq_of_map_constantCoeffRingHom`,
  `HahnSeries.exists_monic_mul_eq_of_map_constantCoeffRingHom`,
  `HahnSeries.existsUnique_pow_eq_and_sub_one_mem_posOrderIdeal`, and
  `HahnSeries.existsUnique_pow_eq_of_orderTop_sub_one_pos`.
- **Non-archimedean and non-adic-separation witnesses** ( (b)):
  rank-2 lexicographic powers on `Lex (ℤ × ℤ)`
  (`HahnSeries.henselianLocalRing_nonnegSubring_lex_int_rat`,
  `HahnSeries.orderTop_single_lex_zero_one_pow_lt`) and idempotence / failure of `IsHausdorff` for
  `posOrderIdeal ℚ ℚ` (`HahnSeries.posOrderIdeal_rat_rat_sq`,
  `HahnSeries.iInf_posOrderIdeal_rat_rat_pow`, `HahnSeries.not_isHausdorff_posOrderIdeal_rat_rat`).

## Main declarations

- `HahnSeries.eval_sub_mem_posOrderIdeal_of_mem_posOrderIdeal`,
  `HahnSeries.isUnit_eval_derivative_add_of_mem_posOrderIdeal`, `HahnSeries.newtonStep`,
  `HahnSeries.orderTop_eval_add_newtonStep_gt`
- `HahnSeries.isUnit_quotientMk_posOrderIdeal_iff`,
  `HahnSeries.existsUnique_isRoot_and_sub_mem_posOrderIdeal`,
  `HahnSeries.instHenselianRingNonnegSubring`
- `HahnSeries.henselianLocalRing_nonnegSubring_iff`,
  `HahnSeries.instHenselianLocalRingNonnegSubring`,
  `HahnSeries.henselianLocalRing_nonnegSubring_of_field`
- `HahnSeries.existsUnique_monic_mul_eq_of_map_constantCoeffRingHom`,
  `HahnSeries.exists_monic_mul_eq_of_map_constantCoeffRingHom`,
  `HahnSeries.existsUnique_pow_eq_and_sub_one_mem_posOrderIdeal`,
  `HahnSeries.existsUnique_pow_eq_of_orderTop_sub_one_pos`
- `HahnSeries.henselianLocalRing_nonnegSubring_lex_int_rat`,
  `HahnSeries.orderTop_single_lex_zero_one_pow_lt`, `HahnSeries.posOrderIdeal_rat_rat_sq`,
  `HahnSeries.iInf_posOrderIdeal_rat_rat_pow`, `HahnSeries.not_isHausdorff_posOrderIdeal_rat_rat`
-/

@[expose] public section

open Polynomial

namespace HahnSeries

section OrderTopHelper

variable {Γ R : Type*} [Zero Γ] [LinearOrder Γ] [Zero R]

private lemma orderTop_gt_of_forall_le {x : R⟦Γ⟧} {g : Γ} (h : ∀ j ≤ g, x.coeff j = 0) :
    (g : WithTop Γ) < x.orderTop := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [orderTop_zero]
    exact WithTop.coe_lt_top g
  · rw [← order_eq_orderTop_of_ne_zero hx, WithTop.coe_lt_coe]
    by_contra hle
    exact (coeff_order_eq_zero.not.mpr hx) (h x.order (le_of_not_gt hle))

end OrderTopHelper

section NewtonStepAndPair

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]

/-- Perturbing the evaluation point of `P : (nonnegSubring Γ R)[X]` by any `y ∈ posOrderIdeal Γ R`
preserves the constant coefficient of `P.eval`. -/
theorem constantCoeffRingHom_eval_add_of_mem_posOrderIdeal (P : (nonnegSubring Γ R)[X])
    (a₀ : nonnegSubring Γ R) {y : nonnegSubring Γ R} (hy : y ∈ posOrderIdeal Γ R) :
    constantCoeffRingHom Γ R (P.eval (a₀ + y)) = constantCoeffRingHom Γ R (P.eval a₀) := by
  have hy0 : constantCoeffRingHom Γ R y = 0 := by
    rw [constantCoeffRingHom_apply]
    exact mem_posOrderIdeal_iff.mp hy
  rw [← eval_map_apply, ← eval_map_apply, map_add, hy0, add_zero]

/-- For `P : (nonnegSubring Γ R)[X]` and `y ∈ posOrderIdeal Γ R`, `P.eval (a₀ + y) - P.eval a₀`
lies in `posOrderIdeal Γ R`. -/
theorem eval_sub_mem_posOrderIdeal_of_mem_posOrderIdeal (P : (nonnegSubring Γ R)[X])
    (a₀ : nonnegSubring Γ R) {y : nonnegSubring Γ R} (hy : y ∈ posOrderIdeal Γ R) :
    P.eval (a₀ + y) - P.eval a₀ ∈ posOrderIdeal Γ R := by
  rw [mem_posOrderIdeal_iff, ← constantCoeffRingHom_apply, map_sub,
    constantCoeffRingHom_eval_add_of_mem_posOrderIdeal P a₀ hy, sub_self]

/-- Uniform derivative invertibility along perturbations in `posOrderIdeal Γ R`: for every
`y ∈ posOrderIdeal Γ R`, `P.derivative.eval (a₀ + y)` is a unit in `nonnegSubring Γ R` if and only
if `P.derivative.eval a₀` is a unit in `nonnegSubring Γ R`. -/
theorem isUnit_eval_derivative_add_of_mem_posOrderIdeal (P : (nonnegSubring Γ R)[X])
    (a₀ : nonnegSubring Γ R) {y : nonnegSubring Γ R} (hy : y ∈ posOrderIdeal Γ R) :
    IsUnit (P.derivative.eval (a₀ + y)) ↔ IsUnit (P.derivative.eval a₀) := by
  rw [isUnit_nonnegSubring_iff, isUnit_nonnegSubring_iff,
    constantCoeffRingHom_eval_add_of_mem_posOrderIdeal P.derivative a₀ hy]

/-- If `P.eval a₀ ∈ posOrderIdeal Γ R` and `y ∈ posOrderIdeal Γ R`, then `P.eval (a₀ + y)` also
lies in `posOrderIdeal Γ R`. -/
theorem eval_add_mem_posOrderIdeal_of_mem_posOrderIdeal {P : (nonnegSubring Γ R)[X]}
    {a₀ y : nonnegSubring Γ R} (hP0 : P.eval a₀ ∈ posOrderIdeal Γ R)
    (hy : y ∈ posOrderIdeal Γ R) : P.eval (a₀ + y) ∈ posOrderIdeal Γ R := by
  have hsub := eval_sub_mem_posOrderIdeal_of_mem_posOrderIdeal P a₀ hy
  simpa using add_mem hsub hP0

/-- If `P.eval a₀ ∈ posOrderIdeal Γ R`, `y ∈ posOrderIdeal Γ R`, and
`((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧) ≠ 0`, then its minimum support exponent is strictly
positive. -/
theorem order_eval_add_pos_of_ne_zero {P : (nonnegSubring Γ R)[X]} {a₀ y : nonnegSubring Γ R}
    (hP0 : P.eval a₀ ∈ posOrderIdeal Γ R) (hy : y ∈ posOrderIdeal Γ R)
    (hP : ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧) ≠ 0) :
    0 < ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧).order := by
  have hmem := eval_add_mem_posOrderIdeal_of_mem_posOrderIdeal hP0 hy
  have hpos : 0 < ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧).orderTop :=
    mem_posOrderIdeal_iff_orderTop_pos.mp hmem
  rwa [← order_eq_orderTop_of_ne_zero hP, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hpos

/-- Single-monomial Newton step `δ = single g (-c * r)` in `nonnegSubring Γ R` for a polynomial
`P : (nonnegSubring Γ R)[X]` at `z : nonnegSubring Γ R` using inverse derivative scalar `c : R`,
where `g = ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).order` and
`r = ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).leadingCoeff`. -/
noncomputable def newtonStep (P : (nonnegSubring Γ R)[X]) (z : nonnegSubring Γ R) (c : R) :
    nonnegSubring Γ R :=
  ⟨single ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).order
      (-c * ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).leadingCoeff),
    single_mem_nonnegSubring (zero_le_orderTop_iff.mp (mem_nonnegSubring_iff.mp
        (P.eval z).property)) _⟩

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def (P : (nonnegSubring Γ R)[X]) (z : nonnegSubring Γ R) (c : R) :
    newtonStep P z c =
      ⟨single ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).order
          (-c * ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).leadingCoeff),
        (newtonStep P z c).property⟩ := rfl

/-- Underlying Hahn series of `newtonStep P z c`. -/
@[simp, grind =] theorem coe_newtonStep (P : (nonnegSubring Γ R)[X]) (z : nonnegSubring Γ R)
    (c : R) :
    ((newtonStep P z c : nonnegSubring Γ R) : R⟦Γ⟧) =
      single ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).order
        (-c * ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).leadingCoeff) := rfl

/-- When `P.eval a₀ ∈ posOrderIdeal Γ R` and `y ∈ posOrderIdeal Γ R`, the Newton correction
`newtonStep P (a₀ + y) c` lies in `posOrderIdeal Γ R`. -/
theorem newtonStep_mem_posOrderIdeal {P : (nonnegSubring Γ R)[X]} {a₀ y : nonnegSubring Γ R}
    (hP0 : P.eval a₀ ∈ posOrderIdeal Γ R) (hy : y ∈ posOrderIdeal Γ R) (c : R) :
    newtonStep P (a₀ + y) c ∈ posOrderIdeal Γ R := by
  by_cases hP : ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧) = 0
  · rw [mem_posOrderIdeal_iff, coe_newtonStep, hP, leadingCoeff_zero, mul_zero, single_eq_zero,
      coeff_zero]
  · have hg : 0 < ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧).order :=
      order_eval_add_pos_of_ne_zero hP0 hy hP
    rw [mem_posOrderIdeal_iff, coe_newtonStep, coeff_single_of_ne hg.ne]

/-- Under `P.eval a₀ ∈ posOrderIdeal Γ R` and `y ∈ posOrderIdeal Γ R`, `newtonStep P (a₀ + y) c`
has strictly positive `orderTop`. -/
theorem orderTop_newtonStep_pos {P : (nonnegSubring Γ R)[X]} {a₀ y : nonnegSubring Γ R}
    (hP0 : P.eval a₀ ∈ posOrderIdeal Γ R) (hy : y ∈ posOrderIdeal Γ R) (c : R) :
    0 < ((newtonStep P (a₀ + y) c : nonnegSubring Γ R) : R⟦Γ⟧).orderTop :=
  mem_posOrderIdeal_iff_orderTop_pos.mp (newtonStep_mem_posOrderIdeal hP0 hy c)

/-- Adding `newtonStep P (a₀ + y) c` leaves all coefficients at exponents `h < g` unchanged, where
`g = ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧).order`. -/
theorem coeff_add_newtonStep_of_lt (P : (nonnegSubring Γ R)[X]) (a₀ y : nonnegSubring Γ R) (c : R)
    {h : Γ} (hh : h < ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧).order) :
    ((y + newtonStep P (a₀ + y) c : nonnegSubring Γ R) : R⟦Γ⟧).coeff h = (y : R⟦Γ⟧).coeff h := by
  rw [Subring.coe_add, coeff_add, coe_newtonStep, coeff_single_of_ne hh.ne, add_zero]

/-- **Single-monomial Newton step.** Let `P : (nonnegSubring Γ R)[X]`, `a₀, y : nonnegSubring Γ R`
with `P.eval a₀ ∈ posOrderIdeal Γ R`, `y ∈ posOrderIdeal Γ R`, and
`constantCoeffRingHom Γ R (P.derivative.eval a₀) * c = 1`. If
`((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧) ≠ 0`, then `newtonStep P (a₀ + y) c` strictly
increases the residual Hahn order. -/
theorem orderTop_eval_add_newtonStep_gt {P : (nonnegSubring Γ R)[X]} {a₀ y : nonnegSubring Γ R}
    (hP0 : P.eval a₀ ∈ posOrderIdeal Γ R) (hy : y ∈ posOrderIdeal Γ R) {c : R}
    (hc : constantCoeffRingHom Γ R (P.derivative.eval a₀) * c = 1)
    (hP : ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧) ≠ 0) :
    (((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧).order : WithTop Γ) <
      ((P.eval (a₀ + (y + newtonStep P (a₀ + y) c)) : nonnegSubring Γ R) : R⟦Γ⟧).orderTop := by
  set z := a₀ + y
  set g : Γ := ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).order
  set r : R := ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧).leadingCoeff
  set δ := newtonStep P z c
  have hg_pos : 0 < g := order_eval_add_pos_of_ne_zero hP0 hy hP
  have hδ_ord : (g : WithTop Γ) ≤ (δ : R⟦Γ⟧).orderTop := by
    rw [coe_newtonStep]
    exact orderTop_single_le
  obtain ⟨Q, hQ⟩ := exists_mul_sq_add_linear_part_eq_eval_add P z δ
  have h_assoc : a₀ + (y + δ) = z + δ := (add_assoc a₀ y δ).symm
  rw [h_assoc, ← hQ]
  set d₀ : R := constantCoeffRingHom Γ R (P.derivative.eval a₀)
  set m : nonnegSubring Γ R := P.derivative.eval z - nonnegC Γ R d₀
  have hm_mem : m ∈ posOrderIdeal Γ R := by
    have hd : d₀ = constantCoeffRingHom Γ R (P.derivative.eval z) :=
      (constantCoeffRingHom_eval_add_of_mem_posOrderIdeal P.derivative a₀ hy).symm
    rw [show m = P.derivative.eval z - nonnegC Γ R d₀ from rfl, hd]
    exact sub_nonnegC_mem_posOrderIdeal (P.derivative.eval z)
  have hm_ord : 0 < (m : R⟦Γ⟧).orderTop := mem_posOrderIdeal_iff_orderTop_pos.mp hm_mem
  have hm_eq : P.derivative.eval z = nonnegC Γ R d₀ + m := (add_sub_cancel _ _).symm
  have h2g : (g : WithTop Γ) < ((g + g : Γ) : WithTop Γ) :=
    WithTop.coe_lt_coe.mpr (lt_add_of_pos_right g hg_pos)
  have h_sq_ord : (g : WithTop Γ) < ((Q * δ ^ 2 : nonnegSubring Γ R) : R⟦Γ⟧).orderTop := by
    have hQ0 : (0 : WithTop Γ) ≤ (Q : R⟦Γ⟧).orderTop := mem_nonnegSubring_iff.mp Q.property
    have hδ2 : ((g + g : Γ) : WithTop Γ) ≤ ((δ ^ 2 : nonnegSubring Γ R) : R⟦Γ⟧).orderTop := by
      rw [Subring.coe_pow, sq]
      exact (WithTop.coe_add g g ▸ add_le_add hδ_ord hδ_ord).trans orderTop_add_le_mul
    calc (g : WithTop Γ) < ((g + g : Γ) : WithTop Γ) := h2g
      _ = 0 + ((g + g : Γ) : WithTop Γ) := (zero_add _).symm
      _ ≤ (Q : R⟦Γ⟧).orderTop + ((δ ^ 2 : nonnegSubring Γ R) : R⟦Γ⟧).orderTop :=
        add_le_add hQ0 hδ2
      _ ≤ ((Q * δ ^ 2 : nonnegSubring Γ R) : R⟦Γ⟧).orderTop := orderTop_add_le_mul
  have hmδ_ord : (g : WithTop Γ) < ((m * δ : nonnegSubring Γ R) : R⟦Γ⟧).orderTop := by
    have hlt : (g : WithTop Γ) < (m : R⟦Γ⟧).orderTop + (g : WithTop Γ) := by
      rcases eq_or_ne (m : R⟦Γ⟧) 0 with hm0 | hm0
      · simp [hm0]
      · rw [← order_eq_orderTop_of_ne_zero hm0, ← WithTop.coe_add, WithTop.coe_lt_coe]
        have hm_pos : 0 < (m : R⟦Γ⟧).order := by
          rwa [← order_eq_orderTop_of_ne_zero hm0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hm_ord
        exact lt_add_of_pos_left g hm_pos
    exact hlt.trans_le ((add_le_add_right hδ_ord (m : R⟦Γ⟧).orderTop).trans orderTop_add_le_mul)
  have hcδ_eq : ((nonnegC Γ R d₀ * δ : nonnegSubring Γ R) : R⟦Γ⟧) = single g (-r) := by
    rw [Subring.coe_mul, coe_nonnegC, coe_newtonStep, C_apply, single_mul_single, zero_add]
    congr 1
    calc d₀ * (-c * r) = -(d₀ * c) * r := by ring
      _ = -1 * r := by rw [hc]
      _ = -r := neg_one_mul r
  refine orderTop_gt_of_forall_le fun h hh ↦ ?_
  have hexp : ((Q * δ ^ 2 + P.derivative.eval z * δ + P.eval z : nonnegSubring Γ R) : R⟦Γ⟧) =
      ((Q * δ ^ 2 : nonnegSubring Γ R) : R⟦Γ⟧) + single g (-r) +
        ((m * δ : nonnegSubring Γ R) : R⟦Γ⟧) + ((P.eval z : nonnegSubring Γ R) : R⟦Γ⟧) := by
    rw [hm_eq, add_mul, Subring.coe_add, Subring.coe_add, Subring.coe_add, hcδ_eq]
    ring
  rw [hexp, coeff_add, coeff_add, coeff_add]
  have hQδ_zero : ((Q * δ ^ 2 : nonnegSubring Γ R) : R⟦Γ⟧).coeff h = 0 :=
    coeff_eq_zero_of_lt_orderTop ((WithTop.coe_le_coe.mpr hh).trans_lt h_sq_ord)
  have hmδ_zero : ((m * δ : nonnegSubring Γ R) : R⟦Γ⟧).coeff h = 0 :=
    coeff_eq_zero_of_lt_orderTop ((WithTop.coe_le_coe.mpr hh).trans_lt hmδ_ord)
  rw [hQδ_zero, hmδ_zero, zero_add, add_zero]
  rcases lt_or_eq_of_le hh with hlt | rfl
  · rw [coeff_single_of_ne hlt.ne, coeff_eq_zero_of_lt_order hlt, add_zero]
  · rw [coeff_single_same, ← leadingCoeff_eq, neg_add_cancel]

/-- Perturbation of `P.eval` above an exponent cut `g`: if `y₂` and `y₁` agree at all exponents
`≤ g`, then `P.eval (a₀ + y₂)` and `P.eval (a₀ + y₁)` have equal coefficient at `g`. -/
private lemma coeff_eval_add_eq_of_forall_le_coeff_eq (P : (nonnegSubring Γ R)[X])
    (a₀ y₁ y₂ : nonnegSubring Γ R) {g : Γ}
    (h : ∀ j ≤ g, (y₂ : R⟦Γ⟧).coeff j = (y₁ : R⟦Γ⟧).coeff j) :
    ((P.eval (a₀ + y₂) : nonnegSubring Γ R) : R⟦Γ⟧).coeff g =
      ((P.eval (a₀ + y₁) : nonnegSubring Γ R) : R⟦Γ⟧).coeff g := by
  set η : nonnegSubring Γ R := y₂ - y₁
  have hη_ord : (g : WithTop Γ) < (η : R⟦Γ⟧).orderTop := by
    refine orderTop_gt_of_forall_le fun j hj ↦ ?_
    rw [AddSubgroupClass.coe_sub, coeff_sub, h j hj, sub_self]
  have hy₂ : a₀ + y₂ = (a₀ + y₁) + η := by
    change a₀ + y₂ = a₀ + y₁ + (y₂ - y₁)
    ring
  obtain ⟨Q, hQ⟩ := exists_mul_sq_add_linear_part_eq_eval_add P (a₀ + y₁) η
  set R₁ : nonnegSubring Γ R := Q * η + P.derivative.eval (a₀ + y₁)
  have hdiff : P.eval (a₀ + y₂) = R₁ * η + P.eval (a₀ + y₁) := by
    rw [hy₂, ← hQ]
    ring
  have hR₁_ord : (g : WithTop Γ) < ((R₁ * η : nonnegSubring Γ R) : R⟦Γ⟧).orderTop := by
    have h0 : (0 : WithTop Γ) ≤ (R₁ : R⟦Γ⟧).orderTop := mem_nonnegSubring_iff.mp R₁.property
    calc (g : WithTop Γ) < 0 + (η : R⟦Γ⟧).orderTop := by rwa [zero_add]
      _ ≤ (R₁ : R⟦Γ⟧).orderTop + (η : R⟦Γ⟧).orderTop := add_le_add_left h0 _
      _ ≤ ((R₁ * η : nonnegSubring Γ R) : R⟦Γ⟧).orderTop := orderTop_add_le_mul
  rw [hdiff, Subring.coe_add, coeff_add, coeff_eq_zero_of_lt_orderTop hR₁_ord, zero_add]

/-- Downward-closed Newton approximation cuts for `P` around `a₀` inside `{g : Γ | 0 < g}`. -/
private structure NewtonCut (P : (nonnegSubring Γ R)[X]) (a₀ : nonnegSubring Γ R) where
  cut : Set Γ
  y : nonnegSubring Γ R
  cut_pos : ∀ ⦃g : Γ⦄, g ∈ cut → 0 < g
  cut_down : ∀ ⦃g h : Γ⦄, 0 < g → g ≤ h → h ∈ cut → g ∈ cut
  y_mem : y ∈ posOrderIdeal Γ R
  supp_sub : (y : R⟦Γ⟧).support ⊆ cut
  eval_zero : ∀ ⦃g : Γ⦄, g ∈ cut → ((P.eval (a₀ + y) : nonnegSubring Γ R) : R⟦Γ⟧).coeff g = 0

private lemma NewtonCut.ext {P : (nonnegSubring Γ R)[X]} {a₀ : nonnegSubring Γ R}
    {s₁ s₂ : NewtonCut P a₀} (h_cut : s₁.cut = s₂.cut) (h_y : s₁.y = s₂.y) : s₁ = s₂ := by
  cases s₁
  cases s₂
  cases h_cut
  cases h_y
  rfl

private instance instPartialOrderNewtonCut (P : (nonnegSubring Γ R)[X]) (a₀ : nonnegSubring Γ R) :
    PartialOrder (NewtonCut P a₀) where
  le s₁ s₂ := s₁.cut ⊆ s₂.cut ∧ ∀ g ∈ s₁.cut, (s₂.y : R⟦Γ⟧).coeff g = (s₁.y : R⟦Γ⟧).coeff g
  le_refl _ := ⟨Set.Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun g hg ↦ (h₂₃.2 g (h₁₂.1 hg)).trans (h₁₂.2 g hg)⟩
  le_antisymm s₁ s₂ h₁₂ h₂₁ := by
    have hI : s₁.cut = s₂.cut := Set.Subset.antisymm h₁₂.1 h₂₁.1
    refine NewtonCut.ext hI (Subtype.ext (HahnSeries.ext (funext fun g ↦ ?_)))
    by_cases hg : g ∈ s₁.cut
    · exact (h₁₂.2 g hg).symm
    · have h1 : (s₁.y : R⟦Γ⟧).coeff g = 0 := by
        by_contra hne
        exact hg (s₁.supp_sub ((mem_support _ _).mpr hne))
      have h2 : (s₂.y : R⟦Γ⟧).coeff g = 0 := by
        by_contra hne
        exact hg (hI ▸ s₂.supp_sub ((mem_support _ _).mpr hne))
      rw [h1, h2]

/-- Uniqueness of Henselian lifts in `nonnegSubring Γ R` modulo `posOrderIdeal Γ R`. -/
theorem eq_of_isRoot_of_sub_mem_posOrderIdeal {P : (nonnegSubring Γ R)[X]}
    {a₀ a b : nonnegSubring Γ R}
    (hP' : IsUnit (constantCoeffRingHom Γ R (P.derivative.eval a₀)))
    (ha_root : P.IsRoot a) (hb_root : P.IsRoot b)
    (ha_mem : a - a₀ ∈ posOrderIdeal Γ R) (hb_mem : b - a₀ ∈ posOrderIdeal Γ R) :
    a = b := by
  have hΔ_mem : b - a ∈ posOrderIdeal Γ R :=
    sub_sub_sub_cancel_right b a a₀ ▸ sub_mem hb_mem ha_mem
  obtain ⟨H, hH⟩ := exists_mul_sq_add_linear_part_eq_eval_add P a (b - a)
  have ha0 : P.eval a = 0 := ha_root
  have hb0 : P.eval b = 0 := hb_root
  rw [add_sub_cancel, ha0, hb0, add_zero, sq, ← mul_assoc, ← add_mul] at hH
  have ha_add : a = a₀ + (a - a₀) := (add_sub_cancel a₀ a).symm
  have hu_der : IsUnit (P.derivative.eval a) := by
    rw [ha_add, isUnit_eval_derivative_add_of_mem_posOrderIdeal P a₀ ha_mem,
      isUnit_nonnegSubring_iff]
    exact hP'
  have hu_sum : IsUnit (H * (b - a) + P.derivative.eval a) := by
    rw [isUnit_nonnegSubring_iff, map_add]
    have hHΔ : constantCoeffRingHom Γ R (H * (b - a)) = 0 := by
      rw [constantCoeffRingHom_apply]
      exact mem_posOrderIdeal_iff.mp (Ideal.mul_mem_left _ H hΔ_mem)
    rw [hHΔ, zero_add]
    exact isUnit_nonnegSubring_iff.mp hu_der
  let u_sum := hu_sum.unit
  have hu_eq : (u_sum : nonnegSubring Γ R) = H * (b - a) + P.derivative.eval a :=
    IsUnit.unit_spec hu_sum
  have hΔ0 : b - a = 0 := by
    calc b - a = ↑u_sum⁻¹ * ((u_sum : nonnegSubring Γ R) * (b - a)) := by
          rw [Units.inv_mul_cancel_left]
      _ = ↑u_sum⁻¹ * 0 := by rw [hu_eq, hH]
      _ = 0 := mul_zero _
  exact (sub_eq_zero.mp hΔ0).symm

/-- For any element `x : nonnegSubring Γ R`, its residue modulo `posOrderIdeal Γ R` is a unit if
and only if `constantCoeffRingHom Γ R x` is a unit of `R`. -/
theorem isUnit_quotientMk_posOrderIdeal_iff {x : nonnegSubring Γ R} :
    IsUnit (Ideal.Quotient.mk (posOrderIdeal Γ R) x) ↔
      IsUnit (constantCoeffRingHom Γ R x) := by
  let e := quotientPosOrderIdealRingEquiv Γ R
  have h_eq : constantCoeffRingHom Γ R x = e (Ideal.Quotient.mk (posOrderIdeal Γ R) x) := by
    rw [quotientPosOrderIdealRingEquiv_mk, constantCoeffRingHom_apply]
  rw [h_eq]
  refine ⟨e.toRingHom.isUnit_map, fun hu ↦ ?_⟩
  have hsymm : IsUnit (e.symm (e (Ideal.Quotient.mk (posOrderIdeal Γ R) x))) :=
    e.symm.toRingHom.isUnit_map hu
  rwa [e.symm_apply_apply] at hsymm

/-- **Transfinite Hensel's Lemma for `(nonnegSubring Γ R, posOrderIdeal Γ R)`.** For any
polynomial `P : (nonnegSubring Γ R)[X]` (not necessarily monic) and any `a₀ : nonnegSubring Γ R`
with `P.eval a₀ ∈ posOrderIdeal Γ R` and `IsUnit (constantCoeffRingHom Γ R (P.derivative.eval a₀))`,
there exists a unique root `a : nonnegSubring Γ R` of `P` satisfying
`a - a₀ ∈ posOrderIdeal Γ R`. -/
theorem existsUnique_isRoot_and_sub_mem_posOrderIdeal {P : (nonnegSubring Γ R)[X]}
    {a₀ : nonnegSubring Γ R} (hP0 : P.eval a₀ ∈ posOrderIdeal Γ R)
    (hP' : IsUnit (constantCoeffRingHom Γ R (P.derivative.eval a₀))) :
    ∃! a : nonnegSubring Γ R, P.IsRoot a ∧ a - a₀ ∈ posOrderIdeal Γ R := by
  classical
  have hex : ∃ m : NewtonCut P a₀, IsMax m := by
    refine zorn_le fun C hC ↦ ?_
    by_cases hC_empty : C.Nonempty
    · let Istar : Set Γ := ⋃ s ∈ C, s.cut
      have hI_pos : ∀ ⦃g : Γ⦄, g ∈ Istar → 0 < g := by
        intro g hg
        obtain ⟨s, _, hgs⟩ := Set.mem_iUnion₂.mp hg
        exact s.cut_pos hgs
      have hI_down : ∀ ⦃g h : Γ⦄, 0 < g → g ≤ h → h ∈ Istar → g ∈ Istar := by
        intro g h hg hgh hh
        obtain ⟨s, hsC, hhs⟩ := Set.mem_iUnion₂.mp hh
        exact Set.mem_iUnion₂.mpr ⟨s, hsC, s.cut_down hg hgh hhs⟩
      let f : Γ → R := fun g ↦
        if hg : g ∈ Istar then
          ((Classical.choose (Set.mem_iUnion₂.mp hg)).y : R⟦Γ⟧).coeff g
        else 0
      have hf_eq : ∀ s ∈ C, ∀ g ∈ s.cut, f g = (s.y : R⟦Γ⟧).coeff g := by
        intro s hsC g hgs
        have hg : g ∈ Istar := Set.mem_iUnion₂.mpr ⟨s, hsC, hgs⟩
        simp only [f, hg, ↓reduceDIte]
        let s₀ := Classical.choose (Set.mem_iUnion₂.mp hg)
        obtain ⟨hs₀C, hg_s₀⟩ : ∃ _ : s₀ ∈ C, g ∈ s₀.cut :=
          Classical.choose_spec (Set.mem_iUnion₂.mp hg)
        rcases eq_or_ne s₀ s with rfl | hne
        · rfl
        · rcases hC hs₀C hsC hne with hle | hge
          · exact (hle.2 g hg_s₀).symm
          · exact hge.2 g hgs
      have hf_supp : Function.support f ⊆ Istar := by
        intro g hg
        by_contra hnot
        have hf0 : f g = 0 := by simp [f, hnot]
        exact hg hf0
      have hf_pwo : (Function.support f).IsPWO := by
        rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
        intro seq hanti hmem
        have hg₀_mem : seq 0 ∈ Istar := hf_supp (hmem 0)
        obtain ⟨s₀, hs₀C, hg₀s⟩ := Set.mem_iUnion₂.mp hg₀_mem
        have hseq_in_s₀ : ∀ n : ℕ, seq n ∈ (s₀.y : R⟦Γ⟧).support := by
          intro n
          have hn_pos : 0 < seq n := hI_pos (hf_supp (hmem n))
          have hn_le : seq n ≤ seq 0 := by
            rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
            · rw [← h0]
            · exact (hanti hpos).le
          have hn_cut : seq n ∈ s₀.cut := s₀.cut_down hn_pos hn_le hg₀s
          rw [mem_support, ← hf_eq s₀ hs₀C (seq n) hn_cut]
          exact hmem n
        exact (Set.isWF_iff_no_descending_seq.mp (s₀.y : R⟦Γ⟧).isWF_support) seq hanti hseq_in_s₀
      let ystar_raw : R⟦Γ⟧ := ⟨f, hf_pwo⟩
      have hystar_nonneg : ystar_raw ∈ nonnegSubring Γ R := by
        rw [mem_nonnegSubring_iff_support]
        intro g hg
        rw [support_mk] at hg
        exact (hI_pos (hf_supp hg)).le
      let ystar : nonnegSubring Γ R := ⟨ystar_raw, hystar_nonneg⟩
      have hystar_pos : ystar ∈ posOrderIdeal Γ R := by
        rw [mem_posOrderIdeal_iff_support]
        intro g hg
        rw [support_mk] at hg
        exact hI_pos (hf_supp hg)
      have hystar_eval : ∀ ⦃g : Γ⦄, g ∈ Istar →
          ((P.eval (a₀ + ystar) : nonnegSubring Γ R) : R⟦Γ⟧).coeff g = 0 := by
        intro g hg
        obtain ⟨s, hsC, hgs⟩ := Set.mem_iUnion₂.mp hg
        have hle_eq : ∀ j ≤ g, (ystar : R⟦Γ⟧).coeff j = (s.y : R⟦Γ⟧).coeff j := by
          intro j hj
          by_cases hj0 : 0 < j
          · exact hf_eq s hsC j (s.cut_down hj0 hj hgs)
          · have hj_le0 : j ≤ 0 := le_of_not_gt hj0
            have h1 : (ystar : R⟦Γ⟧).coeff j = 0 :=
              (zero_lt_orderTop_iff_coeff_eq_zero.mp
                (mem_posOrderIdeal_iff_orderTop_pos.mp hystar_pos)) j hj_le0
            have h2 : (s.y : R⟦Γ⟧).coeff j = 0 :=
              (zero_lt_orderTop_iff_coeff_eq_zero.mp
                (mem_posOrderIdeal_iff_orderTop_pos.mp s.y_mem)) j hj_le0
            rw [h1, h2]
        rw [coeff_eval_add_eq_of_forall_le_coeff_eq P a₀ s.y ystar hle_eq]
        exact s.eval_zero hgs
      have hsupp : (ystar : R⟦Γ⟧).support ⊆ Istar := by
        rw [show (ystar : R⟦Γ⟧).support = Function.support f from support_mk f hf_pwo]
        exact hf_supp
      let ub : NewtonCut P a₀ :=
        { cut := Istar
          y := ystar
          cut_pos := hI_pos
          cut_down := hI_down
          y_mem := hystar_pos
          supp_sub := hsupp
          eval_zero := hystar_eval }
      exact ⟨ub, fun s hsC ↦ ⟨fun g hgs ↦ Set.mem_iUnion₂.mpr ⟨s, hsC, hgs⟩,
        fun g hgs ↦ hf_eq s hsC g hgs⟩⟩
    · refine ⟨{ cut := ∅
                y := 0
                cut_pos := fun _ h ↦ False.elim h
                cut_down := fun _ _ _ _ h ↦ False.elim h
                y_mem := zero_mem _
                supp_sub := by simp
                eval_zero := fun _ h ↦ False.elim h }, ?_⟩
      intro s hsC
      exact False.elim (hC_empty ⟨s, hsC⟩)
  obtain ⟨m, hm_max⟩ := hex
  let u : Rˣ := hP'.unit
  have hu : (u : R) = constantCoeffRingHom Γ R (P.derivative.eval a₀) := IsUnit.unit_spec hP'
  let c : R := ↑u⁻¹
  have hc : constantCoeffRingHom Γ R (P.derivative.eval a₀) * c = 1 := by
    rw [← hu, Units.mul_inv]
  have hm_root : P.eval (a₀ + m.y) = 0 := by
    by_contra hne_sub
    have hP_ne : ((P.eval (a₀ + m.y) : nonnegSubring Γ R) : R⟦Γ⟧) ≠ 0 :=
      fun h0 ↦ hne_sub (Subtype.ext h0)
    set g : Γ := ((P.eval (a₀ + m.y) : nonnegSubring Γ R) : R⟦Γ⟧).order
    have hg_pos : 0 < g := order_eval_add_pos_of_ne_zero hP0 m.y_mem hP_ne
    have hg_notMem : g ∉ m.cut := by
      intro hgm
      exact (coeff_order_eq_zero.not.mpr hP_ne) (m.eval_zero hgm)
    have hcut_lt : ∀ h ∈ m.cut, h < g := by
      intro h hhm
      by_contra hge
      exact hg_notMem (m.cut_down hg_pos (le_of_not_gt hge) hhm)
    let δ : nonnegSubring Γ R := newtonStep P (a₀ + m.y) c
    let y' : nonnegSubring Γ R := m.y + δ
    let I' : Set Γ := {h : Γ | 0 < h ∧ h ≤ g}
    have hy'_mem : y' ∈ posOrderIdeal Γ R :=
      add_mem m.y_mem (newtonStep_mem_posOrderIdeal hP0 m.y_mem c)
    have h_gt : (g : WithTop Γ) <
        ((P.eval (a₀ + y') : nonnegSubring Γ R) : R⟦Γ⟧).orderTop :=
      orderTop_eval_add_newtonStep_gt hP0 m.y_mem hc hP_ne
    let m' : NewtonCut P a₀ :=
      { cut := I'
        y := y'
        cut_pos := fun _ hh ↦ hh.1
        cut_down := fun h₁ _ hh₁ hh₁₂ hh₂ ↦ ⟨hh₁, hh₁₂.trans hh₂.2⟩
        y_mem := hy'_mem
        supp_sub := by
          intro h hh
          have hh_pos : 0 < h := mem_posOrderIdeal_iff_support.mp hy'_mem h hh
          refine ⟨hh_pos, ?_⟩
          rcases support_add_subset (m.y : R⟦Γ⟧) (δ : R⟦Γ⟧) hh with hmy | hδ
          · exact (hcut_lt h (m.supp_sub hmy)).le
          · rw [coe_newtonStep] at hδ
            exact (eq_of_mem_support_single hδ).le
        eval_zero := by
          intro h hh
          exact coeff_eq_zero_of_lt_orderTop ((WithTop.coe_le_coe.mpr hh.2).trans_lt h_gt) }
    have hm_le_m' : m ≤ m' :=
      ⟨fun h hhm ↦ ⟨m.cut_pos hhm, (hcut_lt h hhm).le⟩,
        fun h hhm ↦ coeff_add_newtonStep_of_lt P a₀ m.y c (hcut_lt h hhm)⟩
    have hm'_le_m : m' ≤ m := hm_max hm_le_m'
    exact hg_notMem (hm'_le_m.1 ⟨hg_pos, le_rfl⟩)
  refine ⟨a₀ + m.y, ⟨hm_root, by simpa using m.y_mem⟩, ?_⟩
  rintro b ⟨hb_root, hb_mem⟩
  exact (eq_of_isRoot_of_sub_mem_posOrderIdeal hP' hm_root hb_root (by simpa using m.y_mem)
    hb_mem).symm

/-- For every linearly ordered cancellative additive commutative monoid `Γ` and every commutative
ring `R`, `(nonnegSubring Γ R, posOrderIdeal Γ R)` is a Henselian pair. -/
instance instHenselianRingNonnegSubring :
    HenselianRing (nonnegSubring Γ R) (posOrderIdeal Γ R) where
  jac := posOrderIdeal_le_jacobson
  is_henselian _ _ _ hP0 hP' :=
    let ⟨a, ha, _⟩ := existsUnique_isRoot_and_sub_mem_posOrderIdeal hP0
      (isUnit_quotientMk_posOrderIdeal_iff.mp hP')
    ⟨a, ha⟩

end NewtonStepAndPair

section HenselianLocal

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]

/-- If `R` is a Henselian local ring, then `nonnegSubring Γ R` is a Henselian local ring. -/
instance instHenselianLocalRingNonnegSubring [HenselianLocalRing R] :
    HenselianLocalRing (nonnegSubring Γ R) where
  is_henselian P hPm a₀ hP0 hP' := by
    let P₀ : R[X] := P.map (constantCoeffRingHom Γ R)
    have hP₀_monic : P₀.Monic := hPm.map (constantCoeffRingHom Γ R)
    have hP₀_eval : P₀.eval (constantCoeffRingHom Γ R a₀) ∈ IsLocalRing.maximalIdeal R := by
      rw [eval_map_apply, ← mem_maximalIdeal_nonnegSubring_iff]
      exact hP0
    have hP₀_der : IsUnit (P₀.derivative.eval (constantCoeffRingHom Γ R a₀)) := by
      have hd : P₀.derivative.eval (constantCoeffRingHom Γ R a₀) =
          constantCoeffRingHom Γ R (P.derivative.eval a₀) := by
        change (P.map (constantCoeffRingHom Γ R)).derivative.eval (constantCoeffRingHom Γ R a₀) = _
        rw [derivative_map, eval_map_apply]
      rw [hd, ← isUnit_nonnegSubring_iff]
      exact hP'
    obtain ⟨r, hr_root, hr_mem⟩ :=
      HenselianLocalRing.is_henselian P₀ hP₀_monic (constantCoeffRingHom Γ R a₀) hP₀_eval hP₀_der
    let b₀ : nonnegSubring Γ R := nonnegC Γ R r
    have hPb₀ : P.eval b₀ ∈ posOrderIdeal Γ R := by
      rw [mem_posOrderIdeal_iff, ← constantCoeffRingHom_apply, ← eval_map_apply,
        constantCoeffRingHom_nonnegC]
      exact hr_root
    have hP'b₀ : IsUnit (constantCoeffRingHom Γ R (P.derivative.eval b₀)) := by
      have hd : constantCoeffRingHom Γ R (P.derivative.eval b₀) = P₀.derivative.eval r := by
        rw [← eval_map_apply, ← derivative_map, constantCoeffRingHom_nonnegC]
      rw [hd]
      obtain ⟨Q, hQ⟩ := exists_mul_sq_add_linear_part_eq_eval_add P₀.derivative
        (constantCoeffRingHom Γ R a₀) (r - constantCoeffRingHom Γ R a₀)
      rw [add_sub_cancel] at hQ
      rw [← hQ]
      set δr := r - constantCoeffRingHom Γ R a₀
      set mr := Q * δr ^ 2 + P₀.derivative.derivative.eval (constantCoeffRingHom Γ R a₀) * δr
      have hmr_mem : mr ∈ IsLocalRing.maximalIdeal R := by
        refine add_mem ?_ (Ideal.mul_mem_left _ _ hr_mem)
        rw [sq, ← mul_assoc]
        exact Ideal.mul_mem_left _ _ hr_mem
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hsum_mem
      have hunit_mem : P₀.derivative.eval (constantCoeffRingHom Γ R a₀) ∈
          IsLocalRing.maximalIdeal R := by
        simpa [add_comm] using sub_mem hsum_mem hmr_mem
      exact (IsLocalRing.notMem_maximalIdeal.mpr hP₀_der) hunit_mem
    obtain ⟨a, ⟨ha_root, ha_b₀⟩, -⟩ := existsUnique_isRoot_and_sub_mem_posOrderIdeal hPb₀ hP'b₀
    refine ⟨a, ha_root, ?_⟩
    rw [mem_maximalIdeal_nonnegSubring_iff, map_sub]
    have hab₀_0 : constantCoeffRingHom Γ R (a - b₀) = 0 := by
      rw [constantCoeffRingHom_apply]
      exact mem_posOrderIdeal_iff.mp ha_b₀
    have ha0 : constantCoeffRingHom Γ R a = r := by
      rw [map_sub, constantCoeffRingHom_nonnegC] at hab₀_0
      exact sub_eq_zero.mp hab₀_0
    rw [ha0]
    exact hr_mem

/-- **Henselian local ring criterion.** `nonnegSubring Γ R` is a Henselian local ring if and only
if `R` is a Henselian local ring. -/
theorem henselianLocalRing_nonnegSubring_iff :
    HenselianLocalRing (nonnegSubring Γ R) ↔ HenselianLocalRing R := by
  refine ⟨fun hH ↦ ?_, fun _ ↦ inferInstance⟩
  have hlocR : IsLocalRing R := isLocalRing_nonnegSubring_iff.mp hH.toIsLocalRing
  refine @HenselianLocalRing.mk R _ hlocR fun p hp r₀ hp0 hp' ↦ ?_
  let P : (nonnegSubring Γ R)[X] := p.map (nonnegC Γ R)
  have hPm : P.Monic := hp.map (nonnegC Γ R)
  have hPeval : P.eval (nonnegC Γ R r₀) ∈ IsLocalRing.maximalIdeal (nonnegSubring Γ R) := by
    rw [mem_maximalIdeal_nonnegSubring_iff, eval_map_apply, constantCoeffRingHom_nonnegC]
    exact hp0
  have hPder : IsUnit (P.derivative.eval (nonnegC Γ R r₀)) := by
    rw [isUnit_nonnegSubring_iff]
    change IsUnit
      (constantCoeffRingHom Γ R ((p.map (nonnegC Γ R)).derivative.eval (nonnegC Γ R r₀)))
    rw [derivative_map, ← eval_map_apply, Polynomial.map_map, constantCoeffRingHom_comp_nonnegC,
      Polynomial.map_id, constantCoeffRingHom_nonnegC]
    exact hp'
  obtain ⟨a, ha_root, ha_mem⟩ :=
    @HenselianLocalRing.is_henselian _ _ hH P hPm (nonnegC Γ R r₀) hPeval hPder
  refine ⟨constantCoeffRingHom Γ R a, ?_, ?_⟩
  · have hcomp : (constantCoeffRingHom Γ R).comp (nonnegC Γ R) = RingHom.id R :=
      constantCoeffRingHom_comp_nonnegC
    have hmap : P.map (constantCoeffRingHom Γ R) = p := by
      dsimp [P]
      rw [Polynomial.map_map, hcomp, Polynomial.map_id]
    rw [IsRoot, ← hmap, eval_map_apply]
    simpa [IsRoot] using congr_arg (constantCoeffRingHom Γ R) ha_root
  · rw [mem_maximalIdeal_nonnegSubring_iff, map_sub, constantCoeffRingHom_nonnegC] at ha_mem
    exact ha_mem

/-- Over a field `K`, `nonnegSubring Γ K` is a Henselian local ring. -/
theorem henselianLocalRing_nonnegSubring_of_field {K : Type*} [Field K] :
    HenselianLocalRing (nonnegSubring Γ K) :=
  inferInstance

end HenselianLocal

section FactorizationsAndRoots

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]

private lemma mapEquiv_quotientPosOrderIdeal_map (f : (nonnegSubring Γ R)[X]) :
    Polynomial.mapEquiv (quotientPosOrderIdealRingEquiv Γ R)
        (f.map (Ideal.Quotient.mk (posOrderIdeal Γ R))) =
      f.map (constantCoeffRingHom Γ R) := by
  ext n
  simp [constantCoeffRingHom_apply]

/-- **Unique lifting of coprime monic factorizations.** Every factorization
`P.map (constantCoeffRingHom Γ R) = g₀ * h₀` of a monic polynomial `P : (nonnegSubring Γ R)[X]`
into coprime monic polynomials `g₀, h₀ : R[X]` lifts uniquely to a monic factorization `P = G * H`
in `(nonnegSubring Γ R)[X]` reducing to `(g₀, h₀)`. -/
theorem existsUnique_monic_mul_eq_of_map_constantCoeffRingHom {P : (nonnegSubring Γ R)[X]}
    (hP : P.Monic) {g₀ h₀ : R[X]} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hmap : P.map (constantCoeffRingHom Γ R) = g₀ * h₀) :
    ∃! GH : (nonnegSubring Γ R)[X] × (nonnegSubring Γ R)[X],
      GH.1.Monic ∧ GH.2.Monic ∧ GH.1 * GH.2 = P ∧
        GH.1.map (constantCoeffRingHom Γ R) = g₀ ∧
        GH.2.map (constantCoeffRingHom Γ R) = h₀ := by
  let e := quotientPosOrderIdealRingEquiv Γ R
  let E : (nonnegSubring Γ R ⧸ posOrderIdeal Γ R)[X] ≃+* R[X] := Polynomial.mapEquiv e
  let g₀' := E.symm g₀
  let h₀' := E.symm h₀
  have hg₀' : g₀'.Monic := hg₀.map e.symm.toRingHom
  have hh₀' : h₀'.Monic := hh₀.map e.symm.toRingHom
  have hcop' : IsCoprime g₀' h₀' := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨E.symm u, E.symm v, ?_⟩
    simpa [g₀', h₀', map_add, map_mul] using congr_arg E.symm huv
  have hmap' : P.map (Ideal.Quotient.mk (posOrderIdeal Γ R)) = g₀' * h₀' := by
    apply E.injective
    rw [map_mul, E.apply_symm_apply, E.apply_symm_apply]
    simpa [E] using (mapEquiv_quotientPosOrderIdeal_map P).trans hmap
  have hiff : ∀ (G : (nonnegSubring Γ R)[X]) (b : R[X]),
      G.map (Ideal.Quotient.mk (posOrderIdeal Γ R)) = E.symm b ↔
        G.map (constantCoeffRingHom Γ R) = b := by
    intro G b
    constructor
    · intro h
      have hE := congr_arg E h
      rwa [E.apply_symm_apply, mapEquiv_quotientPosOrderIdeal_map] at hE
    · intro h
      apply E.injective
      rw [E.apply_symm_apply, mapEquiv_quotientPosOrderIdeal_map, h]
  simpa only [g₀', h₀', hiff] using
    (posOrderIdeal Γ R).existsUnique_monic_mul_eq hP hg₀' hh₀' hcop' hmap'

/-- Existence and coprimality form of `existsUnique_monic_mul_eq_of_map_constantCoeffRingHom`. -/
theorem exists_monic_mul_eq_of_map_constantCoeffRingHom {P : (nonnegSubring Γ R)[X]}
    (hP : P.Monic) {g₀ h₀ : R[X]} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hmap : P.map (constantCoeffRingHom Γ R) = g₀ * h₀) :
    ∃ G H : (nonnegSubring Γ R)[X],
      G.Monic ∧ H.Monic ∧ G * H = P ∧ IsCoprime G H ∧
        G.map (constantCoeffRingHom Γ R) = g₀ ∧
        H.map (constantCoeffRingHom Γ R) = h₀ := by
  let e := quotientPosOrderIdealRingEquiv Γ R
  let E : (nonnegSubring Γ R ⧸ posOrderIdeal Γ R)[X] ≃+* R[X] := Polynomial.mapEquiv e
  let g₀' := E.symm g₀
  let h₀' := E.symm h₀
  have hg₀' : g₀'.Monic := hg₀.map e.symm.toRingHom
  have hh₀' : h₀'.Monic := hh₀.map e.symm.toRingHom
  have hcop' : IsCoprime g₀' h₀' := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨E.symm u, E.symm v, ?_⟩
    simpa [g₀', h₀', map_add, map_mul] using congr_arg E.symm huv
  have hmap' : P.map (Ideal.Quotient.mk (posOrderIdeal Γ R)) = g₀' * h₀' := by
    apply E.injective
    rw [map_mul, E.apply_symm_apply, E.apply_symm_apply]
    simpa [E] using (mapEquiv_quotientPosOrderIdeal_map P).trans hmap
  obtain ⟨G, H, hG, hH, hGH, hGH_cop, hGmap, hHmap⟩ :=
    (posOrderIdeal Γ R).exists_monic_mul_eq hP hg₀' hh₀' hcop' hmap'
  have hG_eq : G.map (constantCoeffRingHom Γ R) = g₀ := by
    have hE := congr_arg E hGmap
    rwa [E.apply_symm_apply, mapEquiv_quotientPosOrderIdeal_map] at hE
  have hH_eq : H.map (constantCoeffRingHom Γ R) = h₀ := by
    have hE := congr_arg E hHmap
    rwa [E.apply_symm_apply, mapEquiv_quotientPosOrderIdeal_map] at hE
  exact ⟨G, H, hG, hH, hGH, hGH_cop, hG_eq, hH_eq⟩

/-- **Unique `n`-th roots of principal units in `nonnegSubring Γ R`.** If `(n : R)` is a unit in
`R` and `u : nonnegSubring Γ R` satisfies `u - 1 ∈ posOrderIdeal Γ R`, then there exists a unique
`v : nonnegSubring Γ R` with `v ^ n = u` and `v - 1 ∈ posOrderIdeal Γ R`. -/
theorem existsUnique_pow_eq_and_sub_one_mem_posOrderIdeal {n : ℕ} (hn : IsUnit (n : R))
    {u : nonnegSubring Γ R} (hu : u - 1 ∈ posOrderIdeal Γ R) :
    ∃! v : nonnegSubring Γ R, v ^ n = u ∧ v - 1 ∈ posOrderIdeal Γ R := by
  let P : (nonnegSubring Γ R)[X] := X ^ n - Polynomial.C u
  have hP1 : P.eval 1 ∈ posOrderIdeal Γ R := by
    have hev : P.eval 1 = -(u - 1) := by simp [P]
    rw [hev]
    exact neg_mem hu
  have hP'1 : IsUnit (constantCoeffRingHom Γ R (P.derivative.eval 1)) := by
    have hder : P.derivative.eval 1 = (n : nonnegSubring Γ R) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [P]
      · simp [P, derivative_X_pow]
    rw [hder, map_natCast]
    exact hn
  simpa [P, IsRoot, sub_eq_zero] using existsUnique_isRoot_and_sub_mem_posOrderIdeal hP1 hP'1

/-- **Unique `n`-th roots of principal units in `R⟦Γ⟧`.** If `(n : R)` is a unit in `R` and
`u : R⟦Γ⟧` satisfies `0 < (u - 1).orderTop`, then there exists a unique `v : R⟦Γ⟧` with `v ^ n = u`
and `0 < (v - 1).orderTop`. -/
theorem existsUnique_pow_eq_of_orderTop_sub_one_pos {n : ℕ} (hn : IsUnit (n : R))
    {u : R⟦Γ⟧} (hu : 0 < (u - 1).orderTop) :
    ∃! v : R⟦Γ⟧, v ^ n = u ∧ 0 < (v - 1).orderTop := by
  have hnonneg_of_sub_one : ∀ {z : R⟦Γ⟧}, 0 < (z - 1).orderTop → z ∈ nonnegSubring Γ R := by
    intro z hz
    have h1 : 1 ∈ nonnegSubring Γ R := one_mem _
    have hz1 : z - 1 ∈ nonnegSubring Γ R := mem_nonnegSubring_iff.mpr hz.le
    simpa using add_mem hz1 h1
  let u₀ : nonnegSubring Γ R := ⟨u, hnonneg_of_sub_one hu⟩
  have hu₀ : u₀ - 1 ∈ posOrderIdeal Γ R := by
    rw [mem_posOrderIdeal_iff_orderTop_pos]
    exact hu
  obtain ⟨v₀, ⟨hv₀_pow, hv₀_mem⟩, hv₀_uniq⟩ :=
    existsUnique_pow_eq_and_sub_one_mem_posOrderIdeal hn hu₀
  refine ⟨(v₀ : R⟦Γ⟧), ⟨congr_arg Subtype.val hv₀_pow,
    mem_posOrderIdeal_iff_orderTop_pos.mp hv₀_mem⟩, ?_⟩
  rintro v ⟨hv_pow, hv_pos⟩
  let v₁ : nonnegSubring Γ R := ⟨v, hnonneg_of_sub_one hv_pos⟩
  have hv₁_eq : v₁ = v₀ := hv₀_uniq v₁ ⟨Subtype.ext hv_pow,
    mem_posOrderIdeal_iff_orderTop_pos.mpr hv_pos⟩
  exact congr_arg Subtype.val hv₁_eq

end FactorizationsAndRoots

section Witnesses

/-- Over the rank-2 lexicographic value group `Lex (ℤ × ℤ)` and `K = ℚ`,
`nonnegSubring (Lex (ℤ × ℤ)) ℚ` is a Henselian local valuation domain. -/
theorem henselianLocalRing_nonnegSubring_lex_int_rat :
    HenselianLocalRing (nonnegSubring (Lex (ℤ × ℤ)) ℚ) :=
  inferInstance

/-- In `ℚ⟦Lex (ℤ × ℤ)⟧`, the `n`-th power of the positive-order monomial `single (toLex (0, 1)) 1`
has `orderTop` equal to `toLex (0, (n : ℤ))`. -/
theorem orderTop_single_lex_zero_one_pow (n : ℕ) :
    ((single (toLex ((0 : ℤ), (1 : ℤ))) (1 : ℚ)) ^ n).orderTop =
      ((toLex ((0 : ℤ), (n : ℤ)) : Lex (ℤ × ℤ)) : WithTop (Lex (ℤ × ℤ))) := by
  rw [single_pow, one_pow, orderTop_single one_ne_zero]
  congr 1
  apply ofLex.injective
  ext <;> simp

/-- In `ℚ⟦Lex (ℤ × ℤ)⟧`, no natural-number power of `single (toLex (0, 1)) 1` ever reaches order
`toLex (1, 0)`, witnessing failure of single-element cofinality in
`posOrderIdeal (Lex (ℤ × ℤ)) ℚ`. -/
theorem orderTop_single_lex_zero_one_pow_lt (n : ℕ) :
    ((single (toLex ((0 : ℤ), (1 : ℤ))) (1 : ℚ)) ^ n).orderTop <
      ((toLex ((1 : ℤ), (0 : ℤ)) : Lex (ℤ × ℤ)) : WithTop (Lex (ℤ × ℤ))) := by
  rw [orderTop_single_lex_zero_one_pow, WithTop.coe_lt_coe, Prod.Lex.lt_iff]
  exact Or.inl zero_lt_one

/-- Over the divisible value group `Γ = ℚ` and `K = ℚ`, the maximal ideal `posOrderIdeal ℚ ℚ` is
idempotent (`(posOrderIdeal ℚ ℚ) ^ 2 = posOrderIdeal ℚ ℚ`). -/
theorem posOrderIdeal_rat_rat_sq :
    (posOrderIdeal ℚ ℚ) ^ 2 = posOrderIdeal ℚ ℚ := by
  refine le_antisymm (Ideal.pow_le_self two_ne_zero) fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem _
  · have hx_ne : (x : ℚ⟦ℚ⟧) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    have hpos_top : 0 < (x : ℚ⟦ℚ⟧).orderTop := mem_posOrderIdeal_iff_orderTop_pos.mp hx
    have hg_pos : 0 < (x : ℚ⟦ℚ⟧).order := by
      rwa [← order_eq_orderTop_of_ne_zero hx_ne, ← WithTop.coe_zero, WithTop.coe_lt_coe]
        at hpos_top
    set g : ℚ := (x : ℚ⟦ℚ⟧).order
    have hg2 : 0 < g / 2 := by linarith
    let a : nonnegSubring ℚ ℚ := ⟨single (g / 2) 1, single_mem_nonnegSubring hg2.le 1⟩
    have ha_mem : a ∈ posOrderIdeal ℚ ℚ := single_mem_posOrderIdeal hg2 1
    have hshift_nonneg : single (-(g / 2)) (1 : ℚ) * (x : ℚ⟦ℚ⟧) ∈ nonnegSubring ℚ ℚ := by
      rw [mem_nonnegSubring_iff, orderTop_mul, orderTop_single one_ne_zero,
        ← order_eq_orderTop_of_ne_zero hx_ne, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_le_coe]
      change 0 ≤ -(g / 2) + g
      linarith
    let b : nonnegSubring ℚ ℚ := ⟨single (-(g / 2)) 1 * (x : ℚ⟦ℚ⟧), hshift_nonneg⟩
    have hb_mem : b ∈ posOrderIdeal ℚ ℚ := by
      rw [mem_posOrderIdeal_iff_orderTop_pos]
      change 0 < (single (-(g / 2)) (1 : ℚ) * (x : ℚ⟦ℚ⟧)).orderTop
      rw [orderTop_mul, orderTop_single one_ne_zero, ← order_eq_orderTop_of_ne_zero hx_ne,
        ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      change 0 < -(g / 2) + g
      linarith
    have hx_ab : x = a * b := by
      apply Subtype.ext
      change (x : ℚ⟦ℚ⟧) = single (g / 2) 1 * (single (-(g / 2)) 1 * (x : ℚ⟦ℚ⟧))
      rw [← mul_assoc, single_mul_single, add_neg_cancel, mul_one, single_zero_one, one_mul]
    rw [hx_ab, sq]
    exact Ideal.mul_mem_mul ha_mem hb_mem

/-- Every positive power of `posOrderIdeal ℚ ℚ` equals `posOrderIdeal ℚ ℚ`. -/
theorem posOrderIdeal_rat_rat_pow_succ (n : ℕ) :
    (posOrderIdeal ℚ ℚ) ^ (n + 1) = posOrderIdeal ℚ ℚ := by
  induction n with
  | zero => exact pow_one _
  | succ n ih => rw [pow_succ, ih, ← sq, posOrderIdeal_rat_rat_sq]

/-- The intersection `⨅ n : ℕ, (posOrderIdeal ℚ ℚ) ^ n` equals `posOrderIdeal ℚ ℚ` (and is nonzero).
-/
theorem iInf_posOrderIdeal_rat_rat_pow :
    (⨅ n : ℕ, (posOrderIdeal ℚ ℚ) ^ n) = posOrderIdeal ℚ ℚ := by
  refine le_antisymm (iInf_le _ 1 |>.trans_eq (pow_one _)) (le_iInf fun n ↦ ?_)
  rcases n with _ | n
  · rw [pow_zero, Ideal.one_eq_top]; exact le_top
  · exact (posOrderIdeal_rat_rat_pow_succ n).ge

/-- `nonnegSubring ℚ ℚ` is a Henselian local valuation domain whose maximal ideal
`posOrderIdeal ℚ ℚ` is not adically Hausdorff. -/
theorem not_isHausdorff_posOrderIdeal_rat_rat :
    ¬ IsHausdorff (posOrderIdeal ℚ ℚ) (nonnegSubring ℚ ℚ) := by
  intro hH
  let t : nonnegSubring ℚ ℚ := ⟨single (1 : ℚ) (1 : ℚ), single_mem_nonnegSubring zero_le_one 1⟩
  have ht_mem : t ∈ posOrderIdeal ℚ ℚ := single_mem_posOrderIdeal zero_lt_one 1
  have ht0 : t = 0 := by
    apply IsHausdorff.haus hH t
    intro n
    rw [SModEq.zero, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    rcases n with _ | n
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [posOrderIdeal_rat_rat_pow_succ]; exact ht_mem
  exact single_ne_zero (a := (1 : ℚ)) one_ne_zero (congr_arg Subtype.val ht0)

end Witnesses

end HahnSeries
