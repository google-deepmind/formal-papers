/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.DoublingConst

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Sum–Difference Exponents and Strict Torsion-Free Bounds

This module defines the multiplicative and additive sum–difference exponents `Finset.mulDivExponent`
and `Finset.addSubExponent`, establishes their boundary values, nonnegativity, and translation and
inversion invariances, derives the classical two-sided exponent bounds `1 / 2 ≤ x ≤ 2` from the
Ruzsa–Plünnecke inequalities, and proves strict inequalities `1 / 2 < x < 2` for finite subsets of
size at least `2` in torsion-free groups via the torsion-free Cauchy–Davenport theorem,
Plünnecke–Petridis magnification, and double counting.

## Main definitions

* `Finset.mulDivExponent`, `Finset.addSubExponent`: the multiplicative and additive sum–difference
  exponents `log σₘ[A] / log δₘ[A]` and `log σ[A] / log δ[A]` of a finite subset `A` of a group.

## Main results

* `Finset.mulDivExponent_empty`, `Finset.addSubExponent_empty`,
  `Finset.mulDivExponent_singleton`, `Finset.addSubExponent_singleton`,
  `Finset.mulDivExponent_nonneg`, `Finset.addSubExponent_nonneg`,
  `Finset.mulDivExponent_smul_left`, `Finset.addSubExponent_vadd_left`,
  `Finset.mulDivExponent_inv`, `Finset.addSubExponent_neg`:
  boundary evaluations, nonnegativity, and translation and inversion invariances.
* `Finset.divConst_le_rpow_two`, `Finset.subConst_le_rpow_two`,
  `Finset.rpow_half_le_mulConst`, `Finset.rpow_half_le_addConst`,
  `Finset.mulConst_le_rpow_two`, `Finset.addConst_le_rpow_two`,
  `Finset.rpow_half_le_divConst`, `Finset.rpow_half_le_subConst`,
  `Finset.half_le_mulDivExponent`, `Finset.half_le_addSubExponent`,
  `Finset.mulDivExponent_le_two`, `Finset.addSubExponent_le_two`:
  classical real-exponent bounds between doubling and difference constants.
* `Finset.card_lt_card_mul_self_of_isMulTorsionFree`,
  `Finset.card_lt_card_add_self_of_isAddTorsionFree`,
  `Finset.card_lt_card_div_self_of_isMulTorsionFree`,
  `Finset.card_lt_card_sub_self_of_isAddTorsionFree`,
  `Finset.one_lt_mulConst_of_isMulTorsionFree`, `Finset.one_lt_addConst_of_isAddTorsionFree`,
  `Finset.one_lt_divConst_of_isMulTorsionFree`, `Finset.one_lt_subConst_of_isAddTorsionFree`:
  strict growth of doubling and difference constants for `2 ≤ #A` in torsion-free groups.
* `Finset.card_div_mul_card_lt_card_mul_sq_of_isMulTorsionFree`,
  `Finset.card_sub_mul_card_lt_card_add_sq_of_isAddTorsionFree`,
  `Finset.divConst_lt_mulConst_sq_of_isMulTorsionFree`,
  `Finset.subConst_lt_addConst_sq_of_isAddTorsionFree`,
  `Finset.half_lt_mulDivExponent_of_isMulTorsionFree`,
  `Finset.half_lt_addSubExponent_of_isAddTorsionFree`,
  `Finset.card_mul_mul_card_lt_card_div_sq_of_isMulTorsionFree`,
  `Finset.card_add_mul_card_lt_card_sub_sq_of_isAddTorsionFree`,
  `Finset.mulConst_lt_divConst_sq_of_isMulTorsionFree`,
  `Finset.addConst_lt_subConst_sq_of_isAddTorsionFree`,
  `Finset.mulDivExponent_lt_two_of_isMulTorsionFree`,
  `Finset.addSubExponent_lt_two_of_isAddTorsionFree`,
  `Finset.mulDivExponent_le_two_of_isMulTorsionFree`,
  `Finset.addSubExponent_le_two_of_isAddTorsionFree`:
  strict cardinality, constant, and exponent bounds `1 / 2 < x < 2` in torsion-free groups.
* `Finset.addSubExponent_pair_zero_one_int`, `ZMod.card_add_mul_card_eq_card_sub_sq_zmod_two`:
  concrete integer pair witness and binary torsion group sharpness counterexample.

## References

* I. Z. Ruzsa, *On the number of sums and differences*, Acta Mathematica Hungarica (1992),
  doi:10.1007/bf00050906.
* I. Z. Ruzsa, *Arithmetical progressions and the number of sums*, Periodica Mathematica Hungarica
  (1992), doi:10.1007/bf02454387.
* B. Bukh, *Sums of Dilates*, Combinatorics, Probability and Computing (2008),
  doi:10.1017/s096354830800919x.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
  doi:10.1017/cbo9780511755149.
* M. B. Nathanson, *Additive Number Theory*, Springer (1996), doi:10.1007/978-1-4757-3845-2.
* Haowei Lin, Shanda Li, *Settling the Optimal Exponent Relating Sumsets and Difference Sets*,
  arXiv:2607.27199 (2026) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, doubling constant, difference constant, sum-difference exponent,
Ruzsa inequality, Plünnecke-Petridis, torsion-free group
-/

public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### 1. Sum–difference exponents and invariances -/

section Group

variable {G : Type*} [Group G] [DecidableEq G] {A : Finset G}

/-- The multiplicative sum–difference exponent `log σₘ[A] / log δₘ[A]` of a finite subset `A`
of a group `G`, measuring the logarithmic ratio of its doubling constant to its difference
constant. -/
@[expose, to_additive
/-- The additive sum–difference exponent `log σ[A] / log δ[A]` of a finite subset `A` of an
additive group `G`, measuring the logarithmic ratio of its doubling constant to its difference
constant. -/]
noncomputable def mulDivExponent (A : Finset G) : ℝ :=
  Real.log (σₘ[A] : ℝ) / Real.log (δₘ[A] : ℝ)

/-- Definitional unfolding of `Finset.mulDivExponent`. -/
@[to_additive
/-- Definitional unfolding of `Finset.addSubExponent`. -/]
theorem mulDivExponent_def (A : Finset G) :
    mulDivExponent A = Real.log (σₘ[A] : ℝ) / Real.log (δₘ[A] : ℝ) :=
  rfl

/-- The multiplicative sum–difference exponent of the empty set is `0`. -/
@[to_additive (attr := simp)
/-- The additive sum–difference exponent of the empty set is `0`. -/]
theorem mulDivExponent_empty : mulDivExponent (∅ : Finset G) = 0 := by
  simp [mulDivExponent_def]

/-- The multiplicative sum–difference exponent of a singleton `{a}` is `0`. -/
@[to_additive (attr := simp)
/-- The additive sum–difference exponent of a singleton `{a}` is `0`. -/]
theorem mulDivExponent_singleton (a : G) : mulDivExponent ({a} : Finset G) = 0 := by
  simp [mulDivExponent_def, cast_mulConst, cast_divConst, singleton_mul_singleton]

/-- The multiplicative sum–difference exponent of any finite set is nonnegative. -/
@[to_additive
/-- The additive sum–difference exponent of any finite set is nonnegative. -/]
theorem mulDivExponent_nonneg (A : Finset G) : 0 ≤ mulDivExponent A := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  have hσ : (1 : ℝ) ≤ (σₘ[A] : ℝ) := by exact_mod_cast one_le_mulConst_self hA
  have hδ : (1 : ℝ) ≤ (δₘ[A] : ℝ) := by exact_mod_cast one_le_divConst_self hA
  exact div_nonneg (Real.log_nonneg hσ) (Real.log_nonneg hδ)

end Group

section CommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}

/-- In a commutative group, left translation preserves `Finset.mulDivExponent`. -/
@[to_additive
/-- In an additive commutative group, left translation preserves `Finset.addSubExponent`. -/]
theorem mulDivExponent_smul_left (a : G) (A : Finset G) :
    mulDivExponent (a • A) = mulDivExponent A := by
  have hmul : (a • A) * (a • A) = (a * a) • (A * A) := smul_mul_smul_comm a A a A
  have hdiv : (a • A) / (a • A) = A / A := by
    simp only [div_eq_mul_inv, inv_smul_finset_distrib, op_smul_eq_smul, smul_mul_smul_comm,
      mul_inv_cancel, one_smul]
  rw [mulDivExponent_def, mulDivExponent_def, cast_mulConst, cast_mulConst, cast_divConst,
    cast_divConst, hmul, hdiv, card_smul_finset, card_smul_finset]

/-- In a commutative group, inversion preserves `Finset.mulDivExponent`. -/
@[to_additive
/-- In an additive commutative group, negation preserves `Finset.addSubExponent`. -/]
theorem mulDivExponent_inv (A : Finset G) : mulDivExponent A⁻¹ = mulDivExponent A := by
  rw [mulDivExponent_def, mulDivExponent_def, mulConst_inv_left, divConst_inv_right,
    divConst_inv_left, mulConst_inv_right]

end CommGroup

/-! ### 2. Classical sum–difference real-exponent bounds -/

section ClassicalGroup

variable {G : Type*} [Group G] [DecidableEq G] {A : Finset G}

/-- Real-exponent upper bound `δₘ[A] ≤ σₘ[A] ^ (2 : ℝ)` in any group. -/
@[to_additive
/-- Real-exponent upper bound `δ[A] ≤ σ[A] ^ (2 : ℝ)` in any additive group. -/]
theorem divConst_le_rpow_two (A : Finset G) : (δₘ[A] : ℝ) ≤ (σₘ[A] : ℝ) ^ (2 : ℝ) := by
  rw [Real.rpow_two]
  exact_mod_cast divConst_le_mulConst_sq (A := A)

/-- Real-exponent lower bound `δₘ[A] ^ (1 / 2 : ℝ) ≤ σₘ[A]` in any group. -/
@[to_additive
/-- Real-exponent lower bound `δ[A] ^ (1 / 2 : ℝ) ≤ σ[A]` in any additive group. -/]
theorem rpow_half_le_mulConst (A : Finset G) :
    (δₘ[A] : ℝ) ^ (1 / 2 : ℝ) ≤ (σₘ[A] : ℝ) := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  exact divConst_le_rpow_two A

/-- Whenever `1 < σₘ[A]` and `1 < δₘ[A]`, the multiplicative sum–difference exponent satisfies
`1 / 2 ≤ mulDivExponent A`. -/
@[to_additive
/-- Whenever `1 < σ[A]` and `1 < δ[A]`, the additive sum–difference exponent satisfies
`1 / 2 ≤ addSubExponent A`. -/]
theorem half_le_mulDivExponent (hσ : 1 < σₘ[A]) (hδ : 1 < δₘ[A]) :
    (1 / 2 : ℝ) ≤ mulDivExponent A := by
  have hσ_pos : (0 : ℝ) < (σₘ[A] : ℝ) := zero_lt_one.trans (by exact_mod_cast hσ)
  have hδ_pos : (0 : ℝ) < (δₘ[A] : ℝ) := zero_lt_one.trans (by exact_mod_cast hδ)
  have hlogδ_pos : 0 < Real.log (δₘ[A] : ℝ) := Real.log_pos (by exact_mod_cast hδ)
  have hpow : (δₘ[A] : ℝ) ≤ (σₘ[A] : ℝ) ^ (2 : ℝ) := divConst_le_rpow_two A
  have hlog : Real.log (δₘ[A] : ℝ) ≤ 2 * Real.log (σₘ[A] : ℝ) := by
    calc
      Real.log (δₘ[A] : ℝ) ≤ Real.log ((σₘ[A] : ℝ) ^ (2 : ℝ)) := Real.log_le_log hδ_pos hpow
      _ = 2 * Real.log (σₘ[A] : ℝ) := by rw [Real.log_rpow hσ_pos]
  rw [mulDivExponent_def, le_div_iff₀ hlogδ_pos]
  linarith

end ClassicalGroup

section ClassicalCommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}

/-- Real-exponent upper bound `σₘ[A] ≤ δₘ[A] ^ (2 : ℝ)` in any commutative group. -/
@[to_additive
/-- Real-exponent upper bound `σ[A] ≤ δ[A] ^ (2 : ℝ)` in any additive commutative group. -/]
theorem mulConst_le_rpow_two (A : Finset G) : (σₘ[A] : ℝ) ≤ (δₘ[A] : ℝ) ^ (2 : ℝ) := by
  rw [Real.rpow_two]
  exact_mod_cast mulConst_le_divConst_sq (A := A)

/-- Real-exponent lower bound `σₘ[A] ^ (1 / 2 : ℝ) ≤ δₘ[A]` in any commutative group. -/
@[to_additive
/-- Real-exponent lower bound `σ[A] ^ (1 / 2 : ℝ) ≤ δ[A]` in any additive commutative group. -/]
theorem rpow_half_le_divConst (A : Finset G) :
    (σₘ[A] : ℝ) ^ (1 / 2 : ℝ) ≤ (δₘ[A] : ℝ) := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  exact mulConst_le_rpow_two A

/-- Whenever `1 < δₘ[A]` in a commutative group, `mulDivExponent A ≤ 2`. -/
@[to_additive
/-- Whenever `1 < δ[A]` in an additive commutative group, `addSubExponent A ≤ 2`. -/]
theorem mulDivExponent_le_two (hδ : 1 < δₘ[A]) : mulDivExponent A ≤ 2 := by
  have hAne : A.Nonempty := by
    by_contra hA
    rw [not_nonempty_iff_eq_empty.1 hA, divConst_empty_left] at hδ
    exact (not_lt_of_ge zero_le_one) hδ
  have hσ_pos : (0 : ℝ) < (σₘ[A] : ℝ) :=
    zero_lt_one.trans_le (by exact_mod_cast one_le_mulConst_self hAne)
  have hδ_pos : (0 : ℝ) < (δₘ[A] : ℝ) := zero_lt_one.trans (by exact_mod_cast hδ)
  have hlogδ_pos : 0 < Real.log (δₘ[A] : ℝ) := Real.log_pos (by exact_mod_cast hδ)
  have hpow : (σₘ[A] : ℝ) ≤ (δₘ[A] : ℝ) ^ (2 : ℝ) := mulConst_le_rpow_two A
  have hlog : Real.log (σₘ[A] : ℝ) ≤ 2 * Real.log (δₘ[A] : ℝ) := by
    calc
      Real.log (σₘ[A] : ℝ) ≤ Real.log ((δₘ[A] : ℝ) ^ (2 : ℝ)) := Real.log_le_log hσ_pos hpow
      _ = 2 * Real.log (δₘ[A] : ℝ) := by rw [Real.log_rpow hδ_pos]
  rw [mulDivExponent_def, div_le_iff₀ hlogδ_pos]
  exact hlog

end ClassicalCommGroup

/-! ### 3. Strict bounds in torsion-free groups -/

section TorsionFreeGroup

variable {G : Type*} [Group G] [DecidableEq G] [IsMulTorsionFree G] {A : Finset G}

/-- In a torsion-free group, any finite set `A` with `2 ≤ #A` satisfies `#A < #(A * A)`. -/
@[to_additive
/-- In a torsion-free additive group, any finite set `A` with `2 ≤ #A` satisfies
`#A < #(A + A)`. -/]
theorem card_lt_card_mul_self_of_isMulTorsionFree (hA : 2 ≤ #A) : #A < #(A * A) := by
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hcd := cauchy_davenport_of_isMulTorsionFree hAne hAne
  omega

/-- In a torsion-free group, any finite set `A` with `2 ≤ #A` satisfies `#A < #(A / A)`. -/
@[to_additive
/-- In a torsion-free additive group, any finite set `A` with `2 ≤ #A` satisfies
`#A < #(A - A)`. -/]
theorem card_lt_card_div_self_of_isMulTorsionFree (hA : 2 ≤ #A) : #A < #(A / A) := by
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hcd := cauchy_davenport_of_isMulTorsionFree hAne hAne.inv
  rw [← div_eq_mul_inv, card_inv] at hcd
  omega

/-- In a torsion-free group, any finite set `A` with `2 ≤ #A` satisfies `1 < σₘ[A]`. -/
@[to_additive one_lt_addConst_of_isAddTorsionFree
/-- In a torsion-free additive group, any finite set `A` with `2 ≤ #A` satisfies `1 < σ[A]`. -/]
theorem one_lt_mulConst_of_isMulTorsionFree (hA : 2 ≤ #A) : 1 < σₘ[A] := by
  refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℚ≥0) ≤ #A)
  rw [one_mul, mulConst_mul_card]
  exact_mod_cast card_lt_card_mul_self_of_isMulTorsionFree hA

/-- In a torsion-free group, any finite set `A` with `2 ≤ #A` satisfies `1 < δₘ[A]`. -/
@[to_additive one_lt_subConst_of_isAddTorsionFree
/-- In a torsion-free additive group, any finite set `A` with `2 ≤ #A` satisfies `1 < δ[A]`. -/]
theorem one_lt_divConst_of_isMulTorsionFree (hA : 2 ≤ #A) : 1 < δₘ[A] := by
  refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℚ≥0) ≤ #A)
  rw [one_mul, divConst_mul_card]
  exact_mod_cast card_lt_card_div_self_of_isMulTorsionFree hA

/-- Strict difference-squared Ruzsa inequality in a torsion-free group: for `2 ≤ #A`,
`#(A / A) * #A < #(A * A) ^ 2`. -/
@[to_additive card_sub_mul_card_lt_card_add_sq_of_isAddTorsionFree
/-- Strict difference-squared Ruzsa inequality in a torsion-free additive group: for `2 ≤ #A`,
`#(A - A) * #A < #(A + A) ^ 2`. -/]
theorem card_div_mul_card_lt_card_mul_sq_of_isMulTorsionFree (hA : 2 ≤ #A) :
    #(A / A) * #A < #(A * A) ^ 2 := by
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hcd : #A < #(A * A) := card_lt_card_mul_self_of_isMulTorsionFree hA
  -- Step 1: Set up the bipartite incidence relation `p.1 / p.2 = x` on `(A / A) × (A * A)²`.
  let r : G → G × G → Prop := fun x p ↦ p.1 / p.2 = x
  let t : Finset (G × G) := (A * A) ×ˢ (A * A)
  -- Step 2: Lower-bound every fiber by `#A` and the identity fiber strictly by `#(A * A) > #A`.
  have hfiber : ∀ x ∈ A / A, #A ≤ #(t.bipartiteAbove r x) := by
    intro x hx
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_div.1 hx
    refine card_le_card_of_injOn (fun b ↦ (a * b, c * b)) (fun b hb ↦ ?_)
      fun b₁ _ b₂ _ h ↦ mul_right_injective a (Prod.ext_iff.1 h).1
    rw [mem_coe, mem_bipartiteAbove]
    exact ⟨mk_mem_product (mul_mem_mul ha hb) (mul_mem_mul hc hb),
      mul_div_mul_right_eq_div a c b⟩
  have hdiag : #A < #(t.bipartiteAbove r 1) := by
    have hsub : (A * A).image (fun u ↦ (u, u)) ⊆ t.bipartiteAbove r 1 := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
      rw [mem_bipartiteAbove]
      exact ⟨mk_mem_product hu hu, div_self' u⟩
    calc
      #A < #(A * A) := hcd
      _ = #((A * A).image (fun u ↦ (u, u))) :=
        (card_image_of_injective _ fun u₁ u₂ h ↦ (Prod.ext_iff.1 h).1).symm
      _ ≤ #(t.bipartiteAbove r 1) := card_le_card hsub
  -- Step 3: Double-count incidences against the unique quotient `p.1 / p.2` of each pair `p ∈ t`.
  have hsum : #(A / A) * #A < ∑ x ∈ A / A, #(t.bipartiteAbove r x) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_lt_sum hfiber ⟨1, hAne.one_mem_div, hdiag⟩
  have hbelow : ∀ p ∈ t, #((A / A).bipartiteBelow r p) ≤ 1 := by
    intro p _
    refine card_le_one_iff.2 fun hx₁ hx₂ ↦ ?_
    exact ((mem_bipartiteBelow _).1 hx₁).2.symm.trans ((mem_bipartiteBelow _).1 hx₂).2
  calc
    #(A / A) * #A < ∑ x ∈ A / A, #(t.bipartiteAbove r x) := hsum
    _ = ∑ p ∈ t, #((A / A).bipartiteBelow r p) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ #t • 1 := t.sum_le_card_nsmul _ _ hbelow
    _ = #(A * A) ^ 2 := by simp [t, sq]

/-- Strict difference-constant inequality `δₘ[A] < σₘ[A] ^ 2` for `2 ≤ #A` in a torsion-free
group. -/
@[to_additive
/-- Strict difference-constant inequality `δ[A] < σ[A] ^ 2` for `2 ≤ #A` in a torsion-free
additive group. -/]
theorem divConst_lt_mulConst_sq_of_isMulTorsionFree (hA : 2 ≤ #A) : δₘ[A] < σₘ[A] ^ 2 := by
  refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℚ≥0) ≤ #A * #A)
  calc
    δₘ[A] * (#A * #A) = #(A / A) * #A := by rw [← mul_assoc, divConst_mul_card]
    _ < #(A * A) * #(A * A) := by
      exact_mod_cast by
        simpa only [sq] using card_div_mul_card_lt_card_mul_sq_of_isMulTorsionFree hA
    _ = σₘ[A] ^ 2 * (#A * #A) := by rw [← mulConst_mul_card]; ring

/-- Strict lower sum–difference exponent bound `1 / 2 < mulDivExponent A` for `2 ≤ #A` in a
torsion-free group. -/
@[to_additive
/-- Strict lower sum–difference exponent bound `1 / 2 < addSubExponent A` for `2 ≤ #A` in a
torsion-free additive group. -/]
theorem half_lt_mulDivExponent_of_isMulTorsionFree (hA : 2 ≤ #A) :
    (1 / 2 : ℝ) < mulDivExponent A := by
  have hσ : 1 < σₘ[A] := one_lt_mulConst_of_isMulTorsionFree hA
  have hδ : 1 < δₘ[A] := one_lt_divConst_of_isMulTorsionFree hA
  have hδ_pos : (0 : ℝ) < (δₘ[A] : ℝ) := zero_lt_one.trans (by exact_mod_cast hδ)
  have hσ_pos : (0 : ℝ) < (σₘ[A] : ℝ) := zero_lt_one.trans (by exact_mod_cast hσ)
  have hlogδ_pos : 0 < Real.log (δₘ[A] : ℝ) := Real.log_pos (by exact_mod_cast hδ)
  have hstrict : (δₘ[A] : ℝ) < (σₘ[A] : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast divConst_lt_mulConst_sq_of_isMulTorsionFree hA
  have hlog : Real.log (δₘ[A] : ℝ) < 2 * Real.log (σₘ[A] : ℝ) := by
    calc
      Real.log (δₘ[A] : ℝ) < Real.log ((σₘ[A] : ℝ) ^ (2 : ℝ)) := Real.log_lt_log hδ_pos hstrict
      _ = 2 * Real.log (σₘ[A] : ℝ) := by rw [Real.log_rpow hσ_pos]
  rw [mulDivExponent_def, lt_div_iff₀ hlogδ_pos]
  linarith

end TorsionFreeGroup

section TorsionFreeCommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G] [IsMulTorsionFree G] {A : Finset G}

omit [IsMulTorsionFree G] in
@[to_additive]
private lemma mul_aux_min {U B C : Finset G} (hU : U.Nonempty) (hUB : U ⊆ B)
    (hmin : ∀ V ∈ B.powerset.erase ∅, (#(U * C) : ℚ≥0) / #U ≤ #(V * C) / #V) :
    ∀ U' ⊆ U, #(U * C) * #U' ≤ #(U' * C) * #U := by
  intro U' hU'U
  obtain rfl | hU' := U'.eq_empty_or_nonempty
  · simp
  have hU₀ : (0 : ℚ≥0) < #U := Nat.cast_pos.2 hU.card_pos
  have hU₀' : (0 : ℚ≥0) < #U' := Nat.cast_pos.2 hU'.card_pos
  exact mod_cast
    (div_le_div_iff₀ hU₀ hU₀').1
      (hmin _ <| mem_erase_of_ne_of_mem hU'.ne_empty <| mem_powerset.2 <| hU'U.trans hUB)

/-- Strict product-squared Ruzsa inequality in a torsion-free commutative group: for `2 ≤ #A`,
`#(A * A) * #A < #(A / A) ^ 2`. -/
@[to_additive card_add_mul_card_lt_card_sub_sq_of_isAddTorsionFree
/-- Strict sumset-squared Ruzsa inequality in a torsion-free additive commutative group: for
`2 ≤ #A`, `#(A + A) * #A < #(A - A) ^ 2`. -/]
theorem card_mul_mul_card_lt_card_div_sq_of_isMulTorsionFree (hA : 2 ≤ #A) :
    #(A * A) * #A < #(A / A) ^ 2 := by
  -- Step 1: Choose a nonempty subset `U ⊆ A⁻¹` minimizing the magnification ratio `#(U * A) / #U`.
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hAinv : A⁻¹.Nonempty := hAne.inv
  have hAinv_mem : A⁻¹ ∈ A⁻¹.powerset.erase ∅ :=
    mem_erase_of_ne_of_mem hAinv.ne_empty (mem_powerset_self _)
  obtain ⟨U, hU, hUmin⟩ :=
    exists_min_image (A⁻¹.powerset.erase ∅) (fun U ↦ #(U * A) / #U : _ → ℚ≥0) ⟨A⁻¹, hAinv_mem⟩
  rw [mem_erase, mem_powerset, ne_empty_iff_nonempty] at hU
  obtain ⟨hUne, hUAinv⟩ := hU
  have heq1 : A * U * A = A * A * U := by rw [mul_assoc, mul_comm U A, ← mul_assoc]
  have heq2 : A⁻¹ * A = A / A := by rw [mul_comm, div_eq_mul_inv]
  have heq3 : A * A⁻¹ = A / A := (div_eq_mul_inv A A).symm
  -- Step 2: Handle the singleton minimizer case `#U = 1` via `#A² ≤ #(A / A)`.
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hUne.card_pos) with hU1 | hU2
  · obtain ⟨u, rfl⟩ := card_eq_one.1 hU1.symm
    have hmin_q : (#A : ℚ≥0) ≤ #(A / A) / #A := by
      have hm := hUmin A⁻¹ hAinv_mem
      simpa [card_singleton_mul, card_inv, heq2] using hm
    have hA_pos : (0 : ℚ≥0) < #A := Nat.cast_pos.2 hAne.card_pos
    have hsq : #A * #A ≤ #(A / A) := by
      exact_mod_cast (le_div_iff₀ hA_pos).1 hmin_q
    have hmul_le : #(A * A) ≤ #A * #A := card_mul_le
    calc
      #(A * A) * #A ≤ (#A * #A) * #A := Nat.mul_le_mul_right #A hmul_le
      _ < (#A * #A) * (#A * #A) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
      _ ≤ #(A / A) * #(A / A) := Nat.mul_le_mul hsq hsq
      _ = #(A / A) ^ 2 := (sq _).symm
  -- Step 3: For `2 ≤ #U`, combine torsion-free Cauchy–Davenport with Plünnecke–Petridis.
  · have hcd : #(A * A) < #(A * A * U) := by
      have hcd' := cauchy_davenport_of_isMulTorsionFree (hAne.mul hAne) hUne
      omega
    have hpp : #(A * A * U) * #U ≤ #(U * A) * #(A * U) := by
      simpa only [heq1] using
        pluennecke_petridis_inequality_mul A (mul_aux_min hUne hUAinv hUmin)
    have hUpos : (0 : ℚ≥0) < #U := Nat.cast_pos.2 hUne.card_pos
    have hApos : (0 : ℚ≥0) < #A := Nat.cast_pos.2 hAne.card_pos
    have hpp_q : (#(A * A * U) : ℚ≥0) ≤ (#(U * A) / #U) * #(A * U) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hUpos]
      exact_mod_cast hpp
    have hstep1 : (#(A * A) : ℚ≥0) * #A < (#(A * A * U) : ℚ≥0) * #A :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.2 hcd) hApos
    have hstep2 : (#(A * A * U) : ℚ≥0) * #A ≤ (#(U * A) / #U) * #(A * U) * #A :=
      mul_le_mul_of_nonneg_right hpp_q hApos.le
    have hstep3 : ((#(U * A) : ℚ≥0) / #U) * #(A * U) * #A ≤
        ((#(A⁻¹ * A) : ℚ≥0) / #A⁻¹) * #(A * A⁻¹) * #A := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (hUmin A⁻¹ hAinv_mem) ?_
        (by positivity) (by positivity)) (by positivity)
      exact_mod_cast card_le_card (mul_subset_mul_left hUAinv)
    have hfin_q : (#(A * A) : ℚ≥0) * #A < #(A / A) * #(A / A) := by
      calc
        (#(A * A) : ℚ≥0) * #A < (#(A * A * U) : ℚ≥0) * #A := hstep1
        _ ≤ (#(U * A) / #U) * #(A * U) * #A := hstep2
        _ ≤ (#(A⁻¹ * A) / #A⁻¹) * #(A * A⁻¹) * #A := hstep3
        _ = #(A / A) * #(A / A) := by
          rw [heq2, heq3, card_inv, mul_right_comm, div_mul_cancel₀ _ hApos.ne']
    exact_mod_cast show ((#(A * A) * #A : ℕ) : ℚ≥0) < (#(A / A) ^ 2 : ℕ) by
      push_cast; simpa only [sq] using hfin_q

/-- Strict doubling-constant inequality `σₘ[A] < δₘ[A] ^ 2` for `2 ≤ #A` in a torsion-free
commutative group. -/
@[to_additive
/-- Strict doubling-constant inequality `σ[A] < δ[A] ^ 2` for `2 ≤ #A` in a torsion-free
additive commutative group. -/]
theorem mulConst_lt_divConst_sq_of_isMulTorsionFree (hA : 2 ≤ #A) : σₘ[A] < δₘ[A] ^ 2 := by
  refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℚ≥0) ≤ #A * #A)
  calc
    σₘ[A] * (#A * #A) = #(A * A) * #A := by rw [← mul_assoc, mulConst_mul_card]
    _ < #(A / A) * #(A / A) := by
      exact_mod_cast by
        simpa only [sq] using card_mul_mul_card_lt_card_div_sq_of_isMulTorsionFree hA
    _ = δₘ[A] ^ 2 * (#A * #A) := by rw [← divConst_mul_card]; ring

/-- Strict upper sum–difference exponent bound `mulDivExponent A < 2` for `2 ≤ #A` in a
torsion-free commutative group. -/
@[to_additive
/-- Strict upper sum–difference exponent bound `addSubExponent A < 2` for `2 ≤ #A` in a
torsion-free additive commutative group. -/]
theorem mulDivExponent_lt_two_of_isMulTorsionFree (hA : 2 ≤ #A) :
    mulDivExponent A < 2 := by
  have hσ : 1 < σₘ[A] := one_lt_mulConst_of_isMulTorsionFree hA
  have hδ : 1 < δₘ[A] := one_lt_divConst_of_isMulTorsionFree hA
  have hσ_pos : (0 : ℝ) < (σₘ[A] : ℝ) := zero_lt_one.trans (by exact_mod_cast hσ)
  have hδ_pos : (0 : ℝ) < (δₘ[A] : ℝ) := zero_lt_one.trans (by exact_mod_cast hδ)
  have hlogδ_pos : 0 < Real.log (δₘ[A] : ℝ) := Real.log_pos (by exact_mod_cast hδ)
  have hstrict : (σₘ[A] : ℝ) < (δₘ[A] : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast mulConst_lt_divConst_sq_of_isMulTorsionFree hA
  have hlog : Real.log (σₘ[A] : ℝ) < 2 * Real.log (δₘ[A] : ℝ) := by
    calc
      Real.log (σₘ[A] : ℝ) < Real.log ((δₘ[A] : ℝ) ^ (2 : ℝ)) := Real.log_lt_log hσ_pos hstrict
      _ = 2 * Real.log (δₘ[A] : ℝ) := by rw [Real.log_rpow hδ_pos]
  rw [mulDivExponent_def, div_lt_iff₀ hlogδ_pos]
  exact hlog

/-- Non-strict upper sum–difference exponent bound `mulDivExponent A ≤ 2` for `2 ≤ #A` in a
torsion-free commutative group. -/
@[to_additive
/-- Non-strict upper sum–difference exponent bound `addSubExponent A ≤ 2` for `2 ≤ #A` in a
torsion-free additive commutative group. -/]
theorem mulDivExponent_le_two_of_isMulTorsionFree (hA : 2 ≤ #A) :
    mulDivExponent A ≤ 2 :=
  (mulDivExponent_lt_two_of_isMulTorsionFree hA).le

end TorsionFreeCommGroup

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- In `ℤ`, the two-element set `{0, 1}` has exact additive sum–difference exponent `1`. -/
theorem addSubExponent_pair_zero_one_int : ({0, 1} : Finset ℤ).addSubExponent = 1 := by
  have hadd : #(({0, 1} : Finset ℤ) + {0, 1}) = 3 := by decide
  have hsub : #(({0, 1} : Finset ℤ) - {0, 1}) = 3 := by decide
  have hcard : #({0, 1} : Finset ℤ) = 2 := by decide
  have hσδ : (σ[({0, 1} : Finset ℤ)] : ℝ) = (δ[({0, 1} : Finset ℤ)] : ℝ) := by
    rw [cast_addConst, cast_subConst, hadd, hsub]
  have hlog_ne : Real.log (δ[({0, 1} : Finset ℤ)] : ℝ) ≠ 0 := by
    have hδ_gt : (1 : ℝ) < (δ[({0, 1} : Finset ℤ)] : ℝ) := by
      rw [cast_subConst, hsub, hcard]
      norm_num
    exact (Real.log_pos hδ_gt).ne'
  rw [addSubExponent_def, hσδ, div_self hlog_ne]

end Witnesses

end Finset

namespace ZMod

open scoped Finset

/-- In the torsion group `ZMod 2`, the full subset `A = Finset.univ` satisfies `2 ≤ #A` and
`#(A + A) * #A = #(A - A) ^ 2`, showing that `[IsAddTorsionFree G]` cannot be dropped from
`Finset.card_add_mul_card_lt_card_sub_sq_of_isAddTorsionFree`. -/
theorem card_add_mul_card_eq_card_sub_sq_zmod_two :
    2 ≤ #(Finset.univ : Finset (ZMod 2)) ∧
      #((Finset.univ : Finset (ZMod 2)) + Finset.univ) * #(Finset.univ : Finset (ZMod 2)) =
        #((Finset.univ : Finset (ZMod 2)) - Finset.univ) ^ 2 := by
  decide

end ZMod
