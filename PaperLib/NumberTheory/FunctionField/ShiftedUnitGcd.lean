module

public import PaperLib.NumberTheory.FunctionField.MasonStothers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
public import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.RingTheory.Kaehler.PBasis

/-!
# Shifted-Unit Greatest Common Divisors, Punctured Euler Characteristics, and Plane-Curve Places

Standard Lean axioms for greatest common divisors `(1 - u)₀ ⊓ (1 - v)₀` of shifted units in an
algebraic function field `F / k`, multiplicative independence modulo constants, punctured Euler
characteristics `|S| + 2g - 2`, rational-place specialization bounds, Castelnuovo bidegree genus
bounds, canonical plane-curve function fields, and positive-characteristic sharpness witnesses.

## Main declarations

* `TauCeti.IsMulIndepModConstants`, `TauCeti.shiftedUnitZeros`, `TauCeti.shiftedUnitGcdDivisor`,
  `TauCeti.unitPairEulerChar`, `TauCeti.torusSubgroupZeros`,
  `TauCeti.degree_shiftedUnitZeros_eq_functionFieldHeight`,
  `TauCeti.degree_shiftedUnitGcdDivisor_le_min_height`,
  `TauCeti.three_le_card_divisorSupport_union_of_isMulIndepModConstants`,
  `TauCeti.one_le_unitPairEulerChar_of_isMulIndepModConstants`,
  `TauCeti.degree_shiftedUnitGcdDivisor_le_of_le_twelve_or_min_height_le`.
* `TauCeti.card_le_degree_shiftedUnitGcdDivisor_of_valuation_sub_lt_one`,
  `TauCeti.genus_le_mul_functionFieldHeight_sub_one`,
  `TauCeti.exists_place_valuation_sub_lt_one_of_aeval_eq_zero`,
  `TauCeti.functionFieldHeight_le_degreeOf_one_of_aeval_eq_zero`,
  `TauCeti.exists_functionField_of_irreducible_mvPolynomial`,
  `TauCeti.exists_mulDep_counterexample_corvajaZannier`,
  `TauCeti.exists_posChar_linear_term_sharp_ratFunc`,
  `TauCeti.exists_curve_subgroup_omitting_degrees_counterexample`.

## References

* Ilya V. Vyugin, *On the structure of solutions graph of the Markoff-Hurwitz equation and
  recurrence sequences*, arXiv:2509.19289 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IntermediateField Polynomial Polynomial.Bivariate
open Polynomial KaehlerDifferential

namespace TauCeti

open AlgebraicGeometry

universe u v

section DefinitionsAndBasicBounds

/-- Multiplicative independence of `u, v : Fˣ` modulo the constant subgroup `kˣ`: for `(a, b) ∈ ℤ²`,
`u ^ a * v ^ b ∈ k` implies `a = 0` and `b = 0`. -/
def IsMulIndepModConstants (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
    (u v : Fˣ) : Prop :=
  ∀ a b : ℤ, ((u ^ a * v ^ b : Fˣ) : F) ∈ Set.range (algebraMap k F) → a = 0 ∧ b = 0

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- Definitional characterization of `IsMulIndepModConstants`. -/
theorem isMulIndepModConstants_iff {u v : Fˣ} :
    IsMulIndepModConstants k F u v ↔
      ∀ a b : ℤ, ((u ^ a * v ^ b : Fˣ) : F) ∈ Set.range (algebraMap k F) → a = 0 ∧ b = 0 :=
  Iff.rfl

/-- Symmetry of `IsMulIndepModConstants`. -/
theorem IsMulIndepModConstants.symm {u v : Fˣ} (h : IsMulIndepModConstants k F u v) :
    IsMulIndepModConstants k F v u := fun a b hab ↦
  (h b a (by simpa only [mul_comm] using hab)).symm

/-- If `u, v` are multiplicatively independent modulo `kˣ`, then `u ∉ k`. -/
theorem IsMulIndepModConstants.left_notMem_range {u v : Fˣ} (h : IsMulIndepModConstants k F u v) :
    (u : F) ∉ Set.range (algebraMap k F) := fun hu ↦
  one_ne_zero (h 1 0 (by simpa using hu)).1

/-- If `u, v` are multiplicatively independent modulo `kˣ`, then `v ∉ k`. -/
theorem IsMulIndepModConstants.right_notMem_range {u v : Fˣ} (h : IsMulIndepModConstants k F u v) :
    (v : F) ∉ Set.range (algebraMap k F) := h.symm.left_notMem_range

/-- If `u, v` are multiplicatively independent modulo `kˣ`, then `1 - u ≠ 0`. -/
theorem IsMulIndepModConstants.one_sub_left_ne_zero {u v : Fˣ}
    (h : IsMulIndepModConstants k F u v) : (1 : F) - (u : F) ≠ 0 := fun h0 ↦
  h.left_notMem_range ⟨1, by rw [map_one]; exact sub_eq_zero.mp h0⟩

/-- If `u, v` are multiplicatively independent modulo `kˣ`, then `1 - v ≠ 0`. -/
theorem IsMulIndepModConstants.one_sub_right_ne_zero {u v : Fˣ}
    (h : IsMulIndepModConstants k F u v) : (1 : F) - (v : F) ≠ 0 := h.symm.one_sub_left_ne_zero

/-- Nonzero powers preserve `IsMulIndepModConstants`. -/
theorem IsMulIndepModConstants.pow {u v : Fˣ} (h : IsMulIndepModConstants k F u v) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) : IsMulIndepModConstants k F (u ^ m) (v ^ n) := fun a b hab ↦ by
  obtain ⟨ha, hb⟩ := h (m * a) (n * b) (by simpa only [zpow_mul, zpow_natCast] using hab)
  exact ⟨(mul_eq_zero.mp ha).resolve_left (Int.natCast_ne_zero.mpr hm),
    (mul_eq_zero.mp hb).resolve_left (Int.natCast_ne_zero.mpr hn)⟩

/-- Inversion in the first factor preserves `IsMulIndepModConstants`. -/
theorem IsMulIndepModConstants.inv_left {u v : Fˣ} (h : IsMulIndepModConstants k F u v) :
    IsMulIndepModConstants k F u⁻¹ v := fun a b hab ↦ by
  obtain ⟨ha, hb⟩ := h (-a) b (by simpa only [inv_zpow, zpow_neg] using hab)
  exact ⟨neg_eq_zero.mp ha, hb⟩

/-- The zero divisor `(1 - u)₀` of the shifted unit `1 - u` (guarded by `hu : 1 - u ≠ 0`). -/
noncomputable def shiftedUnitZeros (hF : IsFunctionField k F) {u : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) : Divisor k F :=
  Divisor.zeros hF (Units.mk0 ((1 : F) - (u : F)) hu)

@[simp]
theorem coeff_shiftedUnitZeros (hF : IsFunctionField k F) {u : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) (P : Place k F) :
    (shiftedUnitZeros hF hu).coeff P = max (P.ord ((1 : F) - (u : F))) 0 := by
  simp [shiftedUnitZeros]

/-- The greatest common zero divisor `(1 - u)₀ ⊓ (1 - v)₀` of two shifted units `1 - u` and
`1 - v` in `F / k`. -/
noncomputable def shiftedUnitGcdDivisor (hF : IsFunctionField k F) {u v : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) (hv : (1 : F) - (v : F) ≠ 0) : Divisor k F :=
  shiftedUnitZeros hF hu ⊓ shiftedUnitZeros hF hv

@[simp]
theorem coeff_shiftedUnitGcdDivisor (hF : IsFunctionField k F) {u v : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) (hv : (1 : F) - (v : F) ≠ 0) (P : Place k F) :
    (shiftedUnitGcdDivisor hF hu hv).coeff P =
      min (max (P.ord ((1 : F) - (u : F))) 0) (max (P.ord ((1 : F) - (v : F))) 0) := by
  simp [shiftedUnitGcdDivisor]

/-- Effectivity `0 ≤ (1 - u)₀ ⊓ (1 - v)₀`. -/
theorem shiftedUnitGcdDivisor_nonneg (hF : IsFunctionField k F) {u v : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) (hv : (1 : F) - (v : F) ≠ 0) :
    0 ≤ shiftedUnitGcdDivisor hF hu hv :=
  le_inf (Divisor.zeros_nonneg hF _) (Divisor.zeros_nonneg hF _)

/-- Symmetry of `shiftedUnitGcdDivisor`. -/
theorem shiftedUnitGcdDivisor_comm (hF : IsFunctionField k F) {u v : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) (hv : (1 : F) - (v : F) ≠ 0) :
    shiftedUnitGcdDivisor hF hu hv = shiftedUnitGcdDivisor hF hv hu := inf_comm _ _

/-- Any place `P` at which `1 - u` vanishes satisfies `P.ord u = 0` (`P ∉ divisorSupport hF u`). -/
theorem ord_eq_zero_of_ord_one_sub_pos {u : Fˣ} {P : Place k F}
    (hpos : 0 < P.ord ((1 : F) - (u : F))) : P.ord (u : F) = 0 := by
  have h1u : (1 : F) - (u : F) ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have heq : (u : F) = 1 + -((1 : F) - (u : F)) := by ring
  rw [heq, P.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr h1u)
    (by rw [P.ord_one, P.ord_neg]; omega), P.ord_one, P.ord_neg]
  omega

/-- Every place in the support of `(1 - u)₀ ⊓ (1 - v)₀` lies outside `supp(u) ∪ supp(v)`. -/
theorem notMem_divisorSupport_of_mem_support_shiftedUnitGcdDivisor (hF : IsFunctionField k F)
    {u v : Fˣ} {hu : (1 : F) - (u : F) ≠ 0} {hv : (1 : F) - (v : F) ≠ 0} {P : Place k F}
    (hP : P ∈ (shiftedUnitGcdDivisor hF hu hv).support) :
    P ∉ divisorSupport hF u ∪ divisorSupport hF v := by
  have hne := WeilDivisor.mem_support_iff.mp hP
  rw [coeff_shiftedUnitGcdDivisor] at hne
  simp [ord_eq_zero_of_ord_one_sub_pos (P := P) (u := u) (by omega),
    ord_eq_zero_of_ord_one_sub_pos (P := P) (u := v) (by omega)]

/-- The degree of `(1 - u)₀` equals the global height `H_{F/k}(u)`. -/
@[simp]
theorem degree_shiftedUnitZeros_eq_functionFieldHeight (hF : IsFunctionField k F) {u : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) :
    Divisor.degree (shiftedUnitZeros hF hu) = (functionFieldHeight hF (u : F) : ℤ) := by
  let w := Units.mk0 ((1 : F) - (u : F)) hu
  rw [shiftedUnitZeros, Divisor.degree_zeros_eq_degree_poles hF w,
    Divisor.poles_eq_of_add_eq_one hF (sub_add_cancel 1 (u : F)),
    ← natCast_functionFieldHeight_units_eq_degree_poles]

/-- **Elementary bound (under standard Lean axioms)**: `deg((1 - u)₀ ⊓ (1 - v)₀) ≤ min(H_{F/k}(u),
  H_{F/k}(v))`. -/
theorem degree_shiftedUnitGcdDivisor_le_min_height (hF : IsFunctionField k F) {u v : Fˣ}
    (hu : (1 : F) - (u : F) ≠ 0) (hv : (1 : F) - (v : F) ≠ 0) :
    Divisor.degree (shiftedUnitGcdDivisor hF hu hv) ≤
      min (functionFieldHeight hF (u : F) : ℤ) (functionFieldHeight hF (v : F) : ℤ) := by
  refine le_min ?_ ?_
  · exact degree_shiftedUnitZeros_eq_functionFieldHeight hF hu ▸ Divisor.degree_le_of_le inf_le_left
  · exact degree_shiftedUnitZeros_eq_functionFieldHeight hF hv ▸
      Divisor.degree_le_of_le inf_le_right

/-- The punctured Euler characteristic `χ(u, v) = deg(supp(u) ∪ supp(v)) + 2g - 2 ∈ ℤ` of the curve
punctured at all zeros and poles of `u` and `v`. -/
noncomputable def unitPairEulerChar (hF : IsFunctionField k F) (u v : Fˣ) : ℤ :=
  (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) +
    2 * (genus k F : ℤ) - 2

/-- Definitional unfolding of `unitPairEulerChar`. -/
theorem unitPairEulerChar_def (hF : IsFunctionField k F) (u v : Fˣ) :
    unitPairEulerChar hF u v =
      (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) +
        2 * (genus k F : ℤ) - 2 := rfl

/-- Symmetry of `unitPairEulerChar`. -/
theorem unitPairEulerChar_comm (hF : IsFunctionField k F) (u v : Fˣ) :
    unitPairEulerChar hF u v = unitPairEulerChar hF v u := by
  simp only [unitPairEulerChar_def, Finset.union_comm]

/-- Nonzero powers preserve `unitPairEulerChar`: `χ(u ^ m, v ^ n) = χ(u, v)` for `m ≠ 0, n ≠ 0`. -/
theorem unitPairEulerChar_pow (hF : IsFunctionField k F) (u v : Fˣ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    unitPairEulerChar hF (u ^ m) (v ^ n) = unitPairEulerChar hF u v := by
  rw [unitPairEulerChar_def, divisorSupport_pow hF u hm, divisorSupport_pow hF v hn,
    ← unitPairEulerChar_def]

/-- Over an algebraically closed constant field `k`, every place is rational (`deg P = 1`), so
`unitPairEulerChar hF u v = |supp(u) ∪ supp(v)| + 2g - 2`. -/
theorem unitPairEulerChar_eq_card_of_isAlgClosed [IsAlgClosed k] (hF : IsFunctionField k F)
    (u v : Fˣ) :
    unitPairEulerChar hF u v =
      ((divisorSupport hF u ∪ divisorSupport hF v).card : ℤ) + 2 * (genus k F : ℤ) - 2 := by
  have hdeg : Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) =
      (divisorSupport hF u ∪ divisorSupport hF v).card := by
    rw [Divisor.placeSetDegree_def, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun P _ ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  rw [unitPairEulerChar_def, hdeg]

/-- **Product-formula support lower bound**: over an exact constant field `k`, if `u, v : Fˣ` are
multiplicatively independent modulo `kˣ`, then `|supp(u) ∪ supp(v)| ≥ 3`. -/
theorem three_le_card_divisorSupport_union_of_isMulIndepModConstants (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {u v : Fˣ} (hind : IsMulIndepModConstants k F u v) :
    3 ≤ (divisorSupport hF u ∪ divisorSupport hF v).card := by
  have hu_tr : Transcendental k (u : F) := by
    rw [Transcendental, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]
    exact hind.left_notMem_range
  obtain ⟨P₁, hP₁⟩ := Place.exists_ord_pos hF hu_tr
  obtain ⟨P₂, hP₂⟩ := Place.exists_ord_neg hF hu_tr
  have hne₁₂ : P₁ ≠ P₂ := fun h ↦ by subst h; omega
  set S := divisorSupport hF u ∪ divisorSupport hF v
  have hP₁S : P₁ ∈ S := Finset.mem_union_left _ ((mem_divisorSupport_iff hF).mpr (by omega))
  have hP₂S : P₂ ∈ S := Finset.mem_union_left _ ((mem_divisorSupport_iff hF).mpr (by omega))
  by_contra hlt
  have hsub : S ⊆ ({P₁, P₂} : Finset (Place k F)) := fun Q hQS ↦ by
    by_contra hQnot
    have hcard : ({Q, P₁, P₂} : Finset (Place k F)).card ≤ S.card :=
      Finset.card_le_card fun R hR ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> assumption
    rw [Finset.card_insert_of_notMem hQnot, Finset.card_insert_of_notMem (by simp [hne₁₂]),
      Finset.card_singleton] at hcard
    omega
  let a : ℤ := P₁.ord (v : F)
  let b : ℤ := -P₁.ord (u : F)
  let w : Fˣ := u ^ a * v ^ b
  have hord_ne_P₂ : ∀ Q : Place k F, Q ≠ P₂ → Q.ord (w : F) = 0 := fun Q hQ₂ ↦ by
    rw [show (w : F) = ((u ^ a : Fˣ) : F) * ((v ^ b : Fˣ) : F) from Units.val_mul _ _,
      Q.ord_mul (Units.ne_zero _) (Units.ne_zero _),
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Q.ord_zpow, Q.ord_zpow]
    by_cases hQS : Q ∈ S
    · rcases Finset.mem_insert.mp (hsub hQS) with rfl | hQP₂
      · dsimp only [a, b]; ring
      · exact (hQ₂ (Finset.mem_singleton.mp hQP₂)).elim
    · simp only [S, Finset.mem_union, mem_divisorSupport_iff, not_or, not_not] at hQS
      rw [hQS.1, hQS.2]; ring
  have hsupp_w : (Divisor.principal hF w).support ⊆ {P₂} := fun Q hQ ↦
    Finset.mem_singleton.mpr (by_contra fun hne ↦
      (Divisor.mem_support_principal_iff hF).mp hQ (hord_ne_P₂ Q hne))
  have hdeg0 : Divisor.degree (Divisor.principal hF w) = 0 := Divisor.degree_principal hF w
  rw [Divisor.degree_eq_sum_support, Finset.sum_subset hsupp_w (fun Q _ hnot ↦ by
      have h0 : (Divisor.principal hF w).coeff Q = 0 :=
        not_not.mp (WeilDivisor.mem_support_iff.not.mp hnot)
      change (Divisor.principal hF w).coeff Q * (Q.degree : ℤ) = 0
      rw [h0, zero_mul]),
    Finset.sum_singleton] at hdeg0
  change (Divisor.principal hF w).coeff P₂ * (P₂.degree : ℤ) = 0 at hdeg0
  rw [Divisor.coeff_principal] at hdeg0
  have hP₂_deg : (P₂.degree : ℤ) ≠ 0 := by
    have := P₂.one_le_degree_of_isFunctionField hF; omega
  have hP₂_ord : P₂.ord (w : F) = 0 := (mul_eq_zero.mp hdeg0).resolve_right hP₂_deg
  have hprinc0 : Divisor.principal hF w = 0 := WeilDivisor.ext fun Q ↦ by
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zero]
    exact if h : Q = P₂ then h ▸ hP₂_ord else hord_ne_P₂ Q h
  have hb0 : b = 0 := (hind a b ((Divisor.principal_eq_zero_iff hF hex (z := w)).mp hprinc0)).2
  dsimp only [b] at hb0
  omega

/-- **Positivity of the punctured Euler characteristic**: over an exact constant field `k`, if
`u, v : Fˣ` are multiplicatively independent modulo `kˣ`, then `1 ≤ unitPairEulerChar hF u v`. -/
theorem one_le_unitPairEulerChar_of_isMulIndepModConstants (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {u v : Fˣ} (hind : IsMulIndepModConstants k F u v) :
    1 ≤ unitPairEulerChar hF u v := by
  have hcard := three_le_card_divisorSupport_union_of_isMulIndepModConstants hF hex hind
  have hle : (divisorSupport hF u ∪ divisorSupport hF v).card ≤
      Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) := by
    rw [Finset.card_eq_sum_ones, Divisor.placeSetDegree_def]
    exact Finset.sum_le_sum fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  rw [unitPairEulerChar_def]
  omega

/-- **Small-prime and bounded-height base case of Corvaja–Zannier (under standard Lean axioms)**:
  over an exact constant
field `k`, if `u, v : Fˣ` are multiplicatively independent modulo `kˣ` and `1 ≤ p` satisfies
`p ≤ 12 ∨ min (functionFieldHeight hF (u : F)) (functionFieldHeight hF (v : F)) ≤ 54`, then the
exact Corvaja–Zannier GCD bound holds unconditionally under standard Lean axioms. -/
theorem degree_shiftedUnitGcdDivisor_le_of_le_twelve_or_min_height_le
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {u v : Fˣ} (hind : IsMulIndepModConstants k F u v) {p : ℕ} (hp_pos : 1 ≤ p)
    (hbase : p ≤ 12 ∨
      min (functionFieldHeight hF (u : F)) (functionFieldHeight hF (v : F)) ≤ 54) :
    (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) : ℝ) ≤
      max
        (3 * (2 * (functionFieldHeight hF (u : F) : ℝ) *
            (functionFieldHeight hF (v : F) : ℝ) *
            (unitPairEulerChar hF u v : ℝ)) ^ ((1 : ℝ) / 3))
        (12 * (functionFieldHeight hF (u : F) : ℝ) *
          (functionFieldHeight hF (v : F) : ℝ) / (p : ℝ)) := by
  have hu_tr : Transcendental k (u : F) :=
    (hF.isAlgebraic_iff_mem_range_algebraMap hF hex).not.mpr hind.left_notMem_range
  have hv_tr : Transcendental k (v : F) :=
    (hF.isAlgebraic_iff_mem_range_algebraMap hF hex).not.mpr hind.right_notMem_range
  have : FiniteDimensional k⟮(u : F)⟯ F := hF.finiteDimensional_adjoin hu_tr
  have : FiniteDimensional k⟮(v : F)⟯ F := hF.finiteDimensional_adjoin hv_tr
  have hHu : 1 ≤ functionFieldHeight hF (u : F) := by
    rw [functionFieldHeight_eq_finrank_adjoin hF hu_tr]; exact Module.finrank_pos
  have hHv : 1 ≤ functionFieldHeight hF (v : F) := by
    rw [functionFieldHeight_eq_finrank_adjoin hF hv_tr]; exact Module.finrank_pos
  have hdeg := degree_shiftedUnitGcdDivisor_le_min_height hF
    hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero
  rcases hbase with hp12 | hmin
  · have hdu : (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) : ℝ) ≤ (functionFieldHeight hF (u : F) : ℝ) := by
      exact_mod_cast hdeg.trans (min_le_left _ _)
    refine hdu.trans (le_trans ?_ (le_max_right _ _))
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hp12R : (p : ℝ) ≤ 12 := by exact_mod_cast hp12
    have hHvR : (1 : ℝ) ≤ (functionFieldHeight hF (v : F) : ℝ) := by exact_mod_cast hHv
    have hHuR : (0 : ℝ) ≤ (functionFieldHeight hF (u : F) : ℝ) := Nat.cast_nonneg _
    rw [le_div_iff₀ hpR]; nlinarith
  · set m := min (functionFieldHeight hF (u : F)) (functionFieldHeight hF (v : F))
    have hdeg_m : Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) ≤ (m : ℤ) := by dsimp only [m]; omega
    have hdm : (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdeg_m
    refine hdm.trans (le_trans ?_ (le_max_left _ _))
    have hm54 : (m : ℝ) ≤ 54 := by exact_mod_cast hmin
    have hmHu : (m : ℝ) ≤ (functionFieldHeight hF (u : F) : ℝ) := by
      exact_mod_cast Nat.min_le_left _ _
    have hmHv : (m : ℝ) ≤ (functionFieldHeight hF (v : F) : ℝ) := by
      exact_mod_cast Nat.min_le_right _ _
    have hχR : (1 : ℝ) ≤ (unitPairEulerChar hF u v : ℝ) := by
      exact_mod_cast one_le_unitPairEulerChar_of_isMulIndepModConstants hF hex hind
    have hmul_uv : (m : ℝ) ^ 2 ≤ (functionFieldHeight hF (u : F) : ℝ) *
        (functionFieldHeight hF (v : F) : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hprod_ge : 2 * (m : ℝ) ^ 2 ≤ 2 * ((functionFieldHeight hF (u : F) : ℝ) *
        (functionFieldHeight hF (v : F) : ℝ)) * (unitPairEulerChar hF u v : ℝ) := by
      nlinarith [sq_nonneg (m : ℝ)]
    rw [← mul_assoc] at hprod_ge
    by_contra! hlt
    have h3 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)
    rw [mul_pow, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (by linarith [sq_nonneg (m : ℝ)]) (by decide)] at h3
    nlinarith [sq_nonneg (m : ℝ)]

end DefinitionsAndBasicBounds

section PlacesAndPlaneCurves

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- For a bivariate polynomial `φ : MvPolynomial (Fin 2) E` over a finite field `E` and subgroups
`L, H ≤ Eˣ`, the finite set of torus subgroup zeros
`{(x, y) ∈ Eˣ × Eˣ | x ∈ L ∧ y ∈ H ∧ φ(x, y) = 0}`. -/
noncomputable def torusSubgroupZeros {E : Type*} [Field E] [Fintype E]
    (φ : MvPolynomial (Fin 2) E) (L H : Subgroup Eˣ) : Finset (Eˣ × Eˣ) := by
  classical
  exact Finset.univ.filter fun p : Eˣ × Eˣ ↦
    p.1 ∈ L ∧ p.2 ∈ H ∧ MvPolynomial.eval ![(p.1 : E), (p.2 : E)] φ = 0

/-- Membership characterization for `torusSubgroupZeros`. -/
@[simp]
theorem mem_torusSubgroupZeros {E : Type*} [Field E] [Fintype E]
    {φ : MvPolynomial (Fin 2) E} {L H : Subgroup Eˣ} {p : Eˣ × Eˣ} :
    p ∈ torusSubgroupZeros φ L H ↔
      p.1 ∈ L ∧ p.2 ∈ H ∧ MvPolynomial.eval ![(p.1 : E), (p.2 : E)] φ = 0 := by
  classical
  simp [torusSubgroupZeros]

/-- If `x : F` is congruent modulo `𝔪_P` to an `m`-th root of unity `a ∈ k` (`m ≥ 1`) and
`1 - x ^ m ≠ 0`, then `1 - x ^ m` has positive order at `P`. -/
theorem one_le_ord_one_sub_pow_of_valuation_sub_lt_one {P : Place k F} {x : F} {a : k} {m : ℕ}
    (hm : 1 ≤ m) (ha : a ^ m = 1) (hval : P.valuation (x - algebraMap k F a) < 1)
    (hne : 1 - x ^ m ≠ 0) : 1 ≤ P.ord (1 - x ^ m) := by
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at ha; exact zero_ne_one ha
  have hx_val : P.valuation x ≤ 1 := by
    rw [show x = (x - algebraMap k F a) + algebraMap k F a by ring]
    exact (P.valuation.map_add _ _).trans (max_le hval.le (P.isTrivialOn.eq_one a ha0).le)
  have hx_int : x ∈ P.integers := P.mem_integers_iff.mpr hx_val
  have hgeom : 1 - x ^ m =
      (algebraMap k F a - x) * ∑ i ∈ Finset.range m, (algebraMap k F a) ^ i * x ^ (m - 1 - i) := by
    have h := (geom_sum₂_mul (algebraMap k F a) x m).symm
    rw [← map_pow, ha, map_one] at h
    linear_combination h
  have hsum_le :
      P.valuation (∑ i ∈ Finset.range m, (algebraMap k F a) ^ i * x ^ (m - 1 - i)) ≤ 1 :=
    P.mem_integers_iff.mp <| sum_mem fun i _ ↦
      mul_mem (pow_mem (P.algebraMap_mem_integers a) _) (pow_mem hx_int _)
  have hlt1 : P.valuation (1 - x ^ m) < 1 := by
    rw [hgeom, map_mul]
    exact (mul_le_of_le_one_right' hsum_le).trans_lt (by rwa [← neg_sub, Valuation.map_neg])
  have hpos := (P.valuation_lt_one_iff_ord_pos hne).mp hlt1
  omega

/-- **Place specialization bound**: if `ι : α → Place k F` is injective on `T : Finset α`, and at
each `P = ι t` (`t ∈ T`) the functions `x, y : Fˣ` specialize modulo `𝔪_P` to `m`-th and `n`-th
roots of unity in `k`, then `T.card ≤ deg((1 - x ^ m)₀ ⊓ (1 - y ^ n)₀)`. -/
theorem card_le_degree_shiftedUnitGcdDivisor_of_valuation_sub_lt_one
    (hF : IsFunctionField k F) {x y : Fˣ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hu : (1 : F) - ((x ^ m : Fˣ) : F) ≠ 0) (hv : (1 : F) - ((y ^ n : Fˣ) : F) ≠ 0)
    {α : Type*} (T : Finset α) (ι : α → Place k F) (hinj : Set.InjOn ι T)
    (hspec : ∀ t ∈ T, ∃ a b : k, a ^ m = 1 ∧ b ^ n = 1 ∧
      (ι t).valuation ((x : F) - algebraMap k F a) < 1 ∧
      (ι t).valuation ((y : F) - algebraMap k F b) < 1) :
    (T.card : ℤ) ≤ Divisor.degree (shiftedUnitGcdDivisor hF hu hv) := by
  have hsub : T.image ι ⊆ (shiftedUnitGcdDivisor hF hu hv).support := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨t, ht, rfl⟩
    obtain ⟨a, b, ha, hb, hvx, hvy⟩ := hspec t ht
    have h1 : 1 ≤ (ι t).ord ((1 : F) - ((x ^ m : Fˣ) : F)) := by
      rw [Units.val_pow_eq_pow_val]
      exact one_le_ord_one_sub_pow_of_valuation_sub_lt_one hm ha hvx
        (by rwa [← Units.val_pow_eq_pow_val])
    have h2 : 1 ≤ (ι t).ord ((1 : F) - ((y ^ n : Fˣ) : F)) := by
      rw [Units.val_pow_eq_pow_val]
      exact one_le_ord_one_sub_pow_of_valuation_sub_lt_one hn hb hvy
        (by rwa [← Units.val_pow_eq_pow_val])
    rw [WeilDivisor.mem_support_iff, coeff_shiftedUnitGcdDivisor]
    omega
  calc (T.card : ℤ) = ((T.image ι).card : ℤ) := by rw [Finset.card_image_of_injOn hinj]
    _ ≤ ((shiftedUnitGcdDivisor hF hu hv).support.card : ℤ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ Divisor.degree (shiftedUnitGcdDivisor hF hu hv) :=
        Divisor.card_support_le_degree hF (shiftedUnitGcdDivisor_nonneg hF hu hv)

/-- **Castelnuovo bidegree genus bound**: over a perfect exact constant field `k`, if `F = k⟮x, y⟯`
with `x` and `y` both transcendental over `k`, then
`genus k F ≤ (H_{F/k}(x) - 1) * (H_{F/k}(y) - 1)`. -/
theorem genus_le_mul_functionFieldHeight_sub_one [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F} (hx : Transcendental k x) (hy : Transcendental k y)
    (hgen : k⟮x, y⟯ = ⊤) :
    genus k F ≤ (functionFieldHeight hF x - 1) * (functionFieldHeight hF y - 1) := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin hy
  have hxy : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  have htop : IntermediateField.adjoin k⟮x⟯ (Set.range (algebraMap k⟮y⟯ F)) = ⊤ :=
    top_unique (hxy ▸ IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin k⟮x⟯ _ ⟨IntermediateField.AdjoinSimple.gen k y, rfl⟩))
  have hcast := genus_le_finrank_mul_genus_add_finrank_mul_genus_add_of_perfectField
    (F₁ := k⟮x⟯) (F₂ := k⟮y⟯) hF hex htop
  rwa [genus_adjoin_simple_eq_zero, genus_adjoin_simple_eq_zero, mul_zero, mul_zero,
    add_zero, zero_add, ← functionFieldHeight_eq_finrank_adjoin hF hx,
    ← functionFieldHeight_eq_finrank_adjoin hF hy] at hcast

/-- **Valuation-domination lifting of affine plane-curve zeros to places**: let `F / k` be an
algebraic function field containing `x, y : F` with `Transcendental k x` and `φ(x, y) = 0` for an
irreducible polynomial `φ : MvPolynomial (Fin 2) k`. Then every point `(x₀, y₀) ∈ k × k` satisfying
`φ(x₀, y₀) = 0` lifts to a place `P : Place k F` at which `x ≡ x₀ (mod 𝔪_P)` and
`y ≡ y₀ (mod 𝔪_P)`. -/
theorem exists_place_valuation_sub_lt_one_of_aeval_eq_zero (hF : IsFunctionField k F)
    {φ : MvPolynomial (Fin 2) k} (hφ : Irreducible φ) {x y : F} (hx : Transcendental k x)
    (heval : MvPolynomial.aeval ![x, y] φ = 0) {x₀ y₀ : k}
    (hpt : MvPolynomial.eval ![x₀, y₀] φ = 0) :
    ∃ P : Place k F, P.valuation (x - algebraMap k F x₀) < 1 ∧
      P.valuation (y - algebraMap k F y₀) < 1 := by
  let f : MvPolynomial (Fin 2) k →ₐ[k] F := MvPolynomial.aeval ![x, y]
  let ev : MvPolynomial (Fin 2) k →+* k := MvPolynomial.eval ![x₀, y₀]
  have hker_le : RingHom.ker f.toRingHom ≤ RingHom.ker ev := by
    have hker_f : RingHom.ker f.toRingHom = Ideal.span {φ} :=
      ker_aeval_eq_span_singleton_of_irreducible hφ hx heval
    rw [hker_f, Ideal.span_singleton_le_iff_mem]
    exact hpt
  let R : Subring F := f.range.toSubring
  have hkR : ∀ c : k, algebraMap k F c ∈ R := fun c ↦ ⟨MvPolynomial.C c, by simp [f]⟩
  let g0 : MvPolynomial (Fin 2) k →+* R := f.toRingHom.rangeRestrict
  let J : Ideal (MvPolynomial (Fin 2) k) := RingHom.ker ev
  let I : Ideal R := J.map g0
  have hI_ne_top : I ≠ ⊤ := (Ideal.ne_top_iff_one I).mpr fun h1 ↦ by
    obtain ⟨p, hpJ, hp1⟩ :=
      (Ideal.mem_map_iff_of_surjective g0 f.toRingHom.rangeRestrict_surjective).mp h1
    have hp_sub : p - 1 ∈ RingHom.ker f.toRingHom := by
      rw [RingHom.mem_ker, map_sub, map_one]
      exact sub_eq_zero.mpr (congrArg Subtype.val hp1)
    have h1J : (1 : MvPolynomial (Fin 2) k) ∈ J := by
      rw [show (1 : MvPolynomial (Fin 2) k) = p - (p - 1) by ring]
      exact J.sub_mem hpJ (hker_le hp_sub)
    exact one_ne_zero (map_one ev ▸ RingHom.mem_ker.mp h1J)
  let dx : R := g0 (MvPolynomial.X 0 - MvPolynomial.C x₀)
  let dy : R := g0 (MvPolynomial.X 1 - MvPolynomial.C y₀)
  have hdx_mem : dx ∈ I := Ideal.mem_map_of_mem g0 (by simp [J, ev])
  have hdy_mem : dy ∈ I := Ideal.mem_map_of_mem g0 (by simp [J, ev])
  have hdx_ne : dx ≠ 0 := fun h0 ↦ by
    have hval : f (MvPolynomial.X 0 - MvPolynomial.C x₀) = 0 := congrArg Subtype.val h0
    simp only [f, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero] at hval
    exact hx (sub_eq_zero.mp hval ▸ isAlgebraic_algebraMap x₀)
  obtain ⟨P, -, hP⟩ := Place.exists_forall_mem_integers_and_valuation_lt_one hF hkR hI_ne_top
    (Submodule.ne_bot_iff I |>.mpr ⟨dx, hdx_mem, hdx_ne⟩)
  have hPx : P.valuation (f (MvPolynomial.X 0 - MvPolynomial.C x₀)) < 1 := hP dx hdx_mem
  have hPy : P.valuation (f (MvPolynomial.X 1 - MvPolynomial.C y₀)) < 1 := hP dy hdy_mem
  exact ⟨P, by simpa [f] using hPx, by simpa [f] using hPy⟩

/-- Uniqueness of coordinates specialized modulo `𝔪_P`: if `x ≡ x₀` and `x ≡ x₁` modulo `𝔪_P`
for `x₀, x₁ ∈ k`, then `x₀ = x₁`. -/
theorem eq_of_place_valuation_sub_lt_one {P : Place k F} {x : F} {x₀ x₁ : k}
    (h₀ : P.valuation (x - algebraMap k F x₀) < 1)
    (h₁ : P.valuation (x - algebraMap k F x₁) < 1) : x₀ = x₁ :=
  P.eq_of_valuation_sub_lt_one h₀ h₁

/-- Under `Bivariate.equivMvPolynomial k`, the polynomial degree in the second variable `X₁` equals
`MvPolynomial.degreeOf 1`. -/
theorem natDegree_equivMvPolynomial_symm_eq_degreeOf_one (ψ : MvPolynomial (Fin 2) k) :
    ((Bivariate.equivMvPolynomial k).symm ψ).natDegree = ψ.degreeOf 1 := by
  let e := Bivariate.equivMvPolynomial k
  apply le_antisymm
  · conv_lhs => rw [ψ.as_sum]
    rw [map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    rw [Bivariate.equivMvPolynomial_symm_monomial]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hs)
  · rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have hcoeff : ((e.symm ψ).coeff (s 1)).coeff (s 0) = ψ.coeff s := by
      classical
      conv_lhs => rw [ψ.as_sum]
      rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      simp_rw [e, Bivariate.equivMvPolynomial_symm_monomial, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hne
        split_ifs with h1
        · rw [Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.mpr fun h0 ↦ (hne (by
            ext i; fin_cases i
            · exact h0.symm
            · exact h1.symm)).elim
        · simp
      · exact fun h ↦ (h hs).elim
    exact Polynomial.le_natDegree_of_ne_zero fun h0 ↦
      (MvPolynomial.mem_support_iff.mp hs) (by rw [← hcoeff, h0, Polynomial.coeff_zero])

/-- If `F = k⟮x, y⟯` with `Transcendental k x` and `φ(x, y) = 0` for `φ ≠ 0`, then
`H_{F/k}(x) ≤ φ.degreeOf 1`. -/
theorem functionFieldHeight_le_degreeOf_one_of_aeval_eq_zero (hF : IsFunctionField k F)
    {φ : MvPolynomial (Fin 2) k} (hφ : φ ≠ 0) {x y : F} (hx : Transcendental k x)
    (hgen : k⟮x, y⟯ = ⊤) (heval : MvPolynomial.aeval ![x, y] φ = 0) :
    functionFieldHeight hF x ≤ φ.degreeOf 1 := by
  set q := (Bivariate.equivMvPolynomial k).symm φ
  have hq : q ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hφ
  set x' := IntermediateField.AdjoinSimple.gen k x
  have hx' : Transcendental k x' :=
    (transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).mp
      (by rwa [IntermediateField.AdjoinSimple.algebraMap_gen])
  let _ : Algebra k[X] k⟮x⟯ := (Polynomial.aeval x').toRingHom.toAlgebra
  have : IsScalarTower k k[X] k⟮x⟯ := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  set qm : k⟮x⟯[X] := q.map (algebraMap k[X] k⟮x⟯)
  have hqm_ne : qm ≠ 0 := (Polynomial.map_ne_zero_iff (transcendental_iff_injective.mp hx')).mpr hq
  have hqm_eval : Polynomial.aeval y qm = 0 := by
    rw [Bivariate.aeval_map_eq_aeval_equivMvPolynomial, AlgEquiv.apply_symm_apply]
    convert heval using 2
    ext i; fin_cases i <;> simp [RingHom.algebraMap_toAlgebra, x']
  have hy_int : IsIntegral k⟮x⟯ y := isAlgebraic_iff_isIntegral.mp ⟨qm, hqm_ne, hqm_eval⟩
  have htop : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  have hfin_eq : Module.finrank k⟮x⟯ F = (minpoly k⟮x⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hy_int]
    exact (((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv).symm.finrank_eq
  rw [functionFieldHeight_eq_finrank_adjoin hF hx, hfin_eq]
  exact (Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero k⟮x⟯ y hqm_ne hqm_eval)).trans
    (Polynomial.natDegree_map_le.trans (natDegree_equivMvPolynomial_symm_eq_degreeOf_one φ).le)

/-- **Canonical function field of an irreducible bivariate polynomial**: if
`φ : MvPolynomial (Fin 2) k` is irreducible and has positive degree in both `X 0` and `X 1`, then
`F = FractionRing (k[X₀, X₁] / (φ))` is an algebraic function field over `k` generated by units
`x, y : Fˣ` satisfying `φ(x, y) = 0`, `Transcendental k x`, `Transcendental k y`,
`H_{F/k}(x) ≤ φ.degreeOf 1`, and `H_{F/k}(y) ≤ φ.degreeOf 0`. -/
theorem exists_functionField_of_irreducible_mvPolynomial {φ : MvPolynomial (Fin 2) k}
    (hφ : Irreducible φ) (hd0 : 1 ≤ φ.degreeOf 0) (hd1 : 1 ≤ φ.degreeOf 1) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (hF : IsFunctionField k F) (x y : Fˣ),
      Transcendental k (x : F) ∧ Transcendental k (y : F) ∧
      k⟮(x : F), (y : F)⟯ = ⊤ ∧
      MvPolynomial.aeval ![(x : F), (y : F)] φ = 0 ∧
      functionFieldHeight hF (x : F) ≤ φ.degreeOf 1 ∧
      functionFieldHeight hF (y : F) ≤ φ.degreeOf 0 := by
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {φ}
  have : I.IsPrime := (Ideal.span_singleton_prime hφ.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hφ)
  let A := MvPolynomial (Fin 2) k ⧸ I
  let F := FractionRing A
  let q : MvPolynomial (Fin 2) k →ₐ[k] A := Ideal.Quotient.mkₐ k I
  let ι : A →ₐ[k] F := IsScalarTower.toAlgHom k A F
  let x0 : F := ι (q (MvPolynomial.X 0)); let y0 : F := ι (q (MvPolynomial.X 1))
  have haeval : MvPolynomial.aeval ![x0, y0] = ι.comp q := by ext i; fin_cases i <;> simp [x0, y0]
  have hq0 : q φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have heval : MvPolynomial.aeval ![x0, y0] φ = 0 := by simp [haeval, hq0]
  have hpoly_mem : ∀ p : MvPolynomial (Fin 2) k, MvPolynomial.aeval ![x0, y0] p ∈ k⟮x0, y0⟯ := by
    intro p; induction p using MvPolynomial.induction_on with
    | C c => simp
    | add r s hr hs => rw [map_add]; exact add_mem hr hs
    | mul_X r i hr =>
      rw [map_mul]; refine mul_mem hr ?_; fin_cases i
      · simpa using IntermediateField.subset_adjoin k ({x0, y0} : Set F) (Or.inl rfl)
      · simpa using IntermediateField.subset_adjoin k ({x0, y0} : Set F) (Or.inr rfl)
  have hgen : k⟮x0, y0⟯ = (⊤ : IntermediateField k F) := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmemA : ∀ c : A, algebraMap A F c ∈ k⟮x0, y0⟯ := fun c ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (show algebraMap A F (Ideal.Quotient.mk I p) = MvPolynomial.aeval ![x0, y0] p by
        rw [haeval]; rfl) ▸ hpoly_mem p
    exact div_mem (hmemA a) (hmemA b)
  have hnot_dvd_var : ∀ (ψ : MvPolynomial (Fin 2) k), 1 ≤ ψ.degreeOf 1 →
      ∀ p : k[X], p ≠ 0 → ¬ ψ ∣ Polynomial.aeval (MvPolynomial.X 0) p := by
    intro ψ hψ1 p hp0 ⟨r, hr⟩
    let j0 : k[X] →ₐ[k] MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X 0)
    have hj0_left : (MvPolynomial.aeval ![Polynomial.X, (0 : k[X])]).comp j0 = AlgHom.id k k[X] :=
      Polynomial.algHom_ext (by simp [j0])
    have hj0_ne : j0 p ≠ 0 := fun h0 ↦ hp0 <| by
      simpa [h0] using (DFunLike.congr_fun hj0_left p).symm
    have hj0_deg : ∀ s : k[X], (j0 s).degreeOf 1 = 0 := fun s ↦ by
      induction s using Polynomial.induction_on' with
      | add s₁ s₂ hs₁ hs₂ =>
        rw [map_add]; have := MvPolynomial.degreeOf_add_le 1 (j0 s₁) (j0 s₂); omega
      | monomial n c =>
        simp only [j0, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
        rw [show c • (1 : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 ^ n =
          MvPolynomial.C c * MvPolynomial.X 0 ^ n by simp [MvPolynomial.smul_eq_C_mul],
          MvPolynomial.degreeOf_mul_X_pow_of_ne n (by decide), MvPolynomial.degreeOf_C]
    have hψ_ne : ψ ≠ 0 := by intro h0; simp [h0] at hψ1
    have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hj0_ne)
    let e := Bivariate.equivMvPolynomial k
    have hdeg_prod := congrArg (fun u ↦ (e.symm u).natDegree) hr
    rw [natDegree_equivMvPolynomial_symm_eq_degreeOf_one (j0 p), hj0_deg p, map_mul,
      Polynomial.natDegree_mul ((map_ne_zero_iff _ e.symm.injective).mpr hψ_ne)
        ((map_ne_zero_iff _ e.symm.injective).mpr hr_ne),
      natDegree_equivMvPolynomial_symm_eq_degreeOf_one ψ] at hdeg_prod; omega
  have hx_tr : Transcendental k x0 := transcendental_iff.mpr fun p hp0 ↦ by
    by_contra hp_ne
    have hcomp : (MvPolynomial.aeval ![x0, y0]).comp
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
        Polynomial.aeval x0 := Polynomial.algHom_ext (by simp)
    have hev0 := (DFunLike.congr_fun hcomp p).trans hp0
    rw [AlgHom.comp_apply, haeval, AlgHom.comp_apply] at hev0
    have hqp0 : q (Polynomial.aeval (MvPolynomial.X 0) p) = 0 :=
      (IsFractionRing.injective A F) (by simpa [ι] using hev0)
    exact hnot_dvd_var φ hd1 p hp_ne
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqp0))
  let sw : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)
  have hsw_deg1 : (sw φ).degreeOf 1 = φ.degreeOf 0 := by
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degreeOf_def]
    change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) φ).degrees.count 1 = _
    rw [MvPolynomial.degrees_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective]
    simpa using Multiset.count_map_eq_count' (Equiv.swap (0 : Fin 2) 1) φ.degrees
      (Equiv.swap (0 : Fin 2) 1).injective (0 : Fin 2)
  have hy_tr : Transcendental k y0 := transcendental_iff.mpr fun p hp0 ↦ by
    by_contra hp_ne
    have hcomp : (MvPolynomial.aeval ![x0, y0]).comp
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) =
        Polynomial.aeval y0 := Polynomial.algHom_ext (by simp)
    have hev1 := (DFunLike.congr_fun hcomp p).trans hp0
    rw [AlgHom.comp_apply, haeval, AlgHom.comp_apply] at hev1
    have hqp1 : q (Polynomial.aeval (MvPolynomial.X 1) p) = 0 :=
      (IsFractionRing.injective A F) (by simpa [ι] using hev1)
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqp1) with ⟨r, hr⟩
    have hsw_p : sw (Polynomial.aeval (MvPolynomial.X 1) p) =
        Polynomial.aeval (MvPolynomial.X 0) p :=
      DFunLike.congr_fun (Polynomial.algHom_ext (by simp [sw]) : sw.toAlgHom.comp
        (Polynomial.aeval (MvPolynomial.X 1)) = Polynomial.aeval (MvPolynomial.X 0)) p
    exact hnot_dvd_var (sw φ) (hsw_deg1 ▸ hd0) p hp_ne ⟨sw r, by rw [← hsw_p, hr, map_mul]⟩
  have hF : IsFunctionField k F := isFunctionField_of_aeval_eq_zero hφ.ne_zero hx_tr hgen heval
  let x : Fˣ := Units.mk0 x0 fun h0 ↦ hx_tr (h0 ▸ isAlgebraic_zero)
  let y : Fˣ := Units.mk0 y0 fun h0 ↦ hy_tr (h0 ▸ isAlgebraic_zero)
  have hgen_yx : k⟮y0, x0⟯ = (⊤ : IntermediateField k F) := by rwa [Set.pair_comm] at hgen
  have heval_sw : MvPolynomial.aeval ![y0, x0] (sw φ) = 0 := by
    change MvPolynomial.aeval ![y0, x0] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) φ) = 0
    rw [MvPolynomial.aeval_rename]; convert heval using 2; ext i; fin_cases i <;> simp
  refine ⟨F, inferInstance, inferInstance, hF, x, y, hx_tr, hy_tr, hgen, heval,
    functionFieldHeight_le_degreeOf_one_of_aeval_eq_zero hF hφ.ne_zero hx_tr hgen heval, ?_⟩
  rw [← hsw_deg1]
  exact functionFieldHeight_le_degreeOf_one_of_aeval_eq_zero hF
    ((map_ne_zero_iff _ sw.injective).mpr hφ.ne_zero) hy_tr hgen_yx heval_sw

end PlacesAndPlaneCurves

section SharpnessWitnesses

/-- On `RatFunc k`, the coordinate `X` and its shift `X - 1` are multiplicatively independent
modulo `kˣ`. -/
theorem isMulIndepModConstants_X_X_sub_one {k : Type*} [Field k]
    (hx1 : (RatFunc.X : RatFunc k) - 1 ≠ 0) :
    IsMulIndepModConstants k (RatFunc k)
      (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)
      (Units.mk0 ((RatFunc.X : RatFunc k) - 1) hx1) := by
  intro a b ⟨c, hc⟩
  let x : (RatFunc k)ˣ := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero
  let y : (RatFunc k)ˣ := Units.mk0 ((RatFunc.X : RatFunc k) - 1) hx1
  have hc0 : c ≠ 0 := fun h0 ↦ Units.ne_zero (x ^ a * y ^ b) (by rw [← hc, h0, map_zero])
  have heq1 : algebraMap k (RatFunc k) c⁻¹ * (RatFunc.X : RatFunc k) ^ a *
      ((RatFunc.X : RatFunc k) - 1) ^ b = 1 := by
    have hval : (RatFunc.X : RatFunc k) ^ a * ((RatFunc.X : RatFunc k) - 1) ^ b =
        algebraMap k (RatFunc k) c := by
      simpa [x, y, Units.val_mul, Units.val_zpow_eq_zpow_val] using hc.symm
    rw [mul_assoc, hval, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  have ha0 := congrArg (Place.adicOfIrreducible (irreducible_X (R := k))).ord heq1
  rw [Place.ord_adicOfIrreducible_X_algebraMap_mul_X_zpow_mul_X_sub_one_zpow (inv_ne_zero hc0),
    Place.ord_one] at ha0
  have hb0 := congrArg (Place.adicOfIrreducible (irreducible_X_sub_C (1 : k))).ord heq1
  rw [Place.ord_adicOfIrreducible_X_sub_one_algebraMap_mul_X_zpow_mul_X_sub_one_zpow
    (inv_ne_zero hc0), Place.ord_one] at hb0
  exact ⟨ha0, hb0⟩

/-- On `RatFunc k` over an algebraically closed field `k`, `H(X) = 1`. -/
theorem functionFieldHeight_ratFunc_X {k : Type*} [Field k] [IsAlgClosed k] :
    functionFieldHeight (IsFunctionField.ratFunc k) (RatFunc.X : RatFunc k) = 1 := by
  let hF := IsFunctionField.ratFunc k
  let u : (RatFunc k)ˣ := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero
  have hdeg := natCast_functionFieldHeight_units_eq_degree_poles hF u
  rw [Divisor.poles_X, Divisor.degree_ofPoint,
    (Place.infty k).degree_eq_one_of_isAlgClosed_of_isFunctionField hF] at hdeg
  exact Int.ofNat.inj hdeg

/-- **Sharpness of multiplicative independence in Corvaja–Zannier**: over any algebraically closed
constant field `k` of prime characteristic `p ≥ 13`, on `F = RatFunc k` the equal non-constant units
`u = v = X` satisfy `D k F u ≠ 0`, `D k F v ≠ 0`, `1 - u ≠ 0`, and `1 - v ≠ 0` (failing only
`IsMulIndepModConstants`), yet `deg((1 - u)₀ ⊓ (1 - v)₀) = 1` strictly exceeds the Corvaja–Zannier
upper bound `max(3 * (2 * H(u) * H(v) * χ(u, v)) ^ (1 / 3), 12 * H(u) * H(v) / p)`. -/
theorem exists_mulDep_counterexample_corvajaZannier {k : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 13 ≤ p) :
    let hF := IsFunctionField.ratFunc k
    ∃ (u v : (RatFunc k)ˣ) (hu : (1 : RatFunc k) - (u : RatFunc k) ≠ 0)
      (hv : (1 : RatFunc k) - (v : RatFunc k) ≠ 0),
      KaehlerDifferential.D k (RatFunc k) (u : RatFunc k) ≠ 0 ∧
      KaehlerDifferential.D k (RatFunc k) (v : RatFunc k) ≠ 0 ∧
      max (3 * (2 * (functionFieldHeight hF (u : RatFunc k) : ℝ) *
            (functionFieldHeight hF (v : RatFunc k) : ℝ) *
            (unitPairEulerChar hF u v : ℝ)) ^ ((1 : ℝ) / 3))
          (12 * (functionFieldHeight hF (u : RatFunc k) : ℝ) *
            (functionFieldHeight hF (v : RatFunc k) : ℝ) / (p : ℝ)) <
        (Divisor.degree (shiftedUnitGcdDivisor hF hu hv) : ℝ) := by
  intro hF
  let u : (RatFunc k)ˣ := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero
  have hu : (1 : RatFunc k) - (u : RatFunc k) ≠ 0 := sub_ne_zero.mpr fun h ↦
    RatFunc.transcendental_X (h.symm ▸ isAlgebraic_one)
  have hHu : functionFieldHeight hF (u : RatFunc k) = 1 := functionFieldHeight_ratFunc_X
  have hdu : KaehlerDifferential.D k (RatFunc k) (u : RatFunc k) ≠ 0 := fun hd0 ↦ by
    obtain ⟨w, hw⟩ := (D_eq_zero_iff_mem_fieldRange_frobenius (p := p)
      (algebraMap_mem_fieldRange_frobenius_of_perfectRing p) (u : RatFunc k)).mp hd0
    have hHw := functionFieldHeight_pow hF w p
    rw [show w ^ p = (u : RatFunc k) from hw, hHu] at hHw
    rcases Nat.eq_zero_or_pos (functionFieldHeight hF w) with h0 | hpos
    · simp [h0] at hHw
    · nlinarith
  let P₀ : Place k (RatFunc k) := Place.adicOfIrreducible (irreducible_X (R := k))
  have hsupp_eq : divisorSupport hF u = ({P₀, Place.infty k} : Finset (Place k (RatFunc k))) := by
    ext P
    rw [mem_divisorSupport_iff, ← Divisor.coeff_principal hF, Divisor.principal_X,
      WeilDivisor.coeff_sub, Finset.mem_insert, Finset.mem_singleton]
    have hne0 := Place.adicOfIrreducible_ne_infty (irreducible_X (R := k))
    refine ⟨fun hP ↦ ?_, ?_⟩
    · by_contra hnot; simp only [not_or] at hnot
      rw [WeilDivisor.coeff_ofPoint_of_ne hnot.1, WeilDivisor.coeff_ofPoint_of_ne hnot.2] at hP
      exact hP (sub_self 0)
    · rintro (rfl | rfl)
      · simp [P₀, WeilDivisor.coeff_ofPoint_of_ne hne0]
      · simp [WeilDivisor.coeff_ofPoint_of_ne hne0.symm]
  have hχ : unitPairEulerChar hF u u = 0 := by
    rw [unitPairEulerChar_eq_card_of_isAlgClosed hF u u, Finset.union_self, hsupp_eq,
      Finset.card_pair (Place.adicOfIrreducible_ne_infty (irreducible_X (R := k))), genus_ratFunc]
    norm_num
  have hdeg_gcd : Divisor.degree (shiftedUnitGcdDivisor hF hu hu) = 1 := by
    rw [shiftedUnitGcdDivisor, inf_idem, degree_shiftedUnitZeros_eq_functionFieldHeight, hHu]; rfl
  refine ⟨u, u, hu, hu, hdu, hdu, ?_⟩
  rw [hdeg_gcd, hHu, hχ]; push_cast
  rw [mul_zero, Real.zero_rpow (by positivity), mul_zero]
  have hp_real : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact max_lt zero_lt_one ((div_lt_one (by linarith)).mpr (by linarith))

/-- **Sharpness of the positive-characteristic linear term `12 H(u) H(v) / p` in Corvaja–Zannier**:
over an algebraically closed field `k` of prime characteristic `p ≥ 67`, on `F = RatFunc k`
the units `u = X ^ (p - 1)` and `v = (X - 1) ^ (p - 1)` satisfy every hypothesis of
Corvaja–Zannier's theorem (`IsMulIndepModConstants`, `D k F u ≠ 0`, `D k F v ≠ 0`), yet
`deg((1 - u)₀ ⊓ (1 - v)₀) ≥ p - 2` strictly exceeds the characteristic-zero term
`3 * (2 * H(u) * H(v) * χ(u, v)) ^ (1 / 3)` alone. -/
theorem exists_posChar_linear_term_sharp_ratFunc {k : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 67 ≤ p) :
    let hF := IsFunctionField.ratFunc k
    ∃ (u v : (RatFunc k)ˣ) (hind : IsMulIndepModConstants k (RatFunc k) u v),
      KaehlerDifferential.D k (RatFunc k) (u : RatFunc k) ≠ 0 ∧
      KaehlerDifferential.D k (RatFunc k) (v : RatFunc k) ≠ 0 ∧
      3 * (2 * (functionFieldHeight hF (u : RatFunc k) : ℝ) *
          (functionFieldHeight hF (v : RatFunc k) : ℝ) *
          (unitPairEulerChar hF u v : ℝ)) ^ ((1 : ℝ) / 3) <
        (Divisor.degree (shiftedUnitGcdDivisor hF
          hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero) : ℝ) := by
  intro hF
  let ιp : ZMod p →+* k := ZMod.castHom dvd_rfl k
  let x : (RatFunc k)ˣ := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero
  have hx1_ne : (RatFunc.X : RatFunc k) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    RatFunc.transcendental_X (h ▸ isAlgebraic_one)
  let y : (RatFunc k)ˣ := Units.mk0 ((RatFunc.X : RatFunc k) - 1) hx1_ne
  have hp1_ne : p - 1 ≠ 0 := by omega
  let u : (RatFunc k)ˣ := x ^ (p - 1)
  let v : (RatFunc k)ˣ := y ^ (p - 1)
  have hind : IsMulIndepModConstants k (RatFunc k) u v :=
    (isMulIndepModConstants_X_X_sub_one hx1_ne).pow hp1_ne hp1_ne
  have hHx : functionFieldHeight hF (x : RatFunc k) = 1 := functionFieldHeight_ratFunc_X
  have hHy : functionFieldHeight hF (y : RatFunc k) = 1 := by
    have hdeg := Divisor.degree_zeros_algebraMap (k := k)
      (f := Polynomial.X - Polynomial.C (1 : k)) (Polynomial.X_sub_C_ne_zero 1)
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    have hy_u : y = Units.mk0 (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (1 : k)))
        (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1)) :=
      Units.ext (by simp [y, RatFunc.algebraMap_X])
    have hdeg_p : Divisor.degree (Divisor.poles hF y) = 1 := by
      rw [← Divisor.degree_zeros_eq_degree_poles hF y, hy_u]; simpa using hdeg
    exact Int.ofNat.inj ((natCast_functionFieldHeight_units_eq_degree_poles hF y).trans hdeg_p)
  have hHu : functionFieldHeight hF (u : RatFunc k) = p - 1 := by
    rw [Units.val_pow_eq_pow_val, functionFieldHeight_pow, hHx, mul_one]
  have hHv : functionFieldHeight hF (v : RatFunc k) = p - 1 := by
    rw [Units.val_pow_eq_pow_val, functionFieldHeight_pow, hHy, mul_one]
  have hd_ne : ∀ z : (RatFunc k)ˣ, functionFieldHeight hF (z : RatFunc k) = p - 1 →
      KaehlerDifferential.D k (RatFunc k) (z : RatFunc k) ≠ 0 := fun z hz hd0 ↦ by
    obtain ⟨w, hw⟩ := (D_eq_zero_iff_mem_fieldRange_frobenius (p := p)
      (algebraMap_mem_fieldRange_frobenius_of_perfectRing p) (z : RatFunc k)).mp hd0
    have hHw := functionFieldHeight_pow hF w p
    rw [show w ^ p = (z : RatFunc k) from hw, hz] at hHw
    rcases Nat.eq_zero_or_pos (functionFieldHeight hF w) with h0 | hpos
    · rw [h0, mul_zero] at hHw; omega
    · have := Nat.mul_le_mul_left p hpos; omega
  have hsupp_sub : divisorSupport hF x ∪ divisorSupport hF y ⊆
      ({Place.adicOfIrreducible (irreducible_X (R := k)),
        Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)),
        Place.infty k} : Finset (Place k (RatFunc k))) := by
    intro P hP; by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases Finset.mem_union.mp hP with hPx | hPy
    · rw [mem_divisorSupport_iff, ← Divisor.coeff_principal hF, Divisor.principal_X,
        WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hnot.1,
        WeilDivisor.coeff_ofPoint_of_ne hnot.2.2] at hPx
      exact hPx (sub_self 0)
    · have hy_princ : Divisor.principal hF y =
          WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C (1 : k))) -
            WeilDivisor.ofPoint (Place.infty k) := by
        have h := Divisor.principal_irreducible (irreducible_X_sub_C (1 : k))
        rw [Polynomial.natDegree_X_sub_C, one_nsmul] at h
        rwa [show y = Units.mk0 (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (1 : k)))
          (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1)) from
          Units.ext (by simp [y, RatFunc.algebraMap_X])]
      rw [mem_divisorSupport_iff, ← Divisor.coeff_principal hF, hy_princ,
        WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hnot.2.1,
        WeilDivisor.coeff_ofPoint_of_ne hnot.2.2] at hPy
      exact hPy (sub_self 0)
  have hχ : unitPairEulerChar hF u v ≤ 1 := by
    rw [unitPairEulerChar_pow hF x y hp1_ne hp1_ne,
      unitPairEulerChar_eq_card_of_isAlgClosed hF x y, genus_ratFunc]
    have hcard : (divisorSupport hF x ∪ divisorSupport hF y).card ≤ 3 :=
      (Finset.card_le_card hsupp_sub).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _)))
    omega
  let T : Finset (ZMod p) := (Finset.univ.erase 0).erase 1
  have hT_card : T.card = p - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]; omega
  let ι : ZMod p → Place k (RatFunc k) := fun c ↦
    Place.adicOfIrreducible (irreducible_X_sub_C (ιp c))
  have hval_at : ∀ c : ZMod p,
      (ι c).valuation ((x : RatFunc k) - algebraMap k (RatFunc k) (ιp c)) < 1 := fun c ↦ by
    have hne_xa : (RatFunc.X : RatFunc k) - algebraMap k (RatFunc k) (ιp c) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ RatFunc.transcendental_X (h ▸ isAlgebraic_algebraMap (ιp c))
    rw [show (x : RatFunc k) = RatFunc.X from rfl, (ι c).valuation_lt_one_iff_ord_pos hne_xa]
    have hord1 : (ι c).ord ((RatFunc.X : RatFunc k) - algebraMap k (RatFunc k) (ιp c)) = 1 := by
      simp [ι]
    omega
  have hinj : Set.InjOn ι T := fun c₁ _ c₂ _ h12 ↦
    RingHom.injective ιp <| (ι c₁).eq_of_valuation_sub_lt_one (hval_at c₁) (h12 ▸ hval_at c₂)
  have hdeg_ge : ((p - 2 : ℕ) : ℤ) ≤ Divisor.degree (shiftedUnitGcdDivisor hF
      hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero) := by
    rw [← hT_card]
    refine card_le_degree_shiftedUnitGcdDivisor_of_valuation_sub_lt_one hF (by omega) (by omega)
      hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero T ι hinj fun c hc ↦ ?_
    have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    refine ⟨ιp c, ιp (c - 1), by rw [← map_pow, ZMod.pow_card_sub_one_eq_one hc0, map_one],
      by rw [← map_pow, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hc1), map_one],
      hval_at c, ?_⟩
    exact (show (y : RatFunc k) - algebraMap k (RatFunc k) (ιp (c - 1)) =
      (x : RatFunc k) - algebraMap k (RatFunc k) (ιp c) by
      simp only [x, y, Units.val_mk0, map_sub, map_one]; ring) ▸ hval_at c
  refine ⟨u, v, hind, hd_ne u hHu, hd_ne v hHv, ?_⟩
  have hχ_eq : unitPairEulerChar hF u v = 1 := le_antisymm hχ
    (one_le_unitPairEulerChar_of_isMulIndepModConstants hF isIntegrallyClosedIn_ratFunc hind)
  rw [hHu, hHv, hχ_eq]
  have hp_real : (67 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hdeg_real : ((p : ℝ) - 2) ≤ (Divisor.degree (shiftedUnitGcdDivisor hF
      hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero) : ℝ) := by
    have hcast : ((p - 2 : ℕ) : ℝ) ≤ (Divisor.degree (shiftedUnitGcdDivisor hF
        hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero) : ℝ) := by exact_mod_cast hdeg_ge
    rwa [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at hcast
  refine lt_of_lt_of_le ?_ hdeg_real
  rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast
  by_contra! hle
  have h3 := pow_le_pow_left₀ (by linarith) hle 3
  rw [mul_pow, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (by nlinarith) (by decide)] at h3
  have hexpand : ((p : ℝ) - 2) ^ 3 - 27 * (2 * ((p : ℝ) - 1) * ((p : ℝ) - 1) * 1) =
      ((p : ℝ) - 67) * ((p : ℝ) ^ 2 + 7 * (p : ℝ) + 589) + 39401 := by ring
  nlinarith

/-- **Sharpness of coordinate-projection degrees `[F : k(x)]` and `[F : k(y)]` in subgroup bounds on
plane curves**: for every prime `p ≥ 17` and any field extension `K` of `ZMod p` (e.g. `K = Ē`),
the curve `φ(X₀, X₁) = X₁ - (X₀ - 1) ^ (p - 1)` over `ZMod p` is irreducible over `K` and
non-coset (its coordinate functions `X` and `(X - 1) ^ (p - 1)` on `RatFunc K` are multiplicatively
independent modulo `Kˣ` with genus `0` and `χ = 1`), yet with `L = ⊤` (`|L| = p - 1`) and `H = ⊥`
(`|H| = 1`) we have `|torusSubgroupZeros φ ⊤ ⊥| = p - 2`, strictly exceeding the naive formula
`max(3 * (2 * |L| * |H|) ^ (1 / 3), 12 * |L| * |H| / p)` that omits `d_y = [F : K(y)] = p - 1`. -/
theorem exists_curve_subgroup_omitting_degrees_counterexample {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {K : Type*} [Field K] [Algebra (ZMod p) K] :
    let φ : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 1 - (MvPolynomial.X 0 - 1) ^ (p - 1)
    Irreducible (MvPolynomial.map (algebraMap (ZMod p) K) φ) ∧
    (∃ (x y : (RatFunc K)ˣ),
      IsMulIndepModConstants K (RatFunc K) x y ∧
      MvPolynomial.aeval ![(x : RatFunc K), (y : RatFunc K)]
        (MvPolynomial.map (algebraMap (ZMod p) K) φ) = 0) ∧
    (torusSubgroupZeros φ ⊤ ⊥).card = p - 2 ∧
    max (3 * (2 * (Nat.card (⊤ : Subgroup (ZMod p)ˣ) : ℝ) *
          (Nat.card (⊥ : Subgroup (ZMod p)ˣ) : ℝ)) ^ ((1 : ℝ) / 3))
        (12 * (Nat.card (⊤ : Subgroup (ZMod p)ˣ) : ℝ) *
          (Nat.card (⊥ : Subgroup (ZMod p)ˣ) : ℝ) / (p : ℝ)) <
      ((torusSubgroupZeros φ ⊤ ⊥).card : ℝ) := by
  intro φ
  let φK : MvPolynomial (Fin 2) K := MvPolynomial.map (algebraMap (ZMod p) K) φ
  have hφK_eq : φK = MvPolynomial.X 1 - (MvPolynomial.X 0 - 1) ^ (p - 1) := by simp [φK, φ]
  have hirr : Irreducible φK := by
    let e := Bivariate.equivMvPolynomial K
    refine (MulEquiv.irreducible_iff e.symm).mp ?_
    rw [show e.symm φK = Polynomial.X - Polynomial.C ((Polynomial.X - 1) ^ (p - 1)) by
      simp [e, hφK_eq]]
    exact Polynomial.irreducible_X_sub_C _
  have hx1_ne : (RatFunc.X : RatFunc K) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    RatFunc.transcendental_X (h ▸ isAlgebraic_one)
  let x : (RatFunc K)ˣ := Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero
  let y0 : (RatFunc K)ˣ := Units.mk0 ((RatFunc.X : RatFunc K) - 1) hx1_ne
  let y : (RatFunc K)ˣ := y0 ^ (p - 1)
  have hind : IsMulIndepModConstants K (RatFunc K) x y := by
    simpa [x, y, y0] using (isMulIndepModConstants_X_X_sub_one hx1_ne).pow
      one_ne_zero (by omega : p - 1 ≠ 0)
  have heval_xy : MvPolynomial.aeval ![(x : RatFunc K), (y : RatFunc K)] φK = 0 := by
    rw [hφK_eq]; simp [x, y, y0, Units.val_pow_eq_pow_val]
  have hcard_top : Nat.card (⊤ : Subgroup (ZMod p)ˣ) = p - 1 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out]
  have hcard_bot : Nat.card (⊥ : Subgroup (ZMod p)ˣ) = 1 := Subgroup.card_bot
  have hcard_zeros : (torusSubgroupZeros φ ⊤ ⊥).card = p - 2 := by
    classical
    let emb : (ZMod p)ˣ ↪ (ZMod p)ˣ × (ZMod p)ˣ := ⟨fun u ↦ (u, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hset : torusSubgroupZeros φ ⊤ ⊥ = (Finset.univ.erase (1 : (ZMod p)ˣ)).map emb := by
      ext ⟨u, v⟩
      simp only [mem_torusSubgroupZeros, Subgroup.mem_top, Subgroup.mem_bot, true_and,
        Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, emb]
      refine ⟨fun ⟨hv1, hev⟩ ↦ ⟨u, fun hu1 ↦ ?_, by subst hv1; rfl⟩, ?_⟩
      · subst hu1; subst hv1
        simp only [φ, map_sub, map_pow, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_one, sub_self, zero_pow (by omega : p - 1 ≠ 0),
          sub_zero] at hev
        exact one_ne_zero hev
      · rintro ⟨w, hw1, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hw_sub : (w : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
          hw1 (Units.ext (by simpa using h))
        exact ⟨rfl, by simp [φ, ZMod.pow_card_sub_one_eq_one hw_sub]⟩
    rw [hset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]; omega
  refine ⟨hirr, ⟨x, y, hind, heval_xy⟩, hcard_zeros, ?_⟩
  rw [hcard_top, hcard_bot, hcard_zeros, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub (by omega : 2 ≤ p)]; push_cast
  have hp_real : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  refine max_lt ?_ (by rw [div_lt_iff₀ (by linarith)]; nlinarith)
  by_contra! hle
  have h3 := pow_le_pow_left₀ (by linarith) hle 3
  rw [mul_pow, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (by linarith) (by decide)] at h3
  have hexpand : ((p : ℝ) - 2) ^ 3 - 27 * (2 * ((p : ℝ) - 1) * 1) =
      ((p : ℝ) - 17) * ((p : ℝ) ^ 2 + 11 * (p : ℝ) + 145) + 2511 := by ring
  nlinarith

end SharpnessWitnesses

end TauCeti
