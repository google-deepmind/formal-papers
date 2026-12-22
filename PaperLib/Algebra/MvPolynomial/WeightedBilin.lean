/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.Algebra.MvPolynomial.PolynomialOperator
public import TauCeti.RingTheory.MvPolynomial.DiagonalPairing

import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Fintype.Fiber

/-!
# Monomial-Weighted Bilinear Forms, Shift-Adjoint Differential Operators, and Multi-Index Splittings

This module develops multiplicative monomial weights, cut-shift and orthogonal-expansion properties
of `MvPolynomial.monomialDiagonalPairing` (from `TauCeti.RingTheory.MvPolynomial.DiagonalPairing`),
the division-free polynomial adjoint of `TauCeti.polynomialOperator`, iterated partial-derivative
constant-term pairings via `MvPolynomial.hasseDeriv`, small-arity identities for
`Finset.piAntidiag`, and multiset multiplicity-factorial counting identities across `MvPolynomial`,
`Finset`, and `Multiset`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multiplicative monomial weights and monomial-diagonal pairings**: for any index type `σ`,
   commutative semiring `R`, and per-variable weight `s : σ → R`, `monomialProdWeight s α`
   computably evaluates `∏ k ∈ α.support, s k ^ α k`. Over `MvPolynomial.monomialDiagonalPairing`,
   we establish monomial-pair and constant-term evaluation formulas, the cut-shift factorization for
   multiplicative weights `monomialProdWeight s`, and orthogonal monomial basis recovery over fields
   for arbitrary nonvanishing diagonal weights `w`.
2. **Shift-adjoint differential operators and iterated `pderiv` pairings**:
   `elementaryShiftAdjoint w i j` acts on monomials without division and satisfies the
   characteristic-free cleared-denominator adjoint identity
   `s i * monomialDiagonalPairing (monomialProdWeight s) (TauCeti.polynomialOperator R j i p) q =
   monomialDiagonalPairing (monomialProdWeight s) p (elementaryShiftAdjoint (s j) i j q)`,
   matching the differential quotient of `TauCeti.polynomialOperator 𝕜 i j` in characteristic zero.
   `foldlPderiv` computes sequential partial derivatives via multi-index factorial products and
   Hasse derivatives.
3. **Small-arity `Finset.piAntidiag` and multiset symmetry-factor identities**: unary and binary
   characterizations of `(Finset.univ : Finset (Fin n)).piAntidiag β`, insertion and disjoint-sum
   formulas for `∏ x ∈ F.toFinset, (F.count x)!`, and the finite-domain arrangement count
   `Nat.card {u : X → α // Finset.univ.val.map u = F} = F.countPerms` derived from
   `TauCeti.Data.Fintype.Fiber` and `Nat.multinomial_spec`.

## Main definitions

- `MvPolynomial.monomialProdWeight`: computable multiplicative monomial weight
  `∏ k ∈ α.support, s k ^ α k`.
- `MvPolynomial.elementaryShiftAdjoint`: division-free polynomial adjoint of
  `TauCeti.polynomialOperator R j i` with respect to `monomialDiagonalPairing`.
- `MvPolynomial.foldlPderiv`: sequential formal partial derivative operator along a list of
  variables.

## Main results

- `MvPolynomial.monomialProdWeight_add`, `MvPolynomial.monomialProdWeight_sum`,
  `MvPolynomial.monomialProdWeight_ne_zero`: multiplicativity and nonvanishing of monomial weights.
- `MvPolynomial.monomialDiagonalPairing_monomial`,
  `MvPolynomial.monomialDiagonalPairing_monomialProdWeight_monomial_mul_monomial`,
  `MvPolynomial.eq_sum_monomialDiagonalPairing_div_monomial`: monomial orthogonality, cut-shift
  factorization, and orthogonal monomial basis recovery over fields.
- `MvPolynomial.mul_monomialDiagonalPairing_polynomialOperator`,
  `MvPolynomial.monomialDiagonalPairing_polynomialOperator_eq`,
  `MvPolynomial.elementaryShiftAdjoint_monomial_eq_div_polynomialOperator`: characteristic-free
  shift-adjointness and characteristic-zero differential-quotient representation.
- `MvPolynomial.foldlPderiv_eq_prod_factorial_smul_hasseDeriv`,
  `MvPolynomial.constantCoeff_foldlPderiv_ofFn_monomial`,
  `MvPolynomial.monomialDiagonalPairing_foldlPderiv_ofFn_monomial_one`: Hasse-derivative reduction
  and constant-term extraction for sequential partial derivatives.
- `Finset.piAntidiag_univ_fin_one`, `Finset.sum_piAntidiag_univ_fin_two`: unary and binary
  `Finset.piAntidiag` correspondences.
- `Multiset.prod_factorial_count_cons`, `Multiset.prod_factorial_count_add_of_disjoint`,
  `Multiset.card_subtype_map_univ_eq_countPerms`: multiset factorial-product and arrangement-count
  identities.

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, New York, 1995, doi:10.1007/978-1-4612-5350-1.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 (with an appendix by S. Fomin), Cambridge
  University Press, 1999, doi:10.1017/CBO9780511609589.
- N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  doi:10.1007/978-1-4613-0041-0.
* Yvain Bruned, Yingtong Hou, *Multi-indices coproducts from ODEs to singular SPDEs*,
  arXiv:2405.11314 (2024) (source licensed under CC BY 4.0).

## Tags

mvpolynomial, bilinear form, shift operator, partial derivative, hasse derivative, multiset,
factorial
-/

public section

namespace MvPolynomial

/-! ### 1. Multiplicative Monomial Weights and Monomial-Diagonal Pairings -/

section MonomialWeight

variable {σ R : Type*} [CommSemiring R]

/-- Multiplicative monomial weight `∏_{k ∈ supp(α)} (s k)^{α k}` associated to a per-variable
weight `s : σ → R` and a multi-index `α : σ →₀ ℕ`. -/
@[expose] def monomialProdWeight (s : σ → R) (α : σ →₀ ℕ) : R :=
  α.prod fun k e ↦ s k ^ e

/-- Definitional expansion of `monomialProdWeight` as `α.prod fun k e ↦ s k ^ e`. -/
theorem monomialProdWeight_def (s : σ → R) (α : σ →₀ ℕ) :
    monomialProdWeight s α = α.prod fun k e ↦ s k ^ e := rfl

@[simp, grind =]
theorem monomialProdWeight_zero (s : σ → R) : monomialProdWeight s (0 : σ →₀ ℕ) = 1 :=
  Finsupp.prod_zero_index

@[simp, grind =]
theorem monomialProdWeight_single (s : σ → R) (k : σ) (e : ℕ) :
    monomialProdWeight s (Finsupp.single k e) = s k ^ e :=
  Finsupp.prod_single_index (pow_zero _)

/-- Multiplicativity of `monomialProdWeight` with respect to multi-index addition:
`monomialProdWeight s (α + β) = monomialProdWeight s α * monomialProdWeight s β`. -/
theorem monomialProdWeight_add (s : σ → R) (α β : σ →₀ ℕ) :
    monomialProdWeight s (α + β) = monomialProdWeight s α * monomialProdWeight s β :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)

/-- Multiplicativity of `monomialProdWeight` across finite sums of multi-indices. -/
theorem monomialProdWeight_sum {ι : Type*} (s : σ → R) (t : Finset ι) (f : ι → σ →₀ ℕ) :
    monomialProdWeight s (∑ i ∈ t, f i) = ∏ i ∈ t, monomialProdWeight s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, monomialProdWeight_add, Finset.prod_insert hi, ih]

@[simp, grind =]
theorem monomialProdWeight_add_single (s : σ → R) (α : σ →₀ ℕ) (k : σ) :
    monomialProdWeight s (α + Finsupp.single k 1) = monomialProdWeight s α * s k := by
  rw [monomialProdWeight_add, monomialProdWeight_single, pow_one]

/-- Over a nonzero semiring without zero divisors, `monomialProdWeight s α` is nonzero whenever
`s` is nonzero on `α.support`. -/
theorem monomialProdWeight_ne_zero [Nontrivial R] [NoZeroDivisors R] {s : σ → R} {α : σ →₀ ℕ}
    (hs : ∀ k ∈ α.support, s k ≠ 0) : monomialProdWeight s α ≠ 0 := by
  classical
  rw [monomialProdWeight_def, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ pow_ne_zero _ (hs k hk)

end MonomialWeight

section DiagonalPairingExtras

variable {σ R : Type*} [CommSemiring R]

/-- Diagonal evaluation of `monomialDiagonalPairing w` on a pair of basis monomials. -/
theorem monomialDiagonalPairing_monomial [DecidableEq σ] (w : (σ →₀ ℕ) → R) (α β : σ →₀ ℕ)
    (a b : R) :
    monomialDiagonalPairing w (monomial α a) (monomial β b) =
      if α = β then a * (w α * b) else 0 := by
  rw [monomialDiagonalPairing_monomial_left, coeff_monomial]
  by_cases h : α = β <;> simp [h]

@[simp, grind =]
theorem monomialDiagonalPairing_C_left (w : (σ →₀ ℕ) → R) (a : R) (q : MvPolynomial σ R) :
    monomialDiagonalPairing w (C a) q = a * (w 0 * constantCoeff q) := by
  rw [← monomial_zero', monomialDiagonalPairing_monomial_left, constantCoeff_eq]

@[simp, grind =]
theorem monomialDiagonalPairing_C_right (w : (σ →₀ ℕ) → R) (p : MvPolynomial σ R) (b : R) :
    monomialDiagonalPairing w p (C b) = b * (w 0 * constantCoeff p) := by
  rw [monomialDiagonalPairing_comm, monomialDiagonalPairing_C_left]

@[simp, grind =]
theorem monomialDiagonalPairing_one_left (w : (σ →₀ ℕ) → R) (q : MvPolynomial σ R) :
    monomialDiagonalPairing w 1 q = w 0 * constantCoeff q := by
  rw [← C_1, monomialDiagonalPairing_C_left, one_mul]

@[simp, grind =]
theorem monomialDiagonalPairing_one_right (w : (σ →₀ ℕ) → R) (p : MvPolynomial σ R) :
    monomialDiagonalPairing w p 1 = w 0 * constantCoeff p := by
  rw [← C_1, monomialDiagonalPairing_C_right, one_mul]

/-- **Cut-shift factorization identity** for `monomialDiagonalPairing (monomialProdWeight s)`
when `γ ≤ β`. -/
theorem monomialDiagonalPairing_monomialProdWeight_monomial_mul_monomial_of_le (s : σ → R)
    {γ β : σ →₀ ℕ} (a : R) (p : MvPolynomial σ R) (b : R) (hle : γ ≤ β) :
    monomialDiagonalPairing (monomialProdWeight s) (monomial γ a * p) (monomial β b) =
      a * monomialProdWeight s γ *
        monomialDiagonalPairing (monomialProdWeight s) p (monomial (β - γ) b) := by
  rw [monomialDiagonalPairing_monomial_right, coeff_monomial_mul', ite_eq_left hle,
    monomialDiagonalPairing_monomial_right]
  have hβ : monomialProdWeight s β = monomialProdWeight s γ * monomialProdWeight s (β - γ) := by
    conv_lhs => rw [← add_tsub_cancel_of_le hle, monomialProdWeight_add]
  rw [hβ]
  ring

/-- Vanishing in the cut-shift factorization for `monomialDiagonalPairing (monomialProdWeight s)`
when `¬ γ ≤ β`. -/
theorem monomialDiagonalPairing_monomialProdWeight_monomial_mul_monomial_of_not_le (s : σ → R)
    {γ β : σ →₀ ℕ} (a : R) (p : MvPolynomial σ R) (b : R) (hle : ¬γ ≤ β) :
    monomialDiagonalPairing (monomialProdWeight s) (monomial γ a * p) (monomial β b) = 0 := by
  rw [monomialDiagonalPairing_monomial_right, coeff_monomial_mul', ite_eq_right hle, mul_zero,
    mul_zero]

/-- **Cut-shift factorization identity** for `monomialDiagonalPairing (monomialProdWeight s)`:
pairing `monomial γ a * p` against `monomial β b` factors out `a * monomialProdWeight s γ` and
shifts `β` to `β - γ` when `γ ≤ β`, and vanishes otherwise. -/
theorem monomialDiagonalPairing_monomialProdWeight_monomial_mul_monomial (s : σ → R)
    (γ : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) (β : σ →₀ ℕ) (b : R) [Decidable (γ ≤ β)] :
    monomialDiagonalPairing (monomialProdWeight s) (monomial γ a * p) (monomial β b) =
      if γ ≤ β then
        a * monomialProdWeight s γ *
          monomialDiagonalPairing (monomialProdWeight s) p (monomial (β - γ) b)
      else 0 := by
  by_cases hle : γ ≤ β
  · rw [ite_eq_left hle,
      monomialDiagonalPairing_monomialProdWeight_monomial_mul_monomial_of_le s a p b hle]
  · rw [ite_eq_right hle,
      monomialDiagonalPairing_monomialProdWeight_monomial_mul_monomial_of_not_le s a p b hle]

end DiagonalPairingExtras

section WeightedOrthogonalExpansion

variable {σ 𝕜 : Type*} [Field 𝕜]

/-- **Weighted orthogonal monomial basis expansion**: over a field `𝕜`, whenever `w α ≠ 0` on
`p.support`, every polynomial `p` is recovered from its pairings against monic monomials via
`monomialDiagonalPairing w p (monomial α 1) / w α`. -/
theorem eq_sum_monomialDiagonalPairing_div_monomial (w : (σ →₀ ℕ) → 𝕜) (p : MvPolynomial σ 𝕜)
    (hw : ∀ α ∈ p.support, w α ≠ 0) :
    p = ∑ α ∈ p.support,
      (monomialDiagonalPairing w p (monomial α 1) / w α) • monomial α 1 := by
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [monomialDiagonalPairing_monomial_right, one_mul, mul_div_cancel_left₀ _ (hw α hα),
    smul_monomial, smul_eq_mul, mul_one]

end WeightedOrthogonalExpansion

/-! ### 2. Shift-Adjoint Differential Operators and Iterated `pderiv` Pairings -/

section ShiftAdjoint

variable {σ R : Type*} [CommSemiring R]

/-- Division-free polynomial adjoint operator associated to `TauCeti.polynomialOperator R j i` with
weight factor `w : R`, sending `monomial β b` (when `0 < β j`) to
`monomial (β - single j 1 + single i 1) (((β - single j 1 + single i 1) i : R) * w * b)`. -/
@[expose] noncomputable def elementaryShiftAdjoint (w : R) (i j : σ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  Finsupp.lsum R (fun β : σ →₀ ℕ ↦
    if 0 < β j then
      LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
        (monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
          ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * w))
    else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional expansion of `elementaryShiftAdjoint`. -/
theorem elementaryShiftAdjoint_def (w : R) (i j : σ) :
    elementaryShiftAdjoint w i j =
      Finsupp.lsum R (fun β : σ →₀ ℕ ↦
        if 0 < β j then
          LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
            (monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
              ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * w))
        else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl

/-- Action of `elementaryShiftAdjoint w i j` on a basis monomial `monomial β b`. -/
@[simp, grind =]
theorem elementaryShiftAdjoint_monomial (w : R) (i j : σ) (β : σ →₀ ℕ) (b : R) :
    elementaryShiftAdjoint w i j (monomial β b) =
      if 0 < β j then
        monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
          ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * w * b)
      else 0 := by
  rw [elementaryShiftAdjoint_def, LinearMap.comp_apply]
  change (Finsupp.lsum R _) (Finsupp.single β b) = _
  rw [Finsupp.lsum_single]
  by_cases h : 0 < β j
  · rw [ite_eq_left h, ite_eq_left h, LinearMap.smulRight_apply, LinearMap.id_apply, smul_monomial]
    congr 1; ring
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply]

@[simp, grind =]
theorem elementaryShiftAdjoint_C (w : R) (i j : σ) (b : R) :
    elementaryShiftAdjoint w i j (C b) = 0 := by
  rw [← monomial_zero', elementaryShiftAdjoint_monomial]
  simp

private lemma shift_index_equiv {α β : σ →₀ ℕ} {i j : σ} :
    (0 < α i ∧ α - Finsupp.single i 1 + Finsupp.single j 1 = β) ↔
      (0 < β j ∧ α = β - Finsupp.single j 1 + Finsupp.single i 1) := by
  classical
  constructor
  · rintro ⟨hαi, rfl⟩
    have hle_i : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hαi
    refine ⟨by simp, ?_⟩
    rw [add_tsub_cancel_right, tsub_add_cancel_of_le hle_i]
  · rintro ⟨hβj, rfl⟩
    have hle_j : Finsupp.single j 1 ≤ β := Finsupp.single_le_iff.mpr hβj
    refine ⟨by simp, ?_⟩
    rw [add_tsub_cancel_right, tsub_add_cancel_of_le hle_j]

/-- **Characteristic-free cleared-denominator shift-adjointness**: over any commutative semiring
`R` and weight `s : σ → R`,
`s i * monomialDiagonalPairing (monomialProdWeight s) (TauCeti.polynomialOperator R j i p) q =
  monomialDiagonalPairing (monomialProdWeight s) p (elementaryShiftAdjoint (s j) i j q)`. -/
theorem mul_monomialDiagonalPairing_polynomialOperator (s : σ → R) (i j : σ)
    (p q : MvPolynomial σ R) :
    s i * monomialDiagonalPairing (monomialProdWeight s)
        (TauCeti.polynomialOperator R j i p) q =
      monomialDiagonalPairing (monomialProdWeight s) p
        (elementaryShiftAdjoint (s j) i j q) := by
  classical
  -- Step 1: Reduce by `R`-bilinearity to basis monomials `monomial α a` and `monomial β b`.
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, mul_add, ih₁, ih₂, ← LinearMap.add_apply, ← map_add]
  | monomial α a =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, mul_add, ih₁, ih₂, map_add, map_add]
    | monomial β b =>
      -- Step 2: Compare shifted monomial exponents and balance weights
      -- `s i * w_s(β) = s j * w_s(α)`.
      rw [TauCeti.polynomialOperator_monomial, elementaryShiftAdjoint_monomial]
      by_cases hL : 0 < α i ∧ α - Finsupp.single i 1 + Finsupp.single j 1 = β
      · have hR := shift_index_equiv.mp hL
        rcases hL with ⟨hαi, hβeq⟩
        rcases hR with ⟨hβj, hαeq⟩
        rw [ite_eq_left hβj, monomialDiagonalPairing_monomial, monomialDiagonalPairing_monomial,
          ite_eq_left hβeq, ite_eq_left hαeq]
        have hle_i : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hαi
        have hwt : s i * monomialProdWeight s β = s j * monomialProdWeight s α := by
          have hsum : β + Finsupp.single i 1 = α + Finsupp.single j 1 := by
            rw [← hβeq, add_right_comm, tsub_add_cancel_of_le hle_i]
          have hmw := congrArg (monomialProdWeight s) hsum
          rw [monomialProdWeight_add_single, monomialProdWeight_add_single] at hmw
          rw [mul_comm, hmw, mul_comm]
        have hcoeff : ((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) = α i := by
          rw [← hαeq]
        rw [hcoeff]
        calc s i * ((a * (α i : R)) *
              (monomialProdWeight s (α - Finsupp.single i 1 + Finsupp.single j 1) * b))
            = (s i * monomialProdWeight s β) * ((α i : R) * a * b) := by rw [hβeq]; ring
          _ = (s j * monomialProdWeight s α) * ((α i : R) * a * b) := by rw [hwt]
          _ = a * (monomialProdWeight s α * ((α i : R) * s j * b)) := by ring
      · have hR : ¬(0 < β j ∧ α = β - Finsupp.single j 1 + Finsupp.single i 1) :=
          mt shift_index_equiv.mpr hL
        have lhs0 : s i * monomialDiagonalPairing (monomialProdWeight s)
            (monomial (α - Finsupp.single i 1 + Finsupp.single j 1) (a * (α i : R)))
            (monomial β b) = 0 := by
          by_cases hαi : 0 < α i
          · have hne : α - Finsupp.single i 1 + Finsupp.single j 1 ≠ β := fun h ↦ hL ⟨hαi, h⟩
            rw [monomialDiagonalPairing_monomial, ite_eq_right hne, mul_zero]
          · have h0 : α i = 0 := Nat.eq_zero_of_not_pos hαi
            rw [h0, Nat.cast_zero, mul_zero, monomial_zero, map_zero, LinearMap.zero_apply,
              mul_zero]
        have rhs0 : monomialDiagonalPairing (monomialProdWeight s) (monomial α a)
            (if 0 < β j then
              monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
                ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * s j * b)
            else 0) = 0 := by
          by_cases hβj : 0 < β j
          · have hne : α ≠ β - Finsupp.single j 1 + Finsupp.single i 1 := fun h ↦ hR ⟨hβj, h⟩
            rw [ite_eq_left hβj, monomialDiagonalPairing_monomial, ite_eq_right hne]
          · rw [ite_eq_right hβj, map_zero]
        rw [lhs0, rhs0]

end ShiftAdjoint

section ShiftAdjointField

variable {σ 𝕜 : Type*} [Field 𝕜]

/-- Over a field `𝕜` with `s i ≠ 0`, `elementaryShiftAdjoint (s j / s i) i j` is the exact adjoint
of `TauCeti.polynomialOperator 𝕜 j i` with respect to
`monomialDiagonalPairing (monomialProdWeight s)`. -/
theorem monomialDiagonalPairing_polynomialOperator_eq {s : σ → 𝕜} {i : σ} (hi : s i ≠ 0) (j : σ)
    (p q : MvPolynomial σ 𝕜) :
    monomialDiagonalPairing (monomialProdWeight s) (TauCeti.polynomialOperator 𝕜 j i p) q =
      monomialDiagonalPairing (monomialProdWeight s) p
        (elementaryShiftAdjoint (s j / s i) i j q) := by
  have hscale : elementaryShiftAdjoint (s j / s i) i j q =
      (s i)⁻¹ • elementaryShiftAdjoint (s j) i j q := by
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, smul_add, ih₁, ih₂]
    | monomial β b =>
      rw [elementaryShiftAdjoint_monomial, elementaryShiftAdjoint_monomial]
      split_ifs with h
      · rw [smul_monomial, smul_eq_mul, div_eq_mul_inv]; ring_nf
      · rw [smul_zero]
  rw [hscale, map_smul, smul_eq_mul, ← mul_monomialDiagonalPairing_polynomialOperator,
    inv_mul_cancel_left₀ hi]

/-- Over a characteristic-zero field `𝕜`, for any monomial `monomial β b` with `0 < β j`,
`elementaryShiftAdjoint w i j (monomial β b)` agrees with the differential-quotient expression
`(((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w / (β j : 𝕜)) •
  TauCeti.polynomialOperator 𝕜 i j (monomial β b)`. -/
theorem elementaryShiftAdjoint_monomial_eq_div_polynomialOperator [DecidableEq σ] [CharZero 𝕜]
    (w : 𝕜) (i j : σ) {β : σ →₀ ℕ} (hβ : 0 < β j) (b : 𝕜) :
    elementaryShiftAdjoint w i j (monomial β b) =
      (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w / (β j : 𝕜)) •
        TauCeti.polynomialOperator 𝕜 i j (monomial β b) := by
  have hβne : (β j : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  have hidx : (β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i =
      if i = j then β i else β i + 1 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · rw [ite_eq_right hij, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hij, Nat.sub_zero]
  rw [elementaryShiftAdjoint_monomial, ite_eq_left hβ, hidx, TauCeti.polynomialOperator_monomial,
    smul_monomial, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  calc (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w) * b
      = (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w) * (b * ((β j : 𝕜) / (β j : 𝕜))) := by
        rw [div_self hβne, mul_one]
    _ = (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w) * ((b * (β j : 𝕜)) / (β j : 𝕜)) := by
        rw [mul_div_assoc]

end ShiftAdjointField

section IteratedPderiv

variable {σ R : Type*} [CommSemiring R]

/-- Sequential application of formal partial derivatives along a list of variables `l : List σ`. -/
@[expose] noncomputable def foldlPderiv (l : List σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  l.foldl (fun q i ↦ pderiv i q) p

/-- Definitional expansion of `foldlPderiv`. -/
theorem foldlPderiv_def (l : List σ) (p : MvPolynomial σ R) :
    foldlPderiv l p = l.foldl (fun q i ↦ pderiv i q) p := rfl

@[simp, grind =]
theorem foldlPderiv_nil (p : MvPolynomial σ R) : foldlPderiv [] p = p := rfl

@[simp, grind =]
theorem foldlPderiv_cons (i : σ) (l : List σ) (p : MvPolynomial σ R) :
    foldlPderiv (i :: l) p = foldlPderiv l (pderiv i p) := rfl

@[simp, grind =]
theorem foldlPderiv_append (l₁ l₂ : List σ) (p : MvPolynomial σ R) :
    foldlPderiv (l₁ ++ l₂) p = foldlPderiv l₂ (foldlPderiv l₁ p) :=
  List.foldl_append

private lemma prod_choose_add_single (γ : σ →₀ ℕ) (i : σ) :
    (γ.prod fun j k ↦ (k + (Finsupp.single i 1 : σ →₀ ℕ) j).choose k) = γ i + 1 := by
  classical
  rw [Finsupp.prod_of_support_subset γ (Finset.subset_insert i _)
    (fun j k ↦ (k + (Finsupp.single i 1 : σ →₀ ℕ) j).choose k) (fun _ _ ↦ Nat.choose_zero_right _)]
  by_cases hi : i ∈ γ.support
  · rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase _ _ hi]
    have herase : ∏ j ∈ γ.support.erase i,
        (γ j + (Finsupp.single i 1 : σ →₀ ℕ) j).choose (γ j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero, Nat.choose_self]
    rw [herase, mul_one, Finsupp.single_eq_same, Nat.choose_succ_self_right]
  · rw [Finset.prod_insert hi]
    have hrest : ∏ j ∈ γ.support, (γ j + (Finsupp.single i 1 : σ →₀ ℕ) j).choose (γ j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        rw [Finsupp.single_eq_of_ne hji, add_zero, Nat.choose_self]
    rw [hrest, mul_one, Finsupp.notMem_support_iff.mp hi, zero_add, Finsupp.single_eq_same,
      Nat.choose_zero_right]

/-- `foldlPderiv l` equals `(γ.prod fun _ d ↦ d.factorial) • hasseDeriv γ` where
`γ = (l.map fun i ↦ Finsupp.single i 1).sum`. -/
theorem foldlPderiv_eq_prod_factorial_smul_hasseDeriv (l : List σ) (p : MvPolynomial σ R) :
    foldlPderiv l p =
      ((l.map fun i ↦ Finsupp.single i 1).sum.prod fun _ d ↦ d.factorial) •
        hasseDeriv (l.map fun i ↦ Finsupp.single i 1).sum p := by
  induction l generalizing p with
  | nil => simp
  | cons i l ih =>
    rw [foldlPderiv_cons, ih, List.map_cons, List.sum_cons]
    set γ := (l.map fun j ↦ Finsupp.single j 1).sum
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) γ (Finsupp.single i 1)) p
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    have h1 : hasseDeriv (Finsupp.single i 1) p = pderiv i p := by
      have hfac := factorial_smul_hasseDeriv_single (R := R) i 1 p
      rwa [Nat.factorial_one, one_smul, Function.iterate_one] at hfac
    have hfac_add : ((γ + Finsupp.single i 1).prod fun _ d ↦ d.factorial) =
        (γ i + 1) * γ.prod fun _ d ↦ d.factorial := by
      simpa using Finsupp.prod_factorial_add_single (R := ℕ) γ i
    rw [← h1, hcomp, prod_choose_add_single, smul_smul, add_comm (Finsupp.single i 1) γ,
      hfac_add, mul_comm]

/-- For a tuple `k : Fin n → σ` whose single-coordinate sum equals `α`, `foldlPderiv (List.ofFn k)`
applied to `monomial α a` equals `C ((α.prod fun _ d ↦ (d.factorial : R)) * a)`. -/
theorem foldlPderiv_ofFn_monomial_eq_C {n : ℕ} (k : Fin n → σ) {α : σ →₀ ℕ}
    (hk : (∑ m : Fin n, Finsupp.single (k m) 1) = α) (a : R) :
    foldlPderiv (List.ofFn k) (monomial α a) =
      C (((α.prod fun _ d ↦ d.factorial : ℕ) : R) * a) := by
  have hsum : ((List.ofFn k).map fun i ↦ Finsupp.single i 1).sum = α := by
    rw [List.map_ofFn, List.sum_ofFn]; exact hk
  rw [foldlPderiv_eq_prod_factorial_smul_hasseDeriv, hsum, hasseDeriv_monomial, tsub_self]
  have hch : (α.prod fun j k ↦ (α j).choose k) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ Nat.choose_self _
  rw [hch, Nat.cast_one, one_mul, smul_monomial, nsmul_eq_mul, monomial_zero']

/-- Constant term of `foldlPderiv (List.ofFn k) (monomial α a)`: equals
`(α.prod fun _ d ↦ d.factorial : R) * a` when `∑ m, single (k m) 1 = α` and `0` otherwise. -/
theorem constantCoeff_foldlPderiv_ofFn_monomial [DecidableEq σ] {n : ℕ} (k : Fin n → σ)
    (α : σ →₀ ℕ) (a : R) :
    constantCoeff (foldlPderiv (List.ofFn k) (monomial α a)) =
      if (∑ m : Fin n, Finsupp.single (k m) 1) = α then
        ((α.prod fun _ d ↦ d.factorial : ℕ) : R) * a
      else 0 := by
  have hsum : ((List.ofFn k).map fun i ↦ Finsupp.single i 1).sum =
      ∑ m : Fin n, Finsupp.single (k m) 1 := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [foldlPderiv_eq_prod_factorial_smul_hasseDeriv, hsum]
  set γ := ∑ m : Fin n, Finsupp.single (k m) 1
  rw [constantCoeff_eq, AddMonoidAlgebra.coeff_smul, smul_apply, hasseDeriv_coeff,
    zero_add, coeff_monomial, nsmul_eq_mul]
  by_cases h : γ = α
  · subst h
    have hch : (γ.prod fun j k ↦ ((0 : σ →₀ ℕ) j + k).choose k) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp
    rw [ite_eq_left rfl, ite_eq_left rfl, hch, Nat.cast_one, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

/-- Pairing `foldlPderiv (List.ofFn k) (monomial α a)` against `1` under
`monomialDiagonalPairing (monomialProdWeight s)` extracts
`((α.prod fun _ d ↦ d.factorial : ℕ) : R) * a` when `∑ m, single (k m) 1 = α` and `0`
otherwise. -/
theorem monomialDiagonalPairing_foldlPderiv_ofFn_monomial_one [DecidableEq σ] (s : σ → R) {n : ℕ}
    (k : Fin n → σ) (α : σ →₀ ℕ) (a : R) :
    monomialDiagonalPairing (monomialProdWeight s)
        (foldlPderiv (List.ofFn k) (monomial α a)) 1 =
      if (∑ m : Fin n, Finsupp.single (k m) 1) = α then
        ((α.prod fun _ d ↦ d.factorial : ℕ) : R) * a
      else 0 := by
  rw [monomialDiagonalPairing_one_right, monomialProdWeight_zero, one_mul,
    constantCoeff_foldlPderiv_ofFn_monomial]

end IteratedPderiv

end MvPolynomial

/-! ### 3. Small-Arity `Finset.piAntidiag` and Multiset Counting Symmetry Factors -/

namespace Finset

section PiAntidiagFin

variable {μ : Type*} [AddCommMonoid μ] [Finset.HasAntidiagonal μ] [DecidableEq μ]

/-- Unary tuples in `(Finset.univ : Finset (Fin 1)).piAntidiag β` consist solely of the constant
tuple `fun _ ↦ β`. -/
@[simp, grind =]
theorem piAntidiag_univ_fin_one (β : μ) :
    (Finset.univ : Finset (Fin 1)).piAntidiag β = {fun _ ↦ β} := by
  ext γ
  rw [Finset.mem_piAntidiag, Finset.mem_singleton, Fin.sum_univ_one]
  exact ⟨fun ⟨h, _⟩ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h],
    fun h ↦ ⟨congrFun h 0, fun _ _ ↦ Finset.mem_univ _⟩⟩

/-- Binary decompositions `(Finset.univ : Finset (Fin 2)).piAntidiag β` correspond bijectively to
`Finset.antidiagonal β`. -/
theorem sum_piAntidiag_univ_fin_two {M : Type*} [AddCommMonoid M] (β : μ)
    (f : (Fin 2 → μ) → M) :
    ∑ γ ∈ (Finset.univ : Finset (Fin 2)).piAntidiag β, f γ =
      ∑ p ∈ Finset.antidiagonal β, f ![p.1, p.2] := by
  refine Finset.sum_nbij (fun γ ↦ (γ 0, γ 1)) ?_ ?_ ?_ (fun γ _ ↦ ?_)
  · intro γ hγ
    rw [Finset.mem_antidiagonal, ← Fin.sum_univ_two]
    exact (Finset.mem_piAntidiag.mp hγ).1
  · intro γ₁ _ γ₂ _ h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    funext i; fin_cases i <;> assumption
  · intro p hp
    refine ⟨![p.1, p.2], Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, by simp⟩
    rw [Fin.sum_univ_two]; exact Finset.mem_antidiagonal.mp hp
  · congr 1; funext i; fin_cases i <;> rfl

end PiAntidiagFin

end Finset

namespace Multiset

section ProdFactorialCount

variable {α : Type*} [DecidableEq α]

/-- Inserting an element `a` multiplies `∏ x ∈ F.toFinset, (F.count x)!` by `F.count a + 1`. -/
theorem prod_factorial_count_cons (a : α) (F : Multiset α) :
    ∏ x ∈ (a ::ₘ F).toFinset, ((a ::ₘ F).count x).factorial =
      (F.count a + 1) * ∏ x ∈ F.toFinset, (F.count x).factorial := by
  have hcons : (a ::ₘ F).toFinsupp = F.toFinsupp + Finsupp.single a 1 := by
    ext x
    by_cases hx : x = a
    · subst hx; simp
    · simp [count_cons_of_ne hx, Finsupp.single_eq_of_ne hx]
  have hprod : ∀ G : Multiset α,
      (∏ x ∈ G.toFinset, (G.count x).factorial) = G.toFinsupp.prod fun _ n ↦ n.factorial :=
    fun _ ↦ rfl
  rw [hprod (a ::ₘ F), hprod F, hcons]
  simpa using Finsupp.prod_factorial_add_single (R := ℕ) F.toFinsupp a

/-- Multiplicativity of `∏ x ∈ F.toFinset, (F.count x)!` across disjoint multisets. -/
theorem prod_factorial_count_add_of_disjoint {F G : Multiset α} (h : Disjoint F G) :
    ∏ x ∈ (F + G).toFinset, ((F + G).count x).factorial =
      (∏ x ∈ F.toFinset, (F.count x).factorial) * ∏ x ∈ G.toFinset, (G.count x).factorial := by
  have hd : Disjoint F.toFinset G.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxF hxG
    exact Multiset.disjoint_left.mp h (mem_toFinset.mp hxF) (mem_toFinset.mp hxG)
  rw [toFinset_add, Finset.prod_union hd]
  congr 1
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have h0 : G.count x = 0 :=
      count_eq_zero.mpr (mt mem_toFinset.mpr (Finset.disjoint_left.mp hd hx))
    rw [count_add, h0, add_zero]
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have h0 : F.count x = 0 :=
      count_eq_zero.mpr (mt mem_toFinset.mpr (Finset.disjoint_right.mp hd hx))
    rw [count_add, h0, zero_add]

/-- **Arrangement count equals `F.countPerms`**: for any finite domain `X` and any multiset `F`
with `F.card = Fintype.card X`, the number of functions `u : X → α` whose multiset of values is
`F` equals `F.countPerms`. -/
theorem card_subtype_map_univ_eq_countPerms {X : Type*} [Fintype X] {F : Multiset α}
    (hF : F.card = Fintype.card X) :
    Nat.card {u : X → α // Finset.univ.val.map u = F} = F.countPerms := by
  have hpos : 0 < ∏ y ∈ F.toFinset, (F.count y).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hspec := Nat.multinomial_spec F.toFinset F.toFinsupp
  have hsum : ∑ x ∈ F.toFinset, F.toFinsupp x = F.card := by
    have := toFinsupp_sum_eq F
    rwa [Finsupp.sum, toFinsupp_support] at this
  rw [hsum, hF] at hspec
  rw [Nat.card_subtype_map_univ_eq_mul_prod_factorial hF, mul_comm]
  exact hspec.symm

end ProdFactorialCount

end Multiset

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace MvPolynomial

section Witnesses

/-- Distinct coordinate variables `X 0` and `X 1` in `MvPolynomial (Fin 2) R` are orthogonal under
`monomialDiagonalPairing (monomialProdWeight s)` for every weight `s : Fin 2 → R`. -/
theorem monomialDiagonalPairing_X_zero_X_one {R : Type*} [CommSemiring R] (s : Fin 2 → R) :
    monomialDiagonalPairing (monomialProdWeight s)
      (X 0 : MvPolynomial (Fin 2) R) (X 1) = 0 := by
  rw [X, X, monomialDiagonalPairing_monomial, ite_eq_right]
  intro h
  have h0 := congrArg (fun α : Fin 2 →₀ ℕ ↦ α 0) h
  simp at h0

/-- Positive nondegeneracy witness: over `ℤ`, for strictly positive weights `s 0 = 2`, `s 1 = 3`,
the linear form `X 0 + X 1` has strictly positive self-pairing `5 ≠ 0`. -/
theorem monomialDiagonalPairing_X_add_X_self_ne_zero :
    monomialDiagonalPairing (monomialProdWeight (![2, 3] : Fin 2 → ℤ))
        ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) (X 0 + X 1) = 5 ∧
      monomialDiagonalPairing (monomialProdWeight (![2, 3] : Fin 2 → ℤ))
        ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) (X 0 + X 1) ≠ 0 := by
  have hval : monomialDiagonalPairing (monomialProdWeight (![2, 3] : Fin 2 → ℤ))
      ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) (X 0 + X 1) = 5 := by
    simp only [map_add, LinearMap.add_apply, monomialDiagonalPairing_X_zero_X_one]
    rw [monomialDiagonalPairing_comm _ (X 1) (X 0), monomialDiagonalPairing_X_zero_X_one]
    simp [X]
  refine ⟨hval, ?_⟩
  rw [hval]
  decide

/-- Non-vacuous shift-adjointness witness on `MvPolynomial (Fin 2) R` over any nontrivial
commutative semiring `R`: at `p = X 0`, `q = X 1`, both sides of
`mul_monomialDiagonalPairing_polynomialOperator` evaluate to `1 ≠ 0` when `s = 1`. -/
theorem mul_monomialDiagonalPairing_polynomialOperator_X_witness {R : Type*} [CommSemiring R]
    [Nontrivial R] :
    monomialDiagonalPairing (monomialProdWeight (fun _ : Fin 2 ↦ (1 : R)))
        (TauCeti.polynomialOperator R 1 0 (X 0 : MvPolynomial (Fin 2) R)) (X 1) = 1 ∧
      monomialDiagonalPairing (monomialProdWeight (fun _ : Fin 2 ↦ (1 : R)))
        (X 0 : MvPolynomial (Fin 2) R) (elementaryShiftAdjoint 1 0 1 (X 1)) = 1 ∧
      monomialDiagonalPairing (monomialProdWeight (fun _ : Fin 2 ↦ (1 : R)))
        (TauCeti.polynomialOperator R 1 0 (X 0 : MvPolynomial (Fin 2) R)) (X 1) ≠ 0 := by
  have h1 : monomialDiagonalPairing (monomialProdWeight (fun _ : Fin 2 ↦ (1 : R)))
      (TauCeti.polynomialOperator R 1 0 (X 0 : MvPolynomial (Fin 2) R)) (X 1) = 1 := by
    rw [TauCeti.polynomialOperator_X_self, X, monomialDiagonalPairing_monomial_left,
      coeff_monomial, ite_eq_left rfl, monomialProdWeight_single]
    simp
  have h2 : monomialDiagonalPairing (monomialProdWeight (fun _ : Fin 2 ↦ (1 : R)))
      (X 0 : MvPolynomial (Fin 2) R) (elementaryShiftAdjoint 1 0 1 (X 1)) = 1 := by
    have hadj := mul_monomialDiagonalPairing_polynomialOperator (fun _ : Fin 2 ↦ (1 : R)) 0 1
      (X 0 : MvPolynomial (Fin 2) R) (X 1)
    rw [one_mul] at hadj
    exact hadj.symm.trans h1
  refine ⟨h1, h2, ?_⟩
  rw [h1]
  exact one_ne_zero

/-- **Sharpness of the nonvanishing weight hypothesis**: over any nontrivial commutative semiring
`R`, if `s i = 0`, then `X i ≠ 0` lies in the radical of
`monomialDiagonalPairing (monomialProdWeight s)` (`∀ q, ... = 0`), so the orthogonal basis
expansion fails without nonzero weights. -/
theorem exists_ne_zero_monomialDiagonalPairing_eq_zero_of_weight_zero {σ R : Type*}
    [CommSemiring R] [Nontrivial R] {s : σ → R} {i : σ} (hi : s i = 0) :
    ∃ p : MvPolynomial σ R, p ≠ 0 ∧
      ∀ q : MvPolynomial σ R,
        monomialDiagonalPairing (monomialProdWeight s) p q = 0 := by
  refine ⟨X i, X_ne_zero i, fun q ↦ ?_⟩
  rw [X, monomialDiagonalPairing_monomial_left, monomialProdWeight_single, pow_one, hi, zero_mul,
    mul_zero]

end Witnesses

end MvPolynomial
