module

public import PaperLib.RingTheory.Derivation.PseudoDifferential

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Projections and Formal Adjoint of Pseudo-Differential Operators

This module develops the differential and negative projections, the differential action on the
base ring, and the formal adjoint anti-involution on `D.PseudoDiffOperator` over a commutative
differential `ℚ`-algebra `(A, D)`, proven under standard Lean axioms.

## Main declarations

- `Derivation.PseudoDiffOperator.posPart`, `negPart`: Projections onto non-negative and negative
  orders of `∂`.
- `Derivation.PseudoDiffOperator.evalDiff`: Differential action `P_+(f) = ∑_{n ≥ 0} p_n D^n(f)`
  on `A`.
- `Derivation.PseudoDiffOperator.formalAdjoint`: Formal adjoint anti-involution `P ↦ P^*`.
- `Derivation.PseudoDiffOperator.formalAdjoint_mul`, `formalAdjoint_formalAdjoint`:
  Anti-multiplicativity `(P * Q)^* = Q^* * P^*` and involutivity `(P^*)^* = P`.
- `Derivation.PseudoDiffOperator.comm_diff_rankOne_negPart`, `rankOne_mul_rankOne`: Rank-one
  commutator identity `[K, f ∂⁻¹ g]_- = K_+(f) ∂⁻¹ g - f ∂⁻¹ K_+^*(g)` and product identity
  `(f ∂⁻¹ g)(h ∂⁻¹ w) = (f U) ∂⁻¹ w - f ∂⁻¹ (U w)` for `D(U) = g h`.

## References

* Kelei Tian, Jingsong He, Jipeng Cheng, Yi Cheng, *Additional symmetries of constrained CKP and
  BKP hierarchies*, arXiv:1007.2701 (2010) (source licensed under CC BY 3.0).
-/

public section

universe u

namespace Derivation.PseudoDiffOperator

variable {A : Type u} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A}

section Projections

/-- Differential part `P_+ = ∑_{i ≥ 0} p_i ∂^i` of a pseudo-differential operator `P`. -/
def posPart (P : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff i := if 0 ≤ i then P.coeff i else 0
  bddAbove := by
    obtain ⟨NP, hP⟩ := P.bddAbove
    exact ⟨NP, fun i hi => by simp [hP i hi]⟩

/-- Negative part `P_- = ∑_{i < 0} p_i ∂^i` of a pseudo-differential operator `P`. -/
def negPart (P : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff i := if i < 0 then P.coeff i else 0
  bddAbove := by
    obtain ⟨NP, hP⟩ := P.bddAbove
    exact ⟨NP, fun i hi => by simp [hP i hi]⟩

/-- Differential action `P_+(f) = ∑_{n ≥ 0} p_n D^n(f)` on `f : A`. -/
noncomputable def evalDiff (P : D.PseudoDiffOperator) (f : A) : A :=
  ∑ n ∈ Finset.range (P.bddAbove.choose.toNat + 1), P.coeff n * iterDeriv D n f

@[simp]
theorem coeff_posPart (P : D.PseudoDiffOperator) (i : ℤ) :
    (posPart P).coeff i = if 0 ≤ i then P.coeff i else 0 := by
  dsimp [posPart]

@[simp]
theorem coeff_negPart (P : D.PseudoDiffOperator) (i : ℤ) :
    (negPart P).coeff i = if i < 0 then P.coeff i else 0 := by
  dsimp [negPart]

/-- Decomposition `P_+ + P_- = P`. -/
@[simp]
theorem posPart_add_negPart (P : D.PseudoDiffOperator) :
    posPart P + negPart P = P := by
  ext i
  simp only [coeff_add, coeff_posPart, coeff_negPart]
  by_cases hi : 0 ≤ i
  · have hnot : ¬i < 0 := by omega
    simp [hi, hnot]
  · have hlt : i < 0 := by omega
    simp [hi, hlt]

@[simp] theorem posPart_zero : posPart (0 : D.PseudoDiffOperator) = 0 := by ext i; simp

@[simp] theorem negPart_zero : negPart (0 : D.PseudoDiffOperator) = 0 := by ext i; simp

@[simp]
theorem posPart_one : posPart (1 : D.PseudoDiffOperator) = 1 := by
  ext i; simp only [coeff_posPart, coeff_one]; split_ifs <;> simp_all

@[simp]
theorem negPart_one : negPart (1 : D.PseudoDiffOperator) = 0 := by
  ext i; simp only [coeff_negPart, coeff_one, coeff_zero]
  by_cases hi : i = 0 <;> simp_all

@[simp]
theorem posPart_del : posPart (del D) = del D := by
  ext i; simp only [coeff_posPart, coeff_del]
  by_cases hi : i = 1 <;> simp_all

@[simp]
theorem negPart_del : negPart (del D) = 0 := by
  ext i; simp only [coeff_negPart, coeff_del, coeff_zero]
  by_cases hi : i = 1 <;> simp_all

@[simp]
theorem posPart_delInv : posPart (delInv D) = 0 := by
  ext i; simp only [coeff_posPart, coeff_delInv, coeff_zero]
  by_cases hi : i = -1 <;> simp_all

@[simp]
theorem negPart_delInv : negPart (delInv D) = delInv D := by
  ext i; simp only [coeff_negPart, coeff_delInv]
  by_cases hi : i = -1 <;> simp_all

@[simp]
theorem posPart_add (P Q : D.PseudoDiffOperator) :
    posPart (P + Q) = posPart P + posPart Q := by
  ext i; simp only [coeff_posPart, coeff_add]; split_ifs <;> simp

@[simp]
theorem negPart_add (P Q : D.PseudoDiffOperator) :
    negPart (P + Q) = negPart P + negPart Q := by
  ext i; simp only [coeff_negPart, coeff_add]; split_ifs <;> simp

@[simp]
theorem posPart_neg (P : D.PseudoDiffOperator) : posPart (-P) = -posPart P := by
  ext i; simp only [coeff_posPart, coeff_neg]; split_ifs <;> simp

@[simp]
theorem negPart_neg (P : D.PseudoDiffOperator) : negPart (-P) = -negPart P := by
  ext i; simp only [coeff_negPart, coeff_neg]; split_ifs <;> simp

@[simp]
theorem posPart_sub (P Q : D.PseudoDiffOperator) :
    posPart (P - Q) = posPart P - posPart Q := by
  ext i; simp only [coeff_posPart, coeff_sub]; split_ifs <;> simp

@[simp]
theorem negPart_sub (P Q : D.PseudoDiffOperator) :
    negPart (P - Q) = negPart P - negPart Q := by
  ext i; simp only [coeff_negPart, coeff_sub]; split_ifs <;> simp

@[simp]
theorem posPart_smul (q : ℚ) (P : D.PseudoDiffOperator) :
    posPart (q • P) = q • posPart P := by
  ext i; simp only [coeff_posPart, coeff_smul]; split_ifs <;> simp

@[simp]
theorem negPart_smul (q : ℚ) (P : D.PseudoDiffOperator) :
    negPart (q • P) = q • negPart P := by
  ext i; simp only [coeff_negPart, coeff_smul]; split_ifs <;> simp

@[simp]
theorem posPart_posPart (P : D.PseudoDiffOperator) : posPart (posPart P) = posPart P := by
  ext i; simp only [coeff_posPart]; split_ifs <;> rfl

@[simp]
theorem negPart_negPart (P : D.PseudoDiffOperator) : negPart (negPart P) = negPart P := by
  ext i; simp only [coeff_negPart]; split_ifs <;> rfl

@[simp]
theorem posPart_negPart (P : D.PseudoDiffOperator) : posPart (negPart P) = 0 := by
  ext i; simp only [coeff_posPart, coeff_negPart, coeff_zero]
  by_cases hi : 0 ≤ i
  · simp [hi, show ¬i < 0 by omega]
  · simp [hi]

@[simp]
theorem negPart_posPart (P : D.PseudoDiffOperator) : negPart (posPart P) = 0 := by
  ext i; simp only [coeff_negPart, coeff_posPart, coeff_zero]
  by_cases hi : i < 0
  · simp [hi, show ¬0 ≤ i by omega]
  · simp [hi]

/-- Characterization of purely negative-order operators (`P_+ = 0`). -/
theorem posPart_eq_zero_iff (P : D.PseudoDiffOperator) :
    posPart P = 0 ↔ ∀ i : ℤ, 0 ≤ i → P.coeff i = 0 := by
  constructor
  · intro h i hi
    have h0 := congrArg (fun R => R.coeff i) h
    simpa [coeff_posPart, hi] using h0
  · intro h
    ext i
    simp only [coeff_posPart, coeff_zero]
    split_ifs with hi
    · exact h i hi
    · rfl

/-- Characterization of purely differential operators (`P_- = 0`). -/
theorem negPart_eq_zero_iff (P : D.PseudoDiffOperator) :
    negPart P = 0 ↔ ∀ i : ℤ, i < 0 → P.coeff i = 0 := by
  constructor
  · intro h i hi
    have h0 := congrArg (fun R => R.coeff i) h
    simpa [coeff_negPart, hi] using h0
  · intro h
    ext i
    simp only [coeff_negPart, coeff_zero]
    split_ifs with hi
    · exact h i hi
    · rfl

private theorem genBinom_eq_zero_of_nat_lt {i : ℤ} {j : ℕ} (hi : 0 ≤ i) (hij : i.toNat < j) :
    genBinom i j = 0 := by
  have hi_eq : i = (i.toNat : ℤ) := by omega
  rw [hi_eq, genBinom_natCast, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]

/-- The product of two differential operators (`P_- = 0`, `Q_- = 0`) is differential. -/
theorem negPart_mul_of_negPart_eq_zero {P Q : D.PseudoDiffOperator}
    (hP : negPart P = 0) (hQ : negPart Q = 0) :
    negPart (P * Q) = 0 := by
  rw [negPart_eq_zero_iff] at hP hQ ⊢
  intro k hk
  rw [coeff_mul_eq P.bddAbove.choose_spec Q.bddAbove.choose_spec k]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i < 0
  · rw [hP i hi, zero_mul, smul_zero]
  · have hi0 : 0 ≤ i := by omega
    by_cases hij : i.toNat < j
    · rw [genBinom_eq_zero_of_nat_lt hi0 hij, zero_smul]
    · have hl : k + (j : ℤ) - i < 0 := by omega
      rw [hQ _ hl, iterDeriv_map_zero, mul_zero, smul_zero]

/-- The product of two negative-order operators (`P_+ = 0`, `Q_+ = 0`) has negative order. -/
theorem posPart_mul_of_posPart_eq_zero {P Q : D.PseudoDiffOperator}
    (hP : posPart P = 0) (hQ : posPart Q = 0) :
    posPart (P * Q) = 0 := by
  rw [posPart_eq_zero_iff] at hP hQ ⊢
  intro k hk
  have h1 : ∀ i : ℤ, (-1 : ℤ) < i → P.coeff i = 0 := fun i hi => hP i (by omega)
  have h2 : ∀ l : ℤ, (-1 : ℤ) < l → Q.coeff l = 0 := fun l hl => hQ l (by omega)
  exact coeff_mul_eq_zero_of_gt h1 h2 (by omega)

/-- For a differential operator `P`, `[P, Q]_- = [P, Q_-]_-`. -/
theorem negPart_comm_posPart_left {P : D.PseudoDiffOperator} (hP : negPart P = 0)
    (Q : D.PseudoDiffOperator) :
    negPart (P * Q - Q * P) = negPart (P * negPart Q - negPart Q * P) := by
  have hQ : Q = posPart Q + negPart Q := (posPart_add_negPart Q).symm
  have hsplit : P * Q - Q * P =
      (P * posPart Q - posPart Q * P) + (P * negPart Q - negPart Q * P) := by
    conv_lhs => rw [hQ]
    rw [mul_add, add_mul]
    abel
  rw [hsplit, negPart_add, negPart_sub,
    negPart_mul_of_negPart_eq_zero hP (negPart_posPart Q),
    negPart_mul_of_negPart_eq_zero (negPart_posPart Q) hP,
    sub_self, zero_add]

/-- Evaluation of `evalDiff P f` using any upper bound `N` on the support of `P`. -/
theorem evalDiff_eq_of_bound {P : D.PseudoDiffOperator} {N : ℤ}
    (hN : ∀ i : ℤ, N < i → P.coeff i = 0) (f : A) :
    evalDiff P f = ∑ n ∈ Finset.range (N.toNat + 1), P.coeff n * iterDeriv D n f := by
  let M := max P.bddAbove.choose N
  suffices h : ∀ {B : ℤ}, (∀ i : ℤ, B < i → P.coeff i = 0) → B ≤ M →
      (∑ n ∈ Finset.range (B.toNat + 1), P.coeff n * iterDeriv D n f) =
      ∑ n ∈ Finset.range (M.toNat + 1), P.coeff n * iterDeriv D n f by
    rw [evalDiff, h P.bddAbove.choose_spec (le_max_left _ _), h hN (le_max_right _ _)]
  intro B hB hBM
  have hsub : B.toNat + 1 ≤ M.toNat + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hsub)]
  intro n _ hnot
  have hn : B.toNat + 1 ≤ n := by rwa [Finset.mem_range, not_lt] at hnot
  have hBn : B < (n : ℤ) := by omega
  rw [hB n hBn, zero_mul]

@[simp]
theorem evalDiff_zero (f : A) : evalDiff (0 : D.PseudoDiffOperator) f = 0 := by
  rw [evalDiff_eq_of_bound (N := 0) (fun _ _ => rfl)]
  simp

@[simp]
theorem evalDiff_one (f : A) : evalDiff (1 : D.PseudoDiffOperator) f = f := by
  rw [evalDiff_eq_of_bound (N := 0) (fun i hi => by simp [ne_of_gt hi])]
  simp

@[simp]
theorem evalDiff_ofCoeff (a f : A) : evalDiff (ofCoeff D a) f = a * f := by
  rw [evalDiff_eq_of_bound (N := 0) (fun i hi => by simp [ne_of_gt hi])]
  simp

@[simp]
theorem evalDiff_del (f : A) : evalDiff (del D) f = D f := by
  rw [evalDiff_eq_of_bound (N := 1) (fun i hi => by simp [ne_of_gt hi])]
  have h2 : (1 : ℤ).toNat + 1 = 2 := rfl
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp

@[simp]
theorem evalDiff_posPart (P : D.PseudoDiffOperator) (f : A) :
    evalDiff (posPart P) f = evalDiff P f := by
  rw [evalDiff_eq_of_bound (P := posPart P) (N := P.bddAbove.choose)
    (fun i hi => by simp [P.bddAbove.choose_spec i hi]), evalDiff]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  simp [coeff_posPart, hn]

@[simp]
theorem evalDiff_add (P Q : D.PseudoDiffOperator) (f : A) :
    evalDiff (P + Q) f = evalDiff P f + evalDiff Q f := by
  obtain ⟨NP, hP⟩ := P.bddAbove
  obtain ⟨NQ, hQ⟩ := Q.bddAbove
  let N := max NP NQ
  have hP' : ∀ i, N < i → P.coeff i = 0 := fun i hi => hP i (lt_of_le_of_lt (le_max_left _ _) hi)
  have hQ' : ∀ i, N < i → Q.coeff i = 0 := fun i hi => hQ i (lt_of_le_of_lt (le_max_right _ _) hi)
  have hPQ' : ∀ i, N < i → (P + Q).coeff i = 0 := fun i hi => by
    simp [hP' i hi, hQ' i hi]
  rw [evalDiff_eq_of_bound hPQ', evalDiff_eq_of_bound hP', evalDiff_eq_of_bound hQ',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [add_mul]

@[simp]
theorem evalDiff_neg (P : D.PseudoDiffOperator) (f : A) :
    evalDiff (-P) f = -evalDiff P f := by
  obtain ⟨NP, hP⟩ := P.bddAbove
  rw [evalDiff_eq_of_bound (P := -P) (N := NP) (fun i hi => by simp [hP i hi]),
    evalDiff_eq_of_bound hP, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => by simp

@[simp]
theorem evalDiff_sub (P Q : D.PseudoDiffOperator) (f : A) :
    evalDiff (P - Q) f = evalDiff P f - evalDiff Q f := by
  rw [sub_eq_add_neg, evalDiff_add, evalDiff_neg, sub_eq_add_neg]

@[simp]
theorem evalDiff_smul (q : ℚ) (P : D.PseudoDiffOperator) (f : A) :
    evalDiff (q • P) f = q • evalDiff P f := by
  obtain ⟨NP, hP⟩ := P.bddAbove
  rw [evalDiff_eq_of_bound (P := q • P) (N := NP) (fun i hi => by simp [hP i hi]),
    evalDiff_eq_of_bound hP, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => by simp

private theorem exists_nat_upperBound (P : D.PseudoDiffOperator) :
    ∃ d : ℕ, ∀ i : ℤ, (d : ℤ) < i → P.coeff i = 0 := by
  obtain ⟨N, hN⟩ := P.bddAbove
  refine ⟨(max N 0).toNat, fun i hi => hN i ?_⟩
  have hmax : ((max N 0).toNat : ℤ) = max N 0 := Int.toNat_of_nonneg (le_max_right _ _)
  have hNle : N ≤ max N 0 := le_max_left _ _
  omega

/-- Action of a product of differential operators: `(P * Q)_+(f) = P_+(Q_+(f))`. -/
theorem evalDiff_mul {P Q : D.PseudoDiffOperator} (hP : negPart P = 0) (hQ : negPart Q = 0)
    (f : A) : evalDiff (P * Q) f = evalDiff P (evalDiff Q f) := by
  rw [negPart_eq_zero_iff] at hP hQ
  obtain ⟨dP, hP'⟩ := exists_nat_upperBound P
  obtain ⟨dQ, hQ'⟩ := exists_nat_upperBound Q
  have hPQ' : ∀ k : ℤ, ((dP + dQ : ℕ) : ℤ) < k → (P * Q).coeff k = 0 := fun k hk =>
    coeff_mul_eq_zero_of_gt hP' hQ' (by omega)
  have hR : evalDiff P (evalDiff Q f) =
      ∑ a ∈ Finset.range (dP + 1), ∑ l ∈ Finset.range (dQ + 1),
        ∑ j ∈ Finset.range (a + 1),
          (Nat.choose a j : ℚ) •
            (P.coeff a * (iterDeriv D j (Q.coeff l) * iterDeriv D (a - j + l) f)) := by
    rw [evalDiff_eq_of_bound hP', evalDiff_eq_of_bound hQ']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iterDeriv_map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [iterDeriv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← iterDeriv_add, mul_smul_comm]
  have hL : evalDiff (P * Q) f =
      ∑ k ∈ Finset.range (dP + dQ + 1),
        ∑ j ∈ Finset.range (dP + 1),
          ∑ a ∈ Finset.range (dP + 1),
            genBinom a j •
              (P.coeff a * iterDeriv D j (Q.coeff ((k : ℤ) + j - a))) * iterDeriv D k f := by
    rw [evalDiff_eq_of_bound hPQ']
    have htoNat : (((dP + dQ : ℕ) : ℤ).toNat + 1) = dP + dQ + 1 := by omega
    rw [htoNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ dP + dQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_mul_eq hP' hQ' k]
    have houter : (∑ j ∈ Finset.range (((dP : ℤ) + (dQ : ℤ) - k + 1).toNat),
        ∑ i ∈ Finset.Icc ((k : ℤ) - dQ) dP,
          genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff ((k : ℤ) + j - i)))) =
        ∑ j ∈ Finset.range (dP + 1),
          ∑ a ∈ Finset.range (dP + 1),
            genBinom a j • (P.coeff a * iterDeriv D j (Q.coeff ((k : ℤ) + j - a))) := by
      let U := max (((dP : ℤ) + (dQ : ℤ) - k + 1).toNat) (dP + 1)
      have h1 : (∑ j ∈ Finset.range (((dP : ℤ) + (dQ : ℤ) - k + 1).toNat),
          ∑ i ∈ Finset.Icc ((k : ℤ) - dQ) dP,
            genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff ((k : ℤ) + j - i)))) =
          ∑ j ∈ Finset.range U,
            ∑ i ∈ Finset.Icc (-(dQ : ℤ)) dP,
              genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff ((k : ℤ) + j - i))) := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hsub_icc : Finset.Icc ((k : ℤ) - dQ) dP ⊆ Finset.Icc (-(dQ : ℤ)) dP :=
            Finset.Icc_subset_Icc (by omega) le_rfl
          rw [← Finset.sum_subset hsub_icc]
          intro i hi hnot
          rw [Finset.mem_Icc] at hi hnot
          have hl : (dQ : ℤ) < (k : ℤ) + (j : ℤ) - i := by omega
          rw [hQ' _ hl, iterDeriv_map_zero, mul_zero, smul_zero]
        · intro j _ hnot
          have hj : ((dP : ℤ) + (dQ : ℤ) - k + 1).toNat ≤ j := by
            rwa [Finset.mem_range, not_lt] at hnot
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          have hl : (dQ : ℤ) < (k : ℤ) + (j : ℤ) - i := by omega
          rw [hQ' _ hl, iterDeriv_map_zero, mul_zero, smul_zero]
      have h2 : (∑ j ∈ Finset.range (dP + 1),
          ∑ a ∈ Finset.range (dP + 1),
            genBinom a j • (P.coeff a * iterDeriv D j (Q.coeff ((k : ℤ) + j - a)))) =
          ∑ j ∈ Finset.range U,
            ∑ i ∈ Finset.Icc (-(dQ : ℤ)) dP,
              genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff ((k : ℤ) + j - i))) := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ dP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub_icc : Finset.Icc (0 : ℤ) dP ⊆ Finset.Icc (-(dQ : ℤ)) dP :=
            Finset.Icc_subset_Icc (by omega) le_rfl
          rw [← Finset.sum_subset hsub_icc]
          · refine Finset.sum_bij (fun (a : ℕ) _ => (a : ℤ)) ?_ ?_ ?_ ?_
            · intro a ha
              have := Finset.mem_range.mp ha
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro a₁ _ a₂ _ h; exact Int.ofNat.inj h
            · intro i hi; rw [Finset.mem_Icc] at hi
              exact ⟨i.toNat, Finset.mem_range.mpr (by omega), by omega⟩
            · intro a _; rfl
          · intro i hi hnot
            rw [Finset.mem_Icc] at hi hnot
            have hi_neg : i < 0 := by omega
            rw [hP i hi_neg, zero_mul, smul_zero]
        · intro j _ hnot
          have hj : dP + 1 ≤ j := by rwa [Finset.mem_range, not_lt] at hnot
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          by_cases hi_neg : i < 0
          · rw [hP i hi_neg, zero_mul, smul_zero]
          · rw [genBinom_eq_zero_of_nat_lt (by omega) (by omega), zero_smul]
      rw [h1, h2]
    rw [houter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  rw [hL, hR]
  let S₁ := (Finset.range (dP + 1)).sigma fun a =>
    (Finset.range (dQ + 1)).sigma fun _ => Finset.range (a + 1)
  let S₂ := (Finset.range (dP + dQ + 1)).sigma fun _ =>
    (Finset.range (dP + 1)).sigma fun _ => Finset.range (dP + 1)
  have hR_sig : (∑ a ∈ Finset.range (dP + 1), ∑ l ∈ Finset.range (dQ + 1),
      ∑ j ∈ Finset.range (a + 1),
        (Nat.choose a j : ℚ) •
          (P.coeff a * (iterDeriv D j (Q.coeff l) * iterDeriv D (a - j + l) f))) =
      ∑ x ∈ S₁,
        (Nat.choose x.1 x.2.2 : ℚ) •
          (P.coeff x.1 * (iterDeriv D x.2.2 (Q.coeff x.2.1) *
            iterDeriv D (x.1 - x.2.2 + x.2.1) f)) := by
    simp only [S₁, Finset.sum_sigma']
  have hL_sig : (∑ k ∈ Finset.range (dP + dQ + 1), ∑ j ∈ Finset.range (dP + 1),
      ∑ a ∈ Finset.range (dP + 1),
        genBinom a j •
          (P.coeff a * iterDeriv D j (Q.coeff ((k : ℤ) + j - a))) * iterDeriv D k f) =
      ∑ y ∈ S₂,
        genBinom y.2.2 y.2.1 •
          (P.coeff y.2.2 * iterDeriv D y.2.1 (Q.coeff ((y.1 : ℤ) + y.2.1 - y.2.2))) *
            iterDeriv D y.1 f := by
    simp only [S₂, Finset.sum_sigma']
  rw [hR_sig, hL_sig]
  let S₁' := S₁.image (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ =>
    (⟨x.1 - x.2.2 + x.2.1, ⟨x.2.2, x.1⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ))
  have hsub_S : S₁' ⊆ S₂ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨a, ⟨l, j⟩⟩, hx, rfl⟩
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hx
    simp only [S₂, Finset.mem_sigma, Finset.mem_range]
    exact ⟨by omega, by omega, hx.1⟩
  rw [← Finset.sum_subset hsub_S]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ⟨a, ⟨l, j⟩⟩ hx => ?_
      simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hx
      have hidx : ((a - j + l : ℕ) : ℤ) + (j : ℤ) - (a : ℤ) = (l : ℤ) := by omega
      rw [hidx, genBinom_natCast, smul_mul_assoc, mul_assoc]
    · intro ⟨a₁, ⟨l₁, j₁⟩⟩ _ ⟨a₂, ⟨l₂, j₂⟩⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hk_eq, hj_eq, ha_eq⟩ := heq
      subst ha_eq; subst hj_eq
      have hl_eq : l₁ = l₂ := by omega
      subst hl_eq; rfl
  · intro ⟨k, ⟨j, a⟩⟩ hy hnot
    simp only [S₂, Finset.mem_sigma, Finset.mem_range] at hy
    by_cases hja : a < j
    · rw [genBinom_eq_zero_of_nat_lt (Int.natCast_nonneg a) hja, zero_smul, zero_mul]
    · have hl_neg : (k : ℤ) + (j : ℤ) - (a : ℤ) < 0 ∨
          (dQ : ℤ) < (k : ℤ) + (j : ℤ) - (a : ℤ) := by
        by_contra hok
        obtain ⟨h1, h2⟩ := not_or.mp hok
        have h1' : 0 ≤ (k : ℤ) + (j : ℤ) - (a : ℤ) := le_of_not_gt h1
        have h2' : (k : ℤ) + (j : ℤ) - (a : ℤ) ≤ (dQ : ℤ) := le_of_not_gt h2
        apply hnot
        refine Finset.mem_image.mpr ⟨⟨a, ⟨((k : ℤ) + (j : ℤ) - (a : ℤ)).toNat, j⟩⟩, ?_, ?_⟩
        · simp only [S₁, Finset.mem_sigma, Finset.mem_range]
          exact ⟨hy.2.2, by omega, by omega⟩
        · refine Sigma.ext (by dsimp only; omega) (heq_of_eq (Sigma.ext rfl (heq_of_eq rfl)))
      rcases hl_neg with hl_neg | hl_gt
      · rw [hQ _ hl_neg, iterDeriv_map_zero, mul_zero, smul_zero, zero_mul]
      · rw [hQ' _ hl_gt, iterDeriv_map_zero, mul_zero, smul_zero, zero_mul]

end Projections

section FormalAdjoint

private def intSign (z : ℤ) : ℚ := if z % 2 = 0 then 1 else -1

private theorem intSign_zero : intSign 0 = 1 := rfl

private theorem intSign_add_one (z : ℤ) : intSign (z + 1) = -intSign z := by
  have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hz with hz | hz <;> simp [intSign, Int.add_emod, hz]

private theorem intSign_neg (z : ℤ) : intSign (-z) = intSign z := by
  have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hz with hz | hz <;> simp [intSign, Int.neg_emod, hz]

private theorem intSign_add (a b : ℤ) : intSign (a + b) = intSign a * intSign b := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [intSign, Int.add_emod, ha, hb]

private theorem intSign_sub (a b : ℤ) : intSign (a - b) = intSign a * intSign b := by
  rw [sub_eq_add_neg, intSign_add, intSign_neg]

private theorem intSign_mul_self (z : ℤ) : intSign z * intSign z = 1 := by
  have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hz with hz | hz <;> simp [intSign, hz]

private theorem intSign_ofNat (n : ℕ) : intSign (n : ℤ) = (-1 : ℚ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast
    rw [intSign_add_one, ih, pow_succ]
    ring

private theorem neg_one_zpow_eq_intSign (z : ℤ) : (-1 : ℚ) ^ z = intSign z := by
  cases z with
  | ofNat n =>
    change (-1 : ℚ) ^ (n : ℤ) = intSign (n : ℤ)
    rw [zpow_natCast, intSign_ofNat]
  | negSucc n =>
    rw [zpow_negSucc, ← intSign_ofNat, Int.negSucc_eq, intSign_neg]
    have hinv : intSign ((n + 1 : ℕ) : ℤ) = 1 ∨
        intSign ((n + 1 : ℕ) : ℤ) = -1 := by
      simp only [intSign]; split_ifs <;> simp
    have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    rcases hinv with h | h <;> rw [h] <;> norm_num

private theorem succ_mul_genBinom_add_one (x : ℤ) (j : ℕ) :
    ((j + 1 : ℕ) : ℚ) * genBinom (x + 1) (j + 1) = ((x : ℚ) + 1) * genBinom x j := by
  induction j with
  | zero =>
    rw [succ_mul_genBinom_succ, genBinom_zero, genBinom_zero]
    push_cast
    ring
  | succ j ih =>
    have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    apply mul_left_cancel₀ hj
    have h1 := succ_mul_genBinom_succ (x + 1) (j + 1)
    have h2 := succ_mul_genBinom_succ x j
    have hstep1 : ((j + 1 : ℕ) : ℚ) * (((j + 1 + 1 : ℕ) : ℚ) * genBinom (x + 1) (j + 1 + 1)) =
        ((x : ℚ) - j) * (((j + 1 : ℕ) : ℚ) * genBinom (x + 1) (j + 1)) := by
      calc
        ((j + 1 : ℕ) : ℚ) * (((j + 1 + 1 : ℕ) : ℚ) * genBinom (x + 1) (j + 1 + 1))
          = ((j + 1 : ℕ) : ℚ) * ((((x + 1 : ℤ) : ℚ) - (j + 1 : ℕ)) *
              genBinom (x + 1) (j + 1)) := by rw [h1]
        _ = ((x : ℚ) - j) * (((j + 1 : ℕ) : ℚ) * genBinom (x + 1) (j + 1)) := by
            push_cast; ring
    rw [hstep1, ih]
    push_cast at h2 ⊢
    linear_combination -((x : ℚ) + 1) * h2

private theorem genBinom_add_one_succ (x : ℤ) (j : ℕ) :
    genBinom (x + 1) (j + 1) = genBinom x (j + 1) + genBinom x j := by
  have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  apply mul_left_cancel₀ hj
  rw [succ_mul_genBinom_add_one, mul_add, succ_mul_genBinom_succ]
  push_cast
  ring

/-- Formal adjoint `P^* = ∑_{i ∈ ℤ} (-1)^i ∂^i · p_i` of a pseudo-differential operator `P`. -/
noncomputable def formalAdjoint (P : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff k :=
    ∑ j ∈ Finset.range (P.bddAbove.choose - k + 1).toNat,
      (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j))
  bddAbove := by
    refine ⟨P.bddAbove.choose, fun k hk => ?_⟩
    have h0 : (P.bddAbove.choose - k + 1).toNat = 0 := by omega
    simp [h0]

/-- Explicit finite-sum formula for `(formalAdjoint P).coeff k` given any upper bound `N`. -/
theorem coeff_formalAdjoint_eq {P : D.PseudoDiffOperator} {N : ℤ}
    (hN : ∀ i : ℤ, N < i → P.coeff i = 0) (k : ℤ) :
    (formalAdjoint P).coeff k =
      ∑ j ∈ Finset.range (N - k + 1).toNat,
        ((-1 : ℚ) ^ (k + (j : ℤ)) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j)) := by
  simp_rw [neg_one_zpow_eq_intSign]
  let M := max P.bddAbove.choose N
  suffices h : ∀ {B : ℤ}, (∀ i : ℤ, B < i → P.coeff i = 0) → B ≤ M →
      (∑ j ∈ Finset.range (B - k + 1).toNat,
        (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j))) =
      ∑ j ∈ Finset.range (M - k + 1).toNat,
        (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j)) by
    have hdef : (formalAdjoint P).coeff k =
        ∑ j ∈ Finset.range (P.bddAbove.choose - k + 1).toNat,
          (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j)) := by
      dsimp [formalAdjoint]
    rw [hdef, h P.bddAbove.choose_spec (le_max_left _ _), h hN (le_max_right _ _)]
  intro B hB hBM
  have hsub : (B - k + 1).toNat ≤ (M - k + 1).toNat := by omega
  rw [← Finset.sum_subset (Finset.range_mono hsub)]
  intro j _ hnot
  have hj : (B - k + 1).toNat ≤ j := by rwa [Finset.mem_range, not_lt] at hnot
  have hBjk : B < k + (j : ℤ) := by omega
  rw [hB _ hBjk, iterDeriv_map_zero, smul_zero]

private theorem coeff_formalAdjoint_eq_intSign {P : D.PseudoDiffOperator} {N : ℤ}
    (hN : ∀ i : ℤ, N < i → P.coeff i = 0) (k : ℤ) :
    (formalAdjoint P).coeff k =
      ∑ j ∈ Finset.range (N - k + 1).toNat,
        (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j)) := by
  rw [coeff_formalAdjoint_eq hN k]
  simp_rw [neg_one_zpow_eq_intSign]

private theorem coeff_formalAdjoint_eq_zero_of_gt {P : D.PseudoDiffOperator} {N k : ℤ}
    (hN : ∀ i : ℤ, N < i → P.coeff i = 0) (hk : N < k) :
    (formalAdjoint P).coeff k = 0 := by
  rw [coeff_formalAdjoint_eq hN k]
  have h0 : (N - k + 1).toNat = 0 := by omega
  simp [h0]

private theorem exists_upperBound_ge (P : D.PseudoDiffOperator) (k : ℤ) :
    ∃ (N : ℤ) (M : ℕ), (∀ i : ℤ, N < i → P.coeff i = 0) ∧ (M : ℤ) = N - k := by
  obtain ⟨NP0, hP0⟩ := P.bddAbove
  refine ⟨max NP0 k, (max NP0 k - k).toNat, ?_, ?_⟩
  · intro i hi
    exact hP0 i (lt_of_le_of_lt (le_max_left _ _) hi)
  · exact Int.toNat_of_nonneg (by omega)

@[simp]
theorem formalAdjoint_zero : formalAdjoint (0 : D.PseudoDiffOperator) = 0 := by
  ext k
  rw [coeff_formalAdjoint_eq (N := 0) (fun _ _ => rfl)]
  simp

@[simp]
theorem formalAdjoint_ofCoeff (a : A) :
    formalAdjoint (ofCoeff D a) = ofCoeff D a := by
  ext k
  rw [coeff_formalAdjoint_eq_intSign (N := 0) (fun i hi => by simp [ne_of_gt hi])]
  by_cases hk : 0 < k
  · have h0 : (0 - k + 1).toNat = 0 := by omega
    rw [h0, Finset.range_zero, Finset.sum_empty, coeff_ofCoeff,
      ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hk))]
  · by_cases hk0 : k = 0
    · subst hk0; simp [intSign_zero]
    · have hk_neg : k < 0 := by omega
      have hmem : (-k).toNat ∈ Finset.range (0 - k + 1).toNat := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (-k).toNat]
      · have hkj : k + ((-k).toNat : ℤ) = 0 := by omega
        have hpos : 0 < (-k).toNat := by omega
        rw [hkj, genBinom_eq_zero_of_nat_lt le_rfl hpos, mul_zero, zero_smul, coeff_ofCoeff,
          ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hk_neg))]
      · intro j _ hne
        have hkj : k + (j : ℤ) ≠ 0 := by omega
        simp [hkj]
      · intro hnot; exact absurd hmem hnot

@[simp]
theorem formalAdjoint_one : formalAdjoint (1 : D.PseudoDiffOperator) = 1 := by
  have h1 : (1 : D.PseudoDiffOperator) = ofCoeff D 1 := by ext i; simp
  rw [h1]
  exact formalAdjoint_ofCoeff 1

/-- Formal adjoint of a monomial: `(a ∂^n)^* = (-1)^n ∂^n · a`. -/
theorem formalAdjoint_single (a : A) (n : ℤ) :
    formalAdjoint (single D a n) = (-1 : ℚ) ^ n • (single D 1 n * ofCoeff D a) := by
  ext k
  have hof : ofCoeff D a = single D a 0 := by ext i; simp
  rw [neg_one_zpow_eq_intSign, coeff_smul,
    coeff_formalAdjoint_eq_intSign (N := n) (fun i hi => by simp [ne_of_gt hi]),
    hof, coeff_single_mul_single]
  by_cases hkn : k ≤ n
  · have hkn0 : k ≤ n + 0 := by omega
    rw [ite_eq_left_iff.mpr (fun hc => absurd hkn0 hc), add_zero]
    have hmem : (n - k).toNat ∈ Finset.range (n - k + 1).toNat :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n - k).toNat]
    · have hkj : k + ((n - k).toNat : ℤ) = n := by omega
      rw [hkj, coeff_single, ite_eq_left_iff.mpr (fun hc => absurd rfl hc),
        one_mul, smul_smul]
    · intro j _ hne
      have hkj : k + (j : ℤ) ≠ n := by omega
      simp [hkj]
    · intro hnot; exact absurd hmem hnot
  · have hkn0 : ¬k ≤ n + 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hkn0), smul_zero]
    have h0 : (n - k + 1).toNat = 0 := by omega
    simp [h0]

@[simp]
theorem formalAdjoint_del : formalAdjoint (del D) = -del D := by
  have hdel : del D = single D 1 1 := by ext i; simp
  rw [hdel, formalAdjoint_single]
  have h1 : (-1 : ℚ) ^ (1 : ℤ) = -1 := by norm_num
  have h2 : ofCoeff D (1 : A) = 1 := ofCoeff_one
  rw [h1, h2, mul_one, neg_one_smul]

@[simp]
theorem formalAdjoint_delInv : formalAdjoint (delInv D) = -delInv D := by
  have hdelInv : delInv D = single D 1 (-1) := by ext i; simp
  rw [hdelInv, formalAdjoint_single]
  have h1 : (-1 : ℚ) ^ (-1 : ℤ) = -1 := by norm_num
  have h2 : ofCoeff D (1 : A) = 1 := ofCoeff_one
  rw [h1, h2, mul_one, neg_one_smul]

@[simp]
theorem formalAdjoint_add (P Q : D.PseudoDiffOperator) :
    formalAdjoint (P + Q) = formalAdjoint P + formalAdjoint Q := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  obtain ⟨NQ, hQ⟩ := Q.bddAbove
  let N := max NP NQ
  have hP' : ∀ i, N < i → P.coeff i = 0 := fun i hi => hP i (lt_of_le_of_lt (le_max_left _ _) hi)
  have hQ' : ∀ i, N < i → Q.coeff i = 0 := fun i hi => hQ i (lt_of_le_of_lt (le_max_right _ _) hi)
  have hPQ' : ∀ i, N < i → (P + Q).coeff i = 0 := fun i hi => by
    simp [hP' i hi, hQ' i hi]
  rw [coeff_add, coeff_formalAdjoint_eq_intSign hPQ', coeff_formalAdjoint_eq_intSign hP',
    coeff_formalAdjoint_eq_intSign hQ', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [iterDeriv_map_add, smul_add]

@[simp]
theorem formalAdjoint_neg (P : D.PseudoDiffOperator) :
    formalAdjoint (-P) = -formalAdjoint P := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  rw [coeff_neg, coeff_formalAdjoint_eq_intSign (P := -P) (N := NP) (fun i hi => by simp [hP i hi]),
    coeff_formalAdjoint_eq_intSign hP, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp

@[simp]
theorem formalAdjoint_sub (P Q : D.PseudoDiffOperator) :
    formalAdjoint (P - Q) = formalAdjoint P - formalAdjoint Q := by
  rw [sub_eq_add_neg, formalAdjoint_add, formalAdjoint_neg, sub_eq_add_neg]

@[simp]
theorem formalAdjoint_smul (q : ℚ) (P : D.PseudoDiffOperator) :
    formalAdjoint (q • P) = q • formalAdjoint P := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  rw [coeff_smul,
    coeff_formalAdjoint_eq_intSign (P := q • P) (N := NP) (fun i hi => by simp [hP i hi]),
    coeff_formalAdjoint_eq_intSign hP, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_smul, iterDeriv_map_smul, smul_comm q]

private theorem formalAdjoint_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → D.PseudoDiffOperator) :
    formalAdjoint (∑ x ∈ s, f x) = ∑ x ∈ s, formalAdjoint (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private theorem coeff_ofCoeff_mul (a : A) (P : D.PseudoDiffOperator) (k : ℤ) :
    (ofCoeff D a * P).coeff k = a * P.coeff k := by
  obtain ⟨N, _, hP, hM⟩ := exists_upperBound_ge P k
  have hof : ofCoeff D a = single D a 0 := by ext i; simp
  rw [hof, coeff_mul_eq (N₁ := 0) (N₂ := N) (fun i hi => by simp [ne_of_gt hi]) hP]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (k - N) 0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h0_r : 0 ∈ Finset.range (0 + N - k + 1).toNat := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro hnot; exact absurd h0_mem hnot
  · intro j _ hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [genBinom_eq_zero_of_nat_lt le_rfl (Nat.pos_of_ne_zero hj0), zero_smul]
    · simp [hi0]
  · intro hnot; exact absurd h0_r hnot

private theorem coeff_del_mul (P : D.PseudoDiffOperator) (k : ℤ) :
    (del D * P).coeff k = P.coeff (k - 1) + D (P.coeff k) := by
  obtain ⟨N, _, hP, hM⟩ := exists_upperBound_ge P (k + 1)
  have hdel : del D = single D 1 1 := by ext i; simp
  rw [hdel, coeff_mul_eq (N₁ := 1) (N₂ := N) (fun i hi => by simp [ne_of_gt hi]) hP]
  have h1_mem : (1 : ℤ) ∈ Finset.Icc (k - N) 1 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h01_sub : Finset.range 2 ⊆ Finset.range (1 + N - k + 1).toNat :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset h01_sub]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, add_zero, Nat.cast_one]
    have hs0 : (∑ i ∈ Finset.Icc (k - N) 1,
        genBinom i 0 • ((single D 1 1).coeff i * iterDeriv D 0 (P.coeff (k - i)))) =
        P.coeff (k - 1) := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hi1; simp [hi1]
      · intro hnot; exact absurd h1_mem hnot
    have hs1 : (∑ i ∈ Finset.Icc (k - N) 1,
        genBinom i 1 • ((single D 1 1).coeff i * iterDeriv D 1 (P.coeff (k + 1 - i)))) =
        D (P.coeff k) := by
      rw [Finset.sum_eq_single 1]
      · have hgb : genBinom 1 1 = 1 := by simpa using genBinom_natCast 1 1
        simp [hgb]
      · intro i _ hi1; simp [hi1]
      · intro hnot; exact absurd h1_mem hnot
    rw [hs0, hs1]
  · intro j _ hnot
    have hj2 : 2 ≤ j := by rwa [Finset.mem_range, not_lt] at hnot
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi1 : i = 1
    · subst hi1
      rw [genBinom_eq_zero_of_nat_lt (by omega) (by omega), zero_smul]
    · simp [hi1]

private theorem coeff_mul_del (P : D.PseudoDiffOperator) (k : ℤ) :
    (P * del D).coeff k = P.coeff (k - 1) := by
  obtain ⟨N, _, hP, hM⟩ := exists_upperBound_ge P k
  have hdel : del D = single D 1 1 := by ext i; simp
  rw [hdel, coeff_mul_eq (N₁ := N) (N₂ := 1) hP (fun l hl => by simp [ne_of_gt hl])]
  have hk_mem : k - 1 ∈ Finset.Icc (k - 1) N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h0_r : 0 ∈ Finset.range (N + 1 - k + 1).toNat := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single (k - 1)]
    · simp
    · intro i _ hne
      rw [coeff_single]
      split_ifs with h
      · omega
      · simp
    · intro hnot; exact absurd hk_mem hnot
  · intro j _ hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : k + (j : ℤ) - i = 1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hiter : iterDeriv D j (1 : A) = 0 := by
        rw [hm, iterDeriv_succ]
        clear hm hj0
        induction m with
        | zero => simp
        | succ m ihm => rw [iterDeriv_succ, ihm, map_zero]
      simp [h1, hiter]
    · simp [h1]
  · intro hnot; exact absurd h0_r hnot

private theorem formalAdjoint_ofCoeff_mul (a : A) (P : D.PseudoDiffOperator) :
    formalAdjoint (ofCoeff D a * P) = formalAdjoint P * ofCoeff D a := by
  ext k
  obtain ⟨N, M, hP, hM⟩ := exists_upperBound_ge P k
  have haP : ∀ i, N < i → (ofCoeff D a * P).coeff i = 0 := fun i hi => by
    rw [coeff_ofCoeff_mul, hP i hi, mul_zero]
  have hfP : ∀ r, N < r → (formalAdjoint P).coeff r = 0 :=
    fun r hr => coeff_formalAdjoint_eq_zero_of_gt hP hr
  have hNM : (N - k + 1).toNat = M + 1 := by omega
  have hof : ofCoeff D a = single D a 0 := by ext i; simp
  have hL : (formalAdjoint (ofCoeff D a * P)).coeff k =
      ∑ s ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (s + 1),
        (intSign (k + s) * genBinom (k + s) s * (Nat.choose s j : ℚ)) •
          (iterDeriv D j a * iterDeriv D (s - j) (P.coeff (k + s))) := by
    rw [coeff_formalAdjoint_eq_intSign haP k, hNM]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_ofCoeff_mul, iterDeriv_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  have hR : (formalAdjoint P * ofCoeff D a).coeff k =
      ∑ j ∈ Finset.range (M + 1), ∑ w ∈ Finset.range (M - j + 1),
        (genBinom (k + j) j * intSign (k + j + w) * genBinom (k + j + w) w) •
          (iterDeriv D w (P.coeff (k + j + w)) * iterDeriv D j a) := by
    rw [hof, coeff_mul_eq (N₁ := N) (N₂ := 0) hfP (fun l hl => by simp [ne_of_gt hl]),
      add_zero, hNM]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmem : k + (j : ℤ) ∈ Finset.Icc (k - 0) N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (k + (j : ℤ))]
    · have hsub0 : k + (j : ℤ) - (k + (j : ℤ)) = 0 := sub_self _
      rw [coeff_single, ite_eq_left_iff.mpr (fun hc => absurd hsub0 hc),
        coeff_formalAdjoint_eq_intSign hP (k + (j : ℤ))]
      have hMj : (N - (k + (j : ℤ)) + 1).toNat = M - j + 1 := by omega
      rw [hMj, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hkjw : k + (j : ℤ) + (w : ℤ) = k + ((j + w : ℕ) : ℤ) := by push_cast; ring
      rw [hkjw, smul_mul_assoc, smul_smul, ← mul_assoc]
    · intro i _ hne
      have hne0 : k + (j : ℤ) - i ≠ 0 := by omega
      simp [hne0]
    · intro hnot; exact absurd hmem hnot
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨s, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    exact ⟨by omega, by omega⟩
  · intro ⟨s₁, j₁⟩ hp₁ ⟨s₂, j₂⟩ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨hj, hs⟩ := h
    subst hj
    have hs_eq : s₁ = s₂ := by omega
    subst hs_eq; rfl
  · intro ⟨j, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨j + w, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · simp
  · intro ⟨s, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp only
    have hjs : j ≤ s := Nat.lt_succ_iff.mp hp.2
    have hks : k + (j : ℤ) + ((s - j : ℕ) : ℤ) = k + (s : ℤ) := by omega
    rw [hks, mul_comm (iterDeriv D j a)]
    congr 1
    have hch_symm : (Nat.choose s j : ℚ) = (Nat.choose s (s - j) : ℚ) := by
      rw [Nat.choose_symm hjs]
    have hgb := genBinom_mul_choose (x := k + (s : ℤ)) (Nat.sub_le s j)
    have hsub1 : k + (s : ℤ) - ((s - j : ℕ) : ℤ) = k + (j : ℤ) := by omega
    have hsub2 : s - (s - j) = j := by omega
    rw [hsub1, hsub2] at hgb
    rw [hch_symm]
    linear_combination intSign (k + (s : ℤ)) * hgb

private theorem formalAdjoint_del_mul (P : D.PseudoDiffOperator) :
    formalAdjoint (del D * P) = formalAdjoint P * (-del D) := by
  ext k
  obtain ⟨N, M, hP, hM⟩ := exists_upperBound_ge P k
  have hdP : ∀ i, N + 1 < i → (del D * P).coeff i = 0 := fun i hi => by
    rw [coeff_del_mul, hP (i - 1) (by omega), hP i (by omega), map_zero, add_zero]
  have hNM : (N + 1 - k + 1).toNat = M + 2 := by omega
  have hNM1 : (N - (k - 1) + 1).toNat = M + 2 := by omega
  rw [mul_neg, coeff_neg, coeff_mul_del, coeff_formalAdjoint_eq_intSign hdP k,
    coeff_formalAdjoint_eq_intSign hP (k - 1), hNM, hNM1]
  simp_rw [coeff_del_mul, iterDeriv_map_add, smul_add]
  rw [Finset.sum_add_distrib]
  have hsum1 : (∑ j ∈ Finset.range (M + 2),
      (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j - 1))) =
      -((intSign (k - 1 + (0 : ℤ)) * genBinom (k - 1 + (0 : ℤ)) 0) •
          iterDeriv D 0 (P.coeff (k - 1 + (0 : ℤ)))) +
      ∑ j ∈ Finset.range (M + 1),
        (intSign (k + (j + 1 : ℕ)) * genBinom (k + (j + 1 : ℕ)) (j + 1)) •
          iterDeriv D (j + 1) (P.coeff (k + j)) := by
    have hsplit1 : (∑ j ∈ Finset.range (M + 2),
        (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (P.coeff (k + j - 1))) =
        (∑ j ∈ Finset.range (M + 1),
          (intSign (k + (j + 1 : ℕ)) * genBinom (k + (j + 1 : ℕ)) (j + 1)) •
            iterDeriv D (j + 1) (P.coeff (k + (j + 1 : ℕ) - 1))) +
        (intSign (k + (0 : ℤ)) * genBinom (k + (0 : ℤ)) 0) •
          iterDeriv D 0 (P.coeff (k + (0 : ℤ) - 1)) :=
      Finset.sum_range_succ' _ _
    rw [hsplit1, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [add_zero, genBinom_zero, mul_one, iterDeriv_zero]
      have hs : intSign k = -intSign (k - 1) := by
        have h := intSign_add_one (k - 1)
        rw [sub_add_cancel] at h
        exact h
      rw [hs, neg_smul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : k + ((j + 1 : ℕ) : ℤ) - 1 = k + (j : ℤ) := by push_cast; ring
      rw [hidx]
  have hsum2 : (∑ j ∈ Finset.range (M + 2),
      (intSign (k + j) * genBinom (k + j) j) • iterDeriv D j (D (P.coeff (k + j)))) =
      ∑ j ∈ Finset.range (M + 1),
        (intSign (k + j) * genBinom (k + j) j) • iterDeriv D (j + 1) (P.coeff (k + j)) := by
    rw [Finset.sum_range_succ]
    have hlast : P.coeff (k + ((M + 1 : ℕ) : ℤ)) = 0 := hP _ (by omega)
    rw [hlast, map_zero, iterDeriv_map_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← iterDeriv_one, ← iterDeriv_add]
  have htail : (∑ j ∈ Finset.range (M + 1),
      (intSign (k + j) * genBinom (k + j) j) • iterDeriv D (j + 1) (P.coeff (k + j))) +
      (∑ j ∈ Finset.range (M + 1),
        (intSign (k + (j + 1 : ℕ)) * genBinom (k + (j + 1 : ℕ)) (j + 1)) •
          iterDeriv D (j + 1) (P.coeff (k + j))) =
      -(∑ j ∈ Finset.range (M + 1),
        (intSign (k - 1 + (j + 1 : ℕ)) * genBinom (k - 1 + (j + 1 : ℕ)) (j + 1)) •
          iterDeriv D (j + 1) (P.coeff (k - 1 + (j + 1 : ℕ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : k - 1 + ((j + 1 : ℕ) : ℤ) = k + (j : ℤ) := by push_cast; ring
    have hidx2 : k + ((j + 1 : ℕ) : ℤ) = k + (j : ℤ) + 1 := by push_cast; ring
    rw [hidx, hidx2, intSign_add_one, genBinom_add_one_succ, ← add_smul, ← neg_smul]
    congr 1
    ring
  have hsplitR : (∑ j ∈ Finset.range (M + 2),
      (intSign (k - 1 + j) * genBinom (k - 1 + j) j) • iterDeriv D j (P.coeff (k - 1 + j))) =
      (∑ j ∈ Finset.range (M + 1),
        (intSign (k - 1 + (j + 1 : ℕ)) * genBinom (k - 1 + (j + 1 : ℕ)) (j + 1)) •
          iterDeriv D (j + 1) (P.coeff (k - 1 + (j + 1 : ℕ)))) +
      (intSign (k - 1 + (0 : ℤ)) * genBinom (k - 1 + (0 : ℤ)) 0) •
        iterDeriv D 0 (P.coeff (k - 1 + (0 : ℤ))) :=
    Finset.sum_range_succ' _ _
  rw [hsum1, hsum2, hsplitR]
  simp only [add_zero, genBinom_zero, mul_one, iterDeriv_zero]
  linear_combination htail

private theorem formalAdjoint_delInv_mul (P : D.PseudoDiffOperator) :
    formalAdjoint (delInv D * P) = formalAdjoint P * (-delInv D) := by
  have h1 := formalAdjoint_del_mul (delInv D * P)
  rw [← mul_assoc, del_mul_delInv, one_mul] at h1
  calc
    formalAdjoint (delInv D * P)
      = formalAdjoint (delInv D * P) * 1 := (mul_one _).symm
    _ = formalAdjoint (delInv D * P) * (del D * delInv D) := by rw [del_mul_delInv]
    _ = (formalAdjoint (delInv D * P) * (-del D)) * (-delInv D) := by
        rw [← mul_assoc]; simp only [mul_neg, neg_mul, neg_neg]
    _ = formalAdjoint P * (-delInv D) := by rw [← h1]

private theorem formalAdjoint_del_pow_mul (m : ℕ) (P : D.PseudoDiffOperator) :
    formalAdjoint (single D 1 (m : ℤ) * P) =
      formalAdjoint P * formalAdjoint (single D 1 (m : ℤ)) := by
  induction m generalizing P with
  | zero =>
    have h1 : single D (1 : A) 0 = 1 := by ext i; simp
    simp [h1]
  | succ m ih =>
    have hdel : del D = single D 1 1 := by ext i; simp
    have hsplit : single D (1 : A) ((m + 1 : ℕ) : ℤ) = del D * single D 1 (m : ℤ) := by
      have h := single_one_mul_single_one (D := D) 1 (m : ℤ)
      have h1m : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1m, ← hdel] at h
      exact h.symm
    have hzero : formalAdjoint (del D * single D 1 (m : ℤ)) =
        formalAdjoint (single D 1 (m : ℤ)) * (-del D) :=
      formalAdjoint_del_mul (single D 1 (m : ℤ))
    rw [hsplit, mul_assoc, formalAdjoint_del_mul, ih, hzero, mul_assoc]

private theorem formalAdjoint_delInv_pow_mul (m : ℕ) (P : D.PseudoDiffOperator) :
    formalAdjoint (single D 1 (-(m : ℤ)) * P) =
      formalAdjoint P * formalAdjoint (single D 1 (-(m : ℤ))) := by
  induction m generalizing P with
  | zero =>
    have h1 : single D (1 : A) (-((0 : ℕ) : ℤ)) = 1 := by ext i; simp
    rw [h1, one_mul, formalAdjoint_one, mul_one]
  | succ m ih =>
    have hdelInv : delInv D = single D 1 (-1) := by ext i; simp
    have hsplit : single D (1 : A) (-((m + 1 : ℕ) : ℤ)) =
        delInv D * single D 1 (-(m : ℤ)) := by
      have h := single_one_mul_single_one (D := D) (-1) (-(m : ℤ))
      have h1m : (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1m, ← hdelInv] at h
      exact h.symm
    have hzero : formalAdjoint (delInv D * single D 1 (-(m : ℤ))) =
        formalAdjoint (single D 1 (-(m : ℤ))) * (-delInv D) :=
      formalAdjoint_delInv_mul (single D 1 (-(m : ℤ)))
    rw [hsplit, mul_assoc, formalAdjoint_delInv_mul, ih, hzero, mul_assoc]

private theorem formalAdjoint_single_mul (a : A) (n : ℤ) (P : D.PseudoDiffOperator) :
    formalAdjoint (single D a n * P) = formalAdjoint P * formalAdjoint (single D a n) := by
  have h1 : ∀ Q : D.PseudoDiffOperator,
      formalAdjoint (single D 1 n * Q) = formalAdjoint Q * formalAdjoint (single D 1 n) := by
    intro Q
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact formalAdjoint_del_pow_mul m Q
    · exact formalAdjoint_delInv_pow_mul m Q
  calc
    formalAdjoint (single D a n * P)
      = formalAdjoint (ofCoeff D a * (single D 1 n * P)) := by
        rw [single_eq_ofCoeff_mul_single_one, mul_assoc]
    _ = formalAdjoint (single D 1 n * P) * ofCoeff D a := formalAdjoint_ofCoeff_mul a _
    _ = (formalAdjoint P * formalAdjoint (single D 1 n)) * ofCoeff D a := by rw [h1 P]
    _ = formalAdjoint P * (formalAdjoint (single D 1 n) * ofCoeff D a) := mul_assoc _ _ _
    _ = formalAdjoint P * formalAdjoint (ofCoeff D a * single D 1 n) := by
        rw [formalAdjoint_ofCoeff_mul]
    _ = formalAdjoint P * formalAdjoint (single D a n) := by
        rw [← single_eq_ofCoeff_mul_single_one]

private noncomputable def truncFin (P : D.PseudoDiffOperator) (M N : ℤ) : D.PseudoDiffOperator :=
  ∑ i ∈ Finset.Icc M N, single D (P.coeff i) i

private theorem coeff_truncFin (P : D.PseudoDiffOperator) {M N : ℤ}
    (hN : ∀ i, N < i → P.coeff i = 0) (k : ℤ) (hk : M ≤ k) :
    (truncFin P M N).coeff k = P.coeff k := by
  rw [truncFin, coeff_finset_sum]
  by_cases hkN : k ≤ N
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      rw [coeff_single]
      split_ifs with h
      · exact absurd h.symm hik
      · rfl
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) hnot
  · push Not at hkN
    rw [hN k hkN]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [coeff_single]
    split_ifs with h
    · omega
    · rfl

private theorem truncFin_bddAbove (P : D.PseudoDiffOperator) {M N : ℤ} :
    ∀ i, N < i → (truncFin P M N).coeff i = 0 := by
  intro i hi
  rw [truncFin, coeff_finset_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hne : i ≠ r := by omega
  simp [hne]

/-- Anti-multiplicativity of the formal adjoint: `(P * Q)^* = Q^* * P^*`. -/
theorem formalAdjoint_mul (P Q : D.PseudoDiffOperator) :
    formalAdjoint (P * Q) = formalAdjoint Q * formalAdjoint P := by
  ext k
  obtain ⟨NP0, hP0⟩ := P.bddAbove
  obtain ⟨NQ0, hQ0⟩ := Q.bddAbove
  let NP := max NP0 0
  let NQ := max NQ0 0
  have hP : ∀ i, NP < i → P.coeff i = 0 := fun i hi => hP0 i (lt_of_le_of_lt (le_max_left _ _) hi)
  have hQ : ∀ l, NQ < l → Q.coeff l = 0 := fun l hl => hQ0 l (lt_of_le_of_lt (le_max_left _ _) hl)
  let M := k - NQ - 1
  let P' := truncFin P M NP
  have hP' : ∀ i, NP < i → P'.coeff i = 0 := truncFin_bddAbove P
  have hPQ : ∀ r, NP + NQ < r → (P * Q).coeff r = 0 :=
    fun r hr => coeff_mul_eq_zero_of_gt hP hQ hr
  have hP'Q : ∀ r, NP + NQ < r → (P' * Q).coeff r = 0 :=
    fun r hr => coeff_mul_eq_zero_of_gt hP' hQ hr
  have hfP : ∀ r, NP < r → (formalAdjoint P).coeff r = 0 :=
    fun r hr => coeff_formalAdjoint_eq_zero_of_gt hP hr
  have hfP' : ∀ r, NP < r → (formalAdjoint P').coeff r = 0 :=
    fun r hr => coeff_formalAdjoint_eq_zero_of_gt hP' hr
  have hfQ : ∀ r, NQ < r → (formalAdjoint Q).coeff r = 0 :=
    fun r hr => coeff_formalAdjoint_eq_zero_of_gt hQ hr
  have hL : (formalAdjoint (P * Q)).coeff k = (formalAdjoint (P' * Q)).coeff k := by
    rw [coeff_formalAdjoint_eq_intSign hPQ k, coeff_formalAdjoint_eq_intSign hP'Q k]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoeff : (P * Q).coeff (k + j) = (P' * Q).coeff (k + j) := by
      rw [coeff_mul_eq hP hQ (k + j), coeff_mul_eq hP' hQ (k + j)]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [coeff_truncFin P hP i (by omega)]
    rw [hcoeff]
  have hR : (formalAdjoint Q * formalAdjoint P).coeff k =
      (formalAdjoint Q * formalAdjoint P').coeff k := by
    rw [coeff_mul_eq hfQ hfP k, coeff_mul_eq hfQ hfP' k]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hf_eq : (formalAdjoint P).coeff (k + j - i) = (formalAdjoint P').coeff (k + j - i) := by
      rw [coeff_formalAdjoint_eq_intSign hP _, coeff_formalAdjoint_eq_intSign hP' _]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [coeff_truncFin P hP _ (by omega)]
    rw [hf_eq]
  have htrunc : formalAdjoint (P' * Q) = formalAdjoint Q * formalAdjoint P' := by
    dsimp [P', truncFin]
    rw [Finset.sum_mul, formalAdjoint_finset_sum, formalAdjoint_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => formalAdjoint_single_mul (P.coeff i) i Q
  rw [hL, htrunc, hR]

/-- Involutivity of the formal adjoint: `(P^*)^* = P`. -/
theorem formalAdjoint_formalAdjoint (P : D.PseudoDiffOperator) :
    formalAdjoint (formalAdjoint P) = P := by
  ext k
  obtain ⟨N, M, hP, hM⟩ := exists_upperBound_ge P k
  have hfP : ∀ r, N < r → (formalAdjoint P).coeff r = 0 :=
    fun r hr => coeff_formalAdjoint_eq_zero_of_gt hP hr
  have hNM : (N - k + 1).toNat = M + 1 := by omega
  rw [coeff_formalAdjoint_eq_intSign hfP k, hNM]
  have hexpand : (∑ r ∈ Finset.range (M + 1),
      (intSign (k + r) * genBinom (k + r) r) • iterDeriv D r ((formalAdjoint P).coeff (k + r))) =
      ∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M - r + 1),
        (intSign (k + r) * genBinom (k + r) r * intSign (k + r + s) * genBinom (k + r + s) s) •
          iterDeriv D (r + s) (P.coeff (k + r + s)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [coeff_formalAdjoint_eq_intSign hP (k + (r : ℤ))]
    have hMr : (N - (k + (r : ℤ)) + 1).toNat = M - r + 1 := by omega
    rw [hMr, iterDeriv_map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hkrs : k + (r : ℤ) + (s : ℤ) = k + ((r + s : ℕ) : ℤ) := by push_cast; ring
    rw [hkrs, iterDeriv_map_smul, ← iterDeriv_add, smul_smul, ← mul_assoc]
  rw [hexpand, Finset.sum_sigma']
  have hreindex : (∑ p ∈ (Finset.range (M + 1)).sigma (fun r => Finset.range (M - r + 1)),
      (intSign (k + p.1) * genBinom (k + p.1) p.1 *
        intSign (k + p.1 + p.2) * genBinom (k + p.1 + p.2) p.2) •
        iterDeriv D (p.1 + p.2) (P.coeff (k + p.1 + p.2))) =
      ∑ q ∈ (Finset.range (M + 1)).sigma (fun j => Finset.range (j + 1)),
        (intSign (k + q.2) * genBinom (k + q.2) q.2 *
          intSign (k + q.1) * genBinom (k + q.1) (q.1 - q.2)) •
          iterDeriv D q.1 (P.coeff (k + q.1)) := by
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨r, s⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      exact ⟨by omega, by omega⟩
    · intro ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨hrs, rfl⟩ := h
      have hs : s₁ = s₂ := by omega
      subst hs; rfl
    · intro ⟨j, r⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨r, j - r⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro ⟨r, s⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have h1 : r + s - r = s := Nat.add_sub_cancel_left r s
      have h2 : k + ((r + s : ℕ) : ℤ) = k + (r : ℤ) + (s : ℤ) := by push_cast; ring
      dsimp only
      rw [h1, h2]
  have hsig : (∑ q ∈ (Finset.range (M + 1)).sigma (fun j => Finset.range (j + 1)),
      (intSign (k + q.2) * genBinom (k + q.2) q.2 *
        intSign (k + q.1) * genBinom (k + q.1) (q.1 - q.2)) •
        iterDeriv D q.1 (P.coeff (k + q.1))) =
      ∑ j ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (j + 1),
        (intSign (k + r) * genBinom (k + r) r *
          intSign (k + j) * genBinom (k + j) (j - r)) •
          iterDeriv D j (P.coeff (k + j)) :=
    (Finset.sum_sigma' (Finset.range (M + 1)) (fun j => Finset.range (j + 1))
      (fun j r => (intSign (k + r) * genBinom (k + r) r *
        intSign (k + j) * genBinom (k + j) (j - r)) •
        iterDeriv D j (P.coeff (k + j)))).symm
  rw [hreindex, hsig, Finset.sum_range_succ']
  simp_rw [← Finset.sum_smul]
  have hvanish : (∑ m ∈ Finset.range M,
      (∑ r ∈ Finset.range (m + 1 + 1),
        intSign (k + r) * genBinom (k + r) r *
          intSign (k + ((m + 1 : ℕ) : ℤ)) * genBinom (k + ((m + 1 : ℕ) : ℤ)) (m + 1 - r)) •
        iterDeriv D (m + 1) (P.coeff (k + ((m + 1 : ℕ) : ℤ)))) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    let j := m + 1
    have hrefl := Finset.sum_range_reflect (fun r =>
      intSign (k + r) * genBinom (k + r) r *
        intSign (k + (j : ℤ)) * genBinom (k + (j : ℤ)) (j - r)) (j + 1)
    have hinner : (∑ r ∈ Finset.range (j + 1),
        intSign (k + r) * genBinom (k + r) r *
          intSign (k + (j : ℤ)) * genBinom (k + (j : ℤ)) (j - r)) =
        ∑ u ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ u * genBinom (k + (j : ℤ)) u *
            genBinom (k + (j : ℤ) - u) (j - u) := by
      rw [← hrefl]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_le : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hsub1 : j + 1 - 1 - u = j - u := by omega
      have hsub2 : j - (j - u) = u := by omega
      have hidx : k + ((j - u : ℕ) : ℤ) = k + (j : ℤ) - (u : ℤ) := by omega
      rw [hsub1, hsub2, hidx]
      have hsign : intSign (k + (j : ℤ) - (u : ℤ)) * intSign (k + (j : ℤ)) = (-1 : ℚ) ^ u := by
        rw [intSign_sub, ← intSign_ofNat]
        have hsq : intSign (k + (j : ℤ)) * intSign (k + (j : ℤ)) = 1 := intSign_mul_self _
        linear_combination intSign (u : ℤ) * hsq
      linear_combination (genBinom (k + (j : ℤ) - (u : ℤ)) (j - u) *
        genBinom (k + (j : ℤ)) u) * hsign
    rw [hinner, sum_neg_one_pow_mul_genBinom (k + (j : ℤ)) (Nat.succ_pos m), zero_smul]
  have hzeroTerm : (∑ r ∈ Finset.range (0 + 1),
      intSign (k + (r : ℤ)) * genBinom (k + (r : ℤ)) r *
        intSign (k + (0 : ℕ)) * genBinom (k + (0 : ℕ)) (0 - r)) •
      iterDeriv D 0 (P.coeff (k + (0 : ℕ))) = P.coeff k := by
    simp [intSign_mul_self]
  exact (congrArg₂ (· + ·) hvanish hzeroTerm).trans (zero_add _)

/-- The formal adjoint commutes with the differential projection: `(P_+)^* = (P^*)_+`. -/
theorem formalAdjoint_posPart (P : D.PseudoDiffOperator) :
    formalAdjoint (posPart P) = posPart (formalAdjoint P) := by
  ext k
  obtain ⟨NP, hP⟩ := P.bddAbove
  have hpP : ∀ i, NP < i → (posPart P).coeff i = 0 := fun i hi => by simp [hP i hi]
  rw [coeff_posPart, coeff_formalAdjoint_eq_intSign hpP k, coeff_formalAdjoint_eq_intSign hP k]
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hkj : 0 ≤ k + (j : ℤ) := by omega
    simp [coeff_posPart, hkj]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hkj : 0 ≤ k + (j : ℤ)
    · have hj_lt : (k + (j : ℤ)).toNat < j := by omega
      rw [genBinom_eq_zero_of_nat_lt hkj hj_lt, mul_zero, zero_smul]
    · simp [coeff_posPart, hkj]

/-- The formal adjoint commutes with the negative projection: `(P_-)^* = (P^*)_-`. -/
theorem formalAdjoint_negPart (P : D.PseudoDiffOperator) :
    formalAdjoint (negPart P) = negPart (formalAdjoint P) := by
  have h1 : posPart (formalAdjoint P) + negPart (formalAdjoint P) =
      posPart (formalAdjoint P) + formalAdjoint (negPart P) := by
    rw [posPart_add_negPart, ← formalAdjoint_posPart, ← formalAdjoint_add, posPart_add_negPart]
  exact (add_left_cancel h1).symm

end FormalAdjoint

section RankOneCommutator

private theorem negPart_mul_ofCoeff_eq_zero {P : D.PseudoDiffOperator}
    (hP : negPart P = 0) (f : A) :
    negPart (P * ofCoeff D f) = 0 := by
  rw [negPart_eq_zero_iff] at hP ⊢
  obtain ⟨dP, hP'⟩ := exists_nat_upperBound P
  have hof : ofCoeff D f = single D f 0 := by ext i; simp
  intro k hk
  rw [hof, coeff_mul_eq (N₁ := (dP : ℤ)) (N₂ := 0) hP' (fun l hl => by simp [ne_of_gt hl])]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i < 0
  · rw [hP i hi, zero_mul, smul_zero]
  · by_cases h0 : k + (j : ℤ) - i = 0
    · have hij : i.toNat < j := by omega
      rw [genBinom_eq_zero_of_nat_lt (by omega) hij, zero_smul]
    · simp [h0]

private theorem coeff_mul_ofCoeff_zero {P : D.PseudoDiffOperator}
    (_hP : negPart P = 0) (f : A) :
    (P * ofCoeff D f).coeff 0 = evalDiff P f := by
  obtain ⟨dP, hP'⟩ := exists_nat_upperBound P
  have hof : ofCoeff D f = single D f 0 := by ext i; simp
  rw [hof, coeff_mul_eq (N₁ := (dP : ℤ)) (N₂ := 0) hP' (fun l hl => by simp [ne_of_gt hl]),
    evalDiff_eq_of_bound hP']
  have htoNat : ((dP : ℤ) + 0 - 0 + 1).toNat = dP + 1 := by omega
  have htoNat2 : ((dP : ℤ).toNat + 1) = dP + 1 := by omega
  rw [htoNat, htoNat2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ dP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmem : (j : ℤ) ∈ Finset.Icc ((0 : ℤ) - 0) (dP : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (j : ℤ)]
  · have hgb : genBinom (j : ℤ) j = 1 := by simpa using genBinom_natCast j j
    have h0 : 0 + (j : ℤ) - (j : ℤ) = 0 := by ring
    rw [h0, coeff_single, ite_eq_left_iff.mpr (fun hc => absurd rfl hc), hgb, one_smul]
  · intro i _ hne
    rw [coeff_single]
    split_ifs with h
    · omega
    · simp
  · intro hnot; exact absurd hmem hnot

private theorem negPart_mul_delInv {R : D.PseudoDiffOperator} (hR : negPart R = 0) :
    negPart (R * delInv D) = ofCoeff D (R.coeff 0) * delInv D := by
  rw [negPart_eq_zero_iff] at hR
  obtain ⟨NR0, hR0⟩ := R.bddAbove
  let NR := max NR0 0
  have hR' : ∀ i, NR < i → R.coeff i = 0 := fun i hi => hR0 i (lt_of_le_of_lt (le_max_left _ _) hi)
  have hof : ofCoeff D (R.coeff 0) = single D (R.coeff 0) 0 := by ext i; simp
  have hdelInv : delInv D = single D 1 (-1) := by ext i; simp
  ext k
  have hrhs : (ofCoeff D (R.coeff 0) * delInv D).coeff k =
      if k = -1 then R.coeff 0 else 0 := by
    rw [hof, hdelInv, coeff_single_mul_single]
    by_cases hk : k = -1
    · subst hk; simp
    · by_cases hle : k ≤ 0 + -1
      · have hgb : genBinom 0 (0 + -1 - k).toNat = 0 :=
          genBinom_eq_zero_of_nat_lt le_rfl (by omega)
        rw [ite_eq_left_iff.mpr (fun hc => absurd hle hc),
          ite_eq_right_iff.mpr (fun h => absurd h hk), hgb, zero_smul]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hle),
          ite_eq_right_iff.mpr (fun h => absurd h hk)]
  rw [coeff_negPart, hrhs]
  by_cases hk_neg : k < 0
  · simp only [hk_neg, ↓reduceIte]
    rw [hdelInv, coeff_mul_eq (N₁ := NR) (N₂ := -1) hR' (fun l hl => by simp [ne_of_gt hl])]
    by_cases hk1 : k = -1
    · subst hk1
      simp only [↓reduceIte]
      have h0_r : 0 ∈ Finset.range (NR + -1 - -1 + 1).toNat := Finset.mem_range.mpr (by omega)
      have h0_i : (0 : ℤ) ∈ Finset.Icc (-1 - -1) NR := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0
          rw [coeff_single]
          split_ifs with h
          · omega
          · simp
        · intro hnot; exact absurd h0_i hnot
      · intro j _ hj0
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hneg1 : -1 + (j : ℤ) - i = -1
        · by_cases hi0 : i < 0
          · rw [hR i hi0, zero_mul, smul_zero]
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            have hiter : iterDeriv D j (1 : A) = 0 := by
              rw [hm, iterDeriv_succ]
              clear hm hj0
              induction m with
              | zero => simp
              | succ m ihm => rw [iterDeriv_succ, ihm, map_zero]
            simp [hneg1, hiter]
        · simp [hneg1]
      · intro hnot; exact absurd h0_r hnot
    · simp only [hk1, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hi0 : i < 0
      · rw [hR i hi0, zero_mul, smul_zero]
      · by_cases hneg1 : k + (j : ℤ) - i = -1
        · have hij : i.toNat < j := by omega
          rw [genBinom_eq_zero_of_nat_lt (by omega) hij, zero_smul]
        · simp [hneg1]
  · have hne1 : k ≠ -1 := by omega
    simp [hk_neg, hne1]

private theorem negPart_rankOne_purely_neg (a b : A) :
    negPart (ofCoeff D a * delInv D * ofCoeff D b) = ofCoeff D a * delInv D * ofCoeff D b := by
  have hpos : posPart (ofCoeff D a * delInv D * ofCoeff D b) = 0 := by
    rw [posPart_eq_zero_iff]
    intro k hk
    have hofa : ofCoeff D a = single D a 0 := by ext i; simp
    have hofb : ofCoeff D b = single D b 0 := by ext i; simp
    have hdelInv : delInv D = single D 1 (-1) := by ext i; simp
    have h1 : ofCoeff D a * delInv D * ofCoeff D b =
        single D a 0 * (single D 1 (-1) * single D b 0) := by
      rw [mul_assoc, hofa, hofb, hdelInv]
    rw [h1]
    exact coeff_mul_eq_zero_of_gt (N₁ := 0) (N₂ := -1)
      (fun i hi => by simp [ne_of_gt hi])
      (fun l hl => coeff_mul_eq_zero_of_gt (N₁ := -1) (N₂ := 0)
        (fun i hi => by simp [ne_of_gt hi]) (fun r hr => by simp [ne_of_gt hr]) (by omega))
      (by omega)
  have h := posPart_add_negPart (ofCoeff D a * delInv D * ofCoeff D b)
  rwa [hpos, zero_add] at h

private theorem negPart_diff_mul_rankOne {K : D.PseudoDiffOperator}
    (hK : negPart K = 0) (f g : A) :
    negPart (K * (ofCoeff D f * delInv D * ofCoeff D g)) =
      ofCoeff D (evalDiff K f) * delInv D * ofCoeff D g := by
  let R := K * ofCoeff D f
  have hR : negPart R = 0 := negPart_mul_ofCoeff_eq_zero hK f
  have hR0 : R.coeff 0 = evalDiff K f := coeff_mul_ofCoeff_zero hK f
  have hsplit : K * (ofCoeff D f * delInv D * ofCoeff D g) =
      posPart (R * delInv D) * ofCoeff D g + negPart (R * delInv D) * ofCoeff D g := by
    have hassoc : K * (ofCoeff D f * delInv D * ofCoeff D g) = (R * delInv D) * ofCoeff D g := by
      simp only [R, mul_assoc]
    rw [hassoc, ← add_mul, posPart_add_negPart]
  rw [hsplit, negPart_add, negPart_mul_ofCoeff_eq_zero (negPart_posPart _) g, zero_add,
    negPart_mul_delInv hR, hR0, negPart_rankOne_purely_neg]

/-- Rank-one commutator identity `[K, f ∂⁻¹ g]_- = K_+(f) ∂⁻¹ g - f ∂⁻¹ K_+^*(g)`
for `K_- = 0`. -/
theorem comm_diff_rankOne_negPart {K : D.PseudoDiffOperator} (hK : negPart K = 0) (f g : A) :
    negPart (K * (ofCoeff D f * delInv D * ofCoeff D g) -
      (ofCoeff D f * delInv D * ofCoeff D g) * K) =
    ofCoeff D (evalDiff K f) * delInv D * ofCoeff D g -
      ofCoeff D f * delInv D * ofCoeff D (evalDiff (formalAdjoint K) g) := by
  let X := ofCoeff D f * delInv D * ofCoeff D g
  have hfK : negPart (formalAdjoint K) = 0 := by
    rw [← formalAdjoint_negPart, hK, formalAdjoint_zero]
  have hfX : formalAdjoint X = -(ofCoeff D g * delInv D * ofCoeff D f) := by
    dsimp [X]
    rw [formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_ofCoeff, formalAdjoint_delInv,
      formalAdjoint_ofCoeff, neg_mul, mul_neg, mul_assoc]
  have hright_adj : formalAdjoint (negPart (X * K)) =
      -(ofCoeff D (evalDiff (formalAdjoint K) g) * delInv D * ofCoeff D f) := by
    rw [formalAdjoint_negPart, formalAdjoint_mul, hfX, mul_neg, negPart_neg,
      negPart_diff_mul_rankOne hfK g f]
  have hright : negPart (X * K) =
      ofCoeff D f * delInv D * ofCoeff D (evalDiff (formalAdjoint K) g) := by
    have h := congrArg formalAdjoint hright_adj
    rw [formalAdjoint_formalAdjoint, formalAdjoint_neg, formalAdjoint_mul, formalAdjoint_mul,
      formalAdjoint_ofCoeff, formalAdjoint_delInv, formalAdjoint_ofCoeff,
      neg_mul, mul_neg, neg_neg, ← mul_assoc] at h
    exact h
  rw [negPart_sub, negPart_diff_mul_rankOne hK f g, hright]

/-- Composition of rank-one negative-order operators
`(f ∂⁻¹ g)(h ∂⁻¹ w) = (f U) ∂⁻¹ w - f ∂⁻¹ (U w)` for `D(U) = g h`. -/
theorem rankOne_mul_rankOne {f g h w U : A} (hU : D U = g * h) :
    (ofCoeff D f * delInv D * ofCoeff D g) * (ofCoeff D h * delInv D * ofCoeff D w) =
    ofCoeff D (f * U) * delInv D * ofCoeff D w -
      ofCoeff D f * delInv D * ofCoeff D (U * w) := by
  calc
    (ofCoeff D f * delInv D * ofCoeff D g) * (ofCoeff D h * delInv D * ofCoeff D w)
      = ofCoeff D f * (delInv D * (ofCoeff D g * ofCoeff D h) * delInv D) * ofCoeff D w := by
          simp only [mul_assoc]
    _ = ofCoeff D f * (delInv D * ofCoeff D (g * h) * delInv D) * ofCoeff D w := by
          rw [← ofCoeff_mul]
    _ = ofCoeff D f * (ofCoeff D U * delInv D - delInv D * ofCoeff D U) * ofCoeff D w := by
          rw [delInv_mul_ofCoeff_mul_delInv hU]
    _ = (ofCoeff D f * ofCoeff D U) * delInv D * ofCoeff D w -
          ofCoeff D f * delInv D * (ofCoeff D U * ofCoeff D w) := by
          rw [mul_sub, sub_mul]
          simp only [mul_assoc]
    _ = ofCoeff D (f * U) * delInv D * ofCoeff D w -
          ofCoeff D f * delInv D * ofCoeff D (U * w) := by
          rw [← ofCoeff_mul, ← ofCoeff_mul]

end RankOneCommutator

end Derivation.PseudoDiffOperator
