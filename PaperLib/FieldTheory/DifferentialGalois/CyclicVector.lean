module

public import PaperLib.FieldTheory.DifferentialGalois.System
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.FieldTheory.RatFunc.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Matrix

/-!
# The Cyclic Vector Theorem for Linear Differential Systems

This file establishes the cyclic vector theorem (in Deligne's polynomial-perturbation form) for
first-order linear differential systems over differential fields of characteristic zero with
infinitely many constants and an element of derivative `1`, together with the resulting gauge
equivalence to a differential companion matrix `Derivation.diffCompanion`.

## Main definitions

* `Derivation.rowOp`: the twisted row-vector differential operator
  `v ↦ (j ↦ D (v j) + ∑ i, v i * A i j)` dual to the column-vector system `D Y = A Y`.
* `Derivation.cyclicMatrix`: the `N × N` matrix whose `i`-th row is `(D.rowOp B)^[i] v`.

## Main results

* `Derivation.iterate_dotProduct_of_isVecSolution` and
  `Derivation.iterate_map_dotProduct_of_isVecSolution`: iterated derivatives of linear forms
  `v ⬝ᵥ Y` along solutions of `D Y = A Y`.
* `Derivation.exists_minimal_rowOp_relation`: every row vector satisfies a minimal linear
  differential relation of order at most `N`.
* `Derivation.exists_cyclicVector`: Deligne's cyclic vector theorem for `D` with `D t = 1` over a
  characteristic-zero differential field with infinite constant field.
* `Derivation.cyclicVector_of_mul_derivation` and `Derivation.exists_cyclicVector_euler`:
  preservation of cyclic vectors under nonzero rescaling `D' = u • D`, yielding cyclic vectors for
  Euler-type derivations `t • D`.
* `Derivation.isUnit_cyclicMatrix`, `Derivation.exists_gaugeEquiv_diffCompanion`, and
  `Derivation.isVecSolution_mulVec_of_gaugeEquiv`: gauge equivalence of any system admitting a
  cyclic vector to a companion system `Derivation.diffCompanion a`.

All results are proved under standard Lean axioms.
-/

open scoped Matrix Polynomial

namespace PaperLib.Derivation

open _root_.Derivation

public section

/-! ### Row-vector differential operator -/

section RowOp

variable {C R : Type*} [CommRing C] [CommRing R] [Algebra C R]

/-- The twisted differential operator on row vectors dual to a first-order linear differential
system `D Y = A *ᵥ Y`, sending `v` to `j ↦ D (v j) + ∑ i, v i * A i j`. -/
def rowOp (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) : Fin N → R :=
  fun j ↦ D (v j) + ∑ i : Fin N, v i * A i j

/-- Definitional unfolding of `Derivation.rowOp`. -/
theorem rowOp_def (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) :
    rowOp D A v = fun j ↦ D (v j) + ∑ i : Fin N, v i * A i j := by
  rfl

/-- Coordinatewise evaluation of `Derivation.rowOp`. -/
@[simp]
theorem rowOp_apply (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) (j : Fin N) :
    rowOp D A v j = D (v j) + ∑ i : Fin N, v i * A i j := by
  rfl

/-- `Derivation.rowOp` sends the zero row vector to zero. -/
@[simp]
theorem rowOp_zero (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    rowOp D A 0 = 0 := by
  ext j
  simp [rowOp_apply]

/-- Additivity of `Derivation.rowOp`. -/
theorem rowOp_add (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (v w : Fin N → R) :
    rowOp D A (v + w) = rowOp D A v + rowOp D A w := by
  ext j
  simp only [rowOp_apply, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Negation compatibility of `Derivation.rowOp`. -/
theorem rowOp_neg (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) :
    rowOp D A (-v) = -rowOp D A v := by
  ext j
  simp only [rowOp_apply, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Subtraction compatibility of `Derivation.rowOp`. -/
theorem rowOp_sub (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (v w : Fin N → R) :
    rowOp D A (v - w) = rowOp D A v - rowOp D A w := by
  rw [sub_eq_add_neg, rowOp_add, rowOp_neg, ← sub_eq_add_neg]

/-- Leibniz rule for scaling a row vector by an element of `R`. -/
theorem rowOp_smul (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (f : R) (v : Fin N → R) :
    rowOp D A (f • v) = D f • v + f • rowOp D A v := by
  ext j
  simp only [rowOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.leibniz]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- `C`-linearity of `Derivation.rowOp` with respect to constant scalars. -/
theorem rowOp_const_smul (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (c : C) (v : Fin N → R) :
    rowOp D A (c • v) = c • rowOp D A v := by
  have h1 : c • v = algebraMap C R c • v := by
    ext j
    simp [Algebra.smul_def]
  have h2 : c • rowOp D A v = algebraMap C R c • rowOp D A v := by
    ext j
    simp [Algebra.smul_def]
  rw [h1, h2, rowOp_smul, D.map_algebraMap, zero_smul, zero_add]

/-- Iterates of `Derivation.rowOp` preserve zero. -/
@[simp]
theorem rowOp_iterate_zero (D : Derivation C R R) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (k : ℕ) :
    (rowOp D A)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rowOp_zero]

/-- Iterates of `Derivation.rowOp` are additive. -/
theorem rowOp_iterate_add (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (k : ℕ) (v w : Fin N → R) :
    (rowOp D A)^[k] (v + w) = (rowOp D A)^[k] v + (rowOp D A)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rowOp_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Iterates of `Derivation.rowOp` are `C`-homogeneous. -/
theorem rowOp_iterate_const_smul (D : Derivation C R R) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (k : ℕ) (c : C) (v : Fin N → R) :
    (rowOp D A)^[k] (c • v) = c • (rowOp D A)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rowOp_const_smul, Function.iterate_succ_apply']

/-- Iterates of `Derivation.rowOp` distribute over finite sums. -/
theorem rowOp_iterate_sum {ι : Type*} (D : Derivation C R R) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (k : ℕ) (s : Finset ι) (v : ι → Fin N → R) :
    (rowOp D A)^[k] (∑ i ∈ s, v i) = ∑ i ∈ s, (rowOp D A)^[k] (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, rowOp_iterate_add, ih, Finset.sum_insert ha]

/-- General Leibniz formula for iterates of `Derivation.rowOp` on `f • v`. -/
theorem rowOp_iterate_smul (D : Derivation C R R) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (k : ℕ) (f : R) (v : Fin N → R) :
    (rowOp D A)^[k] (f • v) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) • ((D : R → R)^[j] f • (rowOp D A)^[k - j] v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsum :
        rowOp D A (∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) • ((D : R → R)^[j] f • (rowOp D A)^[k - j] v)) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) •
            ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v +
              (D : R → R)^[j] f • (rowOp D A)^[k - j + 1] v) := by
      have hlin := rowOp_iterate_sum D A 1 (Finset.range (k + 1))
        (fun j ↦ (k.choose j : R) • ((D : R → R)^[j] f • (rowOp D A)^[k - j] v))
      simp only [Function.iterate_one] at hlin
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast : (k.choose j : R) = algebraMap C R (k.choose j : C) := by simp
      have hsmul1 : (k.choose j : R) • ((D : R → R)^[j] f • (rowOp D A)^[k - j] v) =
          (k.choose j : C) • ((D : R → R)^[j] f • (rowOp D A)^[k - j] v) := by
        ext l; simp [Algebra.smul_def]
      rw [hsmul1, rowOp_const_smul, rowOp_smul]
      ext l
      simp [Algebra.smul_def, Function.iterate_succ_apply']
    rw [hsum]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) • ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v) =
        ∑ j ∈ Finset.range k,
          (k.choose j : R) • ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v) +
          (D : R → R)^[k + 1] f • v := by
      rw [Finset.sum_range_succ]
      simp
    have h2 :
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) • ((D : R → R)^[j] f • (rowOp D A)^[k - j + 1] v) =
        f • (rowOp D A)^[k + 1] v +
          ∑ j ∈ Finset.range k,
            (k.choose (j + 1) : R) •
              ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Function.iterate_zero,
        id_eq, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < k := Finset.mem_range.mp hj
      have hsub : k - (j + 1) + 1 = k - j := by omega
      rw [hsub]
    rw [h1, h2]
    have hrhs :
        ∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : R) • ((D : R → R)^[j] f • (rowOp D A)^[k + 1 - j] v) =
        f • (rowOp D A)^[k + 1] v +
          (∑ j ∈ Finset.range k,
            ((k + 1).choose (j + 1) : R) •
              ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v)) +
          (D : R → R)^[k + 1] f • v := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self, Function.iterate_zero,
        id_eq, Nat.choose_zero_right, Nat.sub_zero]
      have hsub : ∀ j ∈ Finset.range k, k + 1 - (j + 1) = k - j := fun j _ ↦ by omega
      rw [add_comm (∑ j ∈ Finset.range k, _)]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hsub j hj]
    rw [hrhs]
    have hcomb :
        (∑ j ∈ Finset.range k,
          (k.choose j : R) • ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v)) +
        (∑ j ∈ Finset.range k,
          (k.choose (j + 1) : R) • ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v)) =
        ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : R) •
            ((D : R → R)^[j + 1] f • (rowOp D A)^[k - j] v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
    rw [← hcomb]
    abel

/-- Intertwining of `Derivation.rowOp` along a differential `C`-algebra homomorphism. -/
theorem map_comp_rowOp {S : Type*} [CommRing S] [Algebra C S]
    (D : Derivation C R R) (D_S : Derivation C S S) (f : R →ₐ[C] S)
    (hf : ∀ r : R, f (D r) = D_S (f r)) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) :
    f ∘ rowOp D A v = rowOp D_S (A.map f) (f ∘ v) := by
  ext j
  simp only [Function.comp_apply, rowOp_apply, map_add, map_sum, map_mul, hf, Matrix.map_apply]

/-- Intertwining of iterates of `Derivation.rowOp` along a differential `C`-algebra homomorphism. -/
theorem map_comp_rowOp_iterate {S : Type*} [CommRing S] [Algebra C S]
    (D : Derivation C R R) (D_S : Derivation C S S) (f : R →ₐ[C] S)
    (hf : ∀ r : R, f (D r) = D_S (f r)) {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (k : ℕ) (v : Fin N → R) :
    f ∘ (rowOp D A)^[k] v = (rowOp D_S (A.map f))^[k] (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      map_comp_rowOp D D_S f hf A, ih]

/-- Differentiating the dot product `v ⬝ᵥ Y` along a solution `Y` of `D Y = A Y` applies
`rowOp D A` to the row vector `v`. -/
theorem apply_dotProduct_of_isVecSolution (D : Derivation C R R) {N : ℕ}
    {A : Matrix (Fin N) (Fin N) R} {Y : Fin N → R} (hY : D.IsVecSolution A Y)
    (v : Fin N → R) :
    D (v ⬝ᵥ Y) = rowOp D A v ⬝ᵥ Y := by
  rw [dotProduct, dotProduct, map_sum]
  have hterm :
      ∑ i : Fin N, D (v i * Y i) =
        ∑ i : Fin N, D (v i) * Y i + ∑ i : Fin N, ∑ j : Fin N, v i * A i j * Y j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, (D.isVecSolution_iff_forall A Y).mp hY i,
      Finset.mul_sum]
    simp_rw [mul_assoc]
    ring
  rw [hterm, Finset.sum_comm]
  simp_rw [rowOp_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]

/-- Iterated differentiation of `v ⬝ᵥ Y` along a solution `Y` of `D Y = A Y`. -/
theorem iterate_dotProduct_of_isVecSolution (D : Derivation C R R) {N : ℕ}
    {A : Matrix (Fin N) (Fin N) R} {Y : Fin N → R} (hY : D.IsVecSolution A Y)
    (k : ℕ) (v : Fin N → R) :
    (D : R → R)^[k] (v ⬝ᵥ Y) = (rowOp D A)^[k] v ⬝ᵥ Y := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, apply_dotProduct_of_isVecSolution D hY v,
      ih (rowOp D A v), Function.iterate_succ_apply]

/-- Iterated differentiation of `(f ∘ v) ⬝ᵥ Y` for a solution `Y` in a differential algebra
extension `f : R →ₐ[C] S`. -/
theorem iterate_map_dotProduct_of_isVecSolution {S : Type*} [CommRing S] [Algebra C S]
    (D : Derivation C R R) (D_S : Derivation C S S) (f : R →ₐ[C] S)
    (hf : ∀ r : R, f (D r) = D_S (f r)) {N : ℕ}
    {A : Matrix (Fin N) (Fin N) R} {Y : Fin N → S} (hY : D_S.IsVecSolution (A.map f) Y)
    (k : ℕ) (v : Fin N → R) :
    (D_S : S → S)^[k] ((f ∘ v) ⬝ᵥ Y) = (f ∘ (rowOp D A)^[k] v) ⬝ᵥ Y := by
  rw [iterate_dotProduct_of_isVecSolution D_S hY k (f ∘ v),
    map_comp_rowOp_iterate D D_S f hf A k v]

end RowOp

/-! ### Minimal differential relations for row vectors -/

section MinimalRelation

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

private theorem linearIndependent_fin_succ_of_notMem_span {N r : ℕ}
    {w : Fin (r + 1) → Fin N → K}
    (hli : LinearIndependent K (fun i : Fin r ↦ w i.castSucc))
    (hnot : w (Fin.last r) ∉ Submodule.span K (Set.range (fun i : Fin r ↦ w i.castSucc))) :
    LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  have hlast : c (Fin.last r) = 0 := by
    by_contra hne
    have hmem : w (Fin.last r) ∈
        Submodule.span K (Set.range (fun i : Fin r ↦ w i.castSucc)) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i ↦ -(c (Fin.last r))⁻¹ * c i.castSucc, ?_⟩
      have h1 : c (Fin.last r) • w (Fin.last r) = -∑ i : Fin r, c i.castSucc • w i.castSucc :=
        eq_neg_of_add_eq_zero_right hc
      calc
        ∑ i : Fin r, (-(c (Fin.last r))⁻¹ * c i.castSucc) • w i.castSucc
            = -(c (Fin.last r))⁻¹ • ∑ i : Fin r, c i.castSucc • w i.castSucc := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul]
        _ = (c (Fin.last r))⁻¹ • (c (Fin.last r) • w (Fin.last r)) := by
              rw [h1, smul_neg, neg_smul]
        _ = w (Fin.last r) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact hnot hmem
  rw [hlast, zero_smul, add_zero] at hc
  intro i
  refine Fin.lastCases hlast (fun j ↦ hli (fun j ↦ c j.castSucc) hc j) i

private theorem not_linearIndependent_fin_succ_of_eq {N : ℕ}
    (w : Fin (N + 1) → Fin N → K) : ¬ LinearIndependent K w := by
  intro hli
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

/-- Every row vector `v : Fin N → K` satisfies a minimal `K`-linear differential relation of order
`r ≤ N` under `rowOp D A`. -/
theorem exists_minimal_rowOp_relation (D : Derivation C K K) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) (v : Fin N → K) :
    ∃ (r : ℕ) (a : Fin r → K), r ≤ N ∧
      LinearIndependent K (fun i : Fin r ↦ (rowOp D A)^[i.val] v) ∧
      (rowOp D A)^[r] v = ∑ i : Fin r, a i • (rowOp D A)^[i.val] v := by
  classical
  let P : ℕ → Prop := fun k ↦ LinearIndependent K (fun i : Fin k ↦ (rowOp D A)^[i.val] v)
  have hP0 : P 0 := linearIndependent_empty_type
  let r : ℕ := Nat.findGreatest P N
  have hr_le : r ≤ N := Nat.findGreatest_le N
  have hr_li : P r := Nat.findGreatest_spec (Nat.zero_le N) hP0
  have hnot_succ : ¬ P (r + 1) := by
    by_cases hlt : r < N
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hlt
    · have hEq : r = N := le_antisymm hr_le (not_lt.mp hlt)
      rw [hEq]
      exact not_linearIndependent_fin_succ_of_eq _
  have hmem : (rowOp D A)^[r] v ∈
      Submodule.span K (Set.range (fun i : Fin r ↦ (rowOp D A)^[i.val] v)) := by
    by_contra hnot
    exact hnot_succ (linearIndependent_fin_succ_of_notMem_span hr_li hnot)
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact ⟨r, a, hr_le, hr_li, ha.symm⟩

/-- In any minimal differential relation for `v`, the order vanishes if and only if `v = 0`. -/
theorem minimal_rowOp_order_eq_zero_iff (D : Derivation C K K) {N r : ℕ}
    (A : Matrix (Fin N) (Fin N) K) (v : Fin N → K) (a : Fin r → K)
    (hli : LinearIndependent K (fun i : Fin r ↦ (rowOp D A)^[i.val] v))
    (hrel : (rowOp D A)^[r] v = ∑ i : Fin r, a i • (rowOp D A)^[i.val] v) :
    r = 0 ↔ v = 0 := by
  constructor
  · rintro rfl
    simpa using hrel
  · rintro rfl
    by_contra hr
    have hne := hli.ne_zero ⟨0, Nat.pos_of_ne_zero hr⟩
    simp at hne

end MinimalRelation

/-! ### Deligne's proof of the Cyclic Vector Theorem -/

section CyclicVector

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

private theorem coeff_polyCoeffDerivFun (D : Derivation C K K) (p : K[X]) (n : ℕ) :
    (p.sum fun k r ↦ Polynomial.monomial k (D r)).coeff n = D (p.coeff n) := by
  rw [Polynomial.sum_def]
  have hsum : (∑ k ∈ p.support, Polynomial.monomial k (D (p.coeff k))).coeff n =
      ∑ k ∈ p.support, (Polynomial.monomial k (D (p.coeff k))).coeff n :=
    map_sum (Polynomial.lcoeff K n) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, D.map_zero]

/-- Coefficientwise lift of a derivation `D : Derivation C K K` to `K[X]` annihilating `X`. -/
private noncomputable def polyCoeffDeriv (D : Derivation C K K) : Derivation C K[X] K[X] where
  toFun p := p.sum fun n r ↦ Polynomial.monomial n (D r)
  map_add' p q := by
    ext n
    simp only [coeff_polyCoeffDerivFun, Polynomial.coeff_add, D.map_add]
  map_smul' c p := by
    ext n
    simp only [coeff_polyCoeffDerivFun, AddMonoidAlgebra.coeff_smul_apply, D.map_smul,
      RingHom.id_apply]
  map_one_eq_zero' := by
    ext n
    change ((1 : K[X]).sum fun k r ↦ Polynomial.monomial k (D r)).coeff n = (0 : K[X]).coeff n
    rw [coeff_polyCoeffDerivFun, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp
  leibniz' p q := by
    ext n
    change ((p * q).sum fun k r ↦ Polynomial.monomial k (D r)).coeff n =
      (p * (q.sum fun k r ↦ Polynomial.monomial k (D r)) +
        q * (p.sum fun k r ↦ Polynomial.monomial k (D r))).coeff n
    rw [mul_comm q]
    simp only [coeff_polyCoeffDerivFun, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    ring

private theorem polyCoeffDeriv_coeff (D : Derivation C K K) (p : K[X]) (n : ℕ) :
    (polyCoeffDeriv D p).coeff n = D (p.coeff n) :=
  coeff_polyCoeffDerivFun D p n

private theorem polyCoeffDeriv_C (D : Derivation C K K) (r : K) :
    polyCoeffDeriv D (Polynomial.C r) = Polynomial.C (D r) := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem polyCoeffDeriv_X (D : Derivation C K K) :
    polyCoeffDeriv D Polynomial.X = 0 := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

private theorem eval_algebraMap_polyCoeffDeriv (D : Derivation C K K) (c : C) (p : K[X]) :
    Polynomial.eval (algebraMap C K c) (polyCoeffDeriv D p) =
      D (Polynomial.eval (algebraMap C K c) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.eval_monomial]
    have hmon : polyCoeffDeriv D (Polynomial.monomial n a) = Polynomial.monomial n (D a) := by
      ext k
      rw [polyCoeffDeriv_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases h : n = k <;> simp [h]
    rw [hmon, Polynomial.eval_monomial, D.leibniz, smul_eq_mul, smul_eq_mul]
    have hpow : D ((algebraMap C K c) ^ n) = 0 := by
      rw [← map_pow, D.map_algebraMap]
    rw [hpow, mul_zero, zero_add, mul_comm]

private theorem iterate_polyCoeffDeriv_sub_X_pow (D : Derivation C K K) {t : K}
    (ht : D t = 1) (m : ℕ) :
    ∀ j ≤ m, (polyCoeffDeriv D : K[X] → K[X])^[j] ((Polynomial.C t - Polynomial.X) ^ m) =
      (m.descFactorial j : K[X]) * (Polynomial.C t - Polynomial.X) ^ (m - j) := by
  have hq : polyCoeffDeriv D (Polynomial.C t - Polynomial.X) = 1 := by
    rw [map_sub, polyCoeffDeriv_C, polyCoeffDeriv_X, ht, sub_zero, map_one]
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
    have hnat : polyCoeffDeriv D (m.descFactorial j : K[X]) = 0 := by
      have : (m.descFactorial j : K[X]) = algebraMap C K[X] (m.descFactorial j : C) := by simp
      rw [this, Derivation.map_algebraMap]
    have hpow :
        polyCoeffDeriv D ((Polynomial.C t - Polynomial.X) ^ (m - j)) =
          ((m - j : ℕ) : K[X]) * (Polynomial.C t - Polynomial.X) ^ (m - j - 1) := by
      rw [Derivation.leibniz_pow, hq, smul_eq_mul, mul_one, nsmul_eq_mul]
    rw [Derivation.leibniz, hnat, smul_zero, add_zero, smul_eq_mul, hpow,
      Nat.descFactorial_succ, Nat.cast_mul]
    have hsub : m - (j + 1) = m - j - 1 := by omega
    rw [hsub]
    ring

private theorem exists_submatrix_det_ne_zero_of_linearIndependent {r N : ℕ}
    (M : Matrix (Fin r) (Fin N) K) (hli : LinearIndependent K (fun i : Fin r ↦ M i)) :
    ∃ σ : Fin r → Fin N, (M.submatrix id σ).det ≠ 0 := by
  classical
  let col : Fin N → Fin r → K := fun j i ↦ M i j
  have hspan : Submodule.span K (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span K (Set.range col))
        (lt_top_iff_ne_top.mpr hne)
    let c : Fin r → K := fun i ↦ φ (Pi.single i 1)
    have hc_zero : ∑ i : Fin r, c i • M i = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcol_eq : col j = ∑ i : Fin r, M i j • Pi.single i (1 : K) := by
        ext i
        simp [col, Pi.single_apply]
      have hmem : col j ∈ Submodule.span K (Set.range col) :=
        Submodule.subset_span ⟨j, rfl⟩
      have h0 : φ (col j) = 0 := hφ_ker hmem
      rw [hcol_eq, map_sum] at h0
      simp_rw [LinearMap.map_smul, smul_eq_mul] at h0
      simpa [c, mul_comm] using h0
    have hc_all : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hli c hc_zero
    apply hφ_ne
    ext i
    exact hc_all i
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range col)
  rw [hspan] at hs_span
  have hfin : s.Finite := (Set.finite_range col).subset hs_sub
  let b := Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
  have hcard : Nat.card s = r := by
    have h1 := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  have : Fintype s := hfin.fintype
  have hcard' : Fintype.card s = r := by
    rw [← Nat.card_eq_fintype_card, hcard]
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard').symm
  have hmem_range : ∀ k : Fin r, (e k : Fin r → K) ∈ Set.range col := fun k ↦ hs_sub (e k).property
  let σ : Fin r → Fin N := fun k ↦ Classical.choose (hmem_range k)
  have hσ : ∀ k : Fin r, col (σ k) = (e k : Fin r → K) := fun k ↦
    Classical.choose_spec (hmem_range k)
  refine ⟨σ, ?_⟩
  have hcol_li : LinearIndependent K (M.submatrix id σ).col := by
    have heq : (M.submatrix id σ).col = fun k ↦ (e k : Fin r → K) := by
      ext k i
      exact _root_.congr_fun (hσ k) i
    rw [heq]
    exact hs_li.comp e e.injective
  have hdet : IsUnit (M.submatrix id σ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_col_iff_isUnit.mp hcol_li
  exact hdet.ne_zero

private theorem linearIndependent_rows_of_submatrix_det_ne_zero {r N : ℕ}
    (M : Matrix (Fin r) (Fin N) K) (σ : Fin r → Fin N)
    (hdet : (M.submatrix id σ).det ≠ 0) :
    LinearIndependent K (fun i : Fin r ↦ M i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : c ᵥ* M.submatrix id σ = 0 := by
    ext k
    have hjk := _root_.congr_fun hc (σ k)
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using hjk
  have hunit : IsUnit (M.submatrix id σ).det := isUnit_iff_ne_zero.mpr hdet
  have hinv := congrArg (fun v ↦ v ᵥ* (M.submatrix id σ)⁻¹) hmul
  simp only [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit,
    Matrix.vecMul_one] at hinv
  intro i
  exact _root_.congr_fun hinv i

/-- **Cyclic Vector Theorem (Deligne's proof).**
Over a differential field `(K, D)` of characteristic zero with infinite constant field `C` and an
element `t : K` satisfying `D t = 1`, every `N × N` matrix `A` admits a cyclic row vector `v` for
which `v, rowOp D A v, ..., (rowOp D A)^[N - 1] v` are `K`-linearly independent. -/
theorem exists_cyclicVector [CharZero K] [Infinite C]
    (D : Derivation C K K) (t : K) (ht : D t = 1) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) :
    ∃ v : Fin N → K, LinearIndependent K (fun i : Fin N ↦ (rowOp D A)^[i.val] v) := by
  classical
  let Q : ℕ → Prop := fun m ↦
    ∃ v : Fin N → K, LinearIndependent K (fun i : Fin m ↦ (rowOp D A)^[i.val] v)
  have hQ0 : Q 0 := ⟨0, linearIndependent_empty_type⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.findGreatest Q N := ⟨_, rfl⟩
  have hm_le : m ≤ N := hm_def ▸ Nat.findGreatest_le N
  have hm_spec : Q m := hm_def ▸ Nat.findGreatest_spec (Nat.zero_le N) hQ0
  obtain ⟨v, hv⟩ := hm_spec
  by_cases hEq : m = N
  · subst hEq
    exact ⟨v, hv⟩
  exfalso
  have hm_lt : m < N := lt_of_le_of_ne hm_le hEq
  have hnot_succ : ¬ Q (m + 1) := by
    rw [hm_def]
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hm_def ▸ hm_lt)
  let S : Submodule K (Fin N → K) :=
    Submodule.span K (Set.range (fun i : Fin m ↦ (rowOp D A)^[i.val] v))
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank K S = m := by
      have h1 := finrank_span_eq_card hv
      simpa [S] using h1
    rw [htop, finrank_top, Module.finrank_fin_fun] at hfin
    omega
  obtain ⟨w, hw⟩ : ∃ w : Fin N → K, w ∉ S := by
    by_contra hall
    push Not at hall
    exact hS_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hvm_mem : (rowOp D A)^[m] v ∈ S := by
    by_contra hnot
    exact hnot_succ ⟨v, linearIndependent_fin_succ_of_notMem_span hv hnot⟩
  have hvm_w_notMem : (rowOp D A)^[m] v + w ∉ S := by
    intro hmem
    have : w = ((rowOp D A)^[m] v + w) - (rowOp D A)^[m] v := by abel
    rw [this] at hw
    exact hw (S.sub_mem hmem hvm_mem)
  let Dp : Derivation C K[X] K[X] := polyCoeffDeriv D
  let C_hom : K →ₐ[C] K[X] :=
    { Polynomial.C with
      commutes' := fun c ↦ rfl }
  have hC_inter : ∀ r : K, C_hom (D r) = Dp (C_hom r) := fun r ↦ (polyCoeffDeriv_C D r).symm
  let Ap : Matrix (Fin N) (Fin N) K[X] := A.map C_hom
  let vp : Fin N → K[X] := C_hom ∘ v
  let wp : Fin N → K[X] := C_hom ∘ w
  let facInv : C := ((m.factorial : C))⁻¹
  have hfac_ne_K : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let p : K[X] := facInv • ((Polynomial.C t - Polynomial.X) ^ m)
  let up : Fin N → K[X] := vp + p • wp
  have heval_p : ∀ j ≤ m,
      Polynomial.eval t ((Dp : K[X] → K[X])^[j] p) = if j = m then 1 else 0 := by
    intro j hj
    have hsmul : (Dp : K[X] → K[X])^[j] p =
        facInv • (Dp : K[X] → K[X])^[j] ((Polynomial.C t - Polynomial.X) ^ m) := by
      clear hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, _root_.Derivation.map_smul,
          Function.iterate_succ_apply']
    rw [hsmul, iterate_polyCoeffDeriv_sub_X_pow D ht m j hj]
    have hsmul_eq :
        facInv • ((m.descFactorial j : K[X]) * (Polynomial.C t - Polynomial.X) ^ (m - j)) =
          Polynomial.C (algebraMap C K facInv) *
            ((m.descFactorial j : K[X]) * (Polynomial.C t - Polynomial.X) ^ (m - j)) := by
      simp [Algebra.smul_def]
    rw [hsmul_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, sub_self]
    split_ifs with hjm
    · subst hjm
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, facInv, map_inv₀]
      rw [_root_.map_natCast]
      exact inv_mul_cancel₀ hfac_ne_K
    · have hpos : m - j ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero, mul_zero]
  let Mp : Matrix (Fin (m + 1)) (Fin N) K[X] :=
    Matrix.of fun k i ↦ ((rowOp Dp Ap)^[k.val] up) i
  have hMp_eval_t : ∀ k : Fin (m + 1),
      (fun i ↦ Polynomial.eval t (Mp k i)) =
        if k.val < m then (rowOp D A)^[k.val] v else (rowOp D A)^[m] v + w := by
    intro k
    have hk_le : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
    have hsplit : (rowOp Dp Ap)^[k.val] up =
        (rowOp Dp Ap)^[k.val] vp + (rowOp Dp Ap)^[k.val] (p • wp) :=
      rowOp_iterate_add Dp Ap k.val vp (p • wp)
    have hvp : (rowOp Dp Ap)^[k.val] vp = C_hom ∘ (rowOp D A)^[k.val] v :=
      (map_comp_rowOp_iterate D Dp C_hom hC_inter A k.val v).symm
    have hwp_leib := rowOp_iterate_smul Dp Ap k.val p wp
    ext i
    simp only [Mp, Matrix.of_apply]
    rw [hsplit, Pi.add_apply, hvp, Function.comp_apply, Polynomial.eval_add]
    have hC_eval : Polynomial.eval t (C_hom (((rowOp D A)^[k.val] v) i)) =
        ((rowOp D A)^[k.val] v) i := Polynomial.eval_C
    rw [hC_eval, hwp_leib]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have heval_sum :
        Polynomial.eval t
          (∑ j ∈ Finset.range (k.val + 1),
            (k.val.choose j : K[X]) *
              ((Dp : K[X] → K[X])^[j] p * ((rowOp Dp Ap)^[k.val - j] wp) i)) =
        ∑ j ∈ Finset.range (k.val + 1),
          (k.val.choose j : K) *
            (Polynomial.eval t ((Dp : K[X] → K[X])^[j] p) *
              Polynomial.eval t (((rowOp Dp Ap)^[k.val - j] wp) i)) := by
      change Polynomial.evalRingHom t _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.coe_evalRingHom]
    rw [heval_sum]
    split_ifs with hlt
    · have hzero :
          ∑ j ∈ Finset.range (k.val + 1),
            (k.val.choose j : K) *
              (Polynomial.eval t ((Dp : K[X] → K[X])^[j] p) *
                Polynomial.eval t (((rowOp Dp Ap)^[k.val - j] wp) i)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hlt
        rw [heval_p j (le_of_lt hj_lt), ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hj_lt),
          zero_mul, mul_zero]
      rw [hzero, add_zero]
    · have hk_eq : k.val = m := le_antisymm hk_le (not_lt.mp hlt)
      rw [hk_eq, Finset.sum_range_succ]
      have hzero :
          ∑ j ∈ Finset.range m,
            (m.choose j : K) *
              (Polynomial.eval t ((Dp : K[X] → K[X])^[j] p) *
                Polynomial.eval t (((rowOp Dp Ap)^[m - j] wp) i)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        rw [heval_p j (le_of_lt hj_lt), ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hj_lt),
          zero_mul, mul_zero]
      rw [hzero, zero_add, heval_p m le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Nat.choose_self, Nat.cast_one, one_mul, one_mul, Nat.sub_self, Function.iterate_zero,
        id_eq]
      change ((rowOp D A)^[m] v) i + Polynomial.eval t (Polynomial.C (w i)) =
        ((rowOp D A)^[m] v) i + w i
      rw [Polynomial.eval_C]
  let M₀ : Matrix (Fin (m + 1)) (Fin N) K := Mp.map (Polynomial.eval t)
  have hM₀_li : LinearIndependent K (fun k : Fin (m + 1) ↦ M₀ k) := by
    have hcast : (fun k : Fin m ↦ M₀ k.castSucc) = fun k : Fin m ↦ (rowOp D A)^[k.val] v := by
      ext k i
      have hk := _root_.congr_fun (hMp_eval_t k.castSucc) i
      simpa [M₀, k.isLt] using hk
    have hlast : M₀ (Fin.last m) = (rowOp D A)^[m] v + w := by
      ext i
      have hk := _root_.congr_fun (hMp_eval_t (Fin.last m)) i
      simpa [M₀] using hk
    refine linearIndependent_fin_succ_of_notMem_span ?_ ?_
    · rw [hcast]; exact hv
    · rw [hcast, hlast]; exact hvm_w_notMem
  obtain ⟨σ, hσ⟩ := exists_submatrix_det_ne_zero_of_linearIndependent M₀ hM₀_li
  let Δ : K[X] := (Mp.submatrix id σ).det
  have hΔ_eval_t : Δ.eval t ≠ 0 := by
    have heq : Δ.eval t = (M₀.submatrix id σ).det := by
      change Polynomial.evalRingHom t (Mp.submatrix id σ).det = (M₀.submatrix id σ).det
      rw [RingHom.map_det]
      rfl
    rw [heq]
    exact hσ
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hΔ_eval_t
    exact hΔ_eval_t rfl
  have hinf : (Set.range (algebraMap C K)).Infinite :=
    Set.infinite_range_of_injective (RingHom.injective (algebraMap C K))
  obtain ⟨x, ⟨c, rfl⟩, hx⟩ := hinf.exists_notMem_finite (Δ.roots.toFinset.finite_toSet)
  have hΔ_eval_c : Δ.eval (algebraMap C K c) ≠ 0 := by
    intro h0
    apply hx
    simp [Polynomial.mem_roots hΔ_ne, h0]
  let ev_c : K[X] →ₐ[C] K := (Polynomial.aeval (algebraMap C K c)).restrictScalars C
  have hev_c_apply : ∀ q : K[X], ev_c q = q.eval (algebraMap C K c) := fun q ↦ by
    change Polynomial.aeval (algebraMap C K c) q = q.eval (algebraMap C K c)
    rw [Polynomial.coe_aeval_eq_eval]
  have hev_inter : ∀ q : K[X], ev_c (Dp q) = D (ev_c q) := fun q ↦ by
    rw [hev_c_apply, hev_c_apply]
    exact eval_algebraMap_polyCoeffDeriv D c q
  have hAp_map : Ap.map ev_c = A := by
    ext i j
    simp only [Matrix.map_apply, Ap, hev_c_apply]
    exact Polynomial.eval_C
  let u_c : Fin N → K := ev_c ∘ up
  have hMc_eq : ∀ k : Fin (m + 1), (Mp.map ev_c) k = (rowOp D A)^[k.val] u_c := by
    intro k
    have h1 := map_comp_rowOp_iterate Dp D ev_c hev_inter Ap k.val up
    rw [hAp_map] at h1
    ext i
    exact _root_.congr_fun h1 i
  have hMc_det : ((Mp.map ev_c).submatrix id σ).det ≠ 0 := by
    have heq : ((Mp.map ev_c).submatrix id σ).det = Δ.eval (algebraMap C K c) := by
      rw [← hev_c_apply]
      change ((Mp.submatrix id σ).map (ev_c : K[X] →+* K)).det =
        (ev_c : K[X] →+* K) (Mp.submatrix id σ).det
      rw [RingHom.map_det]
      rfl
    rw [heq]
    exact hΔ_eval_c
  have huc_li : LinearIndependent K (fun k : Fin (m + 1) ↦ (rowOp D A)^[k.val] u_c) := by
    have := linearIndependent_rows_of_submatrix_det_ne_zero (Mp.map ev_c) σ hMc_det
    simpa only [hMc_eq] using this
  exact hnot_succ ⟨u_c, huc_li⟩

end CyclicVector

/-! ### Scaled and Euler-type derivations -/

section ScaledDerivation

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

private theorem rowOp_of_mul_derivation (D D' : Derivation C K K) (u : K) (hu : u ≠ 0)
    (hD' : ∀ f : K, D' f = u * D f) {N : ℕ} (B : Matrix (Fin N) (Fin N) K)
    (w : Fin N → K) :
    rowOp D' B w = u • rowOp D (u⁻¹ • B) w := by
  ext j
  simp only [rowOp_apply, Pi.smul_apply, smul_eq_mul, hD', Matrix.smul_apply, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_comm u (w i), mul_assoc (w i), ← mul_assoc u, mul_inv_cancel₀ hu, one_mul]

private theorem rowOp_iterate_sub_pow_smul_mem_span (D D' : Derivation C K K) (u : K)
    (hu : u ≠ 0) (hD' : ∀ f : K, D' f = u * D f) {N : ℕ} (B : Matrix (Fin N) (Fin N) K)
    (v : Fin N → K) (k : ℕ) :
    (rowOp D' B)^[k] v - u ^ k • (rowOp D (u⁻¹ • B))^[k] v ∈
      Submodule.span K (Set.range (fun j : Fin k ↦ (rowOp D (u⁻¹ • B))^[j.val] v)) := by
  let T := rowOp D (u⁻¹ • B)
  let T' := rowOp D' B
  change T'^[k] v - u ^ k • T^[k] v ∈
    Submodule.span K (Set.range (fun j : Fin k ↦ T^[j.val] v))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Submodule.mem_span_range_iff_exists_fun] at ih
    obtain ⟨c, hc⟩ := ih
    have hTk : T'^[k] v = u ^ k • T^[k] v + ∑ j : Fin k, c j • T^[j.val] v := by
      rw [hc]
      abel
    have hstep : T'^[k + 1] v =
        u ^ (k + 1) • T^[k + 1] v +
          ((u * D (u ^ k)) • T^[k] v +
            ∑ j : Fin k,
              ((u * D (c j)) • T^[j.val] v + (u * c j) • T^[j.val + 1] v)) := by
      rw [Function.iterate_succ_apply', hTk]
      dsimp only [T']
      rw [rowOp_add, rowOp_of_mul_derivation D D' u hu hD' B, rowOp_smul, smul_add, smul_smul,
        smul_smul]
      have hpow : u * u ^ k = u ^ (k + 1) := by rw [pow_succ']
      rw [hpow]
      have hsum :
          rowOp D' B (∑ j : Fin k, c j • T^[j.val] v) =
            ∑ j : Fin k, ((u * D (c j)) • T^[j.val] v + (u * c j) • T^[j.val + 1] v) := by
        have hlin := rowOp_iterate_sum D' B 1 Finset.univ (fun j : Fin k ↦ c j • T^[j.val] v)
        simp only [Function.iterate_one] at hlin
        rw [hlin]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rowOp_of_mul_derivation D D' u hu hD' B, rowOp_smul, smul_add, smul_smul, smul_smul]
        change (u * D (c j)) • T^[j.val] v + (u * c j) • T (T^[j.val] v) = _
        rw [← Function.iterate_succ_apply' T j.val v]
      rw [hsum]
      change (u * D (u ^ k)) • T^[k] v + u ^ (k + 1) • T (T^[k] v) + _ = _
      rw [← Function.iterate_succ_apply' T k v]
      abel
    have hdiff : T'^[k + 1] v - u ^ (k + 1) • T^[k + 1] v =
        (u * D (u ^ k)) • T^[k] v +
          ∑ j : Fin k, ((u * D (c j)) • T^[j.val] v + (u * c j) • T^[j.val + 1] v) := by
      rw [hstep]
      abel
    rw [hdiff]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last k, rfl⟩)
    · refine Submodule.sum_mem _ fun j _ ↦ Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castSucc, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)

/-- Rescaling a derivation by a nonzero factor `u : K` preserves cyclic vectors after adjusting
the system matrix from `u⁻¹ • B` to `B`. -/
theorem cyclicVector_of_mul_derivation (D D' : Derivation C K K) (u : K) (hu : u ≠ 0)
    (hD' : ∀ f : K, D' f = u * D f) {N : ℕ} (B : Matrix (Fin N) (Fin N) K)
    {v : Fin N → K}
    (hv : LinearIndependent K (fun i : Fin N ↦ (rowOp D (u⁻¹ • B))^[i.val] v)) :
    LinearIndependent K (fun i : Fin N ↦ (rowOp D' B)^[i.val] v) := by
  classical
  let T := rowOp D (u⁻¹ • B)
  let T' := rowOp D' B
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne
  push Not at hne
  let s : Finset (Fin N) := Finset.univ.filter (fun i ↦ a i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin N := s.max' hs
  have hk_mem : k ∈ s := Finset.max'_mem s hs
  have hak : a k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hgt_zero : ∀ i : Fin N, k < i → a i = 0 := by
    intro i hi
    by_contra hai
    have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
    exact not_lt_of_ge (Finset.le_max' s i hmem) hi
  let W : Submodule K (Fin N → K) :=
    Submodule.span K (Set.range (fun j : Fin k.val ↦ T^[j.val] v))
  have hT'_lt_mem : ∀ i : Fin N, i < k → T'^[i.val] v ∈ W := by
    intro i hi
    have hdiff := rowOp_iterate_sub_pow_smul_mem_span D D' u hu hD' B v i.val
    have hsub_le :
        Submodule.span K (Set.range (fun j : Fin i.val ↦ T^[j.val] v)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j.val, lt_trans j.isLt hi⟩, rfl⟩
    have hlead : u ^ i.val • T^[i.val] v ∈ W :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
    have hEq :
        T'^[i.val] v =
          (T'^[i.val] v - u ^ i.val • T^[i.val] v) + u ^ i.val • T^[i.val] v := by
      abel
    rw [hEq]
    exact W.add_mem (hsub_le hdiff) hlead
  have hsum_eq :
      ∑ i : Fin N, a i • T'^[i.val] v =
        a k • T'^[k.val] v + ∑ i ∈ Finset.univ.filter (· < k), a i • T'^[i.val] v := by
    have hdisj : Disjoint ({k} : Finset (Fin N)) (Finset.univ.filter (· < k)) := by
      simp
    rw [← Finset.sum_singleton (f := fun i ↦ a i • T'^[i.val] v) k, ← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_lt] at hi
    have hlt : k < i := lt_of_le_of_ne hi.2 (Ne.symm hi.1)
    rw [hgt_zero i hlt, zero_smul]
  rw [hsum_eq] at ha
  have hrest_mem : ∑ i ∈ Finset.univ.filter (· < k), a i • T'^[i.val] v ∈ W :=
    Submodule.sum_mem _ fun i hi ↦
      W.smul_mem _ (hT'_lt_mem i (Finset.mem_filter.mp hi).2)
  have hak_mem : a k • T'^[k.val] v ∈ W := by
    have h1 : a k • T'^[k.val] v = -(∑ i ∈ Finset.univ.filter (· < k), a i • T'^[i.val] v) :=
      eq_neg_of_add_eq_zero_left ha
    rw [h1]
    exact W.neg_mem hrest_mem
  have hTk'_mem : T'^[k.val] v ∈ W := by
    have h1 : T'^[k.val] v = (a k)⁻¹ • (a k • T'^[k.val] v) := by
      rw [smul_smul, inv_mul_cancel₀ hak, one_smul]
    rw [h1]
    exact W.smul_mem _ hak_mem
  have hdiff_k := rowOp_iterate_sub_pow_smul_mem_span D D' u hu hD' B v k.val
  have hlead_k : u ^ k.val • T^[k.val] v ∈ W := by
    have h1 : u ^ k.val • T^[k.val] v =
        T'^[k.val] v - (T'^[k.val] v - u ^ k.val • T^[k.val] v) := by abel
    rw [h1]
    exact W.sub_mem hTk'_mem hdiff_k
  have hTk_mem : T^[k.val] v ∈ W := by
    have huk : u ^ k.val ≠ 0 := pow_ne_zero k.val hu
    have h1 : T^[k.val] v = (u ^ k.val)⁻¹ • (u ^ k.val • T^[k.val] v) := by
      rw [smul_smul, inv_mul_cancel₀ huk, one_smul]
    rw [h1]
    exact W.smul_mem _ hlead_k
  rw [Submodule.mem_span_range_iff_exists_fun] at hTk_mem
  obtain ⟨b, hb⟩ := hTk_mem
  let d : Fin N → K := fun i ↦
    if h : i < k then b ⟨i.val, h⟩ else if i = k then -1 else 0
  have hd_sum : ∑ i : Fin N, d i • T^[i.val] v = 0 := by
    have hsplit :
        ∑ i : Fin N, d i • T^[i.val] v =
          (∑ j : Fin k.val, b j • T^[j.val] v) + (-1 : K) • T^[k.val] v := by
      have h1 :
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < k), d i • T^[i.val] v =
            ∑ j : Fin k.val, b j • T^[j.val] v := by
        refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (congrArg (Fin.val : Fin k.val → ℕ) heq)
        · intro j _
          exact ⟨⟨j.val, lt_trans j.isLt k.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
        · intro i hi
          have hilt : i < k := (Finset.mem_filter.mp hi).2
          simp [d, hilt]
      have hdisj : Disjoint ({k} : Finset (Fin N))
          (Finset.univ.filter (fun i : Fin N ↦ i < k)) := by
        simp [Finset.disjoint_singleton_left]
      have hsub :
          ∑ i : Fin N, d i • T^[i.val] v =
            ∑ i ∈ ({k} : Finset (Fin N)) ∪
              Finset.univ.filter (fun i : Fin N ↦ i < k), d i • T^[i.val] v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or] at hi
        simp [d, hi.1, hi.2]
      rw [hsub, Finset.sum_union hdisj, Finset.sum_singleton, h1, add_comm]
      simp [d]
    rw [hsplit, hb]
    simp
  have hdk : d k = 0 := Fintype.linearIndependent_iff.mp hv d hd_sum k
  simp [d] at hdk

/-- **Cyclic Vector Theorem for Euler-type derivations.**
If `D t = 1` with `t ≠ 0` and `D' f = t * D f`, then every `N × N` matrix `B` over `K` admits a
cyclic vector for `D'`. -/
theorem exists_cyclicVector_euler [CharZero K] [Infinite C]
    (D D' : Derivation C K K) (t : K) (ht : D t = 1) (ht0 : t ≠ 0)
    (hD' : ∀ f : K, D' f = t * D f) {N : ℕ} (B : Matrix (Fin N) (Fin N) K) :
    ∃ v : Fin N → K, LinearIndependent K (fun i : Fin N ↦ (rowOp D' B)^[i.val] v) := by
  obtain ⟨v, hv⟩ := exists_cyclicVector D t ht (t⁻¹ • B)
  exact ⟨v, cyclicVector_of_mul_derivation D D' t ht0 hD' B hv⟩

end ScaledDerivation

/-! ### Cyclic matrices and gauge equivalence to companion form -/

section CompanionGauge

variable {C R : Type*} [CommRing C] [CommRing R] [Algebra C R]

/-- The `N × N` matrix whose `i`-th row is `(D.rowOp B)^[i] v`. -/
def cyclicMatrix (D : Derivation C R R) {N : ℕ} (B : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ ((rowOp D B)^[i.val] v) j

/-- Definitional unfolding of `Derivation.cyclicMatrix`. -/
theorem cyclicMatrix_def (D : Derivation C R R) {N : ℕ} (B : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) :
    cyclicMatrix D B v = Matrix.of fun i j ↦ ((rowOp D B)^[i.val] v) j := by
  rfl

/-- Entrywise evaluation of `Derivation.cyclicMatrix`. -/
@[simp]
theorem cyclicMatrix_apply (D : Derivation C R R) {N : ℕ} (B : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) (i j : Fin N) :
    cyclicMatrix D B v i j = ((rowOp D B)^[i.val] v) j := by
  rfl

/-- The differential identity `P.map D + P * B = diffCompanion a * P` for `P = D.cyclicMatrix B v`
whenever `v` satisfies the order-`(n + 1)` linear relation with coefficients `a`. -/
theorem cyclicMatrix_map_add_mul_eq_diffCompanion (D : Derivation C R R) {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R)
    (a : Fin (n + 1) → R)
    (hrel : (rowOp D B)^[n + 1] v = ∑ k : Fin (n + 1), a k • (rowOp D B)^[k.val] v) :
    (cyclicMatrix D B v).map D + cyclicMatrix D B v * B =
      diffCompanion a * cyclicMatrix D B v := by
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, cyclicMatrix_apply]
  have hlhs :
      D (((rowOp D B)^[i.val] v) j) + ∑ k : Fin (n + 1), ((rowOp D B)^[i.val] v) k * B k j =
        ((rowOp D B)^[i.val + 1] v) j := by
    rw [Function.iterate_succ_apply', rowOp_apply]
  rw [hlhs]
  by_cases hi : i.val + 1 < n + 1
  · simp_rw [diffCompanion_apply_of_lt a _ hi, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ i.val + 1 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp_rw [diffCompanion_apply_of_not_lt a _ hi]
    have hieq : i.val + 1 = n + 1 := by omega
    rw [hieq, hrel]
    simp [Finset.sum_apply]

/-- Gauge equivalence of first-order vector solutions under `P.map D + P * B = C_mat * P`. -/
theorem isVecSolution_mulVec_of_gaugeEquiv (D : Derivation C R R) {N : ℕ}
    {P B C_mat : Matrix (Fin N) (Fin N) R} (hP : IsUnit P)
    (hEq : P.map D + P * B = C_mat * P) (Y : Fin N → R) :
    D.IsVecSolution B Y ↔ D.IsVecSolution C_mat (P *ᵥ Y) := by
  simp only [isVecSolution_iff, D.mapVec_mulVec]
  constructor
  · intro hY
    rw [hY, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hEq, Matrix.mulVec_mulVec]
  · intro hPY
    have h1 : P.map D *ᵥ Y + P *ᵥ D.mapVec Y = P.map D *ᵥ Y + P *ᵥ (B *ᵥ Y) := by
      rw [hPY, Matrix.mulVec_mulVec, ← hEq, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    have h2 : P *ᵥ D.mapVec Y = P *ᵥ (B *ᵥ Y) := add_left_cancel h1
    obtain ⟨u, rfl⟩ := hP
    have h3 := congrArg (fun z ↦ (↑u⁻¹ : Matrix (Fin N) (Fin N) R) *ᵥ z) h2
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.one_mulVec] at h3
    exact h3

/-- Gauge equivalence of vector solutions lifted along a differential `C`-algebra homomorphism
`f : R →ₐ[C] S`. -/
theorem isVecSolution_map_mulVec_of_gaugeEquiv {S : Type*} [CommRing S] [Algebra C S]
    (D : Derivation C R R) (D_S : Derivation C S S) (f : R →ₐ[C] S)
    (hf : ∀ r : R, f (D r) = D_S (f r)) {N : ℕ}
    {P B C_mat : Matrix (Fin N) (Fin N) R} (hP : IsUnit P)
    (hEq : P.map D + P * B = C_mat * P) (Y : Fin N → S) :
    D_S.IsVecSolution (B.map f) Y ↔ D_S.IsVecSolution (C_mat.map f) (P.map f *ᵥ Y) := by
  have hPf : IsUnit (P.map f) := hP.map (RingHom.mapMatrix (f : R →+* S))
  have hEqf : (P.map f).map D_S + P.map f * B.map f = C_mat.map f * P.map f := by
    have h1 : (P.map f).map D_S = (P.map D).map f := by
      ext i j
      simp [hf]
    rw [h1]
    have h2 := congrArg (RingHom.mapMatrix (f : R →+* S)) hEq
    simpa [map_add, map_mul, RingHom.mapMatrix_apply] using h2
  exact isVecSolution_mulVec_of_gaugeEquiv D_S hPf hEqf Y

end CompanionGauge

section CompanionGaugeField

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- If `v` is a cyclic vector for `(D, B)`, then `D.cyclicMatrix B v` is invertible. -/
theorem isUnit_cyclicMatrix (D : Derivation C K K) {N : ℕ}
    (B : Matrix (Fin N) (Fin N) K) {v : Fin N → K}
    (hv : LinearIndependent K (fun i : Fin N ↦ (rowOp D B)^[i.val] v)) :
    IsUnit (cyclicMatrix D B v) := by
  have hli : LinearIndependent K (cyclicMatrix D B v).row := by
    simpa [cyclicMatrix_def] using hv
  exact Matrix.linearIndependent_row_iff_isUnit.mp hli

/-- A cyclic vector `v` yields an invertible gauge transformation `P` putting `B` into companion
form `diffCompanion a`. -/
theorem exists_gaugeEquiv_diffCompanion (D : Derivation C K K) {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) {v : Fin (n + 1) → K}
    (hv : LinearIndependent K (fun i : Fin (n + 1) ↦ (rowOp D B)^[i.val] v)) :
    ∃ (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (a : Fin (n + 1) → K),
      IsUnit P ∧ P.map D + P * B = diffCompanion a * P := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) K := cyclicMatrix D B v
  have hP : IsUnit P := isUnit_cyclicMatrix D B hv
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let a : Fin (n + 1) → K := ((rowOp D B)^[n + 1] v) ᵥ* P⁻¹
  have hrel : (rowOp D B)^[n + 1] v = ∑ k : Fin (n + 1), a k • (rowOp D B)^[k.val] v := by
    ext j
    have hmul : a ᵥ* P = (rowOp D B)^[n + 1] v := by
      simp [a, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet]
    have hj := _root_.congr_fun hmul j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, P] using hj.symm
  exact ⟨P, a, hP, cyclicMatrix_map_add_mul_eq_diffCompanion D B v a hrel⟩

/-- Over a characteristic-zero differential field with infinite constant field and `D t = 1`,
every `(n + 1) × (n + 1)` matrix is gauge-equivalent to a companion matrix `diffCompanion a`. -/
theorem exists_gaugeEquiv_diffCompanion_of_apply_eq_one [CharZero K] [Infinite C]
    (D : Derivation C K K) (t : K) (ht : D t = 1) {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ∃ (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (a : Fin (n + 1) → K),
      IsUnit P ∧ P.map D + P * B = diffCompanion a * P := by
  obtain ⟨v, hv⟩ := exists_cyclicVector D t ht B
  exact exists_gaugeEquiv_diffCompanion D B hv

/-- For an Euler-type derivation `D' f = t * D f` with `D t = 1` and `t ≠ 0`, every
`(n + 1) × (n + 1)` matrix is gauge-equivalent to a companion matrix `diffCompanion a`. -/
theorem exists_gaugeEquiv_diffCompanion_euler [CharZero K] [Infinite C]
    (D D' : Derivation C K K) (t : K) (ht : D t = 1) (ht0 : t ≠ 0)
    (hD' : ∀ f : K, D' f = t * D f) {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ∃ (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (a : Fin (n + 1) → K),
      IsUnit P ∧ P.map D' + P * B = diffCompanion a * P := by
  obtain ⟨v, hv⟩ := exists_cyclicVector_euler D D' t ht ht0 hD' B
  exact exists_gaugeEquiv_diffCompanion D' B hv

end CompanionGaugeField

/-! ### Non-vacuity witness on `RatFunc ℚ` -/

section Witness

/-- Concrete non-vacuity witness on `RatFunc ℚ` for a non-constant diagonal `2 × 2` system:
the standard derivation `d/dX` admits an invertible gauge equivalence to companion form. -/
private theorem exists_gaugeEquiv_diffCompanion_ratFunc_witness :
    ∃ (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ))
      (P : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) (a : Fin 2 → RatFunc ℚ),
      D RatFunc.X = 1 ∧ IsUnit P ∧
        P.map D + P * !![RatFunc.X, 0; 0, RatFunc.X + 1] = diffCompanion a * P := by
  let D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
    { toFun := RatFunc.deriv
      map_add' := RatFunc.deriv_add
      map_smul' := fun c x ↦ by
        dsimp only [RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, eq_ratCast (algebraMap ℚ (RatFunc ℚ)),
          ← eq_ratCast (RatFunc.C : ℚ →+* RatFunc ℚ) c, RatFunc.deriv_mul, RatFunc.deriv_C,
          zero_mul, zero_add]
      map_one_eq_zero' := RatFunc.deriv_one
      leibniz' := fun x y ↦ by
        change RatFunc.deriv (x * y) = x • RatFunc.deriv y + y • RatFunc.deriv x
        rw [RatFunc.deriv_mul, smul_eq_mul, smul_eq_mul]
        ring }
  have hDX : D RatFunc.X = 1 := RatFunc.deriv_X
  obtain ⟨P, a, hP, hEq⟩ :=
    exists_gaugeEquiv_diffCompanion_of_apply_eq_one D RatFunc.X hDX
      !![RatFunc.X, 0; 0, RatFunc.X + 1]
  exact ⟨D, P, a, hDX, hP, hEq⟩

end Witness

end

end PaperLib.Derivation
