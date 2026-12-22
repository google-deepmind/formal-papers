module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Companion Endomorphism and Companion Matrix of a Linear Recurrence

This module studies the state-transition endomorphism `LinearRecurrence.tupleSucc` on
`Fin E.order → R` and its standard-basis matrix representation `LinearRecurrence.companionMatrix`.

We establish the explicit coordinate action and iteration formulas relating powers of `tupleSucc`
to recurrence solutions and `mkSol`, prove that the linear-algebraic characteristic polynomials of
`tupleSucc` and `companionMatrix` coincide with `E.charPoly` over every commutative ring, and
deduce formulas for the determinant, trace, invertibility, and bijectivity of `tupleSucc` and
`companionMatrix`, together with nontrivial positive and negative bijectivity witnesses over `ℤ`.

## Main declarations

* `LinearRecurrence.tupleSucc_apply_of_lt`, `LinearRecurrence.tupleSucc_apply_of_not_lt`:
  coordinate simp API for `LinearRecurrence.tupleSucc`.
* `LinearRecurrence.tupleSucc_toInit`: `tupleSucc` intertwines `toInit` with shifting a solution by
  one step.
* `LinearRecurrence.IsSolution.tupleSucc_pow_apply`, `LinearRecurrence.mkSol_eq_tupleSucc_pow`:
  iteration of `tupleSucc` computes shifted windows of solutions and arbitrary terms of `mkSol`.
* `LinearRecurrence.companionMatrix`, `LinearRecurrence.toLin'_companionMatrix`,
  `LinearRecurrence.mulVec_companionMatrix`: the companion matrix of a linear recurrence.
* `LinearRecurrence.charpoly_tupleSucc`, `LinearRecurrence.charpoly_companionMatrix`: equality of
  the endomorphism and matrix characteristic polynomials with `E.charPoly`.
* `LinearRecurrence.det_tupleSucc`, `LinearRecurrence.det_companionMatrix`: determinant formulas in
  terms of `E.charPoly.coeff 0`.
* `LinearRecurrence.trace_tupleSucc`, `LinearRecurrence.trace_companionMatrix`: trace formulas for
  positive-order recurrences in terms of the top recurrence coefficient.
* `LinearRecurrence.isUnit_companionMatrix_iff`, `LinearRecurrence.isUnit_tupleSucc_iff`,
  `LinearRecurrence.bijective_tupleSucc_iff`: invertibility and bijectivity criteria in terms of
  `IsUnit (E.charPoly.coeff 0)`.
* `LinearRecurrence.exists_bijective_tupleSucc_int`,
  `LinearRecurrence.exists_not_bijective_tupleSucc_int`: concrete witnesses on `ℤ`.

## Source correspondence

* `def:companion-matrix`: `LinearRecurrence.companionMatrix`,
  `LinearRecurrence.companionMatrix_def`, `LinearRecurrence.toLin'_companionMatrix`,
  `LinearRecurrence.mulVec_companionMatrix`, `LinearRecurrence.tupleSucc_apply_of_lt`,
  `LinearRecurrence.tupleSucc_apply_of_not_lt`
* `prop:companion-iteration`: `LinearRecurrence.tupleSucc_toInit`,
  `LinearRecurrence.IsSolution.tupleSucc_pow_apply`, `LinearRecurrence.mkSol_eq_tupleSucc_pow`
* `thm:companion-charpoly`: `LinearRecurrence.charpoly_tupleSucc`,
  `LinearRecurrence.charpoly_companionMatrix`
* `cor:companion-det-trace-invertibility`: `LinearRecurrence.det_tupleSucc`,
  `LinearRecurrence.det_companionMatrix`, `LinearRecurrence.trace_tupleSucc`,
  `LinearRecurrence.trace_companionMatrix`, `LinearRecurrence.isUnit_tupleSucc_iff`,
  `LinearRecurrence.bijective_tupleSucc_iff`

## References

* Sergiy Koshkin, Daniel Rodriguez, *Linear recurrent cryptography: golden-like cryptography for
  higher order linear recurrences*, arXiv:2206.11411 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace LinearRecurrence

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Below the final coordinate `(i : ℕ) + 1 < E.order`, `E.tupleSucc` shifts `x` up by one index. -/
@[simp, grind =]
theorem tupleSucc_apply_of_lt (E : LinearRecurrence R) (x : Fin E.order → R) {i : Fin E.order}
    (hi : (i : ℕ) + 1 < E.order) :
    E.tupleSucc x i = x ⟨i + 1, hi⟩ := by
  simp [tupleSucc, hi]

/-- At the top coordinate `¬ ((i : ℕ) + 1 < E.order)`, `E.tupleSucc x i` evaluates the linear
recurrence combination `∑ j, E.coeffs j * x j`. -/
@[simp, grind =]
theorem tupleSucc_apply_of_not_lt (E : LinearRecurrence R) (x : Fin E.order → R) {i : Fin E.order}
    (hi : ¬ ((i : ℕ) + 1 < E.order)) :
    E.tupleSucc x i = ∑ j, E.coeffs j * x j := by
  simp [tupleSucc, hi]

/-- Applying `E.tupleSucc` to the initial window `E.toInit u` of a solution `u ∈ E.solSpace` shifts
the window forward by one index. -/
theorem tupleSucc_toInit (E : LinearRecurrence R) (u : E.solSpace) :
    E.tupleSucc (E.toInit u) = fun i : Fin E.order ↦ u.val ((i : ℕ) + 1) := by
  ext i
  by_cases hi : (i : ℕ) + 1 < E.order
  · rw [tupleSucc_apply_of_lt E _ hi]
    rfl
  · rw [tupleSucc_apply_of_not_lt E _ hi]
    have hi_eq : (i : ℕ) + 1 = E.order := Nat.le_antisymm i.isLt (Nat.not_lt.mp hi)
    have h0 := u.property 0
    simp only [zero_add] at h0
    rw [hi_eq, h0]
    rfl

/-- Iterating `E.tupleSucc` `n` times on the initial tuple of a solution `u` yields the `n`-shifted
window `i ↦ u (n + i)`. -/
theorem IsSolution.tupleSucc_pow_apply {E : LinearRecurrence R} {u : ℕ → R} (hu : E.IsSolution u)
    (n : ℕ) (i : Fin E.order) :
    ((E.tupleSucc ^ n) (fun j ↦ u j)) i = u (n + i) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hu' : E.IsSolution (fun k ↦ u (k + 1)) :=
      fun m ↦ by simpa only [add_right_comm _ _ 1] using hu (m + 1)
    have hstep : E.tupleSucc (fun j : Fin E.order ↦ u j) =
        fun j : Fin E.order ↦ u ((j : ℕ) + 1) :=
      E.tupleSucc_toInit ⟨u, (E.is_sol_iff_mem_solSpace u).mp hu⟩
    rw [pow_succ, mul_apply_eq_comp, hstep, ih hu', add_right_comm n 1 i]

/-- For a recurrence of positive order, the `n`-th term of `E.mkSol init` is the `0`-th coordinate
of `(E.tupleSucc ^ n) init`. -/
theorem mkSol_eq_tupleSucc_pow (E : LinearRecurrence R) (init : Fin E.order → R) (n : ℕ)
    (h : 0 < E.order) :
    E.mkSol init n = ((E.tupleSucc ^ n) init) ⟨0, h⟩ := by
  have hinit : (fun j : Fin E.order ↦ E.mkSol init j) = init := funext (E.mkSol_eq_init init)
  simpa only [hinit, add_zero] using ((E.is_sol_mkSol init).tupleSucc_pow_apply n ⟨0, h⟩).symm

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The companion matrix of a linear recurrence `E`, defined as the matrix of `E.tupleSucc` in the
standard basis of `Fin E.order → R`. -/
@[expose]
def companionMatrix (E : LinearRecurrence R) : Matrix (Fin E.order) (Fin E.order) R :=
  LinearMap.toMatrix' E.tupleSucc

/-- Defining equation expressing `LinearRecurrence.companionMatrix` via `LinearMap.toMatrix'`. -/
theorem companionMatrix_def (E : LinearRecurrence R) :
    E.companionMatrix = LinearMap.toMatrix' E.tupleSucc :=
  rfl

/-- Converting `E.companionMatrix` back to a linear map via `Matrix.toLin'` recovers
`E.tupleSucc`. -/
@[simp]
theorem toLin'_companionMatrix (E : LinearRecurrence R) :
    Matrix.toLin' E.companionMatrix = E.tupleSucc :=
  LinearMap.mulVecLin_toMatrix' E.tupleSucc

/-- Multiplying `E.companionMatrix` by a vector `x` computes `E.tupleSucc x`. -/
@[simp, grind =]
theorem mulVec_companionMatrix (E : LinearRecurrence R) (x : Fin E.order → R) :
    E.companionMatrix.mulVec x = E.tupleSucc x := by
  rw [← Matrix.mulVecLin_apply]
  change Matrix.toLin' E.companionMatrix x = _
  rw [toLin'_companionMatrix]

/-- Sub-top rows `(i : ℕ) + 1 < E.order` of `E.companionMatrix` equal the superdiagonal
indicator. -/
@[simp, grind =]
theorem companionMatrix_apply_of_lt (E : LinearRecurrence R) {i : Fin E.order}
    (hi : (i : ℕ) + 1 < E.order) (j : Fin E.order) :
    E.companionMatrix i j = if ⟨(i : ℕ) + 1, hi⟩ = j then 1 else 0 := by
  rw [companionMatrix_def, LinearMap.toMatrix'_apply, tupleSucc_apply_of_lt E _ hi, Pi.single_apply]

/-- At the final row `¬ ((i : ℕ) + 1 < E.order)`, entry `(i, j)` of `E.companionMatrix` is
`E.coeffs j`. -/
@[simp, grind =]
theorem companionMatrix_apply_of_not_lt (E : LinearRecurrence R) {i : Fin E.order}
    (hi : ¬ ((i : ℕ) + 1 < E.order)) (j : Fin E.order) :
    E.companionMatrix i j = E.coeffs j := by
  rw [companionMatrix_def, LinearMap.toMatrix'_apply, tupleSucc_apply_of_not_lt E _ hi,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma funLeft_succ_pow_zero_apply (m : ℕ) (u : ℕ → R) :
    (((LinearMap.funLeft R R Nat.succ) ^ m) u) 0 = u m := by
  have hpow (k n : ℕ) : (((LinearMap.funLeft R R Nat.succ) ^ k) u) n = u (n + k) := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.funLeft_apply, ih]
      exact congrArg u (by omega)
  simpa using hpow m 0

private lemma aeval_tupleSucc_toInit_zero (E : LinearRecurrence R) (h0 : 0 < E.order) (Q : R[X])
    (u : E.solSpace) :
    (aeval E.tupleSucc Q (E.toInit u)) ⟨0, h0⟩ =
      (aeval (LinearMap.funLeft R R Nat.succ) Q u.val) 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq]
  | monomial m c =>
    have hinit : E.toInit u = fun j : Fin E.order ↦ u.val j := rfl
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply,
      smul_eq_mul, funLeft_succ_pow_zero_apply]
    rw [hinit, u.property.tupleSucc_pow_apply m ⟨0, h0⟩, add_zero]

/-- The linear-algebraic characteristic polynomial of `E.tupleSucc` equals the recurrence
characteristic polynomial `E.charPoly` over every commutative ring. -/
@[simp]
theorem charpoly_tupleSucc (E : LinearRecurrence R) :
    E.tupleSucc.charpoly = E.charPoly := by
  nontriviality R
  set P := E.tupleSucc.charpoly - E.charPoly
  have hd₁ : E.tupleSucc.charpoly.natDegree = E.order := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hd₂ : E.charPoly.natDegree = E.order :=
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  have hge {k : ℕ} (hk : E.order ≤ k) : P.coeff k = 0 := by
    rcases hk.eq_or_lt with rfl | hgt
    · have hm₁ : E.tupleSucc.charpoly.coeff E.tupleSucc.charpoly.natDegree = 1 :=
        (LinearMap.charpoly_monic E.tupleSucc).coeff_natDegree
      have hm₂ : E.charPoly.coeff E.charPoly.natDegree = 1 := E.charPoly_monic.coeff_natDegree
      rw [hd₁] at hm₁
      rw [hd₂] at hm₂
      simp [P, hm₁, hm₂]
    · simp [P, coeff_eq_zero_of_natDegree_lt (hd₁ ▸ hgt),
        coeff_eq_zero_of_natDegree_lt (hd₂ ▸ hgt)]
  suffices hlt : ∀ k < E.order, P.coeff k = 0 by
    apply sub_eq_zero.mp
    ext k
    exact if hk : k < E.order then hlt k hk else hge (Nat.not_lt.mp hk)
  intro k hk
  have h0 : 0 < E.order := Nat.zero_le k |>.trans_lt hk
  have hP_sum : P = ∑ i : Fin E.order, monomial (i : ℕ) (P.coeff i) := by
    ext m
    rw [finsetSum_coeff]
    by_cases hm : m < E.order
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro i _ hne
        rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (fun hval ↦ hne (Fin.ext hval.symm))]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [hge (Nat.not_lt.mp hm), eq_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_monomial, Finsupp.single_apply,
        ite_eq_right (fun hval : m = (i : ℕ) ↦ hm (hval ▸ i.isLt))]
  let u : E.solSpace := E.toInit.symm (Pi.single ⟨k, hk⟩ 1)
  have hu_init : E.toInit u = Pi.single ⟨k, hk⟩ 1 := E.toInit.apply_symm_apply _
  have hann₁ : (aeval (LinearMap.funLeft R R Nat.succ) E.tupleSucc.charpoly u.val) 0 = 0 := by
    rw [← aeval_tupleSucc_toInit_zero E h0, LinearMap.aeval_self_charpoly, LinearMap.zero_apply,
      Pi.zero_apply]
  have hann₂ : (aeval (LinearMap.funLeft R R Nat.succ) E.charPoly u.val) 0 = 0 := by
    have h0 := u.property 0
    simp only [zero_add] at h0
    simp only [charPoly, map_sub, map_sum, aeval_monomial, LinearMap.sub_apply,
      LinearMap.sum_apply, Finset.sum_apply, Pi.sub_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      funLeft_succ_pow_zero_apply, h0, sub_self]
  have hannP : (aeval (LinearMap.funLeft R R Nat.succ) P u.val) 0 = 0 := by
    simp only [P, map_sub, LinearMap.sub_apply, Pi.sub_apply, hann₁, hann₂, sub_self]
  rw [hP_sum] at hannP
  simp only [map_sum, aeval_monomial, LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
    funLeft_succ_pow_zero_apply] at hannP
  have hu_val (i : Fin E.order) : u.val i = (Pi.single ⟨k, hk⟩ (1 : R) : Fin E.order → R) i := by
    change E.toInit u i = _
    exact congrFun hu_init i
  simp_rw [hu_val] at hannP
  rw [Finset.sum_eq_single ⟨k, hk⟩] at hannP
  · simpa using hannP
  · intro i _ hne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- The characteristic polynomial of the companion matrix `E.companionMatrix` equals `E.charPoly`
over every commutative ring. -/
@[simp]
theorem charpoly_companionMatrix (E : LinearRecurrence R) :
    E.companionMatrix.charpoly = E.charPoly := by
  rw [← Matrix.charpoly_mulVecLin]
  change (Matrix.toLin' E.companionMatrix).charpoly = _
  rw [toLin'_companionMatrix, charpoly_tupleSucc]

/-- The determinant of `E.companionMatrix` equals `(-1) ^ E.order * E.charPoly.coeff 0`. -/
theorem det_companionMatrix (E : LinearRecurrence R) :
    E.companionMatrix.det = (-1) ^ E.order * E.charPoly.coeff 0 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, charpoly_companionMatrix]

/-- The determinant of `E.tupleSucc` equals `(-1) ^ E.order * E.charPoly.coeff 0`. -/
theorem det_tupleSucc (E : LinearRecurrence R) :
    LinearMap.det E.tupleSucc = (-1) ^ E.order * E.charPoly.coeff 0 := by
  rw [← LinearMap.det_toMatrix', ← companionMatrix_def, det_companionMatrix]

private lemma charPoly_coeff_pred_order {E : LinearRecurrence R} (h : 0 < E.order) :
    E.charPoly.coeff (E.order - 1) = -E.coeffs ⟨E.order - 1, Nat.sub_lt h zero_lt_one⟩ := by
  have hk : E.order - 1 < E.order := Nat.sub_lt h zero_lt_one
  rw [charPoly, coeff_sub, coeff_monomial, Finsupp.single_apply, ite_eq_right hk.ne, zero_sub,
    finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨E.order - 1, hk⟩]
  · simp
  · intro i _ hne
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (fun hval ↦ hne (Fin.ext hval.symm))]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- For a recurrence `E` of positive order, the trace of `E.companionMatrix` is the top coefficient
`E.coeffs ⟨E.order - 1, _⟩`. -/
theorem trace_companionMatrix {E : LinearRecurrence R} (h : 0 < E.order) :
    E.companionMatrix.trace = E.coeffs ⟨E.order - 1, Nat.sub_lt h zero_lt_one⟩ := by
  have : Nonempty (Fin E.order) := ⟨⟨0, h⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, charpoly_companionMatrix,
    charPoly_coeff_pred_order h, neg_neg]

/-- For a recurrence `E` of positive order, the trace of `E.tupleSucc` is the top coefficient
`E.coeffs ⟨E.order - 1, _⟩`. -/
theorem trace_tupleSucc {E : LinearRecurrence R} (h : 0 < E.order) :
    LinearMap.trace R (Fin E.order → R) E.tupleSucc =
      E.coeffs ⟨E.order - 1, Nat.sub_lt h zero_lt_one⟩ := by
  rw [← toLin'_companionMatrix]
  change (LinearMap.trace R (Fin E.order → R)) E.companionMatrix.mulVecLin = _
  rw [Matrix.trace_mulVecLin_eq, trace_companionMatrix h]

/-- The companion matrix `E.companionMatrix` is a unit if and only if `E.charPoly.coeff 0` is a
unit in `R`. -/
theorem isUnit_companionMatrix_iff (E : LinearRecurrence R) :
    IsUnit E.companionMatrix ↔ IsUnit (E.charPoly.coeff 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_companionMatrix,
    (IsUnit.pow E.order isUnit_neg_one).mul_left_iff]

/-- The companion endomorphism `E.tupleSucc` is a unit in `Module.End R (Fin E.order → R)` if and
only if `E.charPoly.coeff 0` is a unit in `R`. -/
theorem isUnit_tupleSucc_iff (E : LinearRecurrence R) :
    IsUnit E.tupleSucc ↔ IsUnit (E.charPoly.coeff 0) := by
  rw [← LinearMap.isUnit_toMatrix'_iff, ← companionMatrix_def, isUnit_companionMatrix_iff]

/-- The companion endomorphism `E.tupleSucc` is bijective if and only if `E.charPoly.coeff 0` is a
unit in `R`. -/
theorem bijective_tupleSucc_iff (E : LinearRecurrence R) :
    Function.Bijective E.tupleSucc ↔ IsUnit (E.charPoly.coeff 0) := by
  rw [← Module.End.isUnit_iff, isUnit_tupleSucc_iff]

end CommRing

section Witnesses

/-- Non-vacuity witness: there exists a positive-order linear recurrence over `ℤ` (the Fibonacci
recurrence) whose companion endomorphism `tupleSucc` is bijective. -/
theorem exists_bijective_tupleSucc_int :
    ∃ E : LinearRecurrence ℤ, 0 < E.order ∧ Function.Bijective E.tupleSucc := by
  refine ⟨⟨2, ![1, 1]⟩, Nat.zero_lt_two, ?_⟩
  rw [bijective_tupleSucc_iff]
  have hc0 : (⟨2, ![(1 : ℤ), 1]⟩ : LinearRecurrence ℤ).charPoly.coeff 0 = -1 := by
    simp [charPoly, Fin.sum_univ_two]
  rw [hc0]
  exact isUnit_neg_one

/-- Non-tautology witness: there exists a linear recurrence over `ℤ` whose companion endomorphism
`tupleSucc` is not bijective. -/
theorem exists_not_bijective_tupleSucc_int :
    ∃ E : LinearRecurrence ℤ, ¬ Function.Bijective E.tupleSucc := by
  refine ⟨⟨1, ![2]⟩, ?_⟩
  rw [bijective_tupleSucc_iff]
  have hc0 : (⟨1, ![(2 : ℤ)]⟩ : LinearRecurrence ℤ).charPoly.coeff 0 = -2 := by
    simp [charPoly]
  rw [hc0, Int.isUnit_iff]
  decide

end Witnesses

end LinearRecurrence
