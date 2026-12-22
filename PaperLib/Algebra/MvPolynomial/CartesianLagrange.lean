/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Multivariate Tensor-Product Lagrange Interpolation on Cartesian Grids

This module constructs multivariate Lagrange interpolation on finite Cartesian product
grids over a field `K` via `Mathlib.LinearAlgebra.Lagrange` and `MvPolynomial.finSuccEquiv`.
All results are proved under standard Lean axioms.

Given `n : ℕ`, index types `ι : Fin n → Type*` with decidable equality, finite index sets
`S : ∀ i, Finset (ι i)`, nodal maps `v : ∀ i, ι i → K`, and values `r : (∀ i, ι i) → K`,
`PaperLib.MvPolynomial.cartesianLagrange S v r` in `MvPolynomial (Fin n) K` is defined
recursively on `n`: for `n = 0` it is `C (r (fun i ↦ Fin.elim0 i))`, and for `n + 1` it lifts
the univariate Lagrange interpolant on `S 0` with `n`-variable coefficients on the slices
`x₀ ↦ r (Fin.cons x₀)`.

When each `v i` is injective on `S i`, `cartesianLagrange S v r` satisfies
`degreeOf i ≤ (S i).card - 1` (hence `< (S i).card` when `S i` is nonempty), evaluates to `r x`
at every grid point `x`, and is the unique polynomial of `degreeOf i < (S i).card` with those grid
values. Concrete bivariate (`Fin 2`) and trivariate (`Fin 3`) APIs are also provided.

## Main definitions

* `PaperLib.MvPolynomial.cartesianLagrange`: recursive tensor-product Lagrange interpolant on a
  finite Cartesian product grid.
* `PaperLib.MvPolynomial.bivariateLagrange`: two-variable (`Fin 2`) Cartesian Lagrange interpolant.
* `PaperLib.MvPolynomial.trivariateLagrange`: three-variable (`Fin 3`) Cartesian Lagrange
  interpolant.

## Main results

* `PaperLib.MvPolynomial.cartesianLagrange_zero`, `PaperLib.MvPolynomial.cartesianLagrange_succ`,
  `PaperLib.MvPolynomial.cartesianLagrange_zero_values`: base, step, and zero-value laws.
* `PaperLib.MvPolynomial.degreeOf_cartesianLagrange_le`,
  `PaperLib.MvPolynomial.degreeOf_cartesianLagrange_lt`,
  `PaperLib.MvPolynomial.eval_cartesianLagrange_at_node`: coordinatewise degree bounds and node
  evaluation.
* `PaperLib.MvPolynomial.eq_zero_of_degreeOf_lt_of_eval_pi_eq_zero`,
  `PaperLib.MvPolynomial.eq_of_degreeOf_lt_of_eval_pi_eq`,
  `PaperLib.MvPolynomial.eq_cartesianLagrange`: grid vanishing criterion, uniqueness, and canonical
  Lagrange representation.
* `PaperLib.MvPolynomial.eval_bivariateLagrange_at_node`,
  `PaperLib.MvPolynomial.degreeOf_bivariateLagrange_zero_lt`,
  `PaperLib.MvPolynomial.degreeOf_bivariateLagrange_one_lt`,
  `PaperLib.MvPolynomial.degreeOf_bivariateLagrange_lt`,
  `PaperLib.MvPolynomial.eq_of_degreeOf_lt_of_eval_fin2_eq`,
  `PaperLib.MvPolynomial.eq_bivariateLagrange`: two-variable (`Fin 2`) Cartesian Lagrange API.
* `PaperLib.MvPolynomial.eval_trivariateLagrange_at_node`,
  `PaperLib.MvPolynomial.degreeOf_trivariateLagrange_zero_lt`,
  `PaperLib.MvPolynomial.degreeOf_trivariateLagrange_one_lt`,
  `PaperLib.MvPolynomial.degreeOf_trivariateLagrange_two_lt`,
  `PaperLib.MvPolynomial.degreeOf_trivariateLagrange_lt`,
  `PaperLib.MvPolynomial.eq_of_degreeOf_lt_of_eval_fin3_eq`,
  `PaperLib.MvPolynomial.eq_trivariateLagrange`: three-variable (`Fin 3`) Cartesian Lagrange API.

## References

* Noga Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), 7–29,
  `doi:10.1017/S0963548398003411`.
* Uwe Schauz, *Algebraically Solvable Problems: Describing Polynomials as Equivalent to Explicit
  Solutions*, Electron. J. Combin. 15 (2008), no. 1, `doi:10.37236/734`.
* Serge Lang, *Algebra*, Graduate Texts in Mathematics, vol. 211, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`, ISBN 978-0-387-95385-4.
* Nicolas Bourbaki, *Algebra. II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin,
  1990, ISBN 3-540-19375-8.
* Jesús Gómez-Vilardebó, Burak Hasırcıoğlu, Deniz Gündüz, *Generalized Multivariate Polynomial
  Codes for Distributed Matrix-Matrix Multiplication*, arXiv:2411.14980 (2024) (source licensed
  under CC BY 4.0).

## Tags

mvpolynomial, lagrange interpolation, cartesian grid, combinatorial nullstellensatz
-/

public section

open MvPolynomial
open scoped Polynomial

namespace PaperLib.MvPolynomial

section General

/-- Multivariate tensor-product Lagrange interpolant on a finite Cartesian product grid
`∏ i : Fin n, S i` over a field `K`, with coordinatewise nodal maps `v : ∀ i, ι i → K` and
prescribed values `r : (∀ i, ι i) → K`. For `n = 0` it returns the constant polynomial
`C (r (fun i ↦ Fin.elim0 i))`; for `n + 1` it lifts the univariate Lagrange interpolant on `S 0`
with `n`-variable interpolant coefficients on the fiber slices. -/
noncomputable def cartesianLagrange {K : Type*} [Field K] :
    {n : ℕ} → {ι : Fin n → Type*} → [∀ i, DecidableEq (ι i)] →
      (∀ i, Finset (ι i)) → (∀ i, ι i → K) → ((∀ i, ι i) → K) → MvPolynomial (Fin n) K
  | 0, _, _, _, _, r => C (r (fun i ↦ Fin.elim0 i))
  | n + 1, _, _, S, v, r =>
      (finSuccEquiv K n).symm
        (∑ x₀ ∈ S 0,
          Polynomial.C
              (cartesianLagrange (fun i ↦ S i.succ) (fun i ↦ v i.succ)
                (fun xs ↦ r (Fin.cons x₀ xs))) *
            Polynomial.map C (Lagrange.basis (S 0) (v 0) x₀))

/-- Zero-variable specialization of `PaperLib.MvPolynomial.cartesianLagrange`. -/
@[simp]
theorem cartesianLagrange_zero {K : Type*} [Field K] {ι : Fin 0 → Type*}
    [∀ i, DecidableEq (ι i)] (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K)
    (r : (∀ i, ι i) → K) :
    cartesianLagrange S v r = C (r (fun i ↦ Fin.elim0 i)) := by
  rw [cartesianLagrange]

/-- Recursive `(n + 1)`-variable unfolding of `PaperLib.MvPolynomial.cartesianLagrange` along the
leading coordinate via `MvPolynomial.finSuccEquiv`. -/
theorem cartesianLagrange_succ {K : Type*} [Field K] {n : ℕ} {ι : Fin (n + 1) → Type*}
    [∀ i, DecidableEq (ι i)] (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K)
    (r : (∀ i, ι i) → K) :
    cartesianLagrange S v r =
      (finSuccEquiv K n).symm
        (∑ x₀ ∈ S 0,
          Polynomial.C
              (cartesianLagrange (fun i ↦ S i.succ) (fun i ↦ v i.succ)
                (fun xs ↦ r (Fin.cons x₀ xs))) *
            Polynomial.map C (Lagrange.basis (S 0) (v 0) x₀)) := by
  rw [cartesianLagrange]

/-- The Cartesian Lagrange interpolant of the identically zero value function is `0`. -/
@[simp]
theorem cartesianLagrange_zero_values {K : Type*} [Field K] {n : ℕ} {ι : Fin n → Type*}
    [∀ i, DecidableEq (ι i)] (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K) :
    cartesianLagrange S v (0 : (∀ i, ι i) → K) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cartesianLagrange_succ]
    refine (EmbeddingLike.map_eq_zero_iff (f := (finSuccEquiv K n).symm)).mpr ?_
    refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
    have h0 :
        (fun xs : ∀ i : Fin n, ι i.succ ↦ (0 : (∀ i, ι i) → K) (Fin.cons x₀ xs)) = 0 := rfl
    rw [h0, ih, Polynomial.C_0, zero_mul]

private lemma map_eval_stepPoly {K : Type*} [Field K] {n : ℕ} {ι₀ : Type*} [DecidableEq ι₀]
    (s₀ : Finset ι₀) (v₀ : ι₀ → K) (q : ι₀ → MvPolynomial (Fin n) K) (ys : Fin n → K) :
    Polynomial.map (eval ys)
        (∑ x₀ ∈ s₀, Polynomial.C (q x₀) * Polynomial.map C (Lagrange.basis s₀ v₀ x₀)) =
      Lagrange.interpolate s₀ v₀ (fun x₀ ↦ eval ys (q x₀)) := by
  rw [Polynomial.map_sum, Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
  congr 1
  have hcomp : (eval ys).comp (C : K →+* MvPolynomial (Fin n) K) = RingHom.id K := by
    ext x
    simp
  rw [hcomp, Polynomial.map_id]

private lemma coeff_coeff_finSuccEquiv_symm_ne_zero {K : Type*} [CommSemiring K] {n : ℕ}
    {Q : (MvPolynomial (Fin n) K)[X]} {μ : Fin (n + 1) →₀ ℕ}
    (hμ : μ ∈ ((finSuccEquiv K n).symm Q).support) :
    (Q.coeff (μ 0)).coeff (Finsupp.tail μ) ≠ 0 := by
  have hcoeff : ((finSuccEquiv K n ((finSuccEquiv K n).symm Q)).coeff (μ 0)).coeff
      (Finsupp.tail μ) ≠ 0 := by
    rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    exact mem_support_iff.mp hμ
  simpa only [AlgEquiv.apply_symm_apply] using hcoeff

private lemma degreeOf_zero_finSuccEquiv_symm_le {K : Type*} [CommSemiring K] {n : ℕ}
    (Q : (MvPolynomial (Fin n) K)[X]) (d : ℕ) (hQ : Q.degree ≤ d) :
    ((finSuccEquiv K n).symm Q).degreeOf 0 ≤ d := by
  rw [degreeOf_le_iff]
  intro μ hμ
  have hcoeff := coeff_coeff_finSuccEquiv_symm_ne_zero hμ
  have hQcoeff : Q.coeff (μ 0) ≠ 0 := fun h0 ↦ by simp [h0] at hcoeff
  have hle : ((μ 0 : ℕ) : WithBot ℕ) ≤ Q.degree := Polynomial.le_degree_of_ne_zero hQcoeff
  exact WithBot.coe_le_coe.mp (hle.trans hQ)

private lemma degreeOf_succ_finSuccEquiv_symm_le {K : Type*} [CommSemiring K] {n : ℕ}
    (Q : (MvPolynomial (Fin n) K)[X]) (j : Fin n) (d : ℕ)
    (hQ : ∀ k, (Q.coeff k).degreeOf j ≤ d) :
    ((finSuccEquiv K n).symm Q).degreeOf j.succ ≤ d := by
  rw [degreeOf_le_iff]
  intro μ hμ
  have hmem : Finsupp.tail μ ∈ (Q.coeff (μ 0)).support :=
    mem_support_iff.mpr (coeff_coeff_finSuccEquiv_symm_ne_zero hμ)
  have hle : (Finsupp.tail μ) j ≤ (Q.coeff (μ 0)).degreeOf j :=
    (degreeOf_le_iff.mp le_rfl) (Finsupp.tail μ) hmem
  simpa [Finsupp.tail_apply] using hle.trans (hQ (μ 0))

/-- When each coordinatewise nodal map `v i` is injective on `S i`, the `i`-th individual degree
of `cartesianLagrange S v r` is at most `(S i).card - 1`. -/
theorem degreeOf_cartesianLagrange_le {K : Type*} [Field K] {n : ℕ} {ι : Fin n → Type*}
    [∀ i, DecidableEq (ι i)] (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K)
    (r : (∀ i, ι i) → K) (hv : ∀ i, Set.InjOn (v i) (S i)) (i : Fin n) :
    (cartesianLagrange S v r).degreeOf i ≤ (S i).card - 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [cartesianLagrange_succ]
    let q : ι 0 → MvPolynomial (Fin n) K := fun x₀ ↦
      cartesianLagrange (fun k ↦ S k.succ) (fun k ↦ v k.succ) (fun xs ↦ r (Fin.cons x₀ xs))
    change ((finSuccEquiv K n).symm (∑ x₀ ∈ S 0,
      Polynomial.C (q x₀) * Polynomial.map C (Lagrange.basis (S 0) (v 0) x₀))).degreeOf i ≤
        (S i).card - 1
    refine Fin.cases ?_ ?_ i
    · refine degreeOf_zero_finSuccEquiv_symm_le _ ((S 0).card - 1) ?_
      refine (Polynomial.degree_sum_le _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro x₀ hx₀
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hc : (Polynomial.C (q x₀)).degree ≤ 0 := Polynomial.degree_C_le
      have hb :
          (Polynomial.map (C : K →+* MvPolynomial (Fin n) K)
            (Lagrange.basis (S 0) (v 0) x₀)).degree ≤ ↑((S 0).card - 1) := by
        refine Polynomial.degree_map_le.trans ?_
        rw [Lagrange.degree_basis (hv 0) hx₀]
      exact (add_le_add hc hb).trans (by simp)
    · intro j
      refine degreeOf_succ_finSuccEquiv_symm_le _ j ((S j.succ).card - 1) fun k ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      refine (degreeOf_sum_le j (S 0) _).trans ?_
      rw [Finset.sup_le_iff]
      intro x₀ _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
      refine (degreeOf_mul_le j _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact ih (fun m ↦ S m.succ) (fun m ↦ v m.succ) (fun xs ↦ r (Fin.cons x₀ xs))
        (fun m ↦ hv m.succ) j

/-- When each coordinatewise nodal map `v i` is injective on `S i` and `S i` is nonempty, the
`i`-th individual degree of `cartesianLagrange S v r` is strictly less than `(S i).card`. -/
theorem degreeOf_cartesianLagrange_lt {K : Type*} [Field K] {n : ℕ} {ι : Fin n → Type*}
    [∀ i, DecidableEq (ι i)] (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K)
    (r : (∀ i, ι i) → K) (hv : ∀ i, Set.InjOn (v i) (S i)) {i : Fin n}
    (hS : (S i).Nonempty) :
    (cartesianLagrange S v r).degreeOf i < (S i).card :=
  lt_of_le_of_lt (degreeOf_cartesianLagrange_le S v r hv i)
    (Nat.sub_lt hS.card_pos zero_lt_one)

/-- Evaluation of `PaperLib.MvPolynomial.cartesianLagrange` at any grid node
`(v i (x i))_{i : Fin n}` with `∀ i, x i ∈ S i` recovers the prescribed grid value `r x`. -/
@[simp]
theorem eval_cartesianLagrange_at_node {K : Type*} [Field K] {n : ℕ} {ι : Fin n → Type*}
    [∀ i, DecidableEq (ι i)] {S : ∀ i, Finset (ι i)} {v : ∀ i, ι i → K}
    (hv : ∀ i, Set.InjOn (v i) (S i)) (r : (∀ i, ι i) → K)
    {x : ∀ i, ι i} (hx : ∀ i, x i ∈ S i) :
    (cartesianLagrange S v r).eval (fun i ↦ v i (x i)) = r x := by
  induction n with
  | zero =>
    rw [cartesianLagrange_zero, eval_C]
    congr 1
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [cartesianLagrange_succ]
    have hcons : (fun i : Fin (n + 1) ↦ v i (x i)) =
        Fin.cons (v 0 (x 0)) (fun i : Fin n ↦ v i.succ (x i.succ)) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    rw [hcons, eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply, map_eval_stepPoly,
      Lagrange.eval_interpolate_at_node _ (hv 0) (hx 0),
      ih (fun i ↦ hv i.succ) _ (fun i ↦ hx i.succ)]
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- Combinatorial Nullstellensatz uniqueness on Cartesian product grids: if a polynomial
`P : MvPolynomial (Fin n) K` satisfies `P.degreeOf i < (S i).card` for all `i` and vanishes at
`(v i (x i))_{i : Fin n}` for all `x` in the product grid `∏ i, S i`, then `P = 0`. -/
theorem eq_zero_of_degreeOf_lt_of_eval_pi_eq_zero {K : Type*} [Field K] {n : ℕ}
    {ι : Fin n → Type*} (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K)
    (hv : ∀ i, Set.InjOn (v i) (S i)) {P : MvPolynomial (Fin n) K}
    (hdeg : ∀ i, P.degreeOf i < (S i).card)
    (heval : ∀ x : ∀ i, ι i, (∀ i, x i ∈ S i) → P.eval (fun i ↦ v i (x i)) = 0) :
    P = 0 := by
  induction n with
  | zero =>
    have h0 := heval (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    rw [eq_C_of_isEmpty P] at h0 ⊢
    rw [eval_C] at h0
    rw [h0, map_zero]
  | succ n ih =>
    rw [← EmbeddingLike.map_eq_zero_iff (f := finSuccEquiv K n)]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    rw [Polynomial.coeff_zero]
    refine ih (fun i ↦ S i.succ) (fun i ↦ v i.succ) (fun i ↦ hv i.succ) ?_ ?_
    · intro i
      have hpos : 0 < (S i.succ).card := Nat.zero_lt_of_lt (hdeg i.succ)
      rw [degreeOf_lt_iff hpos]
      intro m hm
      rw [mem_support_coeff_finSuccEquiv] at hm
      have hle : (m.cons d) i.succ ≤ P.degreeOf i.succ :=
        (degreeOf_le_iff.mp le_rfl) (m.cons d) hm
      simpa using hle.trans_lt (hdeg i.succ)
    · intro xs hxs
      let g : Polynomial K :=
        Polynomial.map (eval (fun i : Fin n ↦ v i.succ (xs i))) (finSuccEquiv K n P)
      rw [← coeff_eval_eq_eval_coeff]
      change g.coeff d = 0
      suffices hg : g = 0 by simp [hg]
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (S 0) (hv 0) ?_ ?_
      · rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        by_contra hne
        have hPk : (finSuccEquiv K n P).coeff k ≠ 0 := fun h0 ↦ by simp [g, h0] at hne
        obtain ⟨m, hm⟩ := support_nonempty.mpr hPk
        rw [mem_support_coeff_finSuccEquiv] at hm
        have hle : (m.cons k) 0 ≤ P.degreeOf 0 := (degreeOf_le_iff.mp le_rfl) (m.cons k) hm
        simp only [Finsupp.cons_zero] at hle
        exact not_lt_of_ge (hk.trans hle) (hdeg 0)
      · intro x₀ hx₀
        have hstep : Polynomial.eval (v 0 x₀) g =
            P.eval (Fin.cons (v 0 x₀) (fun i : Fin n ↦ v i.succ (xs i))) := by
          simp [g, eval_eq_eval_mv_eval']
        rw [hstep]
        have harg : (Fin.cons (v 0 x₀) (fun i : Fin n ↦ v i.succ (xs i))) =
            (fun i : Fin (n + 1) ↦ v i (Fin.cons x₀ xs i)) := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [harg]
        refine heval (Fin.cons x₀ xs) fun i ↦ ?_
        refine Fin.cases hx₀ hxs i

/-- Two polynomials in `MvPolynomial (Fin n) K` whose `i`-th individual degrees are strictly less
than `(S i).card` for all `i` and whose evaluations agree at every grid node
`(v i (x i))_{i : Fin n}` (`∀ i, x i ∈ S i`) are equal. -/
theorem eq_of_degreeOf_lt_of_eval_pi_eq {K : Type*} [Field K] {n : ℕ}
    {ι : Fin n → Type*} (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K)
    (hv : ∀ i, Set.InjOn (v i) (S i)) {P Q : MvPolynomial (Fin n) K}
    (hP : ∀ i, P.degreeOf i < (S i).card) (hQ : ∀ i, Q.degreeOf i < (S i).card)
    (heval : ∀ x : ∀ i, ι i, (∀ i, x i ∈ S i) →
      P.eval (fun i ↦ v i (x i)) = Q.eval (fun i ↦ v i (x i))) :
    P = Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degreeOf_lt_of_eval_pi_eq_zero S v hv ?_ ?_
  · intro i
    have hsub : (P - Q).degreeOf i ≤ max (P.degreeOf i) (Q.degreeOf i) := by
      rw [sub_eq_add_neg]
      exact (degreeOf_add_le i P (-Q)).trans (by simp)
    exact hsub.trans_lt (max_lt (hP i) (hQ i))
  · intro x hx
    simp [heval x hx]

/-- Every polynomial `P : MvPolynomial (Fin n) K` with coordinatewise degree
`P.degreeOf i < (S i).card` for all `i` coincides with the Cartesian Lagrange interpolant of its
values on the grid `∏ i, S i`. -/
theorem eq_cartesianLagrange {K : Type*} [Field K] {n : ℕ} {ι : Fin n → Type*}
    [∀ i, DecidableEq (ι i)] (S : ∀ i, Finset (ι i)) (v : ∀ i, ι i → K)
    (hv : ∀ i, Set.InjOn (v i) (S i)) {P : MvPolynomial (Fin n) K}
    (hdeg : ∀ i, P.degreeOf i < (S i).card) :
    P = cartesianLagrange S v (fun x ↦ P.eval (fun i ↦ v i (x i))) := by
  refine eq_of_degreeOf_lt_of_eval_pi_eq S v hv hdeg ?_ ?_
  · intro i
    exact degreeOf_cartesianLagrange_lt S v _ hv (Finset.card_pos.mp (Nat.zero_lt_of_lt (hdeg i)))
  · intro x hx
    rw [eval_cartesianLagrange_at_node hv _ hx]

end General

section Bivariate

universe u v

private def fin2Type (ι₀ : Type u) (ι₁ : Type v) : Fin 2 → Type (max u v)
  | ⟨0, _⟩ => ULift.{v} ι₀
  | ⟨1, _⟩ => ULift.{u} ι₁

private instance instDecidableEqFin2Type {ι₀ : Type u} {ι₁ : Type v}
    [DecidableEq ι₀] [DecidableEq ι₁] : ∀ i : Fin 2, DecidableEq (fin2Type ι₀ ι₁ i)
  | ⟨0, _⟩ => instDecidableEqULift
  | ⟨1, _⟩ => instDecidableEqULift

private def fin2Grid {ι₀ : Type u} {ι₁ : Type v} (s₀ : Finset ι₀) (s₁ : Finset ι₁) :
    ∀ i : Fin 2, Finset (fin2Type ι₀ ι₁ i)
  | ⟨0, _⟩ => s₀.map ⟨ULift.up, ULift.up_injective⟩
  | ⟨1, _⟩ => s₁.map ⟨ULift.up, ULift.up_injective⟩

private def fin2Nodes {K : Type*} {ι₀ : Type u} {ι₁ : Type v}
    (v₀ : ι₀ → K) (v₁ : ι₁ → K) : ∀ i : Fin 2, fin2Type ι₀ ι₁ i → K
  | ⟨0, _⟩, x => v₀ x.down
  | ⟨1, _⟩, x => v₁ x.down

private lemma injOn_ulift_map {K : Type*} {α : Type*} {s : Finset α} {f : α → K}
    (hf : Set.InjOn f s) :
    Set.InjOn (fun x : ULift α ↦ f x.down) (s.map ⟨ULift.up, ULift.up_injective⟩) := by
  intro a ha b hb hab
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
  rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
  exact congrArg ULift.up (hf ha' hb' hab)

private lemma fin2Nodes_injOn {K : Type*} {ι₀ : Type u} {ι₁ : Type v}
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {v₀ : ι₀ → K} {v₁ : ι₁ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (i : Fin 2) :
    Set.InjOn (fin2Nodes v₀ v₁ i) (fin2Grid s₀ s₁ i) := by
  fin_cases i <;> [exact injOn_ulift_map hv₀; exact injOn_ulift_map hv₁]

/-- Two-variable tensor-product Lagrange interpolant in `MvPolynomial (Fin 2) K` on a finite
rectangular grid `s₀ ×ˢ s₁` with nodes `(v₀ a₀, v₁ a₁)` and prescribed values `r a₀ a₁`. -/
noncomputable def bivariateLagrange {K : Type*} [Field K] {ι₀ : Type u} {ι₁ : Type v}
    [DecidableEq ι₀] [DecidableEq ι₁] (s₀ : Finset ι₀) (s₁ : Finset ι₁)
    (v₀ : ι₀ → K) (v₁ : ι₁ → K) (r : ι₀ → ι₁ → K) : MvPolynomial (Fin 2) K :=
  cartesianLagrange (fin2Grid s₀ s₁) (fin2Nodes v₀ v₁) fun x ↦ r (x 0).down (x 1).down

/-- Evaluation of `PaperLib.MvPolynomial.bivariateLagrange` at `(v₀ a₀, v₁ a₁)` for `a₀ ∈ s₀`,
`a₁ ∈ s₁` recovers `r a₀ a₁`. -/
@[simp]
theorem eval_bivariateLagrange_at_node {K : Type*} [Field K] {ι₀ : Type u} {ι₁ : Type v}
    [DecidableEq ι₀] [DecidableEq ι₁] {s₀ : Finset ι₀} {s₁ : Finset ι₁}
    {v₀ : ι₀ → K} {v₁ : ι₁ → K} (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁)
    (r : ι₀ → ι₁ → K) {a₀ : ι₀} {a₁ : ι₁} (ha₀ : a₀ ∈ s₀) (ha₁ : a₁ ∈ s₁) :
    (bivariateLagrange s₀ s₁ v₀ v₁ r).eval ![v₀ a₀, v₁ a₁] = r a₀ a₁ := by
  let x : ∀ i : Fin 2, fin2Type ι₀ ι₁ i
    | ⟨0, _⟩ => ULift.up a₀
    | ⟨1, _⟩ => ULift.up a₁
  have hx : ∀ i : Fin 2, x i ∈ fin2Grid s₀ s₁ i := fun i ↦ by
    fin_cases i <;> exact Finset.mem_map.mpr ⟨_, ‹_›, rfl⟩
  have hev : (![v₀ a₀, v₁ a₁] : Fin 2 → K) = fun i ↦ fin2Nodes v₀ v₁ i (x i) := by
    ext i; fin_cases i <;> rfl
  rw [bivariateLagrange, hev, eval_cartesianLagrange_at_node (fin2Nodes_injOn hv₀ hv₁) _ hx]

/-- Coordinatewise degree bound
`(bivariateLagrange s₀ s₁ v₀ v₁ r).degreeOf i < ![s₀.card, s₁.card] i`
for all `i : Fin 2` when `s₀` and `s₁` are nonempty. -/
theorem degreeOf_bivariateLagrange_lt {K : Type*} [Field K] {ι₀ : Type u} {ι₁ : Type v}
    [DecidableEq ι₀] [DecidableEq ι₁] {s₀ : Finset ι₀} {s₁ : Finset ι₁}
    {v₀ : ι₀ → K} {v₁ : ι₁ → K} (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁)
    (r : ι₀ → ι₁ → K) (hs₀ : s₀.Nonempty) (hs₁ : s₁.Nonempty) (i : Fin 2) :
    (bivariateLagrange s₀ s₁ v₀ v₁ r).degreeOf i < ![s₀.card, s₁.card] i := by
  have hS : (fin2Grid s₀ s₁ i).Nonempty := by fin_cases i <;> exact Finset.map_nonempty.mpr ‹_›
  have hlt := degreeOf_cartesianLagrange_lt (fin2Grid s₀ s₁) (fin2Nodes v₀ v₁)
    (fun x ↦ r (x 0).down (x 1).down) (fin2Nodes_injOn hv₀ hv₁) hS
  fin_cases i <;> simpa [bivariateLagrange, fin2Grid] using hlt

/-- Degree bound in variable `0` for `PaperLib.MvPolynomial.bivariateLagrange` when `s₀` is
nonempty. -/
theorem degreeOf_bivariateLagrange_zero_lt {K : Type*} [Field K] {ι₀ : Type u} {ι₁ : Type v}
    [DecidableEq ι₀] [DecidableEq ι₁] {s₀ : Finset ι₀} {s₁ : Finset ι₁}
    {v₀ : ι₀ → K} {v₁ : ι₁ → K} (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁)
    (r : ι₀ → ι₁ → K) (hs₀ : s₀.Nonempty) :
    (bivariateLagrange s₀ s₁ v₀ v₁ r).degreeOf 0 < s₀.card := by
  simpa [bivariateLagrange, fin2Grid] using degreeOf_cartesianLagrange_lt (fin2Grid s₀ s₁)
    (fin2Nodes v₀ v₁) (fun x ↦ r (x 0).down (x 1).down) (fin2Nodes_injOn hv₀ hv₁) (i := 0)
    (Finset.map_nonempty.mpr hs₀)

/-- Degree bound in variable `1` for `PaperLib.MvPolynomial.bivariateLagrange` when `s₁` is
nonempty. -/
theorem degreeOf_bivariateLagrange_one_lt {K : Type*} [Field K] {ι₀ : Type u} {ι₁ : Type v}
    [DecidableEq ι₀] [DecidableEq ι₁] {s₀ : Finset ι₀} {s₁ : Finset ι₁}
    {v₀ : ι₀ → K} {v₁ : ι₁ → K} (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁)
    (r : ι₀ → ι₁ → K) (hs₁ : s₁.Nonempty) :
    (bivariateLagrange s₀ s₁ v₀ v₁ r).degreeOf 1 < s₁.card := by
  simpa [bivariateLagrange, fin2Grid] using degreeOf_cartesianLagrange_lt (fin2Grid s₀ s₁)
    (fin2Nodes v₀ v₁) (fun x ↦ r (x 0).down (x 1).down) (fin2Nodes_injOn hv₀ hv₁) (i := 1)
    (Finset.map_nonempty.mpr hs₁)

/-- Uniqueness of bivariate polynomials with individual degrees `< s₀.card` and `< s₁.card`
determined by their values on a rectangular grid `s₀ ×ˢ s₁`. -/
theorem eq_of_degreeOf_lt_of_eval_fin2_eq {K : Type*} [Field K] {ι₀ : Type u} {ι₁ : Type v}
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {v₀ : ι₀ → K} {v₁ : ι₁ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) {P Q : MvPolynomial (Fin 2) K}
    (hP₀ : P.degreeOf 0 < s₀.card) (hP₁ : P.degreeOf 1 < s₁.card)
    (hQ₀ : Q.degreeOf 0 < s₀.card) (hQ₁ : Q.degreeOf 1 < s₁.card)
    (heval : ∀ a₀ ∈ s₀, ∀ a₁ ∈ s₁, P.eval ![v₀ a₀, v₁ a₁] = Q.eval ![v₀ a₀, v₁ a₁]) :
    P = Q := by
  refine eq_of_degreeOf_lt_of_eval_pi_eq (fin2Grid s₀ s₁) (fin2Nodes v₀ v₁)
    (fin2Nodes_injOn hv₀ hv₁) (fun i ↦ by fin_cases i <;> simpa [fin2Grid])
    (fun i ↦ by fin_cases i <;> simpa [fin2Grid]) fun x hx ↦ ?_
  rcases Finset.mem_map.mp (hx 0) with ⟨a₀, ha₀, ha₀_eq⟩
  rcases Finset.mem_map.mp (hx 1) with ⟨a₁, ha₁, ha₁_eq⟩
  have hvec : (fun i : Fin 2 ↦ fin2Nodes v₀ v₁ i (x i)) = ![v₀ (x 0).down, v₁ (x 1).down] := by
    ext i; fin_cases i <;> rfl
  rw [hvec]
  exact heval (x 0).down (congrArg ULift.down ha₀_eq ▸ ha₀)
    (x 1).down (congrArg ULift.down ha₁_eq ▸ ha₁)

/-- Canonical bivariate Lagrange representation of any polynomial `P : MvPolynomial (Fin 2) K`
with `P.degreeOf 0 < s₀.card` and `P.degreeOf 1 < s₁.card`. -/
theorem eq_bivariateLagrange {K : Type*} [Field K] {ι₀ : Type u} {ι₁ : Type v}
    [DecidableEq ι₀] [DecidableEq ι₁] {s₀ : Finset ι₀} {s₁ : Finset ι₁}
    {v₀ : ι₀ → K} {v₁ : ι₁ → K} (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁)
    {P : MvPolynomial (Fin 2) K} (hP₀ : P.degreeOf 0 < s₀.card) (hP₁ : P.degreeOf 1 < s₁.card) :
    P = bivariateLagrange s₀ s₁ v₀ v₁ fun a₀ a₁ ↦ P.eval ![v₀ a₀, v₁ a₁] := by
  refine eq_of_degreeOf_lt_of_eval_fin2_eq hv₀ hv₁ hP₀ hP₁
    (degreeOf_bivariateLagrange_zero_lt hv₀ hv₁ _ (Finset.card_pos.mp (Nat.zero_lt_of_lt hP₀)))
    (degreeOf_bivariateLagrange_one_lt hv₀ hv₁ _ (Finset.card_pos.mp (Nat.zero_lt_of_lt hP₁)))
    fun a₀ ha₀ a₁ ha₁ ↦ ?_
  rw [eval_bivariateLagrange_at_node hv₀ hv₁ _ ha₀ ha₁]

end Bivariate

section Trivariate

universe u v w

private def fin3Type (ι₀ : Type u) (ι₁ : Type v) (ι₂ : Type w) : Fin 3 → Type (max u v w)
  | ⟨0, _⟩ => ULift.{max v w} ι₀
  | ⟨1, _⟩ => ULift.{max u w} ι₁
  | ⟨2, _⟩ => ULift.{max u v} ι₂

private instance instDecidableEqFin3Type {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w}
    [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂] : ∀ i : Fin 3,
    DecidableEq (fin3Type ι₀ ι₁ ι₂ i)
  | ⟨0, _⟩ => instDecidableEqULift
  | ⟨1, _⟩ => instDecidableEqULift
  | ⟨2, _⟩ => instDecidableEqULift

private def fin3Grid {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w}
    (s₀ : Finset ι₀) (s₁ : Finset ι₁) (s₂ : Finset ι₂) :
    ∀ i : Fin 3, Finset (fin3Type ι₀ ι₁ ι₂ i)
  | ⟨0, _⟩ => s₀.map ⟨ULift.up, ULift.up_injective⟩
  | ⟨1, _⟩ => s₁.map ⟨ULift.up, ULift.up_injective⟩
  | ⟨2, _⟩ => s₂.map ⟨ULift.up, ULift.up_injective⟩

private def fin3Nodes {K : Type*} {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w}
    (v₀ : ι₀ → K) (v₁ : ι₁ → K) (v₂ : ι₂ → K) : ∀ i : Fin 3, fin3Type ι₀ ι₁ ι₂ i → K
  | ⟨0, _⟩, x => v₀ x.down
  | ⟨1, _⟩, x => v₁ x.down
  | ⟨2, _⟩, x => v₂ x.down

private lemma fin3Nodes_injOn {K : Type*} {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w}
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂) (i : Fin 3) :
    Set.InjOn (fin3Nodes v₀ v₁ v₂ i) (fin3Grid s₀ s₁ s₂ i) := by
  fin_cases i
  · exact injOn_ulift_map hv₀
  · exact injOn_ulift_map hv₁
  · exact injOn_ulift_map hv₂

/-- Three-variable tensor-product Lagrange interpolant in `MvPolynomial (Fin 3) K` on a finite
box grid `s₀ ×ˢ s₁ ×ˢ s₂` with nodes `(v₀ a₀, v₁ a₁, v₂ a₂)` and values `r a₀ a₁ a₂`. -/
noncomputable def trivariateLagrange {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    (s₀ : Finset ι₀) (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (v₀ : ι₀ → K) (v₁ : ι₁ → K) (v₂ : ι₂ → K) (r : ι₀ → ι₁ → ι₂ → K) : MvPolynomial (Fin 3) K :=
  cartesianLagrange (fin3Grid s₀ s₁ s₂) (fin3Nodes v₀ v₁ v₂)
    fun x ↦ r (x 0).down (x 1).down (x 2).down

/-- Evaluation of `PaperLib.MvPolynomial.trivariateLagrange` at `(v₀ a₀, v₁ a₁, v₂ a₂)` for
`a₀ ∈ s₀`, `a₁ ∈ s₁`, `a₂ ∈ s₂` recovers `r a₀ a₁ a₂`. -/
@[simp]
theorem eval_trivariateLagrange_at_node {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂)
    (r : ι₀ → ι₁ → ι₂ → K) {a₀ : ι₀} {a₁ : ι₁} {a₂ : ι₂}
    (ha₀ : a₀ ∈ s₀) (ha₁ : a₁ ∈ s₁) (ha₂ : a₂ ∈ s₂) :
    (trivariateLagrange s₀ s₁ s₂ v₀ v₁ v₂ r).eval ![v₀ a₀, v₁ a₁, v₂ a₂] = r a₀ a₁ a₂ := by
  let x : ∀ i : Fin 3, fin3Type ι₀ ι₁ ι₂ i
    | ⟨0, _⟩ => ULift.up a₀
    | ⟨1, _⟩ => ULift.up a₁
    | ⟨2, _⟩ => ULift.up a₂
  have hx : ∀ i : Fin 3, x i ∈ fin3Grid s₀ s₁ s₂ i := fun i ↦ by
    fin_cases i <;> exact Finset.mem_map.mpr ⟨_, ‹_›, rfl⟩
  have hev : (![v₀ a₀, v₁ a₁, v₂ a₂] : Fin 3 → K) = fun i ↦ fin3Nodes v₀ v₁ v₂ i (x i) := by
    ext i; fin_cases i <;> rfl
  rw [trivariateLagrange, hev, eval_cartesianLagrange_at_node (fin3Nodes_injOn hv₀ hv₁ hv₂) _ hx]

/-- Coordinatewise degree bound
`(trivariateLagrange s₀ s₁ s₂ v₀ v₁ v₂ r).degreeOf i < ![s₀.card, s₁.card, s₂.card] i`
for all `i : Fin 3` when `s₀`, `s₁`, and `s₂` are nonempty. -/
theorem degreeOf_trivariateLagrange_lt {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂)
    (r : ι₀ → ι₁ → ι₂ → K) (hs₀ : s₀.Nonempty) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (i : Fin 3) :
    (trivariateLagrange s₀ s₁ s₂ v₀ v₁ v₂ r).degreeOf i < ![s₀.card, s₁.card, s₂.card] i := by
  have hS : (fin3Grid s₀ s₁ s₂ i).Nonempty := by fin_cases i <;> exact Finset.map_nonempty.mpr ‹_›
  have hlt := degreeOf_cartesianLagrange_lt (fin3Grid s₀ s₁ s₂) (fin3Nodes v₀ v₁ v₂)
    (fun x ↦ r (x 0).down (x 1).down (x 2).down) (fin3Nodes_injOn hv₀ hv₁ hv₂) hS
  fin_cases i <;> simpa [trivariateLagrange, fin3Grid] using hlt

/-- Degree bound in variable `0` for `PaperLib.MvPolynomial.trivariateLagrange` when `s₀` is
nonempty. -/
theorem degreeOf_trivariateLagrange_zero_lt {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂)
    (r : ι₀ → ι₁ → ι₂ → K) (hs₀ : s₀.Nonempty) :
    (trivariateLagrange s₀ s₁ s₂ v₀ v₁ v₂ r).degreeOf 0 < s₀.card := by
  simpa [trivariateLagrange, fin3Grid] using degreeOf_cartesianLagrange_lt (fin3Grid s₀ s₁ s₂)
    (fin3Nodes v₀ v₁ v₂) (fun x ↦ r (x 0).down (x 1).down (x 2).down)
    (fin3Nodes_injOn hv₀ hv₁ hv₂) (i := 0) (Finset.map_nonempty.mpr hs₀)

/-- Degree bound in variable `1` for `PaperLib.MvPolynomial.trivariateLagrange` when `s₁` is
nonempty. -/
theorem degreeOf_trivariateLagrange_one_lt {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂)
    (r : ι₀ → ι₁ → ι₂ → K) (hs₁ : s₁.Nonempty) :
    (trivariateLagrange s₀ s₁ s₂ v₀ v₁ v₂ r).degreeOf 1 < s₁.card := by
  simpa [trivariateLagrange, fin3Grid] using degreeOf_cartesianLagrange_lt (fin3Grid s₀ s₁ s₂)
    (fin3Nodes v₀ v₁ v₂) (fun x ↦ r (x 0).down (x 1).down (x 2).down)
    (fin3Nodes_injOn hv₀ hv₁ hv₂) (i := 1) (Finset.map_nonempty.mpr hs₁)

/-- Degree bound in variable `2` for `PaperLib.MvPolynomial.trivariateLagrange` when `s₂` is
nonempty. -/
theorem degreeOf_trivariateLagrange_two_lt {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂)
    (r : ι₀ → ι₁ → ι₂ → K) (hs₂ : s₂.Nonempty) :
    (trivariateLagrange s₀ s₁ s₂ v₀ v₁ v₂ r).degreeOf 2 < s₂.card := by
  simpa [trivariateLagrange, fin3Grid] using degreeOf_cartesianLagrange_lt (fin3Grid s₀ s₁ s₂)
    (fin3Nodes v₀ v₁ v₂) (fun x ↦ r (x 0).down (x 1).down (x 2).down)
    (fin3Nodes_injOn hv₀ hv₁ hv₂) (i := 2) (Finset.map_nonempty.mpr hs₂)

/-- Uniqueness of trivariate polynomials with individual degrees `< s₀.card`, `< s₁.card`, and
`< s₂.card` determined by their values on a box grid `s₀ ×ˢ s₁ ×ˢ s₂`. -/
theorem eq_of_degreeOf_lt_of_eval_fin3_eq {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w}
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂)
    {P Q : MvPolynomial (Fin 3) K} (hP₀ : P.degreeOf 0 < s₀.card) (hP₁ : P.degreeOf 1 < s₁.card)
    (hP₂ : P.degreeOf 2 < s₂.card) (hQ₀ : Q.degreeOf 0 < s₀.card) (hQ₁ : Q.degreeOf 1 < s₁.card)
    (hQ₂ : Q.degreeOf 2 < s₂.card)
    (heval : ∀ a₀ ∈ s₀, ∀ a₁ ∈ s₁, ∀ a₂ ∈ s₂,
      P.eval ![v₀ a₀, v₁ a₁, v₂ a₂] = Q.eval ![v₀ a₀, v₁ a₁, v₂ a₂]) :
    P = Q := by
  refine eq_of_degreeOf_lt_of_eval_pi_eq (fin3Grid s₀ s₁ s₂) (fin3Nodes v₀ v₁ v₂)
    (fin3Nodes_injOn hv₀ hv₁ hv₂) (fun i ↦ by fin_cases i <;> simpa [fin3Grid])
    (fun i ↦ by fin_cases i <;> simpa [fin3Grid]) fun x hx ↦ ?_
  rcases Finset.mem_map.mp (hx 0) with ⟨a₀, ha₀, ha₀_eq⟩
  rcases Finset.mem_map.mp (hx 1) with ⟨a₁, ha₁, ha₁_eq⟩
  rcases Finset.mem_map.mp (hx 2) with ⟨a₂, ha₂, ha₂_eq⟩
  have hvec : (fun i : Fin 3 ↦ fin3Nodes v₀ v₁ v₂ i (x i)) =
      ![v₀ (x 0).down, v₁ (x 1).down, v₂ (x 2).down] := by
    ext i; fin_cases i <;> rfl
  rw [hvec]
  exact heval (x 0).down (congrArg ULift.down ha₀_eq ▸ ha₀)
    (x 1).down (congrArg ULift.down ha₁_eq ▸ ha₁)
    (x 2).down (congrArg ULift.down ha₂_eq ▸ ha₂)

/-- Canonical trivariate Lagrange representation of any polynomial `P : MvPolynomial (Fin 3) K`
with `P.degreeOf 0 < s₀.card`, `P.degreeOf 1 < s₁.card`, and `P.degreeOf 2 < s₂.card`. -/
theorem eq_trivariateLagrange {K : Type*} [Field K]
    {ι₀ : Type u} {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {s₀ : Finset ι₀} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {v₀ : ι₀ → K} {v₁ : ι₁ → K} {v₂ : ι₂ → K}
    (hv₀ : Set.InjOn v₀ s₀) (hv₁ : Set.InjOn v₁ s₁) (hv₂ : Set.InjOn v₂ s₂)
    {P : MvPolynomial (Fin 3) K} (hP₀ : P.degreeOf 0 < s₀.card) (hP₁ : P.degreeOf 1 < s₁.card)
    (hP₂ : P.degreeOf 2 < s₂.card) :
    P = trivariateLagrange s₀ s₁ s₂ v₀ v₁ v₂ fun a₀ a₁ a₂ ↦ P.eval ![v₀ a₀, v₁ a₁, v₂ a₂] := by
  refine eq_of_degreeOf_lt_of_eval_fin3_eq hv₀ hv₁ hv₂ hP₀ hP₁ hP₂
    (degreeOf_trivariateLagrange_zero_lt hv₀ hv₁ hv₂ _
      (Finset.card_pos.mp (Nat.zero_lt_of_lt hP₀)))
    (degreeOf_trivariateLagrange_one_lt hv₀ hv₁ hv₂ _
      (Finset.card_pos.mp (Nat.zero_lt_of_lt hP₁)))
    (degreeOf_trivariateLagrange_two_lt hv₀ hv₁ hv₂ _
      (Finset.card_pos.mp (Nat.zero_lt_of_lt hP₂)))
    fun a₀ ha₀ a₁ ha₁ a₂ ha₂ ↦ ?_
  rw [eval_trivariateLagrange_at_node hv₀ hv₁ hv₂ _ ha₀ ha₁ ha₂]

end Trivariate

section Examples

example :
    (bivariateLagrange ({0, 1} : Finset ℚ) ({0, 2} : Finset ℚ) id id
      fun a₀ a₁ ↦ a₀ * a₁ + 1) = X 0 * X 1 + 1 := by
  have hinj0 : Set.InjOn (id : ℚ → ℚ) ({0, 1} : Finset ℚ) := fun _ _ _ _ h ↦ h
  have hinj1 : Set.InjOn (id : ℚ → ℚ) ({0, 2} : Finset ℚ) := fun _ _ _ _ h ↦ h
  have hdeg0 : ((X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℚ)).degreeOf 0 <
      ({0, 1} : Finset ℚ).card := by
    have h0 : (X (0 : Fin 2) * X 1 + 1 : MvPolynomial (Fin 2) ℚ).degreeOf 0 ≤ 1 := by
      refine (degreeOf_add_le 0 _ _).trans ?_
      rw [degreeOf_one]
      exact max_le ((degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_X, degreeOf_X]; decide))
        (Nat.zero_le _)
    exact h0.trans_lt (by decide)
  have hdeg1 : ((X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℚ)).degreeOf 1 <
      ({0, 2} : Finset ℚ).card := by
    have h1 : (X (0 : Fin 2) * X 1 + 1 : MvPolynomial (Fin 2) ℚ).degreeOf 1 ≤ 1 := by
      refine (degreeOf_add_le 1 _ _).trans ?_
      rw [degreeOf_one]
      exact max_le ((degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_X, degreeOf_X]; decide))
        (Nat.zero_le _)
    exact h1.trans_lt (by decide)
  symm
  refine (eq_bivariateLagrange hinj0 hinj1 hdeg0 hdeg1).trans ?_
  congr 1
  funext a₀ a₁
  simp

example :
    (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) ≠
      bivariateLagrange ({0, 1} : Finset ℚ) ({0, 1} : Finset ℚ) id id
        fun a₀ _ ↦ a₀ ^ 2 := by
  intro heq
  have hinj : Set.InjOn (id : ℚ → ℚ) ({0, 1} : Finset ℚ) := fun _ _ _ _ h ↦ h
  have hlt : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).degreeOf 0 <
      ({0, 1} : Finset ℚ).card := by
    rw [heq]
    exact degreeOf_bivariateLagrange_zero_lt hinj hinj _ ⟨0, by simp⟩
  have hdeg : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).degreeOf 0 = 2 := by
    rw [X_pow_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero, Finsupp.single_eq_same]
  rw [hdeg] at hlt
  revert hlt
  decide

end Examples

end PaperLib.MvPolynomial
