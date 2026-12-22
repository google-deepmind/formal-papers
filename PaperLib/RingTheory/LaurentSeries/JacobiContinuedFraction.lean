/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.RingTheory.PowerSeries.Sqrt

/-!
# Jacobi Continued Fractions, Bordered Hankel Determinants, and Discrete Toda Systems

Algebraic theory over commutative rings and fields linking formal power-series J-fractions
(viewed as Laurent series in `z⁻¹` via the substitution `X = z⁻¹`), monic three-term orthogonal
polynomials, ordinary and bordered Hankel determinants, and genus-$1$ quadratic-irrationality
J-fractions from discrete Toda recursions.

## Main definitions

* `PaperLib.Matrix.borderedHankel`, `PaperLib.Matrix.borderedHankelDet`: bordered Hankel
  matrices and `Δₙ^*`.
* `PaperLib.PowerSeries.momentSeries`, `PaperLib.PowerSeries.jacobiPoly`,
  `PaperLib.PowerSeries.IsJacobiFraction`: moment series, Jacobi polynomials, and J-fraction
  recurrences.
* `PaperLib.PowerSeries.jacobiQuarticRadicand`, `PaperLib.PowerSeries.jacobiQuarticSqrt`,
  `PaperLib.PowerSeries.IsDiscreteToda`, `PaperLib.PowerSeries.discreteTodaTail`: quartic
  square roots, discrete Toda recursions, and tail power series.

## Main results

* `PaperLib.PowerSeries.sum_coeff_jacobiPoly_mul_eq`,
  `PaperLib.PowerSeries.det_hankel_succ_eq_mul_prod`,
  `PaperLib.PowerSeries.jacobi_d_eq_det_hankel_ratio`,
  `PaperLib.PowerSeries.jacobi_v_eq_borderedHankelDet_sub`: Stieltjes--Heine orthogonality and
  Hankel / bordered-Hankel formulas.
* `PaperLib.PowerSeries.discreteToda_invariant`,
  `PaperLib.PowerSeries.isJacobiFraction_discreteTodaTail`,
  `PaperLib.PowerSeries.discreteToda_d_eq_det_hankel_ratio`,
  `PaperLib.PowerSeries.discreteToda_v_eq_borderedHankelDet_sub`: discrete Toda invariant
  conservation and quadratic-irrationality J-fraction realization.

## References

* A. Bultheel, *Laurent Series and their Padé Approximations*, Operator Theory: Advances and
  Applications, vol. 27, Birkhäuser, Basel, 1987, `doi:10.1007/978-3-0348-9306-0`,
  `ISBN 978-3-7643-1940-3`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge Studies in Advanced Mathematics,
  vol. 62, Cambridge University Press, 1999, `doi:10.1017/cbo9780511609589`,
  `ISBN 978-0-521-56069-6`.
* C. Pommerenke, *On the Hankel determinants of univalent functions*, Mathematika **14** (1967),
  no. 1, 108–112, `doi:10.1112/s002557930000807x`.
* E. Date, M. Jimbo, M. Kashiwara, and T. Miwa, *Transformation groups for soliton equations*,
  Physica D: Nonlinear Phenomena **4** (1982), no. 3, 343–365, `doi:10.1016/0167-2789(82)90041-0`.
* Andrew N. W. Hone, *Casting light on shadow Somos sequences*, arXiv:2111.10905 (2021) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

/-! ### 1. Bordered Hankel Matrices and Determinants -/

section BorderedHankel

open _root_.Matrix

namespace PaperLib.Matrix

/-- The `n × n` bordered Hankel matrix: columns `< n - 1` match `PaperLib.Matrix.hankel`, and
column `n - 1` has entries `s (i + n)`. -/
def borderedHankel (n : ℕ) {R : Type*} (s : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ s (if j.val + 1 = n then i.val + j.val + 1 else i.val + j.val)

/-- Definitional expansion of `PaperLib.Matrix.borderedHankel`. -/
theorem borderedHankel_def (n : ℕ) {R : Type*} (s : ℕ → R) :
    borderedHankel n s =
      Matrix.of fun i j ↦
        s (if j.val + 1 = n then i.val + j.val + 1 else i.val + j.val) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.borderedHankel`. -/
@[simp, grind =]
theorem borderedHankel_apply (n : ℕ) {R : Type*} (s : ℕ → R) (i j : Fin n) :
    borderedHankel n s i j =
      s (if j.val + 1 = n then i.val + j.val + 1 else i.val + j.val) := by
  rfl

/-- Evaluation of `PaperLib.Matrix.borderedHankel` strictly to the left of the last column. -/
theorem borderedHankel_apply_of_lt {n : ℕ} {R : Type*} (s : ℕ → R) (i j : Fin n)
    (hj : j.val + 1 < n) : borderedHankel n s i j = s (i.val + j.val) := by
  rw [borderedHankel_apply]
  split_ifs with h
  · exact absurd h (Nat.ne_of_lt hj)
  · rfl

/-- Evaluation of the last column of `PaperLib.Matrix.borderedHankel` for size `m + 1`. -/
theorem borderedHankel_apply_last {m : ℕ} {R : Type*} (s : ℕ → R) (i : Fin (m + 1)) :
    borderedHankel (m + 1) s i (Fin.last m) = s (i.val + m + 1) := by
  simp [borderedHankel_apply]

/-- Sequences agreeing on `Set.Iio (2 * n)` define the same bordered Hankel matrix. -/
theorem borderedHankel_eq_of_eqOn {n : ℕ} {R : Type*} {s₁ s₂ : ℕ → R}
    (h : Set.EqOn s₁ s₂ (Set.Iio (2 * n))) : borderedHankel n s₁ = borderedHankel n s₂ := by
  ext i j
  rw [borderedHankel_apply, borderedHankel_apply]
  refine h ?_
  simp only [Set.mem_Iio]
  split_ifs <;> omega

/-- Mapping entries along `f : R →+* S` commutes with `PaperLib.Matrix.borderedHankel`. -/
theorem map_borderedHankel {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ)
    (s : ℕ → R) : f.mapMatrix (borderedHankel n s) = borderedHankel n (f ∘ s) := by
  ext i j
  simp [borderedHankel_apply]

/-- The `n × n` bordered Hankel determinant `Δₙ^*`, with `Δ₀^* = 0`. -/
def borderedHankelDet (n : ℕ) {R : Type*} [CommRing R] (s : ℕ → R) : R :=
  if n = 0 then 0 else (borderedHankel n s).det

/-- Definitional expansion of `PaperLib.Matrix.borderedHankelDet`. -/
theorem borderedHankelDet_def (n : ℕ) {R : Type*} [CommRing R] (s : ℕ → R) :
    borderedHankelDet n s = if n = 0 then 0 else (borderedHankel n s).det := by
  rfl

/-- Base case `Δ₀^* = 0` of `PaperLib.Matrix.borderedHankelDet`. -/
@[simp, grind =]
theorem borderedHankelDet_zero {R : Type*} [CommRing R] (s : ℕ → R) :
    borderedHankelDet 0 s = 0 := by
  rw [borderedHankelDet_def]
  simp

/-- For `n + 1`, `borderedHankelDet (n + 1) s = (borderedHankel (n + 1) s).det`. -/
theorem borderedHankelDet_succ (n : ℕ) {R : Type*} [CommRing R] (s : ℕ → R) :
    borderedHankelDet (n + 1) s = (borderedHankel (n + 1) s).det := by
  rw [borderedHankelDet_def]
  simp

/-- The `1 × 1` bordered Hankel determinant equals `s 1`. -/
@[simp, grind =]
theorem borderedHankelDet_one {R : Type*} [CommRing R] (s : ℕ → R) :
    borderedHankelDet 1 s = s 1 := by
  rw [borderedHankelDet_def]
  simp [Matrix.det_unique, borderedHankel_apply]

/-- The `2 × 2` bordered Hankel determinant equals `s 0 * s 3 - s 1 * s 2`. -/
theorem borderedHankelDet_two {R : Type*} [CommRing R] (s : ℕ → R) :
    borderedHankelDet 2 s = s 0 * s 3 - s 1 * s 2 := by
  rw [borderedHankelDet_succ 1 s, Matrix.det_fin_two]
  simp [borderedHankel_apply]
  ring

/-- Mapping along `f : R →+* S` commutes with `PaperLib.Matrix.borderedHankelDet`. -/
theorem map_borderedHankelDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (s : ℕ → R) : f (borderedHankelDet n s) = borderedHankelDet n (f ∘ s) := by
  cases n with
  | zero => simp
  | succ _ =>
    rw [borderedHankelDet_succ, borderedHankelDet_succ, RingHom.map_det, map_borderedHankel]

/-- Sequences agreeing on `Set.Iio (2 * n)` have the same bordered Hankel determinant. -/
theorem borderedHankelDet_eq_of_eqOn {n : ℕ} {R : Type*} [CommRing R] {s₁ s₂ : ℕ → R}
    (h : Set.EqOn s₁ s₂ (Set.Iio (2 * n))) : borderedHankelDet n s₁ = borderedHankelDet n s₂ := by
  cases n with
  | zero => simp
  | succ _ => rw [borderedHankelDet_succ, borderedHankelDet_succ, borderedHankel_eq_of_eqOn h]

/-- Constant scalar multiplication scales `PaperLib.Matrix.borderedHankelDet n s` by `c ^ n`. -/
theorem borderedHankelDet_const_mul (n : ℕ) {R : Type*} [CommRing R] (c : R) (s : ℕ → R) :
    borderedHankelDet n (fun k ↦ c * s k) = c ^ n * borderedHankelDet n s := by
  cases n with
  | zero => simp
  | succ m =>
    have h : borderedHankel (m + 1) (fun k ↦ c * s k) = c • borderedHankel (m + 1) s := by
      ext i j
      simp [borderedHankel_apply]
    rw [borderedHankelDet_succ, borderedHankelDet_succ, h, Matrix.det_smul, Fintype.card_fin]

end PaperLib.Matrix

end BorderedHankel

/-! ### 2. Moment Series, Jacobi Orthogonal Polynomials, and Stieltjes--Heine Theorem -/

section StieltjesHeine

open _root_.PowerSeries
open PaperLib.Matrix
  (borderedHankel borderedHankelDet borderedHankelDet_succ borderedHankelDet_zero
    borderedHankel_apply_last borderedHankel_apply_of_lt)

namespace PaperLib.PowerSeries

/-- The moment generating series `G(X) = ∑ j ≥ 0, s j * X ^ (j + 1)`. -/
def momentSeries {R : Type*} [Semiring R] (s : ℕ → R) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun k ↦ if k = 0 then 0 else s (k - 1)

/-- Definitional expansion of `PaperLib.PowerSeries.momentSeries`. -/
theorem momentSeries_def {R : Type*} [Semiring R] (s : ℕ → R) :
    momentSeries s = _root_.PowerSeries.mk fun k ↦ if k = 0 then 0 else s (k - 1) := by
  rfl

/-- The degree-`0` coefficient of `PaperLib.PowerSeries.momentSeries s` is `0`. -/
@[simp, grind =]
theorem coeff_zero_momentSeries {R : Type*} [Semiring R] (s : ℕ → R) :
    coeff 0 (momentSeries s) = 0 := by
  rw [momentSeries_def, coeff_mk]
  simp

/-- The constant coefficient of `PaperLib.PowerSeries.momentSeries s` is `0`. -/
@[simp, grind =]
theorem constantCoeff_momentSeries {R : Type*} [Semiring R] (s : ℕ → R) :
    constantCoeff (momentSeries s) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_momentSeries]

/-- The degree-`(n + 1)` coefficient of `PaperLib.PowerSeries.momentSeries s` is `s n`. -/
@[simp, grind =]
theorem coeff_succ_momentSeries {R : Type*} [Semiring R] (s : ℕ → R) (n : ℕ) :
    coeff (n + 1) (momentSeries s) = s n := by
  rw [momentSeries_def, coeff_mk]
  simp

/-- Factorization `momentSeries s = X * PowerSeries.mk s`. -/
theorem momentSeries_eq_X_mul {R : Type*} [Semiring R] (s : ℕ → R) :
    momentSeries s = X * _root_.PowerSeries.mk s := by
  ext n
  cases n with
  | zero => simp
  | succ _ => simp [coeff_succ_X_mul]

/-- Mapping along `f : R →+* S` commutes with `PaperLib.PowerSeries.momentSeries`. -/
theorem map_momentSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (s : ℕ → R) :
    map f (momentSeries s) = momentSeries (f ∘ s) := by
  ext n
  cases n with
  | zero => simp [coeff_map]
  | succ _ => simp [coeff_map]

/-- Monic three-term Jacobi orthogonal polynomials `jacobiPoly v d n`.
Following the 1-based indexing convention, `v 0`, `d 0`, and `d 1` are unused. -/
def jacobiPoly {R : Type*} [CommRing R] (v d : ℕ → R) : ℕ → Polynomial R
  | 0 => 1
  | 1 => Polynomial.X + Polynomial.C (v 1)
  | n + 2 => (Polynomial.X + Polynomial.C (v (n + 2))) * jacobiPoly v d (n + 1) -
      Polynomial.C (d (n + 2)) * jacobiPoly v d n

/-- Definitional expansion of `PaperLib.PowerSeries.jacobiPoly`. -/
theorem jacobiPoly_def {R : Type*} [CommRing R] (v d : ℕ → R) (n : ℕ) :
    jacobiPoly v d n = match n with
      | 0 => 1
      | 1 => Polynomial.X + Polynomial.C (v 1)
      | m + 2 => (Polynomial.X + Polynomial.C (v (m + 2))) * jacobiPoly v d (m + 1) -
          Polynomial.C (d (m + 2)) * jacobiPoly v d m := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base case `n = 0` of `PaperLib.PowerSeries.jacobiPoly`. -/
@[simp, grind =]
theorem jacobiPoly_zero {R : Type*} [CommRing R] (v d : ℕ → R) : jacobiPoly v d 0 = 1 := by
  rfl

/-- Base case `n = 1` of `PaperLib.PowerSeries.jacobiPoly`. -/
@[simp, grind =]
theorem jacobiPoly_one {R : Type*} [CommRing R] (v d : ℕ → R) :
    jacobiPoly v d 1 = Polynomial.X + Polynomial.C (v 1) := by
  rfl

/-- Three-term recurrence step of `PaperLib.PowerSeries.jacobiPoly`. -/
@[simp, grind =]
theorem jacobiPoly_add_two {R : Type*} [CommRing R] (v d : ℕ → R) (n : ℕ) :
    jacobiPoly v d (n + 2) = (Polynomial.X + Polynomial.C (v (n + 2))) * jacobiPoly v d (n + 1) -
      Polynomial.C (d (n + 2)) * jacobiPoly v d n := by
  rfl

private theorem monic_and_natDegree_jacobiPoly {R : Type*} [CommRing R] [Nontrivial R]
    (v d : ℕ → R) (n : ℕ) : (jacobiPoly v d n).Monic ∧ (jacobiPoly v d n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | one => exact ⟨Polynomial.monic_X_add_C (v 1), Polynomial.natDegree_X_add_C (v 1)⟩
  | more m _ ih1 =>
    have hm1 := (Polynomial.monic_X_add_C (v (m + 2))).mul ih1.1
    have hd1 : ((Polynomial.X + Polynomial.C (v (m + 2))) * jacobiPoly v d (m + 1)).natDegree =
        m + 2 := by
      rw [(Polynomial.monic_X_add_C _).natDegree_mul ih1.1,
        Polynomial.natDegree_X_add_C, ih1.2, add_comm]
    have hd0 : (Polynomial.C (d (m + 2)) * jacobiPoly v d m).natDegree <
        ((Polynomial.X + Polynomial.C (v (m + 2))) * jacobiPoly v d (m + 1)).natDegree := by
      rw [hd1]
      exact (Polynomial.natDegree_C_mul_le (d (m + 2)) _).trans_lt (by omega)
    exact ⟨hm1.sub_of_left (Polynomial.degree_lt_degree hd0),
      (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hd0).trans hd1⟩

/-- Every `PaperLib.PowerSeries.jacobiPoly v d n` is monic. -/
theorem monic_jacobiPoly {R : Type*} [CommRing R] (v d : ℕ → R) (n : ℕ) :
    (jacobiPoly v d n).Monic := by
  nontriviality R
  exact (monic_and_natDegree_jacobiPoly v d n).1

/-- Over a nontrivial commutative ring, `jacobiPoly v d n` has `natDegree = n`. -/
@[simp, grind =]
theorem natDegree_jacobiPoly {R : Type*} [CommRing R] [Nontrivial R] (v d : ℕ → R) (n : ℕ) :
    (jacobiPoly v d n).natDegree = n :=
  (monic_and_natDegree_jacobiPoly v d n).2

/-- Upper degree bound `(jacobiPoly v d n).natDegree ≤ n`. -/
theorem natDegree_jacobiPoly_le {R : Type*} [CommRing R] (v d : ℕ → R) (n : ℕ) :
    (jacobiPoly v d n).natDegree ≤ n := by
  nontriviality R
  exact (natDegree_jacobiPoly v d n).le

/-- Leading coefficient `(jacobiPoly v d n).coeff n = 1`. -/
@[simp]
theorem coeff_self_jacobiPoly {R : Type*} [CommRing R] (v d : ℕ → R) (n : ℕ) :
    (jacobiPoly v d n).coeff n = 1 := by
  nontriviality R
  have h := (monic_jacobiPoly v d n).leadingCoeff
  rw [Polynomial.leadingCoeff, natDegree_jacobiPoly v d n] at h
  exact h

/-- Subleading coefficient `(jacobiPoly v d (n + 1)).coeff n = ∑ k ∈ range (n + 1), v (k + 1)`. -/
theorem coeff_jacobiPoly_succ {R : Type*} [CommRing R] (v d : ℕ → R) (n : ℕ) :
    (jacobiPoly v d (n + 1)).coeff n = ∑ k ∈ Finset.range (n + 1), v (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [jacobiPoly_add_two, Polynomial.coeff_sub, add_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      coeff_self_jacobiPoly, mul_one, Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_jacobiPoly_le v d m).trans_lt (Nat.lt_succ_self m)),
      mul_zero, sub_zero, ih, Finset.sum_range_succ (fun k ↦ v (k + 1)) (m + 1)]

/-- Subleading coefficient `(jacobiPoly v d n).coeff (n - 1)` for `1 ≤ n`. -/
theorem coeff_sub_one_jacobiPoly {R : Type*} [CommRing R] (v d : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (jacobiPoly v d n).coeff (n - 1) = ∑ k ∈ Finset.range n, v (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using coeff_jacobiPoly_succ v d m

/-- Subleading difference `(jacobiPoly v d (n + 1)).coeff n - (jacobiPoly v d n).coeff (n - 1)`. -/
theorem coeff_jacobiPoly_succ_sub {R : Type*} [CommRing R] (v d : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (jacobiPoly v d (n + 1)).coeff n - (jacobiPoly v d n).coeff (n - 1) = v (n + 1) := by
  rw [coeff_jacobiPoly_succ, coeff_sub_one_jacobiPoly v d hn, Finset.sum_range_succ]
  ring

/-- J-fraction recurrence with parameters `(v, d)`.
Following the 1-based indexing convention, `v 0`, `d 0`, and `d 1` are unused. -/
def IsJacobiFraction {R : Type*} [CommRing R] (v d : ℕ → R) (r : ℕ → R⟦X⟧) : Prop :=
  (∀ n, coeff 0 (r n) = 0 ∧ coeff 1 (r n) = 1) ∧
    ∀ n, (1 + C (v (n + 1)) * X - C (d (n + 2)) * X * r (n + 1)) * r n = X

/-- Definitional expansion of `PaperLib.PowerSeries.IsJacobiFraction`. -/
theorem isJacobiFraction_def {R : Type*} [CommRing R] (v d : ℕ → R) (r : ℕ → R⟦X⟧) :
    IsJacobiFraction v d r = ((∀ n, coeff 0 (r n) = 0 ∧ coeff 1 (r n) = 1) ∧
      ∀ n, (1 + C (v (n + 1)) * X - C (d (n + 2)) * X * r (n + 1)) * r n = X) := by
  rfl

/-- Unfolding equivalence for `PaperLib.PowerSeries.IsJacobiFraction`. -/
theorem isJacobiFraction_iff {R : Type*} [CommRing R] {v d : ℕ → R} {r : ℕ → R⟦X⟧} :
    IsJacobiFraction v d r ↔ (∀ n, coeff 0 (r n) = 0 ∧ coeff 1 (r n) = 1) ∧
      ∀ n, (1 + C (v (n + 1)) * X - C (d (n + 2)) * X * r (n + 1)) * r n = X := by
  rw [isJacobiFraction_def]

/-- Degree-`0` normalization of each tail in a Jacobi continued fraction. -/
theorem IsJacobiFraction.coeff_zero {R : Type*} [CommRing R] {v d : ℕ → R} {r : ℕ → R⟦X⟧}
    (hr : IsJacobiFraction v d r) (n : ℕ) : coeff 0 (r n) = 0 :=
  ((isJacobiFraction_iff.mp hr).1 n).1

/-- Degree-`1` normalization of each tail in a Jacobi continued fraction. -/
theorem IsJacobiFraction.coeff_one {R : Type*} [CommRing R] {v d : ℕ → R} {r : ℕ → R⟦X⟧}
    (hr : IsJacobiFraction v d r) (n : ℕ) : coeff 1 (r n) = 1 :=
  ((isJacobiFraction_iff.mp hr).1 n).2

/-- Three-term continued-fraction identity at index `n`. -/
theorem IsJacobiFraction.recurrence {R : Type*} [CommRing R] {v d : ℕ → R} {r : ℕ → R⟦X⟧}
    (hr : IsJacobiFraction v d r) (n : ℕ) :
    (1 + C (v (n + 1)) * X - C (d (n + 2)) * X * r (n + 1)) * r n = X :=
  (isJacobiFraction_iff.mp hr).2 n

/-- Shifting a J-fraction tail sequence preserves `PaperLib.PowerSeries.IsJacobiFraction`. -/
theorem isJacobiFraction_shift {R : Type*} [CommRing R] {v d : ℕ → R} {r : ℕ → R⟦X⟧}
    (hr : IsJacobiFraction v d r) (m : ℕ) :
    IsJacobiFraction (fun k ↦ v (m + k)) (fun k ↦ d (m + k)) (fun k ↦ r (m + k)) := by
  rw [isJacobiFraction_iff] at hr ⊢
  exact ⟨fun k ↦ hr.1 (m + k), fun k ↦ by simpa only [Nat.add_assoc] using hr.2 (m + k)⟩

private def revPoly {R : Type*} [CommRing R] (n : ℕ) (p : Polynomial R) : R⟦X⟧ :=
  ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ (n - k)

private lemma revPoly_add_two_step {R : Type*} [CommRing R] {n : ℕ} {p q : Polynomial R}
    (hp : p.natDegree ≤ n + 1) (hq : q.natDegree ≤ n) (a b : R) :
    revPoly (n + 2) ((Polynomial.X + Polynomial.C a) * p - Polynomial.C b * q) =
      (1 + C a * X) * revPoly (n + 1) p - C b * X ^ 2 * revPoly n q := by
  have hX : revPoly (n + 2) (Polynomial.X * p) = revPoly (n + 1) p := by
    conv_lhs => rw [revPoly, Finset.sum_range_succ']
    simp only [Polynomial.coeff_X_mul_zero, map_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.coeff_X_mul, show n + 2 - (k + 1) = n + 1 - k by omega]
  have ha : revPoly (n + 2) (Polynomial.C a * p) = C a * X * revPoly (n + 1) p := by
    simp only [revPoly, Polynomial.coeff_C_mul]
    rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)),
      mul_zero, map_zero, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 2 - k = 1 + (n + 1 - k) by omega, pow_add, pow_one, map_mul]
      ring
  have hb : revPoly (n + 2) (Polynomial.C b * q) = C b * X ^ 2 * revPoly n q := by
    simp only [revPoly, Polynomial.coeff_C_mul]
    rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)),
      mul_zero, map_zero, zero_mul, add_zero, Finset.sum_range_succ,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero, map_zero,
      zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 2 - k = 2 + (n - k) by omega, pow_add, map_mul]
      ring
  simp only [add_mul, revPoly, Polynomial.coeff_sub, Polynomial.coeff_add, map_sub, map_add,
    sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hX ha hb ⊢
  rw [hX, ha, hb]
  ring

private lemma coeff_add_succ_revPoly_mul_momentSeries {R : Type*} [CommRing R]
    (n m : ℕ) (p : Polynomial R) (s : ℕ → R) :
    coeff (n + m + 1) (revPoly n p * momentSeries s) =
      ∑ k ∈ Finset.range (n + 1), p.coeff k * s (m + k) := by
  rw [revPoly, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_assoc, coeff_C_mul, show n + m + 1 = (m + k + 1) + (n - k) by omega, coeff_X_pow_mul,
    coeff_succ_momentSeries]

private lemma coeff_prod_range_of_coeff_zero_one {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧}
    (hf : ∀ k, coeff 0 (f k) = 0 ∧ coeff 1 (f k) = 1) (m : ℕ) :
    (∀ j < m, coeff j (∏ k ∈ Finset.range m, f k) = 0) ∧
      coeff m (∏ k ∈ Finset.range m, f k) = 1 := by
  induction m with
  | zero => exact ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, by simp⟩
  | succ m ih =>
    rw [Finset.prod_range_succ]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases ham : a < m
      · rw [ih.1 a ham, zero_mul]
      · rw [show j - a = 0 by omega, (hf m).1, mul_zero]
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single m]
      · rw [ih.2, Nat.add_sub_cancel_left, (hf m).2, mul_one]
      · intro a ha ham
        have ha' : a ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rcases lt_or_gt_of_ne ham with hlt | _
        · rw [ih.1 a hlt, zero_mul]
        · rw [show m + 1 - a = 0 by omega, (hf m).1, mul_zero]
      · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim

private lemma revPoly_jacobiPoly_mul_momentSeries {R : Type*} [CommRing R]
    {v d s : ℕ → R} {r : ℕ → R⟦X⟧} (hs : momentSeries s = C (s 0) * r 0)
    (hr : IsJacobiFraction v d r) (n : ℕ) :
    ∃ Q : R⟦X⟧, (∀ j, n < j → coeff j Q = 0) ∧
      revPoly n (jacobiPoly v d n) * momentSeries s =
        Q + C (s 0 * ∏ k ∈ Finset.range n, d (k + 2)) * X ^ n *
          ∏ k ∈ Finset.range (n + 1), r k := by
  induction n using Nat.twoStepInduction with
  | zero =>
    -- Step 1: Base case n = 0
    exact ⟨0, fun _ _ ↦ map_zero _, by simp [revPoly, hs]⟩
  | one =>
    -- Step 2: Base case n = 1
    refine ⟨C (s 0) * X, fun j hj ↦ by
      rw [coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (by omega), mul_zero], ?_⟩
    have h0' : (1 + C (v 1) * X) * r 0 = X + C (d 2) * X * r 1 * r 0 := by
      linear_combination hr.recurrence 0
    rw [jacobiPoly_one, revPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_X_one,
      Polynomial.coeff_C_succ, add_zero, map_one, hs]
    rw [show (C (v 1) * X + 1) * (C (s 0) * r 0) = C (s 0) * ((1 + C (v 1) * X) * r 0) by ring,
      h0', Finset.prod_range_one, Finset.prod_range_succ, Finset.prod_range_one, map_mul]
    ring
  | more m ih0 ih1 =>
    -- Step 3: Two-step inductive step from m and m + 1 to m + 2
    rcases ih0 with ⟨Q0, hQ0deg, hQ0eq⟩
    rcases ih1 with ⟨Q1, hQ1deg, hQ1eq⟩
    let Q2 : R⟦X⟧ := (1 + C (v (m + 2)) * X) * Q1 - C (d (m + 2)) * X ^ 2 * Q0
    refine ⟨Q2, fun j hj ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ j)
      rw [show Q2 = Q1 + C (v (m + 2)) * (X * Q1) - C (d (m + 2)) * (X ^ 2 * Q0) by
          dsimp only [Q2]; ring,
        map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul (k + 2) Q1,
        coeff_X_pow_mul Q0 2 (k + 1), hQ1deg _ (by omega), hQ1deg _ (by omega),
        hQ0deg _ (by omega)]
      ring
    · rw [jacobiPoly_add_two, revPoly_add_two_step (natDegree_jacobiPoly_le v d (m + 1))
          (natDegree_jacobiPoly_le v d m), sub_mul, mul_assoc (1 + C (v (m + 2)) * X), hQ1eq,
        mul_assoc (C (d (m + 2)) * X ^ 2), hQ0eq]
      let S1 := C (s 0 * ∏ k ∈ Finset.range (m + 1), d (k + 2)) * X ^ (m + 1) *
        ∏ k ∈ Finset.range (m + 2), r k
      let S0 := C (s 0 * ∏ k ∈ Finset.range m, d (k + 2)) * X ^ m *
        ∏ k ∈ Finset.range (m + 1), r k
      rw [show (1 + C (v (m + 2)) * X) * (Q1 + S1) - C (d (m + 2)) * X ^ 2 * (Q0 + S0) =
          Q2 + ((1 + C (v (m + 2)) * X) * S1 - C (d (m + 2)) * X ^ 2 * S0) by
          dsimp only [Q2]; ring,
        add_right_inj]
      dsimp only [S1, S0]
      rw [Finset.prod_range_succ (fun k ↦ d (k + 2)) (m + 1),
        Finset.prod_range_succ (fun k ↦ d (k + 2)) m, Finset.prod_range_succ r (m + 2),
        Finset.prod_range_succ r (m + 1)]
      have hstep' : (1 + C (v (m + 2)) * X) * r (m + 1) - X =
          C (d (m + 3)) * X * r (m + 2) * r (m + 1) := by
        linear_combination hr.recurrence (m + 1)
      have hLHS : (1 + C (v (m + 2)) * X) *
            (C (s 0 * ((∏ k ∈ Finset.range m, d (k + 2)) * d (m + 2))) * X ^ (m + 1) *
              ((∏ k ∈ Finset.range (m + 1), r k) * r (m + 1))) -
            C (d (m + 2)) * X ^ 2 * (C (s 0 * ∏ k ∈ Finset.range m, d (k + 2)) * X ^ m *
              ∏ k ∈ Finset.range (m + 1), r k) =
            C (s 0 * ((∏ k ∈ Finset.range m, d (k + 2)) * d (m + 2))) * X ^ (m + 1) *
              (∏ k ∈ Finset.range (m + 1), r k) * ((1 + C (v (m + 2)) * X) * r (m + 1) - X) := by
        simp only [map_mul, pow_succ]
        ring
      rw [hLHS, hstep']
      simp only [map_mul, pow_succ]
      ring

/-- **Stieltjes--Heine orthogonality and remainder identity**. -/
theorem sum_coeff_jacobiPoly_mul_eq {R : Type*} [CommRing R] {v d s : ℕ → R} {r : ℕ → R⟦X⟧}
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (jacobiPoly v d n).coeff k * s (m + k) =
      if m = n then s 0 * ∏ k ∈ Finset.range n, d (k + 2) else 0 := by
  obtain ⟨Q, hQdeg, hQeq⟩ := revPoly_jacobiPoly_mul_momentSeries hs hr n
  rw [← coeff_add_succ_revPoly_mul_momentSeries, hQeq, map_add, hQdeg _ (by omega), zero_add,
    mul_assoc, coeff_C_mul]
  have hprod := coeff_prod_range_of_coeff_zero_one (isJacobiFraction_iff.mp hr).1 (n + 1)
  rw [show n + m + 1 = (m + 1) + n by omega, coeff_X_pow_mul]
  by_cases hmeq : m = n
  · subst hmeq
    simp [hprod.2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmeq), hprod.1 (m + 1) (by omega), mul_zero]

/-- **Stieltjes--Heine orthogonality**: for `m < n`,
`∑ k ∈ Finset.range (n + 1), (jacobiPoly v d n).coeff k * s (m + k) = 0`. -/
theorem sum_coeff_jacobiPoly_mul_eq_zero {R : Type*} [CommRing R] {v d s : ℕ → R} {r : ℕ → R⟦X⟧}
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) {m n : ℕ} (hmn : m < n) :
    ∑ k ∈ Finset.range (n + 1), (jacobiPoly v d n).coeff k * s (m + k) = 0 := by
  rw [sum_coeff_jacobiPoly_mul_eq hs hr hmn.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn.ne)]

/-- **Stieltjes--Heine remainder**:
`∑ k ∈ Finset.range (n + 1), (jacobiPoly v d n).coeff k * s (n + k) = s 0 * ∏ k<n, d (k+2)`. -/
theorem sum_coeff_jacobiPoly_mul_eq_prod {R : Type*} [CommRing R] {v d s : ℕ → R} {r : ℕ → R⟦X⟧}
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (jacobiPoly v d n).coeff k * s (n + k) =
      s 0 * ∏ k ∈ Finset.range n, d (k + 2) := by
  simpa using sum_coeff_jacobiPoly_mul_eq hs hr (le_refl n)

private lemma det_hankel_eq_prod_range {R : Type*} [CommRing R] {v d s : ℕ → R} {r : ℕ → R⟦X⟧}
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) (n : ℕ) :
    (PaperLib.Matrix.hankel n n s).det =
      ∏ i ∈ Finset.range n, (s 0 * ∏ k ∈ Finset.range i, d (k + 2)) := by
  -- Step 1: Form lower-unitriangular matrix L from Jacobi polynomial coefficients
  let L : _root_.Matrix (Fin n) (Fin n) R :=
    _root_.Matrix.of fun i j ↦ (jacobiPoly v d i.val).coeff j.val
  have hL_det : L.det = 1 := by
    rw [_root_.Matrix.det_of_isLowerTriangular L fun i j hij ↦ by
      have hlt : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
      simp only [L, _root_.Matrix.of_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_jacobiPoly_le v d i.val).trans_lt hlt)]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  -- Step 2: Evaluate entries of P := L * hankel n n s via orthogonality
  let P : _root_.Matrix (Fin n) (Fin n) R := L * PaperLib.Matrix.hankel n n s
  have hP_entry (i m : Fin n) : P i m =
      ∑ k ∈ Finset.range (i.val + 1), (jacobiPoly v d i.val).coeff k * s (m.val + k) := by
    dsimp only [P]
    rw [_root_.Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
    have hsub := Finset.range_mono (Nat.succ_le_of_lt i.isLt)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs with hkn
      · simp [L, PaperLib.Matrix.hankel_apply, Nat.add_comm]
      · exact absurd (Finset.mem_range.mp (hsub hk)) hkn
    · intro k _ hnot
      split_ifs with hkn
      · simp only [Finset.mem_range, not_lt] at hnot
        simp only [L, _root_.Matrix.of_apply]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_jacobiPoly_le v d i.val).trans_lt (by omega)), zero_mul]
      · rfl
  -- Step 3: P is upper triangular with known diagonal entries
  rw [show (PaperLib.Matrix.hankel n n s).det = P.det by
      dsimp only [P]; rw [_root_.Matrix.det_mul, hL_det, one_mul],
    _root_.Matrix.det_of_isUpperTriangular (fun i m him ↦ by
      rw [hP_entry]; exact sum_coeff_jacobiPoly_mul_eq_zero hs hr him),
    Finset.prod_congr rfl (fun i _ ↦
      (hP_entry i i).trans (sum_coeff_jacobiPoly_mul_eq_prod hs hr i.val)),
    Fin.prod_univ_eq_prod_range (fun i ↦ s 0 * ∏ k ∈ Finset.range i, d (k + 2))]

/-- **Stieltjes--Heine Hankel recurrence**. -/
theorem det_hankel_succ_eq_mul_prod {R : Type*} [CommRing R] {v d s : ℕ → R} {r : ℕ → R⟦X⟧}
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) (n : ℕ) :
    (PaperLib.Matrix.hankel (n + 1) (n + 1) s).det =
      (PaperLib.Matrix.hankel n n s).det * (s 0 * ∏ k ∈ Finset.range n, d (k + 2)) := by
  rw [det_hankel_eq_prod_range hs hr (n + 1), det_hankel_eq_prod_range hs hr n,
    Finset.prod_range_succ]

/-- **Stieltjes--Heine Hankel product formula**. -/
theorem det_hankel_eq_prod {R : Type*} [CommRing R] {v d s : ℕ → R} {r : ℕ → R⟦X⟧}
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) (n : ℕ) :
    (PaperLib.Matrix.hankel n n s).det =
      s 0 ^ n * ∏ i ∈ Finset.range n, ∏ k ∈ Finset.range i, d (k + 2) := by
  rw [det_hankel_eq_prod_range hs hr n, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]

/-- Cleared-denominator Hankel relation for `d (n + 2)`. -/
theorem det_hankel_mul_det_hankel_add_two {R : Type*} [CommRing R] {v d s : ℕ → R}
    {r : ℕ → R⟦X⟧} (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) (n : ℕ) :
    (PaperLib.Matrix.hankel n n s).det * (PaperLib.Matrix.hankel (n + 2) (n + 2) s).det =
      (PaperLib.Matrix.hankel (n + 1) (n + 1) s).det ^ 2 * d (n + 2) := by
  rw [det_hankel_succ_eq_mul_prod hs hr (n + 1), Finset.prod_range_succ,
    det_hankel_succ_eq_mul_prod hs hr n]
  ring

/-- Nonvanishing of Hankel determinants for a J-fraction over a domain. -/
theorem det_hankel_ne_zero_of_isJacobiFraction {R : Type*} [CommRing R] [IsDomain R]
    {v d s : ℕ → R} {r : ℕ → R⟦X⟧} (hs0 : s 0 ≠ 0) (hd : ∀ k, 2 ≤ k → d k ≠ 0)
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) (n : ℕ) :
    (PaperLib.Matrix.hankel n n s).det ≠ 0 := by
  rw [det_hankel_eq_prod hs hr]
  exact mul_ne_zero (pow_ne_zero n hs0) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd (k + 2) (by omega))

/-- **Stieltjes--Heine formula for `d n`** (`n ≥ 2`): `d n = Δ_{n-2} * Δ_n / Δ_{n-1} ^ 2`. -/
theorem jacobi_d_eq_det_hankel_ratio {K : Type*} [Field K] {v d s : ℕ → K} {r : ℕ → K⟦X⟧}
    (hs0 : s 0 ≠ 0) (hd : ∀ k, 2 ≤ k → d k ≠ 0)
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) {n : ℕ} (hn : 2 ≤ n) :
    d n = (PaperLib.Matrix.hankel (n - 2) (n - 2) s).det * (PaperLib.Matrix.hankel n n s).det /
      (PaperLib.Matrix.hankel (n - 1) (n - 1) s).det ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    eq_div_iff (pow_ne_zero 2 (det_hankel_ne_zero_of_isJacobiFraction hs0 hd hs hr (m + 1))),
    mul_comm (d (m + 2)), det_hankel_mul_det_hankel_add_two hs hr m]

/-- Cleared-denominator bordered-Hankel relation: `Δₙ * ∑ k ∈ range n, v (k + 1) = -Δₙ^*`. -/
theorem det_hankel_mul_sum_eq_neg_borderedHankelDet {R : Type*} [CommRing R]
    {v d s : ℕ → R} {r : ℕ → R⟦X⟧}
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) (n : ℕ) :
    (PaperLib.Matrix.hankel n n s).det * ∑ k ∈ Finset.range n, v (k + 1) =
      -borderedHankelDet n s := by
  cases n with
  | zero => simp
  | succ m =>
    -- Step 1: Upper-triangular multiplier U with det U = ∑ k < m + 1, v (k + 1)
    let U : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) R := _root_.Matrix.of fun i j ↦
      if j = Fin.last m then (jacobiPoly v d (m + 1)).coeff i.val else if i = j then 1 else 0
    have hU_det : U.det = ∑ k ∈ Finset.range (m + 1), v (k + 1) := by
      rw [_root_.Matrix.det_of_isUpperTriangular (fun i j hij ↦ by
            have hj : j ≠ Fin.last m := fun h ↦ by
              have hlt : j.val < i.val := hij
              rw [h, Fin.val_last] at hlt
              have := i.isLt
              omega
            have hij_ne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hij
            simp [U, hj, hij_ne]), Fin.prod_univ_castSucc,
        Finset.prod_eq_one (fun i _ ↦ by simp [U, (Fin.castSucc_lt_last i).ne]), one_mul]
      simp [U, coeff_jacobiPoly_succ]
    -- Step 2: Column-sign matrix D and matrix identity H * U = H^* * D
    let D : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      _root_.Matrix.diagonal fun j ↦ if j = Fin.last m then (-1 : R) else 1
    have hD_det : D.det = -1 := by
      rw [_root_.Matrix.det_diagonal, Fin.prod_univ_castSucc,
        Finset.prod_eq_one (fun i _ ↦ by simp [(Fin.castSucc_lt_last i).ne]), one_mul]
      simp
    have hmat :
        PaperLib.Matrix.hankel (m + 1) (m + 1) s * U = borderedHankel (m + 1) s * D := by
      ext i j
      by_cases hj : j = Fin.last m
      · subst hj
        rw [_root_.Matrix.mul_apply, _root_.Matrix.mul_diagonal, borderedHankel_apply_last]
        simp only [↓reduceIte, mul_neg_one]
        have hsum :
            ∑ k : Fin (m + 1),
                PaperLib.Matrix.hankel (m + 1) (m + 1) s i k * U k (Fin.last m) =
              ∑ k ∈ Finset.range (m + 1), (jacobiPoly v d (m + 1)).coeff k * s (i.val + k) := by
          rw [Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          split_ifs with hkn
          · simp [U, PaperLib.Matrix.hankel_apply, mul_comm]
          · exact absurd (Finset.mem_range.mp hk) hkn
        have horth := sum_coeff_jacobiPoly_mul_eq_zero hs hr (m := i.val) (n := m + 1) i.isLt
        rw [Finset.sum_range_succ, coeff_self_jacobiPoly, one_mul] at horth
        rw [hsum]
        linear_combination horth
      · have hne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
        rw [_root_.Matrix.mul_apply, _root_.Matrix.mul_diagonal,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_one,
          borderedHankel_apply_of_lt _ _ _ (by omega), Finset.sum_eq_single j]
        · simp [U, PaperLib.Matrix.hankel_apply, hj]
        · intro k _ hkj
          simp [U, hj, hkj]
        · exact fun hmem ↦ (hmem (Finset.mem_univ j)).elim
    -- Step 3: Take determinants
    have hdet := congrArg _root_.Matrix.det hmat
    rw [_root_.Matrix.det_mul, _root_.Matrix.det_mul, hU_det, hD_det, ← borderedHankelDet_succ]
      at hdet
    linear_combination hdet

/-- **Stieltjes--Heine bordered-Hankel formula for `v n`** (`n ≥ 1`):
`v n = Δ_{n-1}^* / Δ_{n-1} - Δ_n^* / Δ_n`. -/
theorem jacobi_v_eq_borderedHankelDet_sub {K : Type*} [Field K] {v d s : ℕ → K} {r : ℕ → K⟦X⟧}
    (hs0 : s 0 ≠ 0) (hd : ∀ k, 2 ≤ k → d k ≠ 0)
    (hs : momentSeries s = C (s 0) * r 0) (hr : IsJacobiFraction v d r) {n : ℕ} (hn : 1 ≤ n) :
    v n = borderedHankelDet (n - 1) s / (PaperLib.Matrix.hankel (n - 1) (n - 1) s).det -
      borderedHankelDet n s / (PaperLib.Matrix.hankel n n s).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m by omega]
  have hsum : ∀ k, ∑ i ∈ Finset.range k, v (i + 1) =
      -borderedHankelDet k s / (PaperLib.Matrix.hankel k k s).det := fun k ↦ by
    rw [eq_div_iff (det_hankel_ne_zero_of_isJacobiFraction hs0 hd hs hr k), mul_comm]
    exact det_hankel_mul_sum_eq_neg_borderedHankelDet hs hr k
  rw [show v (m + 1) = ∑ k ∈ Finset.range (m + 1), v (k + 1) - ∑ k ∈ Finset.range m, v (k + 1)
    by rw [Finset.sum_range_succ]; ring, hsum (m + 1), hsum m]
  ring

/-! ### 3. Discrete Toda Recursion and Quadratic-Irrationality J-Fractions -/

/-- Quartic radicand `(1 + C F * X ^ 2) ^ 2 + C (4 * U) * X ^ 3 - C (2 * J) * X ^ 4`. -/
def jacobiQuarticRadicand {R : Type*} [CommRing R] (U F J : R) : R⟦X⟧ :=
  (1 + C F * X ^ 2) ^ 2 + C (4 * U) * X ^ 3 - C (2 * J) * X ^ 4

/-- Definitional expansion of `PaperLib.PowerSeries.jacobiQuarticRadicand`. -/
theorem jacobiQuarticRadicand_def {R : Type*} [CommRing R] (U F J : R) :
    jacobiQuarticRadicand U F J =
      (1 + C F * X ^ 2) ^ 2 + C (4 * U) * X ^ 3 - C (2 * J) * X ^ 4 := by
  rfl

/-- Constant coefficient of `PaperLib.PowerSeries.jacobiQuarticRadicand U F J` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jacobiQuarticRadicand {R : Type*} [CommRing R] (U F J : R) :
    constantCoeff (jacobiQuarticRadicand U F J) = 1 := by
  rw [jacobiQuarticRadicand_def]
  simp

/-- Unique formal square root `Y : K⟦X⟧` with `coeff 0 Y = 1` and `Y ^ 2 = R(X)`. -/
def jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) : K⟦X⟧ :=
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  posSqrt (jacobiQuarticRadicand U F J)

/-- The degree-`0` coefficient of `PaperLib.PowerSeries.jacobiQuarticSqrt U F J` is `1`. -/
@[simp, grind =]
theorem coeff_zero_jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    coeff 0 (jacobiQuarticSqrt U F J) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  change coeff 0 (posSqrt (jacobiQuarticRadicand U F J)) = 1
  exact coeff_zero_posSqrt _

/-- The constant coefficient of `PaperLib.PowerSeries.jacobiQuarticSqrt U F J` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    constantCoeff (jacobiQuarticSqrt U F J) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_jacobiQuarticSqrt]

/-- `jacobiQuarticSqrt U F J` squares to `jacobiQuarticRadicand U F J`. -/
theorem jacobiQuarticSqrt_sq {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    jacobiQuarticSqrt U F J ^ 2 = jacobiQuarticRadicand U F J := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  exact posSqrt_sq (constantCoeff_jacobiQuarticRadicand U F J)

private lemma coeff_jacobiQuarticSqrt_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (U F J : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        coeff k (jacobiQuarticSqrt U F J) * coeff (n - k) (jacobiQuarticSqrt U F J) =
      coeff n (1 + C (2 * F) * X ^ 2 + C (4 * U) * X ^ 3 + C (F ^ 2 - 2 * J) * X ^ 4) := by
  have h := congrArg (coeff n) (jacobiQuarticSqrt_sq U F J)
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, jacobiQuarticRadicand_def]
    at h
  rwa [show (1 + C F * X ^ 2) ^ 2 + C (4 * U) * X ^ 3 - C (2 * J) * X ^ 4 =
      1 + C (2 * F) * X ^ 2 + C (4 * U) * X ^ 3 + C (F ^ 2 - 2 * J) * X ^ 4 by
    simp only [map_sub, map_mul, map_pow, map_ofNat]; ring] at h

/-- The degree-`1` coefficient of `PaperLib.PowerSeries.jacobiQuarticSqrt U F J` is `0`. -/
@[simp, grind =]
theorem coeff_one_jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    coeff 1 (jacobiQuarticSqrt U F J) = 0 := by
  have h := coeff_jacobiQuarticSqrt_sq U F J 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.sub_self, Nat.sub_zero, coeff_zero_jacobiQuarticSqrt, one_mul, mul_one, map_add,
    coeff_one, coeff_C_mul, coeff_X_pow] at h
  norm_num at h
  exact mul_left_cancel₀ (NeZero.ne 2) (by linear_combination h :
    (2 : K) * coeff 1 (jacobiQuarticSqrt U F J) = 2 * 0)

/-- The degree-`2` coefficient of `PaperLib.PowerSeries.jacobiQuarticSqrt U F J` is `F`. -/
@[simp, grind =]
theorem coeff_two_jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    coeff 2 (jacobiQuarticSqrt U F J) = F := by
  have h := coeff_jacobiQuarticSqrt_sq U F J 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [show 2 - 0 = 2 by omega, show 2 - 1 = 1 by omega, show 2 - 2 = 0 by omega,
    coeff_zero_jacobiQuarticSqrt, coeff_one_jacobiQuarticSqrt, one_mul, mul_one, mul_zero,
    add_zero, map_add, coeff_one, coeff_C_mul, coeff_X_pow] at h
  norm_num at h
  exact mul_left_cancel₀ (NeZero.ne 2) (by linear_combination h :
    (2 : K) * coeff 2 (jacobiQuarticSqrt U F J) = 2 * F)

/-- The degree-`3` coefficient of `PaperLib.PowerSeries.jacobiQuarticSqrt U F J` is `2 * U`. -/
@[simp, grind =]
theorem coeff_three_jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    coeff 3 (jacobiQuarticSqrt U F J) = 2 * U := by
  have h := coeff_jacobiQuarticSqrt_sq U F J 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at h
  simp only [show 3 - 0 = 3 by omega, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega,
    show 3 - 3 = 0 by omega, coeff_zero_jacobiQuarticSqrt, coeff_one_jacobiQuarticSqrt, one_mul,
    mul_one, mul_zero, zero_mul, add_zero, map_add, coeff_one, coeff_C_mul, coeff_X_pow] at h
  norm_num at h
  exact mul_left_cancel₀ (NeZero.ne 2) (by linear_combination h :
    (2 : K) * coeff 3 (jacobiQuarticSqrt U F J) = 2 * (2 * U))

/-- Combined specification of `PaperLib.PowerSeries.jacobiQuarticSqrt U F J`. -/
theorem jacobiQuarticSqrt_spec {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    coeff 0 (jacobiQuarticSqrt U F J) = 1 ∧ coeff 1 (jacobiQuarticSqrt U F J) = 0 ∧
      coeff 2 (jacobiQuarticSqrt U F J) = F ∧
      jacobiQuarticSqrt U F J ^ 2 = jacobiQuarticRadicand U F J :=
  ⟨coeff_zero_jacobiQuarticSqrt U F J, coeff_one_jacobiQuarticSqrt U F J,
    coeff_two_jacobiQuarticSqrt U F J, jacobiQuarticSqrt_sq U F J⟩

/-- Uniqueness of `PaperLib.PowerSeries.jacobiQuarticSqrt U F J`. -/
theorem eq_jacobiQuarticSqrt_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {U F J : K}
    {Y : K⟦X⟧} (hY0 : coeff 0 Y = 1) (hY2 : Y ^ 2 = jacobiQuarticRadicand U F J) :
    Y = jacobiQuarticSqrt U F J := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  exact eq_posSqrt_of_sq_eq (by rw [← coeff_zero_eq_constantCoeff_apply, hY0]) hY2

/-- Existence and uniqueness of the canonical quartic square root `Y : K⟦X⟧`. -/
theorem existsUnique_jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K) :
    ∃! Y : K⟦X⟧, coeff 0 Y = 1 ∧ coeff 1 Y = 0 ∧ coeff 2 Y = F ∧
      Y ^ 2 = jacobiQuarticRadicand U F J :=
  ⟨jacobiQuarticSqrt U F J, jacobiQuarticSqrt_spec U F J,
    fun _ ⟨h0, _, _, h2⟩ ↦ eq_jacobiQuarticSqrt_of_sq_eq h0 h2⟩

/-- Discrete Toda recursion with parameters `(U, F, J)` on sequences `v d : ℕ → K`. -/
def IsDiscreteToda {K : Type*} [Field K] (U F J : K) (v d : ℕ → K) : Prop :=
  (∀ n, d (n + 1) ≠ 0) ∧ (∀ n, v (n + 1) = -v n + U / d (n + 1)) ∧
    (∀ n, d (n + 2) = -d (n + 1) - v (n + 1) ^ 2 - F) ∧
    d 1 * (v 0 ^ 2 + d 1 + F) - U * v 0 = -(J / 2)

/-- Definitional expansion of `PaperLib.PowerSeries.IsDiscreteToda`. -/
theorem isDiscreteToda_def {K : Type*} [Field K] (U F J : K) (v d : ℕ → K) :
    IsDiscreteToda U F J v d = ((∀ n, d (n + 1) ≠ 0) ∧ (∀ n, v (n + 1) = -v n + U / d (n + 1)) ∧
      (∀ n, d (n + 2) = -d (n + 1) - v (n + 1) ^ 2 - F) ∧
      d 1 * (v 0 ^ 2 + d 1 + F) - U * v 0 = -(J / 2)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.PowerSeries.IsDiscreteToda`. -/
theorem isDiscreteToda_iff {K : Type*} [Field K] {U F J : K} {v d : ℕ → K} :
    IsDiscreteToda U F J v d ↔ (∀ n, d (n + 1) ≠ 0) ∧ (∀ n, v (n + 1) = -v n + U / d (n + 1)) ∧
      (∀ n, d (n + 2) = -d (n + 1) - v (n + 1) ^ 2 - F) ∧
      d 1 * (v 0 ^ 2 + d 1 + F) - U * v 0 = -(J / 2) := by
  rw [isDiscreteToda_def]

/-- Nonvanishing of `d (n + 1)` in a discrete Toda solution. -/
theorem IsDiscreteToda.d_succ_ne_zero {K : Type*} [Field K] {U F J : K} {v d : ℕ → K}
    (htoda : IsDiscreteToda U F J v d) (n : ℕ) : d (n + 1) ≠ 0 :=
  (isDiscreteToda_iff.mp htoda).1 n

/-- Recurrence step for `v (n + 1)` in a discrete Toda solution. -/
theorem IsDiscreteToda.v_succ {K : Type*} [Field K] {U F J : K} {v d : ℕ → K}
    (htoda : IsDiscreteToda U F J v d) (n : ℕ) : v (n + 1) = -v n + U / d (n + 1) :=
  (isDiscreteToda_iff.mp htoda).2.1 n

/-- Recurrence step for `d (n + 2)` in a discrete Toda solution. -/
theorem IsDiscreteToda.d_add_two {K : Type*} [Field K] {U F J : K} {v d : ℕ → K}
    (htoda : IsDiscreteToda U F J v d) (n : ℕ) :
    d (n + 2) = -d (n + 1) - v (n + 1) ^ 2 - F :=
  (isDiscreteToda_iff.mp htoda).2.2.1 n

/-- Initial invariant value at `n = 0` in a discrete Toda solution. -/
theorem IsDiscreteToda.init_invariant {K : Type*} [Field K] {U F J : K} {v d : ℕ → K}
    (htoda : IsDiscreteToda U F J v d) :
    d 1 * (v 0 ^ 2 + d 1 + F) - U * v 0 = -(J / 2) :=
  (isDiscreteToda_iff.mp htoda).2.2.2

/-- Conservation of the discrete Toda invariant `d (n+1) * (v n^2 + d (n+1) + F) - U * v n`. -/
theorem discreteToda_invariant {K : Type*} [Field K] {U F J : K} {v d : ℕ → K}
    (htoda : IsDiscreteToda U F J v d) (n : ℕ) :
    d (n + 1) * (v n ^ 2 + d (n + 1) + F) - U * v n = -(J / 2) := by
  induction n with
  | zero => exact htoda.init_invariant
  | succ m ih =>
    have hdm := htoda.d_succ_ne_zero m
    have hvm := htoda.v_succ m
    have hU : U = d (m + 1) * (v (m + 1) + v m) := by
      field_simp [hdm] at hvm
      linear_combination -hvm
    rw [htoda.d_add_two m, hU]
    rw [hU] at ih
    linear_combination ih

/-- The `n`-th quadratic-irrationality tail series attached to `(U, F, J)` and `(v, d)`. -/
def discreteTodaTail {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K)
    (v d : ℕ → K) (n : ℕ) : K⟦X⟧ :=
  let P : K⟦X⟧ := 1 + C (F + 2 * d (n + 1)) * X ^ 2 - jacobiQuarticSqrt U F J
  C (2 * d (n + 1))⁻¹ * Ring.inverse (1 - C (v n) * X) *
    _root_.PowerSeries.mk fun k ↦ coeff (k + 1) P

/-- Definitional expansion of `PaperLib.PowerSeries.discreteTodaTail`. -/
theorem discreteTodaTail_def {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K)
    (v d : ℕ → K) (n : ℕ) :
    discreteTodaTail U F J v d n =
      C (2 * d (n + 1))⁻¹ * Ring.inverse (1 - C (v n) * X) *
        _root_.PowerSeries.mk fun k ↦
          coeff (k + 1) (1 + C (F + 2 * d (n + 1)) * X ^ 2 - jacobiQuarticSqrt U F J) := by
  rfl

private lemma X_mul_mk_coeff_succ {R : Type*} [CommRing R] {P : R⟦X⟧} (hP0 : coeff 0 P = 0) :
    X * _root_.PowerSeries.mk (fun k ↦ coeff (k + 1) P) = P := by
  ext k
  cases k with
  | zero => simpa using hP0.symm
  | succ _ => simp [coeff_succ_X_mul]

private lemma coeff_discreteTodaNum_lt_three {K : Type*} [Field K] [NeZero (2 : K)]
    (U F J : K) (d : ℕ → K) (n : ℕ) :
    let P : K⟦X⟧ := 1 + C (F + 2 * d (n + 1)) * X ^ 2 - jacobiQuarticSqrt U F J
    coeff 0 P = 0 ∧ coeff 1 P = 0 ∧ coeff 2 P = 2 * d (n + 1) := by
  dsimp only
  simp only [map_sub (coeff _), map_add (coeff _), coeff_one, coeff_C_mul, coeff_X_pow,
    coeff_zero_jacobiQuarticSqrt, coeff_one_jacobiQuarticSqrt, coeff_two_jacobiQuarticSqrt]
  norm_num

private lemma C_ne_zero {R : Type*} [CommRing R] {a : R} (ha : a ≠ 0) : (C a : R⟦X⟧) ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg (coeff 0) h)

/-- Defining equation satisfied by `PaperLib.PowerSeries.discreteTodaTail` when `d (n + 1) ≠ 0`. -/
theorem mul_discreteTodaTail_eq {K : Type*} [Field K] [NeZero (2 : K)] {U F J : K}
    {v d : ℕ → K} {n : ℕ} (hd : d (n + 1) ≠ 0) :
    C (2 * d (n + 1)) * X * (1 - C (v n) * X) * discreteTodaTail U F J v d n =
      1 + C (F + 2 * d (n + 1)) * X ^ 2 - jacobiQuarticSqrt U F J := by
  let P : K⟦X⟧ := 1 + C (F + 2 * d (n + 1)) * X ^ 2 - jacobiQuarticSqrt U F J
  have hunit : IsUnit (1 - C (v n) * X) := by
    rw [isUnit_iff_constantCoeff]
    simp
  rw [discreteTodaTail_def]
  change C (2 * d (n + 1)) * X * (1 - C (v n) * X) *
      (C (2 * d (n + 1))⁻¹ * Ring.inverse (1 - C (v n) * X) *
        _root_.PowerSeries.mk fun k ↦ coeff (k + 1) P) = P
  rw [show C (2 * d (n + 1)) * X * (1 - C (v n) * X) *
      (C (2 * d (n + 1))⁻¹ * Ring.inverse (1 - C (v n) * X) *
        _root_.PowerSeries.mk fun k ↦ coeff (k + 1) P) =
      (C (2 * d (n + 1)) * C (2 * d (n + 1))⁻¹) *
        ((1 - C (v n) * X) * Ring.inverse (1 - C (v n) * X)) *
        (X * _root_.PowerSeries.mk fun k ↦ coeff (k + 1) P) by ring,
    ← map_mul, mul_inv_cancel₀ (mul_ne_zero (NeZero.ne 2) hd), map_one,
    Ring.mul_inverse_cancel _ hunit,
    X_mul_mk_coeff_succ (coeff_discreteTodaNum_lt_three U F J d n).1, one_mul, one_mul]

/-- Uniqueness of `PaperLib.PowerSeries.discreteTodaTail U F J v d n`. -/
theorem eq_discreteTodaTail_of_mul_eq {K : Type*} [Field K] [NeZero (2 : K)] {U F J : K}
    {v d : ℕ → K} {n : ℕ} (hd : d (n + 1) ≠ 0) {r : K⟦X⟧}
    (hr : C (2 * d (n + 1)) * X * (1 - C (v n) * X) * r =
      1 + C (F + 2 * d (n + 1)) * X ^ 2 - jacobiQuarticSqrt U F J) :
    r = discreteTodaTail U F J v d n := by
  have h1v : (1 - C (v n) * X : K⟦X⟧) ≠ 0 := fun h0 ↦ by
    simpa using congrArg constantCoeff h0
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (C_ne_zero (mul_ne_zero (NeZero.ne 2) hd))
    _root_.PowerSeries.X_ne_zero) h1v) (hr.trans (mul_discreteTodaTail_eq hd).symm)

/-- Existence and uniqueness of `PaperLib.PowerSeries.discreteTodaTail U F J v d n`. -/
theorem existsUnique_discreteTodaTail {K : Type*} [Field K] [NeZero (2 : K)] {U F J : K}
    {v d : ℕ → K} {n : ℕ} (hd : d (n + 1) ≠ 0) :
    ∃! r : K⟦X⟧, C (2 * d (n + 1)) * X * (1 - C (v n) * X) * r =
      1 + C (F + 2 * d (n + 1)) * X ^ 2 - jacobiQuarticSqrt U F J :=
  ⟨discreteTodaTail U F J v d n, mul_discreteTodaTail_eq hd,
    fun _ h ↦ eq_discreteTodaTail_of_mul_eq hd h⟩

/-- The degree-`0` coefficient of `PaperLib.PowerSeries.discreteTodaTail U F J v d n` is `0`. -/
@[simp, grind =]
theorem coeff_zero_discreteTodaTail {K : Type*} [Field K] [NeZero (2 : K)] (U F J : K)
    (v d : ℕ → K) (n : ℕ) : coeff 0 (discreteTodaTail U F J v d n) = 0 := by
  rw [discreteTodaTail_def, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_mk,
    (coeff_discreteTodaNum_lt_three U F J d n).2.1, mul_zero]

/-- When `d (n + 1) ≠ 0`, the degree-`1` coefficient of `discreteTodaTail` is `1`. -/
theorem coeff_one_discreteTodaTail {K : Type*} [Field K] [NeZero (2 : K)] {U F J : K}
    {v d : ℕ → K} {n : ℕ} (hd : d (n + 1) ≠ 0) : coeff 1 (discreteTodaTail U F J v d n) = 1 := by
  have h2 := congrArg (coeff 2)
    (mul_discreteTodaTail_eq (U := U) (F := F) (J := J) (v := v) (d := d) hd)
  rw [(coeff_discreteTodaNum_lt_three U F J d n).2.2, mul_assoc (C (2 * d (n + 1)) * X),
    mul_assoc (C (2 * d (n + 1))), coeff_C_mul, coeff_succ_X_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at h2
  simp only [Nat.sub_self, Nat.sub_zero, coeff_zero_discreteTodaTail, mul_zero, add_zero] at h2
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_mul, constantCoeff_C,
    constantCoeff_X, mul_zero, sub_zero, one_mul] at h2
  exact mul_left_cancel₀ (mul_ne_zero (NeZero.ne 2) hd) (h2.trans (mul_one _).symm)

/-- **Van der Poorten's discrete Toda J-fraction theorem**: every discrete Toda solution `(v, d)`
with invariant `-(J / 2)` satisfies `IsJacobiFraction v d (discreteTodaTail U F J v d)`. -/
theorem isJacobiFraction_discreteTodaTail {K : Type*} [Field K] [NeZero (2 : K)]
    {U F J : K} {v d : ℕ → K} (htoda : IsDiscreteToda U F J v d) :
    IsJacobiFraction v d (discreteTodaTail U F J v d) := by
  rw [isJacobiFraction_iff]
  refine ⟨fun n ↦ ⟨coeff_zero_discreteTodaTail U F J v d n,
    coeff_one_discreteTodaTail (htoda.d_succ_ne_zero n)⟩, fun n ↦ ?_⟩
  -- Step 1: Eliminate U and J via discrete Toda relations and conserved invariant
  let Y := jacobiQuarticSqrt U F J
  let B : ℕ → K⟦X⟧ := fun k ↦ 1 + C (F + 2 * d (k + 1)) * X ^ 2
  let D : ℕ → K⟦X⟧ := fun k ↦ C (2 * d (k + 1)) * X * (1 - C (v k) * X)
  let r := discreteTodaTail U F J v d
  have hDr : ∀ k, D k * r k = B k - Y := fun k ↦ mul_discreteTodaTail_eq (htoda.d_succ_ne_zero k)
  have hinv := discreteToda_invariant htoda n
  have hdn := htoda.d_succ_ne_zero n
  have hvn := htoda.v_succ n
  have hU : U = d (n + 1) * (v n + v (n + 1)) := by
    field_simp [hdn] at hvn
    linear_combination -hvn
  have h2J : 2 * J = -4 * d (n + 1) * (v n ^ 2 + d (n + 1) + F) +
      4 * d (n + 1) * (v n + v (n + 1)) * v n := by
    rw [hU] at hinv
    field_simp at hinv
    linear_combination 2 * hinv
  -- Step 2: Factor B n ^ 2 - Y ^ 2 and B n + B (n + 1)
  have hB2 : B n ^ 2 - Y ^ 2 =
      C (4 * d (n + 1)) * X ^ 2 * (1 - C (v n) * X) * (1 - C (v (n + 1)) * X) := by
    dsimp only [B]
    change _ - jacobiQuarticSqrt U F J ^ 2 = _
    rw [jacobiQuarticSqrt_sq, jacobiQuarticRadicand_def, hU, h2J]
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hBsum : B n + B (n + 1) =
      C (2 : K) * (1 - C (v (n + 1)) * X) * (1 + C (v (n + 1)) * X) := by
    have hsum : F + 2 * d (n + 1) + (F + 2 * d (n + 2)) = -2 * v (n + 1) ^ 2 := by
      linear_combination 2 * htoda.d_add_two n
    dsimp only [B]
    rw [show n + 1 + 1 = n + 2 by omega]
    rw [show 1 + C (F + 2 * d (n + 1)) * X ^ 2 + (1 + C (F + 2 * d (n + 2)) * X ^ 2) =
        2 + (C (F + 2 * d (n + 1)) + C (F + 2 * d (n + 2))) * X ^ 2 by ring, ← map_add, hsum]
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  -- Step 3: Express (B n + Y) in terms of the J-fraction recurrence factor
  have hmid : C (2 : K) * (1 - C (v (n + 1)) * X) *
      (1 + C (v (n + 1)) * X - C (d (n + 2)) * X * r (n + 1)) = B n + Y := by
    have hD1 : C (2 : K) * (1 - C (v (n + 1)) * X) * (C (d (n + 2)) * X * r (n + 1)) =
        B (n + 1) - Y := by
      rw [← hDr (n + 1)]
      dsimp only [D]
      rw [map_mul]
      ring
    rw [mul_sub, ← hBsum, hD1]
    ring
  -- Step 4: Multiply by D n * r n = B n - Y and cancel nonzero factors in K⟦X⟧
  have h1v : ∀ x : K, (1 - C x * X : K⟦X⟧) ≠ 0 := fun x h0 ↦ by
    simpa using congrArg constantCoeff h0
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (C_ne_zero (NeZero.ne 2)) (h1v (v (n + 1))))
    (mul_ne_zero (mul_ne_zero (C_ne_zero (mul_ne_zero (NeZero.ne 2) hdn))
      _root_.PowerSeries.X_ne_zero) (h1v (v n)))) ?_
  rw [show (C (2 : K) * (1 - C (v (n + 1)) * X) * D n) *
      ((1 + C (v (n + 1)) * X - C (d (n + 2)) * X * r (n + 1)) * r n) =
      (C (2 : K) * (1 - C (v (n + 1)) * X) *
        (1 + C (v (n + 1)) * X - C (d (n + 2)) * X * r (n + 1))) * (D n * r n) by ring,
    hmid, hDr n, show (B n + Y) * (B n - Y) = B n ^ 2 - Y ^ 2 by ring, hB2]
  simp only [map_mul, map_ofNat]
  ring

private lemma discreteToda_d_ge_two_ne_zero {K : Type*} [Field K] {U F J : K} {v d : ℕ → K}
    (htoda : IsDiscreteToda U F J v d) : ∀ k, 2 ≤ k → d k ≠ 0 := fun k hk ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact htoda.d_succ_ne_zero (m + 1)

/-- Nonvanishing of Hankel determinants for a discrete Toda J-fraction. -/
theorem det_hankel_ne_zero_of_isDiscreteToda {K : Type*} [Field K] [NeZero (2 : K)]
    {U F J : K} {v d s : ℕ → K} (htoda : IsDiscreteToda U F J v d) (hs0 : s 0 ≠ 0)
    (hs : momentSeries s = C (s 0) * discreteTodaTail U F J v d 0) (n : ℕ) :
    (PaperLib.Matrix.hankel n n s).det ≠ 0 :=
  det_hankel_ne_zero_of_isJacobiFraction hs0 (discreteToda_d_ge_two_ne_zero htoda) hs
    (isJacobiFraction_discreteTodaTail htoda) n

/-- Hankel determinant ratio formula for `d n` (`n ≥ 2`) in a discrete Toda J-fraction. -/
theorem discreteToda_d_eq_det_hankel_ratio {K : Type*} [Field K] [NeZero (2 : K)]
    {U F J : K} {v d s : ℕ → K} (htoda : IsDiscreteToda U F J v d) (hs0 : s 0 ≠ 0)
    (hs : momentSeries s = C (s 0) * discreteTodaTail U F J v d 0) {n : ℕ} (hn : 2 ≤ n) :
    d n = (PaperLib.Matrix.hankel (n - 2) (n - 2) s).det * (PaperLib.Matrix.hankel n n s).det /
      (PaperLib.Matrix.hankel (n - 1) (n - 1) s).det ^ 2 :=
  jacobi_d_eq_det_hankel_ratio hs0 (discreteToda_d_ge_two_ne_zero htoda) hs
    (isJacobiFraction_discreteTodaTail htoda) hn

/-- Bordered Hankel difference formula for `v n` (`n ≥ 1`) in a discrete Toda J-fraction. -/
theorem discreteToda_v_eq_borderedHankelDet_sub {K : Type*} [Field K] [NeZero (2 : K)]
    {U F J : K} {v d s : ℕ → K} (htoda : IsDiscreteToda U F J v d) (hs0 : s 0 ≠ 0)
    (hs : momentSeries s = C (s 0) * discreteTodaTail U F J v d 0) {n : ℕ} (hn : 1 ≤ n) :
    v n = borderedHankelDet (n - 1) s / (PaperLib.Matrix.hankel (n - 1) (n - 1) s).det -
      borderedHankelDet n s / (PaperLib.Matrix.hankel n n s).det :=
  jacobi_v_eq_borderedHankelDet_sub hs0 (discreteToda_d_ge_two_ne_zero htoda) hs
    (isJacobiFraction_discreteTodaTail htoda) hn

/-! ### 4. Concrete Non-Vacuity Witnesses -/

private theorem jacobiContinuedFraction_discreteToda_witness :
    let v : ℕ → ℚ := fun _ ↦ 1
    let d : ℕ → ℚ := fun _ ↦ 1
    let r := discreteTodaTail (2 : ℚ) (-3) 6 v d
    let s : ℕ → ℚ := fun k ↦ coeff (k + 1) (r 0)
    IsDiscreteToda (2 : ℚ) (-3) 6 v d ∧ IsJacobiFraction v d r ∧ s 0 = 1 ∧
      momentSeries s = C (s 0) * r 0 ∧ (∀ n : ℕ, (PaperLib.Matrix.hankel n n s).det = 1) ∧
      borderedHankelDet 0 s = 0 ∧ borderedHankelDet 1 s = -1 ∧
      borderedHankelDet 2 s = -2 ∧
      v 1 = borderedHankelDet 0 s / (PaperLib.Matrix.hankel 0 0 s).det -
        borderedHankelDet 1 s / (PaperLib.Matrix.hankel 1 1 s).det ∧
      v 2 = borderedHankelDet 1 s / (PaperLib.Matrix.hankel 1 1 s).det -
        borderedHankelDet 2 s / (PaperLib.Matrix.hankel 2 2 s).det := by
  intro v d r s
  have htoda : IsDiscreteToda (2 : ℚ) (-3) 6 v d := by
    rw [isDiscreteToda_iff]
    exact ⟨fun _ ↦ one_ne_zero, fun _ ↦ by norm_num [v, d],
      fun _ ↦ by norm_num [v, d], by norm_num [v, d]⟩
  have hr := isJacobiFraction_discreteTodaTail htoda
  have hs0 : s 0 = 1 := coeff_one_discreteTodaTail (one_ne_zero : d 1 ≠ 0)
  have hms : momentSeries s = C (s 0) * r 0 := by
    ext k
    cases k with
    | zero => simp [coeff_C_mul, r]
    | succ _ => simp [hs0, s]
  have hdet : ∀ n : ℕ, (PaperLib.Matrix.hankel n n s).det = 1 := fun n ↦ by
    rw [det_hankel_eq_prod hms hr n, hs0]
    simp [d]
  have hb0 := borderedHankelDet_zero s
  have hv1 := jacobi_v_eq_borderedHankelDet_sub (by rw [hs0]; exact one_ne_zero)
    (fun _ _ ↦ one_ne_zero) hms hr (n := 1) le_rfl
  have hv2 := jacobi_v_eq_borderedHankelDet_sub (by rw [hs0]; exact one_ne_zero)
    (fun _ _ ↦ one_ne_zero) hms hr (n := 2) (by omega)
  have hv1' := hv1
  have hv2' := hv2
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by omega, hdet 0, hdet 1, hdet 2, hb0, div_one,
    zero_sub] at hv1' hv2'
  have hb1 : borderedHankelDet 1 s = -1 := by linear_combination hv1'
  have hb2 : borderedHankelDet 2 s = -2 := by rw [hb1] at hv2'; linear_combination hv2'
  exact ⟨htoda, hr, hs0, hms, hdet, hb0, hb1, hb2, hv1, hv2⟩

private theorem jacobiContinuedFraction_periodic_toda_witness :
    let v : ℕ → ℚ := fun _ ↦ 0
    let d : ℕ → ℚ := fun n ↦ if n % 2 = 1 then 1 else 2
    let r := discreteTodaTail (0 : ℚ) (-3) 4 v d
    let s : ℕ → ℚ := fun k ↦ coeff (k + 1) (r 0)
    IsDiscreteToda (0 : ℚ) (-3) 4 v d ∧ IsJacobiFraction v d r ∧
      (PaperLib.Matrix.hankel 2 2 s).det = 2 ∧ (PaperLib.Matrix.hankel 3 3 s).det = 4 ∧
      (∀ n : ℕ, (PaperLib.Matrix.hankel n n s).det ≠ 0) := by
  intro v d r s
  have htoda : IsDiscreteToda (0 : ℚ) (-3) 4 v d := by
    rw [isDiscreteToda_iff]
    refine ⟨fun n ↦ by dsimp only [d]; split_ifs <;> norm_num, fun _ ↦ by simp [v], fun n ↦ ?_,
      by norm_num [v, d]⟩
    dsimp only [v, d]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [Nat.add_mod, hn] <;> norm_num
  have hr := isJacobiFraction_discreteTodaTail htoda
  have hs0 : s 0 = 1 := coeff_one_discreteTodaTail (by norm_num [d] : d 1 ≠ 0)
  have hms : momentSeries s = C (s 0) * r 0 := by
    ext k
    cases k with
    | zero => simp [coeff_C_mul, r]
    | succ _ => simp [hs0, s]
  have hdet2 : (PaperLib.Matrix.hankel 2 2 s).det = 2 := by
    rw [det_hankel_eq_prod hms hr 2, hs0, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num [d]
  have hdet3 : (PaperLib.Matrix.hankel 3 3 s).det = 4 := by
    rw [det_hankel_succ_eq_mul_prod hms hr 2, hdet2, hs0, Finset.prod_range_succ,
      Finset.prod_range_one]
    norm_num [d]
  exact ⟨htoda, hr, hdet2, hdet3, det_hankel_ne_zero_of_isDiscreteToda htoda
    (by rw [hs0]; exact one_ne_zero) hms⟩

end PaperLib.PowerSeries

end StieltjesHeine

end
end
