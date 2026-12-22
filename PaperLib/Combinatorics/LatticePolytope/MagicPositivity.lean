/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import Mathlib.Algebra.Polynomial.Reverse

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Positivity of Polynomials and the $m$-Index of Lattice Polytopes

This module develops the polynomial magic-positive basis $\{X^i (X + 1)^{d - i}\}_{i=0}^d$,
coefficient extraction via reflection and translation, product convolution, dilation monotonicity
for dilation factors $c \ge 1$, eventual magic positivity for polynomials with strictly positive
coefficients, and the $m$-index invariant for lattice polytopes and matroid base polytopes under
standard Lean axioms.

## Main declarations

- `Polynomial.magicBasis`, `Polynomial.magicCoeff`: the basis polynomials
  $X^i (X + 1)^{d - i}$ and unique coordinate functional `f.magicCoeff d i`.
- `Polynomial.magicCoeff_sum_magicBasis`, `Polynomial.magicCoeff_eq_of_eq_sum`,
  `Polynomial.X_pow_eq_sum_magicBasis`, `Polynomial.magicCoeff_eq_sum`,
  `Polynomial.magicCoeff_mul`: expansion, uniqueness, monomial inversion, binomial coefficient
  formula, and product convolution.
- `Polynomial.IsMagicPositiveAt`, `Polynomial.IsMagicPositive`: magic positivity predicates at a
  given degree bound `d` and at `f.natDegree`.
- `Polynomial.IsMagicPositiveAt.mul`, `Polynomial.IsMagicPositive.mul`,
  `Polynomial.IsMagicPositiveAt.comp_C_mul_X`, `Polynomial.IsMagicPositive.comp_C_mul_X`,
  `Polynomial.exists_isMagicPositive_comp_natCast_of_coeff_pos`: closure under multiplication and
  dilations $c \ge 1$, and eventual magic positivity for positive-coefficient polynomials.
- `LatticePolytope.IsMagicPositive`, `LatticePolytope.mIndex`,
  `Matroid.IsDilateMagicPositive`, `Matroid.mIndex`: magic positivity and the $m$-index invariant
  for lattice polytopes and matroids, together with well-definedness, dilation monotonicity, and
  upper/lower bound characterizations.

## References

* Jiaxuan Chen, Chance Crigler, Shengtao Ding, Dana Paquin, Julian Schennach, *On the magic
  positivity of the Ehrhart polynomials of dilated base polytope of minimal matroid*,
  arXiv:2610.32050 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise Polynomial

namespace Polynomial

/-! ### 1. The Magic-Positive Basis and Coefficient Extraction -/

section MagicBasis

variable {R : Type*}

/-- The `i`-th magic-basis polynomial $X^i (X + 1)^{d - i}$ at degree `d`. -/
noncomputable def magicBasis (R : Type*) [Semiring R] (d i : ℕ) : R[X] :=
  X ^ i * (X + 1) ^ (d - i)

/-- Unfolded definition of `Polynomial.magicBasis`. -/
lemma magicBasis_def (R : Type*) [Semiring R] (d i : ℕ) :
    magicBasis R d i = X ^ i * (X + 1) ^ (d - i) := by rfl

@[simp] lemma magicBasis_zero (R : Type*) [Semiring R] (d : ℕ) :
    magicBasis R d 0 = (X + 1) ^ d := by
  simp [magicBasis_def]

@[simp] lemma magicBasis_self (R : Type*) [Semiring R] (d : ℕ) :
    magicBasis R d d = X ^ d := by
  simp [magicBasis_def]

/-- Every `magicBasis R d i` is monic. -/
lemma monic_magicBasis [Semiring R] (d i : ℕ) : (magicBasis R d i).Monic :=
  (monic_X_pow i).mul ((monic_X_add_C (1 : R)).pow (d - i))

/-- For `i ≤ d`, `(magicBasis R d i).natDegree ≤ d`. -/
lemma natDegree_magicBasis_le [Semiring R] {d i : ℕ} (hi : i ≤ d) :
    (magicBasis R d i).natDegree ≤ d := by
  rw [magicBasis_def]
  refine natDegree_mul_le.trans ?_
  have h1 : (X + 1 : R[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
  have h2 : ((X + 1 : R[X]) ^ (d - i)).natDegree ≤ d - i :=
    natDegree_pow_le.trans (by simpa [Nat.mul_one] using Nat.mul_le_mul_left (d - i) h1)
  exact (Nat.add_le_add (natDegree_X_pow_le i) h2).trans (by omega)

/-- For `i ≤ d` over a nontrivial semiring, `(magicBasis R d i).natDegree = d`. -/
lemma natDegree_magicBasis [Semiring R] [Nontrivial R] {d i : ℕ} (hi : i ≤ d) :
    (magicBasis R d i).natDegree = d := by
  rw [magicBasis_def, ← C_1, (monic_X_pow i).natDegree_mul'
    ((monic_X_add_C (1 : R)).pow (d - i)).ne_zero, natDegree_X_pow,
    (monic_X_add_C (1 : R)).natDegree_pow, natDegree_X_add_C]
  omega

/-- Magic-basis polynomials multiply additively in degree and index. -/
lemma magicBasis_mul [CommSemiring R] {d₁ d₂ i j : ℕ} (hi : i ≤ d₁) (hj : j ≤ d₂) :
    magicBasis R d₁ i * magicBasis R d₂ j = magicBasis R (d₁ + d₂) (i + j) := by
  rw [magicBasis_def, magicBasis_def, magicBasis_def]
  have hsub : d₁ - i + (d₂ - j) = d₁ + d₂ - (i + j) := by omega
  rw [← hsub, pow_add, pow_add]
  ring

end MagicBasis

section MagicCoeff

variable {R : Type*} [Ring R]

/-- The coefficient of $X^i (X + 1)^{d - i}$ in the degree-`d` magic-basis expansion of `f`,
computed via `((f.reflect d).comp (X - 1)).coeff (d - i)` for `i ≤ d` and `0` for `d < i`. -/
noncomputable def magicCoeff (f : R[X]) (d i : ℕ) : R :=
  if i ≤ d then ((f.reflect d).comp (X - 1)).coeff (d - i) else 0

/-- Unfolded definition of `Polynomial.magicCoeff`. -/
lemma magicCoeff_def (f : R[X]) (d i : ℕ) :
    f.magicCoeff d i = if i ≤ d then ((f.reflect d).comp (X - 1)).coeff (d - i) else 0 := by rfl

lemma magicCoeff_of_le {f : R[X]} {d i : ℕ} (hi : i ≤ d) :
    f.magicCoeff d i = ((f.reflect d).comp (X - 1)).coeff (d - i) := by
  simp [magicCoeff_def, hi]

@[simp] lemma magicCoeff_of_gt {f : R[X]} {d i : ℕ} (hi : d < i) :
    f.magicCoeff d i = 0 := by
  simp [magicCoeff_def, Nat.not_le.mpr hi]

@[simp] lemma magicCoeff_zero (d i : ℕ) : (0 : R[X]).magicCoeff d i = 0 := by
  by_cases hi : i ≤ d <;> simp [magicCoeff_def, hi]

lemma magicCoeff_add {f g : R[X]} (d i : ℕ) :
    (f + g).magicCoeff d i = f.magicCoeff d i + g.magicCoeff d i := by
  by_cases hi : i ≤ d
  · simp [magicCoeff_def, hi, reflect_add, add_comp]
  · simp [magicCoeff_def, hi]

lemma magicCoeff_neg {f : R[X]} (d i : ℕ) :
    (-f).magicCoeff d i = -f.magicCoeff d i := by
  by_cases hi : i ≤ d
  · simp [magicCoeff_def, hi, reflect_neg, neg_comp]
  · simp [magicCoeff_def, hi]

lemma magicCoeff_sub {f g : R[X]} (d i : ℕ) :
    (f - g).magicCoeff d i = f.magicCoeff d i - g.magicCoeff d i := by
  rw [sub_eq_add_neg, magicCoeff_add, magicCoeff_neg, sub_eq_add_neg]

lemma magicCoeff_C_mul {f : R[X]} (c : R) (d i : ℕ) :
    (C c * f).magicCoeff d i = c * f.magicCoeff d i := by
  by_cases hi : i ≤ d
  · simp [magicCoeff_def, hi, reflect_C_mul]
  · simp [magicCoeff_def, hi]

lemma magicCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (d i : ℕ) :
    (∑ k ∈ s, f k).magicCoeff d i = ∑ k ∈ s, (f k).magicCoeff d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, magicCoeff_add, ih, Finset.sum_insert ha]

private lemma reflect_magicBasis {d i : ℕ} (hi : i ≤ d) :
    (magicBasis R d i).reflect d = (X + 1) ^ (d - i) := by
  rw [magicBasis_def]
  have h1 : (X ^ i : R[X]).natDegree ≤ i := natDegree_X_pow_le i
  have hX1 : (X + 1 : R[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
  have h2 : ((X + 1 : R[X]) ^ (d - i)).natDegree ≤ d - i :=
    natDegree_pow_le.trans (by simpa [Nat.mul_one] using Nat.mul_le_mul_left (d - i) hX1)
  have href := reflect_mul (X ^ i : R[X]) ((X + 1 : R[X]) ^ (d - i)) h1 h2
  rw [show i + (d - i) = d by omega, reflect_monomial, revAt_le (le_refl i), tsub_self,
    pow_zero, one_mul] at href
  rw [href]
  have hbase : (X + 1 : R[X]).reflect 1 = X + 1 := by
    ext k
    rw [coeff_reflect]
    change (X + 1 : R[X]).coeff (if k ≤ 1 then 1 - k else k) = (X + 1).coeff k
    split_ifs with hk
    · interval_cases k <;> simp [coeff_X, coeff_one]
    · rfl
  have hpow : ∀ m : ℕ, ((X + 1 : R[X]) ^ m).reflect m = (X + 1 : R[X]) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hm1 : ((X + 1 : R[X]) ^ m).natDegree ≤ m :=
        natDegree_pow_le.trans (by simpa [Nat.mul_one] using Nat.mul_le_mul_left m hX1)
      rw [reflect_mul _ _ hm1 hX1, ih, hbase]
  exact hpow (d - i)

private lemma mul_comp_sub_one (p q : R[X]) :
    (p * q).comp (X - 1) = p.comp (X - 1) * q.comp (X - 1) :=
  eval₂_mul_noncomm C (X - 1) fun _ ↦ (commute_X _).symm.sub_right (Commute.one_right _)

private lemma mul_comp_add_one (p q : R[X]) :
    (p * q).comp (X + 1) = p.comp (X + 1) * q.comp (X + 1) :=
  eval₂_mul_noncomm C (X + 1) fun _ ↦ (commute_X _).symm.add_right (Commute.one_right _)

private lemma pow_comp_add_one (p : R[X]) (m : ℕ) :
    (p ^ m).comp (X + 1) = (p.comp (X + 1)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_comp_add_one, ih, pow_succ]

private lemma comp_sub_one_comp_add_one (p : R[X]) :
    (p.comp (X - 1)).comp (X + 1) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_comp, ihp, ihq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, C_mul_comp, X_pow_comp, C_mul_comp, pow_comp_add_one,
      sub_comp, X_comp, one_comp, add_sub_cancel_right]

private lemma reflect_comp_magicBasis {d i : ℕ} (hi : i ≤ d) :
    ((magicBasis R d i).reflect d).comp (X - 1) = (X : R[X]) ^ (d - i) := by
  rw [reflect_magicBasis hi]
  induction d - i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_comp_sub_one, ih, add_comp, X_comp, one_comp, sub_add_cancel, ← pow_succ]

private lemma reflect_comp_sub_one_injective (d : ℕ) :
    Function.Injective (fun p : R[X] ↦ (p.reflect d).comp (X - 1)) := by
  intro p q hpq
  have h1 := congrArg (fun r : R[X] ↦ (r.comp (X + 1)).reflect d) hpq
  dsimp only at h1
  rw [comp_sub_one_comp_add_one, comp_sub_one_comp_add_one, reflect_reflect, reflect_reflect] at h1
  exact h1

@[simp] lemma magicCoeff_magicBasis {d i k : ℕ} (hi : i ≤ d) :
    (magicBasis R d i).magicCoeff d k = if k = i then 1 else 0 := by
  by_cases hk : k ≤ d
  · rw [magicCoeff_of_le hk, reflect_comp_magicBasis hi, coeff_X_pow]
    by_cases hki : k = i
    · subst hki; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : d - k ≠ d - i))]
  · have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
    simp [magicCoeff_of_gt (Nat.lt_of_not_ge hk), hki]

/-- Uniqueness of degree-`d` magic-basis coordinates: if
$f = \sum_{i=0}^{d} c_i X^i (X + 1)^{d - i}$, then `f.magicCoeff d i = c i` for all `i ≤ d`. -/
theorem magicCoeff_eq_of_eq_sum {f : R[X]} {d : ℕ} (c : ℕ → R)
    (hf : f = ∑ i ∈ Finset.range (d + 1), C (c i) * magicBasis R d i)
    {k : ℕ} (hk : k ≤ d) :
    f.magicCoeff d k = c k := by
  rw [hf, magicCoeff_sum]
  simp_rw [magicCoeff_C_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [magicCoeff_magicBasis (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_ite, mul_one,
      mul_zero]]
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

private lemma reflect_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (d : ℕ) :
    (∑ k ∈ s, f k).reflect d = ∑ k ∈ s, (f k).reflect d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, reflect_add, ih, Finset.sum_insert ha]

/-- The degree-`d` magic-basis expansion identity: every polynomial `f` of `natDegree ≤ d` equals
$\sum_{i=0}^{d} c_i X^i (X + 1)^{d - i}$ with $c_i = \mathrm{magicCoeff}(f, d, i)$. -/
theorem magicCoeff_sum_magicBasis {f : R[X]} {d : ℕ} (hf : f.natDegree ≤ d) :
    ∑ i ∈ Finset.range (d + 1), C (f.magicCoeff d i) * magicBasis R d i = f := by
  apply reflect_comp_sub_one_injective d
  dsimp only
  set g : R[X] := (f.reflect d).comp (X - 1)
  have hg_deg : g.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    have h1 : (f.reflect d).natDegree ≤ d := by
      simpa [max_eq_left hf] using (natDegree_reflect_le (N := d) (p := f))
    have h2 : (X - 1 : R[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    simpa [Nat.mul_one] using Nat.mul_le_mul h1 h2
  have hg_sum : g = ∑ k ∈ Finset.range (d + 1), C (g.coeff k) * X ^ k :=
    as_sum_range_C_mul_X_pow' g (Nat.lt_succ_of_le hg_deg)
  have href :
      (∑ i ∈ Finset.range (d + 1), C (f.magicCoeff d i) * magicBasis R d i).reflect d =
        ∑ i ∈ Finset.range (d + 1), C (f.magicCoeff d i) * (X + 1) ^ (d - i) := by
    rw [reflect_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [reflect_C_mul, reflect_magicBasis (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [href, sum_comp]
  have hlhs :
      (∑ i ∈ Finset.range (d + 1),
          (C (f.magicCoeff d i) * (X + 1) ^ (d - i)).comp (X - 1)) =
        ∑ i ∈ Finset.range (d + 1), C (g.coeff (d - i)) * X ^ (d - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : ((X + 1 : R[X]) ^ (d - i)).comp (X - 1) = (X : R[X]) ^ (d - i) := by
      induction d - i with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_comp_sub_one, ih, add_comp, X_comp, one_comp, sub_add_cancel, ← pow_succ]
    rw [C_mul_comp, hpow, magicCoeff_of_le hid]
  have hreflect :
      ∑ i ∈ Finset.range (d + 1), C (g.coeff (d - i)) * (X : R[X]) ^ (d - i) =
        ∑ i ∈ Finset.range (d + 1),
          C (g.coeff (d + 1 - 1 - i)) * (X : R[X]) ^ (d + 1 - 1 - i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [show d + 1 - 1 - i = d - i by omega]
  rw [hlhs, hreflect, Finset.sum_range_reflect (fun k ↦ C (g.coeff k) * (X : R[X]) ^ k) (d + 1),
    ← hg_sum]

/-- Explicit magic-basis expansion of a monomial $X^t$ for $t \le d$:
$X^t = \sum_{i=t}^{d} (-1)^{i - t} \binom{d - t}{i - t} X^i (X + 1)^{d - i}$. -/
theorem X_pow_eq_sum_magicBasis {t d : ℕ} (htd : t ≤ d) :
    (X : R[X]) ^ t =
      ∑ i ∈ Finset.Icc t d,
        C ((-1 : R) ^ (i - t) * ((d - t).choose (i - t) : R)) * magicBasis R d i := by
  have hmc : ∀ i ≤ d, ((X : R[X]) ^ t).magicCoeff d i =
      if t ≤ i then (-1 : R) ^ (i - t) * ((d - t).choose (i - t) : R) else 0 := by
    intro i hid
    rw [magicCoeff_of_le hid, reflect_monomial, revAt_le htd, X_pow_comp, sub_eq_add_neg,
      (Commute.neg_right (Commute.one_right (X : R[X]))).add_pow]
    simp_rw [finsetSum_coeff, ← C_1, ← C_neg, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul,
      coeff_mul_C, coeff_X_pow]
    by_cases hti : t ≤ i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hti h), Finset.sum_eq_single (d - i)]
      · have hsub : d - t - (d - i) = i - t := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, hsub,
          (Nat.choose_symm (by omega : d - i ≤ d - t)).symm, hsub]
      · intro j _ hne; simp [hne.symm]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hti)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjd : j ≤ d - t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : d - i ≠ j)), zero_mul]
  have hdeg : ((X : R[X]) ^ t).natDegree ≤ d := (natDegree_X_pow_le t).trans htd
  have hsum := magicCoeff_sum_magicBasis (R := R) (f := (X : R[X]) ^ t) (d := d) hdeg
  have hsub :
      ∑ i ∈ Finset.Icc t d, C (((X : R[X]) ^ t).magicCoeff d i) * magicBasis R d i =
        ∑ i ∈ Finset.range (d + 1), C (((X : R[X]) ^ t).magicCoeff d i) * magicBasis R d i := by
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2)
    · rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc, not_and] at hnot
      have hlt : i < t := by
        by_contra hge
        exact hnot (Nat.le_of_not_lt hge) (Nat.lt_succ_iff.mp hi)
      rw [hmc i (Nat.lt_succ_iff.mp hi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le.mpr hlt)), map_zero, zero_mul]
  rw [← hsum, ← hsub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [hmc i hi.2, ite_eq_left_iff.mpr (fun h ↦ absurd hi.1 h)]

/-- Closed-form expression for `f.magicCoeff d i` in terms of the monomial coefficients of `f`. -/
theorem magicCoeff_eq_sum {f : R[X]} {d i : ℕ} (hf : f.natDegree ≤ d) (hi : i ≤ d) :
    f.magicCoeff d i =
      ∑ j ∈ Finset.range (i + 1),
        f.coeff j * ((-1 : R) ^ (i - j) * ((d - j).choose (i - j) : R)) := by
  have hsum : f = ∑ j ∈ Finset.range (d + 1), C (f.coeff j) * X ^ j :=
    as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hf)
  conv_lhs => rw [hsum]
  rw [magicCoeff_sum]
  simp_rw [magicCoeff_C_mul]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      ((X : R[X]) ^ j).magicCoeff d i =
        if j ≤ i then (-1 : R) ^ (i - j) * ((d - j).choose (i - j) : R) else 0 := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hxp := X_pow_eq_sum_magicBasis (R := R) hjd
    have hxp' : (X : R[X]) ^ j =
        ∑ r ∈ Finset.range (d + 1),
          C (if j ≤ r then (-1 : R) ^ (r - j) * ((d - j).choose (r - j) : R) else 0) *
            magicBasis R d r := by
      have hsub :
          ∑ r ∈ Finset.Icc j d,
            C ((-1 : R) ^ (r - j) * ((d - j).choose (r - j) : R)) * magicBasis R d r =
          ∑ r ∈ Finset.range (d + 1),
            C (if j ≤ r then (-1 : R) ^ (r - j) * ((d - j).choose (r - j) : R) else 0) *
              magicBasis R d r := by
        calc ∑ r ∈ Finset.Icc j d,
              C ((-1 : R) ^ (r - j) * ((d - j).choose (r - j) : R)) * magicBasis R d r
            = ∑ r ∈ Finset.Icc j d,
                C (if j ≤ r then (-1 : R) ^ (r - j) * ((d - j).choose (r - j) : R) else 0) *
                  magicBasis R d r := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                rw [Finset.mem_Icc] at hr
                simp [hr.1]
          _ = ∑ r ∈ Finset.range (d + 1),
                C (if j ≤ r then (-1 : R) ^ (r - j) * ((d - j).choose (r - j) : R) else 0) *
                  magicBasis R d r := by
                refine Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)
                · rw [Finset.mem_Icc] at hr
                  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr.2)
                · rw [Finset.mem_range] at hr
                  rw [Finset.mem_Icc, not_and] at hnot
                  have hlt : r < j := by
                    by_contra hge
                    exact hnot (Nat.le_of_not_lt hge) (Nat.lt_succ_iff.mp hr)
                  simp [Nat.not_le.mpr hlt]
      exact hxp.trans hsub
    exact magicCoeff_eq_of_eq_sum (R := R) (f := (X : R[X]) ^ j) (d := d)
      (fun r ↦ if j ≤ r then (-1 : R) ^ (r - j) * ((d - j).choose (r - j) : R) else 0) hxp' hi
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj]]
  have hsub2 :
      ∑ j ∈ Finset.range (i + 1),
        f.coeff j * (if j ≤ i then (-1 : R) ^ (i - j) * ((d - j).choose (i - j) : R) else 0) =
      ∑ j ∈ Finset.range (d + 1),
        f.coeff j * (if j ≤ i then (-1 : R) ^ (i - j) * ((d - j).choose (i - j) : R) else 0) :=
    Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ d + 1)) fun j _ hnot ↦ by
      rw [Finset.mem_range] at hnot
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ j ≤ i)), mul_zero]
  rw [← hsub2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j ≤ i) h)]

end MagicCoeff

section MagicMul

variable {R : Type*} [CommRing R]

/-- Convolution formula for magic-basis coefficients of a product: if `f.natDegree ≤ d₁` and
`g.natDegree ≤ d₂`, then for every `k ≤ d₁ + d₂`, `(f * g).magicCoeff (d₁ + d₂) k` equals
`∑ ab ∈ Finset.antidiagonal k, f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2`. -/
theorem magicCoeff_mul {f g : R[X]} {d₁ d₂ : ℕ} (hf : f.natDegree ≤ d₁) (hg : g.natDegree ≤ d₂)
    {k : ℕ} (hk : k ≤ d₁ + d₂) :
    (f * g).magicCoeff (d₁ + d₂) k =
      ∑ ab ∈ Finset.antidiagonal k, f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2 := by
  have hprod : f * g = ∑ u ∈ Finset.range (d₁ + d₂ + 1),
      C (∑ ab ∈ Finset.antidiagonal u, f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2) *
        magicBasis R (d₁ + d₂) u := by
    have h1 : f = ∑ i ∈ Finset.range (d₁ + 1), C (f.magicCoeff d₁ i) * magicBasis R d₁ i :=
      (magicCoeff_sum_magicBasis hf).symm
    have h2 : g = ∑ j ∈ Finset.range (d₂ + 1), C (g.magicCoeff d₂ j) * magicBasis R d₂ j :=
      (magicCoeff_sum_magicBasis hg).symm
    conv_lhs => rw [h1, h2]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (d₁ + 1), ∀ j ∈ Finset.range (d₂ + 1),
        (C (f.magicCoeff d₁ i) * magicBasis R d₁ i) *
          (C (g.magicCoeff d₂ j) * magicBasis R d₂ j) =
          C (f.magicCoeff d₁ i * g.magicCoeff d₂ j) * magicBasis R (d₁ + d₂) (i + j) := by
      intro i hi j hj
      have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (C (f.magicCoeff d₁ i) * magicBasis R d₁ i) *
            (C (g.magicCoeff d₂ j) * magicBasis R d₂ j)
          = C (f.magicCoeff d₁ i * g.magicCoeff d₂ j) *
              (magicBasis R d₁ i * magicBasis R d₂ j) := by rw [map_mul]; ring
        _ = C (f.magicCoeff d₁ i * g.magicCoeff d₂ j) * magicBasis R (d₁ + d₂) (i + j) := by
            rw [magicBasis_mul hi' hj']
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
    symm
    have hsplit : ∀ u ∈ Finset.range (d₁ + d₂ + 1),
        C (∑ ab ∈ Finset.antidiagonal u, f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2) *
          magicBasis R (d₁ + d₂) u =
          ∑ ab ∈ Finset.antidiagonal u,
            C (f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2) * magicBasis R (d₁ + d₂) u := by
      intro u _
      rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hsplit]
    have hfilt :
        ∑ u ∈ Finset.range (d₁ + d₂ + 1),
          ∑ ab ∈ Finset.antidiagonal u,
            C (f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2) * magicBasis R (d₁ + d₂) u =
        ∑ u ∈ Finset.range (d₁ + d₂ + 1),
          ∑ ab ∈ (Finset.antidiagonal u).filter (fun ab ↦ ab.1 ≤ d₁ ∧ ab.2 ≤ d₂),
            C (f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2) * magicBasis R (d₁ + d₂) u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      by_cases hab : ab.1 ≤ d₁ ∧ ab.2 ≤ d₂
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        rcases not_and_or.mp hab with h1 | h2
        · rw [magicCoeff_of_gt (Nat.lt_of_not_ge h1), zero_mul, map_zero, zero_mul]
        · rw [magicCoeff_of_gt (Nat.lt_of_not_ge h2), mul_zero, map_zero, zero_mul]
    have hsig :
        ∑ u ∈ Finset.range (d₁ + d₂ + 1),
          ∑ ab ∈ (Finset.antidiagonal u).filter (fun ab ↦ ab.1 ≤ d₁ ∧ ab.2 ≤ d₂),
            C (f.magicCoeff d₁ ab.1 * g.magicCoeff d₂ ab.2) * magicBasis R (d₁ + d₂) u =
        ∑ x ∈ (Finset.range (d₁ + d₂ + 1)).sigma
            (fun u ↦ (Finset.antidiagonal u).filter (fun ab ↦ ab.1 ≤ d₁ ∧ ab.2 ≤ d₂)),
          C (f.magicCoeff d₁ x.2.1 * g.magicCoeff d₂ x.2.2) * magicBasis R (d₁ + d₂) x.1 :=
      (Finset.sum_sigma (Finset.range (d₁ + d₂ + 1))
        (fun u ↦ (Finset.antidiagonal u).filter (fun ab ↦ ab.1 ≤ d₁ ∧ ab.2 ≤ d₂))
        (fun x ↦ C (f.magicCoeff d₁ x.2.1 * g.magicCoeff d₂ x.2.2) *
          magicBasis R (d₁ + d₂) x.1)).symm
    rw [hfilt, hsig]
    have hprod_sum :
        (∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
          C (f.magicCoeff d₁ i * g.magicCoeff d₂ j) * magicBasis R (d₁ + d₂) (i + j)) =
        ∑ ij ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
          C (f.magicCoeff d₁ ij.1 * g.magicCoeff d₂ ij.2) *
            magicBasis R (d₁ + d₂) (ij.1 + ij.2) :=
      (Finset.sum_product' (Finset.range (d₁ + 1)) (Finset.range (d₂ + 1))
        (fun i j ↦ C (f.magicCoeff d₁ i * g.magicCoeff d₂ j) *
          magicBasis R (d₁ + d₂) (i + j))).symm
    rw [hprod_sum]
    refine Finset.sum_nbij'
      (fun x : (u : ℕ) × (ℕ × ℕ) ↦ x.2)
      (fun ij : ℕ × ℕ ↦ ⟨ij.1 + ij.2, ij⟩)
      (fun x hx ↦ ?_) (fun ij hij ↦ ?_)
      (fun x hx ↦ ?_) (fun ij _ ↦ ?_) (fun x hx ↦ ?_)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hx.2.2.1, Nat.lt_succ_of_le hx.2.2.2⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal]
      dsimp only
      exact ⟨by omega, rfl, by omega, by omega⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal] at hx
      ext <;> simp [hx.2.1]
    · simp
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rw [hx.2.1]
  exact magicCoeff_eq_of_eq_sum _ hprod hk

end MagicMul

/-! ### 2. Magic Positivity Predicates and Algebraic Closure -/

section IsMagicPositive

variable {R : Type*}

/-- A polynomial `f : R[X]` is magic positive at degree `d` if `f.natDegree ≤ d` and every
coordinate `f.magicCoeff d i` (`i ≤ d`) in the basis $\{X^i (X + 1)^{d - i}\}_{i=0}^d$ is
nonnegative. -/
def IsMagicPositiveAt [Ring R] [PartialOrder R] (f : R[X]) (d : ℕ) : Prop :=
  f.natDegree ≤ d ∧ ∀ i ≤ d, 0 ≤ f.magicCoeff d i

/-- Definitional characterization of `Polynomial.IsMagicPositiveAt`. -/
lemma isMagicPositiveAt_def [Ring R] [PartialOrder R] (f : R[X]) (d : ℕ) :
    f.IsMagicPositiveAt d = (f.natDegree ≤ d ∧ ∀ i ≤ d, 0 ≤ f.magicCoeff d i) := by rfl

/-- Characterization of `Polynomial.IsMagicPositiveAt` as existence of nonnegative coefficients in
the degree-`d` magic basis $\{X^i (X + 1)^{d - i}\}_{i=0}^d$. -/
theorem isMagicPositiveAt_iff_exists [Ring R] [PartialOrder R] {f : R[X]} {d : ℕ} :
    f.IsMagicPositiveAt d ↔
      ∃ c : ℕ → R, (∀ i ≤ d, 0 ≤ c i) ∧
        f = ∑ i ∈ Finset.range (d + 1), C (c i) * magicBasis R d i := by
  refine ⟨fun ⟨hdeg, hcoeff⟩ ↦ ⟨f.magicCoeff d, hcoeff, (magicCoeff_sum_magicBasis hdeg).symm⟩,
    fun ⟨c, hc, hsum⟩ ↦ ?_⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [hsum]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_magicBasis_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  · rw [magicCoeff_eq_of_eq_sum c hsum hi]
    exact hc i hi

/-- The zero polynomial is magic positive at every degree `d`. -/
lemma isMagicPositiveAt_zero [Ring R] [PartialOrder R] (d : ℕ) :
    (0 : R[X]).IsMagicPositiveAt d :=
  ⟨by simp, fun _ _ ↦ by simp⟩

/-- Each basis polynomial `magicBasis R d i` (`i ≤ d`) is magic positive at degree `d`. -/
lemma isMagicPositiveAt_magicBasis [Ring R] [PartialOrder R] [ZeroLEOneClass R]
    {d i : ℕ} (hi : i ≤ d) :
    (magicBasis R d i).IsMagicPositiveAt d := by
  refine ⟨natDegree_magicBasis_le hi, fun k _ ↦ ?_⟩
  rw [magicCoeff_magicBasis hi]
  split_ifs <;> simp

/-- Magic positivity at a fixed degree `d` is closed under addition. -/
lemma IsMagicPositiveAt.add [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f g : R[X]} {d : ℕ} (hf : f.IsMagicPositiveAt d) (hg : g.IsMagicPositiveAt d) :
    (f + g).IsMagicPositiveAt d :=
  ⟨(natDegree_add_le_of_le hf.1 hg.1).trans_eq (max_self d), fun i hi ↦ by
    rw [magicCoeff_add]
    exact add_nonneg (hf.2 i hi) (hg.2 i hi)⟩

/-- Magic positivity at a fixed degree `d` is closed under finite sums. -/
lemma IsMagicPositiveAt.sum [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) (d : ℕ)
    (hf : ∀ k ∈ s, (f k).IsMagicPositiveAt d) :
    (∑ k ∈ s, f k).IsMagicPositiveAt d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMagicPositiveAt_zero (R := R) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Magic positivity at degree `d` is preserved under left multiplication by a nonnegative constant.
-/
lemma IsMagicPositiveAt.C_mul [Ring R] [PartialOrder R] [IsOrderedRing R]
    {c : R} (hc : 0 ≤ c) {f : R[X]} {d : ℕ} (hf : f.IsMagicPositiveAt d) :
    (C c * f).IsMagicPositiveAt d :=
  ⟨(natDegree_C_mul_le c f).trans hf.1, fun i hi ↦ by
    rw [magicCoeff_C_mul]
    exact mul_nonneg hc (hf.2 i hi)⟩

/-- Magic positivity at degrees `d₁, d₂` is closed under polynomial multiplication at degree
`d₁ + d₂`. -/
theorem IsMagicPositiveAt.mul [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {f g : R[X]} {d₁ d₂ : ℕ} (hf : f.IsMagicPositiveAt d₁) (hg : g.IsMagicPositiveAt d₂) :
    (f * g).IsMagicPositiveAt (d₁ + d₂) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hf.1 hg.1), fun k hk ↦ ?_⟩
  rw [magicCoeff_mul hf.1 hg.1 hk]
  refine Finset.sum_nonneg fun ab _ ↦ mul_nonneg ?_ ?_
  · by_cases h1 : ab.1 ≤ d₁
    · exact hf.2 ab.1 h1
    · rw [magicCoeff_of_gt (Nat.lt_of_not_ge h1)]
  · by_cases h2 : ab.2 ≤ d₂
    · exact hg.2 ab.2 h2
    · rw [magicCoeff_of_gt (Nat.lt_of_not_ge h2)]

/-- Negating `IsMagicPositiveAt` from a single negative magic-basis coordinate. -/
theorem not_isMagicPositiveAt_of_magicCoeff_neg [Ring R] [PartialOrder R]
    {f : R[X]} {d i : ℕ} (hi : i ≤ d) (hneg : f.magicCoeff d i < 0) :
    ¬ f.IsMagicPositiveAt d :=
  fun h ↦ hneg.not_ge (h.2 i hi)

/-- A polynomial `f : R[X]` is magic positive if it is magic positive at degree `f.natDegree`. -/
def IsMagicPositive [Ring R] [PartialOrder R] (f : R[X]) : Prop :=
  f.IsMagicPositiveAt f.natDegree

/-- Definitional characterization of `Polynomial.IsMagicPositive`. -/
lemma isMagicPositive_def [Ring R] [PartialOrder R] (f : R[X]) :
    f.IsMagicPositive = f.IsMagicPositiveAt f.natDegree := by rfl

lemma isMagicPositive_iff [Ring R] [PartialOrder R] {f : R[X]} :
    f.IsMagicPositive ↔ ∀ i ≤ f.natDegree, 0 ≤ f.magicCoeff f.natDegree i := by
  rw [isMagicPositive_def, isMagicPositiveAt_def, and_iff_right le_rfl]

lemma isMagicPositive_iff_of_natDegree_eq [Ring R] [PartialOrder R]
    {f : R[X]} {d : ℕ} (hd : f.natDegree = d) :
    f.IsMagicPositive ↔ f.IsMagicPositiveAt d := by
  rw [isMagicPositive_def, hd]

@[simp] lemma isMagicPositive_zero [Ring R] [PartialOrder R] :
    (0 : R[X]).IsMagicPositive := by
  rw [isMagicPositive_def, natDegree_zero]
  exact isMagicPositiveAt_zero 0

@[simp] lemma isMagicPositive_one [Ring R] [PartialOrder R] [ZeroLEOneClass R] :
    (1 : R[X]).IsMagicPositive := by
  rw [isMagicPositive_def, natDegree_one]
  simpa using isMagicPositiveAt_magicBasis (R := R) (d := 0) (i := 0) le_rfl

lemma isMagicPositive_magicBasis [Ring R] [PartialOrder R] [ZeroLEOneClass R] [Nontrivial R]
    {d i : ℕ} (hi : i ≤ d) :
    (magicBasis R d i).IsMagicPositive := by
  rw [isMagicPositive_iff_of_natDegree_eq (natDegree_magicBasis hi)]
  exact isMagicPositiveAt_magicBasis hi

/-- `Polynomial.IsMagicPositive` is preserved under left multiplication by a nonnegative constant
over a ring with no zero divisors. -/
lemma IsMagicPositive.C_mul [Ring R] [PartialOrder R] [IsOrderedRing R] [NoZeroDivisors R]
    {c : R} (hc : 0 ≤ c) {f : R[X]} (hf : f.IsMagicPositive) :
    (C c * f).IsMagicPositive := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · rw [isMagicPositive_def, natDegree_C_mul hc0]
    exact IsMagicPositiveAt.C_mul hc hf

/-- Scaling by a strictly positive constant preserves and reflects `Polynomial.IsMagicPositive`. -/
lemma isMagicPositive_C_mul_iff [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {c : R} (hc : 0 < c) {f : R[X]} :
    (C c * f).IsMagicPositive ↔ f.IsMagicPositive := by
  refine ⟨fun h ↦ ?_, IsMagicPositive.C_mul hc.le⟩
  rw [isMagicPositive_def, natDegree_C_mul hc.ne'] at h
  refine ⟨le_rfl, fun i hi ↦ ?_⟩
  have hmul : 0 ≤ c * f.magicCoeff f.natDegree i := by
    simpa [magicCoeff_C_mul] using h.2 i hi
  exact nonneg_of_mul_nonneg_right hmul hc

/-- `Polynomial.IsMagicPositive` is closed under polynomial multiplication over an ordered domain.
-/
theorem IsMagicPositive.mul [CommRing R] [PartialOrder R] [IsOrderedRing R] [NoZeroDivisors R]
    {f g : R[X]} (hf : f.IsMagicPositive) (hg : g.IsMagicPositive) :
    (f * g).IsMagicPositive := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  · by_cases hg0 : g = 0
    · subst hg0; simp
    · rw [isMagicPositive_iff_of_natDegree_eq (natDegree_mul hf0 hg0)]
      exact IsMagicPositiveAt.mul hf hg

/-- Negating `Polynomial.IsMagicPositive` from a single negative magic-basis coordinate. -/
theorem not_isMagicPositive_of_magicCoeff_neg [Ring R] [PartialOrder R]
    {f : R[X]} {d i : ℕ} (hd : f.natDegree = d) (hi : i ≤ d) (hneg : f.magicCoeff d i < 0) :
    ¬ f.IsMagicPositive := by
  rw [isMagicPositive_iff_of_natDegree_eq hd]
  exact not_isMagicPositiveAt_of_magicCoeff_neg hi hneg

end IsMagicPositive

/-! ### 3. Dilation Monotonicity ($c \ge 1$) and Eventual Magic Positivity -/

section DilationAndAsymptotic

variable {R : Type*}

private lemma coeff_comp_C_mul_X [CommRing R] (f : R[X]) (c : R) (k : ℕ) :
    (f.comp (C c * X)).coeff k = c ^ k * f.coeff k := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' f (Nat.lt_succ_self _)]
  rw [sum_comp]
  simp_rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
    finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hk : k < f.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · have hzero : f.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    simp [show k ≠ j by omega]

private lemma natDegree_comp_C_mul_X [CommRing R] [NoZeroDivisors R] (f : R[X]) {c : R}
    (hc : c ≠ 0) :
    (f.comp (C c * X)).natDegree = f.natDegree := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  · refine le_antisymm ?_ ?_
    · exact natDegree_comp_le.trans (by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left f.natDegree
          ((natDegree_C_mul_le c X).trans natDegree_X_le))
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_comp_C_mul_X]
      exact mul_ne_zero (pow_ne_zero _ hc) (leadingCoeff_ne_zero.mpr hf0)

private lemma isMagicPositiveAt_magicBasis_comp_C_mul_X [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {d i : ℕ} (hi : i ≤ d) {c : R} (hc : 1 ≤ c) :
    ((magicBasis R d i).comp (C c * X)).IsMagicPositiveAt d := by
  rw [magicBasis_def, mul_comp, pow_comp, pow_comp, add_comp, X_comp, one_comp]
  have hsub : C c * X + 1 = (X + 1) + C (c - 1) * X := by
    rw [map_sub, map_one]; ring
  rw [hsub, add_pow]
  have hpow : (C c * X) ^ i = C (c ^ i) * X ^ i := by
    rw [mul_pow, C_pow]
  rw [hpow, Finset.mul_sum]
  refine IsMagicPositiveAt.sum _ _ d fun j hj ↦ ?_
  have hjd : j ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrew : C (c ^ i) * X ^ i *
      ((X + 1) ^ j * (C (c - 1) * X) ^ (d - i - j) * ((d - i).choose j : R[X])) =
      C (c ^ i * (c - 1) ^ (d - i - j) * ((d - i).choose j : R)) *
        magicBasis R d (i + (d - i - j)) := by
    rw [magicBasis_def, mul_pow, ← C_pow, ← C_eq_natCast, map_mul, map_mul,
      show d - (i + (d - i - j)) = j by omega, pow_add]
    ring
  rw [hrew]
  refine IsMagicPositiveAt.C_mul ?_ (isMagicPositiveAt_magicBasis (by omega))
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have hc1 : 0 ≤ c - 1 := sub_nonneg.mpr hc
  exact mul_nonneg (mul_nonneg (pow_nonneg hc0 i) (pow_nonneg hc1 _)) (Nat.cast_nonneg _)

/-- Dilation monotonicity for `Polynomial.IsMagicPositiveAt`: scaling `X` by `c ≥ 1` preserves
magic positivity at degree `d`. -/
theorem IsMagicPositiveAt.comp_C_mul_X [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {f : R[X]} {d : ℕ} (hf : f.IsMagicPositiveAt d) {c : R} (hc : 1 ≤ c) :
    (f.comp (C c * X)).IsMagicPositiveAt d := by
  rw [← magicCoeff_sum_magicBasis hf.1, sum_comp]
  refine IsMagicPositiveAt.sum _ _ d fun i hi ↦ ?_
  rw [mul_comp, C_comp]
  exact (isMagicPositiveAt_magicBasis_comp_C_mul_X
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hc).C_mul
    (hf.2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Dilation monotonicity for `Polynomial.IsMagicPositive`: scaling `X` by `c ≥ 1` preserves
magic positivity. -/
theorem IsMagicPositive.comp_C_mul_X [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [NoZeroDivisors R] [Nontrivial R] {f : R[X]} (hf : f.IsMagicPositive) {c : R} (hc : 1 ≤ c) :
    (f.comp (C c * X)).IsMagicPositive := by
  have hcne : c ≠ 0 := fun h ↦ by
    have h10 : (1 : R) ≤ 0 := h ▸ hc
    exact one_ne_zero (le_antisymm h10 zero_le_one)
  rw [isMagicPositive_iff_of_natDegree_eq (natDegree_comp_C_mul_X f hcne)]
  exact IsMagicPositiveAt.comp_C_mul_X hf hc

/-- Eventual magic positivity for positive-coefficient real polynomials: if every coefficient
`f.coeff k` (`k ≤ f.natDegree`) is strictly positive, then `f.comp (C (m : ℝ) * X)` is magic
positive for all sufficiently large `m : ℕ`. -/
theorem exists_isMagicPositive_comp_natCast_of_coeff_pos {f : ℝ[X]}
    (hpos : ∀ k ≤ f.natDegree, 0 < f.coeff k) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m → (f.comp (C (m : ℝ) * X)).IsMagicPositive := by
  set d := f.natDegree
  let B : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range i, |f.coeff j| * ((d - j).choose (i - j) : ℝ)
  let M : ℕ := 1 + ∑ i ∈ Finset.range (d + 1), Nat.ceil (B i / f.coeff i + 1)
  refine ⟨M, by omega, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [isMagicPositive_iff_of_natDegree_eq (natDegree_comp_C_mul_X f hm_pos.ne')]
  refine ⟨(natDegree_comp_C_mul_X f hm_pos.ne').le, fun i hi ↦ ?_⟩
  rw [magicCoeff_eq_sum (natDegree_comp_C_mul_X f hm_pos.ne').le hi]
  simp_rw [coeff_comp_C_mul_X]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    mul_one]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
    exact (hpos 0 (Nat.zero_le d)).le
  · have hbound : |∑ j ∈ Finset.range i, (m : ℝ) ^ j * f.coeff j *
        ((-1 : ℝ) ^ (i - j) * ((d - j).choose (i - j) : ℝ))| ≤
        B i * (m : ℝ) ^ (i - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j < i := Finset.mem_range.mp hj
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hm_pos.le,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((d - j).choose (i - j)))]
      have hpow : (m : ℝ) ^ j ≤ (m : ℝ) ^ (i - 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
      calc (m : ℝ) ^ j * |f.coeff j| * ((d - j).choose (i - j) : ℝ)
          = |f.coeff j| * ((d - j).choose (i - j) : ℝ) * (m : ℝ) ^ j := by ring
        _ ≤ |f.coeff j| * ((d - j).choose (i - j) : ℝ) * (m : ℝ) ^ (i - 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hm_large : B i / f.coeff i < (m : ℝ) := by
      have hmem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have hsum_le : Nat.ceil (B i / f.coeff i + 1) ≤
          ∑ x ∈ Finset.range (d + 1), Nat.ceil (B x / f.coeff x + 1) :=
        Finset.single_le_sum (f := fun x ↦ Nat.ceil (B x / f.coeff x + 1))
          (fun _ _ ↦ Nat.zero_le _) hmem
      have hle : Nat.ceil (B i / f.coeff i + 1) ≤ M := hsum_le.trans (by omega)
      have hleR : B i / f.coeff i + 1 ≤ (Nat.ceil (B i / f.coeff i + 1) : ℝ) := Nat.le_ceil _
      have hmR : (Nat.ceil (B i / f.coeff i + 1) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hle.trans hm
      linarith
    have hcoeff_pos : 0 < f.coeff i := hpos i hi
    have hdom : B i * (m : ℝ) ^ (i - 1) < (m : ℝ) ^ i * f.coeff i := by
      have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hcoeff_pos).mp hm_large)
        (pow_pos hm_pos (i - 1))
      have hpow_eq : (m : ℝ) ^ i = (m : ℝ) * (m : ℝ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      rw [hpow_eq]; linarith
    linarith [(abs_le.mp hbound).1]

end DilationAndAsymptotic

end Polynomial

/-! ### 4. Magic Positivity and the $m$-Index of Lattice Polytopes -/

namespace LatticePolytope

/-- A bounded subset (or lattice polytope) $P \subseteq \mathbb{R}^\iota$ is magic positive if
its Ehrhart counting function agrees with a magic-positive real polynomial $p \in \mathbb{R}[X]$ on
all $q \in \mathbb{N}$. -/
def IsMagicPositive {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∃ p : ℝ[X], (∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ)) ∧ p.IsMagicPositive

/-- Definitional characterization of `LatticePolytope.IsMagicPositive`. -/
lemma isMagicPositive_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsMagicPositive P =
      (∃ p : ℝ[X], (∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ)) ∧ p.IsMagicPositive) := by
  rfl

lemma isMagicPositive_iff_of_ehrPoly {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : ∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ)) :
    IsMagicPositive P ↔ p.IsMagicPositive := by
  refine ⟨fun ⟨r, hr, hrmag⟩ ↦ ?_, fun h ↦ ⟨p, hp, h⟩⟩
  have hpeq : p = r := Polynomial.eq_of_infinite_eval_eq p r
    ((Set.infinite_range_of_injective Nat.cast_injective).mono fun _ hx ↦ by
      obtain ⟨q, rfl⟩ := hx
      change p.eval (q : ℝ) = r.eval (q : ℝ)
      rw [hp q, hr q])
  rwa [hpeq]

lemma isMagicPositive_smul_iff {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : ∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ)) (k : ℕ) :
    IsMagicPositive ((k : ℝ) • P) ↔
      (p.comp (Polynomial.C (k : ℝ) * Polynomial.X)).IsMagicPositive := by
  refine isMagicPositive_iff_of_ehrPoly fun q ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    ehrCount_smul, ← Nat.cast_mul, hp (k * q)]

/-- Dilation monotonicity for `LatticePolytope.IsMagicPositive`: whenever $P$ has an Ehrhart
polynomial, magic positivity at integer dilate $m \ge 1$ propagates to every dilate $n \ge m$. -/
theorem IsMagicPositive.smul_mono {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : ∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ)) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hmag : IsMagicPositive ((m : ℝ) • P)) :
    IsMagicPositive ((n : ℝ) • P) := by
  have hn : 0 < n := hm.trans_le hmn
  rw [isMagicPositive_smul_iff hp m] at hmag
  rw [isMagicPositive_smul_iff hp n]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div hmR).mpr (by exact_mod_cast hmn)
  have hcomp : p.comp (Polynomial.C (n : ℝ) * Polynomial.X) =
      (p.comp (Polynomial.C (m : ℝ) * Polynomial.X)).comp
        (Polynomial.C ((n : ℝ) / (m : ℝ)) * Polynomial.X) := by
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hmR.ne']
  rw [hcomp]
  exact Polynomial.IsMagicPositive.comp_C_mul_X hmag hc

/-- Konoike's eventual magic positivity criterion: if $P$ admits an Ehrhart polynomial $p$ whose
monomial coefficients up to `p.natDegree` are all strictly positive, then `(m : ℝ) • P` is magic
positive for all sufficiently large `m : ℕ`. -/
theorem exists_isMagicPositive_smul_of_ehrhartPoly_pos {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : ∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ))
    (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m → IsMagicPositive ((m : ℝ) • P) := by
  obtain ⟨M, hM, hmag⟩ := Polynomial.exists_isMagicPositive_comp_natCast_of_coeff_pos hpos
  exact ⟨M, hM, fun m hm ↦ (isMagicPositive_smul_iff hp m).mpr (hmag m hm)⟩

/-- The $m$-index of a subset $P \subseteq \mathbb{R}^\iota$: the smallest positive integer $k$
for which the dilated polytope $k P$ is magic positive (taking `0` if no such $k$ exists). -/
noncomputable def mIndex {ι : Type*} (P : Set (ι → ℝ)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ IsMagicPositive ((k : ℝ) • P)}

/-- Definitional characterization of `LatticePolytope.mIndex`. -/
lemma mIndex_def {ι : Type*} (P : Set (ι → ℝ)) :
    mIndex P = sInf {k : ℕ | 0 < k ∧ IsMagicPositive ((k : ℝ) • P)} := by rfl

/-- When some positive integer dilate of $P$ is magic positive, `mIndex P` is strictly positive and
`(mIndex P : ℝ) • P` is magic positive. -/
theorem mIndex_pos_and_mem {ι : Type*} {P : Set (ι → ℝ)}
    (hex : ∃ k : ℕ, 0 < k ∧ IsMagicPositive ((k : ℝ) • P)) :
    0 < mIndex P ∧ IsMagicPositive ((mIndex P : ℝ) • P) := by
  rw [mIndex_def]
  exact Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsMagicPositive ((k : ℝ) • P)}) hex

/-- Any positive integer dilate $k$ making `k • P` magic positive bounds `mIndex P ≤ k`. -/
theorem mIndex_le_of_isMagicPositive {ι : Type*} {P : Set (ι → ℝ)} {k : ℕ} (hk : 0 < k)
    (hmag : IsMagicPositive ((k : ℝ) • P)) :
    mIndex P ≤ k :=
  Nat.sInf_le ⟨hk, hmag⟩

/-- If $P$ admits an Ehrhart polynomial, some positive dilate is magic positive, and the $m$-th
dilate fails magic positivity, then `m + 1 ≤ mIndex P`. -/
theorem le_mIndex_of_not_isMagicPositive {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : ∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ))
    (hex : ∃ k : ℕ, 0 < k ∧ IsMagicPositive ((k : ℝ) • P))
    {m : ℕ} (hnot : ¬ IsMagicPositive ((m : ℝ) • P)) :
    m + 1 ≤ mIndex P := by
  by_contra hlt
  have hle : mIndex P ≤ m := by omega
  obtain ⟨hpos, hmag⟩ := mIndex_pos_and_mem hex
  exact hnot (IsMagicPositive.smul_mono hp hpos hle hmag)

end LatticePolytope

/-! ### 5. Magic Positivity and the $m$-Index of Matroids -/

namespace Matroid

/-- A matroid `M` has a magic-positive `k`-th dilate if its dilated base polytope
`(k : ℝ) • M.basePolytope` satisfies `LatticePolytope.IsMagicPositive`. -/
def IsDilateMagicPositive {α : Type*} (M : Matroid α) (k : ℕ) : Prop :=
  LatticePolytope.IsMagicPositive ((k : ℝ) • M.basePolytope)

/-- Definitional characterization of `Matroid.IsDilateMagicPositive`. -/
lemma isDilateMagicPositive_def {α : Type*} (M : Matroid α) (k : ℕ) :
    M.IsDilateMagicPositive k =
      LatticePolytope.IsMagicPositive ((k : ℝ) • M.basePolytope) := by rfl

lemma isDilateMagicPositive_one_iff {α : Type*} {M : Matroid α} :
    M.IsDilateMagicPositive 1 ↔ LatticePolytope.IsMagicPositive M.basePolytope := by
  simp [isDilateMagicPositive_def]

lemma isDilateMagicPositive_iff {α : Type*} {M : Matroid α} {p : Polynomial ℝ}
    (hp : M.IsEhrhartPoly p) (k : ℕ) :
    M.IsDilateMagicPositive k ↔
      (p.comp (Polynomial.C (k : ℝ) * Polynomial.X)).IsMagicPositive := by
  rw [isDilateMagicPositive_def]
  exact LatticePolytope.isMagicPositive_smul_iff
    (fun q ↦ by rw [← ehrhartCount_eq_ehrCount, hp q]) k

/-- Eventual magic positivity of dilated base polytopes for any Ehrhart-positive matroid `M`. -/
theorem exists_isDilateMagicPositive_of_isEhrhartPositive {α : Type*} {M : Matroid α}
    (hM : M.IsEhrhartPositive) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N ≤ k → M.IsDilateMagicPositive k := by
  obtain ⟨p, hp, hdeg, hpos⟩ := hM
  refine LatticePolytope.exists_isMagicPositive_smul_of_ehrhartPoly_pos
    (fun q ↦ by rw [← ehrhartCount_eq_ehrCount, hp q]) ?_
  rwa [hdeg]

/-- The $m$-index of a matroid `M`, defined as `LatticePolytope.mIndex M.basePolytope`. -/
noncomputable def mIndex {α : Type*} (M : Matroid α) : ℕ :=
  LatticePolytope.mIndex M.basePolytope

/-- Definitional characterization of `Matroid.mIndex`. -/
lemma mIndex_def {α : Type*} (M : Matroid α) :
    M.mIndex = LatticePolytope.mIndex M.basePolytope := by rfl

/-- For every Ehrhart-positive matroid `M`, `M.mIndex` is strictly positive. -/
theorem mIndex_pos_of_isEhrhartPositive {α : Type*} {M : Matroid α} (hM : M.IsEhrhartPositive) :
    0 < M.mIndex := by
  obtain ⟨N, hN, hmag⟩ := exists_isDilateMagicPositive_of_isEhrhartPositive hM
  exact (LatticePolytope.mIndex_pos_and_mem ⟨N, hN, hmag N le_rfl⟩).1

/-- For every Ehrhart-positive matroid `M`, its `(M.mIndex)`-th dilate is magic positive. -/
theorem isDilateMagicPositive_mIndex {α : Type*} {M : Matroid α} (hM : M.IsEhrhartPositive) :
    M.IsDilateMagicPositive M.mIndex := by
  obtain ⟨N, hN, hmag⟩ := exists_isDilateMagicPositive_of_isEhrhartPositive hM
  exact (LatticePolytope.mIndex_pos_and_mem ⟨N, hN, hmag N le_rfl⟩).2

/-- Upper bound: any `k > 0` for which `M.IsDilateMagicPositive k` satisfies `M.mIndex ≤ k`. -/
theorem mIndex_le_of_isDilateMagicPositive {α : Type*} {M : Matroid α} {k : ℕ} (hk : 0 < k)
    (hmag : M.IsDilateMagicPositive k) :
    M.mIndex ≤ k :=
  LatticePolytope.mIndex_le_of_isMagicPositive hk hmag

/-- Lower bound: if `M` is Ehrhart positive and `¬ M.IsDilateMagicPositive m` for some `m : ℕ`,
then `m + 1 ≤ M.mIndex`. -/
theorem le_mIndex_of_not_isDilateMagicPositive {α : Type*} {M : Matroid α}
    (hM : M.IsEhrhartPositive) {m : ℕ} (hnot : ¬ M.IsDilateMagicPositive m) :
    m + 1 ≤ M.mIndex := by
  obtain ⟨p, hp, hdeg, hpos⟩ := hM
  obtain ⟨N, hN, hmag⟩ :=
    exists_isDilateMagicPositive_of_isEhrhartPositive ⟨p, hp, hdeg, hpos⟩
  rw [mIndex_def]
  exact LatticePolytope.le_mIndex_of_not_isMagicPositive
    (fun q ↦ by rw [← ehrhartCount_eq_ehrCount, hp q]) ⟨N, hN, hmag N le_rfl⟩ hnot

/-- Exact characterization of `M.mIndex`: if `M` admits an Ehrhart polynomial `p`,
`M.IsDilateMagicPositive k` holds for `k > 0`, and `M.IsDilateMagicPositive (k - 1)` fails
whenever `1 < k`, then `M.mIndex = k`. -/
theorem mIndex_eq_of_isDilateMagicPositive {α : Type*} {M : Matroid α} {p : Polynomial ℝ}
    (hp : M.IsEhrhartPoly p) {k : ℕ} (hk : 0 < k) (hmag : M.IsDilateMagicPositive k)
    (hprev : 1 < k → ¬ M.IsDilateMagicPositive (k - 1)) :
    M.mIndex = k := by
  refine le_antisymm (mIndex_le_of_isDilateMagicPositive hk hmag) ?_
  by_cases hk1 : k = 1
  · subst hk1
    exact (LatticePolytope.mIndex_pos_and_mem ⟨1, Nat.one_pos, hmag⟩).1
  · have hlt : 1 < k := by omega
    rw [mIndex_def]
    have hle := LatticePolytope.le_mIndex_of_not_isMagicPositive
      (fun q ↦ by rw [← ehrhartCount_eq_ehrCount, hp q]) ⟨k, hk, hmag⟩ (hprev hlt)
    omega

end Matroid

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

namespace LatticePolytope

section Witnesses

private lemma unif_one_two_ehrhartCount (t : ℕ) : (Matroid.unif 1 2).ehrhartCount t = t + 1 := by
  rw [Matroid.ehrhartCount_eq_card_rankIneq]
  let S : Set (Fin 2 → ℤ) :=
    {z | (∀ i, 0 ≤ z i) ∧ (∑ i : Fin 2, z i = (t * (Matroid.unif 1 2).rank : ℤ)) ∧
      ∀ T : Finset (Fin 2), ∑ i ∈ T, z i ≤ (t * (Matroid.unif 1 2).rk (T : Set (Fin 2)) : ℤ)}
  have hS : S = {z : Fin 2 → ℤ | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 = (t : ℤ)} := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Matroid.unif_rank_eq, show min 2 1 = 1 by decide,
      Nat.cast_one, mul_one, Fin.sum_univ_two]
    refine ⟨fun ⟨h0, hsum, _⟩ ↦ ⟨h0 0, h0 1, hsum⟩, fun ⟨hz0, hz1, hsum⟩ ↦ ⟨?_, hsum, ?_⟩⟩
    · intro i; fin_cases i <;> assumption
    · intro T
      rw [Matroid.unif_rk_eq]
      by_cases hT : T = ∅
      · subst hT; simp
      · have hne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
        have hcard : (T : Set (Fin 2)).ncard = T.card := Set.ncard_coe_finset T
        have h1 : 1 ≤ (T : Set (Fin 2)).ncard := hcard ▸ Finset.card_pos.mpr hne
        rw [min_eq_right h1, Nat.cast_one, mul_one, ← hsum, ← Fin.sum_univ_two z]
        have hsub : T ⊆ Finset.univ := Finset.subset_univ T
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ?_
        fin_cases i
        · exact hz0
        · exact hz1
  let e : Fin (t + 1) ≃ S :=
    { toFun := fun k ↦
        ⟨fun i ↦ if i = 0 then (k.val : ℤ) else ((t - k.val : ℕ) : ℤ), by
          rw [hS]
          refine ⟨by simp, by simp, ?_⟩
          have hk : k.val ≤ t := Nat.lt_succ_iff.mp k.isLt
          simp [hk]⟩
      invFun := fun z ↦
        ⟨(z.val 0).toNat, by
          have hz := z.property
          simp only [hS, Set.mem_ofPred_eq] at hz
          have hle : z.val 0 ≤ (t : ℤ) := by linarith [hz.2.1, hz.2.2]
          omega⟩
      left_inv := fun k ↦ Fin.ext (by simp)
      right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
        have hz := z.property
        simp only [hS, Set.mem_ofPred_eq] at hz
        fin_cases i
        · simp [Int.toNat_of_nonneg hz.1]
        · simp; omega }
  change Set.ncard S = t + 1
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma unif_one_three_ehrhartCount (t : ℕ) :
    (Matroid.unif 1 3).ehrhartCount t = (t + 1) * (t + 2) / 2 := by
  rw [Matroid.ehrhartCount_eq_card_rankIneq]
  let S : Set (Fin 3 → ℤ) :=
    {z | (∀ i, 0 ≤ z i) ∧ (∑ i : Fin 3, z i = (t * (Matroid.unif 1 3).rank : ℤ)) ∧
      ∀ T : Finset (Fin 3), ∑ i ∈ T, z i ≤ (t * (Matroid.unif 1 3).rk (T : Set (Fin 3)) : ℤ)}
  have hS : S =
      {z : Fin 3 → ℤ | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ z 0 + z 1 + z 2 = (t : ℤ)} := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Matroid.unif_rank_eq, show min 3 1 = 1 by decide,
      Nat.cast_one, mul_one, Fin.sum_univ_three]
    refine ⟨fun ⟨h0, hsum, _⟩ ↦ ⟨h0 0, h0 1, h0 2, hsum⟩,
      fun ⟨hz0, hz1, hz2, hsum⟩ ↦ ⟨?_, hsum, ?_⟩⟩
    · intro i; fin_cases i <;> assumption
    · intro T
      rw [Matroid.unif_rk_eq]
      by_cases hT : T = ∅
      · subst hT; simp
      · have hne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
        have h1 : 1 ≤ (T : Set (Fin 3)).ncard :=
          (Set.ncard_coe_finset T) ▸ Finset.card_pos.mpr hne
        rw [min_eq_right h1, Nat.cast_one, mul_one, ← hsum, ← Fin.sum_univ_three z]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ ↦ ?_
        fin_cases i
        · exact hz0
        · exact hz1
        · exact hz2
  let F : Finset ((a : ℕ) × ℕ) :=
    (Finset.range (t + 1)).sigma fun a ↦ Finset.range (t + 1 - a)
  let e : F ≃ S :=
    { toFun := fun p ↦
        ⟨![(p.val.1 : ℤ), (p.val.2 : ℤ), ((t - p.val.1 - p.val.2 : ℕ) : ℤ)], by
          have hp := Finset.mem_sigma.mp p.property
          have hp1 : p.val.1 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
          have hp2 : p.val.2 < t + 1 - p.val.1 := Finset.mem_range.mp hp.2
          rw [hS]
          refine ⟨by simp, by simp, by simp, by simp; omega⟩⟩
      invFun := fun z ↦
        ⟨⟨(z.val 0).toNat, (z.val 1).toNat⟩, by
          have hz := z.property
          simp only [hS, Set.mem_ofPred_eq] at hz
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
          dsimp only
          omega⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
        have hz := z.property
        simp only [hS, Set.mem_ofPred_eq] at hz
        fin_cases i
        · simp [Int.toNat_of_nonneg hz.1]
        · simp [Int.toNat_of_nonneg hz.2.1]
        · simp; omega }
  have hcard : F.card = (t + 1) * (t + 2) / 2 := by
    rw [Finset.card_sigma]
    simp only [Finset.card_range]
    clear e S hS F
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : ∑ x ∈ Finset.range (t + 2), (t + 2 - x) =
          (t + 2) + ∑ x ∈ Finset.range (t + 1), (t + 1 - x) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, add_comm (t + 2)]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        omega
      rw [hstep, ih]
      have hmul : (t + 1 + 1) * (t + 1 + 2) = (t + 1) * (t + 2) + 2 * (t + 2) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega
  change Set.ncard S = (t + 1) * (t + 2) / 2
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card,
    Fintype.card_coe, hcard]

/-- Non-vacuity and non-tautology witnesses for magic positivity and the $m$-index on canonical
carriers (`ℝ[X]`, `Fin 2 → ℝ`, `Matroid.unif 1 2`, `Matroid.unif 1 3`):
- `(X + 1 : ℝ[X]).IsMagicPositive` holds, while `(X ^ 2 + X + 1 : ℝ[X]).IsMagicPositive` fails;
- the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ is magic positive;
- `(Matroid.unif 1 2).mIndex = 1`, while `(Matroid.unif 1 3).IsDilateMagicPositive 1` fails and
  `(Matroid.unif 1 3).mIndex = 2`. -/
theorem magicPositivity_witnesses :
    (Polynomial.X + 1 : ℝ[X]).IsMagicPositive ∧
    ¬ ((Polynomial.X : ℝ[X]) ^ 2 + Polynomial.X + 1).IsMagicPositive ∧
    IsMagicPositive {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} ∧
    (Matroid.unif 1 2).mIndex = 1 ∧
    ¬ (Matroid.unif 1 3).IsDilateMagicPositive 1 ∧
    (Matroid.unif 1 3).mIndex = 2 := by
  have hlin : (Polynomial.X + 1 : ℝ[X]).IsMagicPositive := by
    simpa [Polynomial.magicBasis_def] using
      Polynomial.isMagicPositive_magicBasis (R := ℝ) (d := 1) (i := 0) (by omega)
  have hquad : ¬ ((Polynomial.X : ℝ[X]) ^ 2 + Polynomial.X + 1).IsMagicPositive := by
    set q : ℝ[X] := (Polynomial.X : ℝ[X]) ^ 2 + Polynomial.X + 1
    have hdeg : q.natDegree = 2 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le 2)
              ((Polynomial.natDegree_X_le (R := ℝ)).trans (by omega))))
          (by simp))
      · simp [q, Polynomial.coeff_one, Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1)]
    have hcoeff : q.magicCoeff 2 1 = -1 := by
      rw [Polynomial.magicCoeff_eq_sum hdeg.le (by omega)]
      simp [q, Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
    exact Polynomial.not_isMagicPositive_of_magicCoeff_neg (i := 1) hdeg (by omega) (by linarith)
  have hsq : IsMagicPositive {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
    let S : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
    refine ⟨(Polynomial.X + 1 : ℝ[X]) ^ 2, fun q ↦ ?_, ?_⟩
    · have hcount : ehrCount S q = (q + 1) * (q + 1) := by
        have hset : latticeSet S q =
            {z : Fin 2 → ℤ | (0 ≤ z 0 ∧ z 0 ≤ (q : ℤ)) ∧ (0 ≤ z 1 ∧ z 1 ≤ (q : ℤ))} := by
          ext z
          rw [mem_latticeSet, Set.mem_smul_set]
          constructor
          · rintro ⟨x, hx, hqx⟩
            have h0 : (z 0 : ℝ) = (q : ℝ) * x 0 := (congrFun hqx 0).symm
            have h1 : (z 1 : ℝ) = (q : ℝ) * x 1 := (congrFun hqx 1).symm
            have hx0 := hx 0; have hx1 := hx 1
            refine ⟨⟨by exact_mod_cast (h0 ▸ mul_nonneg (Nat.cast_nonneg q) hx0.1), ?_⟩,
              ⟨by exact_mod_cast (h1 ▸ mul_nonneg (Nat.cast_nonneg q) hx1.1), ?_⟩⟩
            · exact_mod_cast (h0 ▸ (mul_le_of_le_one_right (Nat.cast_nonneg q) hx0.2))
            · exact_mod_cast (h1 ▸ (mul_le_of_le_one_right (Nat.cast_nonneg q) hx1.2))
          · rintro ⟨⟨hz0, hz0u⟩, ⟨hz1, hz1u⟩⟩
            rcases Nat.eq_zero_or_pos q with rfl | hq
            · refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, funext fun i ↦ ?_⟩
              fin_cases i
              · simp [le_antisymm hz0u hz0]
              · simp [le_antisymm hz1u hz1]
            · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
              refine ⟨fun i ↦ (z i : ℝ) / (q : ℝ), fun i ↦ ?_, funext fun i ↦ ?_⟩
              · fin_cases i
                · exact ⟨div_nonneg (by exact_mod_cast hz0) hqpos.le,
                    (div_le_one hqpos).mpr (by exact_mod_cast hz0u)⟩
                · exact ⟨div_nonneg (by exact_mod_cast hz1) hqpos.le,
                    (div_le_one hqpos).mpr (by exact_mod_cast hz1u)⟩
              · simp [mul_div_cancel₀ _ hqpos.ne']
        let e : Fin (q + 1) × Fin (q + 1) ≃ latticeSet S q :=
          { toFun := fun p ↦
              ⟨![(p.1.val : ℤ), (p.2.val : ℤ)], by
                rw [hset]
                exact ⟨⟨by simp, by simp; omega⟩, ⟨by simp, by simp; omega⟩⟩⟩
            invFun := fun z ↦
              ⟨⟨(z.val 0).toNat, by
                  have hz := z.property
                  simp only [hset, Set.mem_ofPred_eq] at hz
                  omega⟩,
               ⟨(z.val 1).toNat, by
                  have hz := z.property
                  simp only [hset, Set.mem_ofPred_eq] at hz
                  omega⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
            right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
              have hz := z.property
              simp only [hset, Set.mem_ofPred_eq] at hz
              fin_cases i <;> simp [hz.1.1, hz.2.1] }
        rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e.symm,
          Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
      rw [hcount]
      simp [sq]
    · simpa [Polynomial.magicBasis_def] using
        Polynomial.isMagicPositive_magicBasis (R := ℝ) (d := 2) (i := 0) (by omega)
  have hu12_ehr : (Matroid.unif 1 2).IsEhrhartPoly (Polynomial.X + 1 : ℝ[X]) := fun t ↦ by
    rw [unif_one_two_ehrhartCount t]
    simp [Polynomial.eval_add]
  have hu12_mag : (Matroid.unif 1 2).IsDilateMagicPositive 1 := by
    rw [Matroid.isDilateMagicPositive_iff hu12_ehr 1]
    simpa using hlin
  have hu12 : (Matroid.unif 1 2).mIndex = 1 :=
    Matroid.mIndex_eq_of_isDilateMagicPositive hu12_ehr Nat.one_pos hu12_mag fun h ↦ by omega
  let p13 : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * ((Polynomial.X + 1) * (Polynomial.X + 2))
  have hu13_ehr : (Matroid.unif 1 3).IsEhrhartPoly p13 := fun t ↦ by
    rw [unif_one_three_ehrhartCount t]
    have hdiv : ((t + 1) * (t + 2) / 2 : ℕ) * 2 = (t + 1) * (t + 2) :=
      Nat.div_mul_cancel (Nat.even_mul_succ_self (t + 1)).two_dvd
    have hdivR : (((t + 1) * (t + 2) / 2 : ℕ) : ℝ) = ((t : ℝ) + 1) * ((t : ℝ) + 2) / 2 := by
      have hcast := congr_arg (Nat.cast (R := ℝ)) hdiv
      push_cast at hcast
      linarith
    rw [hdivR]
    simp [p13]; ring
  have hu13_one : ¬ (Matroid.unif 1 3).IsDilateMagicPositive 1 := by
    rw [Matroid.isDilateMagicPositive_iff hu13_ehr 1]
    have hcomp : p13.comp (Polynomial.C ((1 : ℕ) : ℝ) * Polynomial.X) = p13 := by simp
    rw [hcomp]
    have hmc : p13 =
        Polynomial.magicBasis ℝ 2 0 - Polynomial.C (1 / 2 : ℝ) * Polynomial.magicBasis ℝ 2 1 := by
      simp only [p13, Polynomial.magicBasis_def, pow_zero, one_mul, pow_one, Nat.sub_zero,
        show (2 : ℕ) - 1 = 1 by decide]
      have hfact : (Polynomial.X + 1 : ℝ[X]) * (Polynomial.X + 2) =
          Polynomial.C (2 : ℝ) * (Polynomial.X + 1) ^ 2 - Polynomial.X * (Polynomial.X + 1) := by
        rw [show (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 by rfl]
        ring
      rw [hfact, mul_sub, ← mul_assoc, ← Polynomial.C_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Polynomial.C_1, one_mul]
    have hdeg : p13.natDegree = 2 := by
      have h1 : ((Polynomial.X + 1 : ℝ[X]) * (Polynomial.X + 2)).natDegree = 2 := by
        have hm1 : (Polynomial.X + 1 : ℝ[X]).Monic := Polynomial.monic_X_add_C 1
        have hm2 : (Polynomial.X + 2 : ℝ[X]).Monic := Polynomial.monic_X_add_C 2
        rw [hm1.natDegree_mul' hm2.ne_zero, ← Polynomial.C_1, Polynomial.natDegree_X_add_C,
          show (2 : ℝ[X]) = Polynomial.C 2 from rfl, Polynomial.natDegree_X_add_C]
      rw [show p13 = Polynomial.C (1 / 2 : ℝ) * ((Polynomial.X + 1) * (Polynomial.X + 2)) from rfl,
        Polynomial.natDegree_C_mul (by norm_num), h1]
    have hcoeff : p13.magicCoeff 2 1 = -(1 / 2 : ℝ) := by
      rw [hmc, Polynomial.magicCoeff_sub, Polynomial.magicCoeff_C_mul,
        Polynomial.magicCoeff_magicBasis (by omega), Polynomial.magicCoeff_magicBasis (by omega)]
      norm_num
    exact Polynomial.not_isMagicPositive_of_magicCoeff_neg (i := 1) hdeg (by omega) (by linarith)
  have hu13_two : (Matroid.unif 1 3).IsDilateMagicPositive 2 := by
    rw [Matroid.isDilateMagicPositive_iff hu13_ehr 2]
    have hcomp : p13.comp (Polynomial.C ((2 : ℕ) : ℝ) * Polynomial.X) =
        Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1 := by
      dsimp only [p13]
      rw [show (2 : ℝ[X]) = Polynomial.C 2 by rfl]
      simp only [Polynomial.magicBasis_def, pow_zero, one_mul, pow_one, Nat.sub_zero,
        show (2 : ℕ) - 1 = 1 by decide, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Nat.cast_ofNat]
      have hfact : (Polynomial.C (2 : ℝ) * Polynomial.X + 1) *
          (Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (2 : ℝ)) =
          Polynomial.C (2 : ℝ) * ((Polynomial.X + 1) ^ 2 + Polynomial.X * (Polynomial.X + 1)) := by
        rw [show (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 by rfl]
        ring
      rw [hfact, ← mul_assoc, ← Polynomial.C_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Polynomial.C_1, one_mul]
    rw [hcomp]
    have hpos2 : (Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1).IsMagicPositiveAt 2 :=
      (Polynomial.isMagicPositiveAt_magicBasis (by omega)).add
        (Polynomial.isMagicPositiveAt_magicBasis (by omega))
    have hdeg2 : (Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1).natDegree = 2 := by
      refine le_antisymm hpos2.1 (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [show Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1 =
          2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1 from by
        simp [Polynomial.magicBasis_def]; ring]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1)]
    rwa [Polynomial.isMagicPositive_iff_of_natDegree_eq hdeg2]
  have hu13 : (Matroid.unif 1 3).mIndex = 2 :=
    Matroid.mIndex_eq_of_isDilateMagicPositive hu13_ehr (by omega) hu13_two fun _ ↦ hu13_one
  exact ⟨hlin, hquad, hsq, hu12, hu13_one, hu13⟩

end Witnesses

end LatticePolytope
