/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.MultipleGamma.Basic
public import PaperLib.NumberTheory.LSeries.HurwitzEulerMaclaurin
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Duke Polynomials, Adamchik's Identity, and the Duke–Imamoglu $L$-Function Formula

This module defines the Duke polynomials `Complex.dukePoly` and `Real.dukePoly` appearing in
Adamchik's derivative formula for the Hurwitz zeta function at non-positive integers and in
Duke–Imamoglu's formula for derivatives of Dirichlet $L$-functions at non-positive integers,
and gives a complete, axiom-free proof of both identities.

## Main declarations

* `Complex.dukePoly`, `Real.dukePoly`, `Real.ofReal_dukePoly`: the Duke polynomials
  $D_{k,l}(z) = \sum_{j=1}^{l} \binom{l - 1}{j - 1} (-1)^{j + k} (j - z)^{k - 1}$ for
  $k, l \ge 1$ (and $0$ when $k = 0$ or $l = 0$).
* `Real.dukePoly_eq_zero_of_lt`, `Real.dukePoly_one_add_one`, `Real.dukePoly_add_one`,
  `Real.dukePoly_two_one`, `Real.dukePoly_two_two`, `Complex.dukePoly_two_one`,
  `Complex.dukePoly_two_two`: vanishing for $k < l$, finite-difference recurrence, and
  low-order evaluations.
* `Real.contDiff_dukePoly`, `Real.iteratedDeriv_dukePoly_eq_zero`,
  `Real.sum_dukePoly_mul_choose`: smoothness, degree bound $\deg D_{k,l} \le k - l$, and the
  binomial recombination identity
  $\sum_{l=1}^{k} D_{k,l}(x) \binom{m + l - 1}{l - 1} = (x + m)^{k-1}$.
* `Real.deriv_hurwitzZetaPos_one_sub`, `Complex.deriv_hurwitzZetaPos_one_sub`: **Adamchik's
  identity** expressing $\partial_s \zeta(s, x)\big|_{s = 1 - k} - \zeta'(1 - k)$ for $k \ge 1$
  and $x > 0$ as $\sum_{l=1}^{k} D_{k,l}(x) \log \Gamma_l(x)$.
* `DirichletCharacter.LFunction_deriv_one_sub_nat_eq_dukePoly`: the **Duke–Imamoglu formula**
  expressing $L'(1 - k, \chi) + \log(N)\,L(1 - k, \chi)$ for any nontrivial Dirichlet character
  $\chi$ modulo $N$ and integer $k \ge 1$.

## References

* Joshua W. E. Farrell, *Wallis-type products with polynomial exponents and the Dirichlet beta
  function at negative integers*, arXiv:2608.29741 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff

/-! ### Generic ring identities for Duke polynomials -/

section DukeRing

private def dukePolyRing {R : Type*} [CommRing R] (k l : ℕ) (x : R) : R :=
  if k = 0 ∨ l = 0 then 0
  else ∑ j ∈ Finset.Icc 1 l,
    (Nat.choose (l - 1) (j - 1) : R) * (-1 : R) ^ (j + k) * ((j : R) - x) ^ (k - 1)

private lemma sum_choose_alternating_pow_add_eq_zero {R : Type*} [CommRing R] :
    ∀ (m d : ℕ), d < m → ∀ (y : R),
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : R) * (-1 : R) ^ i * (y + (i : R)) ^ d = 0 := by
  intro m
  induction m with
  | zero =>
    intro d hd
    omega
  | succ m ih =>
    intro d hd y
    have hsplit :
        ∑ i ∈ Finset.range (m + 2),
          (Nat.choose (m + 1) i : R) * (-1 : R) ^ i * (y + (i : R)) ^ d =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : R) * (-1 : R) ^ i * ((y + (i : R)) ^ d - (y + (i : R) + 1) ^ d) := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, add_zero, one_mul]
      have hpas :
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (i + 1) : R) * (-1 : R) ^ (i + 1) *
              (y + ((i + 1 : ℕ) : R)) ^ d =
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : R) * (-1 : R) ^ (i + 1) * (y + ((i + 1 : ℕ) : R)) ^ d +
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m (i + 1) : R) * (-1 : R) ^ (i + 1) * (y + ((i + 1 : ℕ) : R)) ^ d := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.choose_succ_succ m i, Nat.cast_add]; ring
      have htop :
          (∑ i ∈ Finset.range (m + 1),
            (Nat.choose m (i + 1) : R) * (-1 : R) ^ (i + 1) * (y + ((i + 1 : ℕ) : R)) ^ d) +
            y ^ d =
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : R) * (-1 : R) ^ i * (y + (i : R)) ^ d := by
        rw [Finset.sum_range_succ _ m, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
          Nat.cast_zero, zero_mul, zero_mul, add_zero]
        conv_rhs => rw [Finset.sum_range_succ' _ m]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero,
          add_zero, one_mul]
      have hleft :
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : R) * (-1 : R) ^ (i + 1) * (y + ((i + 1 : ℕ) : R)) ^ d =
          -∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : R) * (-1 : R) ^ i * (y + (i : R) + 1) ^ d := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ, Nat.cast_add, Nat.cast_one]; ring
      rw [hpas, add_assoc, htop, hleft, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    cases d with
    | zero => simp
    | succ d' =>
      have hdiff : ∀ i : ℕ, (y + (i : R)) ^ (d' + 1) - (y + (i : R) + 1) ^ (d' + 1) =
          -∑ a ∈ Finset.range (d' + 1), ((d' + 1).choose a : R) * (y + (i : R)) ^ a := by
        intro i
        rw [add_pow (y + (i : R)) 1 (d' + 1), Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
        rw [add_comm _ ((y + (i : R)) ^ (d' + 1)), sub_add_cancel_left]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ by rw [one_pow, mul_one, mul_comm]
      simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ham : a < m := by have := Finset.mem_range.mp ha; omega
      have hih := ih a ham y
      calc ∑ x ∈ Finset.range (m + 1),
            (Nat.choose m x : R) * (-1 : R) ^ x * (((d' + 1).choose a : R) * (y + (x : R)) ^ a)
          = ((d' + 1).choose a : R) * ∑ x ∈ Finset.range (m + 1),
              (Nat.choose m x : R) * (-1 : R) ^ x * (y + (x : R)) ^ a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = 0 := by rw [hih, mul_zero]

private lemma dukePolyRing_eq_zero_of_lt {R : Type*} [CommRing R] {k l : ℕ} (hkl : k < l)
    (x : R) : dukePolyRing k l x = 0 := by
  by_cases hk : k = 0
  · simp [dukePolyRing, hk]
  · rw [dukePolyRing, ite_eq_right_iff.mpr (by omega),
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hlt : k - 1 < l - 1 := by omega
    have hl1 : l = (l - 1) + 1 := by omega
    rw [hl1]
    have hsum := sum_choose_alternating_pow_add_eq_zero (l - 1) (k - 1) hlt ((1 : R) - x)
    calc ∑ j ∈ Finset.range (l - 1 + 1),
          (Nat.choose (l - 1 + 1 - 1) (1 + j - 1) : R) * (-1 : R) ^ (1 + j + k) *
            (((1 + j : ℕ) : R) - x) ^ (k - 1)
        = (-1 : R) ^ (1 + k) * ∑ j ∈ Finset.range (l - 1 + 1),
            (Nat.choose (l - 1) j : R) * (-1 : R) ^ j * (((1 : R) - x) + (j : R)) ^ (k - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.add_sub_cancel, show 1 + j - 1 = j by omega,
            show 1 + j + k = (1 + k) + j by omega, pow_add, Nat.cast_add, Nat.cast_one]
          ring
      _ = 0 := by rw [hsum, mul_zero]

private lemma dukePolyRing_one_add_one {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (x : R) :
    dukePolyRing k 1 (x + 1) = x ^ (k - 1) := by
  rw [dukePolyRing, ite_eq_right_iff.mpr (by omega)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_self, Nat.cast_one,
    one_mul]
  rw [show (1 : R) - (x + 1) = -x by ring,
    show (-x) ^ (k - 1) = (-1 : R) ^ (k - 1) * x ^ (k - 1) by
      rw [neg_eq_neg_one_mul, mul_pow],
    ← mul_assoc, ← pow_add, show 1 + k + (k - 1) = 2 * k by omega, pow_mul]
  norm_num

private lemma dukePolyRing_add_one {R : Type*} [CommRing R] {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x : R) :
    dukePolyRing k l (x + 1) - dukePolyRing k (l + 1) (x + 1) = dukePolyRing k l x := by
  rw [dukePolyRing, ite_eq_right_iff.mpr (by omega), dukePolyRing,
    ite_eq_right_iff.mpr (by omega), dukePolyRing, ite_eq_right_iff.mpr (by omega)]
  rw [← Finset.Ico_add_one_right_eq_Icc 1 l, ← Finset.Ico_add_one_right_eq_Icc 1 (l + 1)]
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [show ∑ j ∈ Finset.range l,
      (Nat.choose (l - 1) (1 + j - 1) : R) * (-1 : R) ^ (1 + j + k) *
        (((1 + j : ℕ) : R) - (x + 1)) ^ (k - 1) =
      ∑ j ∈ Finset.range (l + 1),
        (Nat.choose (l - 1) j : R) * (-1 : R) ^ (1 + j + k) *
          (((1 + j : ℕ) : R) - (x + 1)) ^ (k - 1) by
    rw [Finset.sum_range_succ _ l, Nat.choose_eq_zero_of_lt (by omega : l - 1 < l),
      Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [show 1 + j - 1 = j by omega]]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ' _ l]
  simp only [add_zero, Nat.sub_self, Nat.choose_zero_right, sub_self]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpas : (Nat.choose (l - 1) (j + 1) : R) - (Nat.choose l (j + 1) : R) =
      -(Nat.choose (l - 1) j : R) := by
    have hnat : Nat.choose l (j + 1) = Nat.choose (l - 1) j + Nat.choose (l - 1) (j + 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.choose_succ_succ]
    rw [hnat, Nat.cast_add]; ring
  rw [show 1 + (j + 1) - 1 = j + 1 by omega, show 1 + j - 1 = j by omega, ← sub_mul,
    ← sub_mul, hpas, show 1 + (j + 1) + k = (1 + j + k) + 1 by omega, pow_succ,
    show (((1 + (j + 1) : ℕ) : R) - (x + 1)) = (((1 + j : ℕ) : R) - x) by
      push_cast; ring]
  ring

end DukeRing

/-! ### Complex Duke polynomials -/

namespace Complex

/-- The Duke polynomial $D_{k,l}(z)$ for orders $k, l \in \mathbb{N}$ and complex argument
$z \in \mathbb{C}$, defined as $0$ when $k = 0$ or $l = 0$, and otherwise
$\sum_{j=1}^{l} \binom{l - 1}{j - 1} (-1)^{j + k} (j - z)^{k - 1}$. -/
noncomputable def dukePoly (k l : ℕ) (z : ℂ) : ℂ :=
  if k = 0 ∨ l = 0 then 0
  else ∑ j ∈ Finset.Icc 1 l,
    (Nat.choose (l - 1) (j - 1) : ℂ) * (-1 : ℂ) ^ (j + k) * ((j : ℂ) - z) ^ (k - 1)

/-- Definitional unfolding of `Complex.dukePoly`. -/
theorem dukePoly_def (k l : ℕ) (z : ℂ) :
    dukePoly k l z = if k = 0 ∨ l = 0 then 0 else
      ∑ j ∈ Finset.Icc 1 l,
        (Nat.choose (l - 1) (j - 1) : ℂ) * (-1 : ℂ) ^ (j + k) * ((j : ℂ) - z) ^ (k - 1) := by
  rfl

private lemma dukePoly_eq_dukePolyRing (k l : ℕ) (z : ℂ) :
    dukePoly k l z = dukePolyRing k l z := rfl

/-- At `k = 0`, `Complex.dukePoly 0 l z = 0`. -/
@[simp, grind =] theorem dukePoly_zero_left (l : ℕ) (z : ℂ) : dukePoly 0 l z = 0 := by
  simp [dukePoly_def]

/-- At `l = 0`, `Complex.dukePoly k 0 z = 0`. -/
@[simp, grind =] theorem dukePoly_zero_right (k : ℕ) (z : ℂ) : dukePoly k 0 z = 0 := by
  simp [dukePoly_def]

/-- Vanishing of `Complex.dukePoly k l z` whenever `k < l`. -/
theorem dukePoly_eq_zero_of_lt {k l : ℕ} (hkl : k < l) (z : ℂ) : dukePoly k l z = 0 :=
  dukePolyRing_eq_zero_of_lt hkl z

/-- Unit-shift base case `Complex.dukePoly k 1 (z + 1) = z ^ (k - 1)` for `1 ≤ k`. -/
theorem dukePoly_one_add_one {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    dukePoly k 1 (z + 1) = z ^ (k - 1) :=
  dukePolyRing_one_add_one hk z

/-- Finite-difference recurrence `D_{k,l}(z + 1) - D_{k,l+1}(z + 1) = D_{k,l}(z)`
for `1 ≤ k` and `1 ≤ l`. -/
theorem dukePoly_add_one {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (z : ℂ) :
    dukePoly k l (z + 1) - dukePoly k (l + 1) (z + 1) = dukePoly k l z :=
  dukePolyRing_add_one hk hl z

/-- Explicit evaluation `Complex.dukePoly 2 1 z = z - 1`. -/
theorem dukePoly_two_one (z : ℂ) : dukePoly 2 1 z = z - 1 := by
  rw [dukePoly_def, ite_eq_right_iff.mpr (by omega)]
  simp; ring

/-- Explicit evaluation `Complex.dukePoly 2 2 z = 1`. -/
theorem dukePoly_two_two (z : ℂ) : dukePoly 2 2 z = 1 := by
  rw [dukePoly_def, ite_eq_right_iff.mpr (by omega),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num

end Complex

/-! ### Real Duke polynomials -/

namespace Real

/-- The real Duke polynomial $D_{k,l}(x)$ for orders $k, l \in \mathbb{N}$ and $x \in \mathbb{R}$,
defined as $0$ when $k = 0$ or $l = 0$, and otherwise
$\sum_{j=1}^{l} \binom{l - 1}{j - 1} (-1)^{j + k} (j - x)^{k - 1}$. -/
noncomputable def dukePoly (k l : ℕ) (x : ℝ) : ℝ :=
  if k = 0 ∨ l = 0 then 0
  else ∑ j ∈ Finset.Icc 1 l,
    (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) * ((j : ℝ) - x) ^ (k - 1)

/-- Definitional unfolding of `Real.dukePoly`. -/
theorem dukePoly_def (k l : ℕ) (x : ℝ) :
    dukePoly k l x = if k = 0 ∨ l = 0 then 0 else
      ∑ j ∈ Finset.Icc 1 l,
        (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) * ((j : ℝ) - x) ^ (k - 1) := by
  rfl

private lemma dukePoly_eq_dukePolyRing (k l : ℕ) (x : ℝ) :
    dukePoly k l x = dukePolyRing k l x := rfl

/-- At `k = 0`, `Real.dukePoly 0 l x = 0`. -/
@[simp, grind =] theorem dukePoly_zero_left (l : ℕ) (x : ℝ) : dukePoly 0 l x = 0 := by
  simp [dukePoly_def]

/-- At `l = 0`, `Real.dukePoly k 0 x = 0`. -/
@[simp, grind =] theorem dukePoly_zero_right (k : ℕ) (x : ℝ) : dukePoly k 0 x = 0 := by
  simp [dukePoly_def]

/-- Compatibility with the complex embedding:
`(Real.dukePoly k l x : ℂ) = Complex.dukePoly k l (x : ℂ)`. -/
theorem ofReal_dukePoly (k l : ℕ) (x : ℝ) :
    (dukePoly k l x : ℂ) = Complex.dukePoly k l (x : ℂ) := by
  by_cases h : k = 0 ∨ l = 0
  · simp [dukePoly_def, Complex.dukePoly_def, h]
  · rw [dukePoly_def, Complex.dukePoly_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
    push_cast; rfl

/-- Vanishing of `Real.dukePoly k l x` whenever `k < l`. -/
theorem dukePoly_eq_zero_of_lt {k l : ℕ} (hkl : k < l) (x : ℝ) : dukePoly k l x = 0 :=
  dukePolyRing_eq_zero_of_lt hkl x

/-- Unit-shift base case `Real.dukePoly k 1 (x + 1) = x ^ (k - 1)` for `1 ≤ k`. -/
theorem dukePoly_one_add_one {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    dukePoly k 1 (x + 1) = x ^ (k - 1) :=
  dukePolyRing_one_add_one hk x

/-- Finite-difference recurrence `D_{k,l}(x + 1) - D_{k,l+1}(x + 1) = D_{k,l}(x)`
for `1 ≤ k` and `1 ≤ l`. -/
theorem dukePoly_add_one {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x : ℝ) :
    dukePoly k l (x + 1) - dukePoly k (l + 1) (x + 1) = dukePoly k l x :=
  dukePolyRing_add_one hk hl x

/-- Explicit evaluation `Real.dukePoly 2 1 x = x - 1`. -/
theorem dukePoly_two_one (x : ℝ) : dukePoly 2 1 x = x - 1 := by
  rw [dukePoly_def, ite_eq_right_iff.mpr (by omega)]
  simp; ring

/-- Explicit evaluation `Real.dukePoly 2 2 x = 1`. -/
theorem dukePoly_two_two (x : ℝ) : dukePoly 2 2 x = 1 := by
  rw [dukePoly_def, ite_eq_right_iff.mpr (by omega),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num

/-- Smoothness (`ContDiff ℝ ⊤`) of `Real.dukePoly k l`. -/
theorem contDiff_dukePoly (k l : ℕ) : ContDiff ℝ ⊤ (dukePoly k l) := by
  by_cases h : k = 0 ∨ l = 0
  · rw [show dukePoly k l = fun _ ↦ (0 : ℝ) from funext fun x ↦ by
      rw [dukePoly_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]]
    exact contDiff_const
  · rw [show dukePoly k l = fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 l,
        (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) *
          ((j : ℝ) - x) ^ (k - 1) from funext fun x ↦ by
      rw [dukePoly_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]]
    refine ContDiff.sum fun j _ ↦ ?_
    exact contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (k - 1))

private lemma iteratedDeriv_dukePoly_of_lt {k l r : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hr : r < k)
    (x : ℝ) :
    iteratedDeriv r (dukePoly k l) x =
      ((k - 1).descFactorial r : ℝ) * dukePoly (k - r) l x := by
  have hfn : dukePoly k l = fun y : ℝ ↦ ∑ j ∈ Finset.Icc 1 l,
      (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) * ((j : ℝ) - y) ^ (k - 1) :=
    funext fun y ↦ by rw [dukePoly_def, ite_eq_right_iff.mpr (by omega)]
  have hcd : ∀ j ∈ Finset.Icc 1 l, ContDiffAt ℝ r (fun y : ℝ ↦
      (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) * ((j : ℝ) - y) ^ (k - 1)) x :=
    fun j _ ↦ ((contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (k - 1))).of_le
      le_top).contDiffAt
  rw [hfn, iteratedDeriv_fun_sum hcd, dukePoly_def, ite_eq_right_iff.mpr (by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  have hshift : (fun y : ℝ ↦ ((j : ℝ) - y) ^ (k - 1)) =
      fun y : ℝ ↦ ((fun u : ℝ ↦ u ^ (k - 1)) ((j : ℝ) - y)) := rfl
  rw [hshift, congr_fun (iteratedDeriv_comp_const_sub r (fun u : ℝ ↦ u ^ (k - 1)) (j : ℝ)) x,
    smul_eq_mul, iteratedDeriv_pow (k - 1) r]
  have hpow : (-1 : ℝ) ^ (j + k) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (j + (k - r)) := by
    rw [← pow_add, show j + k + r = j + (k - r) + 2 * r by omega, pow_add, pow_mul]; norm_num
  rw [show k - 1 - r = k - r - 1 by omega]
  calc (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) *
        ((-1 : ℝ) ^ r * (((k - 1).descFactorial r : ℝ) * ((j : ℝ) - x) ^ (k - r - 1)))
      = ((k - 1).descFactorial r : ℝ) * ((Nat.choose (l - 1) (j - 1) : ℝ) *
          ((-1 : ℝ) ^ (j + k) * (-1 : ℝ) ^ r) * ((j : ℝ) - x) ^ (k - r - 1)) := by ring
    _ = ((k - 1).descFactorial r : ℝ) * ((Nat.choose (l - 1) (j - 1) : ℝ) *
          (-1 : ℝ) ^ (j + (k - r)) * ((j : ℝ) - x) ^ (k - r - 1)) := by rw [hpow]

/-- Annihilation of higher derivatives of `Real.dukePoly k l` for `k - l < r`:
`iteratedDeriv r (dukePoly k l) x = 0`. -/
theorem iteratedDeriv_dukePoly_eq_zero {k l r : ℕ} (h : k - l < r) (x : ℝ) :
    iteratedDeriv r (dukePoly k l) x = 0 := by
  by_cases h0 : k = 0 ∨ l = 0
  · rw [show dukePoly k l = fun _ ↦ (0 : ℝ) from funext fun y ↦ by
      rw [dukePoly_def, ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn]]
    cases r with
    | zero => simp
    | succ r' => simp
  · have hk : 1 ≤ k := by omega
    have hl : 1 ≤ l := by omega
    rcases lt_or_ge r k with hr | hr
    · rw [iteratedDeriv_dukePoly_of_lt hk hl hr x, dukePoly_eq_zero_of_lt (by omega : k - r < l),
        mul_zero]
    · have hfn : dukePoly k l = fun y : ℝ ↦ ∑ j ∈ Finset.Icc 1 l,
          (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) * ((j : ℝ) - y) ^ (k - 1) :=
        funext fun y ↦ by rw [dukePoly_def, ite_eq_right_iff.mpr fun hn ↦ absurd hn h0]
      have hcd : ∀ j ∈ Finset.Icc 1 l, ContDiffAt ℝ r (fun y : ℝ ↦
          (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) * ((j : ℝ) - y) ^ (k - 1)) x :=
        fun j _ ↦ ((contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (k - 1))).of_le
          le_top).contDiffAt
      rw [hfn, iteratedDeriv_fun_sum hcd]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [iteratedDeriv_const_mul_field]
      have hshift : (fun y : ℝ ↦ ((j : ℝ) - y) ^ (k - 1)) =
          fun y : ℝ ↦ ((fun u : ℝ ↦ u ^ (k - 1)) ((j : ℝ) - y)) := rfl
      rw [hshift, congr_fun (iteratedDeriv_comp_const_sub r (fun u : ℝ ↦ u ^ (k - 1)) (j : ℝ)) x,
        smul_eq_mul, iteratedDeriv_pow (k - 1) r,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k - 1 < r)]
      simp

/-- Binomial recombination identity for Duke polynomials:
$\sum_{l=1}^{k} D_{k,l}(x) \binom{m + l - 1}{l - 1} = (x + m)^{k - 1}$ for all $k \ge 1$
and $m \in \mathbb{N}$. -/
theorem sum_dukePoly_mul_choose {k : ℕ} (hk : 1 ≤ k) (x : ℝ) (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, dukePoly k l x * (Nat.choose (m + l - 1) (l - 1) : ℝ) =
      (x + (m : ℝ)) ^ (k - 1) := by
  induction m generalizing x with
  | zero =>
    have h0 : ∑ l ∈ Finset.Icc 1 k,
        dukePoly k l x * (Nat.choose (0 + l - 1) (l - 1) : ℝ) =
        ∑ l ∈ Finset.Icc 1 k, (dukePoly k l (x + 1) - dukePoly k (l + 1) (x + 1)) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [zero_add, Nat.choose_self, Nat.cast_one, mul_one, dukePoly_add_one hk hl1 x]
    rw [h0, ← Finset.Ico_add_one_right_eq_Icc 1 k, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    have htel : ∑ i ∈ Finset.range k,
        (dukePoly k (1 + i) (x + 1) - dukePoly k (1 + i + 1) (x + 1)) =
        dukePoly k 1 (x + 1) - dukePoly k (k + 1) (x + 1) := by
      simpa only [add_assoc, add_zero, show 1 + k = k + 1 by omega] using
        Finset.sum_range_sub' (fun i ↦ dukePoly k (1 + i) (x + 1)) k
    rw [htel, dukePoly_one_add_one hk x, dukePoly_eq_zero_of_lt (Nat.lt_succ_self k) (x + 1),
      sub_zero, Nat.cast_zero, add_zero]
  | succ m ih =>
    have hsub : ∑ l ∈ Finset.Icc 1 k,
        dukePoly k l x * (Nat.choose (m + 1 + l - 1) (l - 1) : ℝ) =
        (∑ l ∈ Finset.Icc 1 k, dukePoly k l (x + 1) * (Nat.choose (m + l) (l - 1) : ℝ)) -
        ∑ l ∈ Finset.Icc 1 k, dukePoly k (l + 1) (x + 1) * (Nat.choose (m + l) (l - 1) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [show m + 1 + l - 1 = m + l by omega, ← sub_mul, dukePoly_add_one hk hl1 x]
    have hshift :
        ∑ l ∈ Finset.Icc 1 k, dukePoly k (l + 1) (x + 1) * (Nat.choose (m + l) (l - 1) : ℝ) =
        ∑ l ∈ Finset.Icc 2 k, dukePoly k l (x + 1) * (Nat.choose (m + l - 1) (l - 2) : ℝ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc 1 k, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        show Finset.range k = Finset.range ((k - 1) + 1) from congrArg Finset.range (by omega),
        Finset.sum_range_succ _ (k - 1)]
      rw [show 1 + (k - 1) + 1 = k + 1 by omega,
        dukePoly_eq_zero_of_lt (Nat.lt_succ_self k) (x + 1), zero_mul, add_zero]
      rw [← Finset.Ico_add_one_right_eq_Icc 2 k, Finset.sum_Ico_eq_sum_range,
        show k + 1 - 2 = k - 1 by omega]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 1 + i + 1 = 2 + i by omega, show m + (1 + i) = m + (2 + i) - 1 by omega,
        show 1 + i - 1 = 2 + i - 2 by omega]
    rw [hsub, hshift, ← Finset.add_sum_Ioc_eq_sum_Icc hk,
      show Finset.Ioc 1 k = Finset.Icc 2 k from rfl, add_sub_assoc, ← Finset.sum_sub_distrib]
    have hrew : (dukePoly k 1 (x + 1) * (Nat.choose (m + 1) (1 - 1) : ℝ) +
        ∑ l ∈ Finset.Icc 2 k, (dukePoly k l (x + 1) * (Nat.choose (m + l) (l - 1) : ℝ) -
          dukePoly k l (x + 1) * (Nat.choose (m + l - 1) (l - 2) : ℝ))) =
        ∑ l ∈ Finset.Icc 1 k, dukePoly k l (x + 1) * (Nat.choose (m + l - 1) (l - 1) : ℝ) := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc hk, show Finset.Ioc 1 k = Finset.Icc 2 k from rfl]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
        have hpas : (Nat.choose (m + l) (l - 1) : ℝ) - (Nat.choose (m + l - 1) (l - 2) : ℝ) =
            (Nat.choose (m + l - 1) (l - 1) : ℝ) := by
          have hn : Nat.choose (m + l) (l - 1) =
              Nat.choose (m + l - 1) (l - 2) + Nat.choose (m + l - 1) (l - 1) := by
            conv_lhs =>
              rw [show m + l = (m + l - 1) + 1 by omega, show l - 1 = (l - 2) + 1 by omega,
                Nat.choose_succ_succ]
            rw [Nat.succ_eq_add_one, show (l - 2) + 1 = l - 1 by omega]
          rw [hn, Nat.cast_add]; ring
        rw [← mul_sub, hpas]
    rw [hrew, ih (x + 1), Nat.cast_add, Nat.cast_one]
    ring

/-! ### Adamchik's identity on `(0, ∞)` -/

private noncomputable def adamchikLHS (k : ℕ) (x : ℝ) : ℝ :=
  (deriv (HurwitzZeta.hurwitzZetaPos x) (1 - (k : ℂ))).re -
    (deriv riemannZeta (1 - (k : ℂ))).re

private noncomputable def adamchikRHS (k : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 k, dukePoly k l x * Real.log (multGamma l x)

private lemma log_multGamma_add_one {l : ℕ} (hl : 1 ≤ l) {x : ℝ} (hx : 0 < x) :
    Real.log (multGamma l (x + 1)) =
      Real.log (multGamma l x) - Real.log (multGamma (l - 1) x) := by
  by_cases hl1 : l = 1
  · subst hl1
    rw [multGamma_one, Real.Gamma_add_one hx.ne',
      Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', ← multGamma_one,
      show multGamma 0 x = x⁻¹ by
        rw [multGamma_def, Complex.multGamma_zero, ← Complex.ofReal_inv, Complex.ofReal_re],
      Real.log_inv]
    ring
  · have hm : 1 ≤ l - 1 := by omega
    have h1 : l = (l - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [multGamma_succ_add_one hm hx,
      Real.log_div (multGamma_pos hx).ne' (multGamma_pos hx).ne', ← h1]

private lemma adamchikRHS_add_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    adamchikRHS k (x + 1) - adamchikRHS k x = x ^ (k - 1) * Real.log x := by
  have h1 : adamchikRHS k (x + 1) =
      (∑ l ∈ Finset.Icc 1 k, dukePoly k l (x + 1) * Real.log (multGamma l x)) -
      ∑ l ∈ Finset.Icc 1 k, dukePoly k l (x + 1) * Real.log (multGamma (l - 1) x) := by
    rw [adamchikRHS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [log_multGamma_add_one (Finset.mem_Icc.mp hl).1 hx, mul_sub]
  have h2 :
      ∑ l ∈ Finset.Icc 1 k, dukePoly k l (x + 1) * Real.log (multGamma (l - 1) x) =
      dukePoly k 1 (x + 1) * Real.log (multGamma 0 x) +
        ∑ l ∈ Finset.Icc 1 k, dukePoly k (l + 1) (x + 1) * Real.log (multGamma l x) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hk, show Finset.Ioc 1 k = Finset.Icc 2 k from rfl,
      Nat.sub_self]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc 2 k, ← Finset.Ico_add_one_right_eq_Icc 1 k,
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      show Finset.range k = Finset.range ((k - 1) + 1) from congrArg Finset.range (by omega),
      Finset.sum_range_succ _ (k - 1), show k + 1 - 2 = k - 1 by omega,
      show 1 + (k - 1) + 1 = k + 1 by omega,
      dukePoly_eq_zero_of_lt (Nat.lt_succ_self k) (x + 1), zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show 2 + i - 1 = 1 + i by omega, show 2 + i = 1 + i + 1 by omega]
  have h0 : dukePoly k 1 (x + 1) * Real.log (multGamma 0 x) = -(x ^ (k - 1) * Real.log x) := by
    rw [dukePoly_one_add_one hk x, show multGamma 0 x = x⁻¹ by
      rw [multGamma_def, Complex.multGamma_zero, ← Complex.ofReal_inv, Complex.ofReal_re],
      Real.log_inv, mul_neg]
  have hdiff : ∑ l ∈ Finset.Icc 1 k,
      (dukePoly k l (x + 1) * Real.log (multGamma l x) -
        dukePoly k (l + 1) (x + 1) * Real.log (multGamma l x)) = adamchikRHS k x := by
    rw [adamchikRHS]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← sub_mul, dukePoly_add_one hk (Finset.mem_Icc.mp hl).1 x]
  rw [h1, h2, h0, sub_add_eq_sub_sub, sub_neg_eq_add, add_comm _ (x ^ (k - 1) * Real.log x),
    add_sub_assoc, add_sub_assoc, ← Finset.sum_sub_distrib, hdiff, sub_self, add_zero]

private lemma adamchikLHS_add_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    adamchikLHS k (x + 1) - adamchikLHS k x = x ^ (k - 1) * Real.log x := by
  let s₀ : ℂ := 1 - (k : ℂ)
  have hs₀ : s₀ ≠ 1 := fun h ↦
    Nat.cast_ne_zero.mpr (by omega) (by linear_combination -h : (k : ℂ) = 0)
  have hfn : HurwitzZeta.hurwitzZetaPos (x + 1) =
      fun s ↦ HurwitzZeta.hurwitzZetaPos x s - (x : ℂ) ^ (-s) :=
    funext (HurwitzZeta.hurwitzZetaPos_add_one hx)
  have hd_pow : HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ (-s))
      (-(((x ^ (k - 1) * Real.log x : ℝ) : ℂ))) s₀ := by
    have h0 := (hasDerivAt_neg s₀).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    convert h0 using 1
    have hs_eq : -s₀ = ((k - 1 : ℕ) : ℂ) := by
      dsimp [s₀]; rw [Nat.cast_sub hk, Nat.cast_one]; ring
    rw [hs_eq, Complex.cpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_log hx.le]
    push_cast; ring
  have hd_hz := (HurwitzZeta.differentiableAt_hurwitzZetaPos hx hs₀).hasDerivAt
  have hd_sub := hd_hz.fun_sub hd_pow
  have hderiv : deriv (HurwitzZeta.hurwitzZetaPos (x + 1)) s₀ =
      deriv (HurwitzZeta.hurwitzZetaPos x) s₀ + (((x ^ (k - 1) * Real.log x : ℝ) : ℂ)) := by
    rw [hfn, hd_sub.deriv, hd_hz.deriv]; ring
  have hre := congrArg Complex.re hderiv
  rw [Complex.add_re, Complex.ofReal_re] at hre
  dsimp only [adamchikLHS, s₀]
  linarith

private lemma sum_range_choose_neg_one_pow_mul_sub {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range k,
      (-1 : ℝ) ^ (k + 1 - r) * ((k + 1).choose r : ℝ) * ((k - r : ℕ) : ℝ) = 1 := by
  have h0 := sum_choose_alternating_pow_add_eq_zero (k + 1) 1 (by omega : 1 < k + 1) (-(k : ℝ))
  simp only [pow_one] at h0
  rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k] at h0
  have hterm_k : (Nat.choose (k + 1) k : ℝ) * (-1 : ℝ) ^ k * (-(k : ℝ) + (k : ℝ)) = 0 := by
    simp
  have hterm_k1 :
      (Nat.choose (k + 1) (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) *
        (-(k : ℝ) + ((k + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ (k + 1) := by
    simp
  rw [hterm_k, add_zero, hterm_k1] at h0
  have hmul := congrArg ((-1 : ℝ) ^ k * ·) h0
  rw [mul_zero, mul_add, Finset.mul_sum] at hmul
  have htail : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num
  have hsum_eq : ∑ r ∈ Finset.range k,
      (-1 : ℝ) ^ k * ((Nat.choose (k + 1) r : ℝ) * (-1 : ℝ) ^ r * (-(k : ℝ) + (r : ℝ))) =
      ∑ r ∈ Finset.range k,
        (-1 : ℝ) ^ (k + 1 - r) * ((k + 1).choose r : ℝ) * ((k - r : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := (Finset.mem_range.mp hr).le
    rw [Nat.cast_sub hrk]
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (k + 1 - r)) := by
      have hmul2 : (-1 : ℝ) ^ (k + 1 - r) * (-1 : ℝ) ^ (2 * r) = -((-1 : ℝ) ^ (k + r)) := by
        rw [← pow_add, show k + 1 - r + 2 * r = (k + r) + 1 by omega, pow_succ]; ring
      have h2r : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      rw [h2r, mul_one] at hmul2
      rw [← pow_add]; linarith
    calc (-1 : ℝ) ^ k * ((Nat.choose (k + 1) r : ℝ) * (-1 : ℝ) ^ r * (-(k : ℝ) + (r : ℝ)))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ r) * ((k + 1).choose r : ℝ) * (-((k : ℝ) - (r : ℝ))) := by
          ring
      _ = (-((-1 : ℝ) ^ (k + 1 - r))) * ((k + 1).choose r : ℝ) * (-((k : ℝ) - (r : ℝ))) := by
          rw [hpow]
      _ = (-1 : ℝ) ^ (k + 1 - r) * ((k + 1).choose r : ℝ) * ((k : ℝ) - (r : ℝ)) := by ring
  rw [htail, hsum_eq] at hmul
  linarith

private lemma contDiffOn_adamchikRHS_Ioi (k : ℕ) :
    ContDiffOn ℝ ⊤ (adamchikRHS k) (Set.Ioi 0) :=
  ContDiffOn.sum fun l _ ↦
    (contDiff_dukePoly k l).contDiffOn.mul (contDiffOn_log_multGamma_Ioi l)

private lemma iteratedDeriv_adamchikRHS_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1) (adamchikRHS k) x =
      ((k - 1).factorial : ℝ) * (HurwitzZeta.hurwitzZetaPos x 2).re := by
  have hfn : adamchikRHS k = ∑ l ∈ Finset.Icc 1 k,
      (fun y : ℝ ↦ dukePoly k l y * Real.log (multGamma l y)) := by
    ext y; simp [adamchikRHS]
  have hcd_term : ∀ l ∈ Finset.Icc 1 k, ContDiffAt ℝ (k + 1)
      (fun y : ℝ ↦ dukePoly k l y * Real.log (multGamma l y)) x := fun l _ ↦
    ((contDiff_dukePoly k l).contDiffAt (x := x) |>.of_le le_top).mul
      (((contDiffOn_log_multGamma_Ioi l).contDiffAt (Ioi_mem_nhds hx)).of_le le_top)
  rw [hfn, iteratedDeriv_sum hcd_term]
  have hmul : ∀ l ∈ Finset.Icc 1 k,
      iteratedDeriv (k + 1) (fun y : ℝ ↦ dukePoly k l y * Real.log (multGamma l y)) x =
      ∑ r ∈ Finset.range (k + 2),
        ((k + 1).choose r : ℝ) * iteratedDeriv r (dukePoly k l) x *
          iteratedDeriv (k + 1 - r) (fun y : ℝ ↦ Real.log (multGamma l y)) x := by
    intro l _
    have h1 := ((contDiff_dukePoly k l).contDiffAt (x := x)).of_le
      (le_top : ((k + 1 : ℕ) : ℕ∞ω) ≤ ⊤)
    have h2 := ((contDiffOn_log_multGamma_Ioi l).contDiffAt (Ioi_mem_nhds hx)).of_le
      (le_top : ((k + 1 : ℕ) : ℕ∞ω) ≤ ⊤)
    simpa only [nsmul_eq_mul, Pi.mul_def] using iteratedDeriv_mul h1 h2
  rw [Finset.sum_congr rfl hmul]
  let g : ℕ × ℕ → ℕ → ℝ := fun p m ↦
    ((k + 1).choose p.2 : ℝ) * iteratedDeriv p.2 (dukePoly k p.1) x *
      ((-1 : ℝ) ^ (k + 1 - p.2) * ((k - p.2).factorial : ℝ) *
        (Nat.choose (m + p.1 - 1) (p.1 - 1) : ℝ) / (x + (m : ℝ)) ^ (k + 1 - p.2))
  let S : ℕ × ℕ → ℝ := fun p ↦
    ((k + 1).choose p.2 : ℝ) * iteratedDeriv p.2 (dukePoly k p.1) x *
      iteratedDeriv (k + 1 - p.2) (fun y : ℝ ↦ Real.log (multGamma p.1 y)) x
  have hterm_hasSum : ∀ p ∈ (Finset.Icc 1 k) ×ˢ (Finset.range (k + 2)), HasSum (g p) (S p) := by
    rintro ⟨l, r⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hl, hr⟩
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlk : l ≤ k := (Finset.mem_Icc.mp hl).2
    rcases le_or_gt r (k - l) with hrl | hrl
    · have hs : l + 1 ≤ k + 1 - r := by omega
      have hhas := hasSum_iteratedDeriv_log_multGamma hl1 hs hx
      rw [show k + 1 - r - 1 = k - r by omega] at hhas
      exact hhas.mul_left (((k + 1).choose r : ℝ) * iteratedDeriv r (dukePoly k l) x)
    · have hzero : iteratedDeriv r (dukePoly k l) x = 0 :=
        iteratedDeriv_dukePoly_eq_zero hrl x
      have hg0 : g (l, r) = 0 := funext fun m ↦ by simp [g, hzero]
      have hS0 : S (l, r) = 0 := by simp [S, hzero]
      rw [hg0, hS0]; exact hasSum_zero
  have hsum_hasSum := hasSum_sum hterm_hasSum
  have hcoeff : ∀ m : ℕ, (∑ l ∈ Finset.Icc 1 k, ∑ r ∈ Finset.range (k + 2), g (l, r) m) =
      ((k - 1).factorial : ℝ) * (1 / (x + (m : ℝ)) ^ 2) := by
    intro m
    have hcut : ∀ l ∈ Finset.Icc 1 k,
        (∑ r ∈ Finset.range (k + 2), g (l, r) m) = ∑ r ∈ Finset.range k, g (l, r) m := by
      intro l hl
      have hlk : l ≤ k := (Finset.mem_Icc.mp hl).2
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k]
      have hk0 : g (l, k) m = 0 := by
        simp [g, iteratedDeriv_dukePoly_eq_zero (by omega : k - l < k) x]
      have hk1 : g (l, k + 1) m = 0 := by
        simp [g, iteratedDeriv_dukePoly_eq_zero (by omega : k - l < k + 1) x]
      rw [hk0, hk1, add_zero, add_zero]
    rw [Finset.sum_congr rfl hcut, Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range k,
        (∑ l ∈ Finset.Icc 1 k, g (l, r) m) =
        ((k - 1).factorial : ℝ) * ((-1 : ℝ) ^ (k + 1 - r) * ((k + 1).choose r : ℝ) *
          ((k - r : ℕ) : ℝ)) * (1 / (x + (m : ℝ)) ^ 2) := by
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      have hinner_sum : ∑ l ∈ Finset.Icc 1 k,
          iteratedDeriv r (dukePoly k l) x * (Nat.choose (m + l - 1) (l - 1) : ℝ) =
          ((k - 1).descFactorial r : ℝ) * (x + (m : ℝ)) ^ (k - 1 - r) := by
        have hsum_fn : (fun y : ℝ ↦ ∑ l ∈ Finset.Icc 1 k,
            dukePoly k l y * (Nat.choose (m + l - 1) (l - 1) : ℝ)) =
            fun y : ℝ ↦ (y + (m : ℝ)) ^ (k - 1) :=
          funext fun y ↦ sum_dukePoly_mul_choose hk y m
        have hcd_l : ∀ l ∈ Finset.Icc 1 k, ContDiffAt ℝ r
            (fun y : ℝ ↦ dukePoly k l y * (Nat.choose (m + l - 1) (l - 1) : ℝ)) x :=
          fun l _ ↦ ((contDiff_dukePoly k l).contDiffAt (x := x) |>.of_le le_top).mul
            contDiffAt_const
        have h1 := congrFun (congrArg (iteratedDeriv r) hsum_fn) x
        rw [iteratedDeriv_fun_sum hcd_l] at h1
        simp_rw [iteratedDeriv_mul_const_field] at h1
        rw [h1]
        have hshift : (fun y : ℝ ↦ (y + (m : ℝ)) ^ (k - 1)) =
            fun y : ℝ ↦ (fun u : ℝ ↦ u ^ (k - 1)) (y + (m : ℝ)) := rfl
        rw [hshift,
          congr_fun (iteratedDeriv_comp_add_const r (fun u : ℝ ↦ u ^ (k - 1)) (m : ℝ)) x,
          iteratedDeriv_pow (k - 1) r]
      have hfac : ((k - 1).descFactorial r : ℝ) * ((k - r).factorial : ℝ) =
          ((k - 1).factorial : ℝ) * ((k - r : ℕ) : ℝ) := by
        have h1 : (k - 1 - r).factorial * (k - 1).descFactorial r = (k - 1).factorial :=
          Nat.factorial_mul_descFactorial (by omega : r ≤ k - 1)
        have h2 : (k - r).factorial = (k - r) * (k - 1 - r).factorial := by
          rw [show k - r = (k - 1 - r) + 1 by omega, Nat.factorial_succ]
        have h1r : ((k - 1 - r).factorial : ℝ) * ((k - 1).descFactorial r : ℝ) =
            ((k - 1).factorial : ℝ) := by exact_mod_cast h1
        have h2r : ((k - r).factorial : ℝ) = ((k - r : ℕ) : ℝ) * ((k - 1 - r).factorial : ℝ) := by
          exact_mod_cast h2
        rw [h2r]; linear_combination ((k - r : ℕ) : ℝ) * h1r
      have hxm_ne : x + (m : ℝ) ≠ 0 := by positivity
      have hpow_div : (x + (m : ℝ)) ^ (k - 1 - r) / (x + (m : ℝ)) ^ (k + 1 - r) =
          1 / (x + (m : ℝ)) ^ 2 := by
        rw [show k + 1 - r = (k - 1 - r) + 2 by omega, pow_add]
        field_simp [pow_ne_zero (k - 1 - r) hxm_ne, pow_ne_zero 2 hxm_ne]
      calc ∑ l ∈ Finset.Icc 1 k, g (l, r) m
          = ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ (k + 1 - r) * ((k - r).factorial : ℝ) /
              (x + (m : ℝ)) ^ (k + 1 - r) *
              ∑ l ∈ Finset.Icc 1 k,
                iteratedDeriv r (dukePoly k l) x * (Nat.choose (m + l - 1) (l - 1) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by dsimp only [g]; ring
        _ = ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ (k + 1 - r) *
              (((k - 1).descFactorial r : ℝ) * ((k - r).factorial : ℝ)) *
              ((x + (m : ℝ)) ^ (k - 1 - r) / (x + (m : ℝ)) ^ (k + 1 - r)) := by
            rw [hinner_sum]; ring
        _ = ((k - 1).factorial : ℝ) * ((-1 : ℝ) ^ (k + 1 - r) * ((k + 1).choose r : ℝ) *
              ((k - r : ℕ) : ℝ)) * (1 / (x + (m : ℝ)) ^ 2) := by
            rw [hfac, hpow_div]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_range_choose_neg_one_pow_mul_sub hk, mul_one]
  have hsum_eval : HasSum (fun m : ℕ ↦ ((k - 1).factorial : ℝ) * (1 / (x + (m : ℝ)) ^ 2))
      (∑ l ∈ Finset.Icc 1 k, ∑ r ∈ Finset.range (k + 2), S (l, r)) := by
    rw [← Finset.sum_product]
    exact hsum_hasSum.congr_fun fun m ↦ by rw [Finset.sum_product]; exact (hcoeff m).symm
  have hzeta := (HurwitzZeta.hasSum_hurwitzZetaPos_two hx).mul_left ((k - 1).factorial : ℝ)
  exact (hsum_eval.unique hzeta).symm ▸ rfl

private lemma eq_zero_of_periodic_iteratedDeriv_eq_zero {H : ℝ → ℝ}
    (hcd : ContDiffOn ℝ ⊤ H (Set.Ioi 0))
    (hper : ∀ x : ℝ, 0 < x → H (x + 1) = H x) (h1 : H 1 = 0) :
    ∀ n : ℕ, (∀ x : ℝ, 0 < x → iteratedDeriv (n + 1) H x = 0) →
      ∀ x : ℝ, 0 < x → H x = 0 := by
  intro n
  induction n with
  | zero =>
    intro hder x hx
    have hdiff : DifferentiableOn ℝ H (Set.Ioi 0) := hcd.differentiableOn (by simp)
    have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      hdiff (fun y hy ↦ by simpa only [Pi.zero_apply, ← iteratedDeriv_one] using hder y hy)
      hx (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    rw [hconst, h1]
  | succ n ih =>
    intro hder
    have hd_iter : ∀ m : ℕ, DifferentiableOn ℝ (iteratedDeriv m H) (Set.Ioi 0) := fun m ↦
      (hcd.differentiableOn_iteratedDerivWithin (by simp : ((m : ℕ∞ω) < ⊤))
        isOpen_Ioi.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
    have hconst_h : ∀ {y : ℝ}, y ∈ Set.Ioi 0 →
        iteratedDeriv (n + 1) H y = iteratedDeriv (n + 1) H 1 := fun {y} hy ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (hd_iter (n + 1)) (fun z hz ↦ by
          simpa only [Pi.zero_apply, ← iteratedDeriv_succ] using hder z hz)
        hy (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    let C : ℝ := iteratedDeriv (n + 1) H 1
    have hderiv_u : ∀ y : ℝ, 0 < y → deriv (iteratedDeriv n H) y = C := fun y hy ↦ by
      rw [← iteratedDeriv_succ]
      exact hconst_h hy
    have hv_diff : DifferentiableOn ℝ (fun y : ℝ ↦ iteratedDeriv n H y - C * y) (Set.Ioi 0) :=
      (hd_iter n).sub (differentiableOn_const C |>.mul differentiableOn_id)
    have hv_deriv : Set.EqOn (deriv (fun y : ℝ ↦ iteratedDeriv n H y - C * y)) 0 (Set.Ioi 0) := by
      intro y hy
      have hy_diff := ((hd_iter n) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)
      have hsub := hy_diff.hasDerivAt.fun_sub ((hasDerivAt_id' y).const_mul C)
      rw [Pi.zero_apply, hsub.deriv, mul_one, hderiv_u y hy, sub_self]
    have hv_eq := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      hv_diff hv_deriv (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    have hev : (fun y : ℝ ↦ H (y + 1)) =ᶠ[𝓝 (1 : ℝ)] H :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds zero_lt_one) fun y hy ↦ hper y hy
    have hu_eq : iteratedDeriv n H 2 = iteratedDeriv n H 1 := by
      have hsh := congr_fun (iteratedDeriv_comp_add_const n H 1) 1
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at hsh
      rw [← hsh, hev.iteratedDeriv_eq n]
    have hC0 : C = 0 := by linarith
    dsimp only [C] at hC0
    refine ih fun y hy ↦ ?_
    rw [hconst_h hy, hC0]

private lemma iteratedDeriv_zero_fun (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, funext fun u ↦ ih u, deriv_const]

/-- **Adamchik's identity** (real form): for every integer $k \ge 1$ and $x > 0$,
$$\mathrm{Re}\,\partial_s \zeta(s, x)\big|_{s = 1 - k} - \mathrm{Re}\,\zeta'(1 - k)
= \sum_{l=1}^{k} D_{k,l}(x)\,\log \Gamma_l(x).$$ -/
theorem deriv_hurwitzZetaPos_one_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    (deriv (HurwitzZeta.hurwitzZetaPos x) (1 - (k : ℂ))).re -
      (deriv riemannZeta (1 - (k : ℂ))).re =
      ∑ l ∈ Finset.Icc 1 k, Real.dukePoly k l x * Real.log (Real.multGamma l x) := by
  let H : ℝ → ℝ := fun y ↦ adamchikRHS k y - adamchikLHS k y
  have hcd : ContDiffOn ℝ ⊤ H (Set.Ioi 0) :=
    (contDiffOn_adamchikRHS_Ioi k).sub
      ((HurwitzZeta.contDiffOn_deriv_hurwitzZetaPos_one_sub k hk).sub contDiffOn_const)
  have hper : ∀ y : ℝ, 0 < y → H (y + 1) = H y := by
    intro y hy
    have hA := adamchikRHS_add_one hk hy
    have hB := adamchikLHS_add_one hk hy
    dsimp only [H]; linarith
  have h1 : H 1 = 0 := by
    have hR : adamchikRHS k 1 = 0 := by
      rw [adamchikRHS]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [multGamma_eval_one]
    have hL : adamchikLHS k 1 = 0 := by
      rw [adamchikLHS, show HurwitzZeta.hurwitzZetaPos 1 = riemannZeta from
        funext HurwitzZeta.hurwitzZetaPos_one, sub_self]
    dsimp only [H]; rw [hR, hL, sub_zero]
  have hder : ∀ y : ℝ, 0 < y → iteratedDeriv (k + 1) H y = 0 := by
    intro y hy
    have hcdR : ContDiffAt ℝ (k + 1) (adamchikRHS k) y :=
      ((contDiffOn_adamchikRHS_Ioi k).contDiffAt (Ioi_mem_nhds hy)).of_le le_top
    have hcdL0 : ContDiffAt ℝ (k + 1)
        (fun u : ℝ ↦ (deriv (HurwitzZeta.hurwitzZetaPos u) (1 - (k : ℂ))).re) y :=
      ((HurwitzZeta.contDiffOn_deriv_hurwitzZetaPos_one_sub k hk).contDiffAt
        (Ioi_mem_nhds hy)).of_le le_top
    have hcdL : ContDiffAt ℝ (k + 1) (adamchikLHS k) y := hcdL0.sub contDiffAt_const
    have hderL : iteratedDeriv (k + 1) (adamchikLHS k) y =
        ((k - 1).factorial : ℝ) * (HurwitzZeta.hurwitzZetaPos y 2).re := by
      have hconst0 :
          iteratedDeriv (k + 1) (fun _ : ℝ ↦ (deriv riemannZeta (1 - (k : ℂ))).re) y = 0 := by
        rw [iteratedDeriv_succ',
          show deriv (fun _ : ℝ ↦ (deriv riemannZeta (1 - (k : ℂ))).re) = fun _ ↦ (0 : ℝ) from
            funext fun _ ↦ deriv_const _ _]
        exact iteratedDeriv_zero_fun k y
      rw [show adamchikLHS k = fun u : ℝ ↦
            (deriv (HurwitzZeta.hurwitzZetaPos u) (1 - (k : ℂ))).re -
              (deriv riemannZeta (1 - (k : ℂ))).re from rfl,
        iteratedDeriv_fun_sub hcdL0 contDiffAt_const, hconst0, sub_zero]
      exact HurwitzZeta.iteratedDeriv_deriv_hurwitzZetaPos_one_sub hk hy
    rw [show H = fun u : ℝ ↦ adamchikRHS k u - adamchikLHS k u from rfl,
      iteratedDeriv_fun_sub hcdR hcdL, iteratedDeriv_adamchikRHS_eq hk hy, hderL, sub_self]
  have hH0 := eq_zero_of_periodic_iteratedDeriv_eq_zero hcd hper h1 k hder x hx
  exact (sub_eq_zero.mp hH0).symm

end Real

namespace Complex

/-- **Adamchik's identity** (complex form): for every integer $k \ge 1$ and real $x > 0$,
$$\partial_s \zeta(s, x)\big|_{s = 1 - k} - \zeta'(1 - k)
= \sum_{l=1}^{k} D_{k,l}(x)\,\log \Gamma_l(x).$$ -/
theorem deriv_hurwitzZetaPos_one_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    deriv (HurwitzZeta.hurwitzZetaPos x) (1 - (k : ℂ)) - deriv riemannZeta (1 - (k : ℂ)) =
      ∑ l ∈ Finset.Icc 1 k, Complex.dukePoly k l x * (Real.log (Real.multGamma l x) : ℂ) := by
  have him_x : (deriv (HurwitzZeta.hurwitzZetaPos x) (1 - (k : ℂ))).im = 0 :=
    HurwitzZeta.deriv_hurwitzZetaPos_one_sub_im_eq_zero hk hx
  have him_1 : (deriv riemannZeta (1 - (k : ℂ))).im = 0 := by
    rw [← show HurwitzZeta.hurwitzZetaPos 1 = riemannZeta from
      funext HurwitzZeta.hurwitzZetaPos_one]
    exact HurwitzZeta.deriv_hurwitzZetaPos_one_sub_im_eq_zero hk zero_lt_one
  have hreal_lhs :
      (((deriv (HurwitzZeta.hurwitzZetaPos x) (1 - (k : ℂ))).re -
          (deriv riemannZeta (1 - (k : ℂ))).re : ℝ) : ℂ) =
      deriv (HurwitzZeta.hurwitzZetaPos x) (1 - (k : ℂ)) - deriv riemannZeta (1 - (k : ℂ)) := by
    apply Complex.ext
    · simp
    · simp [him_x, him_1]
  rw [← hreal_lhs, Real.deriv_hurwitzZetaPos_one_sub hk hx]
  push_cast
  refine Finset.sum_congr rfl fun l _ ↦ by rw [Real.ofReal_dukePoly]

end Complex

/-! ### Duke–Imamoglu formula for Dirichlet L-functions -/

namespace DirichletCharacter

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) :
    ∑ j : ZMod N, f j = ∑ r ∈ Finset.range N, f (r : ZMod N) := by
  have huniv : (Finset.univ : Finset (ZMod N)) =
      (Finset.range N).image (Nat.cast : ℕ → ZMod N) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
    exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  rw [huniv, Finset.sum_image]
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- **Duke–Imamoglu formula**: for any nontrivial Dirichlet character $\chi$ modulo $N$ and any
integer $k \ge 1$,
$$L'(1 - k, \chi) + \log(N)\,L(1 - k, \chi)
= N^{k - 1} \sum_{l=1}^{k} \sum_{r=1}^{N}
    \chi(r)\,D_{k,l}\!\left(\frac{r}{N}\right)\,\log \Gamma_l\!\left(\frac{r}{N}\right).$$ -/
theorem LFunction_deriv_one_sub_nat_eq_dukePoly {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    deriv (DirichletCharacter.LFunction χ) (1 - (k : ℂ)) +
        Complex.log (N : ℂ) * DirichletCharacter.LFunction χ (1 - (k : ℂ)) =
      (N : ℂ) ^ (k - 1) * ∑ l ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 N,
        χ r * Complex.dukePoly k l ((r : ℂ) / N) *
          (Real.log (Real.multGamma l ((r : ℝ) / N)) : ℂ) := by
  have hN1 : N ≠ 1 := by
    rintro rfl
    apply hχ
    ext a
    simp [Subsingleton.elim a 1]
  have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
  have hN0_R : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN0_C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN1
  let S : ℂ → ℂ := fun s ↦
    ∑ r ∈ Finset.Icc 1 (N - 1), χ r * HurwitzZeta.hurwitzZetaPos ((r : ℝ) / N) s
  have hL_eq : DirichletCharacter.LFunction χ = fun s ↦ (N : ℂ) ^ (-s) * S s := by
    ext s
    rw [DirichletCharacter.LFunction, ZMod.LFunction]
    congr 1
    dsimp only [S]
    rw [sum_zmod_eq_sum_range,
      show Finset.range N = Finset.range ((N - 1) + 1) from congrArg Finset.range (by omega),
      Finset.sum_range_succ' _ (N - 1)]
    simp only [Nat.cast_zero, MulChar.map_zero, zero_mul, add_zero]
    rw [← Finset.Ico_add_one_right_eq_Icc 1 (N - 1), Finset.sum_Ico_eq_sum_range,
      show N - 1 + 1 - 1 = N - 1 by omega]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i + 1 < N := by have := Finset.mem_range.mp hi; omega
    have hr_pos : 0 < ((i + 1 : ℕ) : ℝ) / N := by positivity
    have hr_le : ((i + 1 : ℕ) : ℝ) / N ≤ 1 :=
      (div_le_one hN0_R).mpr (Nat.cast_le.mpr hiN.le)
    rw [show 1 + i = i + 1 by omega, ZMod.toAddCircle_apply, ZMod.val_natCast_of_lt hiN,
      HurwitzZeta.hurwitzZetaPos_eq_hurwitzZeta ⟨hr_pos, hr_le⟩ s]
  let s₀ : ℂ := 1 - (k : ℂ)
  have hs₀ : s₀ ≠ 1 := fun h ↦
    Nat.cast_ne_zero.mpr (by omega) (by linear_combination -h : (k : ℂ) = 0)
  have hs_eq : -s₀ = ((k - 1 : ℕ) : ℂ) := by
    dsimp [s₀]; rw [Nat.cast_sub hk, Nat.cast_one]; ring
  have hd_N : HasDerivAt (fun s : ℂ ↦ (N : ℂ) ^ (-s))
      (-((N : ℂ) ^ (k - 1) * Complex.log (N : ℂ))) s₀ := by
    have h0 := (hasDerivAt_neg s₀).const_cpow (Or.inl hN0_C)
    convert h0 using 1
    rw [hs_eq, Complex.cpow_natCast]; ring
  have hd_S : HasDerivAt S
      (∑ r ∈ Finset.Icc 1 (N - 1),
        χ r * deriv (HurwitzZeta.hurwitzZetaPos ((r : ℝ) / N)) s₀) s₀ := by
    refine HasDerivAt.fun_sum fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : 0 < (r : ℝ) / N := by positivity
    exact ((HurwitzZeta.differentiableAt_hurwitzZetaPos hr_pos hs₀).hasDerivAt).const_mul (χ r)
  have hd_prod := hd_N.fun_mul hd_S
  have hderiv_L : deriv (DirichletCharacter.LFunction χ) s₀ +
      Complex.log (N : ℂ) * DirichletCharacter.LFunction χ s₀ =
      (N : ℂ) ^ (k - 1) * ∑ r ∈ Finset.Icc 1 (N - 1),
        χ r * deriv (HurwitzZeta.hurwitzZetaPos ((r : ℝ) / N)) s₀ := by
    rw [hL_eq, hd_prod.deriv]
    dsimp only
    rw [show (N : ℂ) ^ (-s₀) = (N : ℂ) ^ (k - 1) by rw [hs_eq, Complex.cpow_natCast]]
    ring
  have hsum_chi : ∑ r ∈ Finset.Icc 1 (N - 1), χ r = 0 := by
    have htot := χ.sum_eq_zero_of_ne_one hχ
    rw [sum_zmod_eq_sum_range,
      show Finset.range N = Finset.range ((N - 1) + 1) from congrArg Finset.range (by omega),
      Finset.sum_range_succ' _ (N - 1)] at htot
    simp only [Nat.cast_zero, MulChar.map_zero, add_zero] at htot
    rw [← Finset.Ico_add_one_right_eq_Icc 1 (N - 1), Finset.sum_Ico_eq_sum_range,
      show N - 1 + 1 - 1 = N - 1 by omega]
    simpa only [add_comm 1] using htot
  have hdiff_zeta :
      (∑ r ∈ Finset.Icc 1 (N - 1), χ r * deriv (HurwitzZeta.hurwitzZetaPos ((r : ℝ) / N)) s₀) =
      ∑ r ∈ Finset.Icc 1 (N - 1), χ r *
        (deriv (HurwitzZeta.hurwitzZetaPos ((r : ℝ) / N)) s₀ - deriv riemannZeta s₀) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_chi, zero_mul, sub_zero]
  rw [hderiv_L, hdiff_zeta]
  congr 1
  have hadam :
      ∑ r ∈ Finset.Icc 1 (N - 1), χ r *
        (deriv (HurwitzZeta.hurwitzZetaPos ((r : ℝ) / N)) s₀ - deriv riemannZeta s₀) =
      ∑ r ∈ Finset.Icc 1 (N - 1), χ r * ∑ l ∈ Finset.Icc 1 k,
        Complex.dukePoly k l ((r : ℂ) / N) * (Real.log (Real.multGamma l ((r : ℝ) / N)) : ℂ) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : 0 < (r : ℝ) / N := by positivity
    rw [Complex.deriv_hurwitzZetaPos_one_sub hk hr_pos]
    push_cast; rfl
  rw [hadam]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hIcc : Finset.Icc 1 N = Finset.Icc 1 ((N - 1) + 1) := by congr 1; omega
  rw [hIcc, Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1)]
  have hN_zero : χ ((N - 1 + 1 : ℕ) : ZMod N) *
      Complex.dukePoly k l (((N - 1 + 1 : ℕ) : ℂ) / N) *
      (Real.log (Real.multGamma l (((N - 1 + 1 : ℕ) : ℝ) / N)) : ℂ) = 0 := by
    rw [show N - 1 + 1 = N by omega, ZMod.natCast_self, MulChar.map_zero, zero_mul, zero_mul]
  rw [hN_zero, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

end DirichletCharacter
