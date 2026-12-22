/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.FVector
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial `e`-Polynomials, `e`-Vectors, and Dehn–Sommerville Symmetry

This module develops the combinatorial $e$-polynomial and $e$-vector of finite downward-closed
families $\Delta : \mathrm{LowerSet}(\mathrm{Finset}\,\iota)$ and finite abstract simplicial
complexes $\Gamma : \mathrm{AbstractSimplicialComplex}\,\iota$, together with face-dimension,
augmented face and facet finsets, maximum face cardinality, and the alternating $f$-vector
characterization of Dehn–Sommerville symmetry. All results are proved under standard Lean axioms.

## Main definitions

- `LowerSet.ePolynomial`, `LowerSet.eVector`: combinatorial $e$-polynomial and $e$-vector entries
  for finite downward-closed families.
- `AbstractSimplicialComplex.faceDim`: combinatorial face dimension $|F| - 1 \in \mathbb{Z}$.
- `AbstractSimplicialComplex.augFacesFinset`, `AbstractSimplicialComplex.facetsFinset`,
  `AbstractSimplicialComplex.maxFaceCard`: augmented face finset, facet finset, and maximum face
  cardinality of a finite abstract simplicial complex.
- `AbstractSimplicialComplex.ePolynomial`, `AbstractSimplicialComplex.eCoeff`,
  `AbstractSimplicialComplex.IsDehnSommerville`: simplicial $e$-polynomial, $e$-vector entries,
  and Dehn–Sommerville symmetry.

## Main results

- `LowerSet.ePolynomial_eq_sum_eVector`, `LowerSet.eVector_eq_sum_faceCount`,
  `LowerSet.isDehnSommerville_iff_eVector_eq`: monomial and binomial expansions of the $e$-vector
  and alternating $f$-vector characterization of Dehn–Sommerville symmetry for lower sets.
- `AbstractSimplicialComplex.faceCount_fin_zero`,
  `AbstractSimplicialComplex.faceCount_ofSetLowerSet_eq_augFaceCount`,
  `AbstractSimplicialComplex.dimension_eq_maxFaceCard_sub_one`: face-count and dimension bridges.
- `AbstractSimplicialComplex.eCoeff_maxFaceCard`,
  `AbstractSimplicialComplex.eCoeff_maxFaceCard_pos`,
  `AbstractSimplicialComplex.hVector_ofSetLowerSet_eq_hNumber`,
  `AbstractSimplicialComplex.isDehnSommerville_iff_eCoeff_eq`,
  `AbstractSimplicialComplex.isDehnSommerville_of_isEulerianSphere`: simplicial $h$-vector and
  $e$-vector Dehn–Sommerville characterizations and Eulerian sphere sufficiency.
- `AbstractSimplicialComplex.sum_alternating_choose_mul_choose`,
  `AbstractSimplicialComplex.isDehnSommerville_bot_iff`,
  `AbstractSimplicialComplex.dimension_top_of_nonempty`,
  `AbstractSimplicialComplex.ePolynomial_top`,
  `AbstractSimplicialComplex.not_isDehnSommerville_top`,
  `AbstractSimplicialComplex.isDehnSommerville_simplexBoundaryUniv`,
  `AbstractSimplicialComplex.eCoeff_simplexBoundaryUniv`,
  `AbstractSimplicialComplex.eCoeff_simplexBoundaryUniv_of_even`: explicit evaluations for `⊥`,
  `⊤`, and `simplexBoundaryUniv`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Revised ed., Cambridge Studies in Advanced
  Mathematics 39, Cambridge University Press, 1998, doi:10.1017/cbo9780511608681,
  ISBN 0-521-56674-6.
* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics
  227, Springer, New York, 2005, doi:10.1007/b138602.
* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics 41,
  Birkhäuser, Boston, 1996, doi:10.1007/b139094.
* Wayne A. Johnson, *Exponential Hilbert series and hierarchical log-linear models*,
  arXiv:2211.03765 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace LowerSet
section EPolynomial
variable {ι : Type*} [Fintype ι]

/-- The combinatorial `e`-polynomial `∑_{i=0}^d faceCount(Δ, i) (X - 1)^i` in `Polynomial ℤ`. -/
noncomputable def ePolynomial (Δ : LowerSet (Finset ι)) (d : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (Δ.faceCount i : ℤ) * (Polynomial.X - 1) ^ i

/-- Definitional formula for `LowerSet.ePolynomial`. -/
theorem ePolynomial_def (Δ : LowerSet (Finset ι)) (d : ℕ) :
    Δ.ePolynomial d = ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (Δ.faceCount i : ℤ) * (Polynomial.X - 1) ^ i := by
  rfl

/-- The `k`-th `e`-vector entry `[X^k] E_Δ(X; d)` of `Δ : LowerSet (Finset ι)` at rank `d`. -/
noncomputable def eVector (Δ : LowerSet (Finset ι)) (d k : ℕ) : ℤ := (Δ.ePolynomial d).coeff k

/-- Definitional formula for `LowerSet.eVector`. -/
theorem eVector_def (Δ : LowerSet (Finset ι)) (d k : ℕ) :
    Δ.eVector d k = (Δ.ePolynomial d).coeff k := by
  rfl

/-- The `k`-th coefficient of `Δ.ePolynomial d` is `Δ.eVector d k`. -/
@[simp, grind =] theorem coeff_ePolynomial (Δ : LowerSet (Finset ι)) (d k : ℕ) :
    (Δ.ePolynomial d).coeff k = Δ.eVector d k := by
  rw [eVector_def]

/-- The empty lower set `⊥` has zero `e`-polynomial at every rank `d`. -/
@[simp, grind =] theorem ePolynomial_bot (d : ℕ) :
    (⊥ : LowerSet (Finset ι)).ePolynomial d = 0 := by simp [ePolynomial_def]

/-- The empty lower set `⊥` has identically zero `e`-vector at every rank `d`. -/
@[simp, grind =] theorem eVector_bot (d k : ℕ) :
    (⊥ : LowerSet (Finset ι)).eVector d k = 0 := by simp [eVector_def]

private lemma coeff_X_sub_one_pow {m n : ℕ} :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ m).coeff n =
      if n ≤ m then (-1 : ℤ) ^ (m - n) * m.choose n else 0 := by
  have hterm (i : ℕ) : ((Polynomial.X : Polynomial ℤ) ^ i * (-1) ^ (m - i) *
      (m.choose i : Polynomial ℤ)).coeff n =
        if n = i then (-1 : ℤ) ^ (m - i) * (m.choose i : ℤ) else 0 := by
    rw [show (Polynomial.X : Polynomial ℤ) ^ i * (-1) ^ (m - i) * (m.choose i : Polynomial ℤ) =
        Polynomial.C ((-1 : ℤ) ^ (m - i) * (m.choose i : ℤ)) * Polynomial.X ^ i by
        simp [mul_assoc, mul_comm],
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp
  rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Every `e`-vector entry `Δ.eVector d k` above rank `d` (`d < k`) vanishes. -/
theorem eVector_eq_zero_of_gt {Δ : LowerSet (Finset ι)} {d k : ℕ} (hk : d < k) :
    Δ.eVector d k = 0 := by
  rw [eVector_def, ePolynomial_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi ↦ by
    have hik : ¬ k ≤ i := by have := Finset.mem_range.mp hi; omega
    simp [coeff_X_sub_one_pow, hik]

/-- Monomial expansion `Δ.ePolynomial d = ∑ k ∈ Finset.range (d + 1), C (Δ.eVector d k) * X ^ k`. -/
theorem ePolynomial_eq_sum_eVector (Δ : LowerSet (Finset ι)) (d : ℕ) :
    Δ.ePolynomial d =
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (Δ.eVector d k) * Polynomial.X ^ k := by
  ext n; rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hn
  · exact coeff_ePolynomial Δ d n
  · rw [coeff_ePolynomial]; exact eVector_eq_zero_of_gt (by omega)

/-- Binomial `f`-vector formula for `Δ.eVector d k` when `k ≤ d`. -/
theorem eVector_eq_sum_faceCount {Δ : LowerSet (Finset ι)} {d k : ℕ} (hk : k ≤ d) :
    Δ.eVector d k =
      ∑ i ∈ Finset.Icc k d, (-1 : ℤ) ^ (i - k) * (Δ.faceCount i : ℤ) * (i.choose k : ℤ) := by
  rw [eVector_def, ePolynomial_def, Polynomial.finsetSum_coeff]
  have hpart : Finset.range (d + 1) = Finset.range k ∪ Finset.Icc k d := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc k d) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_eq_zero fun i hi ↦ by
    simp [coeff_X_sub_one_pow, not_le_of_gt (Finset.mem_range.mp hi)],
    zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hi).1 h]; ring

private theorem sum_range_triangle {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (i + 1), f i j) =
      ∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d - j + 1), f (j + m) j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := d + 1)]
    conv_rhs =>
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one, add_zero,
        Finset.sum_congr rfl fun j hj ↦ by
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show d + 1 - j + 1 = (d - j + 1) + 1 by omega, Finset.sum_range_succ,
            show j + (d - j + 1) = d + 1 by omega],
        Finset.sum_add_distrib]
    rw [add_assoc]

private theorem X_pow_eq_sum_choose_mul_X_sub_one_pow (n : ℕ) :
    (Polynomial.X : Polynomial ℤ) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (n.choose m : ℤ) * (Polynomial.X - 1) ^ m := by
  have h := add_pow (Polynomial.X - 1 : Polynomial ℤ) 1 n
  rw [sub_add_cancel] at h
  rw [h]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [one_pow, mul_one, mul_comm, Polynomial.C_eq_natCast]

private theorem ePolynomial_eq_sum_hVector (Δ : LowerSet (Finset ι)) (d : ℕ) :
    Δ.ePolynomial d = ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (Δ.hVector d j) * Polynomial.X ^ (d - j) * (Polynomial.X - 1) ^ j := by
  have hexp : Δ.ePolynomial d = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (i + 1),
      Polynomial.C (((d - j).choose (i - j) : ℤ) * Δ.hVector d j) * (Polynomial.X - 1) ^ i := by
    rw [ePolynomial_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [faceCount_eq_sum_hVector (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      map_sum, Finset.sum_mul]
  rw [hexp, sum_range_triangle]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm, X_pow_eq_sum_choose_mul_X_sub_one_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.add_sub_cancel_left, map_mul, pow_add]; ring

private theorem sum_alt_faceCount_eq_sum_hVector (Δ : LowerSet (Finset ι)) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
        Polynomial.C ((-1 : ℤ) ^ (d - k) * (Δ.faceCount k : ℤ)) * Polynomial.X ^ k) =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (Δ.hVector d (d - j)) * Polynomial.X ^ (d - j) * (Polynomial.X - 1) ^ j := by
  have hlhs : (∑ k ∈ Finset.range (d + 1),
        Polynomial.C ((-1 : ℤ) ^ (d - k) * (Δ.faceCount k : ℤ)) * Polynomial.X ^ k) =
      ∑ l ∈ Finset.range (d + 1),
        Polynomial.C (Δ.hVector d l) * Polynomial.X ^ l * (Polynomial.X - 1) ^ (d - l) := by
    have hexp : ∀ k ∈ Finset.range (d + 1),
        Polynomial.C ((-1 : ℤ) ^ (d - k) * (Δ.faceCount k : ℤ)) * Polynomial.X ^ k =
          ∑ l ∈ Finset.range (k + 1),
            Polynomial.C ((-1 : ℤ) ^ (d - k) * (((d - l).choose (k - l) : ℤ) * Δ.hVector d l)) *
              Polynomial.X ^ k := fun k hk ↦ by
      rw [faceCount_eq_sum_hVector (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        Finset.mul_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hexp, sum_range_triangle]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbinom : (Polynomial.X - 1 : Polynomial ℤ) ^ (d - l) = ∑ m ∈ Finset.range (d - l + 1),
        Polynomial.C ((-1 : ℤ) ^ (d - l - m) * ((d - l).choose m : ℤ)) * Polynomial.X ^ m := by
      rw [sub_eq_add_neg, add_pow]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_assoc, mul_comm]
    rw [hbinom, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.add_sub_cancel_left, ← Nat.sub_add_eq, pow_add]
    simp only [map_mul]; ring
  rw [hlhs, ← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show d + 1 - 1 - j = d - j by omega, show d - (d - j) = j by omega]

private theorem eq_zero_of_sum_X_pow_mul_X_sub_one_pow_eq_zero {d : ℕ} {c : ℕ → ℤ}
    (hsum : ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (c i) * Polynomial.X ^ (d - i) * (Polynomial.X - 1) ^ i = 0) :
    ∀ j ≤ d, c j = 0 := by
  have hsub : (Polynomial.X - 1 : Polynomial ℤ).comp (Polynomial.X + 1) = Polynomial.X := by
    simp [Polynomial.sub_comp]
  have hcomp := congrArg (fun p : Polynomial ℤ ↦ p.comp (Polynomial.X + 1)) hsum
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, hsub, Polynomial.zero_comp] at hcomp
  intro j; induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjd; have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff j) hcomp
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single j] at hcoeff
    · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero] at hcoeff; simpa using hcoeff
    · intro i hi hij; have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [ih i hlt hid, map_zero, zero_mul, zero_mul, Polynomial.coeff_zero]
      · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)) hnot

/-- **Dehn–Sommerville characterization of the `e`-vector**: `Δ.IsDehnSommerville d` holds iff
`Δ.eVector d k = (-1) ^ (d - k) * Δ.faceCount k` for all `k ≤ d`. -/
theorem isDehnSommerville_iff_eVector_eq {Δ : LowerSet (Finset ι)} {d : ℕ} :
    Δ.IsDehnSommerville d ↔
      ∀ k ≤ d, Δ.eVector d k = (-1 : ℤ) ^ (d - k) * (Δ.faceCount k : ℤ) := by
  have hpoly_eq : (∀ k ≤ d, Δ.eVector d k = (-1 : ℤ) ^ (d - k) * (Δ.faceCount k : ℤ)) ↔
      Δ.ePolynomial d = ∑ k ∈ Finset.range (d + 1),
        Polynomial.C ((-1 : ℤ) ^ (d - k) * (Δ.faceCount k : ℤ)) * Polynomial.X ^ k := by
    rw [ePolynomial_eq_sum_eVector]
    refine ⟨fun h ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))], fun heq k hk ↦ ?_⟩
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) heq
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hc
    exact hc
  rw [isDehnSommerville_iff, hpoly_eq, ePolynomial_eq_sum_hVector, sum_alt_faceCount_eq_sum_hVector]
  refine ⟨fun hDS ↦ Finset.sum_congr rfl fun j hj ↦ by
    rw [hDS j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))], fun heq j hj ↦ ?_⟩
  have hsub : ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (Δ.hVector d i - Δ.hVector d (d - i)) *
        Polynomial.X ^ (d - i) * (Polynomial.X - 1) ^ i = 0 := by
    have hdiff := sub_eq_zero.mpr heq; rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 2 with i; rw [map_sub]; ring
  exact sub_eq_zero.mp (eq_zero_of_sum_X_pow_mul_X_sub_one_pow_eq_zero hsub j hj)

end EPolynomial
end LowerSet

namespace AbstractSimplicialComplex

/-! ### Face Dimensions and Augmented Face Counts -/

section FaceDimAndCounts
variable {ι : Type*}

/-- Combinatorial dimension `|F| - 1 ∈ ℤ` of a finite vertex subset `F : Finset ι`. -/
def faceDim (F : Finset ι) : ℤ := (F.card : ℤ) - 1

/-- Definitional formula for `AbstractSimplicialComplex.faceDim`. -/
theorem faceDim_def (F : Finset ι) : faceDim F = (F.card : ℤ) - 1 := by
  rfl

/-- The empty subset `∅` has combinatorial face dimension `-1`. -/
@[simp, grind =] theorem faceDim_empty : faceDim (∅ : Finset ι) = -1 := by simp [faceDim_def]

/-- Adding `1` to `faceDim F` recovers `(F.card : ℤ)`. -/
@[simp, grind =] theorem faceDim_add_one (F : Finset ι) : faceDim F + 1 = F.card :=
  sub_add_cancel (F.card : ℤ) 1

/-- Every singleton `{v}` has combinatorial face dimension `0`. -/
@[simp, grind =] theorem faceDim_singleton (v : ι) : faceDim ({v} : Finset ι) = 0 := by
  simp [faceDim_def]

/-- The empty subset `∅` belongs to `Γ.faceIdeal.ofSetLowerSet`. -/
theorem empty_mem_ofSetLowerSet_faceIdeal (Γ : AbstractSimplicialComplex ι) :
    (∅ : Finset ι) ∈ Γ.faceIdeal.ofSetLowerSet := by
  rw [LowerSet.mem_ofSetLowerSet, Finset.coe_empty]
  exact Γ.toPreAbstractSimplicialComplex.empty_mem_faceIdeal

/-- For every abstract simplicial complex `Γ`, `Γ.faceIdeal.ofSetLowerSet ≠ ⊥`. -/
theorem ofSetLowerSet_faceIdeal_ne_bot (Γ : AbstractSimplicialComplex ι) :
    Γ.faceIdeal.ofSetLowerSet ≠ ⊥ :=
  LowerSet.empty_mem_finset_iff_ne_bot.mp (empty_mem_ofSetLowerSet_faceIdeal Γ)

/-- Membership in `Γ.faceIdeal.ofSetLowerSet` holds iff `F = ∅` or `F ∈ Γ`. -/
theorem mem_ofSetLowerSet_faceIdeal_iff {Γ : AbstractSimplicialComplex ι} {F : Finset ι} :
    F ∈ Γ.faceIdeal.ofSetLowerSet ↔ F = ∅ ∨ F ∈ Γ := by
  rw [LowerSet.mem_ofSetLowerSet, coe_mem_faceIdeal_iff]

section Fintype
variable [Fintype ι]

/-- At cardinality `0`, `Γ.faceIdeal.ofSetLowerSet.faceCount 0 = 1`, counting `∅`. -/
theorem faceCount_ofSetLowerSet_zero (Γ : AbstractSimplicialComplex ι) :
    Γ.faceIdeal.ofSetLowerSet.faceCount 0 = 1 :=
  LowerSet.faceCount_zero_of_ne_bot (ofSetLowerSet_faceIdeal_ne_bot Γ)

/-- On a finite vertex type `ι`, `Γ.faceCount 0` equals `Fintype.card ι`. -/
theorem faceCount_fin_zero (Γ : AbstractSimplicialComplex ι) :
    Γ.faceCount 0 = Fintype.card ι := by
  classical
  have heq : {σ : Finset ι | σ ∈ Γ.toPreAbstractSimplicialComplex ∧ σ.card = 1} =
      ((Finset.univ.image fun v : ι ↦ ({v} : Finset ι)) : Set (Finset ι)) := by
    ext σ; simp only [Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨_, hc⟩ ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp hc; ⟨v, hv.symm⟩,
      fun ⟨v, hv⟩ ↦ hv ▸ ⟨Γ.singleton_mem v, Finset.card_singleton v⟩⟩
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- At `i + 1`, `Γ.faceIdeal.ofSetLowerSet.faceCount (i + 1)` equals `faceCount i`. -/
theorem faceCount_ofSetLowerSet_succ (Γ : AbstractSimplicialComplex ι) (i : ℕ) :
    Γ.faceIdeal.ofSetLowerSet.faceCount (i + 1) =
      Γ.toPreAbstractSimplicialComplex.faceCount i := by
  have heq : ((Γ.faceIdeal.ofSetLowerSet.facesOfCard (i + 1)) : Set (Finset ι)) =
      {σ : Finset ι | σ ∈ Γ.toPreAbstractSimplicialComplex ∧ σ.card = i + 1} := by
    ext σ; simp only [Finset.mem_coe, LowerSet.mem_facesOfCard, mem_ofSetLowerSet_faceIdeal_iff,
      Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex]
    exact ⟨fun ⟨hσ, hc⟩ ↦ ⟨hσ.resolve_left (by rintro rfl; simp at hc), hc⟩,
      fun ⟨hσ, hc⟩ ↦ ⟨Or.inr hσ, hc⟩⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, ← heq, Set.ncard_coe_finset,
    LowerSet.faceCount_def]

/-- `Γ.faceIdeal.ofSetLowerSet.faceCount k` coincides with `augFaceCount k`. -/
theorem faceCount_ofSetLowerSet_eq_augFaceCount (Γ : AbstractSimplicialComplex ι) (k : ℕ) :
    Γ.faceIdeal.ofSetLowerSet.faceCount k = Γ.toPreAbstractSimplicialComplex.augFaceCount k := by
  cases k with
  | zero => simp [faceCount_ofSetLowerSet_zero]
  | succ i => simp [faceCount_ofSetLowerSet_succ]

/-- At cardinality `1`, `Γ.faceIdeal.ofSetLowerSet.faceCount 1 = Fintype.card ι`. -/
theorem faceCount_ofSetLowerSet_one (Γ : AbstractSimplicialComplex ι) :
    Γ.faceIdeal.ofSetLowerSet.faceCount 1 = Fintype.card ι := by
  rw [faceCount_ofSetLowerSet_succ, ← faceCount_def, faceCount_fin_zero]

end Fintype
end FaceDimAndCounts

/-! ### Augmented Faces and Facets -/

section AugFacesAndFacets
variable {ι : Type*} [Fintype ι]

/-- Finite set of augmented faces of `Γ`, consisting of `∅` together with all faces of `Γ`. -/
noncomputable def augFacesFinset (Γ : AbstractSimplicialComplex ι) : Finset (Finset ι) :=
  Γ.faceIdeal.ofSetLowerSet.facesFinset

/-- Definitional formula for `AbstractSimplicialComplex.augFacesFinset`. -/
theorem augFacesFinset_def (Γ : AbstractSimplicialComplex ι) :
    Γ.augFacesFinset = Γ.faceIdeal.ofSetLowerSet.facesFinset := by
  rfl

/-- Membership characterization: `F ∈ Γ.augFacesFinset ↔ F = ∅ ∨ F ∈ Γ`. -/
@[simp, grind =] theorem mem_augFacesFinset_iff {Γ : AbstractSimplicialComplex ι} {F : Finset ι} :
    F ∈ Γ.augFacesFinset ↔ F = ∅ ∨ F ∈ Γ := by
  rw [augFacesFinset_def, LowerSet.mem_facesFinset, mem_ofSetLowerSet_faceIdeal_iff]

/-- The empty finset `∅` always belongs to `Γ.augFacesFinset`. -/
theorem empty_mem_augFacesFinset (Γ : AbstractSimplicialComplex ι) :
    (∅ : Finset ι) ∈ Γ.augFacesFinset := mem_augFacesFinset_iff.mpr (Or.inl rfl)

/-- Every singleton `{v}` belongs to `Γ.augFacesFinset`. -/
theorem singleton_mem_augFacesFinset (Γ : AbstractSimplicialComplex ι) (v : ι) :
    ({v} : Finset ι) ∈ Γ.augFacesFinset := mem_augFacesFinset_iff.mpr (Or.inr (Γ.singleton_mem v))

/-- `Γ.augFacesFinset` is always nonempty, witnessed by `∅`. -/
theorem augFacesFinset_nonempty (Γ : AbstractSimplicialComplex ι) : Γ.augFacesFinset.Nonempty :=
  ⟨∅, Γ.empty_mem_augFacesFinset⟩

/-- Downward closure of `Γ.augFacesFinset` under finset inclusion. -/
theorem augFacesFinset_lower {Γ : AbstractSimplicialComplex ι} {F G : Finset ι}
    (hGF : G ⊆ F) (hF : F ∈ Γ.augFacesFinset) : G ∈ Γ.augFacesFinset := by
  rw [augFacesFinset_def, LowerSet.mem_facesFinset] at hF ⊢
  exact Γ.faceIdeal.ofSetLowerSet.lower hGF hF

/-- On `⊥`, the augmented faces are precisely the subsets of cardinality at most `1`. -/
theorem mem_augFacesFinset_bot_iff {F : Finset ι} :
    F ∈ (⊥ : AbstractSimplicialComplex ι).augFacesFinset ↔ F.card ≤ 1 := by
  rw [mem_augFacesFinset_iff, TauCeti.AbstractSimplicialComplex.mem_bot]
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp only [hne.ne_empty, false_or]
    exact ⟨fun ⟨_, h⟩ ↦ by simp [h],
      fun hle ↦ Finset.card_eq_one.mp (le_antisymm hle (Finset.card_pos.mpr hne))⟩

/-- On the full complex `⊤`, `augFacesFinset` equals `Finset.univ`. -/
@[simp] theorem augFacesFinset_top :
    (⊤ : AbstractSimplicialComplex ι).augFacesFinset = Finset.univ := by
  ext F; simp [mem_augFacesFinset_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff,
    Finset.eq_empty_or_nonempty F]

/-- Finite set of facets (inclusion-maximal augmented faces) of `Γ`. -/
noncomputable def facetsFinset (Γ : AbstractSimplicialComplex ι) : Finset (Finset ι) :=
  have := Classical.decPred (Maximal (· ∈ Γ.faceIdeal.ofSetLowerSet))
  Γ.augFacesFinset.filter (Maximal (· ∈ Γ.faceIdeal.ofSetLowerSet))

/-- Definitional formula for `AbstractSimplicialComplex.facetsFinset`. -/
theorem facetsFinset_def (Γ : AbstractSimplicialComplex ι) :
    Γ.facetsFinset = (have := Classical.decPred (Maximal (· ∈ Γ.faceIdeal.ofSetLowerSet))
      Γ.augFacesFinset.filter (Maximal (· ∈ Γ.faceIdeal.ofSetLowerSet))) := by
  rfl

/-- Membership characterization for `Γ.facetsFinset`. -/
@[simp, grind =] theorem mem_facetsFinset_iff {Γ : AbstractSimplicialComplex ι} {F : Finset ι} :
    F ∈ Γ.facetsFinset ↔
      (F = ∅ ∨ F ∈ Γ) ∧ ∀ ⦃G : Finset ι⦄, (G = ∅ ∨ G ∈ Γ) → F ⊆ G → G = F := by
  classical
  rw [facetsFinset_def, Finset.mem_filter, mem_augFacesFinset_iff]
  have hmem : ∀ {H : Finset ι}, H ∈ Γ.faceIdeal.ofSetLowerSet ↔ H = ∅ ∨ H ∈ Γ := fun {H} ↦
    mem_ofSetLowerSet_faceIdeal_iff
  exact ⟨fun ⟨hF, hmax⟩ ↦ ⟨hF, fun _ hG hFG ↦ le_antisymm (hmax.2 (hmem.mpr hG) hFG) hFG⟩,
    fun ⟨hF, hmax⟩ ↦ ⟨hF, hmem.mpr hF, fun _ hG hFG ↦ (hmax (hmem.mp hG) hFG).le⟩⟩

/-- Every facet in `Γ.facetsFinset` belongs to `Γ.augFacesFinset`. -/
theorem mem_augFacesFinset_of_mem_facetsFinset {Γ : AbstractSimplicialComplex ι} {F : Finset ι}
    (hF : F ∈ Γ.facetsFinset) : F ∈ Γ.augFacesFinset :=
  mem_augFacesFinset_iff.mpr (mem_facetsFinset_iff.mp hF).1

/-- `F ∈ Γ.facetsFinset` iff `(F : Set ι)` is a facet of `Γ.faceIdeal`. -/
theorem mem_facetsFinset_iff_isFacet {Γ : AbstractSimplicialComplex ι} {F : Finset ι} :
    F ∈ Γ.facetsFinset ↔ Γ.faceIdeal.IsFacet (F : Set ι) := by
  rw [mem_facetsFinset_iff, LowerSet.isFacet_iff_eq, coe_mem_faceIdeal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmax T hT hFT ↦ ?_, fun hmax G hG hFG ↦ ?_⟩
  · let G : Finset ι := T.toFinite.toFinset; have hGT : (G : Set ι) = T := T.toFinite.coe_toFinset
    have hG : G = ∅ ∨ G ∈ Γ := coe_mem_faceIdeal_iff.mp (hGT.symm ▸ hT)
    have hFG : F ⊆ G := Finset.coe_subset.mp (hGT.symm ▸ hFT)
    rw [← hGT, hmax hG hFG]
  · exact Finset.coe_inj.mp (hmax (coe_mem_faceIdeal_iff.mpr hG) (Finset.coe_subset.mpr hFG))

/-- On `[Nonempty ι]`, `F ∈ Γ.facetsFinset` iff `Maximal (· ∈ Γ) F`. -/
theorem mem_facetsFinset_iff_maximal [Nonempty ι] {Γ : AbstractSimplicialComplex ι}
    {F : Finset ι} : F ∈ Γ.facetsFinset ↔ Maximal (· ∈ Γ) F := by
  obtain ⟨v₀⟩ := ‹Nonempty ι›; rw [mem_facetsFinset_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hF, hmax⟩
    have hne : F ≠ ∅ := fun h ↦ (Finset.singleton_nonempty v₀).ne_empty
      (h ▸ hmax (Or.inr (Γ.singleton_mem v₀)) (h ▸ Finset.empty_subset {v₀}))
    exact ⟨hF.resolve_left hne, fun G hG hFG ↦ (hmax (Or.inr hG) hFG).le⟩
  · rintro ⟨hF, hmax⟩; have hne : F ≠ ∅ := (Γ.isRelLowerSet_faces hF).1.ne_empty
    refine ⟨Or.inr hF, fun G hG hFG ↦ ?_⟩
    rcases hG with rfl | hGΓ
    · exact absurd (Finset.subset_empty.mp hFG) hne
    · exact le_antisymm (hmax hGΓ hFG) hFG

/-- Every augmented face `G ∈ Γ.augFacesFinset` is contained in some facet `F ∈ Γ.facetsFinset`. -/
theorem exists_subset_mem_facetsFinset {Γ : AbstractSimplicialComplex ι} {G : Finset ι}
    (hG : G ∈ Γ.augFacesFinset) : ∃ F ∈ Γ.facetsFinset, G ⊆ F := by
  obtain ⟨M, hGM, hMfacet⟩ :=
    LowerSet.exists_subset_isFacet (coe_mem_faceIdeal_iff.mpr (mem_augFacesFinset_iff.mp hG))
  let F : Finset ι := M.toFinite.toFinset; have hFM : (F : Set ι) = M := M.toFinite.coe_toFinset
  exact ⟨F, mem_facetsFinset_iff_isFacet.mpr (hFM.symm ▸ hMfacet),
    Finset.coe_subset.mp (hFM.symm ▸ hGM)⟩

/-- `Γ.facetsFinset` is always nonempty. -/
theorem facetsFinset_nonempty (Γ : AbstractSimplicialComplex ι) : Γ.facetsFinset.Nonempty := by
  obtain ⟨F, hF, _⟩ := exists_subset_mem_facetsFinset Γ.empty_mem_augFacesFinset; exact ⟨F, hF⟩

end AugFacesAndFacets

/-! ### Maximum Face Cardinality -/

section MaxFaceCard
variable {ι : Type*} [Fintype ι]

/-- Maximum cardinality among all augmented faces of `Γ`, equal to `dim(Γ) + 1` on nonempty `ι`. -/
noncomputable def maxFaceCard (Γ : AbstractSimplicialComplex ι) : ℕ :=
  (Γ.faceIdeal.ofSetLowerSet.facesFinset.image Finset.card).max'
    (Finset.Nonempty.image ⟨∅, LowerSet.mem_facesFinset.mpr (empty_mem_ofSetLowerSet_faceIdeal Γ)⟩
      Finset.card)

/-- Definitional formula for `AbstractSimplicialComplex.maxFaceCard`. -/
theorem maxFaceCard_def (Γ : AbstractSimplicialComplex ι) :
    Γ.maxFaceCard = (Γ.faceIdeal.ofSetLowerSet.facesFinset.image Finset.card).max'
      (Finset.Nonempty.image
        ⟨∅, LowerSet.mem_facesFinset.mpr (empty_mem_ofSetLowerSet_faceIdeal Γ)⟩
        Finset.card) := by
  rfl

/-- Every `F ∈ Γ.faceIdeal.ofSetLowerSet` has cardinality at most `Γ.maxFaceCard`. -/
theorem card_le_maxFaceCard {Γ : AbstractSimplicialComplex ι} {F : Finset ι}
    (hF : F ∈ Γ.faceIdeal.ofSetLowerSet) : F.card ≤ Γ.maxFaceCard :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card (LowerSet.mem_facesFinset.mpr hF))

/-- Every face `F ∈ Γ` has cardinality at most `Γ.maxFaceCard`. -/
theorem card_le_maxFaceCard_of_mem {Γ : AbstractSimplicialComplex ι} {F : Finset ι}
    (hF : F ∈ Γ) : F.card ≤ Γ.maxFaceCard :=
  card_le_maxFaceCard (mem_ofSetLowerSet_faceIdeal_iff.mpr (Or.inr hF))

/-- Some face `F ∈ Γ.faceIdeal.ofSetLowerSet` attains cardinality `Γ.maxFaceCard`. -/
theorem exists_mem_card_eq_maxFaceCard (Γ : AbstractSimplicialComplex ι) :
    ∃ F ∈ Γ.faceIdeal.ofSetLowerSet, F.card = Γ.maxFaceCard := by
  obtain ⟨F, hF, hcard⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Γ.faceIdeal.ofSetLowerSet.facesFinset.image Finset.card)
      (Finset.Nonempty.image ⟨∅, LowerSet.mem_facesFinset.mpr (empty_mem_ofSetLowerSet_faceIdeal Γ)⟩
        Finset.card))
  exact ⟨F, LowerSet.mem_facesFinset.mp hF, hcard⟩

/-- On `[Nonempty ι]`, `1 ≤ Γ.maxFaceCard` since `Γ` contains every singleton. -/
theorem one_le_maxFaceCard [Nonempty ι] (Γ : AbstractSimplicialComplex ι) : 1 ≤ Γ.maxFaceCard := by
  obtain ⟨v⟩ := ‹Nonempty ι›; simpa using card_le_maxFaceCard_of_mem (Γ.singleton_mem v)

/-- On an empty vertex type, `Γ.maxFaceCard = 0`. -/
@[simp] theorem maxFaceCard_eq_zero_of_isEmpty [IsEmpty ι] (Γ : AbstractSimplicialComplex ι) :
    Γ.maxFaceCard = 0 := by
  obtain ⟨F, _, hcard⟩ := exists_mem_card_eq_maxFaceCard Γ
  rw [← hcard, Finset.eq_empty_of_isEmpty F, Finset.card_empty]

/-- For every `Γ` on `[Fintype ι]`, `Γ.maxFaceCard ≤ Fintype.card ι`. -/
theorem maxFaceCard_le_card (Γ : AbstractSimplicialComplex ι) :
    Γ.maxFaceCard ≤ Fintype.card ι := by
  rw [maxFaceCard_def]; refine Finset.max'_le _ _ _ fun k hk ↦ ?_
  obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hk; exact F.card_le_univ

/-- On `[Fintype ι] [Nonempty ι]`, `Γ.dimension = ((Γ.maxFaceCard - 1 : ℕ) : WithBot ℕ∞)`. -/
theorem dimension_eq_maxFaceCard_sub_one [Nonempty ι] (Γ : AbstractSimplicialComplex ι) :
    Γ.dimension = ((Γ.maxFaceCard - 1 : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm (dimension_le_iff.mpr fun σ hσ ↦ ?_) ?_
  · exact_mod_cast Nat.sub_le_sub_right (card_le_maxFaceCard_of_mem hσ) 1
  · obtain ⟨F, hF, hcard⟩ := exists_mem_card_eq_maxFaceCard Γ
    have hFne : F ≠ ∅ := (Finset.card_pos.mp (hcard ▸ one_le_maxFaceCard Γ)).ne_empty
    simpa [hcard] using le_dimension ((mem_ofSetLowerSet_faceIdeal_iff.mp hF).resolve_left hFne)

/-- If `Γ.dimension = (n : WithBot ℕ∞)` for `n : ℕ`, then `Γ.maxFaceCard = n + 1`. -/
theorem maxFaceCard_eq_add_one_of_dimension_eq {Γ : AbstractSimplicialComplex ι} {n : ℕ}
    (h : Γ.dimension = (n : WithBot ℕ∞)) : Γ.maxFaceCard = n + 1 := by
  obtain ⟨σ, _, hcard⟩ := PreAbstractSimplicialComplex.exists_face_card_eq_of_dimension_eq
    (Γ.dimension_toPreAbstractSimplicialComplex.trans h)
  obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
  have : Nonempty ι := ⟨v⟩
  have hsub : Γ.maxFaceCard - 1 = n := by
    exact_mod_cast Γ.dimension_eq_maxFaceCard_sub_one.symm.trans h
  have := Γ.one_le_maxFaceCard; omega

end MaxFaceCard

/-! ### Simplicial `e`-Polynomial, `e`-Vector, and Dehn–Sommerville Complexes -/

section EVectorAndDS
variable {ι : Type*} [Fintype ι]

/-- The combinatorial `e`-polynomial `E(Γ; X) = E_{Γ, maxFaceCard}(X)` in `Polynomial ℤ`. -/
noncomputable def ePolynomial (Γ : AbstractSimplicialComplex ι) : Polynomial ℤ :=
  Γ.faceIdeal.ofSetLowerSet.ePolynomial Γ.maxFaceCard

/-- Definitional formula for `AbstractSimplicialComplex.ePolynomial`. -/
theorem ePolynomial_def (Γ : AbstractSimplicialComplex ι) :
    Γ.ePolynomial = Γ.faceIdeal.ofSetLowerSet.ePolynomial Γ.maxFaceCard := by
  rfl

/-- The `k`-th `e`-vector coefficient `E_k(Γ)` of `Γ` (at rank `d = Γ.maxFaceCard`). -/
noncomputable def eCoeff (Γ : AbstractSimplicialComplex ι) (k : ℕ) : ℤ :=
  Γ.faceIdeal.ofSetLowerSet.eVector Γ.maxFaceCard k

/-- Definitional formula for `AbstractSimplicialComplex.eCoeff`. -/
theorem eCoeff_def (Γ : AbstractSimplicialComplex ι) (k : ℕ) :
    Γ.eCoeff k = Γ.faceIdeal.ofSetLowerSet.eVector Γ.maxFaceCard k := by
  rfl

/-- The `k`-th coefficient of `Γ.ePolynomial` equals `Γ.eCoeff k`. -/
@[simp, grind =] theorem coeff_ePolynomial (Γ : AbstractSimplicialComplex ι) (k : ℕ) :
    Γ.ePolynomial.coeff k = Γ.eCoeff k := by
  rw [ePolynomial_def, eCoeff_def, LowerSet.coeff_ePolynomial]

/-- Above `Γ.maxFaceCard`, every `e`-vector coefficient `Γ.eCoeff k` vanishes. -/
theorem eCoeff_eq_zero_of_gt {Γ : AbstractSimplicialComplex ι} {k : ℕ} (hk : Γ.maxFaceCard < k) :
    Γ.eCoeff k = 0 := LowerSet.eVector_eq_zero_of_gt hk

/-- Monomial expansion of `Γ.ePolynomial` in terms of `Γ.eCoeff k`. -/
theorem ePolynomial_eq_sum_eCoeff (Γ : AbstractSimplicialComplex ι) :
    Γ.ePolynomial =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), Polynomial.C (Γ.eCoeff k) * Polynomial.X ^ k :=
  Γ.faceIdeal.ofSetLowerSet.ePolynomial_eq_sum_eVector Γ.maxFaceCard

/-- Explicit `f`-vector formula for `Γ.eCoeff k` when `k ≤ Γ.maxFaceCard`. -/
theorem eCoeff_eq_sum_faceCount {Γ : AbstractSimplicialComplex ι} {k : ℕ}
    (hk : k ≤ Γ.maxFaceCard) :
    Γ.eCoeff k = ∑ i ∈ Finset.Icc k Γ.maxFaceCard,
      (-1 : ℤ) ^ (i - k) * (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) * (i.choose k : ℤ) :=
  LowerSet.eVector_eq_sum_faceCount hk

/-- Every finite abstract simplicial complex `Γ` has `0 < faceCount Γ.maxFaceCard`. -/
theorem faceCount_maxFaceCard_pos (Γ : AbstractSimplicialComplex ι) :
    0 < Γ.faceIdeal.ofSetLowerSet.faceCount Γ.maxFaceCard := by
  obtain ⟨F, hF, hcard⟩ := Γ.exists_mem_card_eq_maxFaceCard
  rw [LowerSet.faceCount_def]
  exact Finset.card_pos.mpr ⟨F, LowerSet.mem_facesOfCard.mpr ⟨hF, hcard⟩⟩

/-- At the top index `Γ.maxFaceCard`, `Γ.eCoeff Γ.maxFaceCard = faceCount Γ.maxFaceCard`. -/
theorem eCoeff_maxFaceCard (Γ : AbstractSimplicialComplex ι) :
    Γ.eCoeff Γ.maxFaceCard = (Γ.faceIdeal.ofSetLowerSet.faceCount Γ.maxFaceCard : ℤ) := by
  simp [Γ.eCoeff_eq_sum_faceCount le_rfl]

/-- The top `e`-vector coefficient `Γ.eCoeff Γ.maxFaceCard` is strictly positive. -/
theorem eCoeff_maxFaceCard_pos (Γ : AbstractSimplicialComplex ι) : 0 < Γ.eCoeff Γ.maxFaceCard := by
  rw [eCoeff_maxFaceCard]; exact Nat.cast_pos.mpr Γ.faceCount_maxFaceCard_pos

/-- For `j ≤ d`, `Γ.faceIdeal.ofSetLowerSet.hVector d j` agrees with `hNumber d j`. -/
theorem hVector_ofSetLowerSet_eq_hNumber (Γ : AbstractSimplicialComplex ι) {d j : ℕ}
    (hj : j ≤ d) :
    Γ.faceIdeal.ofSetLowerSet.hVector d j = Γ.toPreAbstractSimplicialComplex.hNumber d j := by
  rw [LowerSet.hVector_eq_sum_faceCount hj, PreAbstractSimplicialComplex.hNumber_eq_sum hj]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Γ.faceCount_ofSetLowerSet_eq_augFaceCount k]

/-- `Γ` satisfies the **Dehn–Sommerville equations** (`IsDehnSommerville`) if
`Γ.faceIdeal.ofSetLowerSet` satisfies Dehn–Sommerville symmetry at rank `Γ.maxFaceCard`. -/
def IsDehnSommerville (Γ : AbstractSimplicialComplex ι) : Prop :=
  Γ.faceIdeal.ofSetLowerSet.IsDehnSommerville Γ.maxFaceCard

/-- Definitional formula for `AbstractSimplicialComplex.IsDehnSommerville`. -/
theorem isDehnSommerville_def (Γ : AbstractSimplicialComplex ι) :
    Γ.IsDehnSommerville = Γ.faceIdeal.ofSetLowerSet.IsDehnSommerville Γ.maxFaceCard := by
  rfl

/-- Unfolding characterization of `AbstractSimplicialComplex.IsDehnSommerville`. -/
@[simp, grind =] theorem isDehnSommerville_iff {Γ : AbstractSimplicialComplex ι} :
    Γ.IsDehnSommerville ↔ Γ.faceIdeal.ofSetLowerSet.IsDehnSommerville Γ.maxFaceCard := Iff.rfl

/-- Palindromic `h`-vector characterization of `AbstractSimplicialComplex.IsDehnSommerville`. -/
theorem isDehnSommerville_iff_hVector_eq {Γ : AbstractSimplicialComplex ι} :
    Γ.IsDehnSommerville ↔
      ∀ j ≤ Γ.maxFaceCard, Γ.faceIdeal.ofSetLowerSet.hVector Γ.maxFaceCard j =
        Γ.faceIdeal.ofSetLowerSet.hVector Γ.maxFaceCard (Γ.maxFaceCard - j) :=
  LowerSet.isDehnSommerville_iff

/-- Alternating `f`-vector characterization of `Γ.IsDehnSommerville` via the `e`-vector. -/
theorem isDehnSommerville_iff_eCoeff_eq (Γ : AbstractSimplicialComplex ι) :
    Γ.IsDehnSommerville ↔
      ∀ k ≤ Γ.maxFaceCard, Γ.eCoeff k =
        (-1 : ℤ) ^ (Γ.maxFaceCard - k) * (Γ.faceIdeal.ofSetLowerSet.faceCount k : ℤ) :=
  LowerSet.isDehnSommerville_iff_eVector_eq

/-- Every finite abstract simplicial complex whose underlying precomplex is an Eulerian sphere
complex of rank `Γ.maxFaceCard` satisfies `Γ.IsDehnSommerville`. -/
theorem isDehnSommerville_of_isEulerianSphere [DecidableEq ι] {Γ : AbstractSimplicialComplex ι}
    (h : Γ.toPreAbstractSimplicialComplex.IsEulerianSphere Γ.maxFaceCard) :
    Γ.IsDehnSommerville := by
  rw [isDehnSommerville_iff_hVector_eq]; intro j hj
  rw [Γ.hVector_ofSetLowerSet_eq_hNumber hj,
    Γ.hVector_ofSetLowerSet_eq_hNumber (Nat.sub_le Γ.maxFaceCard j), (h.hNumber_sub_eq hj).symm]

end EVectorAndDS

/-! ### Discrete Complex `⊥`, Full Simplex `⊤`, and Simplex Boundary `simplexBoundaryUniv` -/

section BotTopAndBoundary
variable {ι : Type*}

private theorem card_le_one_of_mem_bot {F : Finset ι}
    (hF : F ∈ (⊥ : AbstractSimplicialComplex ι).faceIdeal.ofSetLowerSet) : F.card ≤ 1 := by
  rcases mem_ofSetLowerSet_faceIdeal_iff.mp hF with rfl | hmem
  · simp
  · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hmem; simp

/-- For `2 ≤ k`, `⊥ : AbstractSimplicialComplex ι` has zero faces of cardinality `k`. -/
theorem faceCount_bot_eq_zero_of_ge [Fintype ι] {k : ℕ} (hk : 2 ≤ k) :
    (⊥ : AbstractSimplicialComplex ι).faceIdeal.ofSetLowerSet.faceCount k = 0 :=
  LowerSet.faceCount_eq_zero_of_gt (fun _ hF ↦ card_le_one_of_mem_bot hF) (by omega)

/-- On a nonempty finite vertex type, `(⊥ : AbstractSimplicialComplex ι).maxFaceCard = 1`. -/
@[simp] theorem maxFaceCard_bot [Fintype ι] [Nonempty ι] :
    (⊥ : AbstractSimplicialComplex ι).maxFaceCard = 1 := by
  refine le_antisymm ?_ (one_le_maxFaceCard _)
  obtain ⟨F, hF, hcard⟩ := exists_mem_card_eq_maxFaceCard (⊥ : AbstractSimplicialComplex ι)
  exact hcard ▸ card_le_one_of_mem_bot hF

/-- On a nonempty vertex type, `(⊥ : AbstractSimplicialComplex ι).dimension = 0`. -/
theorem dimension_bot_of_nonempty [Nonempty ι] :
    (⊥ : AbstractSimplicialComplex ι).dimension = (0 : WithBot ℕ∞) := by
  refine le_antisymm (dimension_le_iff.mpr fun σ hσ ↦ ?_) ?_
  · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ; simp
  · obtain ⟨v⟩ := ‹Nonempty ι›
    simpa using le_dimension ((⊥ : AbstractSimplicialComplex ι).singleton_mem v)

/-- The `0`-th `e`-vector coefficient of `⊥` equals `1 - Fintype.card ι`. -/
theorem eCoeff_bot_zero [Fintype ι] :
    (⊥ : AbstractSimplicialComplex ι).eCoeff 0 = 1 - (Fintype.card ι : ℤ) := by
  by_cases hne : Nonempty ι
  · rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_bot]; omega), maxFaceCard_bot,
      show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      faceCount_ofSetLowerSet_zero, faceCount_ofSetLowerSet_one]; norm_num; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [eCoeff_eq_sum_faceCount (by simp), maxFaceCard_eq_zero_of_isEmpty]
    simp [faceCount_ofSetLowerSet_zero]

/-- The `1`-st `e`-vector coefficient of `⊥` equals `Fintype.card ι`. -/
theorem eCoeff_bot_one [Fintype ι] :
    (⊥ : AbstractSimplicialComplex ι).eCoeff 1 = (Fintype.card ι : ℤ) := by
  by_cases hne : Nonempty ι
  · rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_bot]), maxFaceCard_bot,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, faceCount_ofSetLowerSet_one]
    norm_num
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [eCoeff_eq_zero_of_gt (by simp)]; simp

/-- On `[Fintype ι] [Nonempty ι]`, `⊥.IsDehnSommerville ↔ Fintype.card ι = 2`. -/
theorem isDehnSommerville_bot_iff [Fintype ι] [Nonempty ι] :
    (⊥ : AbstractSimplicialComplex ι).IsDehnSommerville ↔ Fintype.card ι = 2 := by
  rw [isDehnSommerville_iff_eCoeff_eq]; constructor
  · intro hDS; have h0 := hDS 0 (by rw [maxFaceCard_bot]; omega)
    rw [maxFaceCard_bot, eCoeff_bot_zero, faceCount_ofSetLowerSet_zero] at h0; omega
  · intro hcard k hk; rw [maxFaceCard_bot] at hk ⊢; interval_cases k
    · rw [eCoeff_bot_zero, faceCount_ofSetLowerSet_zero, hcard]; norm_num
    · rw [eCoeff_bot_one, faceCount_ofSetLowerSet_one]; norm_num

/-- The finite-face lower set of the full simplex `⊤` is `⊤`. -/
theorem ofSetLowerSet_faceIdeal_top :
    (⊤ : AbstractSimplicialComplex ι).faceIdeal.ofSetLowerSet = ⊤ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofSetLowerSet_faceIdeal_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  simpa using σ.eq_empty_or_nonempty

/-- The cardinality-`i` face count of `⊤` equals `(Fintype.card ι).choose i`. -/
theorem faceCount_top_eq_choose [Fintype ι] (i : ℕ) :
    (⊤ : AbstractSimplicialComplex ι).faceIdeal.ofSetLowerSet.faceCount i =
      (Fintype.card ι).choose i := by rw [ofSetLowerSet_faceIdeal_top, LowerSet.faceCount_top]

/-- The maximum face cardinality of `⊤` equals `Fintype.card ι`. -/
@[simp] theorem maxFaceCard_top [Fintype ι] :
    (⊤ : AbstractSimplicialComplex ι).maxFaceCard = Fintype.card ι := by
  refine le_antisymm (maxFaceCard_le_card _) ?_
  rw [← Finset.card_univ]
  exact card_le_maxFaceCard (ofSetLowerSet_faceIdeal_top.symm ▸ (LowerSet.mem_top :
    (Finset.univ : Finset ι) ∈ (⊤ : LowerSet (Finset ι))))

/-- On `[Fintype ι] [Nonempty ι]`, `(⊤ : AbstractSimplicialComplex ι).dimension = card ι - 1`. -/
theorem dimension_top_of_nonempty [Fintype ι] [Nonempty ι] :
    (⊤ : AbstractSimplicialComplex ι).dimension = ((Fintype.card ι - 1 : ℕ) : WithBot ℕ∞) := by
  rw [dimension_eq_maxFaceCard_sub_one, maxFaceCard_top]

/-- Alternating binomial orthogonality: for `k ≤ m`,
`∑ i ∈ Finset.Icc k m, (-1)^(i - k) * m.choose i * i.choose k = if k = m then 1 else 0`. -/
theorem sum_alternating_choose_mul_choose {m k : ℕ} (hk : k ≤ m) :
    ∑ i ∈ Finset.Icc k m, (-1 : ℤ) ^ (i - k) * (m.choose i : ℤ) * (i.choose k : ℤ) =
      if k = m then 1 else 0 := by
  have hterm : ∀ i ∈ Finset.Icc k m,
      (-1 : ℤ) ^ (i - k) * (m.choose i : ℤ) * (i.choose k : ℤ) =
        (m.choose k : ℤ) * ((-1 : ℤ) ^ (i - k) * ((m - k).choose (i - k) : ℤ)) := fun i hi ↦ by
    have hmul : (m.choose i : ℤ) * (i.choose k : ℤ) =
        (m.choose k : ℤ) * ((m - k).choose (i - k) : ℤ) := by
      exact_mod_cast Nat.choose_mul (n := m) (Finset.mem_Icc.mp hi).1
    linear_combination (-1 : ℤ) ^ (i - k) * hmul
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbij : ∑ i ∈ Finset.Icc k m, (-1 : ℤ) ^ (i - k) * ((m - k).choose (i - k) : ℤ) =
      ∑ j ∈ Finset.range (m - k + 1), (-1 : ℤ) ^ j * ((m - k).choose j : ℤ) :=
    Finset.sum_bij (fun i _ ↦ i - k)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun _ hi₁ _ hi₂ h ↦ by have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun j hj ↦ ⟨k + j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hbinom : ∑ j ∈ Finset.range (m - k + 1), (-1 : ℤ) ^ j * ((m - k).choose j : ℤ) =
      (0 : ℤ) ^ (m - k) := by
    have h := add_pow (-1 : ℤ) 1 (m - k); norm_num at h; exact h.symm
  rw [hbij, hbinom]; split_ifs with hkm
  · subst hkm; simp
  · rw [zero_pow (by omega), mul_zero]

/-- The `e`-polynomial of the full simplex `⊤` equals `X ^ Fintype.card ι`. -/
@[simp] theorem ePolynomial_top [Fintype ι] :
    (⊤ : AbstractSimplicialComplex ι).ePolynomial = Polynomial.X ^ Fintype.card ι := by
  rw [ePolynomial_def, ofSetLowerSet_faceIdeal_top, maxFaceCard_top, LowerSet.ePolynomial_def,
    LowerSet.X_pow_eq_sum_choose_mul_X_sub_one_pow]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LowerSet.faceCount_top]

/-- The top `e`-vector coefficient `eCoeff (Fintype.card ι)` of `⊤` equals `1`. -/
@[simp] theorem eCoeff_top_self [Fintype ι] :
    (⊤ : AbstractSimplicialComplex ι).eCoeff (Fintype.card ι) = 1 := by
  rw [← coeff_ePolynomial, ePolynomial_top, Polynomial.coeff_X_pow_self]

/-- For `k ≠ Fintype.card ι`, the `k`-th `e`-vector coefficient of `⊤` vanishes. -/
theorem eCoeff_top_of_ne [Fintype ι] {k : ℕ} (hk : k ≠ Fintype.card ι) :
    (⊤ : AbstractSimplicialComplex ι).eCoeff k = 0 := by
  rw [← coeff_ePolynomial, ePolynomial_top, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- For `k < Fintype.card ι`, the `k`-th `e`-vector coefficient of `⊤` vanishes. -/
theorem eCoeff_top_of_lt [Fintype ι] {k : ℕ} (hk : k < Fintype.card ι) :
    (⊤ : AbstractSimplicialComplex ι).eCoeff k = 0 := eCoeff_top_of_ne hk.ne

/-- On every nonempty finite vertex type `ι`, `⊤` fails `IsDehnSommerville`. -/
theorem not_isDehnSommerville_top [Fintype ι] [Nonempty ι] :
    ¬ (⊤ : AbstractSimplicialComplex ι).IsDehnSommerville := by
  rw [isDehnSommerville_iff_eCoeff_eq, maxFaceCard_top]; intro hDS
  have h0 := hDS 0 (Nat.zero_le _)
  rw [eCoeff_top_of_lt Fintype.card_pos, faceCount_ofSetLowerSet_zero, Nat.sub_zero,
    Nat.cast_one, mul_one] at h0
  exact pow_ne_zero (Fintype.card ι) (by decide : (-1 : ℤ) ≠ 0) h0.symm

/-- On `[Fintype ι] [Nontrivial ι]`, the finite-face lower set of `simplexBoundaryUniv ι` is
`LowerSet.Iio Finset.univ`. -/
theorem ofSetLowerSet_faceIdeal_simplexBoundaryUniv (ι : Type*) [Fintype ι] [Nontrivial ι] :
    (simplexBoundaryUniv ι).faceIdeal.ofSetLowerSet = LowerSet.Iio (Finset.univ : Finset ι) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofSetLowerSet_faceIdeal_iff, mem_simplexBoundaryUniv_iff, LowerSet.mem_Iio_iff]
  by_cases hσ : σ = ∅
  · subst hσ; simp [Finset.empty_ssubset]
  · simp [hσ, Finset.ne_empty_iff_nonempty.mp hσ]

/-- For `i < Fintype.card ι`, `simplexBoundaryUniv ι` has `(Fintype.card ι).choose i` faces. -/
theorem faceCount_simplexBoundaryUniv_of_lt {ι : Type*} [Fintype ι] [Nontrivial ι] {i : ℕ}
    (hi : i < Fintype.card ι) :
    (simplexBoundaryUniv ι).faceIdeal.ofSetLowerSet.faceCount i = (Fintype.card ι).choose i := by
  rw [ofSetLowerSet_faceIdeal_simplexBoundaryUniv,
    LowerSet.faceCount_Iio_of_lt (by simpa using hi), Finset.card_univ]

/-- At `i = Fintype.card ι`, `simplexBoundaryUniv ι` has zero faces of cardinality `i`. -/
theorem faceCount_simplexBoundaryUniv_self (ι : Type*) [Fintype ι] [Nontrivial ι] :
    (simplexBoundaryUniv ι).faceIdeal.ofSetLowerSet.faceCount (Fintype.card ι) = 0 := by
  rw [ofSetLowerSet_faceIdeal_simplexBoundaryUniv, ← Finset.card_univ, LowerSet.faceCount_Iio_self]

/-- For `Fintype.card ι ≤ i`, `simplexBoundaryUniv ι` has zero faces of cardinality `i`. -/
theorem faceCount_simplexBoundaryUniv_of_ge {ι : Type*} [Fintype ι] [Nontrivial ι] {i : ℕ}
    (hi : Fintype.card ι ≤ i) :
    (simplexBoundaryUniv ι).faceIdeal.ofSetLowerSet.faceCount i = 0 := by
  rw [ofSetLowerSet_faceIdeal_simplexBoundaryUniv, LowerSet.faceCount_Iio_of_ge (by simpa using hi)]

/-- On `[Fintype ι] [Nontrivial ι]`, `(simplexBoundaryUniv ι).maxFaceCard = Fintype.card ι - 1`. -/
@[simp] theorem maxFaceCard_simplexBoundaryUniv (ι : Type*) [Fintype ι] [Nontrivial ι] :
    (simplexBoundaryUniv ι).maxFaceCard = Fintype.card ι - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hcard⟩ := exists_mem_card_eq_maxFaceCard (simplexBoundaryUniv ι)
    rw [ofSetLowerSet_faceIdeal_simplexBoundaryUniv, LowerSet.mem_Iio_iff] at hF
    have hlt : F.card < Fintype.card ι := by simpa using Finset.card_lt_card hF
    omega
  · obtain ⟨v, _⟩ := exists_pair_ne ι
    have hle := card_le_maxFaceCard (Γ := simplexBoundaryUniv ι) (F := Finset.univ.erase v)
      (by rw [ofSetLowerSet_faceIdeal_simplexBoundaryUniv, LowerSet.mem_Iio_iff]
          exact Finset.erase_ssubset (Finset.mem_univ v))
    rwa [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle

/-- On `[Fintype ι] [Nontrivial ι]`, `(simplexBoundaryUniv ι).dimension = Fintype.card ι - 2`. -/
theorem dimension_simplexBoundaryUniv (ι : Type*) [Fintype ι] [Nontrivial ι] :
    (simplexBoundaryUniv ι).dimension = ((Fintype.card ι - 2 : ℕ) : WithBot ℕ∞) := by
  rw [dimension_eq_maxFaceCard_sub_one, maxFaceCard_simplexBoundaryUniv, Nat.sub_sub]

/-- Every simplex boundary `simplexBoundaryUniv ι` satisfies `IsDehnSommerville`. -/
theorem isDehnSommerville_simplexBoundaryUniv (ι : Type*) [Fintype ι] [Nontrivial ι] :
    (simplexBoundaryUniv ι).IsDehnSommerville := by
  have hcard : (Finset.univ : Finset ι).card = (Fintype.card ι - 1) + 1 := by
    have := Fintype.one_lt_card (α := ι); simp only [Finset.card_univ]; omega
  rw [isDehnSommerville_iff, ofSetLowerSet_faceIdeal_simplexBoundaryUniv,
    maxFaceCard_simplexBoundaryUniv]
  exact LowerSet.isDehnSommerville_Iio hcard

/-- Exact `e`-vector formula for `simplexBoundaryUniv ι` when `k ≤ Fintype.card ι - 1`. -/
theorem eCoeff_simplexBoundaryUniv {ι : Type*} [Fintype ι] [Nontrivial ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι - 1) :
    (simplexBoundaryUniv ι).eCoeff k =
      (-1 : ℤ) ^ (Fintype.card ι - 1 - k) * ((Fintype.card ι).choose k : ℤ) := by
  have hDS := (isDehnSommerville_iff_eCoeff_eq (simplexBoundaryUniv ι)).mp
    (isDehnSommerville_simplexBoundaryUniv ι) k (by rwa [maxFaceCard_simplexBoundaryUniv])
  have hlt : k < Fintype.card ι := by have := Fintype.one_lt_card (α := ι); omega
  rw [hDS, maxFaceCard_simplexBoundaryUniv, faceCount_simplexBoundaryUniv_of_lt hlt]

/-- When `Even (Fintype.card ι)`, `eCoeff` on `simplexBoundaryUniv ι` has sign `(-1)^(k + 1)`. -/
theorem eCoeff_simplexBoundaryUniv_of_even {ι : Type*} [Fintype ι] [Nontrivial ι]
    (heven : Even (Fintype.card ι)) {k : ℕ} (hk : k ≤ Fintype.card ι - 1) :
    (simplexBoundaryUniv ι).eCoeff k =
      (-1 : ℤ) ^ (k + 1) * ((Fintype.card ι).choose k : ℤ) := by
  have hsum : (Fintype.card ι - 1 - k) + (k + 1) = Fintype.card ι := by
    have := Fintype.one_lt_card (α := ι); omega
  have hmul : (-1 : ℤ) ^ (Fintype.card ι - 1 - k) * (-1 : ℤ) ^ (k + 1) = 1 := by
    rw [← pow_add, hsum]; exact heven.neg_one_pow
  have hsq : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  have hsign : (-1 : ℤ) ^ (Fintype.card ι - 1 - k) = (-1 : ℤ) ^ (k + 1) := by
    linear_combination (-1 : ℤ) ^ (Fintype.card ι - 1 - k) * hsq.symm + (-1 : ℤ) ^ (k + 1) * hmul
  rw [eCoeff_simplexBoundaryUniv hk, hsign]

/-- Positive witness: the triangle boundary `simplexBoundaryUniv (Fin 3)` is `IsDehnSommerville`. -/
theorem isDehnSommerville_simplexBoundaryUniv_fin_three :
    (simplexBoundaryUniv (Fin 3)).IsDehnSommerville := isDehnSommerville_simplexBoundaryUniv (Fin 3)

/-- Negative witness: the full `2`-simplex `⊤` on `Fin 3` fails `IsDehnSommerville`. -/
theorem not_isDehnSommerville_top_fin_three :
    ¬ (⊤ : AbstractSimplicialComplex (Fin 3)).IsDehnSommerville := not_isDehnSommerville_top

end BotTopAndBoundary
end AbstractSimplicialComplex
end
