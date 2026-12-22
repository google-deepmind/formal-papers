/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Sign
public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import Mathlib.Topology.Algebra.Polynomial
import PaperLib.Analysis.Interlacing.Obreschkoff
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Strict Root Interlacing and Symmetrizable Tridiagonal Matrices

This module develops strict root interlacing for finite real sets and separable real-rooted
polynomials together with the spectral theory of symmetrizable and zero-diagonal tridiagonal
matrices. All definitions and results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Strict interlacing of finite real sets (`Finset.StrictlyInterlaces`)**: ascending and
   descending characterizations, disjointness, reflection symmetry under negation, and an
   Intermediate Value Theorem criterion identifying filtered polynomial root sets from alternating
   evaluation signs.
2. **Strict root interlacing of polynomials (`Polynomial.HasStrictlyInterlacingRoots`)**:
   equivalence with coprime weak Cauchy/Brändén interlacing (`Polynomial.HasInterlacingRoots`),
   separability, strict descending root inequalities, and derivative/evaluation sign alternation
   via `Real.sign`.
3. **Symmetrizable and zero-diagonal tridiagonal matrices (`Matrix.tridiagonalMatrix`)**:
   three-term characteristic polynomial recurrences over commutative rings, positive diagonal
   similarity to real symmetric tridiagonal matrices when `a i * c i > 0`, real-rootedness and
   simplicity of eigenvalues, strict interlacing of leading and trailing `n × n` principal
   submatrices inside `(n + 1) × (n + 1)` tridiagonal matrices, zero-diagonal parity
   `χ_n(-X) = (-1)^n χ_n(X)` and root symmetry about `0`, and positive/sharpness examples.

## Main definitions

* `Finset.StrictlyInterlaces`: strict interlacing of two finite subsets of `ℝ`.
* `Polynomial.HasStrictlyInterlacingRoots`: strict root interlacing for nonzero splitting separable
  polynomials in `ℝ[X]`.
* `Matrix.tridiagonalSymmScale`, `Matrix.tridiagonalSymmDiag`, `Matrix.tridiagonalSymmOffDiag`:
  positive diagonal scaling, invertible diagonal matrix, and symmetrized off-diagonal sequence for
  `Matrix.tridiagonalMatrix`.
* `Matrix.alternatingSignDiag`: alternating-sign invertible diagonal matrix
  `diag(1, -1, 1, …, (-1)^(n - 1))` over a commutative ring.

## Main results

* `Finset.strictlyInterlaces_iff_sort_ge`, `Finset.StrictlyInterlaces.disjoint`,
  `Finset.strictlyInterlaces_image_neg_iff`: descending-order equivalence, disjointness, and
  negation symmetry of `Finset.StrictlyInterlaces`.
* `Finset.strictlyInterlaces_filter_roots_of_sign_alternation`,
  `Finset.strictlyInterlaces_filter_roots_of_sign_alternation_neg`: Intermediate Value Theorem
  sign-alternation criteria for filtered polynomial root sets.
* `Polynomial.hasStrictlyInterlacingRoots_iff_separable`,
  `Polynomial.hasStrictlyInterlacingRoots_iff_hasInterlacingRoots_and_isCoprime`: separability and
  coprime weak-interlacing characterizations of `Polynomial.HasStrictlyInterlacingRoots`.
* `Polynomial.sign_eval_derivative_sortedRootsDesc`,
  `Polynomial.HasStrictlyInterlacingRoots.sign_eval_sortedRootsDesc`: derivative and evaluation
  `Real.sign` alternation along descending roots.
* `Matrix.tridiagonalSymmDiag_conj_tridiagonalMatrix`, `Matrix.splits_charpoly_tridiagonalMatrix`,
  `Matrix.nodup_roots_charpoly_tridiagonalMatrix`, `Matrix.separable_charpoly_tridiagonalMatrix`:
  positive diagonal symmetrization, real-rootedness, and eigenvalue simplicity under
  `0 < a i * c i`.
* `Matrix.hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading`,
  `Matrix.hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_trailing`: strict interlacing of
  leading and trailing `n × n` principal submatrices inside `(n + 1) × (n + 1)` tridiagonal
  matrices.
* `Matrix.charpoly_tridiagonalMatrix_zero_diag_comp_neg_X`,
  `Matrix.neg_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff`,
  `Matrix.zero_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff_odd`: zero-diagonal
  characteristic polynomial parity and root symmetry about `0`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `ISBN 978-0-521-54823-6`, `doi:10.1017/cbo9781139020411`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, `doi:10.56021/9781421407944`.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics **169**, Springer, 1997,
  `ISBN 978-0-387-94846-1`, `doi:10.1007/978-1-4612-0653-8`.
* G. Meurant, *Hessenberg and Tridiagonal Matrices*, Proposition 2.21.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Theorem 2.2.3.
* Jang Soo Kim, Victor Reiner, Laura Schoenzeit, *Note on adjacency spectra for twice punctured
  hypercubes*, arXiv:2608.27887 (2026) (source licensed under CC BY 4.0).

## Tags

tridiagonal matrix, Jacobi matrix, strict root interlacing, diagonal symmetrization,
spectral symmetry
-/

public section

open scoped Polynomial Matrix

/-! ### 1. Strict interlacing of finite real sets and IVT sign alternation -/

namespace Finset

/-- A finite real set `s` strictly interlaces `t` if `t.card = s.card + 1` and, writing `s` and `t`
in ascending order via `sort (· ≤ ·)`, every element `(s.sort (· ≤ ·))[i]` lies strictly between
`(t.sort (· ≤ ·))[i]` and `(t.sort (· ≤ ·))[i + 1]`. -/
@[expose] def StrictlyInterlaces (s t : Finset ℝ) : Prop :=
  t.card = s.card + 1 ∧
    ∀ (i : ℕ) (hs : i < (s.sort (· ≤ ·)).length) (ht : i + 1 < (t.sort (· ≤ ·)).length),
      (t.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[i] ∧
        (s.sort (· ≤ ·))[i] < (t.sort (· ≤ ·))[i + 1]

/-- Definitional equation for `Finset.StrictlyInterlaces`. -/
theorem strictlyInterlaces_def (s t : Finset ℝ) :
    s.StrictlyInterlaces t =
      (t.card = s.card + 1 ∧
        ∀ (i : ℕ) (hs : i < (s.sort (· ≤ ·)).length) (ht : i + 1 < (t.sort (· ≤ ·)).length),
          (t.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[i] ∧
            (s.sort (· ≤ ·))[i] < (t.sort (· ≤ ·))[i + 1]) := rfl

/-- Ascending characterization of `Finset.StrictlyInterlaces`. -/
theorem strictlyInterlaces_iff (s t : Finset ℝ) :
    s.StrictlyInterlaces t ↔
      t.card = s.card + 1 ∧
        ∀ (i : ℕ) (hs : i < (s.sort (· ≤ ·)).length) (ht : i + 1 < (t.sort (· ≤ ·)).length),
          (t.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[i] ∧
            (s.sort (· ≤ ·))[i] < (t.sort (· ≤ ·))[i + 1] := Iff.rfl

/-- If `s` strictly interlaces `t`, then `t.card = s.card + 1`. -/
theorem StrictlyInterlaces.card_eq {s t : Finset ℝ} (h : s.StrictlyInterlaces t) :
    t.card = s.card + 1 := h.1

/-- If `s` strictly interlaces `t`, then `t` is nonempty. -/
theorem StrictlyInterlaces.nonempty_right {s t : Finset ℝ} (h : s.StrictlyInterlaces t) :
    t.Nonempty := by have := h.1; exact Finset.card_pos.mp (by omega)

/-- Lower ascending inequality `(t.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[i]` from
`Finset.StrictlyInterlaces`. -/
theorem StrictlyInterlaces.sort_le_lt_left {s t : Finset ℝ} (h : s.StrictlyInterlaces t)
    {i : ℕ} (hs : i < (s.sort (· ≤ ·)).length) (ht : i < (t.sort (· ≤ ·)).length) :
    (t.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[i] := by
  have ht' : i + 1 < (t.sort (· ≤ ·)).length := by
    rw [Finset.length_sort] at hs ⊢; have := h.1; omega
  exact (h.2 i hs ht').1

/-- Upper ascending inequality `(s.sort (· ≤ ·))[i] < (t.sort (· ≤ ·))[i + 1]` from
`Finset.StrictlyInterlaces`. -/
theorem StrictlyInterlaces.sort_le_lt_right {s t : Finset ℝ} (h : s.StrictlyInterlaces t)
    {i : ℕ} (hs : i < (s.sort (· ≤ ·)).length) (ht : i + 1 < (t.sort (· ≤ ·)).length) :
    (s.sort (· ≤ ·))[i] < (t.sort (· ≤ ·))[i + 1] := (h.2 i hs ht).2

private lemma sort_le_mono (s : Finset ℝ) {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (s.sort (· ≤ ·))[i] ≤ (s.sort (· ≤ ·))[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≤ ·)) i j hi hj)

private lemma sort_ge_antitone (s : Finset ℝ) {i j : ℕ}
    (hi : i < (s.sort (· ≥ ·)).length) (hj : j < (s.sort (· ≥ ·)).length) (hij : i ≤ j) :
    (s.sort (· ≥ ·))[j] ≤ (s.sort (· ≥ ·))[i] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≥ ·)) i j hi hj)

private lemma sort_ge_strictAnti (s : Finset ℝ) {i j : ℕ}
    (hi : i < (s.sort (· ≥ ·)).length) (hj : j < (s.sort (· ≥ ·)).length) (hij : i < j) :
    (s.sort (· ≥ ·))[j] < (s.sort (· ≥ ·))[i] := by
  refine lt_of_le_of_ne (sort_ge_antitone s hi hj hij.le) fun heq ↦ ?_
  have := (List.Nodup.getElem_inj_iff (s.sort_nodup (· ≥ ·))).mp heq.symm; omega

/-- Strictly interlacing finite subsets of `ℝ` are disjoint. -/
theorem StrictlyInterlaces.disjoint {s t : Finset ℝ} (h : s.StrictlyInterlaces t) :
    Disjoint s t := by
  refine Finset.disjoint_left.mpr fun x hxs hxt ↦ ?_
  rcases List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hxs) with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hxt) with ⟨j, hj, heq⟩
  have hlen_s := Finset.length_sort (s := s) (· ≤ ·)
  have hlen_t := Finset.length_sort (s := t) (· ≤ ·)
  have hcard := h.1
  by_cases hji : j ≤ i
  · have hi_t : i < (t.sort (· ≤ ·)).length := by omega
    linarith [sort_le_mono t hj hi_t hji, h.sort_le_lt_left hi hi_t]
  · have hi1_t : i + 1 < (t.sort (· ≤ ·)).length := by omega
    linarith [h.sort_le_lt_right hi hi1_t, sort_le_mono t hi1_t hj (by omega)]

/-- For any finite subset `s` of `ℝ`, its descending sort `s.sort (· ≥ ·)` is the reversal of its
ascending sort `s.sort (· ≤ ·)`. -/
theorem sort_ge_eq_reverse_sort_le (s : Finset ℝ) :
    s.sort (· ≥ ·) = (s.sort (· ≤ ·)).reverse := by
  have hperm : (s.sort (· ≥ ·)).Perm (s.sort (· ≤ ·)).reverse :=
    (List.perm_ext_iff_of_nodup (s.sort_nodup (· ≥ ·))
      (List.nodup_reverse.mpr (s.sort_nodup (· ≤ ·)))).mpr fun x ↦ by simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (s.pairwise_sort (· ≥ ·)) (List.pairwise_reverse.mpr (s.pairwise_sort (· ≤ ·)))

/-- Descending characterization of `Finset.StrictlyInterlaces` via `sort (· ≥ ·)`:
`t.card = s.card + 1` and `(t.sort (· ≥ ·))[i + 1] < (s.sort (· ≥ ·))[i] < (t.sort (· ≥ ·))[i]`
for all `0 ≤ i < s.card`. -/
theorem strictlyInterlaces_iff_sort_ge (s t : Finset ℝ) :
    s.StrictlyInterlaces t ↔
      t.card = s.card + 1 ∧
        ∀ (i : ℕ) (hs : i < (s.sort (· ≥ ·)).length) (ht : i + 1 < (t.sort (· ≥ ·)).length),
          (t.sort (· ≥ ·))[i + 1] < (s.sort (· ≥ ·))[i] ∧
            (s.sort (· ≥ ·))[i] < (t.sort (· ≥ ·))[i] := by
  rw [strictlyInterlaces_iff]
  have hs_le := Finset.length_sort (s := s) (· ≤ ·)
  have ht_le := Finset.length_sort (s := t) (· ≤ ·)
  have hs_ge := Finset.length_sort (s := s) (· ≥ ·)
  have ht_ge := Finset.length_sort (s := t) (· ≥ ·)
  refine ⟨fun ⟨hcard, hall⟩ ↦ ⟨hcard, fun i hs _ht ↦ ?_⟩,
    fun ⟨hcard, hall⟩ ↦ ⟨hcard, fun i hs _ht ↦ ?_⟩⟩
  · have hpair := hall (s.card - 1 - i) (by omega) (by omega)
    simp only [sort_ge_eq_reverse_sort_le, List.getElem_reverse, hs_le, ht_le]
    simpa only [show t.card - 1 - (i + 1) = s.card - 1 - i by omega,
      show t.card - 1 - i = s.card - 1 - i + 1 by omega] using hpair
  · have hpair := hall (s.card - 1 - i) (by omega) (by omega)
    simp only [sort_ge_eq_reverse_sort_le, List.getElem_reverse, hs_le, ht_le] at hpair
    simpa only [show t.card - 1 - (s.card - 1 - i + 1) = i by omega,
      show s.card - 1 - (s.card - 1 - i) = i by omega,
      show t.card - 1 - (s.card - 1 - i) = i + 1 by omega] using hpair

/-- Lower descending inequality `(t.sort (· ≥ ·))[i + 1] < (s.sort (· ≥ ·))[i]` from
`Finset.StrictlyInterlaces`. -/
theorem StrictlyInterlaces.sort_ge_lt_left {s t : Finset ℝ} (h : s.StrictlyInterlaces t)
    {i : ℕ} (hs : i < (s.sort (· ≥ ·)).length) (ht : i + 1 < (t.sort (· ≥ ·)).length) :
    (t.sort (· ≥ ·))[i + 1] < (s.sort (· ≥ ·))[i] :=
  ((strictlyInterlaces_iff_sort_ge s t).mp h).2 i hs ht |>.1

/-- Upper descending inequality `(s.sort (· ≥ ·))[i] < (t.sort (· ≥ ·))[i]` from
`Finset.StrictlyInterlaces`. -/
theorem StrictlyInterlaces.sort_ge_lt_right {s t : Finset ℝ} (h : s.StrictlyInterlaces t)
    {i : ℕ} (hs : i < (s.sort (· ≥ ·)).length) (ht : i < (t.sort (· ≥ ·)).length) :
    (s.sort (· ≥ ·))[i] < (t.sort (· ≥ ·))[i] := by
  have ht' : i + 1 < (t.sort (· ≥ ·)).length := by
    rw [Finset.length_sort] at hs ⊢; have := h.1; omega
  exact ((strictlyInterlaces_iff_sort_ge s t).mp h).2 i hs ht' |>.2

private lemma sort_le_image_neg (s : Finset ℝ) :
    (s.image Neg.neg).sort (· ≤ ·) = (s.sort (· ≥ ·)).map Neg.neg := by
  have hnd : ((s.sort (· ≥ ·)).map Neg.neg).Nodup := (s.sort_nodup (· ≥ ·)).map neg_injective
  have hperm : ((s.image Neg.neg).sort (· ≤ ·)).Perm ((s.sort (· ≥ ·)).map Neg.neg) :=
    (List.perm_ext_iff_of_nodup ((s.image Neg.neg).sort_nodup (· ≤ ·)) hnd).mpr fun x ↦ by
      simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((s.image Neg.neg).pairwise_sort (· ≤ ·))
    (List.pairwise_map.mpr ((s.pairwise_sort (· ≥ ·)).imp fun h ↦ neg_le_neg h))

/-- Reflection symmetry: negating two strictly interlacing finite subsets of `ℝ` preserves
`Finset.StrictlyInterlaces`. -/
theorem StrictlyInterlaces.image_neg {s t : Finset ℝ} (h : s.StrictlyInterlaces t) :
    (s.image Neg.neg).StrictlyInterlaces (t.image Neg.neg) := by
  rw [strictlyInterlaces_iff_sort_ge] at h; rw [strictlyInterlaces_iff]
  have hs_card : (s.image Neg.neg).card = s.card := Finset.card_image_of_injective s neg_injective
  have ht_card : (t.image Neg.neg).card = t.card := Finset.card_image_of_injective t neg_injective
  refine ⟨by rw [hs_card, ht_card, h.1], fun i hs ht ↦ ?_⟩
  simp only [sort_le_image_neg, List.length_map, List.getElem_map] at hs ht ⊢
  exact ⟨neg_lt_neg (h.2 i hs ht).2, neg_lt_neg (h.2 i hs ht).1⟩

/-- Negating both sets preserves and reflects `Finset.StrictlyInterlaces`. -/
@[grind =] theorem strictlyInterlaces_image_neg_iff (s t : Finset ℝ) :
    (s.image Neg.neg).StrictlyInterlaces (t.image Neg.neg) ↔ s.StrictlyInterlaces t := by
  refine ⟨fun h ↦ ?_, StrictlyInterlaces.image_neg⟩
  have h2 := h.image_neg
  have himg : ∀ u : Finset ℝ, (u.image Neg.neg).image Neg.neg = u := fun u ↦ by
    ext x; simp [neg_eq_iff_eq_neg]
  rwa [himg s, himg t] at h2

/-- The empty set strictly interlaces every singleton in `ℝ`. -/
theorem strictlyInterlaces_empty_singleton (x : ℝ) :
    (∅ : Finset ℝ).StrictlyInterlaces {x} := ⟨by simp, fun i hs _ ↦ by simp at hs⟩

/-- A finite subset `t ⊂ ℝ` is strictly interlaced by `∅` if and only if `t.card = 1`. -/
theorem strictlyInterlaces_empty_left_iff (t : Finset ℝ) :
    (∅ : Finset ℝ).StrictlyInterlaces t ↔ t.card = 1 :=
  ⟨fun h ↦ by simpa using h.1, fun h ↦ ⟨by simpa using h, fun i hs _ ↦ by simp at hs⟩⟩

private lemma exists_root_in_Ioo_of_mul_neg {p : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hneg : p.eval u * p.eval v < 0) : ∃ r ∈ Set.Ioo u v, p.eval r = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
  · have hv : 0 < p.eval v := pos_of_mul_neg_right hneg hu.le
    rcases intermediate_value_Ioo huv.le p.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo (p.eval u) (p.eval v) from ⟨hu, hv⟩) with ⟨r, hr, hpr⟩
    exact ⟨r, hr, hpr⟩
  · have hv : p.eval v < 0 := neg_of_mul_neg_right hneg hu.le
    rcases intermediate_value_Ioo' huv.le p.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo (p.eval v) (p.eval u) from ⟨hv, hu⟩) with ⟨r, hr, hpr⟩
    exact ⟨r, hr, hpr⟩

/-- **Intermediate Value Theorem sign-alternation criterion for filtered root sets.** Given a
nonzero polynomial `p : ℝ[X]`, a nonempty finite set `t : Finset ℝ` with descending enumeration
`xs = t.sort (· ≥ ·)`, and a predicate `P : ℝ → Prop` containing every open interval
`Set.Ioo xs[i + 1] xs[i]`, if `(p.roots.toFinset.filter P).card + 1 ≤ t.card` and
`0 < (-1 : ℝ) ^ i * p.eval xs[i]` for all `0 ≤ i < xs.length`, then `p.roots.toFinset.filter P` has
cardinality `t.card - 1` and strictly interlaces `t`. -/
theorem strictlyInterlaces_filter_roots_of_sign_alternation {p : ℝ[X]} (hp0 : p ≠ 0)
    {t : Finset ℝ} (ht : 1 ≤ t.card) (P : ℝ → Prop) [DecidablePred P]
    (hIoo : ∀ (i : ℕ) (hi : i + 1 < (t.sort (· ≥ ·)).length),
      ∀ r ∈ Set.Ioo ((t.sort (· ≥ ·))[i + 1]) ((t.sort (· ≥ ·))[i]), P r)
    (hcard : (p.roots.toFinset.filter P).card + 1 ≤ t.card)
    (hsign : ∀ (i : ℕ) (hi : i < (t.sort (· ≥ ·)).length),
      0 < (-1 : ℝ) ^ i * p.eval ((t.sort (· ≥ ·))[i])) :
    (p.roots.toFinset.filter P).card + 1 = t.card ∧
      (p.roots.toFinset.filter P).StrictlyInterlaces t := by
  have hxs_len : (t.sort (· ≥ ·)).length = t.card := Finset.length_sort _
  -- Step 1: Extract one root `r k` in each open interval `(x_{k+1}, x_k)` via IVT.
  have hex : ∀ k : Fin (t.card - 1),
      ∃ r ∈ Set.Ioo ((t.sort (· ≥ ·))[k.val + 1]'(by have := k.isLt; omega))
        ((t.sort (· ≥ ·))[k.val]'(by have := k.isLt; omega)), p.eval r = 0 := fun k ↦ by
    have hk_lt := k.isLt
    have hk0 : k.val < (t.sort (· ≥ ·)).length := by omega
    have hk1 : k.val + 1 < (t.sort (· ≥ ·)).length := by omega
    have hlt := sort_ge_strictAnti t hk0 hk1 (Nat.lt_succ_self _)
    have hpow : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ (k.val + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hmul := mul_pos (hsign k.val hk0) (hsign (k.val + 1) hk1)
    have hid : ((-1 : ℝ) ^ k.val * p.eval ((t.sort (· ≥ ·))[k.val])) *
        ((-1 : ℝ) ^ (k.val + 1) * p.eval ((t.sort (· ≥ ·))[k.val + 1])) =
        -(p.eval ((t.sort (· ≥ ·))[k.val + 1]) * p.eval ((t.sort (· ≥ ·))[k.val])) := by
      calc ((-1 : ℝ) ^ k.val * p.eval ((t.sort (· ≥ ·))[k.val])) *
            ((-1 : ℝ) ^ (k.val + 1) * p.eval ((t.sort (· ≥ ·))[k.val + 1]))
          = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ (k.val + 1)) *
              (p.eval ((t.sort (· ≥ ·))[k.val + 1]) *
                p.eval ((t.sort (· ≥ ·))[k.val])) := by ring
        _ = -(p.eval ((t.sort (· ≥ ·))[k.val + 1]) *
              p.eval ((t.sort (· ≥ ·))[k.val])) := by
            rw [hpow]; ring
    exact exists_root_in_Ioo_of_mul_neg hlt (by linarith)
  choose r hr_mem hr_root using hex
  -- Step 2: Show the `t.card - 1` roots `r k` lie in `S`, descend strictly, and exhaust `S`.
  set S := p.roots.toFinset.filter P
  have hr_in_S : ∀ k : Fin (t.card - 1), r k ∈ S := fun k ↦ by
    have := k.isLt
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr
      (hr_root k)), hIoo k.val (by omega) (r k) (hr_mem k)⟩
  have hr_anti : StrictAnti r := fun i j hij ↦ by
    have hij' : i.val + 1 ≤ j.val := hij
    exact lt_trans (lt_of_lt_of_le (hr_mem j).2
      (sort_ge_antitone t (i := i.val + 1) (j := j.val)
        (by have := i.isLt; omega) (by have := j.isLt; omega) hij')) (hr_mem i).1
  have hr_inj : Function.Injective r := hr_anti.injective
  have hsub : Finset.univ.image r ⊆ S := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hr_in_S k
  have himg_card : (Finset.univ.image r).card = t.card - 1 := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hScard_ge : t.card - 1 ≤ S.card := himg_card ▸ Finset.card_le_card hsub
  have hScard_eq : S.card + 1 = t.card := by omega
  have hS_eq : S = Finset.univ.image r := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Step 3: Identify `S.sort (· ≥ ·)` with `List.ofFn r` and conclude strict interlacing.
  have hsort_S : S.sort (· ≥ ·) = List.ofFn r := by
    have hperm : (S.sort (· ≥ ·)).Perm (List.ofFn r) :=
      (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≥ ·))
        (List.nodup_ofFn.mpr hr_inj)).mpr fun x ↦ by simp [Finset.mem_sort, hS_eq]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (S.pairwise_sort (· ≥ ·)) (List.pairwise_ofFn.mpr fun i j hij ↦ (hr_anti hij).le)
  refine ⟨hScard_eq, (strictlyInterlaces_iff_sort_ge S t).mpr ⟨hScard_eq.symm, fun i hs _ ↦ ?_⟩⟩
  have hi_lt : i < t.card - 1 := by rw [Finset.length_sort] at hs; omega
  have hget : (S.sort (· ≥ ·))[i] = r ⟨i, hi_lt⟩ := by simp [hsort_S]
  rw [hget]; exact ⟨(hr_mem ⟨i, hi_lt⟩).1, (hr_mem ⟨i, hi_lt⟩).2⟩

/-- Opposite-parity companion to `Finset.strictlyInterlaces_filter_roots_of_sign_alternation` when
`(-1 : ℝ) ^ i * p.eval ((t.sort (· ≥ ·))[i]) < 0` for all `0 ≤ i < (t.sort (· ≥ ·)).length`. -/
theorem strictlyInterlaces_filter_roots_of_sign_alternation_neg {p : ℝ[X]} (hp0 : p ≠ 0)
    {t : Finset ℝ} (ht : 1 ≤ t.card) (P : ℝ → Prop) [DecidablePred P]
    (hIoo : ∀ (i : ℕ) (hi : i + 1 < (t.sort (· ≥ ·)).length),
      ∀ r ∈ Set.Ioo ((t.sort (· ≥ ·))[i + 1]) ((t.sort (· ≥ ·))[i]), P r)
    (hcard : (p.roots.toFinset.filter P).card + 1 ≤ t.card)
    (hsign : ∀ (i : ℕ) (hi : i < (t.sort (· ≥ ·)).length),
      (-1 : ℝ) ^ i * p.eval ((t.sort (· ≥ ·))[i]) < 0) :
    (p.roots.toFinset.filter P).card + 1 = t.card ∧
      (p.roots.toFinset.filter P).StrictlyInterlaces t := by
  simpa only [Polynomial.roots_neg] using
    strictlyInterlaces_filter_roots_of_sign_alternation (neg_ne_zero.mpr hp0) ht P hIoo
      (by simpa only [Polynomial.roots_neg] using hcard)
      (fun i hi ↦ by simpa only [Polynomial.eval_neg, mul_neg, Left.neg_pos_iff] using hsign i hi)

end Finset

/-! ### 2. Strict root interlacing of real-rooted separable polynomials -/

namespace Polynomial

/-- Two real polynomials `f` and `g` have strictly interlacing roots (`f.HasStrictlyInterlacingRoots
g`) if both are nonzero, split over `ℝ`, have simple roots (`roots.Nodup`), and `f.roots.toFinset`
strictly interlaces `g.roots.toFinset`. -/
@[expose] def HasStrictlyInterlacingRoots (f g : ℝ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
    f.roots.toFinset.StrictlyInterlaces g.roots.toFinset

/-- Definitional unfolding of `Polynomial.HasStrictlyInterlacingRoots`. -/
theorem hasStrictlyInterlacingRoots_def (f g : ℝ[X]) :
    f.HasStrictlyInterlacingRoots g =
      (f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        f.roots.toFinset.StrictlyInterlaces g.roots.toFinset) := rfl

/-- Equivalence unfolding `Polynomial.HasStrictlyInterlacingRoots`. -/
theorem hasStrictlyInterlacingRoots_iff (f g : ℝ[X]) :
    f.HasStrictlyInterlacingRoots g ↔
      f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        f.roots.toFinset.StrictlyInterlaces g.roots.toFinset := Iff.rfl

/-- Constructor for `Polynomial.HasStrictlyInterlacingRoots` deducing `g ≠ 0` automatically from
`f.roots.toFinset.StrictlyInterlaces g.roots.toFinset`. -/
theorem hasStrictlyInterlacingRoots_of_strictlyInterlaces {f g : ℝ[X]} (hf0 : f ≠ 0)
    (hf : f.Splits) (hg : g.Splits) (hfnd : f.roots.Nodup) (hgnd : g.roots.Nodup)
    (hint : f.roots.toFinset.StrictlyInterlaces g.roots.toFinset) :
    f.HasStrictlyInterlacingRoots g :=
  ⟨hf0, fun hg0 ↦ by have := hint.card_eq; simp [hg0] at this, hf, hg, hfnd, hgnd, hint⟩

/-- The left polynomial in a `HasStrictlyInterlacingRoots` pair is nonzero. -/
theorem HasStrictlyInterlacingRoots.ne_zero_left {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : f ≠ 0 := h.1

/-- The right polynomial in a `HasStrictlyInterlacingRoots` pair is nonzero. -/
theorem HasStrictlyInterlacingRoots.ne_zero_right {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : g ≠ 0 := h.2.1

/-- The left polynomial in a `HasStrictlyInterlacingRoots` pair splits over `ℝ`. -/
theorem HasStrictlyInterlacingRoots.splits_left {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : f.Splits := h.2.2.1

/-- The right polynomial in a `HasStrictlyInterlacingRoots` pair splits over `ℝ`. -/
theorem HasStrictlyInterlacingRoots.splits_right {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : g.Splits := h.2.2.2.1

/-- The left polynomial in a `HasStrictlyInterlacingRoots` pair has simple roots. -/
theorem HasStrictlyInterlacingRoots.nodup_roots_left {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : f.roots.Nodup := h.2.2.2.2.1

/-- The right polynomial in a `HasStrictlyInterlacingRoots` pair has simple roots. -/
theorem HasStrictlyInterlacingRoots.nodup_roots_right {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : g.roots.Nodup := h.2.2.2.2.2.1

/-- The root `Finset`s of a `HasStrictlyInterlacingRoots` pair satisfy `Finset.StrictlyInterlaces`.
-/
theorem HasStrictlyInterlacingRoots.strictlyInterlaces {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) :
    f.roots.toFinset.StrictlyInterlaces g.roots.toFinset := h.2.2.2.2.2.2

/-- When `f` has simple roots, sorting `f.roots.toFinset` in descending order coincides with
`f.sortedRootsDesc`. -/
theorem sort_ge_toFinset_roots_eq_sortedRootsDesc {f : ℝ[X]} (hnd : f.roots.Nodup) :
    f.roots.toFinset.sort (· ≥ ·) = f.sortedRootsDesc := by
  rw [Finset.sort, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd, sortedRootsDesc_def]

/-- If `f` has strictly interlacing roots with `g`, then `g.natDegree = f.natDegree + 1`. -/
theorem HasStrictlyInterlacingRoots.natDegree_eq {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : g.natDegree = f.natDegree + 1 := by
  rw [h.splits_right.natDegree_eq_card_roots, h.splits_left.natDegree_eq_card_roots,
    ← Multiset.toFinset_card_of_nodup h.nodup_roots_right,
    ← Multiset.toFinset_card_of_nodup h.nodup_roots_left, h.strictlyInterlaces.card_eq]

private lemma eq_C_leadingCoeff_mul_prod_toFinset_of_splits_of_nodup {f : ℝ[X]}
    (hf : f.Splits) (hnd : f.roots.Nodup) :
    f = C f.leadingCoeff * ∏ r ∈ f.roots.toFinset, (X - C r) := by
  conv_lhs => rw [hf.eq_prod_roots]
  congr 1; rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

private lemma separable_of_splits_of_nodup {f : ℝ[X]} (hf0 : f ≠ 0) (hf : f.Splits)
    (hnd : f.roots.Nodup) : f.Separable := by
  rw [eq_C_leadingCoeff_mul_prod_toFinset_of_splits_of_nodup hf hnd]
  exact Separable.unit_mul (isUnit_C.mpr (leadingCoeff_ne_zero.mpr hf0).isUnit)
    ((separable_prod_X_sub_C_iff' (f := id)).mpr fun _ _ _ _ h ↦ h)

/-- If `f` has strictly interlacing roots with `g`, then `f` is separable. -/
theorem HasStrictlyInterlacingRoots.separable_left {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : f.Separable :=
  separable_of_splits_of_nodup h.ne_zero_left h.splits_left h.nodup_roots_left

/-- If `f` has strictly interlacing roots with `g`, then `g` is separable. -/
theorem HasStrictlyInterlacingRoots.separable_right {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : g.Separable :=
  separable_of_splits_of_nodup h.ne_zero_right h.splits_right h.nodup_roots_right

/-- Characterization of `HasStrictlyInterlacingRoots` via `Polynomial.Separable`. -/
theorem hasStrictlyInterlacingRoots_iff_separable (f g : ℝ[X]) :
    f.HasStrictlyInterlacingRoots g ↔
      f.Splits ∧ g.Splits ∧ f.Separable ∧ g.Separable ∧
        f.roots.toFinset.StrictlyInterlaces g.roots.toFinset :=
  ⟨fun h ↦ ⟨h.splits_left, h.splits_right, h.separable_left, h.separable_right,
      h.strictlyInterlaces⟩,
   fun ⟨hf, hg, hsf, hsg, hint⟩ ↦
      ⟨hsf.ne_zero, hsg.ne_zero, hf, hg, nodup_roots hsf, nodup_roots hsg, hint⟩⟩

/-- Length relation `g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1` under
`HasStrictlyInterlacingRoots`. -/
theorem HasStrictlyInterlacingRoots.length_sortedRootsDesc_eq {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) :
    g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1 := by
  rw [length_sortedRootsDesc_of_splits h.splits_right,
    length_sortedRootsDesc_of_splits h.splits_left, h.natDegree_eq]

/-- Strict upper descending inequality `f.sortedRootsDesc[i] < g.sortedRootsDesc[i]` under
`HasStrictlyInterlacingRoots`. -/
theorem HasStrictlyInterlacingRoots.sortedRootsDesc_lt_left {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) {i : ℕ}
    (hf : i < f.sortedRootsDesc.length) (hg : i < g.sortedRootsDesc.length) :
    f.sortedRootsDesc[i] < g.sortedRootsDesc[i] := by
  have h1 := h.strictlyInterlaces.sort_ge_lt_right
    (i := i) (by rwa [sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_left])
    (by rwa [sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_right])
  simpa only [sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_left,
    sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_right] using h1

/-- Strict lower descending inequality `g.sortedRootsDesc[i + 1] < f.sortedRootsDesc[i]` under
`HasStrictlyInterlacingRoots`. -/
theorem HasStrictlyInterlacingRoots.sortedRootsDesc_lt_right {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) {i : ℕ}
    (hf : i < f.sortedRootsDesc.length) (hg : i + 1 < g.sortedRootsDesc.length) :
    g.sortedRootsDesc[i + 1] < f.sortedRootsDesc[i] := by
  have h1 := h.strictlyInterlaces.sort_ge_lt_left
    (i := i) (by rwa [sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_left])
    (by rwa [sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_right])
  simpa only [sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_left,
    sort_ge_toFinset_roots_eq_sortedRootsDesc h.nodup_roots_right] using h1

/-- Strict root interlacing implies weak root interlacing (`Polynomial.HasInterlacingRoots`). -/
theorem HasStrictlyInterlacingRoots.hasInterlacingRoots {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : f.HasInterlacingRoots g :=
  ⟨Or.inr h.length_sortedRootsDesc_eq,
   fun _ hf hg ↦ (h.sortedRootsDesc_lt_left hf hg).le,
   fun _ hf hg ↦ (h.sortedRootsDesc_lt_right hf hg).le⟩

/-- Polynomials with strictly interlacing roots are coprime in `ℝ[X]`. -/
theorem HasStrictlyInterlacingRoots.isCoprime {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) : IsCoprime f g := by
  rw [eq_C_leadingCoeff_mul_prod_toFinset_of_splits_of_nodup h.splits_left h.nodup_roots_left,
    eq_C_leadingCoeff_mul_prod_toFinset_of_splits_of_nodup h.splits_right h.nodup_roots_right]
  have huf : IsUnit (C f.leadingCoeff) :=
    isUnit_C.mpr (leadingCoeff_ne_zero.mpr h.ne_zero_left).isUnit
  have hug : IsUnit (C g.leadingCoeff) :=
    isUnit_C.mpr (leadingCoeff_ne_zero.mpr h.ne_zero_right).isUnit
  refine (isCoprime_mul_unit_left_left huf _ _).mpr ((isCoprime_mul_unit_left_right hug _ _).mpr ?_)
  refine IsCoprime.prod_left fun r hr ↦ IsCoprime.prod_right fun s hs ↦ ?_
  have hne : r ≠ s := fun heq ↦ Finset.disjoint_left.mp h.strictlyInterlaces.disjoint hr (heq ▸ hs)
  exact isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr hne).isUnit)

/-- Constructor upgrading coprime weak interlacing (`HasInterlacingRoots`) of consecutive degrees
`g.natDegree = f.natDegree + 1` to `HasStrictlyInterlacingRoots`. -/
theorem hasStrictlyInterlacingRoots_of_hasInterlacingRoots_of_isCoprime {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits) (hdeg : g.natDegree = f.natDegree + 1)
    (hcop : IsCoprime f g) (hint : f.HasInterlacingRoots g) :
    f.HasStrictlyInterlacingRoots g := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hdeg
  have hf0 : f ≠ 0 := fun h0 ↦ by
    subst h0; have := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp hcop); omega
  have hfnd := hint.nodup_left_of_isCoprime hf0 hg0 hcop
  have hgnd := hint.nodup_right_of_isCoprime hf0 hg0 hcop
  have hstrict := hint.strict_lt_of_isCoprime hf0 hg0 hcop
  refine ⟨hf0, hg0, hf, hg, hfnd, hgnd,
    (Finset.strictlyInterlaces_iff_sort_ge _ _).mpr ⟨?_, fun i hs ht ↦ ?_⟩⟩
  · rw [Multiset.toFinset_card_of_nodup hgnd, Multiset.toFinset_card_of_nodup hfnd,
      ← hg.natDegree_eq_card_roots, ← hf.natDegree_eq_card_roots, hdeg]
  · rw [sort_ge_toFinset_roots_eq_sortedRootsDesc hfnd] at hs
    rw [sort_ge_toFinset_roots_eq_sortedRootsDesc hgnd] at ht
    simpa only [sort_ge_toFinset_roots_eq_sortedRootsDesc hfnd,
      sort_ge_toFinset_roots_eq_sortedRootsDesc hgnd] using
      ⟨hstrict.2 i hs ht, hstrict.1 i hs (Nat.lt_of_succ_lt ht)⟩

/-- Equivalence between `HasStrictlyInterlacingRoots` and coprime `HasInterlacingRoots` of
consecutive degrees. -/
theorem hasStrictlyInterlacingRoots_iff_hasInterlacingRoots_and_isCoprime (f g : ℝ[X]) :
    f.HasStrictlyInterlacingRoots g ↔
      f.Splits ∧ g.Splits ∧ g.natDegree = f.natDegree + 1 ∧
        IsCoprime f g ∧ f.HasInterlacingRoots g :=
  ⟨fun h ↦ ⟨h.splits_left, h.splits_right, h.natDegree_eq, h.isCoprime, h.hasInterlacingRoots⟩,
   fun ⟨hf, hg, hdeg, hcop, hint⟩ ↦
      hasStrictlyInterlacingRoots_of_hasInterlacingRoots_of_isCoprime hf hg hdeg hcop hint⟩

private lemma sign_eq_pow_neg_one_of_mul_pos {x : ℝ} {i : ℕ} (h : 0 < (-1 : ℝ) ^ i * x) :
    Real.sign x = (-1 : ℝ) ^ i := by
  rcases neg_one_pow_eq_or ℝ i with hpow | hpow
  · rw [hpow, one_mul] at h; rw [Real.sign_of_pos h, hpow]
  · rw [hpow, neg_one_mul, Left.neg_pos_iff] at h; rw [Real.sign_of_neg h, hpow]

/-- At the `i`-th descending simple root of a splitting polynomial `g : ℝ[X]` with positive leading
coefficient, `(-1)^i * g'(r_i) > 0`. -/
theorem mul_pow_neg_one_eval_derivative_sortedRootsDesc_pos {g : ℝ[X]} (hg : g.Splits)
    (hnd : g.roots.Nodup) (hlead : 0 < g.leadingCoeff) {i : ℕ}
    (hi : i < g.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ i * g.derivative.eval (g.sortedRootsDesc[i]) :=
  eval_derivative_sortedRootsDesc_sign_pos ⟨hg, hlead⟩ hnd hi

/-- At the `i`-th descending simple root of a splitting polynomial `g : ℝ[X]` with positive leading
coefficient, `Real.sign (g'(r_i)) = (-1)^i`. -/
theorem sign_eval_derivative_sortedRootsDesc {g : ℝ[X]} (hg : g.Splits)
    (hnd : g.roots.Nodup) (hlead : 0 < g.leadingCoeff) {i : ℕ}
    (hi : i < g.sortedRootsDesc.length) :
    Real.sign (g.derivative.eval (g.sortedRootsDesc[i])) = (-1 : ℝ) ^ i :=
  sign_eq_pow_neg_one_of_mul_pos
    (mul_pow_neg_one_eval_derivative_sortedRootsDesc_pos hg hnd hlead hi)

/-- If `f` has strictly interlacing roots with `g` and both have positive leading coefficients,
then `(-1)^i * f(r_i) > 0` at every descending root `r_i = g.sortedRootsDesc[i]` of `g`. -/
theorem HasStrictlyInterlacingRoots.mul_pow_neg_one_eval_sortedRootsDesc_pos {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff)
    {i : ℕ} (hi : i < g.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ i * f.eval (g.sortedRootsDesc[i]) :=
  eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime ⟨h.splits_left, hf⟩
    ⟨h.splits_right, hg⟩ h.isCoprime
    (brandenInterlaces_of_hasInterlacingRoots ⟨h.splits_left, hf⟩ ⟨h.splits_right, hg⟩
      h.hasInterlacingRoots) hi

/-- If `f` has strictly interlacing roots with `g` and both have positive leading coefficients,
then `Real.sign (f(r_i)) = (-1)^i` at every descending root `r_i = g.sortedRootsDesc[i]` of `g`. -/
theorem HasStrictlyInterlacingRoots.sign_eval_sortedRootsDesc {f g : ℝ[X]}
    (h : f.HasStrictlyInterlacingRoots g) (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff)
    {i : ℕ} (hi : i < g.sortedRootsDesc.length) :
    Real.sign (f.eval (g.sortedRootsDesc[i])) = (-1 : ℝ) ^ i :=
  sign_eq_pow_neg_one_of_mul_pos (h.mul_pow_neg_one_eval_sortedRootsDesc_pos hf hg hi)

end Polynomial

/-! ### 3. Symmetrizable tridiagonal matrices, strict interlacing, and zero-diagonal parity -/

namespace Matrix

section SubmatrixAndCharpoly

/-- Deleting row and column `0` (`submatrix Fin.succ Fin.succ`) of an `(n + 1) × (n + 1)`
`tridiagonalMatrix` shifts its three parameter sequences by `+1`. -/
@[simp, grind =] theorem submatrix_succ_tridiagonalMatrix {R : Type*} [Zero R] (a b c : ℕ → R)
    (n : ℕ) : (tridiagonalMatrix a b c (n + 1)).submatrix Fin.succ Fin.succ =
      tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ c (k + 1)) n := by
  ext i j; rw [submatrix_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  simp [Fin.val_succ]

/-- Reversing rows and columns of `tridiagonalMatrix a b c n` via `Fin.revPerm` reverses the main
diagonal and swaps and reverses the subdiagonal and superdiagonal. -/
theorem submatrix_revPerm_tridiagonalMatrix {R : Type*} [Zero R] (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).submatrix Fin.revPerm Fin.revPerm =
      tridiagonalMatrix (fun k ↦ c (n - 2 - k)) (fun k ↦ b (n - 1 - k))
        (fun k ↦ a (n - 2 - k)) n := by
  ext i j; have hi := i.isLt; have hj := j.isLt
  rw [submatrix_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- Every `tridiagonalMatrix s b s n` with equal subdiagonal and superdiagonal sequences is
symmetric. -/
theorem isSymm_tridiagonalMatrix_same {R : Type*} [Zero R] (s b : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix s b s n).IsSymm := by rw [IsSymm, tridiagonalMatrix_transpose]

private lemma charmatrix_tridiagonalMatrix {R : Type*} [CommRing R] (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).charmatrix =
      tridiagonalMatrix (fun j ↦ -Polynomial.C (a j))
        (fun i ↦ Polynomial.X - Polynomial.C (b i))
        (fun i ↦ -Polynomial.C (c i)) n := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [charmatrix_apply_eq, tridiagonalMatrix_apply]
  · have hval : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    rw [charmatrix_apply_ne _ _ _ hij, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
    simp only [hval, ↓reduceIte]; split_ifs <;> simp

private lemma charpoly_tridiag_zero_aux {R : Type*} [CommRing R]
    (a b c : ℕ → R) : (tridiagonalMatrix a b c 0).charpoly = 1 := charpoly_isEmpty

private lemma charpoly_tridiag_one_aux {R : Type*} [CommRing R]
    (a b c : ℕ → R) :
    (tridiagonalMatrix a b c 1).charpoly = Polynomial.X - Polynomial.C (b 0) := by
  rw [Matrix.charpoly, charmatrix_tridiagonalMatrix, det_tridiagonalMatrix_one]

private lemma charpoly_tridiag_add_two_aux {R : Type*} [CommRing R] (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c (n + 2)).charpoly =
      (Polynomial.X - Polynomial.C (b (n + 1))) *
          (tridiagonalMatrix a b c (n + 1)).charpoly -
        Polynomial.C (a n * c n) * (tridiagonalMatrix a b c n).charpoly := by
  simp only [Matrix.charpoly, charmatrix_tridiagonalMatrix]
  rw [det_tridiagonalMatrix_add_two]; simp only [neg_mul_neg, ← map_mul]

private lemma isCoprime_charpoly_tridiagonalMatrix {K : Type*} [Field K] {a b c : ℕ → K} {n : ℕ}
    (hne : ∀ i < n, a i * c i ≠ 0) :
    IsCoprime (tridiagonalMatrix a b c n).charpoly (tridiagonalMatrix a b c (n + 1)).charpoly := by
  induction n with
  | zero => rw [charpoly_tridiag_zero_aux]; exact isCoprime_one_left
  | succ m ih =>
    rcases ih (fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)) with ⟨u, v, huv⟩
    set inv := Polynomial.C ((a m * c m)⁻¹)
    refine ⟨v + inv * u * (Polynomial.X - Polynomial.C (b (m + 1))), -inv * u, ?_⟩
    rw [charpoly_tridiag_add_two_aux]
    have hmul : inv * Polynomial.C (a m * c m) = 1 := by
      simp only [inv, ← map_mul, inv_mul_cancel₀ (hne m (Nat.lt_succ_self m)), map_one]
    calc (v + inv * u * (Polynomial.X - Polynomial.C (b (m + 1)))) *
            (tridiagonalMatrix a b c (m + 1)).charpoly +
          (-inv * u) * ((Polynomial.X - Polynomial.C (b (m + 1))) *
            (tridiagonalMatrix a b c (m + 1)).charpoly -
            Polynomial.C (a m * c m) * (tridiagonalMatrix a b c m).charpoly)
        = (inv * Polynomial.C (a m * c m)) * (u * (tridiagonalMatrix a b c m).charpoly) +
            v * (tridiagonalMatrix a b c (m + 1)).charpoly := by ring
      _ = u * (tridiagonalMatrix a b c m).charpoly +
            v * (tridiagonalMatrix a b c (m + 1)).charpoly := by rw [hmul]; ring
      _ = 1 := huv

end SubmatrixAndCharpoly

section SymmetrizationAndInterlacing

/-- Recursive positive diagonal scaling sequence symmetrizing `tridiagonalMatrix a b c n` whenever
active off-diagonal products `a k * c k` are positive. -/
@[expose] noncomputable def tridiagonalSymmScale (a c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => tridiagonalSymmScale a c k * if 0 < a k * c k then Real.sqrt (c k / a k) else 1

/-- Base case `tridiagonalSymmScale a c 0 = 1`. -/
@[simp, grind =] theorem tridiagonalSymmScale_zero (a c : ℕ → ℝ) :
    tridiagonalSymmScale a c 0 = 1 := rfl

/-- Step equation for `Matrix.tridiagonalSymmScale`. -/
theorem tridiagonalSymmScale_succ (a c : ℕ → ℝ) (k : ℕ) :
    tridiagonalSymmScale a c (k + 1) =
      tridiagonalSymmScale a c k * if 0 < a k * c k then Real.sqrt (c k / a k) else 1 := rfl

private lemma div_pos_of_mul_pos {x y : ℝ} (h : 0 < x * y) : 0 < y / x :=
  (mul_pos_iff.mp h).elim (fun ⟨hx, hy⟩ ↦ div_pos hy hx) fun ⟨hx, hy⟩ ↦ div_pos_of_neg_of_neg hy hx

/-- Every entry of `Matrix.tridiagonalSymmScale a c` is strictly positive. -/
theorem tridiagonalSymmScale_pos (a c : ℕ → ℝ) (k : ℕ) : 0 < tridiagonalSymmScale a c k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [tridiagonalSymmScale_succ]; refine mul_pos ih ?_
    split_ifs with h <;> [exact Real.sqrt_pos.mpr (div_pos_of_mul_pos h); exact zero_lt_one]

/-- Invertible positive diagonal `n × n` matrix `diag(d_0, …, d_{n-1})` built from
`Matrix.tridiagonalSymmScale a c`. -/
@[expose] noncomputable def tridiagonalSymmDiag (a c : ℕ → ℝ) (n : ℕ) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := diagonal fun i : Fin n ↦ tridiagonalSymmScale a c i
  inv := diagonal fun i : Fin n ↦ (tridiagonalSymmScale a c i)⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := ℝ) with i
    exact mul_inv_cancel₀ (tridiagonalSymmScale_pos a c i).ne'
  inv_val := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := ℝ) with i
    exact inv_mul_cancel₀ (tridiagonalSymmScale_pos a c i).ne'

/-- Matrix value of `Matrix.tridiagonalSymmDiag a c n`. -/
theorem tridiagonalSymmDiag_val_def (a c : ℕ → ℝ) (n : ℕ) :
    (tridiagonalSymmDiag a c n : Matrix (Fin n) (Fin n) ℝ) =
      diagonal fun i : Fin n ↦ tridiagonalSymmScale a c i := rfl

/-- Inverse matrix value of `Matrix.tridiagonalSymmDiag a c n`. -/
theorem tridiagonalSymmDiag_inv_def (a c : ℕ → ℝ) (n : ℕ) :
    ((tridiagonalSymmDiag a c n)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ).val =
      diagonal fun i : Fin n ↦ (tridiagonalSymmScale a c i)⁻¹ := rfl

/-- Entrywise formula for `Matrix.tridiagonalSymmDiag a c n`. -/
@[simp, grind =] theorem tridiagonalSymmDiag_val_apply (a c : ℕ → ℝ) {n : ℕ} (i j : Fin n) :
    (tridiagonalSymmDiag a c n : Matrix (Fin n) (Fin n) ℝ) i j =
      if i = j then tridiagonalSymmScale a c i else 0 := diagonal_apply _ i j

/-- Entrywise formula for the inverse of `Matrix.tridiagonalSymmDiag a c n`. -/
@[simp, grind =] theorem tridiagonalSymmDiag_inv_apply (a c : ℕ → ℝ) {n : ℕ} (i j : Fin n) :
    ((tridiagonalSymmDiag a c n)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ).val i j =
      if i = j then (tridiagonalSymmScale a c i)⁻¹ else 0 := diagonal_apply _ i j

/-- Symmetrized off-diagonal entry `sign(a k) * √(a k * c k)` obtained after positive diagonal
conjugation of `tridiagonalMatrix a b c n`. -/
@[expose] noncomputable def tridiagonalSymmOffDiag (a c : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sign (a k) * Real.sqrt (a k * c k)

/-- Definitional unfolding of `Matrix.tridiagonalSymmOffDiag`. -/
theorem tridiagonalSymmOffDiag_def (a c : ℕ → ℝ) (k : ℕ) :
    tridiagonalSymmOffDiag a c k = Real.sign (a k) * Real.sqrt (a k * c k) := rfl

private lemma sqrt_div_mul_eq_tridiagonalSymmOffDiag {a c : ℕ → ℝ} {k : ℕ}
    (h : 0 < a k * c k) :
    Real.sqrt (c k / a k) * a k = tridiagonalSymmOffDiag a c k ∧
      c k / Real.sqrt (c k / a k) = tridiagonalSymmOffDiag a c k := by
  have hdiv : 0 < c k / a k := div_pos_of_mul_pos h
  have hak_ne : a k ≠ 0 := left_ne_zero_of_mul h.ne'
  have hr_ne : Real.sqrt (c k / a k) ≠ 0 := (Real.sqrt_pos.mpr hdiv).ne'
  have hfirst : Real.sqrt (c k / a k) * a k = tridiagonalSymmOffDiag a c k := by
    rw [tridiagonalSymmOffDiag_def]
    rcases mul_pos_iff.mp h with ⟨hak, _⟩ | ⟨hak, _⟩
    · rw [Real.sign_of_pos hak, one_mul]
      calc Real.sqrt (c k / a k) * a k
          = Real.sqrt (c k / a k) * Real.sqrt (a k ^ 2) := by rw [Real.sqrt_sq hak.le]
        _ = Real.sqrt (c k / a k * a k ^ 2) := (Real.sqrt_mul hdiv.le _).symm
        _ = Real.sqrt (a k * c k) := by congr 1; field_simp
    · have hnak : 0 < -a k := neg_pos.mpr hak
      rw [Real.sign_of_neg hak, neg_one_mul]
      calc Real.sqrt (c k / a k) * a k
          = -(Real.sqrt (c k / a k) * (-a k)) := by ring
        _ = -(Real.sqrt (c k / a k) * Real.sqrt ((-a k) ^ 2)) := by rw [Real.sqrt_sq hnak.le]
        _ = -Real.sqrt (c k / a k * (-a k) ^ 2) := by rw [Real.sqrt_mul hdiv.le]
        _ = -Real.sqrt (a k * c k) := by congr 2; field_simp
  refine ⟨hfirst, ?_⟩; rw [← hfirst, div_eq_iff hr_ne]
  exact (calc Real.sqrt (c k / a k) * a k * Real.sqrt (c k / a k)
      = Real.sqrt (c k / a k) ^ 2 * a k := by ring
    _ = c k / a k * a k := by rw [Real.sq_sqrt hdiv.le]
    _ = c k := div_mul_cancel₀ (c k) hak_ne).symm

/-- **Positive diagonal symmetrization of `tridiagonalMatrix`.** When `0 < a i * c i` for all
`i + 1 < n`, conjugating `tridiagonalMatrix a b c n` by `tridiagonalSymmDiag a c n` produces the
real symmetric tridiagonal matrix with off-diagonal sequence `tridiagonalSymmOffDiag a c`. -/
theorem tridiagonalSymmDiag_conj_tridiagonalMatrix {a b c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalSymmDiag a c n).val * tridiagonalMatrix a b c n *
        ((tridiagonalSymmDiag a c n)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ).val =
      tridiagonalMatrix (tridiagonalSymmOffDiag a c) b (tridiagonalSymmOffDiag a c) n := by
  rw [tridiagonalSymmDiag_val_def, tridiagonalSymmDiag_inv_def]; ext i j
  rw [mul_diagonal, diagonal_mul, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  by_cases hij : (i : ℕ) = j
  · have hfeq : i = j := Fin.ext hij; subst hfeq
    have hd_ne := (tridiagonalSymmScale_pos a c i).ne'
    simp only [↓reduceIte]; field_simp
  · simp only [hij, ↓reduceIte]
    by_cases hsup : (i : ℕ) + 1 = j
    · simp only [hsup, ↓reduceIte]
      have hpos_i : 0 < a i * c i := hpos i (by have := j.isLt; omega)
      have hd_ne := (tridiagonalSymmScale_pos a c i).ne'
      have hr_ne := (Real.sqrt_pos.mpr (div_pos_of_mul_pos hpos_i)).ne'
      rw [← hsup, tridiagonalSymmScale_succ, ite_eq_left hpos_i,
        ← (sqrt_div_mul_eq_tridiagonalSymmOffDiag hpos_i).2]; field_simp
    · simp only [hsup, ↓reduceIte]
      by_cases hsub : (i : ℕ) = (j : ℕ) + 1
      · simp only [hsub, ↓reduceIte]
        have hpos_j : 0 < a j * c j := hpos j (by have := i.isLt; omega)
        have hd_ne := (tridiagonalSymmScale_pos a c j).ne'
        rw [tridiagonalSymmScale_succ, ite_eq_left hpos_j,
          ← (sqrt_div_mul_eq_tridiagonalSymmOffDiag hpos_j).1]; field_simp
      · simp [hsub]

/-- Every real symmetric tridiagonal matrix `tridiagonalMatrix s b s n` is Hermitian. -/
theorem isHermitian_tridiagonalMatrix_same (s b : ℕ → ℝ) (n : ℕ) :
    (tridiagonalMatrix s b s n).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_tridiagonalMatrix_same s b n)

private lemma charpoly_units_val_conj {R : Type*} [CommRing R] {m : ℕ}
    (U : (Matrix (Fin m) (Fin m) R)ˣ) (A : Matrix (Fin m) (Fin m) R) :
    (U.val * A * (U⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).val).charpoly = A.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

/-- Under `0 < a i * c i` for all `i + 1 < n`, `(tridiagonalMatrix a b c n).charpoly` equals the
characteristic polynomial of the symmetrized tridiagonal matrix. -/
theorem charpoly_tridiagonalMatrix_eq_symm {a b c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix a b c n).charpoly =
      (tridiagonalMatrix (tridiagonalSymmOffDiag a c) b (tridiagonalSymmOffDiag a c) n).charpoly :=
  by rw [← tridiagonalSymmDiag_conj_tridiagonalMatrix hpos, charpoly_units_val_conj]

/-- Under `0 < a i * c i` for all `i + 1 < n`, `(tridiagonalMatrix a b c n).charpoly` splits
completely over `ℝ`. -/
theorem splits_charpoly_tridiagonalMatrix {a b c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix a b c n).charpoly.Splits := by
  rw [charpoly_tridiagonalMatrix_eq_symm hpos]
  exact (isHermitian_tridiagonalMatrix_same _ b n).splits_charpoly

private lemma sortedRootsDesc_charpoly_eq_ofFn_eigenvalues₀ {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A.charpoly.sortedRootsDesc = List.ofFn hA.eigenvalues₀ := by
  simpa [Polynomial.sortedRootsDesc_def] using hA.sort_roots_charpoly_eq_eigenvalues₀

private lemma hasInterlacingRoots_charpoly_submatrix_of_isHermitian {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian)
    (f : Fin n ↪ Fin (n + 1)) :
    (A.submatrix f f).charpoly.HasInterlacingRoots A.charpoly := by
  rw [Polynomial.hasInterlacingRoots_iff,
    sortedRootsDesc_charpoly_eq_ofFn_eigenvalues₀ (hA.submatrix f),
    sortedRootsDesc_charpoly_eq_ofFn_eigenvalues₀ hA]
  simp only [List.length_ofFn, Fintype.card_fin, or_true, true_and, List.getElem_ofFn]
  refine ⟨fun i hi _ ↦ (hA.eigenvalues₀_submatrix_le f ⟨i, by simpa using hi⟩).trans_eq
      (congrArg hA.eigenvalues₀ (by ext; simp)),
    fun i hi _ ↦ (congrArg hA.eigenvalues₀ (by ext; simp [Fin.addNat])).symm.le.trans
      (hA.eigenvalues₀_le_eigenvalues₀_submatrix f ⟨i, by simpa using hi⟩)⟩

/-- **Strict interlacing for the leading `n × n` principal submatrix of `tridiagonalMatrix`.**
Whenever `0 < a i * c i` for all `i < n`, `(tridiagonalMatrix a b c n).charpoly` has strictly
interlacing roots with `(tridiagonalMatrix a b c (n + 1)).charpoly`. -/
theorem hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading {a b c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i < n, 0 < a i * c i) :
    (tridiagonalMatrix a b c n).charpoly.HasStrictlyInterlacingRoots
      (tridiagonalMatrix a b c (n + 1)).charpoly := by
  have hpos_n : ∀ i, i + 1 < n → 0 < a i * c i := fun i hi ↦ hpos i (by omega)
  have hpos_succ : ∀ i, i + 1 < n + 1 → 0 < a i * c i := fun i hi ↦ hpos i (by omega)
  refine Polynomial.hasStrictlyInterlacingRoots_of_hasInterlacingRoots_of_isCoprime
    (splits_charpoly_tridiagonalMatrix hpos_n) (splits_charpoly_tridiagonalMatrix hpos_succ)
    (by simp [charpoly_natDegree_eq_dim])
    (isCoprime_charpoly_tridiagonalMatrix fun i hi ↦ (hpos i hi).ne') ?_
  rw [charpoly_tridiagonalMatrix_eq_symm hpos_n, charpoly_tridiagonalMatrix_eq_symm hpos_succ,
    ← submatrix_castLE_tridiagonalMatrix _ b _ (Nat.le_succ n)]
  exact hasInterlacingRoots_charpoly_submatrix_of_isHermitian
    (isHermitian_tridiagonalMatrix_same _ b (n + 1))
    ⟨Fin.castLE (Nat.le_succ n), Fin.castLE_injective (Nat.le_succ n)⟩

/-- **Strict interlacing for the trailing `n × n` principal submatrix of `tridiagonalMatrix`.**
Whenever `0 < a i * c i` for all `i < n`, deleting row and column `0` (`submatrix Fin.succ
Fin.succ`) yields a characteristic polynomial whose roots strictly interlace those of
`(tridiagonalMatrix a b c (n + 1)).charpoly`. -/
theorem hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_trailing {a b c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i < n, 0 < a i * c i) :
    ((tridiagonalMatrix a b c (n + 1)).submatrix Fin.succ Fin.succ).charpoly
      |>.HasStrictlyInterlacingRoots (tridiagonalMatrix a b c (n + 1)).charpoly := by
  -- Step 1: Reverse rows and columns via `Fin.revPerm` so the trailing block becomes leading.
  let a' : ℕ → ℝ := fun k ↦ c (n - 1 - k)
  let b' : ℕ → ℝ := fun k ↦ b (n - k)
  let c' : ℕ → ℝ := fun k ↦ a (n - 1 - k)
  have hrev_full : (tridiagonalMatrix a b c (n + 1)).submatrix Fin.revPerm Fin.revPerm =
      tridiagonalMatrix a' b' c' (n + 1) := by
    simpa [a', b', c'] using submatrix_revPerm_tridiagonalMatrix a b c (n + 1)
  have hrev_trail : ((tridiagonalMatrix a b c (n + 1)).submatrix Fin.succ Fin.succ).submatrix
      Fin.revPerm Fin.revPerm = tridiagonalMatrix a' b' c' n := by
    have hcomp : ((tridiagonalMatrix a b c (n + 1)).submatrix Fin.succ Fin.succ).submatrix
        Fin.revPerm Fin.revPerm =
        ((tridiagonalMatrix a b c (n + 1)).submatrix Fin.revPerm Fin.revPerm).submatrix
          (Fin.castLE (Nat.le_succ n)) (Fin.castLE (Nat.le_succ n)) := by
      ext i j; have hi := i.isLt; have hj := j.isLt
      simp only [submatrix_apply, Fin.revPerm_apply]
      congr 1 <;> (ext; simp only [Fin.val_succ, Fin.val_rev, Fin.val_castLE]; omega)
    rw [hcomp, hrev_full, submatrix_castLE_tridiagonalMatrix]
  -- Step 2: Transfer characteristic polynomials and apply the leading-submatrix theorem.
  have hcp_full : (tridiagonalMatrix a b c (n + 1)).charpoly =
      (tridiagonalMatrix a' b' c' (n + 1)).charpoly := by
    rw [← hrev_full]; exact (charpoly_reindex Fin.revPerm.symm _).symm
  have hcp_trail : ((tridiagonalMatrix a b c (n + 1)).submatrix Fin.succ Fin.succ).charpoly =
      (tridiagonalMatrix a' b' c' n).charpoly := by
    rw [← hrev_trail]; exact (charpoly_reindex Fin.revPerm.symm _).symm
  rw [hcp_trail, hcp_full]
  refine hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading fun k hk ↦ ?_
  dsimp [a', c']; rw [mul_comm]; exact hpos (n - 1 - k) (by omega)

/-- Under `0 < a i * c i` for all `i + 1 < n`, `(tridiagonalMatrix a b c n).charpoly` has simple
real roots (`roots.Nodup`). -/
theorem nodup_roots_charpoly_tridiagonalMatrix {a b c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix a b c n).charpoly.roots.Nodup := by
  cases n with
  | zero => simp
  | succ m => exact (hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading
      (a := a) (b := b) (c := c) (n := m) fun i hi ↦ hpos i (by omega)).nodup_roots_right

/-- Under `0 < a i * c i` for all `i + 1 < n`, `(tridiagonalMatrix a b c n).charpoly` is separable
in `ℝ[X]`. -/
theorem separable_charpoly_tridiagonalMatrix {a b c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix a b c n).charpoly.Separable := by
  cases n with
  | zero => rw [charpoly_tridiag_zero_aux]; exact Polynomial.separable_one
  | succ m => exact (hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading
      (a := a) (b := b) (c := c) (n := m) fun i hi ↦ hpos i (by omega)).separable_right

end SymmetrizationAndInterlacing

section ZeroDiagSymmetry

private lemma neg_one_pow_mul_self_ring {R : Type*} [CommRing R] (m : ℕ) :
    (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Invertible diagonal `n × n` matrix `diag(1, -1, 1, …, (-1)^(n - 1))` over a commutative ring
`R`. -/
@[expose] def alternatingSignDiag (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)
  inv := diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)
  val_inv := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := R) with i
    exact neg_one_pow_mul_self_ring (i : ℕ)
  inv_val := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := R) with i
    exact neg_one_pow_mul_self_ring (i : ℕ)

/-- Matrix value of `Matrix.alternatingSignDiag R n`. -/
theorem alternatingSignDiag_val_def (R : Type*) [CommRing R] (n : ℕ) :
    (alternatingSignDiag R n : Matrix (Fin n) (Fin n) R) =
      diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ) := rfl

/-- Inverse matrix value of `Matrix.alternatingSignDiag R n`. -/
theorem alternatingSignDiag_inv_def (R : Type*) [CommRing R] (n : ℕ) :
    ((alternatingSignDiag R n)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val =
      diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ) := rfl

/-- Entrywise formula for `Matrix.alternatingSignDiag R n`. -/
@[simp, grind =] theorem alternatingSignDiag_val_apply (R : Type*) [CommRing R] {n : ℕ}
    (i j : Fin n) : (alternatingSignDiag R n : Matrix (Fin n) (Fin n) R) i j =
      if i = j then (-1 : R) ^ (i : ℕ) else 0 := diagonal_apply _ i j

/-- Entrywise formula for the inverse of `Matrix.alternatingSignDiag R n`. -/
@[simp, grind =] theorem alternatingSignDiag_inv_apply (R : Type*) [CommRing R] {n : ℕ}
    (i j : Fin n) : ((alternatingSignDiag R n)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val i j =
      if i = j then (-1 : R) ^ (i : ℕ) else 0 := diagonal_apply _ i j

/-- Conjugating a zero-diagonal tridiagonal matrix `tridiagonalMatrix a 0 c n` by
`alternatingSignDiag R n` negates the matrix. -/
theorem alternatingSignDiag_conj_tridiagonalMatrix_zero_diag {R : Type*} [CommRing R]
    (a c : ℕ → R) (n : ℕ) :
    (alternatingSignDiag R n).val * tridiagonalMatrix a (fun _ ↦ 0) c n *
        ((alternatingSignDiag R n)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val =
      -tridiagonalMatrix a (fun _ ↦ 0) c n := by
  rw [alternatingSignDiag_val_def, alternatingSignDiag_inv_def]; ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.neg_apply, tridiagonalMatrix_apply]
  split_ifs with _h1 h2 h3
  · simp
  · rw [← h2, pow_succ, show (-1 : R) ^ (i : ℕ) * c i * ((-1 : R) ^ (i : ℕ) * -1) =
        -((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ)) * c i by ring,
      neg_one_pow_mul_self_ring]; ring
  · rw [h3, pow_succ, show ((-1 : R) ^ (j : ℕ) * -1) * a j * (-1 : R) ^ (j : ℕ) =
        -((-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ)) * a j by ring,
      neg_one_pow_mul_self_ring]; ring
  · simp

/-- Negating a zero-diagonal tridiagonal matrix over a commutative ring preserves its characteristic
polynomial. -/
theorem charpoly_neg_tridiagonalMatrix_zero_diag {R : Type*} [CommRing R] (a c : ℕ → R) (n : ℕ) :
    (-tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly =
      (tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly := by
  rw [← alternatingSignDiag_conj_tridiagonalMatrix_zero_diag, charpoly_units_val_conj]

/-- **Zero-diagonal tridiagonal parity.** Over any commutative ring `R`,
`(tridiagonalMatrix a 0 c n).charpoly.comp (-X) = (-1)^n * (tridiagonalMatrix a 0 c n).charpoly`. -/
theorem charpoly_tridiagonalMatrix_zero_diag_comp_neg_X {R : Type*} [CommRing R]
    (a c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly.comp (-Polynomial.X) =
      (-1) ^ n * (tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly := by
  let compNeg : R[X] →+* R[X] := Polynomial.aeval (-Polynomial.X : R[X]) |>.toRingHom
  have hcomp_eq : ∀ p : R[X], p.comp (-Polynomial.X) = compNeg p := fun p ↦ by
    simp [compNeg, Polynomial.aeval_def, Polynomial.comp]
  rw [hcomp_eq, Matrix.charpoly, RingHom.map_det]
  have hmat : compNeg.mapMatrix (tridiagonalMatrix a (fun _ ↦ 0) c n).charmatrix =
      (-1 : R[X]) • (-tridiagonalMatrix a (fun _ ↦ 0) c n).charmatrix := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [compNeg, charmatrix_apply_eq, Matrix.smul_apply]
    · simp [compNeg, charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply]
  rw [hmat, det_smul, Fintype.card_fin]
  change (-1 : R[X]) ^ n * (-tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly = _
  rw [charpoly_neg_tridiagonalMatrix_zero_diag]; rfl

/-- Over `ℝ`, the real roots of `(tridiagonalMatrix a 0 c n).charpoly` are symmetric under negation
`r ↦ -r`. -/
theorem neg_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff (a c : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    -r ∈ (tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly.roots ↔
      r ∈ (tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly.roots := by
  set p := (tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly
  have hp0 : p ≠ 0 := (charpoly_monic _).ne_zero
  rw [Polynomial.mem_roots hp0, Polynomial.mem_roots hp0, Polynomial.IsRoot.def,
    Polynomial.IsRoot.def]
  have hev : p.eval (-r) = (-1 : ℝ) ^ n * p.eval r := by
    simpa [p, Polynomial.eval_comp] using
      congrArg (Polynomial.eval r) (charpoly_tridiagonalMatrix_zero_diag_comp_neg_X a c n)
  rw [hev, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (pow_ne_zero n (by norm_num)), fun h ↦ Or.inr h⟩

/-- Under `0 < a i * c i` for all `i + 1 < n`, `0` is a root of
`(tridiagonalMatrix a 0 c n).charpoly` if and only if `n` is odd. -/
theorem zero_mem_roots_charpoly_tridiagonalMatrix_zero_diag_iff_odd {a c : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ i, i + 1 < n → 0 < a i * c i) :
    0 ∈ (tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly.roots ↔ Odd n := by
  rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot.def]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [charpoly_tridiag_one_aux]
  | more k ih0 _ =>
    have hrec := congrArg (Polynomial.eval 0)
      (charpoly_tridiag_add_two_aux a (fun _ ↦ (0 : ℝ)) c k)
    simp only [map_zero, sub_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, zero_mul, zero_sub] at hrec
    have hodd : Odd (k + 2) ↔ Odd k :=
      ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
    rw [hrec, neg_eq_zero, mul_eq_zero, ih0 fun i hi ↦ hpos i (by omega), hodd]
    exact ⟨fun h ↦ h.resolve_left (hpos k (by omega)).ne', fun h ↦ Or.inr h⟩

end ZeroDiagSymmetry

section Witnesses

/-- **Positive asymmetric witness (`n = 3`).** For `a = 1`, `b = 0`, `c = 2`, the `3 × 3` matrix
`tridiagonalMatrix 1 0 2 3` is not symmetric, has characteristic polynomial `X ^ 3 - 4 * X` with
simple roots, and is strictly interlaced by its leading `2 × 2` principal submatrix. -/
theorem hasStrictlyInterlacingRoots_tridiagonalMatrix_asym_three :
    let T₂ := tridiagonalMatrix (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 2) 2
    let T₃ := tridiagonalMatrix (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 2) 3
    ¬ T₃.IsSymm ∧ T₃.charpoly = Polynomial.X ^ 3 - Polynomial.C 4 * Polynomial.X ∧
      T₂.charpoly.HasStrictlyInterlacingRoots T₃.charpoly := by
  refine ⟨fun hsymm ↦ ?_, ?_,
    hasStrictlyInterlacingRoots_charpoly_tridiagonalMatrix_leading fun _ _ ↦ by norm_num⟩
  · have h01 := congrFun (congrFun hsymm 0) 1
    simp [transpose_apply, tridiagonalMatrix_apply] at h01
  · rw [charpoly_tridiag_add_two_aux (n := 1), charpoly_tridiag_add_two_aux (n := 0),
      charpoly_tridiag_one_aux, charpoly_tridiag_zero_aux]
    simp only [one_mul, mul_one, map_zero, map_ofNat, sub_zero]; ring

/-- **Sharpness witness at `a 0 * c 0 = 0` (`n = 2`).** For `a = 0`, `b = 0`, `c = 1`,
`tridiagonalMatrix 0 0 1 2` has characteristic polynomial `X ^ 2` with a repeated root at `0`, so
its roots are neither simple (`Nodup`) nor strictly interlaced by the leading `1 × 1` submatrix. -/
theorem not_nodup_roots_charpoly_tridiagonalMatrix_zero_offDiag :
    let T₁ := tridiagonalMatrix (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) 1
    let T₂ := tridiagonalMatrix (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) 2
    T₂.charpoly = Polynomial.X ^ 2 ∧ ¬ T₂.charpoly.roots.Nodup ∧
      ¬ T₂.charpoly.Separable ∧ ¬ T₁.charpoly.HasStrictlyInterlacingRoots T₂.charpoly := by
  have hcp : (tridiagonalMatrix (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) 2).charpoly =
      Polynomial.X ^ 2 := by
    rw [charpoly_tridiag_add_two_aux (n := 0), charpoly_tridiag_one_aux,
      charpoly_tridiag_zero_aux]; simp [sq]
  have hnd : ¬ (Polynomial.X ^ 2 : ℝ[X]).roots.Nodup := by
    rw [Polynomial.roots_pow, Polynomial.roots_X, Multiset.nodup_iff_count_le_one]
    intro h; have h0 := h 0; simp at h0
  exact ⟨hcp, hcp ▸ hnd, fun hsep ↦ hnd (hcp ▸ Polynomial.nodup_roots hsep),
    fun hint ↦ hnd (hcp ▸ hint.nodup_roots_right)⟩

/-- **Sharpness witness at `a 0 * c 0 < 0` (`n = 2`).** For `a = -1`, `b = 0`, `c = 1`,
`tridiagonalMatrix (-1) 0 1 2` has characteristic polynomial `X ^ 2 + 1`, which does not split
over `ℝ` and has no real roots. -/
theorem not_splits_charpoly_tridiagonalMatrix_neg_offDiag :
    let T₂ := tridiagonalMatrix (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) 2
    T₂.charpoly = Polynomial.X ^ 2 + 1 ∧ ¬ T₂.charpoly.Splits ∧ T₂.charpoly.roots = 0 := by
  have hcp : (tridiagonalMatrix (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) 2).charpoly =
      Polynomial.X ^ 2 + 1 := by
    rw [charpoly_tridiag_add_two_aux (n := 0), charpoly_tridiag_one_aux,
      charpoly_tridiag_zero_aux]; simp [sq, sub_neg_eq_add]
  refine ⟨hcp, fun hsp ↦ Polynomial.not_isPosLeadRealRooted_X_sq_add_one ⟨hcp ▸ hsp, ?_⟩, ?_⟩
  · have hmon : (Polynomial.X ^ 2 + 1 : ℝ[X]).Monic := hcp ▸ charpoly_monic _
    rw [hmon.leadingCoeff]; exact zero_lt_one
  · rw [hcp]; refine Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ ?_
    have hev := (Polynomial.mem_roots (hcp ▸ (charpoly_monic _).ne_zero)).mp hr
    simp at hev; nlinarith [sq_nonneg r]

end Witnesses

end Matrix
