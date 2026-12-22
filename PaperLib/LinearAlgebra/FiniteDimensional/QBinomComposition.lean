/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount

import Mathlib.Algebra.Field.ZMod

/-!
# Weighted Composition Expansion of Gaussian Binomial Coefficients

This module develops the bounded weak-composition expansion of Gaussian $q$-binomial coefficients
`qBinom` over arbitrary semirings and its application to finite-field matrix rank enumeration,
proved entirely under standard Lean axioms:

- Bounded weak compositions `qBinomWComp r k` of weight at most $k$ into $r$ parts (`Fin r → ℕ`
  with $\sum_{i=0}^{r-1} j_i \le k$), membership and coordinate bounds, boundary singleton
  evaluations, and the weighted exponent function `qBinomWCompWeight`.
- The weighted composition expansion `qBinom_add_eq_sum_wComp` proving
  $\binom{r + k}{r}_q = \sum_{j \in \mathcal{C}(r, k)} q^{\sum_{i=0}^{r-1} (i + 1) j_i}$ over any
  semiring $R$, its guarded and unconditional piecewise forms for $\binom{m}{r}_q$, and the $q = 1$
  cardinality specialization counting bounded weak compositions by $\binom{r + k}{r}$.
- The division-free weighted composition formula for Landsberg's matrix rank count
  `Matrix.rankCount` and its finite-field and prime-field specializations.
- Concrete evaluation witnesses over $\mathbb{F}_2$ and a boundary sharpness witness at
  $m = 1 < 2 = r$ showing why $r \le m$ is needed in the truncated-subtraction formula.

## Main definitions

- `qBinomWComp`: the finite set of bounded weak compositions $j : \mathrm{Fin}\, r \to \mathbb{N}$
  satisfying $\sum_{i=0}^{r-1} j_i \le k$.
- `qBinomWCompWeight`: the weighted exponent $\sum_{i=0}^{r-1} (i + 1) j_i$ attached to a tuple
  $j : \mathrm{Fin}\, r \to \mathbb{N}$.

## Main results

- `qBinom_add_eq_sum_wComp`, `qBinom_eq_sum_wComp_of_le`, `qBinom_eq_ite_sum_wComp`: weighted
  composition expansion of `qBinom` over any semiring $R$.
- `card_qBinomWComp`, `Nat.choose_eq_card_qBinomWComp`, `Nat.choose_eq_card_qBinomWComp_sub`:
  binomial cardinality of `qBinomWComp`.
- `Matrix.rankCount_eq_prod_mul_sum_wComp`, `Matrix.rankCount_eq_ite_prod_mul_sum_wComp`,
  `Matrix.natCard_rank_eq_prod_mul_sum_wComp`, `Matrix.natCard_fin_rank_eq_prod_mul_sum_wComp`,
  `Matrix.natCard_fin_rank_zmod_eq_prod_mul_sum_wComp`: weighted composition formulas for
  `Matrix.rankCount` and finite-field matrix rank counts.

## References

* G. Landsberg, *Ueber eine Anzahlbestimmung und eine damit zusammenhängende Reihe* (1893), Journal
  für die reine und angewandte Mathematik 111, 87–88, doi:10.1515/crll.1893.111.87.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Ch. 1, Sections 1.2 and 1.7 (Proposition 1.7.3), ISBN 978-1-107-60262-5.
* Sumana Hatui, *On Projective representations of direct product of groups*, arXiv:2311.11049
  (2023) (source licensed under CC BY 4.0).

## Tags

gaussian binomial, q-binomial, weak composition, matrix rank, finite field
-/

public section

section BoundedWeakCompositions

/-- The finite set of bounded weak compositions of weight at most $k$ into $r$ nonnegative
integer parts, represented as functions $j : \mathrm{Fin}\, r \to \mathbb{N}$ satisfying
$\sum_{i=0}^{r-1} j_i \le k$. -/
@[expose]
def qBinomWComp (r k : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.range (k + 1)).filter fun j ↦ ∑ i, j i ≤ k

/-- Definitional unfolding of `qBinomWComp`. -/
theorem qBinomWComp_def (r k : ℕ) :
    qBinomWComp r k =
      (Fintype.piFinset fun _ ↦ Finset.range (k + 1)).filter fun j ↦ ∑ i, j i ≤ k := rfl

/-- Membership in `qBinomWComp r k` holds if and only if the coordinate sum of $j$ is at most
$k$. -/
@[simp, grind =]
theorem mem_qBinomWComp {r k : ℕ} {j : Fin r → ℕ} :
    j ∈ qBinomWComp r k ↔ ∑ i, j i ≤ k := by
  simp only [qBinomWComp_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

/-- Every coordinate of a bounded weak composition $j \in \mathrm{qBinomWComp}(r, k)$ is at most
$k$. -/
theorem le_of_mem_qBinomWComp {r k : ℕ} {j : Fin r → ℕ} (hj : j ∈ qBinomWComp r k) (i : Fin r) :
    j i ≤ k :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
    (mem_qBinomWComp.mp hj)

/-- When $r = 0$, the unique bounded weak composition is the empty tuple `Fin.elim0`. -/
@[simp, grind =]
theorem qBinomWComp_zero_left (k : ℕ) : qBinomWComp 0 k = {Fin.elim0} := by
  ext j
  simp only [mem_qBinomWComp, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
    Finset.mem_singleton, true_iff]
  exact Subsingleton.elim j Fin.elim0

/-- When $k = 0$, the unique bounded weak composition in $r$ parts is the zero tuple `0`. -/
@[simp, grind =]
theorem qBinomWComp_zero_right (r : ℕ) : qBinomWComp r 0 = {0} := by
  ext j
  simp only [mem_qBinomWComp, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
    forall_const, Finset.mem_singleton, funext_iff, Pi.zero_apply]

/-- The weighted exponent $\sum_{i=0}^{r-1} (i + 1) j_i$ associated with a tuple
$j : \mathrm{Fin}\, r \to \mathbb{N}$ in the weighted composition expansion of $\binom{r+k}{r}_q$.
-/
@[expose]
def qBinomWCompWeight {r : ℕ} (j : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, (i.val + 1) * j i

/-- Definitional unfolding of `qBinomWCompWeight`. -/
theorem qBinomWCompWeight_def {r : ℕ} (j : Fin r → ℕ) :
    qBinomWCompWeight j = ∑ i : Fin r, (i.val + 1) * j i := rfl

/-- The zero tuple has `qBinomWCompWeight` equal to $0$. -/
@[simp, grind =]
theorem qBinomWCompWeight_zero (r : ℕ) : qBinomWCompWeight (0 : Fin r → ℕ) = 0 := by
  simp [qBinomWCompWeight_def]

/-- Any $0$-tuple has `qBinomWCompWeight` equal to $0$. -/
@[simp, grind =]
theorem qBinomWCompWeight_zero_dim (j : Fin 0 → ℕ) : qBinomWCompWeight j = 0 := by
  simp [qBinomWCompWeight_def]

/-- Appending an extra coordinate $a$ at index $r$ increases `qBinomWCompWeight` by $(r + 1) a$. -/
@[simp, grind =]
theorem qBinomWCompWeight_snoc {r : ℕ} (j : Fin r → ℕ) (a : ℕ) :
    qBinomWCompWeight (Fin.snoc j a) = qBinomWCompWeight j + (r + 1) * a := by
  rw [qBinomWCompWeight_def, Fin.sum_univ_castSucc, qBinomWCompWeight_def]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]

/-- Evaluating `qBinomWCompWeight` on a single-coordinate tuple `Pi.single i c` yields
$(i + 1) c$. -/
@[simp, grind =]
theorem qBinomWCompWeight_single {r : ℕ} (i : Fin r) (c : ℕ) :
    qBinomWCompWeight (Pi.single i c) = (i.val + 1) * c := by
  rw [qBinomWCompWeight_def]
  refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans
    (by simp)
  simp [Pi.single_eq_of_ne hki]

end BoundedWeakCompositions

section WeightedCompositionExpansion

private lemma snoc_init_eq {r : ℕ} (j : Fin (r + 1) → ℕ) (a : ℕ) (ha : j (Fin.last r) = a) :
    Fin.snoc (Fin.init j) a = j := by
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [Fin.snoc_last, ha]
  · rw [Fin.snoc_castSucc, Fin.init_def]

private lemma init_snoc_eq {r : ℕ} (j : Fin r → ℕ) (a : ℕ) :
    Fin.init (Fin.snoc (α := fun _ ↦ ℕ) j a) = j := by
  ext i
  simp only [Fin.init_def, Fin.snoc_castSucc]

private lemma sum_snoc_init {r : ℕ} (j : Fin (r + 1) → ℕ) (a : ℕ) :
    (∑ i, Fin.snoc (Fin.init j) a i) = (∑ i : Fin r, j (Fin.castSucc i)) + a := by
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.init_def]

private lemma sum_wComp_filter_last_ne_zero {R : Type*} [Semiring R] (q : R) (r k : ℕ) :
    (∑ j ∈ (qBinomWComp (r + 1) (k + 1)).filter (fun j ↦ j (Fin.last r) ≠ 0),
        q ^ qBinomWCompWeight j) =
      q ^ (r + 1) * ∑ j ∈ qBinomWComp (r + 1) k, q ^ qBinomWCompWeight j := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij'
    (fun j _ ↦ Fin.snoc (Fin.init j) (j (Fin.last r) - 1))
    (fun j' _ ↦ Fin.snoc (Fin.init j') (j' (Fin.last r) + 1))
    (fun j hj ↦ ?_) (fun j' hj' ↦ ?_) (fun j hj ↦ ?_) (fun j' _ ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, mem_qBinomWComp] at hj
    rw [mem_qBinomWComp, sum_snoc_init]
    have hsum := hj.1
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : 1 ≤ j (Fin.last r) := Nat.one_le_iff_ne_zero.mpr hj.2
    omega
  · simp only [Finset.mem_filter, mem_qBinomWComp] at hj' ⊢
    refine ⟨?_, by simp⟩
    rw [sum_snoc_init]
    rw [Fin.sum_univ_castSucc] at hj'
    omega
  · simp only [Finset.mem_filter] at hj
    have hlast : j (Fin.last r) - 1 + 1 = j (Fin.last r) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj.2)
    rw [init_snoc_eq, Fin.snoc_last, hlast]
    exact snoc_init_eq j (j (Fin.last r)) rfl
  · rw [init_snoc_eq, Fin.snoc_last, Nat.add_sub_cancel]
    exact snoc_init_eq j' (j' (Fin.last r)) rfl
  · simp only [Finset.mem_filter] at hj
    have hlast : 1 ≤ j (Fin.last r) := Nat.one_le_iff_ne_zero.mpr hj.2
    have hdecomp : qBinomWCompWeight j =
        (r + 1) + qBinomWCompWeight (Fin.snoc (Fin.init j) (j (Fin.last r) - 1)) := by
      conv_lhs => rw [← snoc_init_eq j (j (Fin.last r)) rfl]
      rw [qBinomWCompWeight_snoc, qBinomWCompWeight_snoc]
      have hm : (r + 1) * j (Fin.last r) = (r + 1) * (j (Fin.last r) - 1) + (r + 1) := by
        rw [← mul_add_one, Nat.sub_add_cancel hlast]
      omega
    rw [hdecomp, pow_add]

private lemma sum_wComp_filter_last_eq_zero {R : Type*} [Semiring R] (q : R) (r k : ℕ) :
    (∑ j ∈ (qBinomWComp (r + 1) (k + 1)).filter (fun j ↦ j (Fin.last r) = 0),
        q ^ qBinomWCompWeight j) =
      ∑ j ∈ qBinomWComp r (k + 1), q ^ qBinomWCompWeight j := by
  refine Finset.sum_bij'
    (fun j _ ↦ Fin.init j)
    (fun j' _ ↦ Fin.snoc j' 0)
    (fun j hj ↦ ?_) (fun j' hj' ↦ ?_) (fun j hj ↦ ?_) (fun j' _ ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, mem_qBinomWComp] at hj ⊢
    have hsum := hj.1
    rw [Fin.sum_univ_castSucc, hj.2, add_zero] at hsum
    simpa only [Fin.init_def] using hsum
  · simp only [Finset.mem_filter, mem_qBinomWComp] at hj' ⊢
    refine ⟨?_, by simp⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
    simpa only [Fin.snoc_castSucc] using hj'
  · simp only [Finset.mem_filter] at hj
    exact snoc_init_eq j 0 hj.2
  · exact init_snoc_eq j' 0
  · simp only [Finset.mem_filter] at hj
    have hw : qBinomWCompWeight j = qBinomWCompWeight (Fin.init j) := by
      conv_lhs => rw [← snoc_init_eq j 0 hj.2]
      simp
    rw [hw]

private lemma qBinom_add_eq_sum_wCompWeight {R : Type*} [Semiring R] (q : R) (r k : ℕ) :
    qBinom q (r + k) r = ∑ j ∈ qBinomWComp r k, q ^ qBinomWCompWeight j := by
  induction r generalizing k with
  | zero =>
    simp
  | succ r ihr =>
    induction k with
    | zero =>
      simp
    | succ k ihk =>
      have hsplit :
          ∑ j ∈ qBinomWComp (r + 1) (k + 1), q ^ qBinomWCompWeight j =
            (∑ j ∈ (qBinomWComp (r + 1) (k + 1)).filter (fun j ↦ j (Fin.last r) ≠ 0),
              q ^ qBinomWCompWeight j) +
            ∑ j ∈ (qBinomWComp (r + 1) (k + 1)).filter (fun j ↦ j (Fin.last r) = 0),
              q ^ qBinomWCompWeight j := by
        simpa only [add_comm] using
          (Finset.sum_filter_add_sum_filter_not (qBinomWComp (r + 1) (k + 1))
            (fun j ↦ j (Fin.last r) = 0) (fun j ↦ q ^ qBinomWCompWeight j)).symm
      rw [show (r + 1) + (k + 1) = (r + k + 1) + 1 by omega, qBinom_succ_succ]
      rw [show r + k + 1 = (r + 1) + k by omega, ihk]
      rw [show (r + 1) + k = r + (k + 1) by omega, ihr (k + 1)]
      rw [hsplit, sum_wComp_filter_last_ne_zero, sum_wComp_filter_last_eq_zero]

/-- **Weighted Composition Expansion of Gaussian Binomial Coefficients**: over any semiring $R$,
for all $q \in R$ and $r, k \in \mathbb{N}$,
$\binom{r + k}{r}_q = \sum_{j \in \mathrm{qBinomWComp}(r, k)} q^{\sum_{i=0}^{r-1} (i + 1) j_i}$. -/
theorem qBinom_add_eq_sum_wComp {R : Type*} [Semiring R] (q : R) (r k : ℕ) :
    qBinom q (r + k) r =
      ∑ j ∈ qBinomWComp r k, q ^ (∑ i : Fin r, (i.val + 1) * j i) := by
  simpa only [qBinomWCompWeight_def] using qBinom_add_eq_sum_wCompWeight q r k

/-- Guarded weighted composition expansion for $\binom{m}{r}_q$: over any semiring $R$, whenever
$r \le m$,
$\binom{m}{r}_q = \sum_{j \in \mathrm{qBinomWComp}(r, m - r)} q^{\sum_{i=0}^{r-1} (i + 1) j_i}$.
The hypothesis $r \le m$ is essential because truncated natural-number subtraction gives $m - r = 0$
when $m < r$. -/
theorem qBinom_eq_sum_wComp_of_le {R : Type*} [Semiring R] (q : R) {m r : ℕ} (hr : r ≤ m) :
    qBinom q m r =
      ∑ j ∈ qBinomWComp r (m - r), q ^ (∑ i : Fin r, (i.val + 1) * j i) := by
  have hm : r + (m - r) = m := Nat.add_sub_of_le hr
  conv_lhs => rw [← hm]
  exact qBinom_add_eq_sum_wComp q r (m - r)

/-- Unconditional piecewise weighted composition formula for $\binom{m}{r}_q$ over any semiring
$R$: equal to the weighted composition sum over `qBinomWComp r (m - r)` when $r \le m$, and $0$ when
$m < r$. -/
theorem qBinom_eq_ite_sum_wComp {R : Type*} [Semiring R] (q : R) (m r : ℕ) :
    qBinom q m r =
      if r ≤ m then ∑ j ∈ qBinomWComp r (m - r), q ^ (∑ i : Fin r, (i.val + 1) * j i) else 0 := by
  split_ifs with hr
  · exact qBinom_eq_sum_wComp_of_le q hr
  · exact qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge hr)

/-- The number of bounded weak compositions of weight at most $k$ into $r$ parts equals
$\binom{r + k}{r}$, obtained by specializing `qBinom_add_eq_sum_wComp` at $q = 1 \in \mathbb{N}$. -/
theorem card_qBinomWComp (r k : ℕ) : (qBinomWComp r k).card = (r + k).choose r := by
  have h := qBinom_add_eq_sum_wComp (1 : ℕ) r k
  rw [qBinom_one_eq_choose, Nat.cast_id] at h
  simpa only [one_pow, Finset.sum_const, smul_eq_mul, mul_one] using h.symm

/-- Ordinary binomial coefficient $\binom{r + k}{r}$ expressed as the cardinality of
`qBinomWComp r k`. -/
theorem Nat.choose_eq_card_qBinomWComp (r k : ℕ) :
    (r + k).choose r = (qBinomWComp r k).card :=
  (card_qBinomWComp r k).symm

/-- For $r \le m$, the ordinary binomial coefficient $\binom{m}{r}$ equals the cardinality of
`qBinomWComp r (m - r)`. -/
theorem Nat.choose_eq_card_qBinomWComp_sub {m r : ℕ} (hr : r ≤ m) :
    m.choose r = (qBinomWComp r (m - r)).card := by
  simpa only [Nat.add_sub_of_le hr] using Nat.choose_eq_card_qBinomWComp r (m - r)

end WeightedCompositionExpansion

namespace Matrix

section MatrixRankComposition

/-- Guarded weighted composition formula for `Matrix.rankCount`: whenever $r \le m$,
$\mathrm{rankCount}(q, m, n, r) =
\bigl(\prod_{j=0}^{r-1} (q^n - q^j)\bigr)
\sum_{j \in \mathrm{qBinomWComp}(r, m - r)} q^{\sum_{i=0}^{r-1} (i + 1) j_i}$. -/
theorem rankCount_eq_prod_mul_sum_wComp (q m n r : ℕ) (hrm : r ≤ m) :
    rankCount q m n r =
      (∏ j ∈ Finset.range r, (q ^ n - q ^ j)) *
        ∑ j ∈ qBinomWComp r (m - r), q ^ (∑ i : Fin r, (i.val + 1) * j i) := by
  rw [rankCount_eq_qBinom_mul_prod, mul_comm, qBinom_eq_sum_wComp_of_le q hrm]

/-- Unconditional piecewise weighted composition formula for `Matrix.rankCount`: equal to the
product-sum formula when $r \le m$, and $0$ when $m < r$. -/
theorem rankCount_eq_ite_prod_mul_sum_wComp (q m n r : ℕ) :
    rankCount q m n r =
      if r ≤ m then
        (∏ j ∈ Finset.range r, (q ^ n - q ^ j)) *
          ∑ j ∈ qBinomWComp r (m - r), q ^ (∑ i : Fin r, (i.val + 1) * j i)
      else 0 := by
  split_ifs with hrm
  · exact rankCount_eq_prod_mul_sum_wComp q m n r hrm
  · exact rankCount_eq_zero_of_lt_left (Nat.lt_of_not_ge hrm)

/-- Weighted composition formula for the number of $\alpha \times \beta$ matrices of rank $r$ over
any finite field $F$ with $r \le |\alpha|$. -/
theorem natCard_rank_eq_prod_mul_sum_wComp {F α β : Type*} [Field F] [Fintype F]
    [Fintype α] [Fintype β] (r : ℕ) (hr : r ≤ Fintype.card α) :
    Nat.card { X : Matrix α β F // X.rank = r } =
      (∏ j ∈ Finset.range r, (Fintype.card F ^ Fintype.card β - Fintype.card F ^ j)) *
        ∑ j ∈ qBinomWComp r (Fintype.card α - r),
          Fintype.card F ^ (∑ i : Fin r, (i.val + 1) * j i) := by
  rw [natCard_rank_eq, rankCount_eq_prod_mul_sum_wComp _ _ _ _ hr]

/-- Specialization of `Matrix.natCard_rank_eq_prod_mul_sum_wComp` to
$\mathrm{Fin}\, m \times \mathrm{Fin}\, n$ matrices over a finite field $F$ with $r \le m$. -/
theorem natCard_fin_rank_eq_prod_mul_sum_wComp {F : Type*} [Field F] [Fintype F]
    (m n r : ℕ) (hrm : r ≤ m) :
    Nat.card { X : Matrix (Fin m) (Fin n) F // X.rank = r } =
      (∏ j ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ j)) *
        ∑ j ∈ qBinomWComp r (m - r),
          Fintype.card F ^ (∑ i : Fin r, (i.val + 1) * j i) := by
  rw [natCard_fin_rank_eq, rankCount_eq_prod_mul_sum_wComp _ _ _ _ hrm]

/-- Prime-field specialization of the weighted composition matrix-rank formula over
`ZMod p` for $r \le m$. -/
theorem natCard_fin_rank_zmod_eq_prod_mul_sum_wComp (p : ℕ) [Fact p.Prime]
    (m n r : ℕ) (hrm : r ≤ m) :
    Nat.card { X : Matrix (Fin m) (Fin n) (ZMod p) // X.rank = r } =
      (∏ j ∈ Finset.range r, (p ^ n - p ^ j)) *
        ∑ j ∈ qBinomWComp r (m - r), p ^ (∑ i : Fin r, (i.val + 1) * j i) := by
  simpa only [ZMod.card] using natCard_fin_rank_eq_prod_mul_sum_wComp (F := ZMod p) m n r hrm

end MatrixRankComposition

section Witnesses

/-- Concrete evaluation of the weighted composition formula for $2 \times 2$ matrices of rank $1$
over $\mathbb{F}_2$, yielding $9$. -/
theorem prod_mul_sum_wComp_two_two_one :
    (∏ j ∈ Finset.range 1, ((2 : ℕ) ^ 2 - 2 ^ j)) *
        ∑ j ∈ qBinomWComp 1 (2 - 1), (2 : ℕ) ^ (∑ i : Fin 1, (i.val + 1) * j i) = 9 := by
  rw [← rankCount_eq_prod_mul_sum_wComp 2 2 2 1 (by decide)]
  decide

/-- Concrete agreement witness over $\mathbb{F}_2$: the number of $2 \times 2$ rank-$1$ matrices
over `ZMod 2` equals the weighted composition formula and evaluates to $9$. -/
theorem natCard_fin_two_two_rank_one_zmod_two_wComp :
    Nat.card { X : Matrix (Fin 2) (Fin 2) (ZMod 2) // X.rank = 1 } = 9 := by
  rw [natCard_fin_rank_zmod_eq_prod_mul_sum_wComp 2 2 2 1 (by decide)]
  exact prod_mul_sum_wComp_two_two_one

/-- Concrete evaluation of the weighted composition formula for $2 \times 3$ matrices of rank $2$
over $\mathbb{F}_2$, yielding $42$. -/
theorem prod_mul_sum_wComp_two_three_two :
    (∏ j ∈ Finset.range 2, ((2 : ℕ) ^ 3 - 2 ^ j)) *
        ∑ j ∈ qBinomWComp 2 (2 - 2), (2 : ℕ) ^ (∑ i : Fin 2, (i.val + 1) * j i) = 42 := by
  rw [show 2 - 2 = 0 by decide, qBinomWComp_zero_right, Finset.sum_singleton]
  decide

/-- Concrete agreement witness over $\mathbb{F}_2$: the number of $2 \times 3$ rank-$2$ matrices
over `ZMod 2` equals the weighted composition formula and evaluates to $42$. -/
theorem natCard_fin_two_three_rank_two_zmod_two_wComp :
    Nat.card { X : Matrix (Fin 2) (Fin 3) (ZMod 2) // X.rank = 2 } = 42 := by
  rw [natCard_fin_rank_zmod_eq_prod_mul_sum_wComp 2 2 3 2 (by decide)]
  exact prod_mul_sum_wComp_two_three_two

end Witnesses

end Matrix

section SharpnessWitness

/-- Above the diagonal ($m = 1 < 2 = r$), $\binom{1}{2}_2 = 0$. -/
theorem qBinom_two_one_two_eq_zero : qBinom (2 : ℕ) 1 2 = 0 := by decide

/-- With truncated natural-number subtraction at $m = 1 < 2 = r$, the unguarded weighted
composition sum over `qBinomWComp 2 (1 - 2)` evaluates to $1$. -/
theorem sum_wComp_two_one_sub_two :
    ∑ j ∈ qBinomWComp 2 (1 - 2), (2 : ℕ) ^ (∑ i : Fin 2, (i.val + 1) * j i) = 1 := by
  simp [qBinomWComp_zero_right]

/-- Boundary sharpness witness showing that $r \le m$ is necessary in `qBinom_eq_sum_wComp_of_le`:
at $m = 1 < 2 = r$, $\binom{1}{2}_2 = 0 \ne 1 =
\sum_{j \in \mathrm{qBinomWComp}(2, 1 - 2)} 2^{\sum_{i=0}^{1} (i + 1) j_i}$. -/
theorem qBinom_two_one_two_ne_sum_wComp :
    qBinom (2 : ℕ) 1 2 ≠
      ∑ j ∈ qBinomWComp 2 (1 - 2), (2 : ℕ) ^ (∑ i : Fin 2, (i.val + 1) * j i) := by
  rw [qBinom_two_one_two_eq_zero, sum_wComp_two_one_sub_two]
  decide

end SharpnessWitness
