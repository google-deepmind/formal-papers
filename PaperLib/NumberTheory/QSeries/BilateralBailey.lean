module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.QSeries.A2Bailey
public import PaperLib.NumberTheory.QSeries.ZBinomial

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.NumberTheory.QSeries.WarnaarSums
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bilateral Bailey Pairs, $v$-Fold Iteration, and Infinite-Length Limits

This module develops Paule--Andrews bilateral Bailey pairs, the single bilateral Bailey step for
shift parameter $a \in \{0, 1\}$, the $v$-fold iterated bilateral Bailey lemma over arbitrary
fields, and the $L \to \infty$ dominated-convergence limits on the open unit disk $\lVert q \rVert
< 1$ over $\mathbb{C}$ (following P. Paule, Ph.D. Thesis, Univ. Vienna, 1982; G. E. Andrews,
*Pac. J. Math.* 114 (1984), 267--283).

## Main declarations

* `QCalculus.IsBilateralBaileyPair`, `QCalculus.isBilateralBaileyPair_def`,
  `QCalculus.isBilateralBaileyPair_iff`, `QCalculus.IsBilateralBaileyPair.of_add`:
  bilateral Bailey pairs $(\alpha, F)$ of shift $a \in \mathbb{N}$ over an arbitrary semiring.
* `QCalculus.bilateralBaileyAlphaStep`, `QCalculus.bilateralBaileyBetaStep`,
  `QCalculus.bilateral_bailey_step`, `QCalculus.bilateral_bailey_step_apply`,
  `QCalculus.bilateral_bailey_step_add`: single bilateral Bailey transformation for $a \le 1$
  over any field `K` with $1 - q^{m + 1} \ne 0$ for all $m \in \mathbb{N}$ (including $q = 0$).
* `QCalculus.partialTailSum`, `QCalculus.simplexFinset`, `QCalculus.bilateralBaileyIterTerm`,
  `QCalculus.bilateralBaileyIterSum`, `QCalculus.bilateral_bailey_iter`,
  `QCalculus.bilateral_bailey_iter_add`: partial tail sums, simplex indexing, and the $v$-fold
  iterated bilateral Bailey identity for $v \ge 1$.
* `QCalculus.exists_norm_inv_qPochhammer_le`, `QCalculus.bilateralBaileyIterInfTerm`,
  `QCalculus.summable_norm_bilateralBaileyIterInfTerm_of_bounded`,
  `QCalculus.summable_norm_zpow_quad_mul_of_bounded`, `QCalculus.tsum_bilateral_bailey_iter`,
  `QCalculus.tsum_bilateral_bailey_iter_of_bounded`, `QCalculus.tsum_bilateral_bailey_iter_add`,
  `QCalculus.tsum_bilateral_bailey_iter_add_of_bounded`: uniform reciprocal-$q$-Pochhammer disk
  bounds and $L \to \infty$ dominated-convergence limits over $\mathbb{C}$ for
  $\lVert q \rVert < 1$.
* `QCalculus.bilateral_bailey_unit_witness`, `QCalculus.bilateral_bailey_iter_sharpness_two`:
  concrete non-vacuity checks at $v = 1, 2$ and sharpness counterexample at $a = 2$, $L = 0$.

## References

* Alexander Berkovich, *On the q-binomial identities involving the Legendre symbol modulo 3*,
  arXiv:2302.06017 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Bilateral Bailey pairs and the single Paule--Andrews step -/

section BilateralPairAndStep

/-- A bilateral Bailey pair $(\alpha, F)$ with base $q$ and shift $a \in \mathbb{N}$ over a
semiring `K`: for every $L \in \mathbb{N}$,
$F(L) = \sum_{j = -L - a}^L \alpha(j) \binom{2L + a}{L - j}_q$. -/
def IsBilateralBaileyPair {K : Type*} [Semiring K] (q : K) (a : ℕ)
    (α : ℤ → K) (F : ℕ → K) : Prop :=
  ∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
    α j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j)

/-- Explicit defining formula for `QCalculus.IsBilateralBaileyPair`. -/
theorem isBilateralBaileyPair_def {K : Type*} [Semiring K] (q : K) (a : ℕ)
    (α : ℤ → K) (F : ℕ → K) :
    IsBilateralBaileyPair q a α F =
      (∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
        α j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j)) := by
  rfl

/-- Characterization of `QCalculus.IsBilateralBaileyPair`. -/
@[simp, grind =]
theorem isBilateralBaileyPair_iff {K : Type*} [Semiring K] (q : K) (a : ℕ)
    (α : ℤ → K) (F : ℕ → K) :
    IsBilateralBaileyPair q a α F ↔
      ∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
        α j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j) := by
  rfl

/-- Passing from the $L + j$ indexing of a bilateral Bailey pair to `IsBilateralBaileyPair` by
negating the summation index $j \mapsto -j$. -/
theorem IsBilateralBaileyPair.of_add {K : Type*} [Semiring K] {q : K} {a : ℕ}
    {β : ℤ → K} {F : ℕ → K}
    (h : ∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
      β j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j)) :
    IsBilateralBaileyPair q a (fun j ↦ β (-j)) F := by
  rw [isBilateralBaileyPair_iff]
  intro L
  rw [h L]
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j _ ↦ neg_neg j) (fun j _ ↦ neg_neg j) fun j _ ↦ ?_
  rw [neg_neg, sub_neg_eq_add]

private lemma isBilateralBaileyPair_sum_add {K : Type*} [Semiring K] {q : K} {a : ℕ}
    {α : ℤ → K} {F : ℕ → K} (h : IsBilateralBaileyPair q a α F) (L : ℕ) :
    F L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
      α (-j) * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j) := by
  rw [isBilateralBaileyPair_iff] at h
  rw [h L]
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j _ ↦ neg_neg j) (fun j _ ↦ neg_neg j) fun j _ ↦ ?_
  rw [neg_neg, sub_eq_add_neg]

/-- Transformed $\alpha$-sequence under one bilateral Bailey step:
$\alpha'(j) = \alpha(j)\, q^{j^2 + a j}$. -/
def bilateralBaileyAlphaStep {K : Type*} [DivisionRing K] (q : K) (a : ℕ)
    (α : ℤ → K) (j : ℤ) : K :=
  α j * q ^ (j ^ 2 + (a : ℤ) * j)

/-- Unapplied defining equation for `QCalculus.bilateralBaileyAlphaStep`. -/
theorem bilateralBaileyAlphaStep_def {K : Type*} [DivisionRing K] (q : K) (a : ℕ)
    (α : ℤ → K) :
    bilateralBaileyAlphaStep q a α = fun j ↦ α j * q ^ (j ^ 2 + (a : ℤ) * j) := by
  rfl

/-- Evaluation of `QCalculus.bilateralBaileyAlphaStep` at $j \in \mathbb{Z}$. -/
@[simp, grind =]
theorem bilateralBaileyAlphaStep_apply {K : Type*} [DivisionRing K] (q : K) (a : ℕ)
    (α : ℤ → K) (j : ℤ) :
    bilateralBaileyAlphaStep q a α j = α j * q ^ (j ^ 2 + (a : ℤ) * j) := by
  rfl

/-- Transformed $\beta$-sequence under one bilateral Bailey step:
$F'(L) = \sum_{r = 0}^L q^{r^2 + a r} (q; q)_{2 L + a} (q)_{L - r}^{-1} (q)_{2 r + a}^{-1} F(r)$.
-/
def bilateralBaileyBetaStep {K : Type*} [Field K] (q : K) (a : ℕ)
    (F : ℕ → K) (L : ℕ) : K :=
  ∑ r ∈ Finset.range (L + 1),
    q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
      QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
      QSeries.A2Bailey.invQPoch q (2 * r + a) * F r

/-- Unapplied defining equation for `QCalculus.bilateralBaileyBetaStep`. -/
theorem bilateralBaileyBetaStep_def {K : Type*} [Field K] (q : K) (a : ℕ)
    (F : ℕ → K) :
    bilateralBaileyBetaStep q a F = fun L ↦ ∑ r ∈ Finset.range (L + 1),
      q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
        QSeries.A2Bailey.invQPoch q (2 * r + a) * F r := by
  rfl

/-- Evaluation of `QCalculus.bilateralBaileyBetaStep` at $L \in \mathbb{N}$. -/
theorem bilateralBaileyBetaStep_apply {K : Type*} [Field K] (q : K) (a : ℕ)
    (F : ℕ → K) (L : ℕ) :
    bilateralBaileyBetaStep q a F L =
      ∑ r ∈ Finset.range (L + 1),
        q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
          QSeries.A2Bailey.invQPoch q (2 * r + a) * F r := by
  rfl

private lemma quad_add_nonneg_of_le_one {a : ℕ} (ha : a ≤ 1) (j : ℤ) :
    0 ≤ j ^ 2 + (a : ℤ) * j := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · simpa using sq_nonneg j
  · rcases le_or_gt 0 j with hj | hj
    · positivity
    · have h1 : j + 1 ≤ 0 := by omega
      have h2 : j ≤ 0 := by omega
      have hmul : 0 ≤ j * (j + 1) := mul_nonneg_of_nonpos_of_nonpos h2 h1
      have heq : j ^ 2 + ((1 : ℕ) : ℤ) * j = j * (j + 1) := by push_cast; ring
      rw [heq]
      exact hmul

private lemma quad_add_eq_zero_iff_of_le_one {a : ℕ} (ha : a ≤ 1) (j : ℤ) :
    j ^ 2 + (a : ℤ) * j = 0 ↔ j ∈ Finset.Icc (-(0 : ℤ) - a) 0 := by
  rw [Finset.mem_Icc]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · simp only [Nat.cast_zero, zero_mul, add_zero, neg_zero, zero_sub]
    rw [sq_eq_zero_iff]
    omega
  · simp only [Nat.cast_one, one_mul, neg_zero, zero_sub]
    constructor
    · intro hj
      have hfac : j * (j + 1) = 0 := by linear_combination hj
      rcases mul_eq_zero.mp hfac with h0 | h1 <;> omega
    · intro hj
      rcases (by omega : j = -1 ∨ j = 0) with rfl | rfl <;> norm_num

private lemma invQPoch_zero_base {K : Type*} [Field K] (n : ℤ) :
    QSeries.A2Bailey.invQPoch (0 : K) n = if 0 ≤ n then 1 else 0 := by
  by_cases hn : 0 ≤ n
  · rw [QSeries.A2Bailey.invQPoch_of_nonneg (0 : K) hn, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    rw [TauCeti.qPochhammer_zero_right]
    split_ifs <;> simp
  · rw [QSeries.A2Bailey.invQPoch_of_neg (0 : K) (not_le.mp hn),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

private lemma bilateral_bailey_step_zero_base {K : Type*} [Field K] {a : ℕ} (ha : a ≤ 1)
    {α : ℤ → K} {F : ℕ → K} (h : IsBilateralBaileyPair (0 : K) a α F) (L : ℕ) :
    bilateralBaileyBetaStep (0 : K) a F L =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
        bilateralBaileyAlphaStep (0 : K) a α j *
          QAnalogue.zBinom (0 : K) (2 * (L : ℤ) + a) ((L : ℤ) - j) := by
  rw [isBilateralBaileyPair_iff] at h
  rw [bilateralBaileyBetaStep_apply]
  have hF0 : F 0 = ∑ j ∈ Finset.Icc (-(0 : ℤ) - a) 0, α j := by
    rw [h 0]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [QAnalogue.zBinom_zero_base, ite_eq_left_iff.mpr (fun h0 ↦ absurd (by omega) h0), mul_one]
  have hlhs :
      (∑ r ∈ Finset.range (L + 1),
        (0 : K) ^ (r ^ 2 + a * r) * TauCeti.qPochhammer (0 : K) 0 (2 * L + a) *
          QSeries.A2Bailey.invQPoch (0 : K) ((L : ℤ) - r) *
          QSeries.A2Bailey.invQPoch (0 : K) (2 * r + a) * F r) = F 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [TauCeti.qPochhammer_zero_right]
    · intro r hr hr0
      have hpos : 0 < r ^ 2 + a * r := by
        have : 0 < r := Nat.pos_of_ne_zero hr0
        nlinarith
      rw [zero_pow hpos.ne', zero_mul, zero_mul, zero_mul, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) hmem
  rw [hlhs, hF0]
  symm
  trans ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
      if j ∈ Finset.Icc (-(0 : ℤ) - a) 0 then α j else 0
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [bilateralBaileyAlphaStep_apply, QAnalogue.zBinom_zero_base,
      ite_eq_left_iff.mpr (fun h0 ↦ absurd (by omega) h0), mul_one]
    by_cases hj0 : j ∈ Finset.Icc (-(0 : ℤ) - a) 0
    · have hexp : j ^ 2 + (a : ℤ) * j = 0 := (quad_add_eq_zero_iff_of_le_one ha j).mpr hj0
      rw [hexp, zpow_zero, mul_one, ite_eq_left_iff.mpr (fun h1 ↦ absurd hj0 h1)]
    · have hne : j ^ 2 + (a : ℤ) * j ≠ 0 := fun he ↦
        hj0 ((quad_add_eq_zero_iff_of_le_one ha j).mp he)
      rw [zero_zpow _ hne, mul_zero, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hj0)]
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr
      (Finset.Icc_subset_Icc (by omega) (by omega))]

/-- Paule--Andrews single bilateral Bailey step: if $(\alpha, F)$ is a bilateral Bailey pair of
shift $a \le 1$ over a field `K` with $1 - q^{m + 1} \ne 0$ for all $m \in \mathbb{N}$, then
`bilateralBaileyAlphaStep q a α` and `bilateralBaileyBetaStep q a F` again form a bilateral Bailey
pair of shift $a$. -/
theorem bilateral_bailey_step {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {a : ℕ} (ha : a ≤ 1)
    {α : ℤ → K} {F : ℕ → K} (h : IsBilateralBaileyPair q a α F) :
    IsBilateralBaileyPair q a (bilateralBaileyAlphaStep q a α)
      (bilateralBaileyBetaStep q a F) := by
  rw [isBilateralBaileyPair_iff]
  intro L
  by_cases hq0 : q = 0
  · subst hq0
    exact bilateral_bailey_step_zero_base ha h L
  rw [isBilateralBaileyPair_iff] at h
  rw [bilateralBaileyBetaStep_apply]
  have hinner : ∀ r ∈ Finset.range (L + 1),
      q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
        QSeries.A2Bailey.invQPoch q (2 * r + a) * F r =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
        (q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
          QSeries.A2Bailey.invQPoch q (2 * r + a)) *
          (α j * QAnalogue.zBinom q (2 * (r : ℤ) + a) ((r : ℤ) - j)) := by
    intro r hr
    have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [h r, Finset.mul_sum]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j _ hj ↦ ?_
    rw [QAnalogue.zBinom_add_sub_eq_zero_of_not_mem_Icc q r a hj, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  let gterm : ℤ → K := fun u ↦
    q ^ (u * (u + (2 * j + a))) * QSeries.A2Bailey.invQPoch q u *
      QSeries.A2Bailey.invQPoch q (((L : ℤ) - j) - u) *
      QSeries.A2Bailey.invQPoch q (u + (2 * j + a))
  have hterm : ∀ r : ℕ,
      (q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) * QSeries.A2Bailey.invQPoch q (2 * r + a)) *
        (α j * QAnalogue.zBinom q (2 * (r : ℤ) + a) ((r : ℤ) - j)) =
      (α j * q ^ (j ^ 2 + (a : ℤ) * j) * TauCeti.qPochhammer q q (2 * L + a)) *
        gterm ((r : ℤ) - j) := by
    intro r
    have hbinom := QAnalogue.zBinom_eq_qPochhammer_mul_invQPoch hq (2 * r + a) ((r : ℤ) - j)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hbinom
    dsimp only [gterm]
    rw [hbinom, show (2 * (r : ℤ) + a) - ((r : ℤ) - j) = ((r : ℤ) - j) + (2 * j + a) by ring,
      show ((L : ℤ) - j) - ((r : ℤ) - j) = (L : ℤ) - r by ring]
    have hqpow : q ^ (r ^ 2 + a * r) =
        q ^ (j ^ 2 + (a : ℤ) * j) * q ^ (((r : ℤ) - j) * (((r : ℤ) - j) + (2 * j + a))) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]
      congr 1; push_cast; ring
    have hcancel :
        QSeries.A2Bailey.invQPoch q (2 * r + a) * TauCeti.qPochhammer q q (2 * r + a) = 1 := by
      rw [show (2 : ℤ) * (r : ℤ) + (a : ℤ) = ((2 * r + a : ℕ) : ℤ) by push_cast; ring,
        QSeries.A2Bailey.invQPoch_natCast,
        inv_mul_cancel₀ (QSeries.A2Bailey.qPochhammer_self_ne_zero hq (2 * r + a))]
    linear_combination
      (α j * TauCeti.qPochhammer q q (2 * L + a) * QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
        QSeries.A2Bailey.invQPoch q ((r : ℤ) - j) *
        QSeries.A2Bailey.invQPoch q (((r : ℤ) - j) + (2 * j + a)) *
        (QSeries.A2Bailey.invQPoch q (2 * r + a) * TauCeti.qPochhammer q q (2 * r + a))) * hqpow +
      (α j * q ^ (j ^ 2 + (a : ℤ) * j) * TauCeti.qPochhammer q q (2 * L + a) *
        q ^ (((r : ℤ) - j) * (((r : ℤ) - j) + (2 * j + a))) *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) * QSeries.A2Bailey.invQPoch q ((r : ℤ) - j) *
        QSeries.A2Bailey.invQPoch q (((r : ℤ) - j) + (2 * j + a))) * hcancel
  rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), ← Finset.mul_sum]
  have hreindex :
      (∑ r ∈ Finset.range (L + 1), gterm ((r : ℤ) - j)) =
      ∑ u ∈ Finset.Icc (-j) ((L : ℤ) - j), gterm u :=
    Finset.sum_nbij' (fun r : ℕ ↦ (r : ℤ) - j) (fun u : ℤ ↦ (u + j).toNat)
      (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
      (fun u hu ↦ by rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega)
      (fun r _ ↦ by omega) (fun u hu ↦ by rw [Finset.mem_Icc] at hu; omega) (fun _ _ ↦ rfl)
  have hwiden :
      (∑ u ∈ Finset.Icc (-j) ((L : ℤ) - j), gterm u) =
      ∑ u ∈ Finset.Icc (min 0 (-j)) ((L : ℤ) - j), gterm u := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (min_le_right 0 (-j))) fun u hu hnu ↦ ?_
    rw [Finset.mem_Icc] at hu hnu
    have hneg : u + (2 * j + a) < 0 := by omega
    dsimp only [gterm]
    rw [QSeries.A2Bailey.invQPoch_of_neg q hneg, mul_zero]
  rw [hreindex, hwiden]
  dsimp only [gterm]
  rw [QSeries.A2Bailey.sum_Icc_int_invQPoch_three hq0 hq (min_le_left 0 (-j)) le_rfl (2 * j + a)]
  have hzb := QAnalogue.zBinom_eq_qPochhammer_mul_invQPoch hq (2 * L + a) ((L : ℤ) - j)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hzb
  rw [bilateralBaileyAlphaStep_apply, hzb,
    show (2 * (L : ℤ) + a) - ((L : ℤ) - j) = ((L : ℤ) - j) + (2 * j + a) by ring]
  ring

/-- Explicit $L$-evaluation form of `QCalculus.bilateral_bailey_step`. -/
theorem bilateral_bailey_step_apply {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {a : ℕ} (ha : a ≤ 1)
    {α : ℤ → K} {F : ℕ → K} (h : IsBilateralBaileyPair q a α F) (L : ℕ) :
    bilateralBaileyBetaStep q a F L =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
        α j * q ^ (j ^ 2 + (a : ℤ) * j) *
          QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j) := by
  have hstep := bilateral_bailey_step hq ha h
  rw [isBilateralBaileyPair_iff] at hstep
  simpa only [bilateralBaileyAlphaStep_apply] using hstep L

/-- Additive-index ($L + j$) form of the single bilateral Bailey step. -/
theorem bilateral_bailey_step_add {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {a : ℕ} (ha : a ≤ 1)
    {β : ℤ → K} {F : ℕ → K}
    (h : ∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
      β j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j))
    (L : ℕ) :
    bilateralBaileyBetaStep q a F L =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
        β j * q ^ (j ^ 2 - (a : ℤ) * j) *
          QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j) := by
  have hstep := bilateral_bailey_step_apply hq ha (IsBilateralBaileyPair.of_add h) L
  rw [hstep]
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j _ ↦ neg_neg j) (fun j _ ↦ neg_neg j) fun j _ ↦ ?_
  rw [neg_sq, mul_neg, sub_neg_eq_add, sub_eq_add_neg]

end BilateralPairAndStep

/-! ### $v$-fold iterated bilateral Bailey lemma -/

section IteratedBailey

/-- Partial tail sum $S_i(n) = \sum_{k \ge i} n_k$ for $n : \mathrm{Fin}\, v \to \mathbb{N}$ and
$i : \mathrm{Fin}\, v$. -/
def partialTailSum {v : ℕ} (n : Fin v → ℕ) (i : Fin v) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ i ≤ k), n k

/-- Explicit defining formula for `QCalculus.partialTailSum`. -/
theorem partialTailSum_def {v : ℕ} (n : Fin v → ℕ) (i : Fin v) :
    partialTailSum n i = ∑ k ∈ Finset.univ.filter (fun k ↦ i ≤ k), n k := by
  rfl

/-- At index $0$, `partialTailSum n ⟨0, hv⟩` equals the total sum $\sum_k n_k$. -/
theorem partialTailSum_zero {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) :
    partialTailSum n ⟨0, hv⟩ = ∑ k : Fin v, n k := by
  rw [partialTailSum_def, Finset.filter_eq_self.mpr]
  intro k _
  exact Nat.zero_le k.val

/-- At the last index $v - 1$, `partialTailSum` returns the final entry $n_{v - 1}$. -/
@[simp, grind =]
theorem partialTailSum_last {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) :
    partialTailSum n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ =
      n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ := by
  rw [partialTailSum_def]
  have hfilt : Finset.univ.filter (fun k : Fin v ↦ ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ ≤ k) =
      {⟨v - 1, Nat.sub_lt hv zero_lt_one⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.le_def, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_singleton]

/-- At index $0$ of `Fin.cons m₀ n`, `partialTailSum` equals $m_0 + \sum_k n_k$. -/
@[simp, grind =]
theorem partialTailSum_cons_zero {v : ℕ} (m₀ : ℕ) (n : Fin v → ℕ) :
    partialTailSum (Fin.cons m₀ n) 0 = m₀ + ∑ k : Fin v, n k := by
  have h0 : (0 : Fin (v + 1)) = ⟨0, Nat.succ_pos v⟩ := rfl
  rw [h0, partialTailSum_zero (Nat.succ_pos v) (Fin.cons m₀ n), Fin.sum_univ_succ,
    Fin.cons_zero]
  simp only [Fin.cons_succ]

/-- At a successor index `i.succ`, `partialTailSum (Fin.cons m₀ n)` equals `partialTailSum n i`.
-/
@[simp, grind =]
theorem partialTailSum_cons_succ {v : ℕ} (m₀ : ℕ) (n : Fin v → ℕ) (i : Fin v) :
    partialTailSum (Fin.cons m₀ n) i.succ = partialTailSum n i := by
  rw [partialTailSum_def, partialTailSum_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_succ]
  have h0 : ¬ i.succ ≤ (0 : Fin (v + 1)) := by
    intro h
    exact Fin.succ_ne_zero i (le_antisymm h (Fin.zero_le _))
  simp only [h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.succ_le_succ_iff, Fin.cons_succ]

/-- Every partial tail sum is bounded above by the full sum $\sum_k n_k$. -/
theorem partialTailSum_le_sum {v : ℕ} (n : Fin v → ℕ) (i : Fin v) :
    partialTailSum n i ≤ ∑ k : Fin v, n k := by
  rw [partialTailSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Partial tail sums are antitone in the index $i : \mathrm{Fin}\, v$. -/
theorem partialTailSum_antitone {v : ℕ} (n : Fin v → ℕ) : Antitone (partialTailSum n) := by
  intro i j hij
  rw [partialTailSum_def, partialTailSum_def]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hij.trans hk

private lemma self_le_partialTailSum {v : ℕ} (n : Fin v → ℕ) (i : Fin v) :
    n i ≤ partialTailSum n i := by
  rw [partialTailSum_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

/-- The finite integer simplex $\{(n_0, \dots, n_{v-1}) \in \mathbb{N}^v : \sum_i n_i \le L\}$. -/
def simplexFinset (v L : ℕ) : Finset (Fin v → ℕ) :=
  (Fintype.piFinset fun _ : Fin v ↦ Finset.range (L + 1)).filter fun n ↦ ∑ i, n i ≤ L

/-- Explicit defining formula for `QCalculus.simplexFinset`. -/
theorem simplexFinset_def (v L : ℕ) :
    simplexFinset v L =
      (Fintype.piFinset fun _ : Fin v ↦ Finset.range (L + 1)).filter fun n ↦ ∑ i, n i ≤ L := by
  rfl

/-- Membership characterization for `QCalculus.simplexFinset`. -/
@[simp, grind =]
theorem mem_simplexFinset {v L : ℕ} {n : Fin v → ℕ} :
    n ∈ simplexFinset v L ↔ ∑ i, n i ≤ L := by
  rw [simplexFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)

/-- Single summand of the $v$-fold iterated bilateral Bailey transform at level $L$. -/
def bilateralBaileyIterTerm {K : Type*} [Field K] (q : K) (a : ℕ) (F : ℕ → K)
    {v : ℕ} (hv : 0 < v) (L : ℕ) (n : Fin v → ℕ) : K :=
  q ^ (∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i)) *
    TauCeti.qPochhammer q q (2 * L + a) *
    QSeries.A2Bailey.invQPoch q ((L : ℤ) - ∑ i, n i) *
    (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) *
    QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + a) *
    F (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)

/-- Unapplied defining equation for `QCalculus.bilateralBaileyIterTerm`. -/
theorem bilateralBaileyIterTerm_def {K : Type*} [Field K] (q : K) (a : ℕ) (F : ℕ → K)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    bilateralBaileyIterTerm q a F hv L = fun n ↦
      q ^ (∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i)) *
        TauCeti.qPochhammer q q (2 * L + a) *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - ∑ i, n i) *
        (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) *
        QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + a) *
        F (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
  rfl

/-- Evaluation of `QCalculus.bilateralBaileyIterTerm` at `n : Fin v → ℕ`. -/
@[simp, grind =]
theorem bilateralBaileyIterTerm_apply {K : Type*} [Field K] (q : K) (a : ℕ) (F : ℕ → K)
    {v : ℕ} (hv : 0 < v) (L : ℕ) (n : Fin v → ℕ) :
    bilateralBaileyIterTerm q a F hv L n =
      q ^ (∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i)) *
        TauCeti.qPochhammer q q (2 * L + a) *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - ∑ i, n i) *
        (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) *
        QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + a) *
        F (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
  rfl

/-- The $v$-fold iterated bilateral Bailey transform at level $L \in \mathbb{N}$:
sum of `bilateralBaileyIterTerm` over `simplexFinset v L`. -/
def bilateralBaileyIterSum {K : Type*} [Field K] (q : K) (a : ℕ) (F : ℕ → K)
    {v : ℕ} (hv : 0 < v) (L : ℕ) : K :=
  ∑ n ∈ simplexFinset v L, bilateralBaileyIterTerm q a F hv L n

/-- Unapplied defining equation for `QCalculus.bilateralBaileyIterSum`. -/
theorem bilateralBaileyIterSum_def {K : Type*} [Field K] (q : K) (a : ℕ) (F : ℕ → K)
    {v : ℕ} (hv : 0 < v) :
    bilateralBaileyIterSum q a F hv = fun L ↦
      ∑ n ∈ simplexFinset v L, bilateralBaileyIterTerm q a F hv L n := by
  rfl

/-- Evaluation of `QCalculus.bilateralBaileyIterSum` at $L \in \mathbb{N}$. -/
theorem bilateralBaileyIterSum_apply {K : Type*} [Field K] (q : K) (a : ℕ) (F : ℕ → K)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    bilateralBaileyIterSum q a F hv L =
      ∑ n ∈ simplexFinset v L, bilateralBaileyIterTerm q a F hv L n := by
  rfl

private lemma bilateralBaileyIterSum_one {K : Type*} [Field K] (q : K) (a : ℕ)
    (F : ℕ → K) (L : ℕ) :
    bilateralBaileyIterSum q a F Nat.zero_lt_one L = bilateralBaileyBetaStep q a F L := by
  rw [bilateralBaileyIterSum_apply, bilateralBaileyBetaStep_apply]
  refine Finset.sum_nbij' (fun n : Fin 1 → ℕ ↦ n 0) (fun (r : ℕ) (_ : Fin 1) ↦ r)
    (fun n hn ↦ by
      rw [mem_simplexFinset, Fin.sum_univ_one] at hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [mem_simplexFinset, Fin.sum_univ_one]
      exact Nat.lt_succ_iff.mp hr)
    (fun n _ ↦ by ext i; rw [Fin.eq_zero i])
    (fun _ _ ↦ rfl)
    fun n _ ↦ ?_
  rw [bilateralBaileyIterTerm_apply, Fin.sum_univ_one, Fin.sum_univ_one,
    show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl,
    partialTailSum_zero Nat.zero_lt_one n, Fin.sum_univ_one, Fin.prod_univ_zero, mul_one]
  rfl

private lemma bilateralBaileyIterSum_succ {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (a : ℕ) (F : ℕ → K) {v : ℕ} (hv : 0 < v) (L : ℕ) :
    bilateralBaileyIterSum q a F (Nat.succ_pos v) L =
      bilateralBaileyBetaStep q a (bilateralBaileyIterSum q a F hv) L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  rw [bilateralBaileyIterSum_apply, bilateralBaileyBetaStep_apply]
  simp only [bilateralBaileyIterSum_apply, Finset.mul_sum]
  have hsig :
      (∑ p ∈ (Finset.range (L + 1)).sigma (fun r ↦ simplexFinset (m + 1) r),
        q ^ (p.1 ^ 2 + a * p.1) * TauCeti.qPochhammer q q (2 * L + a) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - p.1) *
          QSeries.A2Bailey.invQPoch q (2 * p.1 + a) *
          bilateralBaileyIterTerm q a F hv p.1 p.2) =
      ∑ r ∈ Finset.range (L + 1), ∑ n' ∈ simplexFinset (m + 1) r,
        q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
          QSeries.A2Bailey.invQPoch q (2 * r + a) *
          bilateralBaileyIterTerm q a F hv r n' :=
    Finset.sum_sigma _ _ _
  rw [← hsig]
  symm
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, (Fin (m + 1) → ℕ) ↦ Fin.cons (p.1 - ∑ i, p.2 i) p.2)
    (fun n : Fin (m + 2) → ℕ ↦ ⟨∑ i, n i, Fin.tail n⟩)
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, mem_simplexFinset] at hp
      rw [mem_simplexFinset, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      omega)
    (fun n hn ↦ by
      rw [mem_simplexFinset] at hn
      rw [Finset.mem_sigma, Finset.mem_range, mem_simplexFinset]
      refine ⟨Nat.lt_succ_of_le hn, ?_⟩
      change ∑ i : Fin (m + 1), n i.succ ≤ ∑ i : Fin (m + 2), n i
      conv_rhs => rw [Fin.sum_univ_succ]
      exact Nat.le_add_left _ _)
    (fun p hp ↦ by
      rcases p with ⟨r, n'⟩
      rw [Finset.mem_sigma, mem_simplexFinset] at hp
      have hsum : (∑ i : Fin (m + 2), Fin.cons (r - ∑ j, n' j) n' i) = r := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        exact Nat.sub_add_cancel hp.2
      refine Sigma.ext hsum ?_
      dsimp only
      exact heq_of_eq (Fin.tail_cons _ _))
    (fun n _ ↦ by
      have h0 : (∑ i : Fin (m + 2), n i) - ∑ i : Fin (m + 1), Fin.tail n i = n 0 := by
        rw [Fin.sum_univ_succ]
        exact Nat.add_sub_cancel_right _ _
      rw [h0, Fin.cons_self_tail])
    fun p hp ↦ ?_
  rcases p with ⟨r, n'⟩
  rw [Finset.mem_sigma, mem_simplexFinset] at hp
  have hr_sum : ∑ i : Fin (m + 1), n' i ≤ r := hp.2
  dsimp only
  set n : Fin (m + 2) → ℕ := Fin.cons (r - ∑ i, n' i) n'
  have hsum_n : ∑ i : Fin (m + 2), n i = r := by
    rw [Fin.sum_univ_succ]
    simp only [n, Fin.cons_zero, Fin.cons_succ]
    exact Nat.sub_add_cancel hr_sum
  have htail_sum :
      (∑ i : Fin (m + 2), (partialTailSum n i ^ 2 + a * partialTailSum n i)) =
      (r ^ 2 + a * r) +
        ∑ i : Fin (m + 1), (partialTailSum n' i ^ 2 + a * partialTailSum n' i) := by
    rw [Fin.sum_univ_succ]
    have h0 : partialTailSum n 0 = r := by
      simp only [n, partialTailSum_cons_zero]
      exact Nat.sub_add_cancel hr_sum
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [n, partialTailSum_cons_succ]
  have hprod_inv :
      (∏ i : Fin (m + 2 - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) =
      QSeries.A2Bailey.invQPoch q ((r : ℤ) - ∑ i, n' i) *
        ∏ i : Fin (m + 1 - 1), QSeries.A2Bailey.invQPoch q (n' ⟨i.val, by omega⟩) := by
    change (∏ i : Fin (m + 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) =
      QSeries.A2Bailey.invQPoch q ((r : ℤ) - ∑ i, n' i) *
        ∏ i : Fin m, QSeries.A2Bailey.invQPoch q (n' ⟨i.val, by omega⟩)
    rw [Fin.prod_univ_succ]
    have hfirst : (n ⟨(0 : Fin (m + 1)).val, by omega⟩ : ℤ) = (r : ℤ) - ∑ i, n' i := by
      change ((r - ∑ i, n' i : ℕ) : ℤ) = (r : ℤ) - ∑ i, n' i
      omega
    rw [hfirst]
    congr 1
  have hlast : n ⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) zero_lt_one⟩ =
      n' ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ := by
    have hi : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) zero_lt_one⟩ : Fin (m + 2)) =
        (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ : Fin (m + 1)).succ := rfl
    rw [hi]
    exact Fin.cons_succ _ _ _
  have hcancel :
      QSeries.A2Bailey.invQPoch q (2 * r + a) * TauCeti.qPochhammer q q (2 * r + a) = 1 := by
    rw [show (2 : ℤ) * (r : ℤ) + (a : ℤ) = ((2 * r + a : ℕ) : ℤ) by push_cast; ring,
      QSeries.A2Bailey.invQPoch_natCast,
      inv_mul_cancel₀ (QSeries.A2Bailey.qPochhammer_self_ne_zero hq (2 * r + a))]
  rw [bilateralBaileyIterTerm_apply, bilateralBaileyIterTerm_apply, hsum_n, htail_sum,
    hprod_inv, hlast, pow_add q (r ^ 2 + a * r)]
  linear_combination
    (q ^ (r ^ 2 + a * r) *
      q ^ (∑ i : Fin (m + 1), (partialTailSum n' i ^ 2 + a * partialTailSum n' i)) *
      TauCeti.qPochhammer q q (2 * L + a) *
      QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
      QSeries.A2Bailey.invQPoch q ((r : ℤ) - ∑ i, n' i) *
      (∏ i : Fin (m + 1 - 1), QSeries.A2Bailey.invQPoch q (n' ⟨i.val, by omega⟩)) *
      QSeries.A2Bailey.invQPoch q
        (2 * n' ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ + a) *
      F (n' ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩)) * hcancel

private lemma bilateral_bailey_iter_pair {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {a : ℕ} (ha : a ≤ 1)
    {α : ℤ → K} {F : ℕ → K} (h : IsBilateralBaileyPair q a α F) (m : ℕ) :
    IsBilateralBaileyPair q a
      (fun j ↦ α j * q ^ (((m + 1 : ℕ) : ℤ) * (j ^ 2 + (a : ℤ) * j)))
      (bilateralBaileyIterSum q a F (Nat.succ_pos m)) := by
  induction m with
  | zero =>
    rw [show bilateralBaileyIterSum q a F (Nat.succ_pos 0) = bilateralBaileyBetaStep q a F from
      funext (bilateralBaileyIterSum_one q a F)]
    have hstep := bilateral_bailey_step hq ha h
    simpa only [bilateralBaileyAlphaStep_def, Nat.zero_add, Nat.cast_one, one_mul] using hstep
  | succ m ih =>
    rw [show bilateralBaileyIterSum q a F (Nat.succ_pos (m + 1)) =
        bilateralBaileyBetaStep q a (bilateralBaileyIterSum q a F (Nat.succ_pos m)) from
      funext (bilateralBaileyIterSum_succ hq a F (Nat.succ_pos m))]
    have hstep := bilateral_bailey_step hq ha ih
    have halp : bilateralBaileyAlphaStep q a
        (fun j ↦ α j * q ^ (((m + 1 : ℕ) : ℤ) * (j ^ 2 + (a : ℤ) * j))) =
        fun j ↦ α j * q ^ (((m + 2 : ℕ) : ℤ) * (j ^ 2 + (a : ℤ) * j)) := by
      funext j
      rw [bilateralBaileyAlphaStep_apply]
      set e : ℤ := j ^ 2 + (a : ℤ) * j
      have he : 0 ≤ e := quad_add_nonneg_of_le_one ha j
      obtain ⟨e0, he0⟩ : ∃ e0 : ℕ, e = (e0 : ℤ) := ⟨e.toNat, (Int.toNat_of_nonneg he).symm⟩
      rw [he0, ← Nat.cast_mul, zpow_natCast, zpow_natCast, mul_assoc, ← pow_add, ← Nat.cast_mul,
        zpow_natCast, show (m + 1) * e0 + e0 = (m + 2) * e0 by ring]
    rwa [halp] at hstep

/-- The $v$-fold iterated bilateral Bailey lemma: for $v \ge 1$, $a \le 1$, and any bilateral
Bailey pair $(\alpha, F)$ over a field `K` with $1 - q^{m + 1} \ne 0$ for all $m \in \mathbb{N}$,
`bilateralBaileyIterSum q a F hv L` equals
$\sum_{j = -L - a}^L \alpha(j) q^{v (j^2 + a j)} \binom{2 L + a}{L - j}_q$. -/
theorem bilateral_bailey_iter {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {a : ℕ} (ha : a ≤ 1)
    {α : ℤ → K} {F : ℕ → K} (h : IsBilateralBaileyPair q a α F)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    bilateralBaileyIterSum q a F hv L =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
        α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j)) *
          QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hpair := bilateral_bailey_iter_pair hq ha h m
  rw [isBilateralBaileyPair_iff] at hpair
  exact hpair L

/-- Additive-index ($L + j$) form of the $v$-fold iterated bilateral Bailey lemma. -/
theorem bilateral_bailey_iter_add {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {a : ℕ} (ha : a ≤ 1)
    {β : ℤ → K} {F : ℕ → K}
    (h : ∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
      β j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j))
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    bilateralBaileyIterSum q a F hv L =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
        β j * q ^ ((v : ℤ) * (j ^ 2 - (a : ℤ) * j)) *
          QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j) := by
  rw [bilateral_bailey_iter hq ha (IsBilateralBaileyPair.of_add h) hv L]
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j _ ↦ neg_neg j) (fun j _ ↦ neg_neg j) fun j _ ↦ ?_
  rw [neg_sq, mul_neg, sub_neg_eq_add, sub_eq_add_neg]

end IteratedBailey

/-! ### Analytic disk bounds and $L \to \infty$ limits over $\mathbb{C}$ -/

section AnalyticLimits

/-- Uniform norm bound on `(TauCeti.qPochhammer b q n)⁻¹` over $\mathbb{C}$ whenever
$\lVert q \rVert < 1$ and $(b; q)_\infty \ne 0$. -/
theorem exists_norm_inv_qPochhammer_le {b q : ℂ} (hq : ‖q‖ < 1)
    (hb : TauCeti.qPochhammerInf b q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer b q n)⁻¹‖ ≤ C := by
  have hlim := ((TauCeti.tendsto_qPochhammer hq b).inv₀ hb).norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ one_pos))
  let C0 : ℝ := ‖(TauCeti.qPochhammerInf b q)⁻¹‖ + 1
  let C : ℝ := max C0 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ ‖(TauCeti.qPochhammer b q n)⁻¹‖)
  refine ⟨C, lt_of_lt_of_le (by positivity : (0 : ℝ) < C0) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact le_trans (Finset.le_sup' (fun k ↦ ‖(TauCeti.qPochhammer b q k)⁻¹‖)
      (Finset.mem_range.mpr hn)) (le_max_right _ _)
  · have hball := hN n (by omega)
    rw [Real.dist_eq] at hball
    exact le_trans (by linarith [(abs_lt.mp hball).2] : ‖(TauCeti.qPochhammer b q n)⁻¹‖ ≤ C0)
      (le_max_left _ _)

/-- The $L \to \infty$ limiting summand of the $v$-fold iterated bilateral Bailey transform over
$\mathbb{C}$ (obtained by dropping $(q; q)_{2 L + a} (q)_{L - \sum n}^{-1} \to 1$). -/
noncomputable def bilateralBaileyIterInfTerm (q : ℂ) (a : ℕ) (F : ℕ → ℂ)
    {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) : ℂ :=
  q ^ (∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i)) *
    (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) *
    QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + a) *
    F (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)

/-- Unapplied defining equation for `QCalculus.bilateralBaileyIterInfTerm`. -/
theorem bilateralBaileyIterInfTerm_def (q : ℂ) (a : ℕ) (F : ℕ → ℂ)
    {v : ℕ} (hv : 0 < v) :
    bilateralBaileyIterInfTerm q a F hv = fun n ↦
      q ^ (∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i)) *
        (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) *
        QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + a) *
        F (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
  rfl

/-- Evaluation of `QCalculus.bilateralBaileyIterInfTerm` at `n : Fin v → ℕ`. -/
@[simp, grind =]
theorem bilateralBaileyIterInfTerm_apply (q : ℂ) (a : ℕ) (F : ℕ → ℂ)
    {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) :
    bilateralBaileyIterInfTerm q a F hv n =
      q ^ (∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i)) *
        (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)) *
        QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + a) *
        F (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
  rfl

/-- Absolute summability of `bilateralBaileyIterInfTerm q a F hv` for $\lVert q \rVert < 1$
whenever $F : \mathbb{N} \to \mathbb{C}$ is bounded. -/
theorem summable_norm_bilateralBaileyIterInfTerm_of_bounded {q : ℂ} (hq : ‖q‖ < 1) (a : ℕ)
    {v : ℕ} (hv : 0 < v) {F : ℕ → ℂ} (hF : ∃ B : ℝ, ∀ r : ℕ, ‖F r‖ ≤ B) :
    Summable fun n : Fin v → ℕ ↦ ‖bilateralBaileyIterInfTerm q a F hv n‖ := by
  obtain ⟨B, hB⟩ := hF
  obtain ⟨C, _, hC_pos, _, hC, _⟩ := QSeries.WarnaarSums.exists_qPoch_qBinom_bounds hq
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hinv : ∀ m : ℤ, ‖QSeries.A2Bailey.invQPoch q m‖ ≤ C := fun m ↦ by
    by_cases hm : 0 ≤ m
    · rw [QSeries.A2Bailey.invQPoch_of_nonneg q hm]
      exact hC m.toNat
    · rw [QSeries.A2Bailey.invQPoch_of_neg q (not_le.mp hm), norm_zero]
      exact hC_pos.le
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((QSeries.WarnaarSums.summable_pi_fin_geom (norm_nonneg q) hq v).mul_left
      (C ^ (v - 1) * C * B'))
  rw [bilateralBaileyIterInfTerm_apply, norm_mul, norm_mul, norm_mul, norm_pow, norm_prod]
  have hexp : ∑ i : Fin v, n i ≤
      ∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hni : n i ≤ partialTailSum n i := self_le_partialTailSum n i
    have hsq : partialTailSum n i ≤ partialTailSum n i ^ 2 := by
      cases hpi : partialTailSum n i <;> nlinarith
    omega
  have hpow : ‖q‖ ^ (∑ i : Fin v, (partialTailSum n i ^ 2 + a * partialTailSum n i)) ≤
      ‖q‖ ^ (∑ i : Fin v, n i) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have hprod :
      (∏ i : Fin (v - 1), ‖QSeries.A2Bailey.invQPoch q (n ⟨i.val, by omega⟩)‖) ≤ C ^ (v - 1) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hinv _)).trans_eq (by simp)
  have hFr : ‖F (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)‖ ≤ B' := (hB _).trans (le_max_left B 0)
  have hinv_last := hinv (2 * (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ : ℤ) + a)
  have h1 := mul_le_mul hpow hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (pow_nonneg (norm_nonneg q) _)
  have h2 := mul_le_mul h1 hinv_last (norm_nonneg _)
    (mul_nonneg (pow_nonneg (norm_nonneg q) _) (by positivity))
  exact (mul_le_mul h2 hFr (norm_nonneg _)
    (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) _) (by positivity))
      hC_pos.le)).trans_eq (by ring)

private def sumEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun j := if 0 ≤ j then Sum.inl j.toNat else Sum.inr (-j - 1).toNat
  left_inv x := by
    cases x with
    | inl n => simp
    | inr n =>
      have h : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
      simp [h]
  right_inv j := by
    by_cases hj : 0 ≤ j
    · simp [hj]
    · simp only [hj, ↓reduceIte, Sum.elim_inr, Int.negSucc_eq]
      omega

/-- Absolute summability of $\alpha(j) q^{v (j^2 + a j)}$ over $j \in \mathbb{Z}$ for
$\lVert q \rVert < 1$, $v \ge 1$, $a \le 1$, and bounded $\alpha : \mathbb{Z} \to \mathbb{C}$. -/
theorem summable_norm_zpow_quad_mul_of_bounded {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : a ≤ 1)
    {v : ℕ} (hv : 0 < v) {α : ℤ → ℂ} (hα : ∃ B : ℝ, ∀ j : ℤ, ‖α j‖ ≤ B) :
    Summable fun j : ℤ ↦ ‖α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j))‖ := by
  obtain ⟨B, hB⟩ := hα
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hgeom : Summable fun n : ℕ ↦ B' * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left B'
  rw [← sumEquivInt.summable_iff]
  refine Summable.sum _ ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    dsimp only [Function.comp_apply, sumEquivInt, Equiv.coe_fn_mk, Sum.elim_inl,
      Int.ofNat_eq_natCast]
    rw [norm_mul, norm_zpow]
    have hle : (n : ℤ) ≤ (v : ℤ) * ((n : ℤ) ^ 2 + (a : ℤ) * (n : ℤ)) := by
      have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
      have hn : (n : ℤ) ≤ (n : ℤ) ^ 2 + (a : ℤ) * (n : ℤ) := by
        have hsq : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℤ) n]
        have han : (0 : ℤ) ≤ (a : ℤ) * (n : ℤ) := by positivity
        omega
      nlinarith
    have hpow : ‖q‖ ^ ((v : ℤ) * ((n : ℤ) ^ 2 + (a : ℤ) * (n : ℤ))) ≤ ‖q‖ ^ n := by
      have h0 : 0 ≤ (v : ℤ) * ((n : ℤ) ^ 2 + (a : ℤ) * (n : ℤ)) := by positivity
      rw [show (v : ℤ) * ((n : ℤ) ^ 2 + (a : ℤ) * (n : ℤ)) =
          ((v * (n ^ 2 + a * n) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
      exact_mod_cast hle
    exact mul_le_mul ((hB _).trans (le_max_left B 0)) hpow (zpow_nonneg (norm_nonneg q) _) hB'_nn
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    dsimp only [Function.comp_apply, sumEquivInt, Equiv.coe_fn_mk, Sum.elim_inr, Int.negSucc_eq]
    rw [norm_mul, norm_zpow]
    set j : ℤ := -((n : ℤ) + 1)
    have hquad_nonneg : 0 ≤ j ^ 2 + (a : ℤ) * j := quad_add_nonneg_of_le_one ha j
    have hle : (n : ℤ) ≤ (v : ℤ) * (j ^ 2 + (a : ℤ) * j) := by
      have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
      have hn : (n : ℤ) ≤ j ^ 2 + (a : ℤ) * j := by
        have ha1 : (a : ℤ) ≤ 1 := by exact_mod_cast ha
        have hfac : j ^ 2 + (a : ℤ) * j = ((n : ℤ) + 1) * ((n : ℤ) + 1 - (a : ℤ)) := by
          dsimp only [j]; ring
        rw [hfac]
        nlinarith [Nat.cast_nonneg (α := ℤ) n]
      nlinarith
    have hpow : ‖q‖ ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j)) ≤ ‖q‖ ^ n := by
      have h0 : 0 ≤ (v : ℤ) * (j ^ 2 + (a : ℤ) * j) := mul_nonneg (by positivity) hquad_nonneg
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (v : ℤ) * (j ^ 2 + (a : ℤ) * j) = (m : ℤ) :=
        ⟨((v : ℤ) * (j ^ 2 + (a : ℤ) * j)).toNat, (Int.toNat_of_nonneg h0).symm⟩
      rw [hm, zpow_natCast]
      refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
      omega
    exact mul_le_mul ((hB _).trans (le_max_left B 0)) hpow (zpow_nonneg (norm_nonneg q) _) hB'_nn

/-- Infinite-length ($L \to \infty$) limit of the $v$-fold iterated bilateral Bailey lemma on
$\mathbb{C}$ for $\lVert q \rVert < 1$, under general absolute-summability hypotheses. -/
theorem tsum_bilateral_bailey_iter {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : a ≤ 1)
    {v : ℕ} (hv : 0 < v) {α : ℤ → ℂ} {F : ℕ → ℂ} (h : IsBilateralBaileyPair q a α F)
    (hF : Summable fun n : Fin v → ℕ ↦ ‖bilateralBaileyIterInfTerm q a F hv n‖)
    (hα : Summable fun j : ℤ ↦ ‖α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j))‖) :
    ∑' n : Fin v → ℕ, bilateralBaileyIterInfTerm q a F hv n =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j)) := by
  have hPochInf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  obtain ⟨C, _, hC_pos, _, hC, _⟩ := QSeries.WarnaarSums.exists_qPoch_qBinom_bounds hq
  obtain ⟨B, hB_pos, hB⟩ := QAnalogue.exists_norm_zBinom_le hq
  let E : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  have hE_pos : 0 < E := Real.exp_pos _
  let g : ℕ → (Fin v → ℕ) → ℂ := fun L n ↦
    if ∑ i : Fin v, n i ≤ L then bilateralBaileyIterTerm q a F hv L n else 0
  have hg_sum : ∀ L : ℕ, (∑' n : Fin v → ℕ, g L n) = bilateralBaileyIterSum q a F hv L :=
    fun L ↦ by
      rw [tsum_eq_sum (s := simplexFinset v L) fun n hn ↦ by
        rw [mem_simplexFinset] at hn
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hn, bilateralBaileyIterSum_apply]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [mem_simplexFinset] at hn
      exact ite_eq_left_iff.mpr fun hle ↦ absurd hn hle
  have hg_factor : ∀ L : ℕ, ∀ n : Fin v → ℕ, ∑ i : Fin v, n i ≤ L →
      g L n = (TauCeti.qPochhammer q q (2 * L + a) *
          (TauCeti.qPochhammer q q (L - ∑ i : Fin v, n i))⁻¹) *
        bilateralBaileyIterInfTerm q a F hv n := fun L n hn ↦ by
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun hle ↦ absurd hn hle, bilateralBaileyIterTerm_apply,
      bilateralBaileyIterInfTerm_apply,
      show (L : ℤ) - ∑ i : Fin v, n i = ((L - ∑ i : Fin v, n i : ℕ) : ℤ) by omega,
      QSeries.A2Bailey.invQPoch_natCast]
    ring
  have hlhs_lim :
      Filter.Tendsto (fun L : ℕ ↦ bilateralBaileyIterSum q a F hv L) Filter.atTop
        (nhds (∑' n : Fin v → ℕ, bilateralBaileyIterInfTerm q a F hv n)) := by
    simp_rw [← hg_sum]
    refine tendsto_tsum_of_dominated_convergence (f := g)
      (g := fun n ↦ bilateralBaileyIterInfTerm q a F hv n)
      (hF.mul_left (E * C)) (fun n ↦ ?_) (Filter.Eventually.of_forall fun L n ↦ ?_)
    · have h1 := (TauCeti.tendsto_qPochhammer hq q).comp
        (Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun L hL ↦ by omega⟩ :
          Filter.Tendsto (fun L : ℕ ↦ 2 * L + a) Filter.atTop Filter.atTop)
      have h2 := ((TauCeti.tendsto_qPochhammer hq q).inv₀ hPochInf_ne).comp
        (Filter.tendsto_sub_atTop_nat (∑ i : Fin v, n i))
      have hprod := (h1.mul h2).mul
        (tendsto_const_nhds (x := bilateralBaileyIterInfTerm q a F hv n))
      rw [mul_inv_cancel₀ hPochInf_ne, one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (∑ i : Fin v, n i)] with L hL
      exact (hg_factor L n hL).symm
    · by_cases hn : ∑ i : Fin v, n i ≤ L
      · rw [hg_factor L n hn, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (QCalculus.norm_qPochhammer_le_exp q hq (2 * L + a))
            (hC (L - ∑ i : Fin v, n i)) (norm_nonneg _) hE_pos.le) (norm_nonneg _)
      · dsimp only [g]
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hn, norm_zero]
        exact mul_nonneg (mul_nonneg hE_pos.le hC_pos.le) (norm_nonneg _)
  let rhsTerm : ℕ → ℤ → ℂ := fun L j ↦
    α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j)) *
      QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j)
  have hrhs_sum : ∀ L : ℕ, (∑' j : ℤ, rhsTerm L j) = bilateralBaileyIterSum q a F hv L :=
    fun L ↦ by
      rw [tsum_eq_sum (s := Finset.Icc (-(L : ℤ) - a) L) fun j hj ↦ by
        dsimp only [rhsTerm]
        rw [QAnalogue.zBinom_add_sub_eq_zero_of_not_mem_Icc q L a hj, mul_zero],
        bilateral_bailey_iter (QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq) ha h hv L]
  have hrhs_lim :
      Filter.Tendsto (fun L : ℕ ↦ bilateralBaileyIterSum q a F hv L) Filter.atTop
        (nhds (∑' j : ℤ,
          α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j)) * (TauCeti.qPochhammerInf q q)⁻¹)) := by
    simp_rw [← hrhs_sum]
    refine tendsto_tsum_of_dominated_convergence (f := rhsTerm)
      (g := fun j ↦
        α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j)) * (TauCeti.qPochhammerInf q q)⁻¹)
      (hα.mul_left B)
      (fun j ↦ tendsto_const_nhds.mul (QAnalogue.tendsto_zBinom_two_mul_add_sub hq (a : ℤ) j))
      (Filter.Eventually.of_forall fun L j ↦ by
        dsimp only [rhsTerm]
        rw [norm_mul, mul_comm B _]
        exact mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _))
  have heq := tendsto_nhds_unique hlhs_lim hrhs_lim
  rw [tsum_mul_right, mul_comm] at heq
  exact heq

/-- Infinite-length ($L \to \infty$) limit of the $v$-fold iterated bilateral Bailey lemma on
$\mathbb{C}$ for $\lVert q \rVert < 1$, assuming boundedness of $\alpha$ and $F$. -/
theorem tsum_bilateral_bailey_iter_of_bounded {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : a ≤ 1)
    {v : ℕ} (hv : 0 < v) {α : ℤ → ℂ} {F : ℕ → ℂ} (h : IsBilateralBaileyPair q a α F)
    (hF : ∃ B : ℝ, ∀ r : ℕ, ‖F r‖ ≤ B) (hα : ∃ B : ℝ, ∀ j : ℤ, ‖α j‖ ≤ B) :
    ∑' n : Fin v → ℕ, bilateralBaileyIterInfTerm q a F hv n =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j)) :=
  tsum_bilateral_bailey_iter hq ha hv h
    (summable_norm_bilateralBaileyIterInfTerm_of_bounded hq a hv hF)
    (summable_norm_zpow_quad_mul_of_bounded hq ha hv hα)

/-- Additive-index ($L + j$) form of `QCalculus.tsum_bilateral_bailey_iter`. -/
theorem tsum_bilateral_bailey_iter_add {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : a ≤ 1)
    {v : ℕ} (hv : 0 < v) {β : ℤ → ℂ} {F : ℕ → ℂ}
    (h : ∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
      β j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j))
    (hF : Summable fun n : Fin v → ℕ ↦ ‖bilateralBaileyIterInfTerm q a F hv n‖)
    (hβ : Summable fun j : ℤ ↦ ‖β j * q ^ ((v : ℤ) * (j ^ 2 - (a : ℤ) * j))‖) :
    ∑' n : Fin v → ℕ, bilateralBaileyIterInfTerm q a F hv n =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, β j * q ^ ((v : ℤ) * (j ^ 2 - (a : ℤ) * j)) := by
  have hβ_neg : Summable fun j : ℤ ↦ ‖β (-j) * q ^ ((v : ℤ) * (j ^ 2 + (a : ℤ) * j))‖ := by
    rw [← (Equiv.neg ℤ).summable_iff]
    exact hβ.congr fun j ↦ by simp [mul_neg, sub_eq_add_neg]
  rw [tsum_bilateral_bailey_iter hq ha hv (IsBilateralBaileyPair.of_add h) hF hβ_neg]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun j ↦ by simp [mul_neg, sub_eq_add_neg]

/-- Additive-index ($L + j$) form of `QCalculus.tsum_bilateral_bailey_iter_of_bounded`. -/
theorem tsum_bilateral_bailey_iter_add_of_bounded {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : a ≤ 1)
    {v : ℕ} (hv : 0 < v) {β : ℤ → ℂ} {F : ℕ → ℂ}
    (h : ∀ L : ℕ, F L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + a),
      β j * QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j))
    (hF : ∃ B : ℝ, ∀ r : ℕ, ‖F r‖ ≤ B) (hβ : ∃ B : ℝ, ∀ j : ℤ, ‖β j‖ ≤ B) :
    ∑' n : Fin v → ℕ, bilateralBaileyIterInfTerm q a F hv n =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, β j * q ^ ((v : ℤ) * (j ^ 2 - (a : ℤ) * j)) := by
  have hβ_neg : ∃ B : ℝ, ∀ j : ℤ, ‖β (-j)‖ ≤ B := hβ.imp fun _ hB j ↦ hB (-j)
  have hsum : Summable fun j : ℤ ↦ ‖β j * q ^ ((v : ℤ) * (j ^ 2 - (a : ℤ) * j))‖ := by
    rw [← (Equiv.neg ℤ).summable_iff]
    exact (summable_norm_zpow_quad_mul_of_bounded hq ha hv hβ_neg).congr fun j ↦ by
      simp [mul_neg, sub_eq_add_neg]
  exact tsum_bilateral_bailey_iter_add hq ha hv h
    (summable_norm_bilateralBaileyIterInfTerm_of_bounded hq a hv hF) hsum

end AnalyticLimits

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Nontrivial positive witness for `IsBilateralBaileyPair` and `bilateralBaileyIterSum` at
$v = 1, 2$, $a = 0$, $L = 1$, and $q = 1 / 2 \in \mathbb{Q}$. -/
theorem bilateral_bailey_unit_witness :
    let F : ℕ → ℚ := fun L ↦ QAnalogue.qBinom (1 / 2 : ℚ) (2 * L) L
    IsBilateralBaileyPair (1 / 2 : ℚ) 0 (fun j ↦ if j = 0 then 1 else 0) F ∧
      bilateralBaileyIterSum (1 / 2 : ℚ) 0 F (by decide : 0 < 1) 1 = 3 / 2 ∧
      bilateralBaileyIterSum (1 / 2 : ℚ) 0 F (by decide : 0 < 2) 1 = 3 / 2 := by
  intro F
  have hpair : IsBilateralBaileyPair (1 / 2 : ℚ) 0 (fun j ↦ if j = 0 then 1 else 0) F := by
    rw [isBilateralBaileyPair_iff]
    intro L
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, one_mul, Nat.cast_zero, sub_zero]
      rw [show 2 * (L : ℤ) + 0 = ((2 * L : ℕ) : ℤ) by push_cast; ring, QAnalogue.zBinom_natCast]
    · exact fun _ _ hj ↦ by simp [hj]
    · exact fun h0 ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0
  have heval : ∀ {v : ℕ} (hv : 0 < v),
      bilateralBaileyIterSum (1 / 2 : ℚ) 0 F hv 1 = 3 / 2 := fun hv ↦ by
    rw [bilateral_bailey_iter QSeries.A2Bailey.rat_one_sub_half_pow_ne_zero
      (by decide : 0 ≤ 1) hpair hv 1, Finset.sum_eq_single 0]
    · simp only [↓reduceIte, sq, mul_zero, add_zero, zpow_zero, mul_one, one_mul, Nat.cast_zero,
        sub_zero]
      rw [show 2 * ((1 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by norm_num, QAnalogue.zBinom_natCast]
      norm_num [QAnalogue.qBinom_def]
    · exact fun _ _ hj ↦ by simp [hj]
    · exact fun h0 ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0
  exact ⟨hpair, heval (by decide : 0 < 1), heval (by decide : 0 < 2)⟩

/-- Sharpness counterexample showing that the hypothesis $a \le 1$ in `bilateral_bailey_step` and
`bilateral_bailey_iter` cannot be dropped: at $a = 2$, $L = 0$, $v = 1$, and $q = 1 / 2$, the pair
$(\mathbf{1}_{j = -1}, F)$ satisfies `IsBilateralBaileyPair` while the single-step identity fails
($3 / 2 \ne 3$). -/
theorem bilateral_bailey_iter_sharpness_two :
    ∃ (α : ℤ → ℚ) (F : ℕ → ℚ),
      IsBilateralBaileyPair (1 / 2 : ℚ) 2 α F ∧
      bilateralBaileyIterSum (1 / 2 : ℚ) 2 F (by decide : 0 < 1) 0 ≠
        ∑ j ∈ Finset.Icc (-(0 : ℤ) - 2) 0,
          α j * (1 / 2 : ℚ) ^ ((1 : ℤ) * (j ^ 2 + (2 : ℕ) * j)) *
            QAnalogue.zBinom (1 / 2 : ℚ) (2 * (0 : ℤ) + 2) ((0 : ℤ) - j) := by
  let α : ℤ → ℚ := fun j ↦ if j = -1 then 1 else 0
  let F : ℕ → ℚ := fun L ↦ ∑ j ∈ Finset.Icc (-(L : ℤ) - 2) L,
    α j * QAnalogue.zBinom (1 / 2 : ℚ) (2 * (L : ℤ) + 2) ((L : ℤ) - j)
  refine ⟨α, F, (isBilateralBaileyPair_iff _ _ _ _).mpr (fun _ ↦ by rfl), ?_⟩
  have hF0 : F 0 = 3 / 2 := by
    dsimp only [F]
    rw [Finset.sum_eq_single (-1)]
    · simp only [α, ↓reduceIte, one_mul, Nat.cast_zero, zero_sub, neg_neg]
      rw [show (2 : ℤ) * 0 + 2 = ((2 : ℕ) : ℤ) by norm_num,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, QAnalogue.zBinom_natCast]
      norm_num [QAnalogue.qBinom_def]
    · exact fun _ _ hj ↦ by simp [α, hj]
    · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
  have hlhs : bilateralBaileyIterSum (1 / 2 : ℚ) 2 F (by decide : 0 < 1) 0 = 3 / 2 := by
    rw [bilateralBaileyIterSum_one, bilateralBaileyBetaStep_apply]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, pow_zero, one_mul, Nat.cast_zero,
      sub_zero, QSeries.A2Bailey.invQPoch_zero, mul_one, Nat.cast_ofNat]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, QSeries.A2Bailey.invQPoch_natCast,
      mul_inv_cancel₀ (QSeries.A2Bailey.qPochhammer_self_ne_zero
        QSeries.A2Bailey.rat_one_sub_half_pow_ne_zero 2), one_mul, hF0]
  have hrhs :
      (∑ j ∈ Finset.Icc (-(0 : ℤ) - 2) 0,
        α j * (1 / 2 : ℚ) ^ ((1 : ℤ) * (j ^ 2 + (2 : ℕ) * j)) *
          QAnalogue.zBinom (1 / 2 : ℚ) (2 * (0 : ℤ) + 2) ((0 : ℤ) - j)) = 3 := by
    rw [Finset.sum_eq_single (-1)]
    · simp only [α, ↓reduceIte, one_mul, zero_sub, neg_neg]
      rw [show 2 * (0 : ℤ) + 2 = ((2 : ℕ) : ℤ) by norm_num,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, QAnalogue.zBinom_natCast]
      norm_num [QAnalogue.qBinom_def]
    · exact fun _ _ hj ↦ by simp [α, hj]
    · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end QCalculus
