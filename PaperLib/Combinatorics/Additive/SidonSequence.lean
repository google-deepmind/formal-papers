module

public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.NumberTheory.Harmonic.LogarithmicBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Positive Sidon Sequences, Reciprocal Sums, and Distinct Distance Constant Bounds

This module develops the theory of strictly increasing positive Sidon sequences ($B_2$-sequences)
in $\mathbb{N}$, their quadratic difference-counting and algebraic Erdős–Turán growth lower bounds,
the reciprocal sum `Nat.sidonRecipSum` and the distinct distance constant
`Nat.distinctDistanceConst`, Levine's exact hyperbolic-tangent upper bound via the Mittag-Leffler
expansion of $\tanh$, and finite-prefix piecewise-crossover and telescoping Erdős–Turán upper
bounds.

## Main declarations

* `Nat.IsPosSidonSeq`, `Nat.isPosSidonSeq_def`, `Nat.isPosSidonSeq_iff`,
  `Nat.isPosSidonSeq_iff_ordered_add_eq`: positive Sidon sequences in $\mathbb{N}$ and their
  ordered-sum characterization.
* `Nat.IsPosSidonSeq.pos`, `Nat.IsPosSidonSeq.cast_pos`, `Nat.IsPosSidonSeq.strictMono`,
  `Nat.IsPosSidonSeq.isAddSidon_range`, `Nat.IsPosSidonSeq.ordered_add_eq`,
  `Nat.IsPosSidonSeq.isAddSidon_image_range`, `Nat.IsPosSidonSeq.sub_eq_sub_iff_of_le`,
  `Nat.IsPosSidonSeq.injOn_sub_strictLowerPairs`: structural projections and pairwise difference
  distinctness on strict lower-triangular index pairs.
* `Nat.isPosSidonSeq_four_pow`, `Nat.exists_isPosSidonSeq`, `Nat.not_isPosSidonSeq_succ`,
  `Nat.exists_not_isPosSidonSeq`: explicit non-vacuity and non-tautology witnesses on $\mathbb{N}$.
* `StrictMono.add_sub_le`, `StrictMono.cast_add_sub_le`,
  `Nat.IsPosSidonSeq.one_add_mul_succ_div_two_le`,
  `Nat.IsPosSidonSeq.one_add_mul_succ_div_two_le_cast`,
  `Nat.IsPosSidonSeq.mul_pred_div_two_lt_cast`,
  `Nat.IsPosSidonSeq.erdos_turan_mul_le`,
  `Nat.IsPosSidonSeq.erdos_turan_quadratic_le_cast`: linear, quadratic, and algebraic Erdős–Turán
  growth bounds for positive Sidon sequences.
* `Nat.IsPosSidonSeq.summable_one_div`, `Nat.sidonRecipSum`, `Nat.sidonRecipSum_def`,
  `Nat.distinctDistanceConst`, `Nat.distinctDistanceConst_def`,
  `Nat.image_sidonRecipSum_nonempty`, `Nat.bddAbove_image_sidonRecipSum`,
  `Nat.IsPosSidonSeq.sidonRecipSum_le_distinctDistanceConst`: reciprocal sum, supremum constant,
  nonemptiness, and upper boundedness.
* `Nat.distinctDistanceConst_le_tsum_one_div_quadratic`,
  `Nat.hasSum_one_div_one_add_mul_succ_div_two`, `Nat.tsum_one_div_one_add_mul_succ_div_two`,
  `Nat.distinctDistanceConst_le_tanh_bound`, `Nat.two_mul_pi_div_sqrt_seven_mul_tanh_lt`,
  `Nat.distinctDistanceConst_lt`: Levine's exact evaluation
  $\sum_{n=0}^\infty \frac{1}{1 + n(n+1)/2} =
  \frac{2\pi}{\sqrt{7}}\tanh\bigl(\frac{\sqrt{7}\pi}{2}\bigr)$
  and the numerical bound $\mathrm{DDC} < 2.37366$.
* `Nat.IsPosSidonSeq.sum_range_lt_sidonRecipSum`, `Nat.summable_one_div_max_pred`,
  `Nat.summable_one_div_max_succ`,
  `Nat.IsPosSidonSeq.sidonRecipSum_lt_sum_range_add_tsum_max_pred`,
  `Nat.IsPosSidonSeq.sidonRecipSum_lt_sum_range_add_tsum_max_succ`,
  `Nat.IsPosSidonSeq.sidonRecipSum_lt_crossover`: prefix truncation, literal and sharp max-tail
  bounds, and quadratic crossover bound.
* `Nat.hasSum_one_div_nat_add_mul_sub`,
  `Nat.IsPosSidonSeq.sidonRecipSum_lt_crossover_erdosTuran`,
  `Nat.IsPosSidonSeq.sidonRecipSum_lt_crossover_erdosTuran_rational`: telescoping shifted-difference
  series, Erdős–Turán crossover upper bound, and purely rational upper bound.

## References

* Raffaele Salvia, *A New Lower Bound for the Distinct Distance Constant*, arXiv:1412.7157
  (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset

/-! ### Linear Growth for Strictly Increasing Natural-Number Sequences -/

/-- A strictly increasing sequence `a : ℕ → ℕ` grows by at least `i - j` between indices `j ≤ i`. -/
theorem StrictMono.add_sub_le {a : ℕ → ℕ} (ha : StrictMono a) {j i : ℕ} (hji : j ≤ i) :
    a j + (i - j) ≤ a i := by
  have h := ha.add_le_nat (i - j) j; rw [Nat.sub_add_cancel hji, add_comm] at h; exact h

/-- Real-cast version of `StrictMono.add_sub_le`: for strictly increasing `a : ℕ → ℕ` and `j ≤ i`,
`(a j : ℝ) + (i : ℝ) - (j : ℝ) ≤ (a i : ℝ)`. -/
theorem StrictMono.cast_add_sub_le {a : ℕ → ℕ} (ha : StrictMono a) {j i : ℕ} (hji : j ≤ i) :
    (a j : ℝ) + (i : ℝ) - (j : ℝ) ≤ (a i : ℝ) := by
  have hcast : ((a j + (i - j) : ℕ) : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha.add_sub_le hji
  rw [Nat.cast_add, Nat.cast_sub hji] at hcast; linarith

namespace Nat

/-! ### Positive Sidon Sequences and Difference Distinctness -/

/-- A sequence `a : ℕ → ℕ` is a *positive Sidon sequence* if every term is positive, `a` is
strictly increasing, and its range is an additive Sidon set in `ℕ`. -/
def IsPosSidonSeq (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ StrictMono a ∧ Set.IsAddSidon (Set.range a)

/-- Definitional equality unfolding `Nat.IsPosSidonSeq`. -/
theorem isPosSidonSeq_def (a : ℕ → ℕ) :
    IsPosSidonSeq a = ((∀ n, 0 < a n) ∧ StrictMono a ∧ Set.IsAddSidon (Set.range a)) := rfl

/-- Logical characterization unfolding `Nat.IsPosSidonSeq`. -/
@[simp, grind =]
theorem isPosSidonSeq_iff {a : ℕ → ℕ} :
    IsPosSidonSeq a ↔ (∀ n, 0 < a n) ∧ StrictMono a ∧ Set.IsAddSidon (Set.range a) := Iff.rfl

/-- A sequence `a : ℕ → ℕ` is a positive Sidon sequence if and only if it is positive, strictly
increasing, and satisfies ordered uniqueness of pairwise sums: `i ≤ j`, `k ≤ l`, and
`a i + a j = a k + a l` imply `i = k ∧ j = l`. -/
theorem isPosSidonSeq_iff_ordered_add_eq {a : ℕ → ℕ} :
    IsPosSidonSeq a ↔
      (∀ n, 0 < a n) ∧ StrictMono a ∧
        ∀ i j k l, i ≤ j → k ≤ l → a i + a j = a k + a l → i = k ∧ j = l := by
  refine ⟨fun ⟨hpos, hmono, hsid⟩ ↦ ⟨hpos, hmono, fun i j k l hij hkl heq ↦ ?_⟩,
    fun ⟨hpos, hmono, hord⟩ ↦ ⟨hpos, hmono, ?_⟩⟩
  · rcases hsid ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ ⟨l, rfl⟩ heq with ⟨hik, hjl⟩ | ⟨hil, hjk⟩
    · exact ⟨hmono.injective hik, hmono.injective hjl⟩
    · have := hmono.injective hil; have := hmono.injective hjk; omega
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ heq
    rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
    · obtain ⟨rfl, rfl⟩ := hord i j k l hij hkl heq; exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hord i j l k hij hlk (heq.trans (add_comm _ _)); exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hord j i k l hji hkl ((add_comm _ _).trans heq); exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hord j i l k hji hlk ((add_comm _ _).trans (heq.trans (add_comm _ _)))
      exact Or.inl ⟨rfl, rfl⟩

section Basic

variable {a : ℕ → ℕ}

/-- Every term of a positive Sidon sequence is strictly positive. -/
theorem IsPosSidonSeq.pos (ha : IsPosSidonSeq a) (n : ℕ) : 0 < a n := ha.1 n

/-- Every term of a positive Sidon sequence is strictly positive as a real number. -/
theorem IsPosSidonSeq.cast_pos (ha : IsPosSidonSeq a) (n : ℕ) : (0 : ℝ) < (a n : ℝ) :=
  Nat.cast_pos.mpr (ha.pos n)

/-- Every positive Sidon sequence is strictly increasing. -/
theorem IsPosSidonSeq.strictMono (ha : IsPosSidonSeq a) : StrictMono a := ha.2.1

/-- The range of a positive Sidon sequence is an additive Sidon set in `ℕ`. -/
theorem IsPosSidonSeq.isAddSidon_range (ha : IsPosSidonSeq a) : Set.IsAddSidon (Set.range a) :=
  ha.2.2

/-- Ordered uniqueness of pairwise sums in a positive Sidon sequence. -/
theorem IsPosSidonSeq.ordered_add_eq (ha : IsPosSidonSeq a) {i j k l : ℕ}
    (hij : i ≤ j) (hkl : k ≤ l) (h : a i + a j = a k + a l) : i = k ∧ j = l :=
  (isPosSidonSeq_iff_ordered_add_eq.mp ha).2.2 i j k l hij hkl h

/-- Every finite initial image `(Finset.range n).image a` of a positive Sidon sequence is an
additive Sidon set in `ℕ`. -/
theorem IsPosSidonSeq.isAddSidon_image_range (ha : IsPosSidonSeq a) (n : ℕ) :
    Set.IsAddSidon (((Finset.range n).image a : Finset ℕ) : Set ℕ) :=
  ha.isAddSidon_range.mono fun _ hx ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hx; rcases hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩

/-- For ordered index pairs `j ≤ i` and `l ≤ k` in a positive Sidon sequence,
`a i - a j = a k - a l` holds if and only if either `(i, j) = (k, l)` or both differences vanish
(`i = j ∧ k = l`). -/
theorem IsPosSidonSeq.sub_eq_sub_iff_of_le (ha : IsPosSidonSeq a) {i j k l : ℕ}
    (hji : j ≤ i) (hlk : l ≤ k) :
    a i - a j = a k - a l ↔ (i = k ∧ j = l) ∨ (i = j ∧ k = l) := by
  refine ⟨fun hsub ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  rcases eq_or_lt_of_le hji with rfl | hlt
  · rw [Nat.sub_self] at hsub
    have hkl : a k ≤ a l := Nat.sub_eq_zero_iff_le.mp hsub.symm
    exact Or.inr ⟨rfl, le_antisymm (ha.strictMono.le_iff_le.mp hkl) hlk⟩
  · have hij_lt : a j < a i := ha.strictMono hlt
    have hlk_le : a l ≤ a k := ha.strictMono.monotone hlk
    have hadd : a i + a l = a k + a j := by omega
    rcases ha.isAddSidon_range ⟨i, rfl⟩ ⟨l, rfl⟩ ⟨k, rfl⟩ ⟨j, rfl⟩ hadd with
      ⟨hik, hlj⟩ | ⟨hij, _⟩
    · exact Or.inl ⟨ha.strictMono.injective hik, (ha.strictMono.injective hlj).symm⟩
    · exact (hij_lt.ne' hij).elim

/-- The positive differences `(i, j) ↦ a i - a j` of a positive Sidon sequence are injective on the
strict lower-triangular index pairs `{(i, j) | j < i}`. -/
theorem IsPosSidonSeq.injOn_sub_strictLowerPairs (ha : IsPosSidonSeq a) :
    Set.InjOn (fun p : ℕ × ℕ ↦ a p.1 - a p.2) {p : ℕ × ℕ | p.2 < p.1} := by
  rintro ⟨i, j⟩ hji ⟨k, l⟩ hlk hsub
  simp only [Set.mem_ofPred_eq] at hji hlk
  rcases (ha.sub_eq_sub_iff_of_le hji.le hlk.le).mp hsub with ⟨rfl, rfl⟩ | ⟨hij, _⟩
  · rfl
  · omega

end Basic

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- The geometric sequence `n ↦ 4 ^ n` is a positive Sidon sequence. -/
theorem isPosSidonSeq_four_pow : IsPosSidonSeq (fun n ↦ 4 ^ n) := by
  rw [isPosSidonSeq_iff_ordered_add_eq]
  have hmono : StrictMono (fun n : ℕ ↦ 4 ^ n) :=
    fun _ _ h ↦ Nat.pow_lt_pow_right (by decide) h
  refine ⟨fun n ↦ pow_pos (by decide) n, hmono, fun i j k l hij hkl heq ↦ ?_⟩
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · have h1 := hmono.monotone hij; have h2 := hmono.monotone hjl
    have h3 : 0 < 4 ^ k := pow_pos (by decide) k
    have h4 : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ, mul_comm]
    omega
  · exact ⟨hmono.injective (Nat.add_right_cancel heq), rfl⟩
  · have h1 := hmono.monotone hkl; have h2 := hmono.monotone hlj
    have h3 : 0 < 4 ^ i := pow_pos (by decide) i
    have h4 : 4 ^ (l + 1) = 4 * 4 ^ l := by rw [pow_succ, mul_comm]
    omega

/-- Non-vacuity witness: there exists a positive Sidon sequence in `ℕ`. -/
theorem exists_isPosSidonSeq : ∃ a : ℕ → ℕ, IsPosSidonSeq a :=
  ⟨fun n ↦ 4 ^ n, isPosSidonSeq_four_pow⟩

/-- The consecutive positive integer sequence `n ↦ n + 1` is not a positive Sidon sequence. -/
theorem not_isPosSidonSeq_succ : ¬ IsPosSidonSeq (fun n ↦ n + 1) := by
  intro h
  have ⟨h01, _⟩ := h.ordered_add_eq (i := 0) (j := 2) (k := 1) (l := 1)
    (by decide) (by decide) (by decide)
  omega

/-- Non-tautology witness: there exists a sequence `ℕ → ℕ` that is not a positive Sidon sequence. -/
theorem exists_not_isPosSidonSeq : ∃ a : ℕ → ℕ, ¬ IsPosSidonSeq a :=
  ⟨fun n ↦ n + 1, not_isPosSidonSeq_succ⟩

/-! ### Quadratic and Algebraic Erdős–Turán Growth Bounds -/

section Growth

variable {a : ℕ → ℕ}

private lemma card_strictLowerPairs (n : ℕ) :
    #((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.2 < p.1) =
      n * (n + 1) / 2 := by
  rw [Finset.card_filter, Finset.sum_product]
  have hrow : ∀ i ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (n + 1), if j < i then 1 else 0) = i := fun i hi ↦ by
    rw [← Finset.card_filter]
    have hfilt : (Finset.range (n + 1)).filter (· < i) = Finset.range i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    rw [hfilt, Finset.card_range]
  rw [Finset.sum_congr rfl hrow, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- Quadratic difference-counting lower bound for a positive Sidon sequence:
`1 + n * (n + 1) / 2 ≤ a n` for every `n : ℕ`. -/
theorem IsPosSidonSeq.one_add_mul_succ_div_two_le (ha : IsPosSidonSeq a) (n : ℕ) :
    1 + n * (n + 1) / 2 ≤ a n := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.2 < p.1
  let f : ℕ × ℕ → ℕ := fun p ↦ a p.1 - a p.2
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := ha.injOn_sub_strictLowerPairs.mono fun p hp ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hp; exact hp.2
  have hsub : S.image f ⊆ Finset.Ico 1 (a n) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨i, j⟩, hp, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hji : a j < a i := ha.strictMono hp.2
    have hin : a i ≤ a n := ha.strictMono.monotone (by omega)
    have hj_pos : 1 ≤ a j := ha.pos j
    rw [Finset.mem_Ico]; dsimp only [f]; omega
  have hcard : n * (n + 1) / 2 ≤ a n - 1 := by
    calc
      n * (n + 1) / 2 = #S := (card_strictLowerPairs n).symm
      _ = #(S.image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.Ico 1 (a n)) := Finset.card_le_card hsub
      _ = a n - 1 := Nat.card_Ico 1 (a n)
  have han : 1 ≤ a n := ha.pos n
  omega

/-- Real-cast quadratic lower bound for a positive Sidon sequence:
`1 + n * (n + 1) / 2 ≤ a n` for every `n : ℕ`. -/
theorem IsPosSidonSeq.one_add_mul_succ_div_two_le_cast (ha : IsPosSidonSeq a) (n : ℕ) :
    1 + (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (a n : ℝ) := by
  have heven : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hcast : ((1 + n * (n + 1) / 2 : ℕ) : ℝ) ≤ (a n : ℝ) := by
    exact_mod_cast ha.one_add_mul_succ_div_two_le n
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_div heven (by norm_num)] at hcast
  push_cast at hcast; exact hcast

/-- One-indexed strict quadratic lower bound for a positive Sidon sequence:
for every `i ≥ 1`, `i * (i - 1) / 2 < a (i - 1)`. -/
theorem IsPosSidonSeq.mul_pred_div_two_lt_cast (ha : IsPosSidonSeq a) {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) * ((i : ℝ) - 1) / 2 < (a (i - 1) : ℝ) := by
  have h := ha.one_add_mul_succ_div_two_le_cast (i - 1)
  rw [Nat.cast_sub hi, Nat.cast_one] at h; linarith

private lemma IsPosSidonSeq.erdos_turan_mul_lt (ha : IsPosSidonSeq a) {r : ℕ} (hr : 1 ≤ r)
    (n : ℕ) : r * (n + 1) ^ 2 < (r + 1) * (a n + r * (n + 1)) := by
  let A : Finset ℕ := (Finset.range (n + 1)).image a
  have hAN : A ⊆ Finset.range (a n + 1) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    exact Nat.lt_succ_of_le (ha.strictMono.monotone (by omega))
  have hcard : #A = n + 1 := by
    rw [Finset.card_image_of_injective _ ha.strictMono.injective, Finset.card_range]
  have het := Finset.mul_card_sq_le_erdos_turan (Nat.mul_pos hr (Nat.succ_pos n)) hAN
    (ha.isAddSidon_image_range (n + 1))
  rw [hcard, show a n + 1 + r * (n + 1) - 1 = a n + r * (n + 1) by omega] at het
  have hAm : n + 1 + r * (n + 1) - 1 < (r + 1) * (n + 1) := by
    have hmul : n + 1 + r * (n + 1) = (r + 1) * (n + 1) := by ring
    have hpos : 0 < (r + 1) * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
    omega
  have hlt : (n + 1) * (r * (n + 1) ^ 2) < (n + 1) * ((r + 1) * (a n + r * (n + 1))) := by
    calc
      (n + 1) * (r * (n + 1) ^ 2) = r * (n + 1) * (n + 1) ^ 2 := by ring
      _ ≤ (a n + r * (n + 1)) * (n + 1 + r * (n + 1) - 1) := het
      _ < (a n + r * (n + 1)) * ((r + 1) * (n + 1)) :=
        Nat.mul_lt_mul_of_pos_left hAm (Nat.add_pos_left (ha.pos n) _)
      _ = (n + 1) * ((r + 1) * (a n + r * (n + 1))) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Algebraic Erdős–Turán growth inequality for a positive Sidon sequence: for every `r ≥ 1` and
every `n : ℕ`, `r * (n + 1) ^ 2 ≤ (r + 1) * (a n + r * (n + 1))`. -/
theorem IsPosSidonSeq.erdos_turan_mul_le (ha : IsPosSidonSeq a) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    r * (n + 1) ^ 2 ≤ (r + 1) * (a n + r * (n + 1)) :=
  (ha.erdos_turan_mul_lt hr n).le

private lemma IsPosSidonSeq.erdos_turan_quadratic_lt_cast (ha : IsPosSidonSeq a) {r : ℕ}
    (hr : 1 ≤ r) {n : ℕ} (hn : r + 1 ≤ n) :
    ((r : ℝ) / ((r : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) *
      (((n + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) < (a n : ℝ) := by
  have hlt := ha.erdos_turan_mul_lt hr n
  have hsub_nat : r * (n + 1) * ((n + 1) - (r + 1)) < (r + 1) * a n := by
    have hsplit : r * (n + 1) * ((n + 1) - (r + 1)) + (r + 1) * (r * (n + 1)) =
        r * (n + 1) ^ 2 := by
      calc
        r * (n + 1) * ((n + 1) - (r + 1)) + (r + 1) * (r * (n + 1))
          = r * (n + 1) * ((n + 1) - (r + 1) + (r + 1)) := by ring
        _ = r * (n + 1) * (n + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = r * (n + 1) ^ 2 := by ring
    have hrhs : (r + 1) * (a n + r * (n + 1)) = (r + 1) * a n + (r + 1) * (r * (n + 1)) := by ring
    omega
  have hcast : ((r * (n + 1) * ((n + 1) - (r + 1)) : ℕ) : ℝ) < (((r + 1) * a n : ℕ) : ℝ) := by
    exact_mod_cast hsub_nat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : r + 1 ≤ n + 1)] at hcast
  push_cast at hcast ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
  linarith

/-- Real-cast Erdős–Turán quadratic lower bound for a positive Sidon sequence: for `r ≥ 1` and
`r + 1 ≤ n`, `(r / (r + 1)) * (n + 1) * ((n + 1) - (r + 1)) ≤ a n`. -/
theorem IsPosSidonSeq.erdos_turan_quadratic_le_cast (ha : IsPosSidonSeq a) {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} (hn : r + 1 ≤ n) :
    ((r : ℝ) / ((r : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) *
      (((n + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) ≤ (a n : ℝ) :=
  (ha.erdos_turan_quadratic_lt_cast hr hn).le

end Growth

/-! ### Reciprocal Sum, Distinct Distance Constant, and Levine's Upper Bound -/

/-- Exact evaluation of Levine's quadratic reciprocal series via the Mittag-Leffler partial-fraction
expansion of $\tanh$:
$\sum_{n=0}^\infty \frac{1}{1 + n(n+1)/2} =
\frac{2\pi}{\sqrt{7}}\tanh\bigl(\frac{\sqrt{7}\pi}{2}\bigr)$. -/
theorem hasSum_one_div_one_add_mul_succ_div_two :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ) * ((n : ℝ) + 1) / 2))
      ((2 * Real.pi / Real.sqrt 7) * Real.tanh (Real.sqrt 7 * Real.pi / 2)) := by
  have hsqrt_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hbase := (TauCeti.hasSum_pi_div_two_mul_tanh (Real.sqrt 7)).mul_left (4 / Real.sqrt 7)
  have hfun : (fun n : ℕ ↦ (4 / Real.sqrt 7) *
      (2 * Real.sqrt 7 / (Real.sqrt 7 ^ 2 + (2 * (n : ℝ) + 1) ^ 2))) =
      fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ) * ((n : ℝ) + 1) / 2) := by
    ext n
    rw [Real.sq_sqrt (by norm_num)]
    have hden_pos : (0 : ℝ) < 1 + (n : ℝ) * ((n : ℝ) + 1) / 2 := by positivity
    rw [show (7 : ℝ) + (2 * (n : ℝ) + 1) ^ 2 = 8 * (1 + (n : ℝ) * ((n : ℝ) + 1) / 2) by ring]
    field_simp [hsqrt_pos.ne', hden_pos.ne']; ring
  have hval : (4 / Real.sqrt 7) * (Real.pi / 2 * Real.tanh (Real.pi * Real.sqrt 7 / 2)) =
      (2 * Real.pi / Real.sqrt 7) * Real.tanh (Real.sqrt 7 * Real.pi / 2) := by
    rw [mul_comm Real.pi (Real.sqrt 7)]; field_simp [hsqrt_pos.ne']; ring
  rwa [hfun, hval] at hbase

/-- Exact `tsum` evaluation of Levine's quadratic reciprocal series. -/
theorem tsum_one_div_one_add_mul_succ_div_two :
    (∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ) * ((n : ℝ) + 1) / 2)) =
      (2 * Real.pi / Real.sqrt 7) * Real.tanh (Real.sqrt 7 * Real.pi / 2) :=
  hasSum_one_div_one_add_mul_succ_div_two.tsum_eq

/-- The reciprocal series `∑' n, 1 / a n` of any positive Sidon sequence is summable. -/
theorem IsPosSidonSeq.summable_one_div {a : ℕ → ℕ} (ha : IsPosSidonSeq a) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ one_div_le_one_div_of_le (by positivity) (ha.one_add_mul_succ_div_two_le_cast n))
    hasSum_one_div_one_add_mul_succ_div_two.summable

/-- The reciprocal sum $\sum_{n=0}^\infty \frac{1}{a_n}$ of a sequence `a : ℕ → ℕ`. -/
noncomputable def sidonRecipSum (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (a n : ℝ)

/-- Definitional equality unfolding `Nat.sidonRecipSum`. -/
theorem sidonRecipSum_def (a : ℕ → ℕ) :
    sidonRecipSum a = ∑' n : ℕ, (1 : ℝ) / (a n : ℝ) := rfl

/-- The distinct distance constant (Erdős–Levine Sidon reciprocal constant), defined as the
supremum of reciprocal sums $\sum_{n=0}^\infty \frac{1}{a_n}$ over all positive Sidon sequences. -/
noncomputable def distinctDistanceConst : ℝ :=
  sSup (sidonRecipSum '' {a : ℕ → ℕ | IsPosSidonSeq a})

/-- Definitional equality unfolding `Nat.distinctDistanceConst`. -/
theorem distinctDistanceConst_def :
    distinctDistanceConst = sSup (sidonRecipSum '' {a : ℕ → ℕ | IsPosSidonSeq a}) := rfl

/-- The set of reciprocal sums of positive Sidon sequences is nonempty. -/
theorem image_sidonRecipSum_nonempty :
    (sidonRecipSum '' {a : ℕ → ℕ | IsPosSidonSeq a}).Nonempty :=
  ⟨sidonRecipSum (fun n ↦ 4 ^ n), fun n ↦ 4 ^ n, isPosSidonSeq_four_pow, rfl⟩

private lemma IsPosSidonSeq.sidonRecipSum_le_tsum_one_div_quadratic {a : ℕ → ℕ}
    (ha : IsPosSidonSeq a) :
    sidonRecipSum a ≤ ∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ) * ((n : ℝ) + 1) / 2) :=
  ha.summable_one_div.tsum_le_tsum
    (fun n ↦ one_div_le_one_div_of_le (by positivity) (ha.one_add_mul_succ_div_two_le_cast n))
    hasSum_one_div_one_add_mul_succ_div_two.summable

/-- The set of reciprocal sums of positive Sidon sequences is bounded above. -/
theorem bddAbove_image_sidonRecipSum :
    BddAbove (sidonRecipSum '' {a : ℕ → ℕ | IsPosSidonSeq a}) :=
  ⟨∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ) * ((n : ℝ) + 1) / 2),
    by rintro _ ⟨_, ha, rfl⟩; exact ha.sidonRecipSum_le_tsum_one_div_quadratic⟩

/-- The reciprocal sum of every positive Sidon sequence is at most `Nat.distinctDistanceConst`. -/
theorem IsPosSidonSeq.sidonRecipSum_le_distinctDistanceConst {a : ℕ → ℕ} (ha : IsPosSidonSeq a) :
    sidonRecipSum a ≤ distinctDistanceConst :=
  le_csSup bddAbove_image_sidonRecipSum ⟨a, ha, rfl⟩

/-- The distinct distance constant is bounded above by Levine's quadratic reciprocal series. -/
theorem distinctDistanceConst_le_tsum_one_div_quadratic :
    distinctDistanceConst ≤ ∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ) * ((n : ℝ) + 1) / 2) :=
  csSup_le image_sidonRecipSum_nonempty
    (by rintro _ ⟨_, ha, rfl⟩; exact ha.sidonRecipSum_le_tsum_one_div_quadratic)

/-- Levine's exact closed-form upper bound on the distinct distance constant. -/
theorem distinctDistanceConst_le_tanh_bound :
    distinctDistanceConst ≤
      (2 * Real.pi / Real.sqrt 7) * Real.tanh (Real.sqrt 7 * Real.pi / 2) :=
  distinctDistanceConst_le_tsum_one_div_quadratic.trans_eq tsum_one_div_one_add_mul_succ_div_two

private lemma tanh_eq_one_sub_two_div_exp_two_mul_add_one (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, two_mul, Real.exp_add, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hden1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have hden2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  field_simp [hpos.ne', hden1, hden2]; ring

/-- Explicit numerical upper bound on Levine's constant:
`(2 * π / √7) * tanh (√7 * π / 2) < 2.37366`. -/
theorem two_mul_pi_div_sqrt_seven_mul_tanh_lt :
    (2 * Real.pi / Real.sqrt 7) * Real.tanh (Real.sqrt 7 * Real.pi / 2) <
      (237366 : ℝ) / 100000 := by
  have hsqrt_lo : (26457513 : ℝ) / 10000000 < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 7 < (264576 : ℝ) / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_hi : Real.pi < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  have hprod_hi : Real.sqrt 7 * Real.pi < (8312 : ℝ) / 1000 :=
    (show Real.sqrt 7 * Real.pi < ((264576 : ℝ) / 100000) * ((3141593 : ℝ) / 1000000) by gcongr)
      |>.trans (by norm_num)
  have hexp8 : Real.exp 8 < (298104 : ℝ) / 100 := by
    have h1 : Real.exp 1 < (271829 : ℝ) / 100000 := by linarith [Real.exp_one_lt_d9]
    rw [show Real.exp 8 = (Real.exp 1) ^ 8 by rw [← Real.exp_natCast_mul]; norm_num]
    exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)).trans (by norm_num)
  have hexp_frac : Real.exp ((39 : ℝ) / 125) < (13662 : ℝ) / 10000 := by
    have hb := Real.exp_bound' (x := (39 : ℝ) / 125) (by norm_num) (by norm_num)
      (n := 5) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb; linarith
  have hexp_hi : Real.exp (Real.sqrt 7 * Real.pi) < 4075 := by
    calc
      Real.exp (Real.sqrt 7 * Real.pi) < Real.exp ((8312 : ℝ) / 1000) :=
        Real.exp_lt_exp.mpr hprod_hi
      _ = Real.exp 8 * Real.exp ((39 : ℝ) / 125) := by
        rw [show (8312 : ℝ) / 1000 = 8 + (39 : ℝ) / 125 by norm_num, Real.exp_add]
      _ < ((298104 : ℝ) / 100) * ((13662 : ℝ) / 10000) := by gcongr
      _ < 4075 := by norm_num
  have htanh_hi : Real.tanh (Real.sqrt 7 * Real.pi / 2) < (4074 : ℝ) / 4076 := by
    rw [tanh_eq_one_sub_two_div_exp_two_mul_add_one,
      show 2 * (Real.sqrt 7 * Real.pi / 2) = Real.sqrt 7 * Real.pi by ring]
    have hdiv : (2 : ℝ) / 4076 < 2 / (Real.exp (Real.sqrt 7 * Real.pi) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hfac_hi : 2 * Real.pi / Real.sqrt 7 <
      2 * ((3141593 : ℝ) / 1000000) / ((26457513 : ℝ) / 10000000) := by gcongr
  have htanh_pos : 0 < Real.tanh (Real.sqrt 7 * Real.pi / 2) := by
    rw [tanh_eq_one_sub_two_div_exp_two_mul_add_one]
    have hgt1 : 1 < Real.exp (2 * (Real.sqrt 7 * Real.pi / 2)) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    have hdiv : 2 / (Real.exp (2 * (Real.sqrt 7 * Real.pi / 2)) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  calc
    (2 * Real.pi / Real.sqrt 7) * Real.tanh (Real.sqrt 7 * Real.pi / 2)
      < (2 * ((3141593 : ℝ) / 1000000) / ((26457513 : ℝ) / 10000000)) * ((4074 : ℝ) / 4076) := by
        gcongr
    _ < (237366 : ℝ) / 100000 := by norm_num

/-- Levine's numerical upper bound on the distinct distance constant:
`Nat.distinctDistanceConst < 2.37366`. -/
theorem distinctDistanceConst_lt : distinctDistanceConst < (237366 : ℝ) / 100000 :=
  distinctDistanceConst_le_tanh_bound.trans_lt two_mul_pi_div_sqrt_seven_mul_tanh_lt

/-! ### Prefix-Tail, Piecewise Crossover, and Telescoping Erdős–Turán Bounds -/

/-- Every finite prefix reciprocal sum of a positive Sidon sequence is strictly less than its full
reciprocal sum. -/
theorem IsPosSidonSeq.sum_range_lt_sidonRecipSum {a : ℕ → ℕ} (ha : IsPosSidonSeq a) (k : ℕ) :
    (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) < sidonRecipSum a := by
  rw [sidonRecipSum_def, ← ha.summable_one_div.sum_add_tsum_nat_add k]
  have htail_summable : Summable (fun n : ℕ ↦ (1 : ℝ) / (a (n + k) : ℝ)) :=
    (summable_nat_add_iff k).mpr ha.summable_one_div
  have h0_pos : (0 : ℝ) < (1 : ℝ) / (a (0 + k) : ℝ) := by
    have := ha.cast_pos (0 + k); positivity
  have h0_le : (1 : ℝ) / (a (0 + k) : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / (a (n + k) : ℝ) :=
    htail_summable.le_tsum 0 (fun n _ ↦ by positivity)
  linarith

private def natGeEquiv (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun m := ⟨m + k, Nat.le_add_left k m⟩
  invFun n := (n : ℕ) - k
  left_inv m := Nat.add_sub_cancel m k
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.property)

private lemma summable_one_div_max_nat (c : ℝ) (k : ℕ) :
    Summable (fun n : ℕ ↦
      (1 : ℝ) / max (c + (n : ℝ) - (k : ℝ)) ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
  rw [← summable_nat_add_iff 2]
  have hpos : ∀ m : ℕ, (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 := fun m ↦ by
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    nlinarith
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    (Real.summable_two_div_nat_add_mul_sub_one (M := 2) le_rfl)
  · have hmax : (0 : ℝ) < max (c + ((m + 2 : ℕ) : ℝ) - (k : ℝ))
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2) :=
      lt_of_lt_of_le (hpos m) (le_max_right _ _)
    positivity
  · have hstep := one_div_le_one_div_of_le (hpos m)
      (le_max_right (c + ((m + 2 : ℕ) : ℝ) - (k : ℝ))
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2))
    have heq : (1 : ℝ) / (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2) =
        (2 : ℝ) / (((m + 2 : ℕ) : ℝ) * ((m + 2 - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m + 2), Nat.cast_one, one_div_div]
    rwa [heq] at hstep

/-- Summability of the literal $n \ge k$ max-tail reciprocal series. -/
theorem summable_one_div_max_pred (c : ℝ) (k : ℕ) :
    Summable (fun n : {n : ℕ // k ≤ n} ↦
      (1 : ℝ) / max (c + ((n : ℕ) : ℝ) - (k : ℝ))
        (((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) - 1) / 2)) :=
  (summable_one_div_max_nat c k).subtype _

/-- Summability of the sharp $n \ge k + 1$ max-tail reciprocal series. -/
theorem summable_one_div_max_succ (c : ℝ) (k : ℕ) :
    Summable (fun n : {n : ℕ // k + 1 ≤ n} ↦
      (1 : ℝ) / max (c + ((n : ℕ) : ℝ) - (k : ℝ))
        (((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) - 1) / 2)) :=
  (summable_one_div_max_nat c k).subtype _

private lemma IsPosSidonSeq.linear_le_cast_pred {a : ℕ → ℕ} (ha : IsPosSidonSeq a)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ) ≤ (a (n - 1) : ℝ) := by
  have h := ha.strictMono.cast_add_sub_le (j := k - 1) (i := n - 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hk, Nat.cast_one] at h; linarith

/-- Sharp $n \ge k + 1$ max-tail upper bound on the reciprocal sum of a positive Sidon sequence. -/
theorem IsPosSidonSeq.sidonRecipSum_lt_sum_range_add_tsum_max_succ {a : ℕ → ℕ}
    (ha : IsPosSidonSeq a) {k : ℕ} (hk : 1 ≤ k) :
    sidonRecipSum a < (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) +
      ∑' n : {n : ℕ // k + 1 ≤ n},
        (1 : ℝ) / max ((a (k - 1) : ℝ) + ((n : ℕ) : ℝ) - (k : ℝ))
          (((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) - 1) / 2) := by
  rw [sidonRecipSum_def, ← ha.summable_one_div.sum_add_tsum_nat_add k]
  gcongr
  have hreindex : (∑' m : ℕ, (1 : ℝ) / (a (m + k) : ℝ)) =
      ∑' n : {n : ℕ // k + 1 ≤ n}, (1 : ℝ) / (a ((n : ℕ) - 1) : ℝ) := by
    rw [← (natGeEquiv (k + 1)).tsum_eq]; rfl
  rw [hreindex]
  have hsum_lhs : Summable (fun n : {n : ℕ // k + 1 ≤ n} ↦ (1 : ℝ) / (a ((n : ℕ) - 1) : ℝ)) := by
    rw [← (natGeEquiv (k + 1)).summable_iff]
    exact (summable_nat_add_iff k).mpr ha.summable_one_div
  have hle : ∀ n : {n : ℕ // k + 1 ≤ n},
      (1 : ℝ) / (a ((n : ℕ) - 1) : ℝ) ≤
        (1 : ℝ) / max ((a (k - 1) : ℝ) + ((n : ℕ) : ℝ) - (k : ℝ))
          (((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) - 1) / 2) := fun ⟨n, hn⟩ ↦ by
    have hlin_pos : 0 < (a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ) := by
      have := ha.cast_pos (k - 1); have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
      linarith
    exact one_div_le_one_div_of_le (lt_of_lt_of_le hlin_pos (le_max_left _ _))
      (max_le (ha.linear_le_cast_pred (n := n) hk (by omega))
        (ha.mul_pred_div_two_lt_cast (i := n) (by omega)).le)
  let N : ℕ := 2 * a (k - 1) + k + 3
  have hstrict :
      (1 : ℝ) / (a (N - 1) : ℝ) <
        (1 : ℝ) / max ((a (k - 1) : ℝ) + (N : ℝ) - (k : ℝ))
          ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
    have hquad_gt : (a (k - 1) : ℝ) + (N : ℝ) - (k : ℝ) < (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hN_cast : (N : ℝ) = 2 * (a (k - 1) : ℝ) + (k : ℝ) + 3 := by
        dsimp only [N]; push_cast; ring
      have hak : (1 : ℝ) ≤ (a (k - 1) : ℝ) := by exact_mod_cast ha.pos (k - 1)
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    rw [max_eq_right hquad_gt.le]
    have hq_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      nlinarith
    exact one_div_lt_one_div_of_lt hq_pos (ha.mul_pred_div_two_lt_cast (by omega))
  exact hsum_lhs.tsum_lt_tsum (i := ⟨N, by omega⟩) hle hstrict
    (summable_one_div_max_succ (a (k - 1) : ℝ) k)

/-- Literal $n \ge k$ max-tail upper bound on the reciprocal sum of a positive Sidon sequence. -/
theorem IsPosSidonSeq.sidonRecipSum_lt_sum_range_add_tsum_max_pred {a : ℕ → ℕ}
    (ha : IsPosSidonSeq a) {k : ℕ} (hk : 1 ≤ k) :
    sidonRecipSum a < (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) +
      ∑' n : {n : ℕ // k ≤ n},
        (1 : ℝ) / max ((a (k - 1) : ℝ) + ((n : ℕ) : ℝ) - (k : ℝ))
          (((n : ℕ) : ℝ) * (((n : ℕ) : ℝ) - 1) / 2) := by
  refine (ha.sidonRecipSum_lt_sum_range_add_tsum_max_succ hk).trans_le ?_
  gcongr
  let f : ℕ → ℝ := fun n ↦
    (1 : ℝ) / max ((a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ)) ((n : ℝ) * ((n : ℝ) - 1) / 2)
  have hf_sum_k : Summable (fun m : ℕ ↦ f (m + k)) :=
    (summable_nat_add_iff k).mpr (summable_one_div_max_nat (a (k - 1) : ℝ) k)
  have h1 : (∑' n : {n : ℕ // k + 1 ≤ n}, f (n : ℕ)) = ∑' m : ℕ, f ((m + 1) + k) := by
    rw [← (natGeEquiv (k + 1)).tsum_eq]; congr 1; ext m
    exact congrArg f (by dsimp [natGeEquiv]; omega)
  have h0 : (∑' n : {n : ℕ // k ≤ n}, f (n : ℕ)) = ∑' m : ℕ, f (m + k) := by
    rw [← (natGeEquiv k).tsum_eq]; rfl
  change (∑' n : {n : ℕ // k + 1 ≤ n}, f (n : ℕ)) ≤ ∑' n : {n : ℕ // k ≤ n}, f (n : ℕ)
  rw [h1, h0, hf_sum_k.tsum_eq_zero_add]
  have hfk_nonneg : 0 ≤ f (0 + k) := by
    dsimp only [f]
    have hpos := ha.cast_pos (k - 1)
    have hmax : (0 : ℝ) < max ((a (k - 1) : ℝ) + ((0 + k : ℕ) : ℝ) - (k : ℝ))
        (((0 + k : ℕ) : ℝ) * (((0 + k : ℕ) : ℝ) - 1) / 2) :=
      lt_of_lt_of_le (by rw [Nat.zero_add]; linarith) (le_max_left _ _)
    positivity
  linarith

private lemma IsPosSidonSeq.sum_Ico_le_sum_Icc_linear {a : ℕ → ℕ} (ha : IsPosSidonSeq a)
    {k M : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ Finset.Ico k M, (1 : ℝ) / (a n : ℝ)) ≤
      ∑ n ∈ Finset.Icc (k + 1) M, (1 : ℝ) / ((a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ)) := by
  have hbij : (∑ n ∈ Finset.Ico k M, (1 : ℝ) / (a n : ℝ)) =
      ∑ n ∈ Finset.Icc (k + 1) M, (1 : ℝ) / (a (n - 1) : ℝ) :=
    Finset.sum_nbij' (· + 1) (· - 1)
      (fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico]; omega)
      (fun n _ ↦ by omega) (fun n hn ↦ by rw [Finset.mem_Icc] at hn; omega)
      (fun n _ ↦ by rw [Nat.add_sub_cancel])
  rw [hbij]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hpos : 0 < (a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ) := by
    have := ha.cast_pos (k - 1); have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
    linarith
  exact one_div_le_one_div_of_le hpos (ha.linear_le_cast_pred hk (by omega))

/-- Piecewise quadratic-linear crossover upper bound on the reciprocal sum of a positive Sidon
sequence: for any `1 ≤ k ≤ M`,
`sidonRecipSum a < ∑_{n < k} 1 / a n + ∑_{n = k+1}^M 1 / (a (k-1) + n - k) + 2 / M`. -/
theorem IsPosSidonSeq.sidonRecipSum_lt_crossover {a : ℕ → ℕ} (ha : IsPosSidonSeq a)
    {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    sidonRecipSum a <
      (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) +
        (∑ n ∈ Finset.Icc (k + 1) M, (1 : ℝ) / ((a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ))) +
        2 / (M : ℝ) := by
  rw [sidonRecipSum_def, ← ha.summable_one_div.sum_add_tsum_nat_add M]
  have hsplit : (∑ n ∈ Finset.range M, (1 : ℝ) / (a n : ℝ)) =
      (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) + ∑ n ∈ Finset.Ico k M, (1 : ℝ) / (a n : ℝ) :=
    (Finset.sum_range_add_sum_Ico _ hkM).symm
  have hmid := ha.sum_Ico_le_sum_Icc_linear (M := M) hk
  have htail_sum : Summable (fun j : ℕ ↦ (1 : ℝ) / (a (j + M) : ℝ)) :=
    (summable_nat_add_iff M).mpr ha.summable_one_div
  have hM2 : 2 ≤ M + 1 := by omega
  have htail_lt_step : ∀ j : ℕ, (1 : ℝ) / (a (j + M) : ℝ) <
      (2 : ℝ) / (((j + (M + 1) : ℕ) : ℝ) * ((j + (M + 1) - 1 : ℕ) : ℝ)) := fun j ↦ by
    have hq := ha.mul_pred_div_two_lt_cast (i := j + (M + 1)) (by omega)
    rw [show j + (M + 1) - 1 = j + M by omega] at hq
    have hq_pos : 0 < ((j + (M + 1) : ℕ) : ℝ) * (((j + (M + 1) : ℕ) : ℝ) - 1) / 2 := by
      have h2 : (2 : ℝ) ≤ ((j + (M + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + (M + 1))
      nlinarith
    have hinv := one_div_lt_one_div_of_lt hq_pos hq
    rwa [show (1 : ℝ) / (((j + (M + 1) : ℕ) : ℝ) * (((j + (M + 1) : ℕ) : ℝ) - 1) / 2) =
        (2 : ℝ) / (((j + (M + 1) : ℕ) : ℝ) * ((j + (M + 1) - 1 : ℕ) : ℝ)) by
      rw [Nat.cast_sub (by omega : 1 ≤ j + (M + 1)), Nat.cast_one, one_div_div]] at hinv
  have htail_lt : (∑' j : ℕ, (1 : ℝ) / (a (j + M) : ℝ)) < 2 / (M : ℝ) := by
    calc
      (∑' j : ℕ, (1 : ℝ) / (a (j + M) : ℝ))
        < ∑' j : ℕ, (2 : ℝ) / (((j + (M + 1) : ℕ) : ℝ) * ((j + (M + 1) - 1 : ℕ) : ℝ)) :=
          htail_sum.tsum_lt_tsum (i := 0) (fun j ↦ (htail_lt_step j).le) (htail_lt_step 0)
            (Real.summable_two_div_nat_add_mul_sub_one hM2)
      _ = 2 / ((M + 1 - 1 : ℕ) : ℝ) := Real.tsum_two_div_nat_add_mul_sub_one hM2
      _ = 2 / (M : ℝ) := by rw [Nat.add_sub_cancel]
  linarith

/-- Telescoping evaluation of the shifted-difference reciprocal series: for `1 ≤ d < M`,
$\sum_{k=0}^\infty \frac{1}{(k + M)(k + M - d)} =
\frac{1}{d}\sum_{j = M - d}^{M - 1} \frac{1}{j}$. -/
theorem hasSum_one_div_nat_add_mul_sub (M d : ℕ) (hd : 1 ≤ d) (hM : d < M) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - d : ℕ) : ℝ)))
      ((1 / (d : ℝ)) * ∑ j ∈ Finset.Icc (M - d) (M - 1), (1 : ℝ) / (j : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let g : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range d, (1 : ℝ) / ((m + (M - d) + j : ℕ) : ℝ)
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - d : ℕ) : ℝ))) =
        (1 / (d : ℝ)) * (g 0 - g N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range N,
        (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - d : ℕ) : ℝ)) =
          (1 / (d : ℝ)) * (g k - g (k + 1)) := fun k _ ↦ by
      have hpos1 : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
      have hpos2 : (0 : ℝ) < ((k + M - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M - d)
      have hdiff : ((k + M : ℕ) : ℝ) - ((k + M - d : ℕ) : ℝ) = (d : ℝ) := by
        rw [Nat.cast_sub (by omega : d ≤ k + M)]; ring
      have hpf : (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - d : ℕ) : ℝ)) =
          (1 / (d : ℝ)) * (1 / ((k + M - d : ℕ) : ℝ) - 1 / ((k + M : ℕ) : ℝ)) := by
        field_simp [hd_pos.ne', hpos1.ne', hpos2.ne']; linarith
      have hgk : g k - g (k + 1) =
          1 / ((k + M - d : ℕ) : ℝ) - 1 / ((k + M : ℕ) : ℝ) := by
        let h : ℕ → ℝ := fun j ↦ (1 : ℝ) / ((k + (M - d) + j : ℕ) : ℝ)
        have hg1 : g (k + 1) = ∑ j ∈ Finset.range d, h (j + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [h]; rw [show k + 1 + (M - d) + j = k + (M - d) + (j + 1) by omega]
        rw [hg1]
        change (∑ j ∈ Finset.range d, h j) - (∑ j ∈ Finset.range d, h (j + 1)) = _
        rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' h d]
        dsimp only [h]
        rw [show k + (M - d) + 0 = k + M - d by omega, show k + (M - d) + d = k + M by omega]
      rw [hpf, hgk]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub' g N]
  have hg0 : g 0 = ∑ j ∈ Finset.Icc (M - d) (M - 1), (1 : ℝ) / (j : ℝ) :=
    Finset.sum_nbij' (fun j ↦ (M - d) + j) (fun j ↦ j - (M - d))
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun j _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun j _ ↦ by rw [Nat.zero_add])
  have hgN : Filter.Tendsto g Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun m : ℕ ↦ (d : ℝ) * ((m + (M - d) : ℕ) : ℝ)⁻¹)
      (fun m ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (fun m ↦ ?_) ?_
    · calc
        g m ≤ ∑ _j ∈ Finset.range d, (1 : ℝ) / ((m + (M - d) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦
            one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m + (M - d)))
              (by exact_mod_cast (by omega : m + (M - d) ≤ m + (M - d) + j))
        _ = (d : ℝ) * ((m + (M - d) : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div]
    · simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat (M - d)))).const_mul (d : ℝ)
  simp_rw [hpart, hg0]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hgN).const_mul (1 / (d : ℝ))

/-- Telescoping Erdős–Turán crossover upper bound on the reciprocal sum of a positive Sidon
sequence: for `1 ≤ k ≤ M`, `1 ≤ r`, and `r + 1 ≤ M`,
`sidonRecipSum a < ∑_{n < k} 1 / a n + ∑_{n = k+1}^M 1 / (a (k-1) + n - k) +
(1 / r) * ∑_{j = M-r}^M 1 / j`. -/
theorem IsPosSidonSeq.sidonRecipSum_lt_crossover_erdosTuran {a : ℕ → ℕ} (ha : IsPosSidonSeq a)
    {k M r : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) :
    sidonRecipSum a <
      (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) +
        (∑ n ∈ Finset.Icc (k + 1) M, (1 : ℝ) / ((a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ))) +
        (1 / (r : ℝ)) * ∑ j ∈ Finset.Icc (M - r) M, (1 : ℝ) / (j : ℝ) := by
  rw [sidonRecipSum_def, ← ha.summable_one_div.sum_add_tsum_nat_add M]
  have hsplit : (∑ n ∈ Finset.range M, (1 : ℝ) / (a n : ℝ)) =
      (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) + ∑ n ∈ Finset.Ico k M, (1 : ℝ) / (a n : ℝ) :=
    (Finset.sum_range_add_sum_Ico _ hkM).symm
  have hmid := ha.sum_Ico_le_sum_Icc_linear (M := M) hk
  have htail_sum : Summable (fun m : ℕ ↦ (1 : ℝ) / (a (m + M) : ℝ)) :=
    (summable_nat_add_iff M).mpr ha.summable_one_div
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hhas := (hasSum_one_div_nat_add_mul_sub (M + 1) (r + 1) (by omega) (by omega)).mul_left
    (((r : ℝ) + 1) / (r : ℝ))
  have hval : (((r : ℝ) + 1) / (r : ℝ)) *
      ((1 / ((r + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (M + 1 - (r + 1)) (M + 1 - 1), (1 : ℝ) / (j : ℝ)) =
      (1 / (r : ℝ)) * ∑ j ∈ Finset.Icc (M - r) M, (1 : ℝ) / (j : ℝ) := by
    rw [show M + 1 - (r + 1) = M - r by omega, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hr_pos.ne', hr1_pos.ne']
  rw [hval] at hhas
  have hstep : ∀ m : ℕ, (1 : ℝ) / (a (m + M) : ℝ) <
      (((r : ℝ) + 1) / (r : ℝ)) *
        ((1 : ℝ) / (((m + (M + 1) : ℕ) : ℝ) * ((m + (M + 1) - (r + 1) : ℕ) : ℝ))) := fun m ↦ by
    have het := ha.erdos_turan_quadratic_lt_cast hr (n := m + M) (by omega)
    have hidx1 : m + M + 1 = m + (M + 1) := by omega
    have hsub_eq : (((m + M + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) =
        ((m + (M + 1) - (r + 1) : ℕ) : ℝ) := by
      rw [hidx1, Nat.cast_sub (by omega : r + 1 ≤ m + (M + 1))]
    rw [hsub_eq, hidx1] at het
    have h1 : (0 : ℝ) < ((m + (M + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + (M + 1))
    have h2 : (0 : ℝ) < ((m + (M + 1) - (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m + (M + 1) - (r + 1))
    have hinv := one_div_lt_one_div_of_lt (by positivity) het
    have heq : (1 : ℝ) / (((r : ℝ) / ((r : ℝ) + 1)) * ((m + (M + 1) : ℕ) : ℝ) *
        ((m + (M + 1) - (r + 1) : ℕ) : ℝ)) =
        (((r : ℝ) + 1) / (r : ℝ)) *
          ((1 : ℝ) / (((m + (M + 1) : ℕ) : ℝ) * ((m + (M + 1) - (r + 1) : ℕ) : ℝ))) := by
      field_simp [hr_pos.ne', hr1_pos.ne', h1.ne', h2.ne']
    rwa [heq] at hinv
  have htail_lt : (∑' m : ℕ, (1 : ℝ) / (a (m + M) : ℝ)) <
      (1 / (r : ℝ)) * ∑ j ∈ Finset.Icc (M - r) M, (1 : ℝ) / (j : ℝ) := by
    calc
      (∑' m : ℕ, (1 : ℝ) / (a (m + M) : ℝ))
        < ∑' m : ℕ, (((r : ℝ) + 1) / (r : ℝ)) *
            ((1 : ℝ) / (((m + (M + 1) : ℕ) : ℝ) * ((m + (M + 1) - (r + 1) : ℕ) : ℝ))) :=
          htail_sum.tsum_lt_tsum (i := 0) (fun m ↦ (hstep m).le) (hstep 0) hhas.summable
      _ = (1 / (r : ℝ)) * ∑ j ∈ Finset.Icc (M - r) M, (1 : ℝ) / (j : ℝ) := hhas.tsum_eq
  linarith

/-- Purely rational Erdős–Turán crossover upper bound on the reciprocal sum of a positive Sidon
sequence, obtained by bounding both shifted harmonic sums in
`Nat.IsPosSidonSeq.sidonRecipSum_lt_crossover_erdosTuran` via
`Real.sum_Icc_one_div_lt_two_mul_div_add`. -/
theorem IsPosSidonSeq.sidonRecipSum_lt_crossover_erdosTuran_rational {a : ℕ → ℕ}
    (ha : IsPosSidonSeq a) {k M r : ℕ} (hk : 1 ≤ k) (hkM : k < M) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) :
    sidonRecipSum a <
      (∑ n ∈ Finset.range k, (1 : ℝ) / (a n : ℝ)) +
        (2 * ((M : ℝ) - (k : ℝ)) / (2 * (a (k - 1) : ℝ) + (M : ℝ) - (k : ℝ) + 1) +
          2 * ((M : ℝ) - (k : ℝ)) ^ 3 /
            (3 * (2 * (a (k - 1) : ℝ) + (M : ℝ) - (k : ℝ) + 1) *
              (2 * (a (k - 1) : ℝ) + 1) *
              (2 * (a (k - 1) : ℝ) + 2 * (M : ℝ) - 2 * (k : ℝ) + 1))) +
        (1 / (r : ℝ)) *
          (2 * ((r : ℝ) + 1) / (2 * (M : ℝ) - (r : ℝ)) +
            2 * ((r : ℝ) + 1) ^ 3 /
              (3 * (2 * (M : ℝ) - (r : ℝ)) *
                (2 * (M : ℝ) - 2 * (r : ℝ) - 1) *
                (2 * (M : ℝ) + 1))) := by
  have hmain := ha.sidonRecipSum_lt_crossover_erdosTuran hk hkM.le hr hrM
  let A₁ : ℕ := a (k - 1) + 1
  let B₁ : ℕ := a (k - 1) + (M - k)
  have hreindex₁ :
      (∑ n ∈ Finset.Icc (k + 1) M, (1 : ℝ) / ((a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ))) =
        ∑ m ∈ Finset.Icc A₁ B₁, (1 : ℝ) / (m : ℝ) :=
    Finset.sum_nbij' (fun n ↦ a (k - 1) + (n - k)) (fun m ↦ m + k - a (k - 1))
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; dsimp only [A₁, B₁]; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; dsimp only [A₁, B₁] at hm; omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; dsimp only [A₁, B₁] at hm; omega)
      (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn; rw [Nat.cast_add, Nat.cast_sub (by omega : k ≤ n)]; ring)
  have hrat₁ := Real.sum_Icc_one_div_lt_two_mul_div_add (A := A₁) (B := B₁) (by omega) (by omega)
  have hA₁ : (A₁ : ℝ) = (a (k - 1) : ℝ) + 1 := by dsimp only [A₁]; push_cast; ring
  have hB₁ : (B₁ : ℝ) = (a (k - 1) : ℝ) + (M : ℝ) - (k : ℝ) := by
    dsimp only [B₁]; rw [Nat.cast_add, Nat.cast_sub hkM.le]; ring
  have hbound₁ :
      (∑ n ∈ Finset.Icc (k + 1) M, (1 : ℝ) / ((a (k - 1) : ℝ) + (n : ℝ) - (k : ℝ))) <
        2 * ((M : ℝ) - (k : ℝ)) / (2 * (a (k - 1) : ℝ) + (M : ℝ) - (k : ℝ) + 1) +
          2 * ((M : ℝ) - (k : ℝ)) ^ 3 /
            (3 * (2 * (a (k - 1) : ℝ) + (M : ℝ) - (k : ℝ) + 1) *
              (2 * (a (k - 1) : ℝ) + 1) *
              (2 * (a (k - 1) : ℝ) + 2 * (M : ℝ) - 2 * (k : ℝ) + 1)) := by
    rw [hreindex₁]; convert hrat₁ using 1; rw [hA₁, hB₁]; ring
  have hrat₂ := Real.sum_Icc_one_div_lt_two_mul_div_add (A := M - r) (B := M) (by omega) (by omega)
  have hMr : ((M - r : ℕ) : ℝ) = (M : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hbound₂ :
      (∑ j ∈ Finset.Icc (M - r) M, (1 : ℝ) / (j : ℝ)) <
        2 * ((r : ℝ) + 1) / (2 * (M : ℝ) - (r : ℝ)) +
          2 * ((r : ℝ) + 1) ^ 3 /
            (3 * (2 * (M : ℝ) - (r : ℝ)) *
              (2 * (M : ℝ) - 2 * (r : ℝ) - 1) *
              (2 * (M : ℝ) + 1)) := by
    convert hrat₂ using 1; rw [hMr]; ring
  have hmul₂ := mul_lt_mul_of_pos_left hbound₂ (by positivity : (0 : ℝ) < 1 / (r : ℝ))
  linarith

end Nat
