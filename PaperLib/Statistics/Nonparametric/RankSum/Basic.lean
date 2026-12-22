module

public import PaperLib.Statistics.Classification.RocAuc
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
public import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
public import TauCeti.Probability.Distributions.Uniform.Finite.Moments
public import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Midranks, Wilcoxon–Mann–Whitney Statistics, Euler Polynomials, and Null Moments

Nonparametric two-sample rank-sum theory over arbitrary finite index types `[Fintype ι]`:

1. **Doubled midranks and average ranks** (`ProbabilityTheory.midrankTwo`,
   `ProbabilityTheory.midrank`): exact `ℕ`-valued doubled midrank and real midrank, range bounds,
   order characterizations, invariances, tie-block arithmetic mean formula, pairwise
   `ProbabilityTheory.rocIndicator` bridge, rank-sum conservation, and untied sum of squares.
2. **Wilcoxon rank-sum, subset rank-sum, and Mann–Whitney $U$-statistics**
   (`ProbabilityTheory.subsetRankSumTwo`, `ProbabilityTheory.subsetRankSum`,
   `ProbabilityTheory.wilcoxonRankSumTwo`, `ProbabilityTheory.wilcoxonRankSum`,
   `ProbabilityTheory.mannWhitneyU`): exact link to `ProbabilityTheory.empiricalAuc`, shift
   `W₁ = U₁ + n₁(n₁ + 1)/2`, swap conservation, bounds, separation, and symmetries.
3. **Generalized Euler generating polynomials and quasipartition counts**
   (`ProbabilityTheory.quasipartitionCount`, `ProbabilityTheory.rankSumCount`,
   `ProbabilityTheory.rankEulerPoly`): coefficient extraction, weight-doubling invariance,
   half-integer bridge, and `k`-th iterated derivative extraction at `z = 0`.
4. **Exact null distribution, uniform measure bridge, and null moments**
   (`ProbabilityTheory.nullSubsetMeasure`, `ProbabilityTheory.nullRankSumProb`): uniform subset
   measure bridge, normalization, exact tie-generalized null mean and variance, and classical
   untied variance `n₁ n₂ (N + 1) / 12`.

## References

* Andrew V. Sills, *On integer partitions and the Wilcoxon rank-sum statistic*, arXiv:2409.05741
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Doubled midranks and average ranks -/

section Midranks

variable {ι : Type*} [Fintype ι]

/-- Doubled 1-based tie-adjusted midrank of `i : ι` in `x : ι → ℝ`. -/
noncomputable def midrankTwo (x : ι → ℝ) (i : ι) : ℕ :=
  2 * (Finset.univ.filter fun j : ι ↦ x j < x i).card +
    (Finset.univ.filter fun j : ι ↦ x j = x i).card + 1

/-- Unfolding formula for `ProbabilityTheory.midrankTwo`. -/
theorem midrankTwo_def (x : ι → ℝ) (i : ι) :
    midrankTwo x i =
      2 * (Finset.univ.filter fun j : ι ↦ x j < x i).card +
        (Finset.univ.filter fun j : ι ↦ x j = x i).card + 1 := rfl

/-- Tie-adjusted 1-based average rank (midrank) of `i : ι` in `x : ι → ℝ`. -/
noncomputable def midrank (x : ι → ℝ) (i : ι) : ℝ := (midrankTwo x i : ℝ) / 2

/-- Unfolding formula for `ProbabilityTheory.midrank`. -/
theorem midrank_def (x : ι → ℝ) (i : ι) : midrank x i = (midrankTwo x i : ℝ) / 2 := rfl

/-- Every doubled midrank is at least `2`. -/
theorem midrankTwo_ge_two (x : ι → ℝ) (i : ι) : 2 ≤ midrankTwo x i := by
  have hpos : 1 ≤ (Finset.univ.filter fun j : ι ↦ x j = x i).card :=
    Finset.card_pos.mpr ⟨i, by simp⟩
  rw [midrankTwo_def]; omega

/-- Every midrank is at least `1`. -/
theorem one_le_midrank (x : ι → ℝ) (i : ι) : 1 ≤ midrank x i := by
  rw [midrank_def]
  have h : (2 : ℝ) ≤ midrankTwo x i := by exact_mod_cast midrankTwo_ge_two x i
  linarith

/-- Every doubled midrank is at most `2 * Fintype.card ι`. -/
theorem midrankTwo_le_two_mul_card (x : ι → ℝ) (i : ι) :
    midrankTwo x i ≤ 2 * Fintype.card ι := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun j : ι ↦ x j < x i)
      (Finset.univ.filter fun j : ι ↦ x j = x i) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
  have hle : (Finset.univ.filter fun j : ι ↦ x j < x i).card +
      (Finset.univ.filter fun j : ι ↦ x j = x i).card ≤ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hpos : 1 ≤ (Finset.univ.filter fun j : ι ↦ x j = x i).card :=
    Finset.card_pos.mpr ⟨i, by simp⟩
  rw [midrankTwo_def]; omega

/-- Every midrank is at most `Fintype.card ι`. -/
theorem midrank_le_card (x : ι → ℝ) (i : ι) : midrank x i ≤ Fintype.card ι := by
  rw [midrank_def]
  have h : (midrankTwo x i : ℝ) ≤ 2 * (Fintype.card ι : ℝ) := by
    exact_mod_cast midrankTwo_le_two_mul_card x i
  linarith

/-- Doubled midranks of a constant sample all equal `Fintype.card ι + 1`. -/
@[simp]
theorem midrankTwo_const (c : ℝ) (i : ι) :
    midrankTwo (fun _ : ι ↦ c) i = Fintype.card ι + 1 := by simp [midrankTwo_def]

/-- Midranks of a constant sample all equal `(Fintype.card ι + 1) / 2`. -/
@[simp]
theorem midrank_const (c : ℝ) (i : ι) :
    midrank (fun _ : ι ↦ c) i = ((Fintype.card ι : ℝ) + 1) / 2 := by simp [midrank_def]

private lemma midrankTwo_lt_of_lt {x : ι → ℝ} {i j : ι} (hij : x i < x j) :
    midrankTwo x i < midrankTwo x j := by
  classical
  let A₁ := Finset.univ.filter fun k : ι ↦ x k < x i
  let B₁ := Finset.univ.filter fun k : ι ↦ x k = x i
  let A₂ := Finset.univ.filter fun k : ι ↦ x k < x j
  let B₂ := Finset.univ.filter fun k : ι ↦ x k = x j
  have hdisj : Disjoint A₁ B₁ := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [A₁, B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; linarith
  have hcard1 : A₁.card + B₁.card ≤ A₂.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card fun k hk ↦ by
      simp only [A₁, B₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with hk | hk <;> linarith
  have hb2 : 1 ≤ B₂.card := Finset.card_pos.mpr ⟨j, by simp [B₂]⟩
  rw [midrankTwo_def, midrankTwo_def]
  change 2 * A₁.card + B₁.card + 1 < 2 * A₂.card + B₂.card + 1; omega

/-- Strict order on doubled midranks is equivalent to strict order on values. -/
theorem midrankTwo_lt_iff_lt (x : ι → ℝ) (i j : ι) :
    midrankTwo x i < midrankTwo x j ↔ x i < x j := by
  refine ⟨fun h ↦ ?_, midrankTwo_lt_of_lt⟩
  rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
  · exact hlt
  · simp [midrankTwo_def, heq] at h
  · exact absurd h (not_lt_of_gt (midrankTwo_lt_of_lt hgt))

/-- Equality of doubled midranks is equivalent to equality of values. -/
theorem midrankTwo_eq_iff_eq (x : ι → ℝ) (i j : ι) :
    midrankTwo x i = midrankTwo x j ↔ x i = x j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [midrankTwo_def, h]⟩
  rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
  · exact absurd h (ne_of_lt (midrankTwo_lt_of_lt hlt))
  · exact heq
  · exact absurd h (ne_of_gt (midrankTwo_lt_of_lt hgt))

/-- Non-strict order on doubled midranks is equivalent to non-strict order on values. -/
theorem midrankTwo_le_iff_le (x : ι → ℝ) (i j : ι) :
    midrankTwo x i ≤ midrankTwo x j ↔ x i ≤ x j := by
  rw [← not_lt, ← not_lt, midrankTwo_lt_iff_lt]

/-- Strict order on midranks is equivalent to strict order on values. -/
theorem midrank_lt_iff_lt (x : ι → ℝ) (i j : ι) : midrank x i < midrank x j ↔ x i < x j := by
  rw [midrank_def, midrank_def, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast midrankTwo_lt_iff_lt x i j

/-- Equality of midranks is equivalent to equality of values. -/
theorem midrank_eq_iff_eq (x : ι → ℝ) (i j : ι) : midrank x i = midrank x j ↔ x i = x j := by
  rw [midrank_def, midrank_def, div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact_mod_cast midrankTwo_eq_iff_eq x i j

/-- Non-strict order on midranks is equivalent to non-strict order on values. -/
theorem midrank_le_iff_le (x : ι → ℝ) (i j : ι) : midrank x i ≤ midrank x j ↔ x i ≤ x j := by
  rw [← not_lt, ← not_lt, midrank_lt_iff_lt]

/-- Reindexing a sample by an equivalence transports doubled midranks correspondingly. -/
@[simp, grind =]
theorem midrankTwo_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) (i : ι') :
    midrankTwo (x ∘ e) i = midrankTwo x (e i) := by
  simp only [midrankTwo_def, Function.comp_apply]
  congr 1; congr 1
  · congr 1; exact Finset.card_equiv e fun k ↦ by simp
  · exact Finset.card_equiv e fun k ↦ by simp

/-- Reindexing a sample by an equivalence transports midranks correspondingly. -/
@[simp, grind =]
theorem midrank_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) (i : ι') :
    midrank (x ∘ e) i = midrank x (e i) := by simp [midrank_def]

/-- Strictly increasing transformations preserve doubled midranks. -/
@[simp]
theorem midrankTwo_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x : ι → ℝ) (i : ι) :
    midrankTwo (f ∘ x) i = midrankTwo x i := by
  classical
  rw [midrankTwo_def, midrankTwo_def]
  have h1 : (Finset.univ.filter fun j : ι ↦ (f ∘ x) j < (f ∘ x) i) =
      Finset.univ.filter fun j : ι ↦ x j < x i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      hf.lt_iff_lt]
  have h2 : (Finset.univ.filter fun j : ι ↦ (f ∘ x) j = (f ∘ x) i) =
      Finset.univ.filter fun j : ι ↦ x j = x i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      hf.injective.eq_iff]
  have hc1 : (Finset.univ.filter fun j : ι ↦ (f ∘ x) j < (f ∘ x) i).card =
      (Finset.univ.filter fun j : ι ↦ x j < x i).card := by
    convert congrArg Finset.card h1
  have hc2 : (Finset.univ.filter fun j : ι ↦ (f ∘ x) j = (f ∘ x) i).card =
      (Finset.univ.filter fun j : ι ↦ x j = x i).card := by
    convert congrArg Finset.card h2
  rw [hc1, hc2]

/-- Strictly increasing transformations preserve midranks. -/
@[simp]
theorem midrank_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x : ι → ℝ) (i : ι) :
    midrank (f ∘ x) i = midrank x i := by
  rw [midrank_def, midrank_def, midrankTwo_comp_strictMono hf]

/-- Strictly decreasing transformations reflect doubled midranks across `Fintype.card ι + 1`. -/
theorem midrankTwo_comp_strictAnti {f : ℝ → ℝ} (hf : StrictAnti f) (x : ι → ℝ) (i : ι) :
    midrankTwo (f ∘ x) i = 2 * (Fintype.card ι + 1) - midrankTwo x i := by
  classical
  let A := Finset.univ.filter fun j : ι ↦ x j < x i
  let B := Finset.univ.filter fun j : ι ↦ x j = x i
  let C := Finset.univ.filter fun j : ι ↦ x i < x j
  have hpart : A.card + B.card + C.card = Fintype.card ι := by
    have h1 : A ∪ B ∪ C = Finset.univ := by
      ext j
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (x j) (x i) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; linarith
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
      rcases h1' with h1' | h1' <;> linarith
    rw [← Finset.card_univ, ← h1, Finset.card_union_of_disjoint hABC,
      Finset.card_union_of_disjoint hAB]
  have hA' : (Finset.univ.filter fun j : ι ↦ (f ∘ x) j < (f ∘ x) i) = C := by
    ext j; simp [C, Function.comp_apply, hf.lt_iff_gt]
  have hB' : (Finset.univ.filter fun j : ι ↦ (f ∘ x) j = (f ∘ x) i) = B := by
    ext j; simp [B, Function.comp_apply, hf.injective.eq_iff]
  rw [midrankTwo_def, midrankTwo_def, hA', hB']
  change 2 * C.card + B.card + 1 = 2 * (Fintype.card ι + 1) - (2 * A.card + B.card + 1); omega

/-- Strictly decreasing transformations reflect midranks across `Fintype.card ι + 1`. -/
theorem midrank_comp_strictAnti {f : ℝ → ℝ} (hf : StrictAnti f) (x : ι → ℝ) (i : ι) :
    midrank (f ∘ x) i = (Fintype.card ι : ℝ) + 1 - midrank x i := by
  rw [midrank_def, midrank_def, midrankTwo_comp_strictAnti hf]
  have hle : midrankTwo x i ≤ 2 * (Fintype.card ι + 1) :=
    (midrankTwo_le_two_mul_card x i).trans (by omega)
  rw [Nat.cast_sub hle]; push_cast; ring

/-- Taking doubled midranks of the midrank vector itself recovers `midrankTwo x`. -/
@[simp]
theorem midrankTwo_midrank (x : ι → ℝ) (i : ι) : midrankTwo (midrank x) i = midrankTwo x i := by
  simp only [midrankTwo_def, midrank_lt_iff_lt, midrank_eq_iff_eq]

/-- Midranking is idempotent: `midrank (midrank x) i = midrank x i`. -/
@[simp]
theorem midrank_midrank (x : ι → ℝ) (i : ι) : midrank (midrank x) i = midrank x i := by
  simp [midrank_def]

/-- When `x : ι → ℝ` is injective, `midrankTwo x i = 2 * (#{j | x j < x i} + 1)`. -/
theorem midrankTwo_eq_two_mul_add_two_of_injective {x : ι → ℝ} (hx : Function.Injective x) (i : ι) :
    midrankTwo x i = 2 * ((Finset.univ.filter fun j : ι ↦ x j < x i).card + 1) := by
  classical
  have heq : (Finset.univ.filter fun j : ι ↦ x j = x i) = {i} := by
    ext j; simp [hx.eq_iff]
  rw [midrankTwo_def, heq, Finset.card_singleton]; omega

/-- When `x : ι → ℝ` is injective, `midrank x i = #{j | x j < x i} + 1`. -/
theorem midrank_eq_add_one_of_injective {x : ι → ℝ} (hx : Function.Injective x) (i : ι) :
    midrank x i = ((Finset.univ.filter fun j : ι ↦ x j < x i).card : ℝ) + 1 := by
  rw [midrank_def, midrankTwo_eq_two_mul_add_two_of_injective hx]; push_cast; ring

private lemma mem_downward_finset_iff_val_lt_card {N : ℕ} (S : Finset (Fin N))
    (hdown : ∀ {u v : Fin N}, u ≤ v → v ∈ S → u ∈ S) (j : Fin N) : j ∈ S ↔ j.val < S.card := by
  constructor
  · intro hj
    have hcard := Finset.card_le_card (show Finset.Iic j ⊆ S from
      fun k hk ↦ hdown (Finset.mem_Iic.mp hk) hj)
    rw [Fin.card_Iic] at hcard; omega
  · intro hj; by_contra hnot
    have hcard := Finset.card_le_card (show S ⊆ Finset.Iio j from fun k hk ↦ by
      rw [Finset.mem_Iio]; by_contra hle; exact hnot (hdown (not_lt.mp hle) hk))
    rw [Fin.card_Iio] at hcard; omega

/-- For a monotone tuple `x : Fin N → ℝ`, `midrank x i` equals the arithmetic mean of `(j.1 + 1)`
over the tie block `{j : Fin N | x j = x i}`. -/
theorem midrank_of_monotone {N : ℕ} {x : Fin N → ℝ} (hx : Monotone x) (i : Fin N) :
    midrank x i =
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ x j = x i), ((j.val : ℝ) + 1)) /
        ((Finset.univ.filter (fun j : Fin N ↦ x j = x i)).card : ℝ) := by
  let A := Finset.univ.filter fun j : Fin N ↦ x j < x i
  let B := Finset.univ.filter fun j : Fin N ↦ x j = x i
  let AB := Finset.univ.filter fun j : Fin N ↦ x j ≤ x i
  have hAB_eq : AB.card = A.card + B.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
    have hunion : AB = A ∪ B := by
      ext j; simp only [AB, A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hA_iff : ∀ j : Fin N, x j < x i ↔ j.val < A.card := fun j ↦ by
    simpa [A] using mem_downward_finset_iff_val_lt_card A (fun {u v} huv hv ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact lt_of_le_of_lt (hx huv) hv) j
  have hAB_iff : ∀ j : Fin N, x j ≤ x i ↔ j.val < A.card + B.card := fun j ↦ by
    rw [← hAB_eq]
    simpa [AB] using mem_downward_finset_iff_val_lt_card AB (fun {u v} huv hv ↦ by
      simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact le_trans (hx huv) hv) j
  have hsum_B : ∑ j ∈ B, ((j.val : ℝ) + 1) =
      ∑ k ∈ Finset.Ico A.card (A.card + B.card), ((k : ℝ) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
    · intro j hj; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Ico]
      exact ⟨not_lt.mp ((hA_iff j).not.mp (not_lt_of_ge (Eq.le hj.symm))), (hAB_iff j).mp hj.le⟩
    · intro k hk; rw [Finset.mem_Ico] at hk
      have hk_lt : k < N := by
        have hle : A.card + B.card ≤ N := by rw [← hAB_eq]; simpa using Finset.card_le_univ AB
        omega
      refine ⟨⟨k, hk_lt⟩, ?_, rfl⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_antisymm ((hAB_iff ⟨k, hk_lt⟩).mpr hk.2)
        (not_lt.mp ((hA_iff ⟨k, hk_lt⟩).not.mpr (not_lt.mpr hk.1)))
  have hsum_Ico : ∑ k ∈ Finset.Ico A.card (A.card + B.card), ((k : ℝ) + 1) =
      (B.card : ℝ) * (2 * (A.card : ℝ) + (B.card : ℝ) + 1) / 2 := by
    have hshift : ∑ k ∈ Finset.Ico A.card (A.card + B.card), ((k : ℝ) + 1) =
        ∑ m ∈ Finset.range B.card, ((A.card : ℝ) + (m : ℝ) + 1) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
    have hgauss : ∑ m ∈ Finset.range B.card, (m : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) / 2 := by
      have hcast : (∑ m ∈ Finset.range B.card, (m : ℝ)) * 2 =
          ((B.card * (B.card - 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Finset.sum_range_id_mul_two]
      rcases Nat.eq_zero_or_pos B.card with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast; linarith
    rw [hshift]
    simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hgauss]; ring
  have hb_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simp [B]⟩)
  change midrank x i = (∑ j ∈ B, ((j.val : ℝ) + 1)) / (B.card : ℝ)
  rw [hsum_B, hsum_Ico, midrank_def, midrankTwo_def]
  change ((2 * A.card + B.card + 1 : ℕ) : ℝ) / 2 =
    ((B.card : ℝ) * (2 * (A.card : ℝ) + (B.card : ℝ) + 1) / 2) / (B.card : ℝ)
  push_cast; field_simp [hb_pos.ne']

private noncomputable def natRocTwo (a b : ℝ) : ℕ :=
  if b < a then 2 else if b = a then 1 else 0

private lemma natRocTwo_add_swap (a b : ℝ) : natRocTwo a b + natRocTwo b a = 2 := by
  rcases lt_trichotomy b a with h | rfl | h
  · simp [natRocTwo, h, not_lt.mpr h.le, ne_of_gt h]
  · simp [natRocTwo]
  · simp [natRocTwo, h, not_lt.mpr h.le, ne_of_gt h]

private lemma rocIndicator_eq_half_natRocTwo (a b : ℝ) :
    rocIndicator a b = (natRocTwo a b : ℝ) / 2 := by
  rcases lt_trichotomy b a with h | rfl | h
  · simp [natRocTwo, h]
  · simp [natRocTwo]
  · rw [rocIndicator_of_gt h]; simp [natRocTwo, not_lt.mpr h.le, ne_of_gt h]

private lemma midrankTwo_eq_one_add_sum_natRocTwo (x : ι → ℝ) (i : ι) :
    midrankTwo x i = 1 + ∑ j : ι, natRocTwo (x i) (x j) := by
  have hsplit : ∀ j : ι, natRocTwo (x i) (x j) =
      (if x j < x i then 2 else 0) + (if x j = x i then 1 else 0) := fun j ↦ by
    rcases lt_trichotomy (x j) (x i) with h | h | h
    · simp [natRocTwo, h, ne_of_lt h]
    · simp [natRocTwo, h]
    · simp [natRocTwo, not_lt.mpr h.le, ne_of_gt h]
  have h1 : (∑ j : ι, if x j < x i then (2 : ℕ) else 0) =
      2 * (Finset.univ.filter fun j : ι ↦ x j < x i).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ j : ι, if x j = x i then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j : ι ↦ x j = x i).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [midrankTwo_def]; simp_rw [hsplit, Finset.sum_add_distrib, h1, h2]; omega

/-- Pointwise bridge between `ProbabilityTheory.midrank` and `ProbabilityTheory.rocIndicator`:
`midrank x i = 1 / 2 + ∑ j, rocIndicator (x i) (x j)`. -/
theorem midrank_eq_half_add_sum_rocIndicator (x : ι → ℝ) (i : ι) :
    midrank x i = 1 / 2 + ∑ j : ι, rocIndicator (x i) (x j) := by
  rw [midrank_def, midrankTwo_eq_one_add_sum_natRocTwo]
  simp_rw [rocIndicator_eq_half_natRocTwo, ← Finset.sum_div]; push_cast; ring

/-- Conservation of doubled midranks: `∑ i : ι, midrankTwo x i = |ι| * (|ι| + 1)`. -/
theorem sum_midrankTwo_univ (x : ι → ℝ) :
    ∑ i : ι, midrankTwo x i = Fintype.card ι * (Fintype.card ι + 1) := by
  have hdouble : 2 * ∑ i : ι, ∑ j : ι, natRocTwo (x i) (x j) = 2 * (Fintype.card ι) ^ 2 := by
    calc 2 * ∑ i : ι, ∑ j : ι, natRocTwo (x i) (x j)
        = (∑ i : ι, ∑ j : ι, natRocTwo (x i) (x j)) +
            (∑ j : ι, ∑ i : ι, natRocTwo (x j) (x i)) := by ring
      _ = (∑ i : ι, ∑ j : ι, natRocTwo (x i) (x j)) +
            (∑ i : ι, ∑ j : ι, natRocTwo (x j) (x i)) := by congr 1; exact Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, (natRocTwo (x i) (x j) + natRocTwo (x j) (x i)) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ _i : ι, ∑ _j : ι, (2 : ℕ) := by simp_rw [natRocTwo_add_swap]
      _ = 2 * (Fintype.card ι) ^ 2 := by simp [Finset.sum_const]; ring
  have hsum : ∑ i : ι, ∑ j : ι, natRocTwo (x i) (x j) = (Fintype.card ι) ^ 2 := by omega
  simp_rw [midrankTwo_eq_one_add_sum_natRocTwo, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, hsum]; ring

/-- Conservation of midranks: `∑ i : ι, midrank x i = |ι| * (|ι| + 1) / 2`. -/
theorem sum_midrank_univ (x : ι → ℝ) :
    ∑ i : ι, midrank x i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  simp_rw [midrank_def, ← Finset.sum_div]
  rw [show (∑ i : ι, (midrankTwo x i : ℝ)) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) from by
    exact_mod_cast sum_midrankTwo_univ x]

private lemma sum_range_add_one_sq (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- When `x : ι → ℝ` is injective (no ties), `∑ i, (midrank x i)^2 = N(N+1)(2N+1)/6`. -/
theorem sum_midrank_sq_of_injective {x : ι → ℝ} (hx : Function.Injective x) :
    ∑ i : ι, (midrank x i) ^ 2 =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) * (2 * (Fintype.card ι : ℝ) + 1) / 6 := by
  let r : ι → ℕ := fun i ↦ (Finset.univ.filter fun j : ι ↦ x j < x i).card
  have hr_lt : ∀ i : ι, r i < Fintype.card ι := fun i ↦ by
    have hi_not : i ∉ Finset.univ.filter fun j : ι ↦ x j < x i := by simp
    have hss : (Finset.univ.filter fun j : ι ↦ x j < x i) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h ↦ hi_not (h.symm ▸ Finset.mem_univ i)⟩
    simpa [r, Finset.card_univ] using Finset.card_lt_card hss
  let f : ι → Fin (Fintype.card ι) := fun i ↦ ⟨r i, hr_lt i⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hmt : midrankTwo x i = midrankTwo x j := by
      rw [midrankTwo_eq_two_mul_add_two_of_injective hx,
        midrankTwo_eq_two_mul_add_two_of_injective hx]
      exact congrArg (fun n ↦ 2 * (n + 1)) (congrArg Fin.val hij)
    exact hx ((midrankTwo_eq_iff_eq x i j).mp hmt)
  let e : ι ≃ Fin (Fintype.card ι) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  have hmid : ∀ i : ι, (midrank x i) ^ 2 = ((e i : ℕ) : ℝ) ^ 2 + 2 * ((e i : ℕ) : ℝ) + 1 :=
    fun i ↦ by
      rw [midrank_eq_add_one_of_injective hx i]
      have hei : (e i : ℕ) = r i := rfl
      rw [hei]; dsimp only [r]; ring
  simp_rw [hmid]
  rw [Equiv.sum_comp e (fun k : Fin (Fintype.card ι) ↦ ((k : ℕ) : ℝ) ^ 2 + 2 * ((k : ℕ) : ℝ) + 1)]
  rw [show ∑ k : Fin (Fintype.card ι), (((k : ℕ) : ℝ) ^ 2 + 2 * ((k : ℕ) : ℝ) + 1) =
      ∑ k ∈ Finset.range (Fintype.card ι), ((k : ℝ) + 1) ^ 2 from by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  exact sum_range_add_one_sq (Fintype.card ι)

end Midranks

/-! ### Wilcoxon rank-sum, subset rank-sum, and Mann–Whitney U-statistics -/

section WilcoxonAndMannWhitney

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]

/-- Doubled subset rank-sum of `s : Finset ι` inside `z : ι → ℝ`. -/
noncomputable def subsetRankSumTwo (z : ι → ℝ) (s : Finset ι) : ℕ := ∑ i ∈ s, midrankTwo z i

/-- Unfolding formula for `ProbabilityTheory.subsetRankSumTwo`. -/
theorem subsetRankSumTwo_def (z : ι → ℝ) (s : Finset ι) :
    subsetRankSumTwo z s = ∑ i ∈ s, midrankTwo z i := rfl

/-- Real-valued subset rank-sum of `s : Finset ι` inside `z : ι → ℝ`. -/
noncomputable def subsetRankSum (z : ι → ℝ) (s : Finset ι) : ℝ := ∑ i ∈ s, midrank z i

/-- Unfolding formula for `ProbabilityTheory.subsetRankSum`. -/
theorem subsetRankSum_def (z : ι → ℝ) (s : Finset ι) :
    subsetRankSum z s = ∑ i ∈ s, midrank z i := rfl

/-- `subsetRankSum` equals half of `subsetRankSumTwo`. -/
theorem subsetRankSum_eq_half_subsetRankSumTwo (z : ι → ℝ) (s : Finset ι) :
    subsetRankSum z s = (subsetRankSumTwo z s : ℝ) / 2 := by
  rw [subsetRankSum_def, subsetRankSumTwo]; simp_rw [midrank_def, ← Finset.sum_div]; push_cast; rfl

/-- Doubled two-sample Wilcoxon rank-sum statistic for `x : ι₁ → ℝ` pooled with `y : ι₂ → ℝ`. -/
noncomputable def wilcoxonRankSumTwo (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℕ :=
  ∑ i : ι₁, midrankTwo (Sum.elim x y) (Sum.inl i)

/-- Unfolding formula for `ProbabilityTheory.wilcoxonRankSumTwo`. -/
theorem wilcoxonRankSumTwo_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSumTwo x y = ∑ i : ι₁, midrankTwo (Sum.elim x y) (Sum.inl i) := rfl

/-- Two-sample Wilcoxon rank-sum statistic `W₁` for `x : ι₁ → ℝ` pooled with `y : ι₂ → ℝ`. -/
noncomputable def wilcoxonRankSum (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ i : ι₁, midrank (Sum.elim x y) (Sum.inl i)

/-- Unfolding formula for `ProbabilityTheory.wilcoxonRankSum`. -/
theorem wilcoxonRankSum_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum x y = ∑ i : ι₁, midrank (Sum.elim x y) (Sum.inl i) := rfl

/-- `wilcoxonRankSum` equals half of `wilcoxonRankSumTwo`. -/
theorem wilcoxonRankSum_eq_half_wilcoxonRankSumTwo (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum x y = (wilcoxonRankSumTwo x y : ℝ) / 2 := by
  rw [wilcoxonRankSum_def, wilcoxonRankSumTwo]
  simp_rw [midrank_def, ← Finset.sum_div]; push_cast; rfl

/-- Identification of `wilcoxonRankSum x y` with `subsetRankSum` over `Sum.inl`. -/
theorem wilcoxonRankSum_eq_subsetRankSum (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum x y =
      subsetRankSum (Sum.elim x y) (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  rw [wilcoxonRankSum_def, subsetRankSum_def, Finset.sum_map]; rfl

/-- Tie-adjusted two-sample Mann–Whitney `U`-statistic comparing `x` against `y`. -/
noncomputable def mannWhitneyU (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ i : ι₁, ∑ j : ι₂, rocIndicator (x i) (y j)

/-- Unfolding formula for `ProbabilityTheory.mannWhitneyU`. -/
theorem mannWhitneyU_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU x y = ∑ i : ι₁, ∑ j : ι₂, rocIndicator (x i) (y j) := rfl

/-- Exact bridge between `mannWhitneyU` and `ProbabilityTheory.empiricalAuc`. -/
theorem mannWhitneyU_eq_card_mul_empiricalAuc (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU x y = (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * empiricalAuc x y := by
  rw [mannWhitneyU_def, empiricalAuc_def]
  by_cases h1 : Fintype.card ι₁ = 0
  · have : IsEmpty ι₁ := Fintype.card_eq_zero_iff.mp h1; simp
  · by_cases h2 : Fintype.card ι₂ = 0
    · have : IsEmpty ι₂ := Fintype.card_eq_zero_iff.mp h2; simp
    · have hne : (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) ≠ 0 := by positivity
      field_simp [hne]

/-- Inverse bridge expressing `ProbabilityTheory.empiricalAuc` as normalized `mannWhitneyU`. -/
theorem empiricalAuc_eq_mannWhitneyU_div (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    empiricalAuc x y = mannWhitneyU x y / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := rfl

/-- Complementary conservation of `mannWhitneyU`: `U(x, y) + U(y, x) = |ι₁| * |ι₂|`. -/
theorem mannWhitneyU_add_swap (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU x y + mannWhitneyU y x = (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by
  rw [mannWhitneyU_def, mannWhitneyU_def, Finset.sum_comm (s := (Finset.univ : Finset ι₂)),
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, rocIndicator_add_swap, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

omit [Fintype ι] in
private lemma sum_rocIndicator_diag_sq (z : ι → ℝ) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, rocIndicator (z i) (z j) = (s.card : ℝ) ^ 2 / 2 := by
  have h2 : 2 * ∑ i ∈ s, ∑ j ∈ s, rocIndicator (z i) (z j) = (s.card : ℝ) ^ 2 := by
    calc 2 * ∑ i ∈ s, ∑ j ∈ s, rocIndicator (z i) (z j)
        = (∑ i ∈ s, ∑ j ∈ s, rocIndicator (z i) (z j)) +
            (∑ j ∈ s, ∑ i ∈ s, rocIndicator (z j) (z i)) := by ring
      _ = (∑ i ∈ s, ∑ j ∈ s, rocIndicator (z i) (z j)) +
            (∑ i ∈ s, ∑ j ∈ s, rocIndicator (z j) (z i)) := by congr 1; exact Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j ∈ s, (rocIndicator (z i) (z j) + rocIndicator (z j) (z i)) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ _i ∈ s, ∑ _j ∈ s, (1 : ℝ) := by simp_rw [rocIndicator_add_swap]
      _ = (s.card : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- Tie-preserving decomposition of a subset rank-sum into cross-comparisons plus `|s|(|s|+1)/2`.
-/
theorem subsetRankSum_eq_sum_rocIndicator_add [DecidableEq ι] (z : ι → ℝ) (s : Finset ι) :
    subsetRankSum z s =
      (∑ i ∈ s, ∑ j ∈ sᶜ, rocIndicator (z i) (z j)) +
        (s.card : ℝ) * ((s.card : ℝ) + 1) / 2 := by
  rw [subsetRankSum_def]
  simp_rw [midrank_eq_half_add_sum_rocIndicator, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  have hsplit : ∑ i ∈ s, ∑ j : ι, rocIndicator (z i) (z j) =
      (∑ i ∈ s, ∑ j ∈ s, rocIndicator (z i) (z j)) +
        ∑ i ∈ s, ∑ j ∈ sᶜ, rocIndicator (z i) (z j) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (Finset.sum_add_sum_compl s (fun j ↦ rocIndicator (z i) (z j))).symm
  rw [hsplit, sum_rocIndicator_diag_sq]; ring

/-- **Wilcoxon–Mann–Whitney Shift Identity (with general ties)**:
`W(x, y) = U(x, y) + |ι₁|(|ι₁| + 1) / 2`. -/
theorem wilcoxonRankSum_eq_mannWhitneyU_add (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum x y =
      mannWhitneyU x y + (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 := by
  rw [wilcoxonRankSum_def, mannWhitneyU_def]
  simp_rw [midrank_eq_half_add_sum_rocIndicator, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_rocIndicator_diag_sq]; simp only [Finset.card_univ]; ring

/-- **Total Rank-Sum Conservation for Two Samples**:
`W(x, y) + W(y, x) = (|ι₁| + |ι₂|)(|ι₁| + |ι₂| + 1) / 2`. -/
theorem wilcoxonRankSum_add_swap (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum x y + wilcoxonRankSum y x =
      ((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ)) *
        ((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ) + 1) / 2 := by
  rw [wilcoxonRankSum_eq_mannWhitneyU_add, wilcoxonRankSum_eq_mannWhitneyU_add]
  linarith [mannWhitneyU_add_swap x y]

/-- Conservation of subset rank-sums across complementary subsets `s` and `sᶜ`. -/
theorem subsetRankSum_add_compl [DecidableEq ι] (z : ι → ℝ) (s : Finset ι) :
    subsetRankSum z s + subsetRankSum z sᶜ =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  rw [subsetRankSum_def, subsetRankSum_def, Finset.sum_add_sum_compl, sum_midrank_univ]

/-- Mann–Whitney `U(x, y)` expressed via the complementary Wilcoxon rank-sum `W(y, x)`. -/
theorem mannWhitneyU_eq_sub_wilcoxonRankSum_swap (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU x y =
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) +
        (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) + 1) / 2 - wilcoxonRankSum y x := by
  linarith [wilcoxonRankSum_eq_mannWhitneyU_add y x, mannWhitneyU_add_swap x y]

/-- Mann–Whitney `U(x, y)` expressed via `W(x, y) - |ι₁|(|ι₁| + 1)/2`. -/
theorem mannWhitneyU_eq_wilcoxonRankSum_sub (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU x y =
      wilcoxonRankSum x y - (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 := by
  linarith [wilcoxonRankSum_eq_mannWhitneyU_add x y]

/-- Range bounds for `wilcoxonRankSum`. -/
theorem wilcoxonRankSum_bounds (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 ≤ wilcoxonRankSum x y ∧
      wilcoxonRankSum x y ≤
        (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 +
          (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by
  have hU0 : 0 ≤ mannWhitneyU x y :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ rocIndicator_nonneg _ _
  have hU1 : mannWhitneyU x y ≤ (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by
    calc mannWhitneyU x y ≤ ∑ _i : ι₁, ∑ _j : ι₂, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ rocIndicator_le_one _ _
      _ = (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [wilcoxonRankSum_eq_mannWhitneyU_add]
  exact ⟨by linarith, by linarith⟩

/-- Minimum characterization for `wilcoxonRankSum` on nonempty samples. -/
theorem wilcoxonRankSum_eq_min_iff [Nonempty ι₁] [Nonempty ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum x y = (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 ↔
      ∀ i j, x i < y j := by
  rw [wilcoxonRankSum_eq_mannWhitneyU_add, mannWhitneyU_eq_card_mul_empiricalAuc]
  have hpos : (0 : ℝ) < (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [add_eq_right, mul_eq_zero, or_iff_right hpos.ne', empiricalAuc_eq_zero_iff]

/-- Maximum characterization for `wilcoxonRankSum` on nonempty samples. -/
theorem wilcoxonRankSum_eq_max_iff [Nonempty ι₁] [Nonempty ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum x y =
      (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 +
        (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) ↔
      ∀ i j, y j < x i := by
  rw [wilcoxonRankSum_eq_mannWhitneyU_add, mannWhitneyU_eq_card_mul_empiricalAuc]
  have hpos : (0 : ℝ) < (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have heq :
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * empiricalAuc x y +
          (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 =
        (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 +
          (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) ↔ empiricalAuc x y = 1 := by
    constructor <;> intro h <;> [nlinarith; (rw [h]; ring)]
  rw [heq, empiricalAuc_eq_one_iff]

/-- Strictly increasing transformations leave `wilcoxonRankSum` invariant. -/
theorem wilcoxonRankSum_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : wilcoxonRankSum (f ∘ x) (f ∘ y) = wilcoxonRankSum x y := by
  have hcomp : Sum.elim (f ∘ x) (f ∘ y) = f ∘ Sum.elim x y := by
    ext z; rcases z with i | j <;> rfl
  simp only [wilcoxonRankSum_def, hcomp, midrank_comp_strictMono hf]

/-- Strictly increasing transformations leave `mannWhitneyU` invariant. -/
theorem mannWhitneyU_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : mannWhitneyU (f ∘ x) (f ∘ y) = mannWhitneyU x y := by
  simp only [mannWhitneyU_def, Function.comp_apply, rocIndicator_comp_strictMono hf]

/-- Reindexing both samples by equivalences leaves `wilcoxonRankSum` invariant. -/
theorem wilcoxonRankSum_comp_equiv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    wilcoxonRankSum (x ∘ e₁) (y ∘ e₂) = wilcoxonRankSum x y := by
  have hcomp : Sum.elim (x ∘ e₁) (y ∘ e₂) = Sum.elim x y ∘ Equiv.sumCongr e₁ e₂ := by
    ext z; rcases z with i | j <;> rfl
  rw [wilcoxonRankSum_def, wilcoxonRankSum_def, hcomp]
  simp_rw [midrank_comp_equiv, Equiv.sumCongr_apply, Sum.map_inl]
  exact Equiv.sum_comp e₁ (fun i ↦ midrank (Sum.elim x y) (Sum.inl i))

/-- Reindexing both samples by equivalences leaves `mannWhitneyU` invariant. -/
theorem mannWhitneyU_comp_equiv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    mannWhitneyU (x ∘ e₁) (y ∘ e₂) = mannWhitneyU x y := by
  rw [mannWhitneyU_def, mannWhitneyU_def]
  calc ∑ i' : ι₁', ∑ j' : ι₂', rocIndicator (x (e₁ i')) (y (e₂ j'))
      = ∑ i' : ι₁', ∑ j : ι₂, rocIndicator (x (e₁ i')) (y j) :=
        Finset.sum_congr rfl fun i' _ ↦ Equiv.sum_comp e₂ (fun j ↦ rocIndicator (x (e₁ i')) (y j))
    _ = ∑ i : ι₁, ∑ j : ι₂, rocIndicator (x i) (y j) :=
        Equiv.sum_comp e₁ (fun i ↦ ∑ j : ι₂, rocIndicator (x i) (y j))

end WilcoxonAndMannWhitney

/-! ### Generalized Euler generating polynomials and quasipartition counts -/

section GeneratingPolynomials

variable {ι : Type*} [Fintype ι]

/-- Number of `k`-element subsets `s ⊆ Finset.univ` with weight sum `∑ i ∈ s, r i = w`. -/
noncomputable def quasipartitionCount (w k : ℕ) (r : ι → ℕ) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ ∑ i ∈ s, r i = w).card

/-- Unfolding formula for `ProbabilityTheory.quasipartitionCount`. -/
theorem quasipartitionCount_def (w k : ℕ) (r : ι → ℕ) :
    quasipartitionCount w k r =
      ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ ∑ i ∈ s, r i = w).card := by
  classical rfl

/-- Number of `k`-element subsets `s ⊆ Finset.univ` with `subsetRankSum x s = w`. -/
noncomputable def rankSumCount (w : ℝ) (k : ℕ) (x : ι → ℝ) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ subsetRankSum x s = w).card

/-- Unfolding formula for `ProbabilityTheory.rankSumCount`. -/
theorem rankSumCount_def (w : ℝ) (k : ℕ) (x : ι → ℝ) :
    rankSumCount w k x =
      ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ subsetRankSum x s = w).card := by
  classical rfl

/-- At `k = 0`, `quasipartitionCount w 0 r` is `1` if `w = 0` and `0` otherwise. -/
@[simp]
theorem quasipartitionCount_zero_card (w : ℕ) (r : ι → ℕ) :
    quasipartitionCount w 0 r = if w = 0 then 1 else 0 := by
  classical
  rw [quasipartitionCount_def, Finset.powersetCard_zero, Finset.filter_singleton]
  split_ifs <;> simp_all [eq_comm]

/-- When `k > Fintype.card ι`, `quasipartitionCount w k r = 0`. -/
@[simp]
theorem quasipartitionCount_eq_zero_of_card_lt {k : ℕ} (hk : Fintype.card ι < k) (w : ℕ)
    (r : ι → ℕ) : quasipartitionCount w k r = 0 := by
  classical
  rw [quasipartitionCount_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk)]; simp

/-- Doubling both `w` and weights `r` preserves `quasipartitionCount`. -/
@[simp]
theorem quasipartitionCount_double_eq (w k : ℕ) (r : ι → ℕ) :
    quasipartitionCount (2 * w) k (fun i ↦ 2 * r i) = quasipartitionCount w k r := by
  classical
  rw [quasipartitionCount_def, quasipartitionCount_def]; congr 1; ext s
  simp only [Finset.mem_filter, ← Finset.mul_sum, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero,
    or_false]

/-- No subset can have doubled weight sum equal to an odd integer `2 * w + 1`. -/
@[simp]
theorem quasipartitionCount_two_mul_add_one_eq_zero (w k : ℕ) (r : ι → ℕ) :
    quasipartitionCount (2 * w + 1) k (fun i ↦ 2 * r i) = 0 := by
  classical
  rw [quasipartitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hsum
  have h2 : ∑ i ∈ s, 2 * r i = 2 * ∑ i ∈ s, r i := (Finset.mul_sum s r 2).symm
  omega

/-- Singleton rank-sum count `rankSumCount w 1 x` equals `#{i | midrank x i = w}`. -/
theorem rankSumCount_one (w : ℝ) (x : ι → ℝ) :
    rankSumCount w 1 x = (Finset.univ.filter fun i : ι ↦ midrank x i = w).card := by
  classical
  rw [rankSumCount_def, Finset.powersetCard_one, Finset.filter_map, Finset.card_map]
  congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [subsetRankSum_def]

/-- Exact bridge between real half-integer rank-sum counts and `quasipartitionCount`. -/
theorem rankSumCount_eq_quasipartitionCount_of_half (m k : ℕ) (x : ι → ℝ) :
    rankSumCount ((m : ℝ) / 2) k x = quasipartitionCount m k (midrankTwo x) := by
  classical
  rw [rankSumCount_def, quasipartitionCount_def]; congr 1; ext s
  simp only [Finset.mem_filter, subsetRankSum_eq_half_subsetRankSumTwo, subsetRankSumTwo]
  constructor
  · rintro ⟨hs, hsum⟩; refine ⟨hs, ?_⟩
    exact_mod_cast (show ((∑ i ∈ s, midrankTwo x i : ℕ) : ℝ) = (m : ℝ) by linarith)
  · rintro ⟨hs, hsum⟩; refine ⟨hs, ?_⟩; rw [hsum]

/-- If `w` is not half of any natural number, `rankSumCount w k x = 0`. -/
theorem rankSumCount_eq_zero_of_forall_ne {w : ℝ} {k : ℕ} {x : ι → ℝ}
    (h : ∀ m : ℕ, w ≠ (m : ℝ) / 2) : rankSumCount w k x = 0 := by
  classical
  rw [rankSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _; rw [subsetRankSum_eq_half_subsetRankSumTwo]; exact (h (subsetRankSumTwo x s)).symm

/-- Generalized bivariate Euler generating polynomial `G_r(x, z) = ∏ i, (1 + z * x ^ (r i))`
in `(A[X])[X]`. -/
noncomputable def rankEulerPoly (A : Type*) [CommSemiring A] (r : ι → ℕ) : (A[X])[X] :=
  ∏ i : ι, (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ r i))

/-- Unfolding formula for `ProbabilityTheory.rankEulerPoly`. -/
theorem rankEulerPoly_def (A : Type*) [CommSemiring A] (r : ι → ℕ) :
    rankEulerPoly A r =
      ∏ i : ι, (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ r i)) := rfl

/-- Extraction of the `z^k`-coefficient of `rankEulerPoly A r`. -/
theorem rankEulerPoly_coeff_z (A : Type*) [CommSemiring A] (r : ι → ℕ) (k : ℕ) :
    (rankEulerPoly A r).coeff k =
      ∑ s ∈ Finset.univ.powersetCard k, (Polynomial.X : A[X]) ^ (∑ i ∈ s, r i) := by
  classical
  rw [rankEulerPoly_def, Finset.prod_one_add]
  have hterm : ∀ s : Finset ι,
      ∏ i ∈ s, (Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ r i)) =
        Polynomial.C ((Polynomial.X : A[X]) ^ (∑ i ∈ s, r i)) * Polynomial.X ^ s.card := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_pow_eq_pow_sum,
      mul_comm]
  simp_rw [hterm, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s.card = k
  · rw [ite_eq_left hs.symm, ite_eq_left hs]
  · rw [ite_eq_right (fun h ↦ hs h.symm), ite_eq_right hs]

/-- Extraction of the `(z^k, x^w)`-coefficient of `rankEulerPoly A r`. -/
theorem rankEulerPoly_coeff_z_coeff_x (A : Type*) [CommSemiring A] (r : ι → ℕ) (k w : ℕ) :
    ((rankEulerPoly A r).coeff k).coeff w = (quasipartitionCount w k r : A) := by
  classical
  rw [rankEulerPoly_coeff_z, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [quasipartitionCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : ∑ i ∈ s, r i = w
  · rw [ite_eq_left h.symm, ite_eq_left h, Nat.cast_one]
  · rw [ite_eq_right (fun h' ↦ h h'.symm), ite_eq_right h, Nat.cast_zero]

/-- Specialization of `rankEulerPoly_coeff_z_coeff_x` to doubled midranks `midrankTwo x`. -/
theorem rankEulerPoly_midrankTwo_coeff_z_coeff_x (A : Type*) [CommSemiring A] (x : ι → ℝ)
    (k w : ℕ) :
    ((rankEulerPoly A (midrankTwo x)).coeff k).coeff w =
      (rankSumCount ((w : ℝ) / 2) k x : A) := by
  rw [rankEulerPoly_coeff_z_coeff_x, rankSumCount_eq_quasipartitionCount_of_half]

/-- Iterated `z`-derivative identity at `z = 0` for `rankEulerPoly`. -/
theorem rankEulerPoly_iterate_derivative_eval_zero (A : Type*) [CommSemiring A] (r : ι → ℕ)
    (k : ℕ) :
    (Polynomial.derivative^[k] (rankEulerPoly A r)).eval 0 =
      (Nat.factorial k) • (rankEulerPoly A r).coeff k := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self]

/-- Over any characteristic-zero field `F`, `(k!)⁻¹ • (derivative^[k] G_r)(0)` equals
`(G_r).coeff k`. -/
theorem rankEulerPoly_coeff_z_eq_smul_iterate_derivative_eval_zero
    (F : Type*) [Field F] [CharZero F] (r : ι → ℕ) (k : ℕ) :
    (Nat.factorial k : F)⁻¹ • (Polynomial.derivative^[k] (rankEulerPoly F r)).eval 0 =
      (rankEulerPoly F r).coeff k := by
  rw [rankEulerPoly_iterate_derivative_eval_zero, ← Nat.cast_smul_eq_nsmul (R := F),
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

end GeneratingPolynomials

/-! ### Exact null distribution, uniform measure bridge, and null moments -/

section NullDistribution

/-- Uniform probability measure on `n₁`-element subsets `Finset.univ.powersetCard n₁`. -/
noncomputable def nullSubsetMeasure (ι : Type*) [Fintype ι] (n₁ : ℕ) : Measure (Finset ι) :=
  Measure.uniformOfFinset ((Finset.univ : Finset ι).powersetCard n₁)

/-- Unfolding formula for `ProbabilityTheory.nullSubsetMeasure`. -/
theorem nullSubsetMeasure_def (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    nullSubsetMeasure ι n₁ = Measure.uniformOfFinset ((Finset.univ : Finset ι).powersetCard n₁) :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- Whenever `n₁ ≤ Fintype.card ι`, `nullSubsetMeasure ι n₁` is a probability measure. -/
theorem isProbabilityMeasure_nullSubsetMeasure {n₁ : ℕ} (hn : n₁ ≤ Fintype.card ι) :
    IsProbabilityMeasure (nullSubsetMeasure ι n₁) := by
  refine ⟨?_⟩
  rw [nullSubsetMeasure_def, Measure.uniformOfFinset_apply (Set.univ : Set (Finset ι))]
  have hpos : 0 < (Fintype.card ι).choose n₁ := Nat.choose_pos hn
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_powersetCard, Finset.card_univ]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Exact random-subset null probability mass that a uniformly chosen `n₁`-element subset of
`z : ι → ℝ` attains rank-sum `w`. -/
noncomputable def nullRankSumProb (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) : ℝ :=
  (rankSumCount w n₁ z : ℝ) / ((Fintype.card ι).choose n₁ : ℝ)

/-- Unfolding formula for `ProbabilityTheory.nullRankSumProb`. -/
theorem nullRankSumProb_def (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) :
    nullRankSumProb z n₁ w = (rankSumCount w n₁ z : ℝ) / ((Fintype.card ι).choose n₁ : ℝ) := rfl

/-- `nullRankSumProb` is always nonnegative. -/
theorem nullRankSumProb_nonneg (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) : 0 ≤ nullRankSumProb z n₁ w := by
  rw [nullRankSumProb_def]; positivity

/-- `nullRankSumProb` is bounded above by `1`. -/
theorem nullRankSumProb_le_one (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) : nullRankSumProb z n₁ w ≤ 1 := by
  rw [nullRankSumProb_def]
  by_cases hn : n₁ ≤ Fintype.card ι
  · have hpos : (0 : ℝ) < (Fintype.card ι).choose n₁ := Nat.cast_pos.mpr (Nat.choose_pos hn)
    rw [div_le_one hpos, rankSumCount_def]
    have hle := Finset.card_filter_le ((Finset.univ : Finset ι).powersetCard n₁)
      (fun s ↦ subsetRankSum z s = w)
    rw [Finset.card_powersetCard, Finset.card_univ] at hle; exact_mod_cast hle
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hn)]

/-- `nullRankSumProb` takes values in `[0, 1]`. -/
theorem nullRankSumProb_mem_Icc (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) :
    nullRankSumProb z n₁ w ∈ Set.Icc 0 1 :=
  ⟨nullRankSumProb_nonneg z n₁ w, nullRankSumProb_le_one z n₁ w⟩

/-- When `n₁ > Fintype.card ι`, `nullRankSumProb z n₁ w = 0`. -/
@[simp]
theorem nullRankSumProb_eq_zero_of_card_lt {n₁ : ℕ} (hn : Fintype.card ι < n₁) (z : ι → ℝ)
    (w : ℝ) : nullRankSumProb z n₁ w = 0 := by
  rw [nullRankSumProb_def, Nat.choose_eq_zero_of_lt hn]; simp

/-- Summing `nullRankSumProb z n₁ w` over the image of `subsetRankSum z` equals `1`. -/
theorem sum_nullRankSumProb_image_eq_one (z : ι → ℝ) {n₁ : ℕ} (hn : n₁ ≤ Fintype.card ι) :
    ∑ w ∈ ((Finset.univ : Finset ι).powersetCard n₁).image (subsetRankSum z),
        nullRankSumProb z n₁ w = 1 := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card ι).choose n₁ := Nat.cast_pos.mpr (Nat.choose_pos hn)
  simp_rw [nullRankSumProb_def, rankSumCount_def, ← Finset.sum_div]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι).powersetCard n₁)
    (t := ((Finset.univ : Finset ι).powersetCard n₁).image (subsetRankSum z))
    (g := subsetRankSum z) (fun s hs ↦ Finset.mem_image_of_mem _ hs) (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ] at hfib
  have hreal :
      ∑ w ∈ ((Finset.univ : Finset ι).powersetCard n₁).image (subsetRankSum z),
          ((((Finset.univ : Finset ι).powersetCard n₁).filter fun s : Finset ι ↦
            subsetRankSum z s = w).card : ℝ) = ((Fintype.card ι).choose n₁ : ℝ) := by
    exact_mod_cast hfib
  rw [hreal, div_self hpos.ne']

/-- Summing `nullRankSumProb z n₁ (m / 2)` over `m ≤ |ι| * (|ι| + 1)` equals `1`. -/
theorem sum_range_nullRankSumProb_half_eq_one (z : ι → ℝ) {n₁ : ℕ}
    (hn : n₁ ≤ Fintype.card ι) :
    ∑ m ∈ Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1),
        nullRankSumProb z n₁ ((m : ℝ) / 2) = 1 := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card ι).choose n₁ := Nat.cast_pos.mpr (Nat.choose_pos hn)
  simp_rw [nullRankSumProb_def, rankSumCount_eq_quasipartitionCount_of_half,
    quasipartitionCount_def, ← Finset.sum_div]
  have hmaps : ∀ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
      ∑ i ∈ s, midrankTwo z i ∈ Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1) := by
    intro s _; rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
      (sum_midrankTwo_univ z).le
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι).powersetCard n₁)
    (t := Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1))
    (g := fun s ↦ ∑ i ∈ s, midrankTwo z i) hmaps (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ] at hfib
  have hreal :
      ∑ m ∈ Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1),
          ((((Finset.univ : Finset ι).powersetCard n₁).filter fun s : Finset ι ↦
            ∑ i ∈ s, midrankTwo z i = m).card : ℝ) = ((Fintype.card ι).choose n₁ : ℝ) := by
    exact_mod_cast hfib
  rw [hreal, div_self hpos.ne']

/-- Identification of `nullRankSumProb z n₁ w` with the real mass under `nullSubsetMeasure`. -/
theorem nullRankSumProb_eq_measureReal_nullSubsetMeasure (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) :
    nullRankSumProb z n₁ w =
      (nullSubsetMeasure ι n₁).real {s : Finset ι | subsetRankSum z s = w} := by
  classical
  rw [nullRankSumProb_def, rankSumCount_def, nullSubsetMeasure_def, measureReal_def,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_powersetCard, Finset.card_univ]
  rfl

/-- Pushforward-law formulation of `nullRankSumProb`. -/
theorem nullRankSumProb_eq_measureReal_map (z : ι → ℝ) (n₁ : ℕ) (w : ℝ) :
    nullRankSumProb z n₁ w = ((nullSubsetMeasure ι n₁).map (subsetRankSum z)).real {w} := by
  have hm : Measurable (subsetRankSum z) := .of_discrete
  rw [nullRankSumProb_eq_measureReal_nullSubsetMeasure, measureReal_def, measureReal_def,
    Measure.map_apply hm (measurableSet_singleton w)]
  rfl

/-- Bochner integral bridge under `nullSubsetMeasure ι n₁`. -/
theorem integral_nullSubsetMeasure_eq_div_choose (n₁ : ℕ) (f : Finset ι → ℝ) :
    ∫ s, f s ∂(nullSubsetMeasure ι n₁) =
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, f s) / ((Fintype.card ι).choose n₁ : ℝ) := by
  rw [nullSubsetMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    inv_mul_eq_div]

private lemma choose_pred_eq_mul_div (N k : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
  have hnat := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
  rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hk] at hnat
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  push_cast at hreal; linarith

private lemma choose_sub_two_eq_mul (N k : ℕ) (hk : 2 ≤ k) (hN : 2 ≤ N) :
    (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * (N.choose k : ℝ) := by
  have h1 : (N - 1) * ((N - 2).choose (k - 2)) = (k - 1) * ((N - 1).choose (k - 1)) := by
    have h := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
    rw [show N - 2 + 1 = N - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h; linarith
  have h2 : N * ((N - 1).choose (k - 1)) = k * (N.choose k) := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
    rw [show N - 1 + 1 = N by omega, show k - 1 + 1 = k by omega] at h; linarith
  have hnat : N * (N - 1) * ((N - 2).choose (k - 2)) = k * (k - 1) * (N.choose k) := by
    calc N * (N - 1) * ((N - 2).choose (k - 2)) = N * ((N - 1) * ((N - 2).choose (k - 2))) := by
          ring
      _ = N * ((k - 1) * ((N - 1).choose (k - 1))) := by rw [h1]
      _ = (k - 1) * (N * ((N - 1).choose (k - 1))) := by ring
      _ = (k - 1) * (k * (N.choose k)) := by rw [h2]
      _ = k * (k - 1) * (N.choose k) := by ring
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  push_cast [show 1 ≤ N by omega, show 1 ≤ k by omega] at hreal; exact hreal

/-- Exact sum of subset sums `∑ s ∈ powersetCard k, ∑ i ∈ s, a i`. -/
theorem sum_powersetCard_sum (a : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∑ i ∈ s, a i =
      ((Fintype.card ι - 1).choose (k - 1) : ℝ) * (if k = 0 then 0 else ∑ i : ι, a i) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hswap : ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∑ i ∈ s, a i =
        ∑ i : ι,
          (((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s).card : ℝ) * a i := by
      simp_rw [fun s : Finset ι ↦ show ∑ i ∈ s, a i = ∑ i : ι, (if i ∈ s then a i else 0) by
        rw [Finset.sum_ite_mem, Finset.univ_inter]]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ i : ι, ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s).card =
        (Fintype.card ι - 1).choose (k - 1) := fun i ↦ by
      have hflt : ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s) =
          ((Finset.univ : Finset ι).powersetCard k).filter ({i} ⊆ ·) := by
        ext s; simp [Finset.singleton_subset_iff]
      rw [hflt, Finset.card_filter_powersetCard_subset {i} Finset.univ k (Finset.subset_univ _)
        (by rw [Finset.card_singleton]; exact hk_pos), Finset.card_univ, Finset.card_singleton]
    have hsum_eq : ∑ i : ι, (((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s).card :
        ℝ) * a i = ((Fintype.card ι - 1).choose (k - 1) : ℝ) * ∑ i : ι, a i := by
      calc ∑ i : ι, (((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s).card : ℝ) *
            a i
          = ∑ i : ι, ((Fintype.card ι - 1).choose (k - 1) : ℝ) * a i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcard i]
        _ = ((Fintype.card ι - 1).choose (k - 1) : ℝ) * ∑ i : ι, a i :=
            (Finset.mul_sum Finset.univ a _).symm
    rw [hswap, hsum_eq, ite_eq_right hk_pos.ne']

/-- Exact finite-population variance identity for subset sums over `powersetCard k`. -/
theorem variance_powersetCard_sum (a : ι → ℝ) {k : ℕ}
    (hN2 : 2 ≤ Fintype.card ι) (hk : k ≤ Fintype.card ι) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
        (∑ i ∈ s, a i - (k : ℝ) * ((∑ i : ι, a i) / (Fintype.card ι : ℝ))) ^ 2) /
      ((Fintype.card ι).choose k : ℝ) =
      (k : ℝ) * ((Fintype.card ι : ℝ) - (k : ℝ)) / ((Fintype.card ι : ℝ) - 1) *
        ((∑ i : ι, a i ^ 2) / (Fintype.card ι : ℝ) -
          ((∑ i : ι, a i) / (Fintype.card ι : ℝ)) ^ 2) := by
  classical
  let N := Fintype.card ι
  let S₁ := ∑ i : ι, a i
  let S₂ := ∑ i : ι, a i ^ 2
  let μ := (k : ℝ) * (S₁ / (N : ℝ))
  change (∑ s ∈ (Finset.univ : Finset ι).powersetCard k, (∑ i ∈ s, a i - μ) ^ 2) /
      (N.choose k : ℝ) =
    (k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) * (S₂ / (N : ℝ) - (S₁ / (N : ℝ)) ^ 2)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hchoose_pos : (0 : ℝ) < N.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [μ]
  · have hsum1 : ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∑ i ∈ s, a i =
        (N.choose k : ℝ) * μ := by
      rw [sum_powersetCard_sum a hk, ite_eq_right hk1.ne']
      have hc := choose_pred_eq_mul_div N k hk1 (by omega)
      calc ((N - 1).choose (k - 1) : ℝ) * S₁
          = ((N : ℝ) * ((N - 1).choose (k - 1) : ℝ)) * (S₁ / (N : ℝ)) := by
            field_simp [hN_pos.ne']
        _ = (k : ℝ) * (N.choose k : ℝ) * (S₁ / (N : ℝ)) := by rw [hc]
        _ = (N.choose k : ℝ) * μ := by simp only [μ]; ring
    have hdiag : ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∑ i ∈ s, a i ^ 2 =
        ((N - 1).choose (k - 1) : ℝ) * S₂ := by
      simpa [hk1.ne'] using sum_powersetCard_sum (fun i ↦ a i ^ 2) hk
    have hoff_diag :
        ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j =
          (if k < 2 then 0 else ((N - 2).choose (k - 2) : ℝ) * (S₁ ^ 2 - S₂)) := by
      by_cases hk2 : k < 2
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        rw [Finset.sum_eq_zero (fun s hs ↦ by
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2; simp),
          ite_eq_left (by omega : 1 < 2)]
      · have hk2' : 2 ≤ k := not_lt.mp hk2
        rw [ite_eq_right hk2]
        have hpair_prod : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, a i * a j = S₁ ^ 2 - S₂ := by
          have htot : ∑ i : ι, ∑ j : ι, a i * a j = S₁ ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [sq]
          calc ∑ i : ι, ∑ j ∈ Finset.univ.erase i, a i * a j
              = ∑ i : ι, (∑ j : ι, a i * a j - a i ^ 2) := Finset.sum_congr rfl fun i _ ↦ by
                rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a i * a j) (Finset.mem_univ i), sq]
                ring
            _ = S₁ ^ 2 - S₂ := by rw [Finset.sum_sub_distrib, htot]
        have hswap :
            ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
                ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j =
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                (((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s ∧ j ∈ s).card :
                  ℝ) * (a i * a j) := by
          have hite : ∀ s : Finset ι, ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j =
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (if i ∈ s ∧ j ∈ s then a i * a j else 0) :=
            fun s ↦ by
            have h1 : ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j =
                ∑ i ∈ s, ∑ j ∈ Finset.univ.erase i, (if j ∈ s then a i * a j else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
                ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
            rw [h1, show ∑ i ∈ s, ∑ j ∈ Finset.univ.erase i, (if j ∈ s then a i * a j else 0) =
                ∑ i : ι, if i ∈ s then
                  ∑ j ∈ Finset.univ.erase i, (if j ∈ s then a i * a j else 0) else 0 from by
                rw [Finset.sum_ite_mem, Finset.univ_inter]]
            exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [hi]
          simp_rw [hite]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard2 : ∀ (i : ι), ∀ j ∈ Finset.univ.erase i,
            ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s ∧ j ∈ s).card =
              (N - 2).choose (k - 2) := fun i j hj ↦ by
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hflt : ((Finset.univ.powersetCard k).filter fun s : Finset ι ↦ i ∈ s ∧ j ∈ s) =
              ((Finset.univ : Finset ι).powersetCard k).filter ({i, j} ⊆ ·) := by
            ext s; simp [Finset.insert_subset_iff]
          rw [hflt, Finset.card_filter_powersetCard_subset {i, j} Finset.univ k (by simp)
            (by rw [Finset.card_pair hne]; exact hk2')]
          simp [Finset.card_pair hne, N]
        rw [hswap]
        have hinner : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (((Finset.univ.powersetCard k).filter fun s : Finset ι ↦
              i ∈ s ∧ j ∈ s).card : ℝ) * (a i * a j) =
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ((N - 2).choose (k - 2) : ℝ) * (a i * a j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hcard2 i j hj]
        rw [hinner]
        have hmul : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ((N - 2).choose (k - 2) : ℝ) * (a i * a j) =
            ((N - 2).choose (k - 2) : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, a i * a j := by
          simp_rw [← Finset.mul_sum]
        rw [hmul, hpair_prod]
    have hsq_expand : ∀ s : Finset ι,
        (∑ i ∈ s, a i) ^ 2 = (∑ i ∈ s, a i ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j := fun s ↦ by
      rw [sq, Finset.sum_mul]
      have hs : ∑ i ∈ s, a i * ∑ j ∈ s, a j =
          ∑ i ∈ s, (a i ^ 2 + ∑ j ∈ s.erase i, a i * a j) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun j ↦ a i * a j) hi, sq]
      rw [hs, Finset.sum_add_distrib]
    have hvar_expand :
        ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, (∑ i ∈ s, a i - μ) ^ 2 =
          (∑ s ∈ (Finset.univ : Finset ι).powersetCard k, (∑ i ∈ s, a i) ^ 2) -
            (N.choose k : ℝ) * μ ^ 2 := by
      simp_rw [show ∀ s : Finset ι,
          (∑ i ∈ s, a i - μ) ^ 2 = (∑ i ∈ s, a i) ^ 2 - 2 * μ * (∑ i ∈ s, a i) + μ ^ 2 from
        fun s ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1,
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hvar_expand]; simp_rw [hsq_expand, Finset.sum_add_distrib]; rw [hdiag, hoff_diag]
    have hc1' : ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) / (N : ℝ) := by
      rw [eq_div_iff hN_pos.ne', mul_comm, choose_pred_eq_mul_div N k hk1 (by omega)]
    by_cases hk2 : k < 2
    · have hk_eq : k = 1 := by omega
      subst hk_eq; rw [ite_eq_left (by omega : 1 < 2), add_zero]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, μ]
      field_simp [hN_pos.ne', hN1_ne]
    · have hk2' : 2 ≤ k := not_lt.mp hk2
      rw [ite_eq_right hk2]
      have hc2' : ((N - 2).choose (k - 2) : ℝ) =
          (k : ℝ) * ((k : ℝ) - 1) * (N.choose k : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
        rw [← choose_sub_two_eq_mul N k hk2' hN2]; field_simp [hN_pos.ne', hN1_ne]
      rw [hc1', hc2']; simp only [μ]; field_simp [hN_pos.ne', hN1_ne, hchoose_pos.ne']; ring

/-- Total sum of `subsetRankSum z s` over `powersetCard n₁`. -/
theorem sum_powersetCard_subsetRankSum (z : ι → ℝ) {n₁ : ℕ} (hn : n₁ ≤ Fintype.card ι) :
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, subsetRankSum z s =
      ((Fintype.card ι).choose n₁ : ℝ) * (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  simp_rw [subsetRankSum_def]; rw [sum_powersetCard_sum (midrank z) hn, sum_midrank_univ]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn1
  · simp
  · rw [ite_eq_right hn1.ne']
    have hc := choose_pred_eq_mul_div (Fintype.card ι) n₁ hn1 (le_trans hn1 hn)
    calc ((Fintype.card ι - 1).choose (n₁ - 1) : ℝ) *
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2)
        = ((Fintype.card ι : ℝ) * ((Fintype.card ι - 1).choose (n₁ - 1) : ℝ)) *
            (((Fintype.card ι : ℝ) + 1) / 2) := by ring
      _ = (n₁ : ℝ) * ((Fintype.card ι).choose n₁ : ℝ) * (((Fintype.card ι : ℝ) + 1) / 2) := by
          rw [hc]
      _ = ((Fintype.card ι).choose n₁ : ℝ) * (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by ring

/-- Exact finite-population null expectation of `subsetRankSum z`: `n₁ * (N + 1) / 2`. -/
theorem mean_subsetRankSum_powersetCard (z : ι → ℝ) {n₁ : ℕ} (hn : n₁ ≤ Fintype.card ι) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, subsetRankSum z s) /
        ((Fintype.card ι).choose n₁ : ℝ) =
      (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  have hpos : (0 : ℝ) < (Fintype.card ι).choose n₁ := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [sum_powersetCard_subsetRankSum z hn]; field_simp [hpos.ne']

/-- Bochner expectation of `subsetRankSum z` under `nullSubsetMeasure ι n₁`. -/
theorem integral_subsetRankSum_nullSubsetMeasure (z : ι → ℝ) {n₁ : ℕ}
    (hn : n₁ ≤ Fintype.card ι) :
    ∫ s, subsetRankSum z s ∂(nullSubsetMeasure ι n₁) =
      (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  rw [integral_nullSubsetMeasure_eq_div_choose, mean_subsetRankSum_powersetCard z hn]

/-- **Tie-Adjusted Exact Null Variance of Subset Rank-Sum** (general ties). -/
theorem variance_subsetRankSum_powersetCard (z : ι → ℝ) {n₁ : ℕ}
    (hN2 : 2 ≤ Fintype.card ι) (hn : n₁ ≤ Fintype.card ι) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
        (subsetRankSum z s - (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2) ^ 2) /
      ((Fintype.card ι).choose n₁ : ℝ) =
      (n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / ((Fintype.card ι : ℝ) - 1) *
        ((∑ i : ι, (midrank z i) ^ 2) / (Fintype.card ι : ℝ) -
          ((Fintype.card ι : ℝ) + 1) ^ 2 / 4) := by
  have h := variance_powersetCard_sum (midrank z) hN2 hn
  have hN_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hmean : (∑ i : ι, midrank z i) / (Fintype.card ι : ℝ) = ((Fintype.card ι : ℝ) + 1) / 2 := by
    rw [sum_midrank_univ]; field_simp [hN_pos.ne']
  have hsub : ((Fintype.card ι - n₁ : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (n₁ : ℝ) := by
    rw [Nat.cast_sub hn]
  simp_rw [subsetRankSum_def, hmean] at h ⊢
  rw [hsub, show (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 =
      (n₁ : ℝ) * (((Fintype.card ι : ℝ) + 1) / 2) by ring, h]; ring

/-- Bochner variance of `subsetRankSum z` under `nullSubsetMeasure ι n₁` for general ties. -/
theorem integral_sq_sub_subsetRankSum_nullSubsetMeasure (z : ι → ℝ) {n₁ : ℕ}
    (hN2 : 2 ≤ Fintype.card ι) (hn : n₁ ≤ Fintype.card ι) :
    ∫ s, (subsetRankSum z s - (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2) ^ 2
        ∂(nullSubsetMeasure ι n₁) =
      (n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / ((Fintype.card ι : ℝ) - 1) *
        ((∑ i : ι, (midrank z i) ^ 2) / (Fintype.card ι : ℝ) -
          ((Fintype.card ι : ℝ) + 1) ^ 2 / 4) := by
  rw [integral_nullSubsetMeasure_eq_div_choose, variance_subsetRankSum_powersetCard z hN2 hn]

/-- **Classical Untied Null Variance of Wilcoxon Rank-Sum**: `n₁ * (N - n₁) * (N + 1) / 12`. -/
theorem variance_subsetRankSum_powersetCard_of_injective {z : ι → ℝ} (hz : Function.Injective z)
    {n₁ : ℕ} (hN2 : 2 ≤ Fintype.card ι) (hn : n₁ ≤ Fintype.card ι) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
        (subsetRankSum z s - (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2) ^ 2) /
      ((Fintype.card ι).choose n₁ : ℝ) =
      (n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) * ((Fintype.card ι : ℝ) + 1) / 12 := by
  rw [variance_subsetRankSum_powersetCard z hN2 hn, sum_midrank_sq_of_injective hz]
  have hN_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hN1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have h1N : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 1 < Fintype.card ι)
    linarith
  field_simp [hN_pos.ne', hN1_ne]; ring

end NullDistribution

end ProbabilityTheory
