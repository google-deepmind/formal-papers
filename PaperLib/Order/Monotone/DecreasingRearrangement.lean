/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Decreasing Rearrangements of Vanishing Positive Sequences

This module constructs and develops the decreasing rearrangement `Sequence.decRearr` of any
strictly positive real sequence `a : ℕ → ℝ` converging to `0`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Strict rank order (`Sequence.rankLt`)**: index `i` strictly precedes `j` whenever
   `a j < a i`, or `a i = a j` and `i < j`. This relation is irreflexive, transitive,
   asymmetric, and trichotomous on `ℕ`.
2. **Rank bijection (`Sequence.rankSeq`)**: because `a j > 0` and `a i → 0`, only finitely many
   indices `i` satisfy `Sequence.rankLt a i j` (`Sequence.finite_setOf_rankLt`). Counting those
   strict predecessors defines `Sequence.rankSeq a ha_pos ha_lim : ℕ → ℕ`, which is strictly
   order-preserving with respect to `Sequence.rankLt a`, injective, and surjective onto `ℕ`.
3. **Decreasing permutation and rearrangement (`Sequence.decPerm`, `Sequence.decRearr`)**:
   inverting `Sequence.rankSeq` yields a permutation `Sequence.decPerm a ha_pos ha_lim` of `ℕ`
   such that `Sequence.decRearr a ha_pos ha_lim := a ∘ Sequence.decPerm a ha_pos ha_lim` is
   antitone, strictly positive, converges to `0`, majorizes every `m`-element subset sum via its
   first `m` partial sums (with attainment), and preserves summability, `HasSum`, and `tsum`
   (including compositions `∑' k, f (decRearr ... k)`).
4. **Fixed-point and separation properties**: already-antitone sequences are fixed by
   `Sequence.decRearr` (`Sequence.decRearr_eq_self_of_antitone`), exemplified by the geometric
   sequence `k ↦ (1 / 2 : ℝ) ^ k`, whereas the strictly increasing sequence
   `k ↦ 1 - (1 / 2 : ℝ) ^ (k + 1)` fails `Tendsto a atTop (nhds 0)` and admits no permutation
   making `a ∘ σ` antitone.

## Main definitions

- `Sequence.rankLt`: strict rank comparison on `ℕ` induced by `a : ℕ → ℝ`.
- `Sequence.rankSeq`: rank bijection mapping `j : ℕ` to the number of `rankLt a`-predecessors.
- `Sequence.decPerm`: canonical permutation of `ℕ` placing `a` in non-increasing order.
- `Sequence.decRearr`: decreasing rearrangement `a ∘ Sequence.decPerm a ha_pos ha_lim`.

## Main results

- `Sequence.rankLt_irrefl`, `Sequence.rankLt_trans`, `Sequence.rankLt_asymm`,
  `Sequence.rankLt_trichotomous`, `Sequence.le_of_rankLt`, `Sequence.le_of_not_rankLt`,
  `Sequence.rankLt_of_lt`: strict total order properties of `Sequence.rankLt`.
- `Sequence.finite_setOf_rankLt`, `Sequence.rankSeq_lt_rankSeq`, `Sequence.rankSeq_lt_iff_rankLt`,
  `Sequence.rankSeq_injective`, `Sequence.rankSeq_surjective`, `Sequence.rankSeq_bijective`,
  `Sequence.rankSeq_decPerm`, `Sequence.decPerm_rankSeq`, `Sequence.decPerm_symm_apply`:
  finiteness of predecessors, order-isomorphism, and bijectivity of `Sequence.rankSeq` and
  `Sequence.decPerm`.
- `Sequence.perm_tendsto_atTop`, `Sequence.decRearr_antitone`, `Sequence.decRearr_pos`,
  `Sequence.tendsto_decRearr_zero`: monotonicity, positivity, and vanishing limit of
  `Sequence.decRearr`.
- `Sequence.sum_le_sum_range_decRearr`, `Sequence.exists_finset_card_eq_sum_decRearr`:
  majorization of arbitrary `m`-element subset sums by prefix sums of `Sequence.decRearr` and
  equality attainment.
- `Sequence.summable_decRearr_iff`, `Sequence.hasSum_decRearr_iff`, `Sequence.tsum_comp_decRearr`,
  `Sequence.tsum_decRearr`: invariance of summability, `HasSum`, and `tsum`.
- `Sequence.decPerm_eq_refl_of_antitone`, `Sequence.decRearr_eq_self_of_antitone`,
  `Sequence.rankSeq_comp_perm_of_strictAnti`, `Sequence.decPerm_comp_perm_of_strictAnti`,
  `Sequence.decRearr_comp_perm_of_strictAnti`: fixed-point and permutation-invariance laws.
- `Sequence.exists_decRearr_geometric_witness`, `Sequence.not_antitone_comp_perm_of_strictMono`,
  `Sequence.exists_strictMono_no_antitone_perm`: concrete geometric evaluation and sharpness of the
  vanishing hypothesis.

## References

- C. Bennett and R. Sharpley, *Interpolation of Operators*, Pure and Applied Mathematics **129**,
  Academic Press, Boston, 1988, `doi:10.1016/s0079-8169(08)x6053-2`.
- A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer Series in Statistics, Springer, New York, 2010,
  `doi:10.1007/978-0-387-68276-1`.
* Volodymyr Braiman, Anatoliy Malyarenko, Yuliya Mishura, Yevheniia Anastasiia Rudyk,
  *Properties of Shannon and R\'{e}nyi entropies of the Poisson distribution as the functions of
  intensity parameter*, arXiv:2403.08805 (2024) (source licensed under CC BY 4.0).

## Tags

decreasing rearrangement, rank order, majorization, equimeasurable, infinite sum
-/

public section

namespace Sequence

section RankOrder

/-- Strict rank comparison on `ℕ` induced by `a : ℕ → ℝ`: index `i` strictly precedes `j`
whenever `a j < a i`, or `a i = a j` and `i < j`. -/
@[expose]
def rankLt (a : ℕ → ℝ) (i j : ℕ) : Prop :=
  a j < a i ∨ (a i = a j ∧ i < j)

/-- Definitional equality for `rankLt`. -/
lemma rankLt_def (a : ℕ → ℝ) (i j : ℕ) :
    rankLt a i j = (a j < a i ∨ (a i = a j ∧ i < j)) :=
  rfl

/-- Unfolding equivalence for `rankLt`. -/
@[simp, grind =]
lemma rankLt_iff (a : ℕ → ℝ) (i j : ℕ) :
    rankLt a i j ↔ a j < a i ∨ (a i = a j ∧ i < j) :=
  Iff.rfl

/-- The strict rank comparison `rankLt a` is irreflexive on `ℕ`. -/
theorem rankLt_irrefl (a : ℕ → ℝ) (i : ℕ) : ¬ rankLt a i i := by
  rintro (hlt | ⟨-, hilt⟩)
  · exact lt_irrefl (a i) hlt
  · exact lt_irrefl i hilt

/-- The strict rank comparison `rankLt a` is transitive on `ℕ`. -/
theorem rankLt_trans {a : ℕ → ℝ} {i j k : ℕ} (hij : rankLt a i j) (hjk : rankLt a j k) :
    rankLt a i k := by
  simp only [rankLt_iff] at hij hjk ⊢
  rcases hij with hij | ⟨hij_eq, hij_lt⟩ <;> rcases hjk with hjk | ⟨hjk_eq, hjk_lt⟩
  · exact Or.inl (lt_trans hjk hij)
  · rw [← hjk_eq]
    exact Or.inl hij
  · rw [hij_eq]
    exact Or.inl hjk
  · exact Or.inr ⟨hij_eq.trans hjk_eq, lt_trans hij_lt hjk_lt⟩

/-- The strict rank comparison `rankLt a` is asymmetric on `ℕ`. -/
theorem rankLt_asymm {a : ℕ → ℝ} {i j : ℕ} (hij : rankLt a i j) : ¬ rankLt a j i :=
  fun hji ↦ rankLt_irrefl a i (rankLt_trans hij hji)

/-- The strict rank comparison `rankLt a` is trichotomous on `ℕ`. -/
theorem rankLt_trichotomous (a : ℕ → ℝ) (i j : ℕ) :
    rankLt a i j ∨ i = j ∨ rankLt a j i := by
  rcases lt_trichotomy (a i) (a j) with hlt | heq | hgt
  · exact Or.inr (Or.inr (Or.inl hlt))
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Or.inr ⟨heq, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hji⟩))
  · exact Or.inl (Or.inl hgt)

/-- If `i` precedes `j` under `rankLt a`, then `a j ≤ a i`. -/
lemma le_of_rankLt {a : ℕ → ℝ} {i j : ℕ} (hij : rankLt a i j) : a j ≤ a i := by
  rcases hij with hlt | ⟨heq, -⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

/-- If `i` does not precede `j` under `rankLt a`, then `a i ≤ a j`. -/
lemma le_of_not_rankLt {a : ℕ → ℝ} {i j : ℕ} (h : ¬ rankLt a i j) : a i ≤ a j := by
  rcases rankLt_trichotomous a i j with hij | rfl | hji
  · exact absurd hij h
  · exact le_rfl
  · exact le_of_rankLt hji

/-- Strict value inequality `a j < a i` implies `rankLt a i j`. -/
lemma rankLt_of_lt {a : ℕ → ℝ} {i j : ℕ} (h : a j < a i) : rankLt a i j :=
  Or.inl h

end RankOrder

private lemma exists_minimal_rankLt (a : ℕ → ℝ) (S : Finset ℕ) (hS : S.Nonempty) :
    ∃ j ∈ S, ∀ i ∈ S, ¬ rankLt a i j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert u S' hu ih =>
    by_cases hS' : S'.Nonempty
    · obtain ⟨j, hjS', hjmin⟩ := ih hS'
      rcases rankLt_trichotomous a u j with huj | heq | hju
      · refine ⟨u, Finset.mem_insert_self u S', fun i hi hiu ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hiS'
        · exact rankLt_irrefl a _ hiu
        · exact hjmin i hiS' (rankLt_trans hiu huj)
      · exact absurd (heq ▸ hjS') hu
      · refine ⟨j, Finset.mem_insert_of_mem hjS', fun i hi hij ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hiS'
        · exact rankLt_asymm hju hij
        · exact hjmin i hiS' hij
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      refine ⟨u, Finset.mem_singleton_self u, fun i hi hiu ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp hi
      exact rankLt_irrefl a _ hiu

/-- Every permutation `e : Equiv.Perm ℕ` diverges to infinity (`Filter.atTop`). -/
theorem perm_tendsto_atTop (e : Equiv.Perm ℕ) :
    Filter.Tendsto e Filter.atTop Filter.atTop :=
  Nat.cofinite_eq_atTop ▸ e.injective.tendsto_cofinite

private lemma sum_sdiff_add_sum_inter_eq {A B : Finset ℕ} (f : ℕ → ℝ) :
    ∑ x ∈ A \ B, f x + ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x := by
  have h := Finset.sum_sdiff (Finset.inter_subset_left : A ∩ B ⊆ A) (f := f)
  rwa [Finset.sdiff_inter_self_left] at h

private lemma sum_le_sum_range_of_antitone_of_nonneg {d : ℕ → ℝ} (hd_anti : Antitone d)
    (hd_nonneg : ∀ k, 0 ≤ d k) {T : Finset ℕ} {m : ℕ} (hTm : T.card ≤ m) :
    ∑ k ∈ T, d k ≤ ∑ k ∈ Finset.range m, d k := by
  -- Step 1: Compare the symmetric-difference sizes `|T \ range m| ≤ |range m \ T|`.
  have hcard : (T \ Finset.range m).card ≤ (Finset.range m \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T (Finset.range m)
    have h2 := Finset.card_sdiff_add_card_inter (Finset.range m) T
    rw [Finset.inter_comm (Finset.range m) T, Finset.card_range] at h2
    omega
  -- Step 2: Sandwich both off-intersection sums around `d m` by antitonicity and add the overlap.
  have hdiff1 : ∑ k ∈ T \ Finset.range m, d k ≤ (T \ Finset.range m).card • d m := by
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    exact hd_anti hk.2
  have hdiff2 : (Finset.range m \ T).card • d m ≤ ∑ k ∈ Finset.range m \ T, d k := by
    refine Finset.card_nsmul_le_sum _ _ _ fun k hk ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range] at hk
    exact hd_anti (le_of_lt hk.1)
  have hmul : (T \ Finset.range m).card • d m ≤ (Finset.range m \ T).card • d m := by
    rw [nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hd_nonneg m)
  have hdiff : ∑ k ∈ T \ Finset.range m, d k ≤ ∑ k ∈ Finset.range m \ T, d k :=
    hdiff1.trans (hmul.trans hdiff2)
  rw [← sum_sdiff_add_sum_inter_eq (A := T) (B := Finset.range m) d,
    ← sum_sdiff_add_sum_inter_eq (A := Finset.range m) (B := T) d,
    Finset.inter_comm (Finset.range m) T]
  gcongr

section DecreasingRearrangement

/-- For a positive sequence `a : ℕ → ℝ` converging to `0`, only finitely many indices `i : ℕ`
precede any given index `j` under `rankLt a`. -/
theorem finite_setOf_rankLt (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (j : ℕ) :
    Set.Finite {i : ℕ | rankLt a i j} := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ha_lim).2 (a j) (ha_pos j))
  refine (Finset.range (max N j)).finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hij
  have hai_lt : a i < a j := hN i (le_trans (le_max_left N j) hij)
  have hij_le : j ≤ i := le_trans (le_max_right N j) hij
  rcases hi with hlt | ⟨-, hilt⟩
  · exact lt_asymm hai_lt hlt
  · exact not_lt_of_ge hij_le hilt

/-- The rank of index `j : ℕ` in the decreasing rearrangement of `a : ℕ → ℝ`, defined as the
number of indices strictly preceding `j` under `rankLt a`. -/
@[expose]
noncomputable def rankSeq (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (j : ℕ) : ℕ :=
  (finite_setOf_rankLt a ha_pos ha_lim j).toFinset.card

/-- Definitional equality for `rankSeq`. -/
lemma rankSeq_def (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (j : ℕ) :
    rankSeq a ha_pos ha_lim j = (finite_setOf_rankLt a ha_pos ha_lim j).toFinset.card :=
  rfl

/-- `rankSeq` is strictly monotone with respect to `rankLt a`. -/
theorem rankSeq_lt_rankSeq {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) {i j : ℕ} (hij : rankLt a i j) :
    rankSeq a ha_pos ha_lim i < rankSeq a ha_pos ha_lim j := by
  rw [rankSeq_def, rankSeq_def]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨i, ?_, ?_⟩)
  · rw [Set.Finite.mem_toFinset] at hx ⊢
    exact rankLt_trans hx hij
  · exact (Set.Finite.mem_toFinset _).mpr hij
  · rw [Set.Finite.mem_toFinset]
    exact rankLt_irrefl a i

/-- Order-reflection equivalence between `<` on `rankSeq` and `rankLt a`. -/
theorem rankSeq_lt_iff_rankLt {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) {i j : ℕ} :
    rankSeq a ha_pos ha_lim i < rankSeq a ha_pos ha_lim j ↔ rankLt a i j := by
  refine ⟨fun hlt ↦ ?_, rankSeq_lt_rankSeq ha_pos ha_lim⟩
  rcases rankLt_trichotomous a i j with hij | rfl | hji
  · exact hij
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (rankSeq_lt_rankSeq ha_pos ha_lim hji)) (lt_irrefl _)

/-- `rankSeq` is injective on `ℕ`. -/
theorem rankSeq_injective (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Function.Injective (rankSeq a ha_pos ha_lim) := by
  intro i j heq
  rcases rankLt_trichotomous a i j with hij | rfl | hji
  · exact absurd heq (ne_of_lt (rankSeq_lt_rankSeq ha_pos ha_lim hij))
  · rfl
  · exact absurd heq.symm (ne_of_lt (rankSeq_lt_rankSeq ha_pos ha_lim hji))

/-- `rankSeq` is surjective onto `ℕ`. -/
theorem rankSeq_surjective (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Function.Surjective (rankSeq a ha_pos ha_lim) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    -- Step 1: Collect a right inverse `g` on `Finset.range m` and form its `m`-element image `F`.
    let g : ℕ → ℕ := fun k ↦ if hk : k < m then (ih k hk).choose else 0
    have hg : ∀ k, k < m → rankSeq a ha_pos ha_lim (g k) = k := fun k hk ↦ by
      simp only [g, hk, ↓reduceDIte]
      exact (ih k hk).choose_spec
    let F : Finset ℕ := (Finset.range m).image g
    have hF_card : F.card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have h1 := hg k₁ hk₁
      have h2 := hg k₂ hk₂
      rw [heq] at h1
      exact h1.symm.trans h2
    -- Step 2: Choose `x ∉ F` and a `rankLt a`-minimal index `j` among `{x} ∪ P_a(x) \ F`.
    have hx_exists : ∃ x ∈ Finset.range (m + 1), x ∉ F := by
      by_contra! hsub
      have hle : (Finset.range (m + 1)).card ≤ F.card := Finset.card_le_card hsub
      rw [Finset.card_range, hF_card] at hle
      omega
    obtain ⟨x, _, hxF⟩ := hx_exists
    let C : Finset ℕ :=
      (insert x (finite_setOf_rankLt a ha_pos ha_lim x).toFinset).filter (· ∉ F)
    have hC_ne : C.Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self x _, hxF⟩⟩
    obtain ⟨j, hjC, hjmin⟩ := exists_minimal_rankLt a C hC_ne
    rw [Finset.mem_filter, Finset.mem_insert, Set.Finite.mem_toFinset] at hjC
    rcases hjC with ⟨hjx, hjF⟩
    -- Step 3: Show that the strict predecessors of `j` equal `F`, giving `rankSeq ... j = m`.
    refine ⟨j, ?_⟩
    rw [rankSeq_def]
    suffices hset : (finite_setOf_rankLt a ha_pos ha_lim j).toFinset = F by
      rw [hset, hF_card]
    ext i
    rw [Set.Finite.mem_toFinset]
    constructor
    · intro hij
      by_contra hiF
      have hix : i ∈ insert x (finite_setOf_rankLt a ha_pos ha_lim x).toFinset := by
        rw [Finset.mem_insert, Set.Finite.mem_toFinset]
        rcases hjx with rfl | hjx'
        · exact Or.inr hij
        · exact Or.inr (rankLt_trans hij hjx')
      exact hjmin i (Finset.mem_filter.mpr ⟨hix, hiF⟩) hij
    · intro hiF
      rcases Finset.mem_image.mp hiF with ⟨k, hkm, rfl⟩
      rw [Finset.mem_range] at hkm
      have hne : g k ≠ j := fun heq ↦ hjF (heq ▸ hiF)
      rcases rankLt_trichotomous a (g k) j with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hne
      · have hrlt : rankSeq a ha_pos ha_lim j < rankSeq a ha_pos ha_lim (g k) :=
          rankSeq_lt_rankSeq ha_pos ha_lim hgt
        rw [hg k hkm] at hrlt
        have hrjm : rankSeq a ha_pos ha_lim j < m := lt_trans hrlt hkm
        have hmem_F : g (rankSeq a ha_pos ha_lim j) ∈ F :=
          Finset.mem_image_of_mem g (Finset.mem_range.mpr hrjm)
        have heq_j : g (rankSeq a ha_pos ha_lim j) = j :=
          rankSeq_injective a ha_pos ha_lim (hg _ hrjm)
        exact absurd (heq_j ▸ hmem_F) hjF

/-- `rankSeq` is bijective on `ℕ`. -/
theorem rankSeq_bijective (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Function.Bijective (rankSeq a ha_pos ha_lim) :=
  ⟨rankSeq_injective a ha_pos ha_lim, rankSeq_surjective a ha_pos ha_lim⟩

/-- The permutation of `ℕ` placing the terms of a positive vanishing sequence `a : ℕ → ℝ` in
non-increasing order, breaking ties by smaller original index. -/
@[expose]
noncomputable def decPerm (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) : Equiv.Perm ℕ :=
  (Equiv.ofBijective (rankSeq a ha_pos ha_lim) (rankSeq_bijective a ha_pos ha_lim)).symm

/-- Definitional equality for `decPerm`. -/
lemma decPerm_def (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    decPerm a ha_pos ha_lim =
      (Equiv.ofBijective (rankSeq a ha_pos ha_lim) (rankSeq_bijective a ha_pos ha_lim)).symm :=
  rfl

/-- Applying `rankSeq` to `decPerm k` recovers `k`. -/
@[simp, grind =]
lemma rankSeq_decPerm (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (k : ℕ) :
    rankSeq a ha_pos ha_lim (decPerm a ha_pos ha_lim k) = k :=
  Equiv.ofBijective_apply_symm_apply _ _ _

/-- Applying `decPerm` to `rankSeq j` recovers `j`. -/
@[simp, grind =]
lemma decPerm_rankSeq (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (j : ℕ) :
    decPerm a ha_pos ha_lim (rankSeq a ha_pos ha_lim j) = j :=
  (Equiv.ofBijective (rankSeq a ha_pos ha_lim)
    (rankSeq_bijective a ha_pos ha_lim)).symm_apply_apply j

/-- The inverse permutation `(decPerm a ha_pos ha_lim).symm` evaluates to `rankSeq`. -/
@[simp, grind =]
lemma decPerm_symm_apply (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (j : ℕ) :
    (decPerm a ha_pos ha_lim).symm j = rankSeq a ha_pos ha_lim j :=
  rfl

/-- The decreasing rearrangement of a positive vanishing sequence `a : ℕ → ℝ`. -/
@[expose]
noncomputable def decRearr (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) : ℕ → ℝ :=
  a ∘ decPerm a ha_pos ha_lim

/-- Definitional equality for `decRearr`. -/
lemma decRearr_def (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    decRearr a ha_pos ha_lim = a ∘ decPerm a ha_pos ha_lim :=
  rfl

/-- Pointwise evaluation of `decRearr`. -/
@[simp, grind =]
lemma decRearr_apply (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (k : ℕ) :
    decRearr a ha_pos ha_lim k = a (decPerm a ha_pos ha_lim k) :=
  rfl

/-- The decreasing rearrangement `decRearr a ha_pos ha_lim` is antitone (non-increasing) on `ℕ`. -/
theorem decRearr_antitone (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Antitone (decRearr a ha_pos ha_lim) := by
  intro k₁ k₂ hk
  simp only [decRearr_apply]
  refine le_of_not_rankLt fun hlt ↦ ?_
  have hrlt := rankSeq_lt_rankSeq ha_pos ha_lim hlt
  rw [rankSeq_decPerm, rankSeq_decPerm] at hrlt
  exact absurd hk (not_le_of_gt hrlt)

/-- Every term of the decreasing rearrangement `decRearr a ha_pos ha_lim` is strictly positive. -/
theorem decRearr_pos (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∀ k, 0 < decRearr a ha_pos ha_lim k :=
  fun k ↦ ha_pos (decPerm a ha_pos ha_lim k)

/-- The decreasing rearrangement `decRearr a ha_pos ha_lim` converges to `0` at infinity. -/
theorem tendsto_decRearr_zero (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Filter.Tendsto (decRearr a ha_pos ha_lim) Filter.atTop (nhds 0) :=
  ha_lim.comp (perm_tendsto_atTop (decPerm a ha_pos ha_lim))

/-- Every finite subset `S ⊆ ℕ` of cardinality at most `m` has sum at most the sum of the first
`m` terms of `decRearr a ha_pos ha_lim`. -/
theorem sum_le_sum_range_decRearr (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (S : Finset ℕ) (m : ℕ)
    (hSm : S.card ≤ m) :
    ∑ k ∈ S, a k ≤ ∑ k ∈ Finset.range m, decRearr a ha_pos ha_lim k := by
  classical
  let σ := decPerm a ha_pos ha_lim
  have hsum_eq : ∑ k ∈ S, a k = ∑ j ∈ S.image σ.symm, decRearr a ha_pos ha_lim j := by
    rw [Finset.sum_image (fun x _ y _ h ↦ σ.symm.injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [decRearr_apply, σ, Equiv.apply_symm_apply]
  rw [hsum_eq]
  refine sum_le_sum_range_of_antitone_of_nonneg (decRearr_antitone a ha_pos ha_lim)
    (fun k ↦ le_of_lt (decRearr_pos a ha_pos ha_lim k)) ?_
  rw [Finset.card_image_of_injective S σ.symm.injective]
  exact hSm

/-- For every `m : ℕ`, there exists an `m`-element finite subset `S ⊆ ℕ` whose sum over `a` equals
the sum of the first `m` terms of `decRearr a ha_pos ha_lim`. -/
theorem exists_finset_card_eq_sum_decRearr (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (m : ℕ) :
    ∃ S : Finset ℕ, S.card = m ∧
      ∑ k ∈ S, a k = ∑ k ∈ Finset.range m, decRearr a ha_pos ha_lim k := by
  refine ⟨(Finset.range m).map (decPerm a ha_pos ha_lim).toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_range]
  · rw [Finset.sum_map]
    rfl

/-- Summability invariance under decreasing rearrangement. -/
theorem summable_decRearr_iff (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Summable (decRearr a ha_pos ha_lim) ↔ Summable a :=
  (decPerm a ha_pos ha_lim).summable_iff

/-- `HasSum` invariance under decreasing rearrangement. -/
theorem hasSum_decRearr_iff (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) {s : ℝ} :
    HasSum (decRearr a ha_pos ha_lim) s ↔ HasSum a s :=
  (decPerm a ha_pos ha_lim).hasSum_iff

/-- Infinite-sum (`tsum`) invariance under decreasing rearrangement for any real-valued
observable `f : ℝ → ℝ`. -/
theorem tsum_comp_decRearr (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (f : ℝ → ℝ) :
    ∑' k, f (decRearr a ha_pos ha_lim k) = ∑' k, f (a k) :=
  (decPerm a ha_pos ha_lim).tsum_eq (f ∘ a)

/-- Infinite-sum (`tsum`) invariance for `decRearr`. -/
theorem tsum_decRearr (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∑' k, decRearr a ha_pos ha_lim k = ∑' k, a k :=
  (decPerm a ha_pos ha_lim).tsum_eq a

/-- If `a` is already antitone, then `decPerm a ha_pos ha_lim` is the identity permutation. -/
theorem decPerm_eq_refl_of_antitone (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (ha_anti : Antitone a) :
    decPerm a ha_pos ha_lim = Equiv.refl ℕ := by
  ext k
  rw [Equiv.refl_apply]
  refine rankSeq_injective a ha_pos ha_lim ?_
  rw [rankSeq_decPerm, rankSeq_def]
  suffices hset : (finite_setOf_rankLt a ha_pos ha_lim k).toFinset = Finset.range k by
    rw [hset, Finset.card_range]
  ext i
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_range, rankLt_iff]
  constructor
  · rintro (hlt | ⟨-, hilt⟩)
    · by_contra! hki
      exact absurd (ha_anti hki) (not_le_of_gt hlt)
    · exact hilt
  · intro hik
    rcases lt_or_eq_of_le (ha_anti (le_of_lt hik)) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, hik⟩

/-- If `a` is already antitone, then its decreasing rearrangement coincides with `a`. -/
theorem decRearr_eq_self_of_antitone (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (ha_anti : Antitone a) :
    decRearr a ha_pos ha_lim = a := by
  rw [decRearr_def, decPerm_eq_refl_of_antitone a ha_pos ha_lim ha_anti]
  rfl

end DecreasingRearrangement

section PermutedStrictAnti

/-- Pre-composing a strictly antitone positive vanishing sequence `a` with a permutation `τ`
shifts `rankSeq` by `τ`. -/
theorem rankSeq_comp_perm_of_strictAnti {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (ha_strict : StrictAnti a)
    (τ : Equiv.Perm ℕ) (j : ℕ) :
    rankSeq (a ∘ τ) (fun k ↦ ha_pos (τ k)) (ha_lim.comp (perm_tendsto_atTop τ)) j = τ j := by
  rw [rankSeq_def]
  have hset :
      (finite_setOf_rankLt (a ∘ τ) (fun k ↦ ha_pos (τ k))
        (ha_lim.comp (perm_tendsto_atTop τ)) j).toFinset =
        (Finset.range (τ j)).map τ.symm.toEmbedding := by
    ext i
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map,
      rankLt_iff, Function.comp_apply]
    constructor
    · rintro (hlt | ⟨heq, hilt⟩)
      · exact ⟨τ i, Finset.mem_range.mpr (ha_strict.lt_iff_gt.mp hlt), τ.symm_apply_apply i⟩
      · exact absurd (τ.injective (ha_strict.injective heq)) (ne_of_lt hilt)
    · rintro ⟨u, hu, rfl⟩
      rw [Finset.mem_range] at hu
      simp only [Function.Embedding.coeFn_mk, Equiv.apply_symm_apply]
      exact Or.inl (ha_strict hu)
  rw [hset, Finset.card_map, Finset.card_range]

/-- Pre-composing a strictly antitone positive vanishing sequence `a` with a permutation `τ`
yields the inverse permutation `τ.symm` as `decPerm`. -/
theorem decPerm_comp_perm_of_strictAnti {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (ha_strict : StrictAnti a)
    (τ : Equiv.Perm ℕ) :
    decPerm (a ∘ τ) (fun k ↦ ha_pos (τ k)) (ha_lim.comp (perm_tendsto_atTop τ)) = τ.symm := by
  ext k
  refine rankSeq_injective (a ∘ τ) (fun k ↦ ha_pos (τ k))
    (ha_lim.comp (perm_tendsto_atTop τ)) ?_
  rw [rankSeq_decPerm, rankSeq_comp_perm_of_strictAnti ha_pos ha_lim ha_strict τ (τ.symm k),
    Equiv.apply_symm_apply]

/-- Pre-composing a strictly antitone positive vanishing sequence `a` with any permutation `τ`
recovers `a` as its decreasing rearrangement. -/
theorem decRearr_comp_perm_of_strictAnti {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) (ha_strict : StrictAnti a)
    (τ : Equiv.Perm ℕ) :
    decRearr (a ∘ τ) (fun k ↦ ha_pos (τ k)) (ha_lim.comp (perm_tendsto_atTop τ)) = a := by
  rw [decRearr_def, decPerm_comp_perm_of_strictAnti ha_pos ha_lim ha_strict τ]
  ext k
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

end PermutedStrictAnti

section SeparationWitnesses

/-- Positive separation witness on the geometric sequence `k ↦ (1 / 2 : ℝ) ^ k`: it is strictly
positive and converges to `0`, its decreasing permutation is the identity, its decreasing
rearrangement equals `(1 / 2 : ℝ) ^ k` termwise, and its series has sum `2`. -/
theorem exists_decRearr_geometric_witness :
    ∃ (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k)
      (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)),
      (∀ k, a k = (1 / 2 : ℝ) ^ k) ∧
      decPerm a ha_pos ha_lim = Equiv.refl ℕ ∧
      (∀ k, decRearr a ha_pos ha_lim k = (1 / 2 : ℝ) ^ k) ∧
      HasSum (decRearr a ha_pos ha_lim) 2 := by
  let a : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by positivity
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ha_anti : Antitone a := fun i j hij ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have hperm : decPerm a ha_pos ha_lim = Equiv.refl ℕ :=
    decPerm_eq_refl_of_antitone a ha_pos ha_lim ha_anti
  have hrearr : decRearr a ha_pos ha_lim = a :=
    decRearr_eq_self_of_antitone a ha_pos ha_lim ha_anti
  have hsum : HasSum (decRearr a ha_pos ha_lim) 2 := by
    rw [hrearr]
    have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have htwo : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rwa [htwo] at hgeom
  exact ⟨a, ha_pos, ha_lim, fun _ ↦ rfl, hperm, fun k ↦ congrFun hrearr k, hsum⟩

/-- No permutation of `ℕ` can turn a strictly increasing sequence `a : ℕ → ℝ` into an antitone
sequence. -/
theorem not_antitone_comp_perm_of_strictMono {a : ℕ → ℝ} (ha : StrictMono a)
    (σ : Equiv.Perm ℕ) : ¬ Antitone (a ∘ σ) := by
  intro hanti
  have hle : a (σ (σ.symm (σ 0 + 1))) ≤ a (σ 0) := hanti (Nat.zero_le _)
  rw [Equiv.apply_symm_apply] at hle
  exact absurd (ha (Nat.lt_succ_self (σ 0))) (not_lt_of_ge hle)

/-- Negative separation witness showing sharpness of the vanishing hypothesis: the strictly
increasing sequence `a k = 1 - (1 / 2 : ℝ) ^ (k + 1)` is strictly positive for all `k`, fails
`Tendsto a atTop (nhds 0)`, and admits no permutation `σ : Equiv.Perm ℕ` making `a ∘ σ`
antitone. -/
theorem exists_strictMono_no_antitone_perm :
    ∃ a : ℕ → ℝ,
      (∀ k, a k = 1 - (1 / 2 : ℝ) ^ (k + 1)) ∧
      StrictMono a ∧
      (∀ k, 0 < a k) ∧
      ¬ Filter.Tendsto a Filter.atTop (nhds 0) ∧
      ¬ ∃ σ : Equiv.Perm ℕ, Antitone (a ∘ σ) := by
  let a : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 1)
  have ha_strict : StrictMono a := by
    intro i j hij
    have hpow : (1 / 2 : ℝ) ^ (j + 1) < (1 / 2 : ℝ) ^ (i + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.add_lt_add_right hij 1)
    dsimp only [a]
    linarith
  have ha_pos : ∀ k, 0 < a k := by
    intro k
    have hpow : (1 / 2 : ℝ) ^ (k + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
    dsimp only [a]
    linarith
  have ha_not_lim : ¬ Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro hlim
    have hge : ∀ k, (1 / 2 : ℝ) ≤ a k := by
      intro k
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
      dsimp only [a]
      linarith
    have hle0 : (1 / 2 : ℝ) ≤ 0 :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
    norm_num at hle0
  exact ⟨a, fun _ ↦ rfl, ha_strict, ha_pos, ha_not_lim,
    fun ⟨σ, hanti⟩ ↦ not_antitone_comp_perm_of_strictMono ha_strict σ hanti⟩

end SeparationWitnesses

end Sequence
