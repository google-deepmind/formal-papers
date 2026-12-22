module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Convex Partition Refinement and Affine Argmax Fibers

Combinatorial and convex-analytic partition results on `ℝ`:

- One-dimensional convex partition refinement (`convexLeft`, `convexRight`,
  `exists_convex_partition_refine`, `exists_convex_partition_of_finset`,
  `exists_convex_partition_of_two_partitions`, `exists_convex_partition_of_family`): any `K`
  convex subsets of `ℝ` refine `ℝ` into at most `2 * K + 1` pairwise disjoint nonempty convex
  cells, two convex partitions of cardinalities `m` and `r` refine into at most `m + r - 1`
  nonempty convex cells, and `L` convex partitions of sizes at most `b ≥ 1` refine into at most
  `1 + L * (b - 1)` nonempty convex cells.
- Linear-combination argmax fibers (`selectLinearMax`, `selectLinearMax_mem`,
  `le_selectLinearMax`, `selectLinearMax_le_of_eq`, `selectLinearMax_eq_iff`,
  `convex_fiber_selectLinearMax`, `exists_convex_partition_selectLinearMax`): under deterministic
  linear-order tie-breaking over a nonempty finite candidate set `S`, the parameter fiber
  `{μ : ℝ | argmax_{a ∈ S} (μ * s₁ a + (1 - μ) * s₂ a) = a₀}` is convex, partitioning any
  convex set into at most `S.card` nonempty convex pieces.
- Canonical `[Nontrivial]` separation and active decision-flip witnesses on `ℝ`
  (`exists_nontrivial_convexPartition_witness`).

## Main declarations

- `convexLeft`, `convexRight`, `mem_convexLeft_iff`, `mem_convexRight_iff`,
  `convex_convexLeft`, `convex_convexRight`, `convex_trichotomy`,
  `exists_convex_partition_refine`, `exists_convex_partition_of_finset`,
  `exists_convex_partition_of_two_partitions`, `exists_convex_partition_of_family`:
  one-dimensional convex partition refinement and monotone bipartite cell-count bounds.
- `selectLinearMax`, `selectLinearMax_mem`, `le_selectLinearMax`, `selectLinearMax_le_of_eq`,
  `selectLinearMax_eq_iff`, `convex_fiber_selectLinearMax`,
  `exists_convex_partition_selectLinearMax`: convex argmax fibers for affine score combinations.
- `exists_nontrivial_convexPartition_witness`: concrete `[Nontrivial]` witnesses on `ℝ`.

## References

* Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, Ellen Vitercik, *Improved Sample
  Complexity Bounds for Branch-and-Cut*, arXiv:2111.11207 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section

open Function Set
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. One-Dimensional Convex Partition Refinement -/

section ConvexPartition

/-- Strict left complement `{x : ℝ | ∀ y ∈ C, x < y}` of a subset `C ⊆ ℝ`. -/
def convexLeft (C : Set ℝ) : Set ℝ := {x : ℝ | ∀ y ∈ C, x < y}

lemma convexLeft_def (C : Set ℝ) : convexLeft C = {x : ℝ | ∀ y ∈ C, x < y} := rfl

@[simp, grind =] theorem mem_convexLeft_iff {C : Set ℝ} {x : ℝ} :
    x ∈ convexLeft C ↔ ∀ y ∈ C, x < y := Iff.rfl

/-- Strict right complement `{x : ℝ | C.Nonempty ∧ ∀ y ∈ C, y < x}` of a subset `C ⊆ ℝ`. -/
def convexRight (C : Set ℝ) : Set ℝ := {x : ℝ | C.Nonempty ∧ ∀ y ∈ C, y < x}

lemma convexRight_def (C : Set ℝ) :
    convexRight C = {x : ℝ | C.Nonempty ∧ ∀ y ∈ C, y < x} := rfl

@[simp, grind =] theorem mem_convexRight_iff {C : Set ℝ} {x : ℝ} :
    x ∈ convexRight C ↔ C.Nonempty ∧ ∀ y ∈ C, y < x := Iff.rfl

/-- `convexLeft C` is always convex on `ℝ`. -/
theorem convex_convexLeft (C : Set ℝ) : Convex ℝ (convexLeft C) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab y hy
  have h1 : x₁ < y := hx₁ y hy
  have h2 : x₂ < y := hx₂ y hy
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using h2
  · have hmul1 : a * x₁ < a * y := mul_lt_mul_of_pos_left h1 ha_pos
    have hmul2 : b * x₂ ≤ b * y := mul_le_mul_of_nonneg_left h2.le hb
    calc a • x₁ + b • x₂ = a * x₁ + b * x₂ := by simp [smul_eq_mul]
      _ < a * y + b * y := add_lt_add_of_lt_of_le hmul1 hmul2
      _ = y := by rw [← add_mul, hab, one_mul]

/-- `convexRight C` is always convex on `ℝ`. -/
theorem convex_convexRight (C : Set ℝ) : Convex ℝ (convexRight C) := by
  rintro x₁ ⟨hne, hx₁⟩ x₂ ⟨_hne2, hx₂⟩ a b ha hb hab
  refine ⟨hne, fun y hy ↦ ?_⟩
  have h1 : y < x₁ := hx₁ y hy
  have h2 : y < x₂ := hx₂ y hy
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using h2
  · have hmul1 : a * y < a * x₁ := mul_lt_mul_of_pos_left h1 ha_pos
    have hmul2 : b * y ≤ b * x₂ := mul_le_mul_of_nonneg_left h2.le hb
    calc y = a * y + b * y := by rw [← add_mul, hab, one_mul]
      _ < a * x₁ + b * x₂ := add_lt_add_of_lt_of_le hmul1 hmul2
      _ = a • x₁ + b • x₂ := by simp [smul_eq_mul]

private lemma mem_of_convex_of_le {C : Set ℝ} (hC : Convex ℝ C) {x z y : ℝ}
    (hx : x ∈ C) (hy : y ∈ C) (hxz : x ≤ z) (hzy : z ≤ y) : z ∈ C := by
  rcases eq_or_lt_of_le (hxz.trans hzy) with rfl | hxy
  · exact (le_antisymm hzy hxz) ▸ hx
  · have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have ht0 : 0 ≤ (z - x) / (y - x) := div_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hxy.le)
    have ht1 : 0 ≤ 1 - (z - x) / (y - x) := by
      rw [sub_nonneg, div_le_one (sub_pos.mpr hxy)]
      linarith
    have hcomb : (1 - (z - x) / (y - x)) • x + ((z - x) / (y - x)) • y = z := by
      simp only [smul_eq_mul]
      field_simp [hsub]
      ring
    exact hcomb ▸ hC hx hy ht1 ht0 (by ring)

/-- A convex subset `C ⊆ ℝ` trichotomizes `ℝ` into `convexLeft C`, `C`, and `convexRight C`. -/
theorem convex_trichotomy {C : Set ℝ} (hC : Convex ℝ C) (x : ℝ) :
    x ∈ convexLeft C ∨ x ∈ C ∨ x ∈ convexRight C := by
  by_cases hxC : x ∈ C
  · exact Or.inr (Or.inl hxC)
  · by_cases hleft : ∀ y ∈ C, x < y
    · exact Or.inl hleft
    · push Not at hleft
      obtain ⟨y₁, hy₁, hy₁_le⟩ := hleft
      have hy₁_lt : y₁ < x := lt_of_le_of_ne hy₁_le fun h ↦ hxC (h ▸ hy₁)
      refine Or.inr (Or.inr ⟨⟨y₁, hy₁⟩, fun y hy ↦ ?_⟩)
      by_contra! hxy
      exact hxC (mem_of_convex_of_le hC hy₁ hy hy₁_lt.le hxy)

private lemma disjoint_convexLeft_self (C : Set ℝ) : Disjoint (convexLeft C) C :=
  Set.disjoint_left.mpr fun x hxL hxC ↦ (hxL x hxC).false

private lemma disjoint_self_convexRight (C : Set ℝ) : Disjoint C (convexRight C) :=
  Set.disjoint_left.mpr fun x hxC ⟨_hne, hxR⟩ ↦ (hxR x hxC).false

private lemma disjoint_convexLeft_convexRight (C : Set ℝ) :
    Disjoint (convexLeft C) (convexRight C) :=
  Set.disjoint_left.mpr fun _ hxL ⟨⟨y, hy⟩, hxR⟩ ↦ (hxL y hy).trans (hxR y hy) |>.false

private lemma exists_mem_inter_of_nonempty_left_right {E C : Set ℝ} (hE : Convex ℝ E)
    (hL : (E ∩ convexLeft C).Nonempty) (hR : (E ∩ convexRight C).Nonempty) :
    (E ∩ C).Nonempty := by
  obtain ⟨xL, hxLE, hxLL⟩ := hL
  obtain ⟨xR, hxRE, ⟨y, hyC⟩, hxRR⟩ := hR
  exact ⟨y, mem_of_convex_of_le hE hxLE hxRE (hxLL y hyC).le (hxRR y hyC).le, hyC⟩

private lemma not_both_inter_left_self {E₁ E₂ C : Set ℝ} (hE₁ : Convex ℝ E₁)
    (hE₂ : Convex ℝ E₂) (hdisj : Disjoint E₁ E₂)
    (h1L : (E₁ ∩ convexLeft C).Nonempty) (h1C : (E₁ ∩ C).Nonempty)
    (h2L : (E₂ ∩ convexLeft C).Nonempty) (h2C : (E₂ ∩ C).Nonempty) : False := by
  obtain ⟨u₁, hu₁E, hu₁L⟩ := h1L
  obtain ⟨v₁, hv₁E, hv₁C⟩ := h1C
  obtain ⟨u₂, hu₂E, hu₂L⟩ := h2L
  obtain ⟨v₂, hv₂E, hv₂C⟩ := h2C
  have hu₁v₂ : u₁ < v₂ := hu₁L v₂ hv₂C
  have hu₂v₁ : u₂ < v₁ := hu₂L v₁ hv₁C
  rcases le_total v₁ v₂ with hv | hv
  · exact Set.disjoint_left.mp hdisj hv₁E
      (mem_of_convex_of_le hE₂ hu₂E hv₂E hu₂v₁.le hv)
  · exact Set.disjoint_left.mp hdisj
      (mem_of_convex_of_le hE₁ hu₁E hv₁E hu₁v₂.le hv) hv₂E

private lemma not_both_inter_self_right {E₁ E₂ C : Set ℝ} (hE₁ : Convex ℝ E₁)
    (hE₂ : Convex ℝ E₂) (hdisj : Disjoint E₁ E₂)
    (h1C : (E₁ ∩ C).Nonempty) (h1R : (E₁ ∩ convexRight C).Nonempty)
    (h2C : (E₂ ∩ C).Nonempty) (h2R : (E₂ ∩ convexRight C).Nonempty) : False := by
  obtain ⟨v₁, hv₁E, hv₁C⟩ := h1C
  obtain ⟨w₁, hw₁E, _hne1, hw₁R⟩ := h1R
  obtain ⟨v₂, hv₂E, hv₂C⟩ := h2C
  obtain ⟨w₂, hw₂E, _hne2, hw₂R⟩ := h2R
  have hv₂w₁ : v₂ < w₁ := hw₁R v₂ hv₂C
  have hv₁w₂ : v₁ < w₂ := hw₂R v₁ hv₁C
  rcases le_total v₁ v₂ with hv | hv
  · exact Set.disjoint_left.mp hdisj
      (mem_of_convex_of_le hE₁ hv₁E hw₁E hv hv₂w₁.le) hv₂E
  · exact Set.disjoint_left.mp hdisj hv₁E
      (mem_of_convex_of_le hE₂ hv₂E hw₂E hv hv₁w₂.le)

private lemma card_split_convex_single {m : ℕ} {E : Fin m → Set ℝ}
    (hE_conv : ∀ i, Convex ℝ (E i)) (hE_ne : ∀ i, (E i).Nonempty)
    (hE_disj : Pairwise (Disjoint on E)) {C : Set ℝ} (hC : Convex ℝ C)
    [DecidablePred fun p : Fin m × Fin 3 ↦ (E p.1 ∩
      (if p.2 = 0 then convexLeft C else if p.2 = 1 then C else convexRight C)).Nonempty] :
    (Finset.univ.filter fun p : Fin m × Fin 3 ↦ (E p.1 ∩
      (if p.2 = 0 then convexLeft C else if p.2 = 1 then C else convexRight C)).Nonempty).card ≤
      m + 2 := by
  classical
  let piece : Fin m × Fin 3 → Set ℝ := fun p ↦
    E p.1 ∩ (if p.2 = 0 then convexLeft C else if p.2 = 1 then C else convexRight C)
  let part : Fin 3 → Set ℝ := fun j ↦
    if j = 0 then convexLeft C else if j = 1 then C else convexRight C
  have hpart_cov : ∀ x : ℝ, ∃ j : Fin 3, x ∈ part j := fun x ↦ by
    rcases convex_trichotomy hC x with hx | hx | hx
    · exact ⟨0, by simp [part, hx]⟩
    · exact ⟨1, by simp [part, hx]⟩
    · exact ⟨2, by simp [part, hx]⟩
  have hfiber_le : ∀ i : Fin m, (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty).card ≤
      1 + (if (E i ∩ convexLeft C).Nonempty ∧ (E i ∩ C).Nonempty then 1 else 0) +
          (if (E i ∩ C).Nonempty ∧ (E i ∩ convexRight C).Nonempty then 1 else 0) := by
    intro i
    obtain ⟨x₀, hx₀⟩ := hE_ne i
    obtain ⟨j₀, hj₀⟩ := hpart_cov x₀
    have hj₀_ne : (piece (i, j₀)).Nonempty := ⟨x₀, hx₀, hj₀⟩
    have hcases : (piece (i, 0)).Nonempty ∧ (piece (i, 1)).Nonempty ∧ (piece (i, 2)).Nonempty ∨
        ((Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty).card ≤ 2) := by
      by_cases h0 : (piece (i, 0)).Nonempty
      · by_cases h1 : (piece (i, 1)).Nonempty
        · by_cases h2 : (piece (i, 2)).Nonempty
          · exact Or.inl ⟨h0, h1, h2⟩
          · right
            have hsub : (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty) ⊆ {0, 1} := by
              intro j hj
              fin_cases j
              · simp
              · simp
              · exact False.elim (h2 (Finset.mem_filter.mp hj).2)
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · by_cases h2 : (piece (i, 2)).Nonempty
          · have h1' := exists_mem_inter_of_nonempty_left_right (hE_conv i)
              (by simpa [piece] using h0) (by simpa [piece] using h2)
            exact False.elim (h1 (by simpa [piece] using h1'))
          · right
            have hsub : (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty) ⊆ {0} := by
              intro j hj
              fin_cases j
              · simp
              · exact False.elim (h1 (Finset.mem_filter.mp hj).2)
              · exact False.elim (h2 (Finset.mem_filter.mp hj).2)
            exact (Finset.card_le_card hsub).trans (by simp)
      · right
        have hsub : (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty) ⊆ {1, 2} := by
          intro j hj
          fin_cases j
          · exact False.elim (h0 (Finset.mem_filter.mp hj).2)
          · simp
          · simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    rcases hcases with ⟨h0, h1, h2⟩ | hle2
    · have h0' : (E i ∩ convexLeft C).Nonempty := by simpa [piece] using h0
      have h1' : (E i ∩ C).Nonempty := by simpa [piece] using h1
      have h2' : (E i ∩ convexRight C).Nonempty := by simpa [piece] using h2
      have hcard3 : (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simp only [h0', h1', h2', and_self]
      change (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty).card ≤ 1 + 1 + 1
      omega
    · by_cases h01 : (E i ∩ convexLeft C).Nonempty ∧ (E i ∩ C).Nonempty
      · simp [h01]; omega
      · by_cases h12 : (E i ∩ C).Nonempty ∧ (E i ∩ convexRight C).Nonempty
        · simp [h12]; omega
        · have honly1 : ∀ j : Fin 3, (piece (i, j)).Nonempty → j = j₀ := by
            intro j hj
            by_contra hne
            fin_cases j₀ <;> fin_cases j <;> try exact absurd rfl hne
            · change (E i ∩ convexLeft C).Nonempty at hj₀_ne
              change (E i ∩ C).Nonempty at hj
              exact h01 ⟨hj₀_ne, hj⟩
            · change (E i ∩ convexLeft C).Nonempty at hj₀_ne
              change (E i ∩ convexRight C).Nonempty at hj
              exact h12 ⟨exists_mem_inter_of_nonempty_left_right (hE_conv i) hj₀_ne hj, hj⟩
            · change (E i ∩ C).Nonempty at hj₀_ne
              change (E i ∩ convexLeft C).Nonempty at hj
              exact h01 ⟨hj, hj₀_ne⟩
            · change (E i ∩ C).Nonempty at hj₀_ne
              change (E i ∩ convexRight C).Nonempty at hj
              exact h12 ⟨hj₀_ne, hj⟩
            · change (E i ∩ convexRight C).Nonempty at hj₀_ne
              change (E i ∩ convexLeft C).Nonempty at hj
              exact h01 ⟨hj, exists_mem_inter_of_nonempty_left_right (hE_conv i) hj hj₀_ne⟩
            · change (E i ∩ convexRight C).Nonempty at hj₀_ne
              change (E i ∩ C).Nonempty at hj
              exact h12 ⟨hj, hj₀_ne⟩
          have hsub : (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty) ⊆ {j₀} :=
            fun j hj ↦ Finset.mem_singleton.mpr (honly1 j (Finset.mem_filter.mp hj).2)
          have hle1 : (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty).card ≤ 1 :=
            (Finset.card_le_card hsub).trans (by simp)
          simp [h01, h12]; omega
  have hS_eq : (Finset.univ.filter fun p : Fin m × Fin 3 ↦ (piece p).Nonempty).card =
      ∑ i : Fin m, (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  have hsum1 : (∑ i : Fin m,
      if (E i ∩ convexLeft C).Nonempty ∧ (E i ∩ C).Nonempty then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr (fun i₁ hi₁ i₂ hi₂ ↦ ?_)
    rw [Finset.mem_filter] at hi₁ hi₂
    by_contra hne
    exact not_both_inter_left_self (hE_conv i₁) (hE_conv i₂) (hE_disj hne)
      hi₁.2.1 hi₁.2.2 hi₂.2.1 hi₂.2.2
  have hsum2 : (∑ i : Fin m,
      if (E i ∩ C).Nonempty ∧ (E i ∩ convexRight C).Nonempty then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr (fun i₁ hi₁ i₂ hi₂ ↦ ?_)
    rw [Finset.mem_filter] at hi₁ hi₂
    by_contra hne
    exact not_both_inter_self_right (hE_conv i₁) (hE_conv i₂) (hE_disj hne)
      hi₁.2.1 hi₁.2.2 hi₂.2.1 hi₂.2.2
  have hle_sum : (∑ i : Fin m,
      (Finset.univ.filter fun j : Fin 3 ↦ (piece (i, j)).Nonempty).card) ≤
      ∑ i : Fin m, (1 + (if (E i ∩ convexLeft C).Nonempty ∧ (E i ∩ C).Nonempty then 1 else 0) +
        (if (E i ∩ C).Nonempty ∧ (E i ∩ convexRight C).Nonempty then 1 else 0)) := by
    refine Finset.univ.induction (by simp) fun i s hi ih ↦ ?_
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Nat.add_le_add (hfiber_le i) ih
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hle_sum
  change (Finset.univ.filter fun p : Fin m × Fin 3 ↦ (piece p).Nonempty).card ≤ m + 2
  omega

/-- **One-dimensional convex partition refinement**: any `K` convex subsets `C : Fin K → Set ℝ`
partition `ℝ` into `m ≤ 2 * K + 1` pairwise disjoint nonempty convex cells `E : Fin m → Set ℝ`
such that on each cell `E i`, every `C k` either contains `E i` or is disjoint from `E i`. -/
theorem exists_convex_partition_refine {K : ℕ} (C : Fin K → Set ℝ) (hC : ∀ k, Convex ℝ (C k)) :
    ∃ (m : ℕ) (E : Fin m → Set ℝ), m ≤ 2 * K + 1 ∧
      (∀ i, Convex ℝ (E i)) ∧
      (∀ i, (E i).Nonempty) ∧
      Pairwise (Disjoint on E) ∧
      (∀ x : ℝ, ∃ i, x ∈ E i) ∧
      (∀ i k, E i ⊆ C k ∨ Disjoint (E i) (C k)) := by
  classical
  induction K with
  | zero =>
    refine ⟨1, fun _ ↦ Set.univ, by omega, fun _ ↦ convex_univ,
      fun _ ↦ ⟨0, Set.mem_univ _⟩, fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
      fun x ↦ ⟨0, Set.mem_univ x⟩, fun _ k ↦ Fin.elim0 k⟩
  | succ K ih =>
    obtain ⟨m, E, hm_le, hE_conv, hE_ne, hE_disj, hE_cov, hE_ref⟩ :=
      ih (fun k ↦ C k.castSucc) (fun k ↦ hC k.castSucc)
    let CK := C (Fin.last K)
    have hCK : Convex ℝ CK := hC (Fin.last K)
    let part : Fin 3 → Set ℝ := fun j ↦
      if j = 0 then convexLeft CK else if j = 1 then CK else convexRight CK
    have hpart_conv : ∀ j, Convex ℝ (part j) := fun j ↦ by
      fin_cases j
      · simpa [part] using convex_convexLeft CK
      · simpa [part] using hCK
      · simpa [part] using convex_convexRight CK
    have hpart_disj : Pairwise (Disjoint on part) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · change Disjoint (convexLeft CK) CK
        exact disjoint_convexLeft_self CK
      · change Disjoint (convexLeft CK) (convexRight CK)
        exact disjoint_convexLeft_convexRight CK
      · change Disjoint CK (convexLeft CK)
        exact (disjoint_convexLeft_self CK).symm
      · exact absurd rfl hab
      · change Disjoint CK (convexRight CK)
        exact disjoint_self_convexRight CK
      · change Disjoint (convexRight CK) (convexLeft CK)
        exact (disjoint_convexLeft_convexRight CK).symm
      · change Disjoint (convexRight CK) CK
        exact (disjoint_self_convexRight CK).symm
      · exact absurd rfl hab
    have hpart_cov : ∀ x : ℝ, ∃ j : Fin 3, x ∈ part j := fun x ↦ by
      rcases convex_trichotomy hCK x with hx | hx | hx
      · exact ⟨0, by simp [part, hx]⟩
      · exact ⟨1, by simp [part, hx]⟩
      · exact ⟨2, by simp [part, hx]⟩
    let piece : Fin m × Fin 3 → Set ℝ := fun p ↦ E p.1 ∩ part p.2
    let active : Finset (Fin m × Fin 3) := Finset.univ.filter fun p ↦ (piece p).Nonempty
    have hactive_card : active.card ≤ m + 2 := by
      dsimp only [active, piece, part]
      exact card_split_convex_single hE_conv hE_ne hE_disj hCK
    let e : Fin active.card ≃ active := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨active.card, fun idx ↦ piece (e idx).val, by omega,
      fun idx ↦ (hE_conv (e idx).val.1).inter (hpart_conv (e idx).val.2),
      fun idx ↦ (Finset.mem_filter.mp (e idx).property).2,
      fun idx₁ idx₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
      fun x ↦ ?_, fun idx k ↦ ?_⟩
    · have hp_ne : (e idx₁).val ≠ (e idx₂).val := fun heq ↦ hne (e.injective (Subtype.ext heq))
      rcases ne_or_eq (e idx₁).val.1 (e idx₂).val.1 with hi_ne | hi_eq
      · exact Set.disjoint_left.mp (hE_disj hi_ne) hx₁.1 hx₂.1
      · have hj_ne : (e idx₁).val.2 ≠ (e idx₂).val.2 := fun hj_eq ↦
          hp_ne (Prod.ext hi_eq hj_eq)
        exact Set.disjoint_left.mp (hpart_disj hj_ne) hx₁.2 hx₂.2
    · obtain ⟨i, hi⟩ := hE_cov x
      obtain ⟨j, hj⟩ := hpart_cov x
      have hp_mem : (i, j) ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hi, hj⟩⟩
      exact ⟨e.symm ⟨(i, j), hp_mem⟩, by simp [piece, hi, hj]⟩
    · induction k using Fin.lastCases with
      | last =>
        have h2 : (e idx).val.2 = 0 ∨ (e idx).val.2 = 1 ∨ (e idx).val.2 = 2 := by omega
        rcases h2 with h2 | h2 | h2
        · refine Or.inr ?_
          dsimp only [piece, part]
          rw [h2]
          simp only [Fin.isValue, ↓reduceIte]
          exact Set.disjoint_of_subset_left Set.inter_subset_right (disjoint_convexLeft_self CK)
        · refine Or.inl ?_
          dsimp only [piece, part]
          rw [h2]
          simp only [Fin.isValue, ↓reduceIte]
          exact Set.inter_subset_right
        · refine Or.inr ?_
          dsimp only [piece, part]
          rw [h2]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          exact Set.disjoint_of_subset_left Set.inter_subset_right
            (disjoint_self_convexRight CK).symm
      | cast k' =>
        rcases hE_ref (e idx).val.1 k' with hsub | hdisj
        · exact Or.inl (Set.inter_subset_left.trans hsub)
        · exact Or.inr (Set.disjoint_of_subset_left Set.inter_subset_left hdisj)

/-- `Finset` specialization of `exists_convex_partition_refine`: any finite set `𝒞` of convex
subsets of `ℝ` partitions `ℝ` into `m ≤ 2 * 𝒞.card + 1` pairwise disjoint nonempty convex cells
on each of which membership in every `C ∈ 𝒞` is constant. -/
theorem exists_convex_partition_of_finset (𝒞 : Finset (Set ℝ)) (h𝒞 : ∀ C ∈ 𝒞, Convex ℝ C) :
    ∃ (m : ℕ) (E : Fin m → Set ℝ), m ≤ 2 * 𝒞.card + 1 ∧
      (∀ i, Convex ℝ (E i)) ∧
      (∀ i, (E i).Nonempty) ∧
      Pairwise (Disjoint on E) ∧
      (∀ x : ℝ, ∃ i, x ∈ E i) ∧
      (∀ i, ∀ C ∈ 𝒞, E i ⊆ C ∨ Disjoint (E i) C) := by
  let e : Fin 𝒞.card ≃ 𝒞 := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨m, E, hm, hconv, hne, hdisj, hcov, href⟩ :=
    exists_convex_partition_refine (fun k ↦ (e k).val) (fun k ↦ h𝒞 _ (e k).property)
  refine ⟨m, E, hm, hconv, hne, hdisj, hcov, fun i C hC ↦ ?_⟩
  simpa using href i (e.symm ⟨C, hC⟩)

private def convexLt (A B : Set ℝ) : Prop := ∀ x ∈ A, ∀ y ∈ B, x < y

private lemma convexLt_or_of_disjoint {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hdisj : Disjoint A B) :
    convexLt A B ∨ convexLt B A := by
  obtain ⟨a₀, ha₀⟩ := hAn
  obtain ⟨b₀, hb₀⟩ := hBn
  have hab : a₀ ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine Or.inl fun a ha b hb ↦ ?_
    by_contra! hba
    rcases le_or_gt a₀ b with ha₀b | hba₀
    · exact Set.disjoint_left.mp hdisj (mem_of_convex_of_le hA ha₀ ha ha₀b hba) hb
    · exact Set.disjoint_left.mp hdisj ha₀ (mem_of_convex_of_le hB hb hb₀ hba₀.le hlt.le)
  · refine Or.inr fun b hb a ha ↦ ?_
    by_contra! hab'
    rcases le_or_gt b₀ a with hb₀a | hab₀
    · exact Set.disjoint_left.mp hdisj ha (mem_of_convex_of_le hB hb₀ hb hb₀a hab')
    · exact Set.disjoint_left.mp hdisj (mem_of_convex_of_le hA ha ha₀ hab₀.le hgt.le) hb₀

private lemma convexLt_irrefl {A : Set ℝ} (hAn : A.Nonempty) : ¬ convexLt A A := by
  obtain ⟨a, ha⟩ := hAn
  exact fun h ↦ (h a ha a ha).false

private lemma convexLt_trans {A B C : Set ℝ} (hBn : B.Nonempty)
    (hAB : convexLt A B) (hBC : convexLt B C) : convexLt A C := by
  obtain ⟨b, hb⟩ := hBn
  exact fun a ha c hc ↦ (hAB a ha b hb).trans (hBC b hb c hc)

private def convexRank {m : ℕ} (P : Fin m → Set ℝ) (i : Fin m) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun i' : Fin m ↦ convexLt (P i') (P i)).card

private lemma convexRank_le {m : ℕ} (P : Fin m → Set ℝ) (hP_ne : ∀ i, (P i).Nonempty)
    (i : Fin m) : convexRank P i ≤ m - 1 := by
  let _ := Classical.propDecidable
  have hsub : (Finset.univ.filter fun i' : Fin m ↦ convexLt (P i') (P i)) ⊆
      Finset.univ.erase i := fun i' hi' ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ convexLt_irrefl (hP_ne i) (h ▸ (Finset.mem_filter.mp hi').2), Finset.mem_univ _⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma rank_lt_of_convexLt {m : ℕ} {P : Fin m → Set ℝ} (hP_ne : ∀ i, (P i).Nonempty)
    {i₁ i₂ : Fin m} (hlt : convexLt (P i₁) (P i₂)) :
    convexRank P i₁ < convexRank P i₂ := by
  let _ := Classical.propDecidable
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun i' hi' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      convexLt_trans (hP_ne i₁) (Finset.mem_filter.mp hi').2 hlt⟩) |>.mpr
    ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
      fun hi₁ ↦ convexLt_irrefl (hP_ne i₁) (Finset.mem_filter.mp hi₁).2⟩)

/-- **Bipartite convex-partition refinement**: if two families `P : Fin m → Set ℝ` and
`Q : Fin r → Set ℝ` of pairwise disjoint nonempty convex sets each cover a convex set `I ⊆ ℝ`,
then `I` is partitioned into `s ≤ m + r - 1` (and `s ≤ m * r`) pairwise disjoint nonempty convex
cells `E k` refining both `P` and `Q`. -/
theorem exists_convex_partition_of_two_partitions {I : Set ℝ} (hI : Convex ℝ I) {m r : ℕ}
    (P : Fin m → Set ℝ) (hP_conv : ∀ i, Convex ℝ (P i)) (hP_ne : ∀ i, (P i).Nonempty)
    (hP_disj : Pairwise (Disjoint on P)) (hP_cov : I ⊆ ⋃ i, P i)
    (Q : Fin r → Set ℝ) (hQ_conv : ∀ j, Convex ℝ (Q j)) (hQ_ne : ∀ j, (Q j).Nonempty)
    (hQ_disj : Pairwise (Disjoint on Q)) (hQ_cov : I ⊆ ⋃ j, Q j) :
    ∃ (s : ℕ) (E : Fin s → Set ℝ), s ≤ m + r - 1 ∧ s ≤ m * r ∧
      (∀ k, Convex ℝ (E k)) ∧
      (∀ k, (E k).Nonempty) ∧
      Pairwise (Disjoint on E) ∧
      I = ⋃ k, E k ∧
      (∀ k, ∃ i j, E k = I ∩ (P i ∩ Q j)) := by
  classical
  let piece : Fin m × Fin r → Set ℝ := fun p ↦ I ∩ (P p.1 ∩ Q p.2)
  let active : Finset (Fin m × Fin r) := Finset.univ.filter fun p ↦ (piece p).Nonempty
  have hcard_prod : active.card ≤ m * r :=
    (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
  have hcard_add : active.card ≤ m + r - 1 := by
    rcases active.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
    · simp [hemp]
    · have hm_pos : 0 < m := Fin.pos p₀.1
      have hr_pos : 0 < r := Fin.pos p₀.2
      let score : Fin m × Fin r → ℕ := fun p ↦ convexRank P p.1 + convexRank Q p.2
      have hscore_inj : Set.InjOn score (active : Set (Fin m × Fin r)) := by
        rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
        obtain ⟨x₁, _hx₁I, hx₁P, hx₁Q⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨x₂, _hx₂I, hx₂P, hx₂Q⟩ := (Finset.mem_filter.mp h2).2
        by_contra hne
        have hlt_or : convexLt (P i₁) (P i₂) ∧ convexRank Q j₁ ≤ convexRank Q j₂ ∨
            convexLt (P i₂) (P i₁) ∧ convexRank Q j₂ ≤ convexRank Q j₁ ∨
            (i₁ = i₂ ∧ (convexLt (Q j₁) (Q j₂) ∨ convexLt (Q j₂) (Q j₁))) := by
          rcases ne_or_eq i₁ i₂ with hi_ne | rfl
          · rcases convexLt_or_of_disjoint (hP_conv i₁) (hP_conv i₂) (hP_ne i₁) (hP_ne i₂)
                (hP_disj hi_ne) with hP12 | hP21
            · refine Or.inl ⟨hP12, ?_⟩
              rcases eq_or_ne j₁ j₂ with rfl | hj_ne
              · exact le_rfl
              · rcases convexLt_or_of_disjoint (hQ_conv j₁) (hQ_conv j₂) (hQ_ne j₁) (hQ_ne j₂)
                    (hQ_disj hj_ne) with hQ12 | hQ21
                · exact (rank_lt_of_convexLt hQ_ne hQ12).le
                · exact False.elim ((hP12 x₁ hx₁P x₂ hx₂P).trans (hQ21 x₂ hx₂Q x₁ hx₁Q) |>.false)
            · refine Or.inr (Or.inl ⟨hP21, ?_⟩)
              rcases eq_or_ne j₁ j₂ with rfl | hj_ne
              · exact le_rfl
              · rcases convexLt_or_of_disjoint (hQ_conv j₁) (hQ_conv j₂) (hQ_ne j₁) (hQ_ne j₂)
                    (hQ_disj hj_ne) with hQ12 | hQ21
                · exact False.elim ((hP21 x₂ hx₂P x₁ hx₁P).trans (hQ12 x₁ hx₁Q x₂ hx₂Q) |>.false)
                · exact (rank_lt_of_convexLt hQ_ne hQ21).le
          · have hj_ne : j₁ ≠ j₂ := fun hj ↦ hne (Prod.ext rfl hj)
            exact Or.inr (Or.inr ⟨rfl, convexLt_or_of_disjoint (hQ_conv j₁) (hQ_conv j₂)
              (hQ_ne j₁) (hQ_ne j₂) (hQ_disj hj_ne)⟩)
        change convexRank P i₁ + convexRank Q j₁ = convexRank P i₂ + convexRank Q j₂ at hEq
        rcases hlt_or with ⟨hP12, hQle⟩ | ⟨hP21, hQle⟩ | ⟨rfl, hQ12 | hQ21⟩
        · have h1' := rank_lt_of_convexLt hP_ne hP12
          omega
        · have h1' := rank_lt_of_convexLt hP_ne hP21
          omega
        · have h2' := rank_lt_of_convexLt hQ_ne hQ12
          omega
        · have h2' := rank_lt_of_convexLt hQ_ne hQ21
          omega
      have hsub_rng : active.image score ⊆ Finset.range (m + r - 1) := by
        intro s hs
        obtain ⟨⟨i, j⟩, _hij, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_range]
        have hi := convexRank_le P hP_ne i
        have hj := convexRank_le Q hQ_ne j
        change convexRank P i + convexRank Q j < m + r - 1
        omega
      calc active.card = (active.image score).card := (Finset.card_image_of_injOn hscore_inj).symm
        _ ≤ (Finset.range (m + r - 1)).card := Finset.card_le_card hsub_rng
        _ = m + r - 1 := Finset.card_range _
  let e : Fin active.card ≃ active := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨active.card, fun k ↦ piece (e k).val, hcard_add, hcard_prod,
    fun k ↦ hI.inter ((hP_conv (e k).val.1).inter (hQ_conv (e k).val.2)),
    fun k ↦ (Finset.mem_filter.mp (e k).property).2,
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
    ?_, fun k ↦ ⟨(e k).val.1, (e k).val.2, rfl⟩⟩
  · have hp_ne : (e k₁).val ≠ (e k₂).val := fun h ↦ hne (e.injective (Subtype.ext h))
    rcases ne_or_eq (e k₁).val.1 (e k₂).val.1 with hi | hi
    · exact Set.disjoint_left.mp (hP_disj hi) hx₁.2.1 hx₂.2.1
    · have hj : (e k₁).val.2 ≠ (e k₂).val.2 := fun hj ↦ hp_ne (Prod.ext hi hj)
      exact Set.disjoint_left.mp (hQ_disj hj) hx₁.2.2 hx₂.2.2
  · refine Subset.antisymm (fun x hxI ↦ ?_) (Set.iUnion_subset fun k ↦ Set.inter_subset_left)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP_cov hxI)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQ_cov hxI)
    have hp_mem : (i, j) ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxI, hi, hj⟩⟩
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨(i, j), hp_mem⟩, by simp [piece, hxI, hi, hj]⟩

/-- **Multi-partition convex refinement**: given `L` partitions of a convex set `I ⊆ ℝ` into at
most `b ≥ 1` pairwise disjoint nonempty convex sets each, `I` is partitioned into
`s ≤ 1 + L * (b - 1)` pairwise disjoint nonempty convex cells refining all `L` partitions. -/
theorem exists_convex_partition_of_family {I : Set ℝ} (hI : Convex ℝ I) {L b : ℕ} (hb : 1 ≤ b)
    (r : Fin L → ℕ) (hr_le : ∀ ℓ, r ℓ ≤ b)
    (Q : ∀ ℓ, Fin (r ℓ) → Set ℝ) (hQ_conv : ∀ ℓ j, Convex ℝ (Q ℓ j))
    (hQ_ne : ∀ ℓ j, (Q ℓ j).Nonempty) (hQ_disj : ∀ ℓ, Pairwise (Disjoint on Q ℓ))
    (hQ_cov : ∀ ℓ, I ⊆ ⋃ j, Q ℓ j) :
    ∃ (s : ℕ) (E : Fin s → Set ℝ), s ≤ 1 + L * (b - 1) ∧
      (∀ k, Convex ℝ (E k)) ∧
      (∀ k, (E k).Nonempty) ∧
      Pairwise (Disjoint on E) ∧
      I = ⋃ k, E k ∧
      (∀ k ℓ, ∃ j, E k ⊆ Q ℓ j) := by
  induction L with
  | zero =>
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · refine ⟨0, Fin.elim0, by omega, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k, by simp, fun k ↦ Fin.elim0 k⟩
    · refine ⟨1, fun _ ↦ I, by omega, fun _ ↦ hI, fun _ ↦ hIne,
        fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
        (Set.iUnion_const (ι := Fin 1) I).symm, fun _ ℓ ↦ Fin.elim0 ℓ⟩
  | succ L ih =>
    obtain ⟨m, P, hm_le, hP_conv, hP_ne, hP_disj, hP_eq, hP_ref⟩ :=
      ih (fun ℓ ↦ r ℓ.castSucc) (fun ℓ ↦ hr_le ℓ.castSucc)
        (fun ℓ ↦ Q ℓ.castSucc) (fun ℓ ↦ hQ_conv ℓ.castSucc)
        (fun ℓ ↦ hQ_ne ℓ.castSucc) (fun ℓ ↦ hQ_disj ℓ.castSucc)
        (fun ℓ ↦ hQ_cov ℓ.castSucc)
    obtain ⟨s, E, hs_add, hs_prod, hE_conv, hE_ne, hE_disj, hE_eq, hE_ref⟩ :=
      exists_convex_partition_of_two_partitions hI P hP_conv hP_ne hP_disj hP_eq.subset
        (Q (Fin.last L)) (hQ_conv (Fin.last L)) (hQ_ne (Fin.last L))
        (hQ_disj (Fin.last L)) (hQ_cov (Fin.last L))
    have hs_bound : s ≤ 1 + (L + 1) * (b - 1) := by
      rcases Nat.eq_zero_or_pos (r (Fin.last L)) with hr0 | hr_pos
      · have hs0 : s = 0 := by rw [hr0, Nat.mul_zero, Nat.le_zero] at hs_prod; exact hs_prod
        omega
      · have hrb : r (Fin.last L) ≤ b := hr_le (Fin.last L)
        calc s ≤ m + r (Fin.last L) - 1 := hs_add
          _ ≤ (1 + L * (b - 1)) + b - 1 := by omega
          _ = 1 + (L + 1) * (b - 1) := by rw [add_mul, one_mul]; omega
    refine ⟨s, E, hs_bound, hE_conv, hE_ne, hE_disj, hE_eq, fun k ℓ ↦ ?_⟩
    obtain ⟨i, j, hEk⟩ := hE_ref k
    induction ℓ using Fin.lastCases with
    | last =>
      exact ⟨j, fun x hx ↦ by rw [hEk] at hx; exact hx.2.2⟩
    | cast ℓ' =>
      obtain ⟨j', hj'⟩ := hP_ref i ℓ'
      exact ⟨j', fun x hx ↦ by rw [hEk] at hx; exact hj' hx.2.1⟩

end ConvexPartition

/-! ### 2. Linear-Combination Argmax Fibers -/

section ArgmaxFiber

/-- Deterministic maximizer of `μ * s₁ a + (1 - μ) * s₂ a` over a nonempty finite linearly ordered
candidate set `S : Finset α`, breaking ties by `Finset.min'`. -/
def selectLinearMax {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) (μ : ℝ) : α :=
  let _ := Classical.decEq ℝ
  let score : α → ℝ := fun a ↦ μ * s₁ a + (1 - μ) * s₂ a
  let m : ℝ := S.sup' hS score
  (S.filter fun a ↦ score a = m).min' (by
    obtain ⟨a₀, ha₀, hm⟩ := S.exists_mem_eq_sup' hS score
    exact ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hm.symm⟩⟩)

/-- `selectLinearMax s₁ s₂ S hS μ` belongs to `S`. -/
theorem selectLinearMax_mem {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) (μ : ℝ) :
    selectLinearMax s₁ s₂ S hS μ ∈ S := by
  let _ := Classical.decEq ℝ
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private theorem selectLinearMax_score_eq_sup' {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) (μ : ℝ) :
    μ * s₁ (selectLinearMax s₁ s₂ S hS μ) + (1 - μ) * s₂ (selectLinearMax s₁ s₂ S hS μ) =
      S.sup' hS (fun a ↦ μ * s₁ a + (1 - μ) * s₂ a) := by
  let _ := Classical.decEq ℝ
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (S.filter fun a ↦ μ * s₁ a + (1 - μ) * s₂ a = S.sup' hS (fun b ↦ μ * s₁ b + (1 - μ) * s₂ b))
    _)).2

/-- Every candidate `a ∈ S` has linear score at most that of `selectLinearMax s₁ s₂ S hS μ`. -/
theorem le_selectLinearMax {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) (μ : ℝ) {a : α} (ha : a ∈ S) :
    μ * s₁ a + (1 - μ) * s₂ a ≤
      μ * s₁ (selectLinearMax s₁ s₂ S hS μ) + (1 - μ) * s₂ (selectLinearMax s₁ s₂ S hS μ) := by
  rw [selectLinearMax_score_eq_sup']
  exact Finset.le_sup' (fun b ↦ μ * s₁ b + (1 - μ) * s₂ b) ha

/-- Any candidate `a ∈ S` tying the maximum score is at least `selectLinearMax s₁ s₂ S hS μ`. -/
theorem selectLinearMax_le_of_eq {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) (μ : ℝ) {a : α} (ha : a ∈ S)
    (heq : μ * s₁ a + (1 - μ) * s₂ a =
      μ * s₁ (selectLinearMax s₁ s₂ S hS μ) + (1 - μ) * s₂ (selectLinearMax s₁ s₂ S hS μ)) :
    selectLinearMax s₁ s₂ S hS μ ≤ a := by
  let _ := Classical.decEq ℝ
  rw [selectLinearMax_score_eq_sup'] at heq
  exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha, heq⟩)

/-- Characterization of `selectLinearMax s₁ s₂ S hS μ = a₀` for `a₀ ∈ S`. -/
theorem selectLinearMax_eq_iff {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) (μ : ℝ) {a₀ : α} (ha₀ : a₀ ∈ S) :
    selectLinearMax s₁ s₂ S hS μ = a₀ ↔
      (∀ a ∈ S, μ * s₁ a + (1 - μ) * s₂ a ≤ μ * s₁ a₀ + (1 - μ) * s₂ a₀) ∧
      (∀ a ∈ S, μ * s₁ a + (1 - μ) * s₂ a = μ * s₁ a₀ + (1 - μ) * s₂ a₀ → a₀ ≤ a) := by
  refine ⟨fun h ↦ h ▸ ⟨fun a ha ↦ le_selectLinearMax s₁ s₂ S hS μ ha,
      fun a ha heq ↦ selectLinearMax_le_of_eq s₁ s₂ S hS μ ha heq⟩,
    fun ⟨hle, hmin⟩ ↦ ?_⟩
  have hmem := selectLinearMax_mem s₁ s₂ S hS μ
  have heq : μ * s₁ (selectLinearMax s₁ s₂ S hS μ) +
      (1 - μ) * s₂ (selectLinearMax s₁ s₂ S hS μ) = μ * s₁ a₀ + (1 - μ) * s₂ a₀ :=
    le_antisymm (hle _ hmem) (le_selectLinearMax s₁ s₂ S hS μ ha₀)
  exact le_antisymm
    (selectLinearMax_le_of_eq s₁ s₂ S hS μ ha₀ heq.symm)
    (hmin _ hmem heq)

/-- For every candidate `a₀ : α`, the fiber `{μ : ℝ | selectLinearMax s₁ s₂ S hS μ = a₀}` is
convex in `ℝ`. -/
theorem convex_fiber_selectLinearMax {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) (a₀ : α) :
    Convex ℝ {μ : ℝ | selectLinearMax s₁ s₂ S hS μ = a₀} := by
  by_cases ha₀ : a₀ ∈ S
  · intro μ₁ hμ₁ μ₂ hμ₂ t₁ t₂ ht₁ ht₂ ht12
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hμ₁ hμ₂ ⊢
    obtain ⟨hle₁, hmin₁⟩ := (selectLinearMax_eq_iff s₁ s₂ S hS μ₁ ha₀).mp hμ₁
    obtain ⟨hle₂, hmin₂⟩ := (selectLinearMax_eq_iff s₁ s₂ S hS μ₂ ha₀).mp hμ₂
    let μ : ℝ := t₁ * μ₁ + t₂ * μ₂
    have hcomb : ∀ a : α, μ * s₁ a + (1 - μ) * s₂ a =
        t₁ * (μ₁ * s₁ a + (1 - μ₁) * s₂ a) + t₂ * (μ₂ * s₁ a + (1 - μ₂) * s₂ a) := by
      intro a
      dsimp only [μ]
      rw [show 1 - (t₁ * μ₁ + t₂ * μ₂) = t₁ * (1 - μ₁) + t₂ * (1 - μ₂) by linarith]
      ring
    refine (selectLinearMax_eq_iff s₁ s₂ S hS μ ha₀).mpr ⟨fun a ha ↦ ?_, fun a ha heq ↦ ?_⟩
    · rw [hcomb a, hcomb a₀]
      exact add_le_add (mul_le_mul_of_nonneg_left (hle₁ a ha) ht₁)
        (mul_le_mul_of_nonneg_left (hle₂ a ha) ht₂)
    · rw [hcomb a, hcomb a₀] at heq
      have h1 : t₁ * (μ₁ * s₁ a + (1 - μ₁) * s₂ a) ≤ t₁ * (μ₁ * s₁ a₀ + (1 - μ₁) * s₂ a₀) :=
        mul_le_mul_of_nonneg_left (hle₁ a ha) ht₁
      have h2 : t₂ * (μ₂ * s₁ a + (1 - μ₂) * s₂ a) ≤ t₂ * (μ₂ * s₁ a₀ + (1 - μ₂) * s₂ a₀) :=
        mul_le_mul_of_nonneg_left (hle₂ a ha) ht₂
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · have ht₂_pos : 0 < t₂ := by linarith
        have heq₂ : t₂ * (μ₂ * s₁ a + (1 - μ₂) * s₂ a) =
            t₂ * (μ₂ * s₁ a₀ + (1 - μ₂) * s₂ a₀) := by linarith
        exact hmin₂ a ha (mul_left_cancel₀ ht₂_pos.ne' heq₂)
      · have heq₁ : t₁ * (μ₁ * s₁ a + (1 - μ₁) * s₂ a) =
            t₁ * (μ₁ * s₁ a₀ + (1 - μ₁) * s₂ a₀) := by linarith
        exact hmin₁ a ha (mul_left_cancel₀ ht₁_pos.ne' heq₁)
  · have hemp : {μ : ℝ | selectLinearMax s₁ s₂ S hS μ = a₀} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ha₀ (hμ ▸ selectLinearMax_mem s₁ s₂ S hS μ)
    rw [hemp]
    exact convex_empty

/-- Partitioning any convex set `I ⊆ ℝ` into `r ≤ S.card` pairwise disjoint nonempty convex
cells on each of which `selectLinearMax s₁ s₂ S hS` is constant. -/
theorem exists_convex_partition_selectLinearMax {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (S : Finset α) (hS : S.Nonempty) {I : Set ℝ} (hI : Convex ℝ I) :
    ∃ (r : ℕ) (P : Fin r → Set ℝ), r ≤ S.card ∧
      (∀ j, Convex ℝ (P j)) ∧
      (∀ j, (P j).Nonempty) ∧
      Pairwise (Disjoint on P) ∧
      I = ⋃ j, P j ∧
      (∀ j, ∃ a ∈ S, ∀ μ ∈ P j, selectLinearMax s₁ s₂ S hS μ = a) := by
  classical
  let cell : α → Set ℝ := fun a ↦ I ∩ {μ : ℝ | selectLinearMax s₁ s₂ S hS μ = a}
  let active : Finset α := S.filter fun a ↦ (cell a).Nonempty
  have hcard : active.card ≤ S.card := Finset.card_filter_le _ _
  let e : Fin active.card ≃ active := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨active.card, fun j ↦ cell (e j).val, hcard,
    fun j ↦ hI.inter (convex_fiber_selectLinearMax s₁ s₂ S hS (e j).val),
    fun j ↦ (Finset.mem_filter.mp (e j).property).2,
    fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun μ h1 h2 ↦
      hne (e.injective (Subtype.ext (h1.2.symm.trans h2.2))),
    ?_, fun j ↦ ⟨(e j).val, (Finset.mem_filter.mp (e j).property).1, fun _ hμ ↦ hμ.2⟩⟩
  refine Subset.antisymm (fun μ hμI ↦ ?_) (Set.iUnion_subset fun j ↦ Set.inter_subset_left)
  let a := selectLinearMax s₁ s₂ S hS μ
  have ha_mem : a ∈ active := Finset.mem_filter.mpr
    ⟨selectLinearMax_mem s₁ s₂ S hS μ, ⟨μ, hμI, rfl⟩⟩
  exact Set.mem_iUnion.mpr ⟨e.symm ⟨a, ha_mem⟩, by simp [cell, a, hμI]⟩

/-- Canonical `[Nontrivial]` separation and active decision-flip witnesses on `ℝ`. -/
theorem exists_nontrivial_convexPartition_witness :
    Nontrivial ℝ ∧
    (∃ (m : ℕ) (E : Fin m → Set ℝ), m ≤ 5 ∧
      (∀ i, Convex ℝ (E i)) ∧ (∀ i, (E i).Nonempty) ∧
      Pairwise (Disjoint on E) ∧ (∀ x : ℝ, ∃ i, x ∈ E i)) ∧
    (let S : Finset ℕ := {0, 1}
     let hS : S.Nonempty := ⟨0, by simp [S]⟩
     let s₁ : ℕ → ℝ := fun a ↦ if a = 0 then 0 else 1
     let s₂ : ℕ → ℝ := fun a ↦ if a = 0 then 1 else 0
     selectLinearMax s₁ s₂ S hS (1 / 4) = 0 ∧
     selectLinearMax s₁ s₂ S hS (3 / 4) = 1 ∧
     selectLinearMax s₁ s₂ S hS (1 / 4) ≠ selectLinearMax s₁ s₂ S hS (3 / 4)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · obtain ⟨m, E, hm, hconv, hne, hdisj, hcov, _⟩ :=
      exists_convex_partition_refine
        (fun k : Fin 2 ↦ if k = 0 then Set.Icc (0 : ℝ) 2 else Set.Icc (1 : ℝ) 3)
        (fun k ↦ by fin_cases k <;> exact convex_Icc _ _)
    exact ⟨m, E, by omega, hconv, hne, hdisj, hcov⟩
  · dsimp only
    set S : Finset ℕ := {0, 1}
    have hS : S.Nonempty := ⟨0, by simp [S]⟩
    let s₁ : ℕ → ℝ := fun a ↦ if a = 0 then 0 else 1
    let s₂ : ℕ → ℝ := fun a ↦ if a = 0 then 1 else 0
    have h14 : selectLinearMax s₁ s₂ S hS (1 / 4) = 0 := by
      refine (selectLinearMax_eq_iff s₁ s₂ S hS (1 / 4) (by simp [S])).mpr
        ⟨fun a ha ↦ ?_, fun a ha heq ↦ ?_⟩
      · fin_cases ha <;> norm_num [s₁, s₂]
      · fin_cases ha
        · exact le_rfl
        · norm_num [s₁, s₂] at heq
    have h34 : selectLinearMax s₁ s₂ S hS (3 / 4) = 1 := by
      refine (selectLinearMax_eq_iff s₁ s₂ S hS (3 / 4) (by simp [S])).mpr
        ⟨fun a ha ↦ ?_, fun a ha heq ↦ ?_⟩
      · fin_cases ha <;> norm_num [s₁, s₂]
      · fin_cases ha
        · norm_num [s₁, s₂] at heq
        · exact le_rfl
    exact ⟨h14, h34, by rw [h14, h34]; decide⟩

end ArgmaxFiber

end ProbabilityTheory

end
