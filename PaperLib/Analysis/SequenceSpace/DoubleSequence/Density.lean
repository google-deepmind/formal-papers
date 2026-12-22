/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SequenceSpace.DoubleSequence.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Double Natural Density, Upper/Lower Double Density, and Dense Double Subsequences

This module develops one-based rectangle counts `PaperLib.DoubleSequence.rectCount` and empirical
double densities `PaperLib.DoubleSequence.rectDensity` on subsets $K \subseteq \mathbb{N} \times
\mathbb{N}$, double natural density `PaperLib.DoubleSequence.HasDoubleDensity` along
`Filter.atTop ×ˢ Filter.atTop`, upper and lower double natural densities
(`PaperLib.DoubleSequence.upperDoubleDensity`, `PaperLib.DoubleSequence.lowerDoubleDensity`),
dense double subsequences `PaperLib.DoubleSequence.IsDenseDoubleSubseq`, bridges from
one-dimensional asymptotic natural density (`ProbabilityTheory.HasAsymptoticDensity`) on product
sets $A \times B$, and concrete parity, perfect-square, and non-existence witnesses.

## Main definitions

* `PaperLib.DoubleSequence.rectCount`: one-based rectangle count
  $|K \cap ([1, m] \times [1, n])|$.
* `PaperLib.DoubleSequence.rectDensity`: empirical double density $d_{m,n}(K)$.
* `PaperLib.DoubleSequence.HasDoubleDensity`: Pringsheim double natural density along
  `Filter.atTop ×ˢ Filter.atTop`.
* `PaperLib.DoubleSequence.upperDoubleDensity`, `PaperLib.DoubleSequence.lowerDoubleDensity`:
  upper and lower double natural densities along `Filter.atTop ×ˢ Filter.atTop`.
* `PaperLib.DoubleSequence.IsDenseDoubleSubseq`: dense double subsequences of $\mathbb{N}^2$.

## Main results

* `PaperLib.DoubleSequence.rectCount_def`, `PaperLib.DoubleSequence.rectCount_eq_card_filter`,
  `PaperLib.DoubleSequence.rectCount_zero_left`, `PaperLib.DoubleSequence.rectCount_zero_right`,
  `PaperLib.DoubleSequence.rectCount_empty`, `PaperLib.DoubleSequence.rectCount_univ`,
  `PaperLib.DoubleSequence.rectCount_le`, `PaperLib.DoubleSequence.rectCount_mono`,
  `PaperLib.DoubleSequence.rectCount_add_compl`,
  `PaperLib.DoubleSequence.rectCount_union_disjoint`,
  `PaperLib.DoubleSequence.rectCount_union_le`, `PaperLib.DoubleSequence.rectCount_biUnion_le`,
  `PaperLib.DoubleSequence.rectCount_prod`, `PaperLib.DoubleSequence.rectCount_abs_sub_Iio_le`:
  combinatorial calculus for one-based rectangle counts.
* `PaperLib.DoubleSequence.rectDensity_def`, `PaperLib.DoubleSequence.rectDensity_zero_left`,
  `PaperLib.DoubleSequence.rectDensity_zero_right`, `PaperLib.DoubleSequence.rectDensity_empty`,
  `PaperLib.DoubleSequence.rectDensity_nonneg`, `PaperLib.DoubleSequence.rectDensity_le_one`,
  `PaperLib.DoubleSequence.rectDensity_univ`, `PaperLib.DoubleSequence.rectDensity_compl`,
  `PaperLib.DoubleSequence.rectDensity_mono`,
  `PaperLib.DoubleSequence.rectDensity_union_disjoint`,
  `PaperLib.DoubleSequence.rectDensity_union_le`,
  `PaperLib.DoubleSequence.rectDensity_biUnion_le`, `PaperLib.DoubleSequence.rectDensity_prod`,
  `PaperLib.DoubleSequence.isBoundedUnder_le_rectDensity`,
  `PaperLib.DoubleSequence.isCoboundedUnder_le_rectDensity`,
  `PaperLib.DoubleSequence.isBoundedUnder_ge_rectDensity`,
  `PaperLib.DoubleSequence.isCoboundedUnder_ge_rectDensity`: empirical double density calculus
  and boundedness along `Filter.atTop ×ˢ Filter.atTop`.
* `PaperLib.DoubleSequence.hasDoubleDensity_iff`, `PaperLib.DoubleSequence.HasDoubleDensity.unique`,
  `PaperLib.DoubleSequence.HasDoubleDensity.nonneg`,
  `PaperLib.DoubleSequence.HasDoubleDensity.le_one`,
  `PaperLib.DoubleSequence.hasDoubleDensity_empty`,
  `PaperLib.DoubleSequence.hasDoubleDensity_univ`, `PaperLib.DoubleSequence.HasDoubleDensity.compl`,
  `PaperLib.DoubleSequence.HasDoubleDensity.mono_le`,
  `PaperLib.DoubleSequence.HasDoubleDensity.union_disjoint`,
  `PaperLib.DoubleSequence.HasDoubleDensity.union_zero`,
  `PaperLib.DoubleSequence.HasDoubleDensity.zero_of_subset`,
  `PaperLib.DoubleSequence.HasDoubleDensity.inter_compl_zero`,
  `PaperLib.DoubleSequence.HasDoubleDensity.nonempty_compl_of_zero`,
  `PaperLib.DoubleSequence.HasDoubleDensity.exists_not_mem_and_not_mem_of_zero`,
  `PaperLib.DoubleSequence.hasDoubleDensity_zero_of_finite`,
  `PaperLib.DoubleSequence.hasDoubleDensity_fst_lt_or_snd_lt_zero`,
  `PaperLib.DoubleSequence.hasDoubleDensity_prod`,
  `PaperLib.DoubleSequence.HasDoubleDensity.exists_not_mem_ge`: double natural density calculus
  and product bridge.
* `PaperLib.DoubleSequence.HasDoubleDensity.lowerDoubleDensity_eq`,
  `PaperLib.DoubleSequence.HasDoubleDensity.upperDoubleDensity_eq`,
  `PaperLib.DoubleSequence.lowerDoubleDensity_le_upperDoubleDensity`,
  `PaperLib.DoubleSequence.lowerDoubleDensity_nonneg`,
  `PaperLib.DoubleSequence.lowerDoubleDensity_le_one`,
  `PaperLib.DoubleSequence.upperDoubleDensity_nonneg`,
  `PaperLib.DoubleSequence.upperDoubleDensity_le_one`,
  `PaperLib.DoubleSequence.upperDoubleDensity_empty`,
  `PaperLib.DoubleSequence.upperDoubleDensity_univ`,
  `PaperLib.DoubleSequence.upperDoubleDensity_mono`,
  `PaperLib.DoubleSequence.upperDoubleDensity_union_le`,
  `PaperLib.DoubleSequence.upperDoubleDensity_biUnion_le`,
  `PaperLib.DoubleSequence.not_hasDoubleDensity_zero_iff_pos_upperDoubleDensity`,
  `PaperLib.DoubleSequence.pos_upperDoubleDensity_sdiff_of_zero`,
  `PaperLib.DoubleSequence.exists_mem_not_mem_of_pos_upperDoubleDensity_of_zero`:
  upper/lower double density API and positive upper-density separation lemmas.
* `PaperLib.DoubleSequence.isDenseDoubleSubseq_def`,
  `PaperLib.DoubleSequence.isDenseDoubleSubseq_iff`,
  `PaperLib.DoubleSequence.IsDenseDoubleSubseq.tendsto_mul_div_one`,
  `PaperLib.DoubleSequence.IsDenseDoubleSubseq.hasDoubleDensity_zero_preimage`,
  `PaperLib.DoubleSequence.isDenseDoubleSubseq_id`,
  `PaperLib.DoubleSequence.not_isDenseDoubleSubseq_double`: dense double subsequences and
  zero-density preimage preservation.
* `PaperLib.DoubleSequence.hasDoubleDensity_even_add_even`,
  `PaperLib.DoubleSequence.hasDoubleDensity_odd_add_odd`,
  `PaperLib.DoubleSequence.hasDoubleDensity_square_or_square_zero`,
  `PaperLib.DoubleSequence.hasDoubleDensity_square_and_square_zero`,
  `PaperLib.DoubleSequence.exists_not_exists_hasDoubleDensity`: concrete parity, square, and
  non-existence witnesses.

## References

* Mursaleen and O. H. H. Edely, *Statistical convergence of double sequences*, J. Math. Anal.
  Appl. **288** (2003), no. 1, 223–231, `doi:10.1016/j.jmaa.2003.08.004`.
* B. C. Tripathy, *Statistically convergent double sequences*, Tamkang J. Math. **34** (2003),
  no. 3, 231–237, `doi:10.5556/j.tkjm.34.2003.314`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press
  (2000), `doi:10.1093/oso/9780198501657.001.0001`.
* Rahul Mondal, Nesar Hossain, *Rough Statistical Convergence of Double Sequences in
  Probabilistic Normed Spaces*, arXiv:2302.11142 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.DoubleSequence

private lemma ncard_Icc_one (k : ℕ) : (Set.Icc 1 k).ncard = k := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

private lemma ncard_Iio_nat (k : ℕ) : (Set.Iio k).ncard = k := by
  rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

private lemma finite_rect (m n : ℕ) : (Set.Icc 1 m ×ˢ Set.Icc 1 n).Finite :=
  (Set.finite_Icc 1 m).prod (Set.finite_Icc 1 n)

/-! ### One-based rectangle count -/

section RectCount

/-- One-based rectangle count $|K \cap ([1, m] \times [1, n])|$ of a subset
$K \subseteq \mathbb{N} \times \mathbb{N}$. -/
@[expose] noncomputable def rectCount (K : Set (ℕ × ℕ)) (m n : ℕ) : ℕ :=
  (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)).ncard

/-- Definitional unfolding of `PaperLib.DoubleSequence.rectCount`. -/
lemma rectCount_def (K : Set (ℕ × ℕ)) (m n : ℕ) :
    rectCount K m n = (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)).ncard := rfl

/-- Filter-cardinality representation of `PaperLib.DoubleSequence.rectCount`. -/
lemma rectCount_eq_card_filter (K : Set (ℕ × ℕ)) [DecidablePred (· ∈ K)] (m n : ℕ) :
    rectCount K m n = ((Finset.Icc 1 m ×ˢ Finset.Icc 1 n).filter (· ∈ K)).card := by
  rw [rectCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
    Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq]
  tauto

/-- On a rectangle with first side $0$, `PaperLib.DoubleSequence.rectCount` vanishes. -/
@[simp, grind =]
lemma rectCount_zero_left (K : Set (ℕ × ℕ)) (n : ℕ) : rectCount K 0 n = 0 := by
  simp [rectCount_def]

/-- On a rectangle with second side $0$, `PaperLib.DoubleSequence.rectCount` vanishes. -/
@[simp, grind =]
lemma rectCount_zero_right (K : Set (ℕ × ℕ)) (m : ℕ) : rectCount K m 0 = 0 := by
  simp [rectCount_def]

/-- The rectangle count of the empty set is $0$. -/
@[simp, grind =]
lemma rectCount_empty (m n : ℕ) : rectCount ∅ m n = 0 := by
  simp [rectCount_def]

/-- The rectangle count of `Set.univ` on $[1, m] \times [1, n]$ equals $m \cdot n$. -/
@[simp, grind =]
lemma rectCount_univ (m n : ℕ) : rectCount Set.univ m n = m * n := by
  rw [rectCount_def, Set.univ_inter, Set.ncard_prod, ncard_Icc_one, ncard_Icc_one]

/-- Upper bound `rectCount K m n ≤ m * n`. -/
lemma rectCount_le (K : Set (ℕ × ℕ)) (m n : ℕ) : rectCount K m n ≤ m * n := by
  calc
    rectCount K m n = (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)).ncard := rectCount_def K m n
    _ ≤ (Set.Icc 1 m ×ˢ Set.Icc 1 n).ncard :=
      Set.ncard_inter_le_ncard_right K _ (finite_rect m n)
    _ = m * n := by rw [← Set.univ_inter (Set.Icc 1 m ×ˢ Set.Icc 1 n), ← rectCount_def,
      rectCount_univ]

/-- Monotonicity of `PaperLib.DoubleSequence.rectCount` under set inclusion. -/
lemma rectCount_mono {K₁ K₂ : Set (ℕ × ℕ)} (h : K₁ ⊆ K₂) (m n : ℕ) :
    rectCount K₁ m n ≤ rectCount K₂ m n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((finite_rect m n).subset Set.inter_subset_right)

/-- Complement partition identity for `PaperLib.DoubleSequence.rectCount`. -/
lemma rectCount_add_compl (K : Set (ℕ × ℕ)) (m n : ℕ) :
    rectCount K m n + rectCount Kᶜ m n = m * n := by
  have hfin := finite_rect m n
  have hdisj : Disjoint (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n))
      (Kᶜ ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)) :=
    Disjoint.mono_left Set.inter_subset_left
      (Disjoint.mono_right Set.inter_subset_left disjoint_compl_right)
  rw [rectCount_def, rectCount_def, ← Set.ncard_union_eq hdisj
    (hfin.subset Set.inter_subset_right) (hfin.subset Set.inter_subset_right),
    ← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter,
    Set.ncard_prod, ncard_Icc_one, ncard_Icc_one]

/-- Disjoint additivity of `PaperLib.DoubleSequence.rectCount`. -/
lemma rectCount_union_disjoint {K₁ K₂ : Set (ℕ × ℕ)} (h : Disjoint K₁ K₂) (m n : ℕ) :
    rectCount (K₁ ∪ K₂) m n = rectCount K₁ m n + rectCount K₂ m n := by
  have hfin := finite_rect m n
  have hdisj : Disjoint (K₁ ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n))
      (K₂ ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)) :=
    Disjoint.mono_left Set.inter_subset_left (Disjoint.mono_right Set.inter_subset_left h)
  rw [rectCount_def, rectCount_def, rectCount_def, Set.union_inter_distrib_right,
    Set.ncard_union_eq hdisj (hfin.subset Set.inter_subset_right)
      (hfin.subset Set.inter_subset_right)]

/-- Binary subadditivity of `PaperLib.DoubleSequence.rectCount`. -/
lemma rectCount_union_le (K₁ K₂ : Set (ℕ × ℕ)) (m n : ℕ) :
    rectCount (K₁ ∪ K₂) m n ≤ rectCount K₁ m n + rectCount K₂ m n := by
  rw [rectCount_def, rectCount_def, rectCount_def, Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

/-- Finite-union subadditivity of `PaperLib.DoubleSequence.rectCount`. -/
lemma rectCount_biUnion_le {ι : Type*} (s : Finset ι) (K : ι → Set (ℕ × ℕ)) (m n : ℕ) :
    rectCount (⋃ i ∈ s, K i) m n ≤ ∑ i ∈ s, rectCount (K i) m n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hcons : (⋃ i ∈ insert a s, K i) = K a ∪ ⋃ i ∈ s, K i := by ext; simp
    rw [hcons, Finset.sum_insert has]
    exact (rectCount_union_le (K a) _ m n).trans (Nat.add_le_add_left ih _)

/-- Product formula for `PaperLib.DoubleSequence.rectCount` on Cartesian products $A \times B$. -/
lemma rectCount_prod (A B : Set ℕ) (m n : ℕ) :
    rectCount (A ×ˢ B) m n = (A ∩ Set.Icc 1 m).ncard * (B ∩ Set.Icc 1 n).ncard := by
  rw [rectCount_def, Set.prod_inter_prod, Set.ncard_prod]

/-- Difference bound between the one-based rectangle count `rectCount K m n` on
$[1, m] \times [1, n]$ and the zero-based rectangle count on $[0, m) \times [0, n)$. -/
lemma rectCount_abs_sub_Iio_le (K : Set (ℕ × ℕ)) (m n : ℕ) :
    |(rectCount K m n : ℝ) - ((K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard : ℝ)| ≤ (m : ℝ) + n := by
  have hfin1 := finite_rect m n
  have hfin2 : (Set.Iio m ×ˢ Set.Iio n).Finite :=
    (Set.finite_Iio m).prod (Set.finite_Iio n)
  have hsub1 : K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n) ⊆
      (K ∩ (Set.Iio m ×ˢ Set.Iio n)) ∪
        (({m} ×ˢ Set.Icc 1 n) ∪ (Set.Icc 1 m ×ˢ {n})) := by
    rintro ⟨i, j⟩ ⟨hK, ⟨hi1, him⟩, ⟨hj1, hjn⟩⟩
    by_cases him_eq : i = m
    · exact Or.inr (Or.inl ⟨him_eq, hj1, hjn⟩)
    · by_cases hjn_eq : j = n
      · exact Or.inr (Or.inr ⟨⟨hi1, him⟩, hjn_eq⟩)
      · exact Or.inl ⟨hK, lt_of_le_of_ne him him_eq, lt_of_le_of_ne hjn hjn_eq⟩
  have hsub2 : K ∩ (Set.Iio m ×ˢ Set.Iio n) ⊆
      (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)) ∪
        (({0} ×ˢ Set.Iio n) ∪ (Set.Iio m ×ˢ {0})) := by
    rintro ⟨i, j⟩ ⟨hK, him, hjn⟩
    by_cases hi0 : i = 0
    · exact Or.inr (Or.inl ⟨hi0, hjn⟩)
    · by_cases hj0 : j = 0
      · exact Or.inr (Or.inr ⟨him, hj0⟩)
      · exact Or.inl ⟨hK, ⟨Nat.pos_of_ne_zero hi0, le_of_lt him⟩,
          ⟨Nat.pos_of_ne_zero hj0, le_of_lt hjn⟩⟩
  have hbd1 : ({m} ×ˢ Set.Icc 1 n).ncard + (Set.Icc 1 m ×ˢ {n}).ncard = n + m := by
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul, ncard_Icc_one,
      Set.ncard_prod, Set.ncard_singleton, mul_one, ncard_Icc_one]
  have hbd2 : ({0} ×ˢ Set.Iio n).ncard + (Set.Iio m ×ˢ {0}).ncard = n + m := by
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul, ncard_Iio_nat,
      Set.ncard_prod, Set.ncard_singleton, mul_one, ncard_Iio_nat]
  have hfin_u1 : ((K ∩ (Set.Iio m ×ˢ Set.Iio n)) ∪
      (({m} ×ˢ Set.Icc 1 n) ∪ (Set.Icc 1 m ×ˢ {n}))).Finite :=
    (hfin2.subset Set.inter_subset_right).union
      (((Set.finite_singleton m).prod (Set.finite_Icc 1 n)).union
        ((Set.finite_Icc 1 m).prod (Set.finite_singleton n)))
  have hfin_u2 : ((K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)) ∪
      (({0} ×ˢ Set.Iio n) ∪ (Set.Iio m ×ˢ {0}))).Finite :=
    (hfin1.subset Set.inter_subset_right).union
      (((Set.finite_singleton 0).prod (Set.finite_Iio n)).union
        ((Set.finite_Iio m).prod (Set.finite_singleton 0)))
  have hle1 : rectCount K m n ≤ (K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard + (m + n) := by
    rw [rectCount_def]
    calc
      (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)).ncard
          ≤ ((K ∩ (Set.Iio m ×ˢ Set.Iio n)) ∪
              (({m} ×ˢ Set.Icc 1 n) ∪ (Set.Icc 1 m ×ˢ {n}))).ncard :=
        Set.ncard_le_ncard hsub1 hfin_u1
      _ ≤ (K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard +
            (({m} ×ˢ Set.Icc 1 n) ∪ (Set.Icc 1 m ×ˢ {n})).ncard := Set.ncard_union_le _ _
      _ ≤ (K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard +
            (({m} ×ˢ Set.Icc 1 n).ncard + (Set.Icc 1 m ×ˢ {n}).ncard) :=
        Nat.add_le_add_left (Set.ncard_union_le _ _) _
      _ = (K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard + (m + n) := by rw [hbd1, add_comm n m]
  have hle2 : (K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard ≤ rectCount K m n + (m + n) := by
    rw [rectCount_def]
    calc
      (K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard
          ≤ ((K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)) ∪
              (({0} ×ˢ Set.Iio n) ∪ (Set.Iio m ×ˢ {0}))).ncard :=
        Set.ncard_le_ncard hsub2 hfin_u2
      _ ≤ (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)).ncard +
            (({0} ×ˢ Set.Iio n) ∪ (Set.Iio m ×ˢ {0})).ncard := Set.ncard_union_le _ _
      _ ≤ (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)).ncard +
            (({0} ×ˢ Set.Iio n).ncard + (Set.Iio m ×ˢ {0}).ncard) :=
        Nat.add_le_add_left (Set.ncard_union_le _ _) _
      _ = (K ∩ (Set.Icc 1 m ×ˢ Set.Icc 1 n)).ncard + (m + n) := by rw [hbd2, add_comm n m]
  have hle1' : (rectCount K m n : ℝ) ≤
      ((K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard : ℝ) + ((m : ℝ) + n) := by exact_mod_cast hle1
  have hle2' : ((K ∩ (Set.Iio m ×ˢ Set.Iio n)).ncard : ℝ) ≤
      (rectCount K m n : ℝ) + ((m : ℝ) + n) := by exact_mod_cast hle2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end RectCount

/-! ### Empirical double density -/

section RectDensity

/-- Empirical double density $d_{m,n}(K) = |K \cap ([1, m] \times [1, n])| / (mn)$ of a subset
$K \subseteq \mathbb{N} \times \mathbb{N}$ (taking value $0$ when $m = 0$ or $n = 0$). -/
@[expose] noncomputable def rectDensity (K : Set (ℕ × ℕ)) (m n : ℕ) : ℝ :=
  (rectCount K m n : ℝ) / ((m : ℝ) * (n : ℝ))

/-- Definitional unfolding of `PaperLib.DoubleSequence.rectDensity`. -/
lemma rectDensity_def (K : Set (ℕ × ℕ)) (m n : ℕ) :
    rectDensity K m n = (rectCount K m n : ℝ) / ((m : ℝ) * (n : ℝ)) := rfl

/-- Empirical double density vanishes when $m = 0$. -/
@[simp, grind =]
lemma rectDensity_zero_left (K : Set (ℕ × ℕ)) (n : ℕ) : rectDensity K 0 n = 0 := by
  simp [rectDensity_def]

/-- Empirical double density vanishes when $n = 0$. -/
@[simp, grind =]
lemma rectDensity_zero_right (K : Set (ℕ × ℕ)) (m : ℕ) : rectDensity K m 0 = 0 := by
  simp [rectDensity_def]

/-- Empirical double density of the empty set is $0$. -/
@[simp, grind =]
lemma rectDensity_empty (m n : ℕ) : rectDensity ∅ m n = 0 := by
  simp [rectDensity_def]

/-- Empirical double density is always nonnegative. -/
lemma rectDensity_nonneg (K : Set (ℕ × ℕ)) (m n : ℕ) : 0 ≤ rectDensity K m n :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Empirical double density is always at most $1$. -/
lemma rectDensity_le_one (K : Set (ℕ × ℕ)) (m n : ℕ) : rectDensity K m n ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  rw [rectDensity_def, div_le_one hmn]
  exact_mod_cast rectCount_le K m n

/-- For $1 \le m$ and $1 \le n$, the empirical double density of `Set.univ` equals $1$. -/
theorem rectDensity_univ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rectDensity Set.univ m n = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rectDensity_def, rectCount_univ, Nat.cast_mul, div_self (mul_ne_zero hm0 hn0)]

/-- Complement identity for empirical double density when $1 \le m$ and $1 \le n$:
$d_{m,n}(K^c) = 1 - d_{m,n}(K)$. -/
theorem rectDensity_compl (K : Set (ℕ × ℕ)) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rectDensity Kᶜ m n = 1 - rectDensity K m n := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn0 : (m : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero hm0 hn0
  have hcast : (rectCount K m n : ℝ) + (rectCount Kᶜ m n : ℝ) = (m : ℝ) * (n : ℝ) := by
    exact_mod_cast rectCount_add_compl K m n
  rw [rectDensity_def, rectDensity_def, eq_sub_iff_add_eq, ← add_div, add_comm, hcast,
    div_self hmn0]

/-- Monotonicity of `PaperLib.DoubleSequence.rectDensity` under set inclusion. -/
theorem rectDensity_mono {K₁ K₂ : Set (ℕ × ℕ)} (h : K₁ ⊆ K₂) (m n : ℕ) :
    rectDensity K₁ m n ≤ rectDensity K₂ m n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (rectCount_mono h m n))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Disjoint additivity of `PaperLib.DoubleSequence.rectDensity`. -/
theorem rectDensity_union_disjoint {K₁ K₂ : Set (ℕ × ℕ)} (h : Disjoint K₁ K₂) (m n : ℕ) :
    rectDensity (K₁ ∪ K₂) m n = rectDensity K₁ m n + rectDensity K₂ m n := by
  simp only [rectDensity_def, rectCount_union_disjoint h, Nat.cast_add, add_div]

/-- Binary subadditivity of `PaperLib.DoubleSequence.rectDensity`. -/
theorem rectDensity_union_le (K₁ K₂ : Set (ℕ × ℕ)) (m n : ℕ) :
    rectDensity (K₁ ∪ K₂) m n ≤ rectDensity K₁ m n + rectDensity K₂ m n := by
  rw [rectDensity_def, rectDensity_def, rectDensity_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact_mod_cast rectCount_union_le K₁ K₂ m n

/-- Finite-union subadditivity of `PaperLib.DoubleSequence.rectDensity`. -/
theorem rectDensity_biUnion_le {ι : Type*} (s : Finset ι) (K : ι → Set (ℕ × ℕ)) (m n : ℕ) :
    rectDensity (⋃ i ∈ s, K i) m n ≤ ∑ i ∈ s, rectDensity (K i) m n := by
  simp only [rectDensity_def, div_eq_mul_inv, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr
    (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)))
  exact_mod_cast rectCount_biUnion_le s K m n

/-- Product factorization of `PaperLib.DoubleSequence.rectDensity` on $A \times B$. -/
theorem rectDensity_prod (A B : Set ℕ) (m n : ℕ) :
    rectDensity (A ×ˢ B) m n =
      (((A ∩ Set.Icc 1 m).ncard : ℝ) / (m : ℝ)) * (((B ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) := by
  rw [rectDensity_def, rectCount_prod, Nat.cast_mul, div_mul_div_comm]

/-- Empirical double density is bounded above along `Filter.atTop ×ˢ Filter.atTop`. -/
lemma isBoundedUnder_le_rectDensity (K : Set (ℕ × ℕ)) :
    (Filter.atTop ×ˢ Filter.atTop).IsBoundedUnder (· ≤ ·) (Function.uncurry (rectDensity K)) :=
  Filter.isBoundedUnder_of ⟨1, fun p ↦ rectDensity_le_one K p.1 p.2⟩

/-- Empirical double density is cobounded above along `Filter.atTop ×ˢ Filter.atTop`. -/
lemma isCoboundedUnder_le_rectDensity (K : Set (ℕ × ℕ)) :
    (Filter.atTop ×ˢ Filter.atTop).IsCoboundedUnder (· ≤ ·)
      (Function.uncurry (rectDensity K)) :=
  (Filter.isBoundedUnder_of (α := ℝ) ⟨0, fun p ↦ rectDensity_nonneg K p.1 p.2⟩).isCoboundedUnder_le

/-- Empirical double density is bounded below along `Filter.atTop ×ˢ Filter.atTop`. -/
lemma isBoundedUnder_ge_rectDensity (K : Set (ℕ × ℕ)) :
    (Filter.atTop ×ˢ Filter.atTop).IsBoundedUnder (· ≥ ·) (Function.uncurry (rectDensity K)) :=
  Filter.isBoundedUnder_of ⟨0, fun p ↦ rectDensity_nonneg K p.1 p.2⟩

/-- Empirical double density is cobounded below along `Filter.atTop ×ˢ Filter.atTop`. -/
lemma isCoboundedUnder_ge_rectDensity (K : Set (ℕ × ℕ)) :
    (Filter.atTop ×ˢ Filter.atTop).IsCoboundedUnder (· ≥ ·)
      (Function.uncurry (rectDensity K)) :=
  (isBoundedUnder_le_rectDensity K).isCoboundedUnder_ge

end RectDensity

/-! ### Double natural density and upper/lower double densities -/

section DoubleDensity

/-- A subset $K \subseteq \mathbb{N} \times \mathbb{N}$ has double natural density
$d \in \mathbb{R}$ if its empirical double density $d_{m,n}(K)$ converges to $d$ in the sense of
Pringsheim along `Filter.atTop ×ˢ Filter.atTop`. -/
@[expose] def HasDoubleDensity (K : Set (ℕ × ℕ)) (d : ℝ) : Prop :=
  Filter.Tendsto (Function.uncurry (rectDensity K)) (Filter.atTop ×ˢ Filter.atTop) (𝓝 d)

/-- Definitional unfolding of `PaperLib.DoubleSequence.HasDoubleDensity`. -/
lemma hasDoubleDensity_def (K : Set (ℕ × ℕ)) (d : ℝ) :
    HasDoubleDensity K d =
      Filter.Tendsto (Function.uncurry (rectDensity K)) (Filter.atTop ×ˢ Filter.atTop) (𝓝 d) :=
  rfl

/-- Filter characterization of `PaperLib.DoubleSequence.HasDoubleDensity`. -/
@[simp, grind =]
lemma hasDoubleDensity_iff {K : Set (ℕ × ℕ)} {d : ℝ} :
    HasDoubleDensity K d ↔
      Filter.Tendsto (Function.uncurry (rectDensity K)) (Filter.atTop ×ˢ Filter.atTop) (𝓝 d) :=
  Iff.rfl

/-- Equivalence between `PaperLib.DoubleSequence.HasDoubleDensity` and Pringsheim convergence of
`PaperLib.DoubleSequence.rectDensity`. -/
lemma hasDoubleDensity_iff_pringsheimTendsto {K : Set (ℕ × ℕ)} {d : ℝ} :
    HasDoubleDensity K d ↔ PringsheimTendsto (rectDensity K) d := by
  rw [hasDoubleDensity_iff, pringsheimTendsto_iff]

/-- Upper double natural density of $K \subseteq \mathbb{N} \times \mathbb{N}$ along
`Filter.atTop ×ˢ Filter.atTop`. -/
@[expose] noncomputable def upperDoubleDensity (K : Set (ℕ × ℕ)) : ℝ :=
  Filter.limsup (Function.uncurry (rectDensity K)) (Filter.atTop ×ˢ Filter.atTop)

/-- Definitional unfolding of `PaperLib.DoubleSequence.upperDoubleDensity`. -/
lemma upperDoubleDensity_def (K : Set (ℕ × ℕ)) :
    upperDoubleDensity K =
      Filter.limsup (Function.uncurry (rectDensity K)) (Filter.atTop ×ˢ Filter.atTop) := rfl

/-- Lower double natural density of $K \subseteq \mathbb{N} \times \mathbb{N}$ along
`Filter.atTop ×ˢ Filter.atTop`. -/
@[expose] noncomputable def lowerDoubleDensity (K : Set (ℕ × ℕ)) : ℝ :=
  Filter.liminf (Function.uncurry (rectDensity K)) (Filter.atTop ×ˢ Filter.atTop)

/-- Definitional unfolding of `PaperLib.DoubleSequence.lowerDoubleDensity`. -/
lemma lowerDoubleDensity_def (K : Set (ℕ × ℕ)) :
    lowerDoubleDensity K =
      Filter.liminf (Function.uncurry (rectDensity K)) (Filter.atTop ×ˢ Filter.atTop) := rfl

/-- Uniqueness of double natural density. -/
theorem HasDoubleDensity.unique {K : Set (ℕ × ℕ)} {d₁ d₂ : ℝ} (h₁ : HasDoubleDensity K d₁)
    (h₂ : HasDoubleDensity K d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every double natural density satisfies $0 \le d$. -/
theorem HasDoubleDensity.nonneg {K : Set (ℕ × ℕ)} {d : ℝ} (h : HasDoubleDensity K d) : 0 ≤ d :=
  ge_of_tendsto' h fun p ↦ rectDensity_nonneg K p.1 p.2

/-- Every double natural density satisfies $d \le 1$. -/
theorem HasDoubleDensity.le_one {K : Set (ℕ × ℕ)} {d : ℝ} (h : HasDoubleDensity K d) : d ≤ 1 :=
  le_of_tendsto' h fun p ↦ rectDensity_le_one K p.1 p.2

/-- The empty set has double natural density $0$. -/
theorem hasDoubleDensity_empty : HasDoubleDensity ∅ 0 := by
  rw [hasDoubleDensity_iff]
  refine Filter.Tendsto.congr (fun p ↦ (rectDensity_empty p.1 p.2).symm) tendsto_const_nhds

/-- The full grid $\mathbb{N} \times \mathbb{N}$ has double natural density $1$. -/
theorem hasDoubleDensity_univ : HasDoubleDensity Set.univ 1 := by
  rw [hasDoubleDensity_iff]
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 1 |>.prod_mk (Filter.eventually_ge_atTop 1)]
    with p hp
  exact (rectDensity_univ hp.1 hp.2).symm

/-- If $K$ has double natural density $d$, then $K^c$ has double natural density $1 - d$. -/
theorem HasDoubleDensity.compl {K : Set (ℕ × ℕ)} {d : ℝ} (h : HasDoubleDensity K d) :
    HasDoubleDensity Kᶜ (1 - d) := by
  rw [hasDoubleDensity_iff]
  refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds.sub h)
  filter_upwards [Filter.eventually_ge_atTop 1 |>.prod_mk (Filter.eventually_ge_atTop 1)]
    with p hp
  exact (rectDensity_compl K hp.1 hp.2).symm

/-- Monotonicity of double natural density under set inclusion. -/
theorem HasDoubleDensity.mono_le {K₁ K₂ : Set (ℕ × ℕ)} {d₁ d₂ : ℝ} (hsub : K₁ ⊆ K₂)
    (h₁ : HasDoubleDensity K₁ d₁) (h₂ : HasDoubleDensity K₂ d₂) : d₁ ≤ d₂ :=
  le_of_tendsto_of_tendsto' h₁ h₂ fun p ↦ rectDensity_mono hsub p.1 p.2

/-- Disjoint union rule for double natural density. -/
theorem HasDoubleDensity.union_disjoint {K₁ K₂ : Set (ℕ × ℕ)} {d₁ d₂ : ℝ} (hd : Disjoint K₁ K₂)
    (h₁ : HasDoubleDensity K₁ d₁) (h₂ : HasDoubleDensity K₂ d₂) :
    HasDoubleDensity (K₁ ∪ K₂) (d₁ + d₂) := by
  rw [hasDoubleDensity_iff]
  refine Filter.Tendsto.congr (fun p ↦ (rectDensity_union_disjoint hd p.1 p.2).symm) (h₁.add h₂)

/-- Adding a set of double density $0$ preserves double natural density. -/
theorem HasDoubleDensity.union_zero {K₁ K₂ : Set (ℕ × ℕ)} {d : ℝ} (h₁ : HasDoubleDensity K₁ d)
    (h₂ : HasDoubleDensity K₂ 0) : HasDoubleDensity (K₁ ∪ K₂) d := by
  rw [hasDoubleDensity_iff]
  have hsum : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ Function.uncurry (rectDensity K₁) p + Function.uncurry (rectDensity K₂) p)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 d) := by
    simpa only [add_zero] using (hasDoubleDensity_iff.mp h₁).add (hasDoubleDensity_iff.mp h₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hasDoubleDensity_iff.mp h₁) hsum
    (fun p ↦ rectDensity_mono Set.subset_union_left p.1 p.2)
    (fun p ↦ rectDensity_union_le K₁ K₂ p.1 p.2)

/-- Every subset of a set of double density $0$ has double density $0$. -/
theorem HasDoubleDensity.zero_of_subset {K₁ K₂ : Set (ℕ × ℕ)} (hsub : K₁ ⊆ K₂)
    (h₂ : HasDoubleDensity K₂ 0) : HasDoubleDensity K₁ 0 := by
  rw [hasDoubleDensity_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun p ↦ rectDensity_nonneg K₁ p.1 p.2) (fun p ↦ rectDensity_mono hsub p.1 p.2)

/-- Removing a set of double density $0$ preserves double natural density. -/
theorem HasDoubleDensity.inter_compl_zero {K₁ K₂ : Set (ℕ × ℕ)} {d : ℝ}
    (h₁ : HasDoubleDensity K₁ d) (h₂ : HasDoubleDensity K₂ 0) :
    HasDoubleDensity (K₁ ∩ K₂ᶜ) d := by
  have hinter : HasDoubleDensity (K₁ ∩ K₂) 0 := h₂.zero_of_subset Set.inter_subset_right
  have h_sub_union : K₁ ⊆ (K₁ ∩ K₂ᶜ) ∪ (K₁ ∩ K₂) := fun p hp ↦ by
    by_cases hp₂ : p ∈ K₂
    · exact Or.inr ⟨hp, hp₂⟩
    · exact Or.inl ⟨hp, hp₂⟩
  rw [hasDoubleDensity_iff]
  have hdiff : Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        Function.uncurry (rectDensity K₁) p - Function.uncurry (rectDensity (K₁ ∩ K₂)) p)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 d) := by
    simpa only [sub_zero] using (hasDoubleDensity_iff.mp h₁).sub (hasDoubleDensity_iff.mp hinter)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hdiff (hasDoubleDensity_iff.mp h₁)
    (fun p ↦ ?_) (fun p ↦ rectDensity_mono Set.inter_subset_left p.1 p.2)
  have hle : rectDensity K₁ p.1 p.2 ≤
      rectDensity (K₁ ∩ K₂ᶜ) p.1 p.2 + rectDensity (K₁ ∩ K₂) p.1 p.2 :=
    (rectDensity_mono h_sub_union p.1 p.2).trans (rectDensity_union_le _ _ p.1 p.2)
  dsimp only [Function.uncurry]
  linarith

/-- A set of double natural density $0$ has nonempty complement. -/
theorem HasDoubleDensity.nonempty_compl_of_zero {K : Set (ℕ × ℕ)} (h : HasDoubleDensity K 0) :
    Kᶜ.Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h_empty
  subst h_empty
  have h01 := h.unique hasDoubleDensity_univ
  norm_num at h01

/-- Any two sets of double natural density $0$ leave a common point outside both. -/
theorem HasDoubleDensity.exists_not_mem_and_not_mem_of_zero {K₁ K₂ : Set (ℕ × ℕ)}
    (h₁ : HasDoubleDensity K₁ 0) (h₂ : HasDoubleDensity K₂ 0) :
    ∃ p : ℕ × ℕ, p ∉ K₁ ∧ p ∉ K₂ := by
  obtain ⟨p, hp⟩ := (h₁.union_zero h₂).nonempty_compl_of_zero
  exact ⟨p, fun h ↦ hp (Or.inl h), fun h ↦ hp (Or.inr h)⟩

/-- Every finite subset of $\mathbb{N} \times \mathbb{N}$ has double natural density $0$. -/
theorem hasDoubleDensity_zero_of_finite {K : Set (ℕ × ℕ)} (hK : K.Finite) :
    HasDoubleDensity K 0 := by
  rw [hasDoubleDensity_iff]
  have hinv_m : Filter.Tendsto (fun p : ℕ × ℕ ↦ (p.1 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Filter.tendsto_fst)
  have hinv_n : Filter.Tendsto (fun p : ℕ × ℕ ↦ (p.2 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Filter.tendsto_snd)
  have h_upper : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (hK.toFinset.card : ℝ) * (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := (hK.toFinset.card : ℝ))).mul hinv_m).mul hinv_n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.Eventually.of_forall fun p ↦ rectDensity_nonneg K p.1 p.2) ?_
  filter_upwards [Filter.Eventually.of_forall fun _ ↦ trivial] with p _
  have hcard : rectCount K p.1 p.2 ≤ hK.toFinset.card := by
    rw [rectCount_def, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx ↦ ?_) (Finset.finite_toSet hK.toFinset)
    exact hK.mem_toFinset.mpr hx.1
  dsimp only [Function.uncurry]
  rw [rectDensity_def, div_eq_mul_inv, mul_inv, mul_assoc]
  have hcast : (rectCount K p.1 p.2 : ℝ) ≤ (hK.toFinset.card : ℝ) := Nat.cast_le.mpr hcard
  have hm0 : (0 : ℝ) ≤ (p.1 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hn0 : (0 : ℝ) ≤ (p.2 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  nlinarith [mul_nonneg hm0 hn0]

/-- Any strip $\{(m, n) \in \mathbb{N}^2 \mid m < N_0 \lor n < N_0\}$ has double natural density
$0$. -/
theorem hasDoubleDensity_fst_lt_or_snd_lt_zero (N₀ : ℕ) :
    HasDoubleDensity {p : ℕ × ℕ | p.1 < N₀ ∨ p.2 < N₀} 0 := by
  rw [hasDoubleDensity_iff]
  have hinv_m : Filter.Tendsto (fun p : ℕ × ℕ ↦ (N₀ : ℝ) * (p.1 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := (N₀ : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Filter.tendsto_fst))
  have hinv_n : Filter.Tendsto (fun p : ℕ × ℕ ↦ (N₀ : ℝ) * (p.2 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := (N₀ : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Filter.tendsto_snd))
  have hsum : Filter.Tendsto (fun p : ℕ × ℕ ↦ (N₀ : ℝ) * (p.1 : ℝ)⁻¹ + (N₀ : ℝ) * (p.2 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    simpa only [add_zero] using hinv_m.add hinv_n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun p ↦ rectDensity_nonneg _ p.1 p.2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1 |>.prod_mk (Filter.eventually_ge_atTop 1)]
    with p hp
  have hm0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (by omega)
  have hsub : {q : ℕ × ℕ | q.1 < N₀ ∨ q.2 < N₀} ∩ (Set.Icc 1 p.1 ×ˢ Set.Icc 1 p.2) ⊆
      (Set.Iio N₀ ×ˢ Set.Icc 1 p.2) ∪ (Set.Icc 1 p.1 ×ˢ Set.Iio N₀) := by
    rintro ⟨i, j⟩ ⟨hi | hj, hiI, hjI⟩
    · exact Or.inl ⟨hi, hjI⟩
    · exact Or.inr ⟨hiI, hj⟩
  have hfin : ((Set.Iio N₀ ×ˢ Set.Icc 1 p.2) ∪ (Set.Icc 1 p.1 ×ˢ Set.Iio N₀)).Finite :=
    ((Set.finite_Iio N₀).prod (Set.finite_Icc 1 p.2)).union
      ((Set.finite_Icc 1 p.1).prod (Set.finite_Iio N₀))
  have hcnt : rectCount {q : ℕ × ℕ | q.1 < N₀ ∨ q.2 < N₀} p.1 p.2 ≤
      N₀ * p.2 + p.1 * N₀ := by
    rw [rectCount_def]
    refine (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_prod, Set.ncard_prod, ncard_Iio_nat, ncard_Icc_one, ncard_Icc_one]
  dsimp only [Function.uncurry]
  rw [rectDensity_def]
  have hcast : (rectCount {q : ℕ × ℕ | q.1 < N₀ ∨ q.2 < N₀} p.1 p.2 : ℝ) ≤
      (N₀ : ℝ) * p.2 + (p.1 : ℝ) * N₀ := by exact_mod_cast hcnt
  calc
    (rectCount {q : ℕ × ℕ | q.1 < N₀ ∨ q.2 < N₀} p.1 p.2 : ℝ) / ((p.1 : ℝ) * p.2)
        ≤ ((N₀ : ℝ) * p.2 + (p.1 : ℝ) * N₀) / ((p.1 : ℝ) * p.2) :=
      div_le_div_of_nonneg_right hcast (mul_pos hm0 hn0).le
    _ = (N₀ : ℝ) * (p.1 : ℝ)⁻¹ + (N₀ : ℝ) * (p.2 : ℝ)⁻¹ := by field_simp

/-- Any set of double natural density $0$ admits points outside it with both coordinates at
least $N$. -/
theorem HasDoubleDensity.exists_not_mem_ge {K : Set (ℕ × ℕ)} (h : HasDoubleDensity K 0) (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧ (m, n) ∉ K := by
  obtain ⟨⟨m, n⟩, hp⟩ :=
    (h.union_zero (hasDoubleDensity_fst_lt_or_snd_lt_zero N)).nonempty_compl_of_zero
  refine ⟨m, n, ?_, ?_, fun hK ↦ hp (Or.inl hK)⟩
  · by_contra! hlt
    exact hp (Or.inr (Or.inl hlt))
  · by_contra! hlt
    exact hp (Or.inr (Or.inr hlt))

private lemma ncard_Icc_eq_natInitialCount_sub_abs_le (B : Set ℕ) (m : ℕ) :
    |((B ∩ Set.Icc 1 m).ncard : ℝ) - (ProbabilityTheory.natInitialCount B m : ℝ)| ≤ 1 := by
  classical
  have hcount : ProbabilityTheory.natInitialCount B m = (B ∩ Set.Iio m).ncard := by
    rw [ProbabilityTheory.natInitialCount_eq_card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext k
    simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_range,
      Set.mem_ofPred_eq]
    tauto
  have hfin_Icc : (B ∩ Set.Icc 1 m).Finite := (Set.finite_Icc 1 m).subset Set.inter_subset_right
  have hfin_Iio : (B ∩ Set.Iio m).Finite := (Set.finite_Iio m).subset Set.inter_subset_right
  have hsub1 : B ∩ Set.Icc 1 m ⊆ (B ∩ Set.Iio m) ∪ {m} := by
    rintro k ⟨hkB, _, hkm⟩
    by_cases hkm_eq : k = m
    · exact Or.inr hkm_eq
    · exact Or.inl ⟨hkB, lt_of_le_of_ne hkm hkm_eq⟩
  have hsub2 : B ∩ Set.Iio m ⊆ (B ∩ Set.Icc 1 m) ∪ {0} := by
    rintro k ⟨hkB, hkm⟩
    by_cases hk0 : k = 0
    · exact Or.inr hk0
    · exact Or.inl ⟨hkB, Nat.pos_of_ne_zero hk0, le_of_lt hkm⟩
  have hle1 : (B ∩ Set.Icc 1 m).ncard ≤ ProbabilityTheory.natInitialCount B m + 1 := by
    rw [hcount]
    calc
      (B ∩ Set.Icc 1 m).ncard ≤ ((B ∩ Set.Iio m) ∪ {m}).ncard :=
        Set.ncard_le_ncard hsub1 (hfin_Iio.union (Set.finite_singleton m))
      _ ≤ (B ∩ Set.Iio m).ncard + ({m} : Set ℕ).ncard := Set.ncard_union_le _ _
      _ = (B ∩ Set.Iio m).ncard + 1 := by rw [Set.ncard_singleton]
  have hle2 : ProbabilityTheory.natInitialCount B m ≤ (B ∩ Set.Icc 1 m).ncard + 1 := by
    rw [hcount]
    calc
      (B ∩ Set.Iio m).ncard ≤ ((B ∩ Set.Icc 1 m) ∪ {0}).ncard :=
        Set.ncard_le_ncard hsub2 (hfin_Icc.union (Set.finite_singleton 0))
      _ ≤ (B ∩ Set.Icc 1 m).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
      _ = (B ∩ Set.Icc 1 m).ncard + 1 := by rw [Set.ncard_singleton]
  have hle1' : ((B ∩ Set.Icc 1 m).ncard : ℝ) ≤ (ProbabilityTheory.natInitialCount B m : ℝ) + 1 :=
    by exact_mod_cast hle1
  have hle2' : (ProbabilityTheory.natInitialCount B m : ℝ) ≤ ((B ∩ Set.Icc 1 m).ncard : ℝ) + 1 :=
    by exact_mod_cast hle2
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma tendsto_ncard_Icc_div_iff_hasAsymptoticDensity (B : Set ℕ) (d : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ ((B ∩ Set.Icc 1 m).ncard : ℝ) / (m : ℝ)) Filter.atTop (𝓝 d) ↔
      ProbabilityTheory.HasAsymptoticDensity B d := by
  have hdiff : Filter.Tendsto
      (fun m : ℕ ↦
        ((B ∩ Set.Icc 1 m).ncard : ℝ) / (m : ℝ) - ProbabilityTheory.natInitialDensity B m)
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp only [Function.comp_apply]
    rw [ProbabilityTheory.natInitialDensity_def, ← sub_div, abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_right (ncard_Icc_eq_natInitialCount_sub_abs_le B m) hm0.le
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hdiff
  · intro h
    simpa only [sub_add_cancel, zero_add] using hdiff.add h

/-- Product rule from one-dimensional asymptotic natural density to double natural density: if
$A, B \subseteq \mathbb{N}$ have asymptotic natural densities $d_1, d_2$, then $A \times B$ has
double natural density $d_1 \cdot d_2$. -/
theorem hasDoubleDensity_prod {A B : Set ℕ} {d₁ d₂ : ℝ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A d₁)
    (hB : ProbabilityTheory.HasAsymptoticDensity B d₂) :
    HasDoubleDensity (A ×ˢ B) (d₁ * d₂) := by
  rw [hasDoubleDensity_iff]
  have hA' := (tendsto_ncard_Icc_div_iff_hasAsymptoticDensity A d₁).mpr hA
  have hB' := (tendsto_ncard_Icc_div_iff_hasAsymptoticDensity B d₂).mpr hB
  refine Filter.Tendsto.congr (fun p ↦ (rectDensity_prod A B p.1 p.2).symm) ?_
  exact (hA'.comp Filter.tendsto_fst).mul (hB'.comp Filter.tendsto_snd)

/-- If $K$ has double natural density $d$, then
`PaperLib.DoubleSequence.lowerDoubleDensity K = d`. -/
theorem HasDoubleDensity.lowerDoubleDensity_eq {K : Set (ℕ × ℕ)} {d : ℝ}
    (h : HasDoubleDensity K d) : lowerDoubleDensity K = d :=
  Filter.Tendsto.liminf_eq h

/-- If $K$ has double natural density $d$, then
`PaperLib.DoubleSequence.upperDoubleDensity K = d`. -/
theorem HasDoubleDensity.upperDoubleDensity_eq {K : Set (ℕ × ℕ)} {d : ℝ}
    (h : HasDoubleDensity K d) : upperDoubleDensity K = d :=
  Filter.Tendsto.limsup_eq h

/-- For every subset $K \subseteq \mathbb{N} \times \mathbb{N}$,
`lowerDoubleDensity K ≤ upperDoubleDensity K`. -/
theorem lowerDoubleDensity_le_upperDoubleDensity (K : Set (ℕ × ℕ)) :
    lowerDoubleDensity K ≤ upperDoubleDensity K :=
  Filter.liminf_le_limsup (isBoundedUnder_le_rectDensity K) (isBoundedUnder_ge_rectDensity K)

/-- For every subset $K \subseteq \mathbb{N} \times \mathbb{N}$,
$0 \le \mathrm{lowerDoubleDensity}(K)$. -/
theorem lowerDoubleDensity_nonneg (K : Set (ℕ × ℕ)) : 0 ≤ lowerDoubleDensity K :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_rectDensity K)
    (Filter.Eventually.of_forall fun p ↦ rectDensity_nonneg K p.1 p.2)

/-- For every subset $K \subseteq \mathbb{N} \times \mathbb{N}$,
$\mathrm{lowerDoubleDensity}(K) \le 1$. -/
theorem lowerDoubleDensity_le_one (K : Set (ℕ × ℕ)) : lowerDoubleDensity K ≤ 1 :=
  (lowerDoubleDensity_le_upperDoubleDensity K).trans
    (Filter.limsup_le_of_le (isCoboundedUnder_le_rectDensity K)
      (Filter.Eventually.of_forall fun p ↦ rectDensity_le_one K p.1 p.2))

/-- For every subset $K \subseteq \mathbb{N} \times \mathbb{N}$,
$0 \le \mathrm{upperDoubleDensity}(K)$. -/
theorem upperDoubleDensity_nonneg (K : Set (ℕ × ℕ)) : 0 ≤ upperDoubleDensity K :=
  (lowerDoubleDensity_nonneg K).trans (lowerDoubleDensity_le_upperDoubleDensity K)

/-- For every subset $K \subseteq \mathbb{N} \times \mathbb{N}$,
$\mathrm{upperDoubleDensity}(K) \le 1$. -/
theorem upperDoubleDensity_le_one (K : Set (ℕ × ℕ)) : upperDoubleDensity K ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_rectDensity K)
    (Filter.Eventually.of_forall fun p ↦ rectDensity_le_one K p.1 p.2)

/-- The upper double density of $\emptyset$ is $0$. -/
@[simp, grind =]
lemma upperDoubleDensity_empty : upperDoubleDensity ∅ = 0 :=
  hasDoubleDensity_empty.upperDoubleDensity_eq

/-- The upper double density of `Set.univ` is $1$. -/
@[simp, grind =]
lemma upperDoubleDensity_univ : upperDoubleDensity Set.univ = 1 :=
  hasDoubleDensity_univ.upperDoubleDensity_eq

/-- Monotonicity of `PaperLib.DoubleSequence.upperDoubleDensity` under set inclusion. -/
theorem upperDoubleDensity_mono {K₁ K₂ : Set (ℕ × ℕ)} (h : K₁ ⊆ K₂) :
    upperDoubleDensity K₁ ≤ upperDoubleDensity K₂ :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun p ↦ rectDensity_mono h p.1 p.2)
    (isCoboundedUnder_le_rectDensity K₁) (isBoundedUnder_le_rectDensity K₂)

/-- Binary subadditivity of `PaperLib.DoubleSequence.upperDoubleDensity`. -/
theorem upperDoubleDensity_union_le (K₁ K₂ : Set (ℕ × ℕ)) :
    upperDoubleDensity (K₁ ∪ K₂) ≤ upperDoubleDensity K₁ + upperDoubleDensity K₂ := by
  have hb₁ := isBoundedUnder_le_rectDensity K₁
  have hb₂ := isBoundedUnder_le_rectDensity K₂
  have hc₂ := isCoboundedUnder_le_rectDensity K₂
  have hg₁ := isBoundedUnder_ge_rectDensity K₁
  have hb_sum : (Filter.atTop ×ˢ Filter.atTop).IsBoundedUnder (· ≤ ·)
      (Function.uncurry (rectDensity K₁) + Function.uncurry (rectDensity K₂)) :=
    Filter.isBoundedUnder_le_add hb₁ hb₂
  have h1 : upperDoubleDensity (K₁ ∪ K₂) ≤
      Filter.limsup (Function.uncurry (rectDensity K₁) + Function.uncurry (rectDensity K₂))
        (Filter.atTop ×ˢ Filter.atTop) :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall fun p ↦ rectDensity_union_le K₁ K₂ p.1 p.2)
      (isCoboundedUnder_le_rectDensity (K₁ ∪ K₂)) hb_sum
  have h2 : Filter.limsup (Function.uncurry (rectDensity K₁) + Function.uncurry (rectDensity K₂))
      (Filter.atTop ×ˢ Filter.atTop) ≤ upperDoubleDensity K₁ + upperDoubleDensity K₂ :=
    limsup_add_le hg₁ hb₁ hc₂ hb₂
  exact h1.trans h2

/-- Finite-union subadditivity of `PaperLib.DoubleSequence.upperDoubleDensity`. -/
theorem upperDoubleDensity_biUnion_le {ι : Type*} (s : Finset ι) (K : ι → Set (ℕ × ℕ)) :
    upperDoubleDensity (⋃ i ∈ s, K i) ≤ ∑ i ∈ s, upperDoubleDensity (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hcons : (⋃ i ∈ insert a s, K i) = K a ∪ ⋃ i ∈ s, K i := by ext; simp
    rw [hcons, Finset.sum_insert has]
    exact (upperDoubleDensity_union_le (K a) _).trans (add_le_add le_rfl ih)

/-- A subset $K \subseteq \mathbb{N} \times \mathbb{N}$ fails to have double natural density $0$
if and only if its upper double density is strictly positive. -/
theorem not_hasDoubleDensity_zero_iff_pos_upperDoubleDensity {K : Set (ℕ × ℕ)} :
    ¬ HasDoubleDensity K 0 ↔ 0 < upperDoubleDensity K := by
  constructor
  · intro h_not
    by_contra h_le
    push Not at h_le
    have hup0 : upperDoubleDensity K = 0 := le_antisymm h_le (upperDoubleDensity_nonneg K)
    have hlo0 : lowerDoubleDensity K = 0 :=
      le_antisymm ((lowerDoubleDensity_le_upperDoubleDensity K).trans_eq hup0)
        (lowerDoubleDensity_nonneg K)
    have htend : Filter.Tendsto (Function.uncurry (rectDensity K))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
      tendsto_of_liminf_eq_limsup hlo0 hup0
        (isBoundedUnder_le_rectDensity K) (isBoundedUnder_ge_rectDensity K)
    exact h_not htend
  · intro hpos hzero
    have heq := hzero.upperDoubleDensity_eq
    linarith

/-- If $K_2$ has strictly positive upper double density and $K_1$ has double density $0$, then
$K_2 \setminus K_1$ still has strictly positive upper double density. -/
theorem pos_upperDoubleDensity_sdiff_of_zero {K₁ K₂ : Set (ℕ × ℕ)}
    (h₂ : 0 < upperDoubleDensity K₂) (h₁ : HasDoubleDensity K₁ 0) :
    0 < upperDoubleDensity (K₂ \ K₁) := by
  have hsub : K₂ ⊆ (K₂ \ K₁) ∪ K₁ := fun p hp ↦ by
    by_cases hp₁ : p ∈ K₁
    · exact Or.inr hp₁
    · exact Or.inl ⟨hp, hp₁⟩
  have hle : upperDoubleDensity K₂ ≤
      upperDoubleDensity (K₂ \ K₁) + upperDoubleDensity K₁ :=
    (upperDoubleDensity_mono hsub).trans (upperDoubleDensity_union_le (K₂ \ K₁) K₁)
  rw [h₁.upperDoubleDensity_eq, add_zero] at hle
  exact lt_of_lt_of_le h₂ hle

/-- If $K_2$ has strictly positive upper double density and $K_1$ has double density $0$, then
$K_2 \setminus K_1$ is nonempty. -/
theorem exists_mem_not_mem_of_pos_upperDoubleDensity_of_zero {K₁ K₂ : Set (ℕ × ℕ)}
    (h₂ : 0 < upperDoubleDensity K₂) (h₁ : HasDoubleDensity K₁ 0) :
    ∃ p ∈ K₂, p ∉ K₁ := by
  have hpos := pos_upperDoubleDensity_sdiff_of_zero h₂ h₁
  by_contra h_empty
  have hsdiff : K₂ \ K₁ = ∅ := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    intro ⟨hp₂, hp₁⟩
    exact h_empty ⟨p, hp₂, hp₁⟩
  rw [hsdiff, upperDoubleDensity_empty] at hpos
  exact lt_irrefl 0 hpos

end DoubleDensity

/-! ### Dense double subsequences -/

section DenseDoubleSubseq

/-- A pair of strictly increasing index maps $j, k : \mathbb{N} \to \mathbb{N}$ forms a *dense
double subsequence* if the product range $\mathrm{range}(j) \times \mathrm{range}(k)$ has double
natural density $1$. -/
@[expose] def IsDenseDoubleSubseq (j k : ℕ → ℕ) : Prop :=
  StrictMono j ∧ StrictMono k ∧ HasDoubleDensity (Set.range j ×ˢ Set.range k) 1

/-- Definitional unfolding of `PaperLib.DoubleSequence.IsDenseDoubleSubseq`. -/
lemma isDenseDoubleSubseq_def (j k : ℕ → ℕ) :
    IsDenseDoubleSubseq j k =
      (StrictMono j ∧ StrictMono k ∧ HasDoubleDensity (Set.range j ×ˢ Set.range k) 1) := rfl

/-- Characterization of `PaperLib.DoubleSequence.IsDenseDoubleSubseq`. -/
@[grind =]
lemma isDenseDoubleSubseq_iff {j k : ℕ → ℕ} :
    IsDenseDoubleSubseq j k ↔
      StrictMono j ∧ StrictMono k ∧ HasDoubleDensity (Set.range j ×ˢ Set.range k) 1 := Iff.rfl

/-- The first index map of a dense double subsequence is strictly monotone. -/
lemma IsDenseDoubleSubseq.strictMono_fst {j k : ℕ → ℕ} (h : IsDenseDoubleSubseq j k) :
    StrictMono j := h.1

/-- The second index map of a dense double subsequence is strictly monotone. -/
lemma IsDenseDoubleSubseq.strictMono_snd {j k : ℕ → ℕ} (h : IsDenseDoubleSubseq j k) :
    StrictMono k := h.2.1

/-- The product range of a dense double subsequence has double natural density $1$. -/
lemma IsDenseDoubleSubseq.hasDoubleDensity {j k : ℕ → ℕ} (h : IsDenseDoubleSubseq j k) :
    HasDoubleDensity (Set.range j ×ˢ Set.range k) 1 := h.2.2

private lemma strictMono_ncard_range_inter_Icc_bounds {j : ℕ → ℕ} (hj : StrictMono j)
    {m : ℕ} (hm : 1 ≤ m) :
    m ≤ (Set.range j ∩ Set.Icc 1 (j m)).ncard ∧
      (Set.range j ∩ Set.Icc 1 (j m)).ncard ≤ m + 1 := by
  have hfin : (Set.range j ∩ Set.Icc 1 (j m)).Finite :=
    (Set.finite_Icc 1 (j m)).subset Set.inter_subset_right
  have hsub1 : j '' Set.Icc 1 m ⊆ Set.range j ∩ Set.Icc 1 (j m) := by
    rintro _ ⟨r, ⟨hr1, hrm⟩, rfl⟩
    refine ⟨⟨r, rfl⟩, ?_, hj.monotone hrm⟩
    exact hr1.trans (hj.id_le r)
  have hsub2 : Set.range j ∩ Set.Icc 1 (j m) ⊆ j '' Set.Icc 0 m := by
    rintro _ ⟨⟨r, rfl⟩, _, hrjm⟩
    exact ⟨r, ⟨Nat.zero_le r, hj.le_iff_le.mp hrjm⟩, rfl⟩
  constructor
  · have hc1 : (j '' Set.Icc 1 m).ncard = m := by
      rw [Set.ncard_image_of_injective _ hj.injective, ncard_Icc_one]
    calc
      m = (j '' Set.Icc 1 m).ncard := hc1.symm
      _ ≤ (Set.range j ∩ Set.Icc 1 (j m)).ncard := Set.ncard_le_ncard hsub1 hfin
  · have hc2 : (j '' Set.Icc 0 m).ncard = m + 1 := by
      rw [Set.ncard_image_of_injective _ hj.injective, ← Finset.coe_Icc, Set.ncard_coe_finset,
        Nat.card_Icc]
      omega
    exact (Set.ncard_le_ncard hsub2 ((Set.finite_Icc 0 m).image j)).trans_eq hc2

/-- For any dense double subsequence $(j, k)$, the area ratio $(j(m) k(n)) / (mn)$ converges to $1$
along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem IsDenseDoubleSubseq.tendsto_mul_div_one {j k : ℕ → ℕ} (h : IsDenseDoubleSubseq j k) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ((j p.1 : ℝ) * (k p.2 : ℝ)) / ((p.1 : ℝ) * (p.2 : ℝ)))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) := by
  have hj := h.strictMono_fst
  have hk := h.strictMono_snd
  have h_dens : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ rectDensity (Set.range j ×ˢ Set.range k) (j p.1) (k p.2))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) :=
    ((hasDoubleDensity_iff.mp h.hasDoubleDensity).comp
      (hj.tendsto_atTop.prodMap hk.tendsto_atTop)).congr (fun _ ↦ rfl)
  have h_inv_m : Filter.Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) + (p.1 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) := by
    simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Filter.tendsto_fst))
  have h_inv_n : Filter.Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) + (p.2 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) := by
    simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Filter.tendsto_snd))
  have h_lower : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ rectDensity (Set.range j ×ˢ Set.range k) (j p.1) (k p.2) /
        (((1 : ℝ) + (p.1 : ℝ)⁻¹) * ((1 : ℝ) + (p.2 : ℝ)⁻¹)))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) := by
    have hdiv : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ rectDensity (Set.range j ×ˢ Set.range k) (j p.1) (k p.2) /
          (((1 : ℝ) + (p.1 : ℝ)⁻¹) * ((1 : ℝ) + (p.2 : ℝ)⁻¹)))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / (1 * 1))) :=
      h_dens.div (h_inv_m.mul h_inv_n) (by norm_num)
    simpa only [mul_one, div_one] using hdiv
  let q : ℕ × ℕ → ℝ := fun p ↦ ((p.1 : ℝ) * (p.2 : ℝ)) / ((j p.1 : ℝ) * (k p.2 : ℝ))
  have h_q : Filter.Tendsto q (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1 |>.prod_mk (Filter.eventually_ge_atTop 1)]
        with p hp
      have hm0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1
      have hn0 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp.2
      have hjm0 : (0 : ℝ) < j p.1 := Nat.cast_pos.mpr (hp.1.trans (hj.id_le p.1))
      have hkn0 : (0 : ℝ) < k p.2 := Nat.cast_pos.mpr (hp.2.trans (hk.id_le p.2))
      have hbd1 := (strictMono_ncard_range_inter_Icc_bounds hj hp.1).2
      have hbd2 := (strictMono_ncard_range_inter_Icc_bounds hk hp.2).2
      have hdens_le : rectDensity (Set.range j ×ˢ Set.range k) (j p.1) (k p.2) ≤
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / ((j p.1 : ℝ) * (k p.2 : ℝ)) := by
        rw [rectDensity_def, rectCount_prod, Nat.cast_mul]
        refine div_le_div_of_nonneg_right ?_ (mul_pos hjm0 hkn0).le
        exact mul_le_mul (by exact_mod_cast hbd1) (by exact_mod_cast hbd2)
          (Nat.cast_nonneg _) (by positivity)
      have h_eq : (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / ((j p.1 : ℝ) * (k p.2 : ℝ)) =
          q p * (((1 : ℝ) + (p.1 : ℝ)⁻¹) * ((1 : ℝ) + (p.2 : ℝ)⁻¹)) := by
        dsimp only [q]
        field_simp
      rw [div_le_iff₀ (by positivity)]
      exact hdens_le.trans_eq h_eq
    · filter_upwards [Filter.eventually_ge_atTop 1 |>.prod_mk (Filter.eventually_ge_atTop 1)]
        with p hp
      have hjm0 : (0 : ℝ) < j p.1 := Nat.cast_pos.mpr (hp.1.trans (hj.id_le p.1))
      have hkn0 : (0 : ℝ) < k p.2 := Nat.cast_pos.mpr (hp.2.trans (hk.id_le p.2))
      dsimp only [q]
      rw [div_le_one (mul_pos hjm0 hkn0)]
      exact mul_le_mul (Nat.cast_le.mpr (hj.id_le p.1)) (Nat.cast_le.mpr (hk.id_le p.2))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_inv_q : Filter.Tendsto (fun p : ℕ × ℕ ↦ (q p)⁻¹) (Filter.atTop ×ˢ Filter.atTop) (𝓝 1) := by
    simpa only [inv_one] using h_q.inv₀ one_ne_zero
  refine h_inv_q.congr' ?_
  filter_upwards with p
  dsimp only [q]
  rw [inv_div]

/-- A dense double subsequence preserves sets of double natural density $0$ under preimage. -/
theorem IsDenseDoubleSubseq.hasDoubleDensity_zero_preimage {E : Set (ℕ × ℕ)} {j k : ℕ → ℕ}
    (hE : HasDoubleDensity E 0) (hjk : IsDenseDoubleSubseq j k) :
    HasDoubleDensity {p : ℕ × ℕ | (j p.1, k p.2) ∈ E} 0 := by
  have hj := hjk.strictMono_fst
  have hk := hjk.strictMono_snd
  have hE_sub : Filter.Tendsto (fun p : ℕ × ℕ ↦ rectDensity E (j p.1) (k p.2))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
    ((hasDoubleDensity_iff.mp hE).comp
      (hj.tendsto_atTop.prodMap hk.tendsto_atTop)).congr (fun _ ↦ rfl)
  have h_upper : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ rectDensity E (j p.1) (k p.2) *
        (((j p.1 : ℝ) * (k p.2 : ℝ)) / ((p.1 : ℝ) * (p.2 : ℝ))))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    simpa only [zero_mul] using hE_sub.mul hjk.tendsto_mul_div_one
  rw [hasDoubleDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.Eventually.of_forall fun p ↦ rectDensity_nonneg _ p.1 p.2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1 |>.prod_mk (Filter.eventually_ge_atTop 1)]
    with p hp
  have hm0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1
  have hn0 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp.2
  have hjm0 : (0 : ℝ) < j p.1 := Nat.cast_pos.mpr (hp.1.trans (hj.id_le p.1))
  have hkn0 : (0 : ℝ) < k p.2 := Nat.cast_pos.mpr (hp.2.trans (hk.id_le p.2))
  have hinj : Function.Injective (fun q : ℕ × ℕ ↦ (j q.1, k q.2)) :=
    fun _ _ hq ↦ Prod.ext (hj.injective (congrArg Prod.fst hq))
      (hk.injective (congrArg Prod.snd hq))
  have hsub : (fun q : ℕ × ℕ ↦ (j q.1, k q.2)) ''
      ({q : ℕ × ℕ | (j q.1, k q.2) ∈ E} ∩ (Set.Icc 1 p.1 ×ˢ Set.Icc 1 p.2)) ⊆
      E ∩ (Set.Icc 1 (j p.1) ×ˢ Set.Icc 1 (k p.2)) := by
    rintro _ ⟨⟨a, b⟩, ⟨habE, ⟨ha1, ham⟩, ⟨hb1, hbn⟩⟩, rfl⟩
    exact ⟨habE, ⟨ha1.trans (hj.id_le a), hj.monotone ham⟩,
      ⟨hb1.trans (hk.id_le b), hk.monotone hbn⟩⟩
  have hcnt_le : rectCount {q : ℕ × ℕ | (j q.1, k q.2) ∈ E} p.1 p.2 ≤
      rectCount E (j p.1) (k p.2) := by
    rw [rectCount_def, rectCount_def, ← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard hsub ((finite_rect (j p.1) (k p.2)).subset Set.inter_subset_right)
  dsimp only [Function.uncurry]
  rw [rectDensity_def, rectDensity_def]
  have hprod_eq : ((rectCount E (j p.1) (k p.2) : ℝ) / ((j p.1 : ℝ) * (k p.2 : ℝ))) *
      (((j p.1 : ℝ) * (k p.2 : ℝ)) / ((p.1 : ℝ) * (p.2 : ℝ))) =
      (rectCount E (j p.1) (k p.2) : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    field_simp
  rw [hprod_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt_le) (mul_pos hm0 hn0).le

/-- Non-vacuity witness for `PaperLib.DoubleSequence.IsDenseDoubleSubseq`: the identity pair
`(id, id)` is a dense double subsequence. -/
theorem isDenseDoubleSubseq_id : IsDenseDoubleSubseq id id := by
  refine ⟨strictMono_id, strictMono_id, ?_⟩
  simpa only [Set.range_id, Set.univ_prod_univ] using hasDoubleDensity_univ

/-- Non-tautology witness for `PaperLib.DoubleSequence.IsDenseDoubleSubseq`: doubling both
coordinates fails to have double natural density $1$. -/
theorem not_isDenseDoubleSubseq_double :
    ¬ IsDenseDoubleSubseq (fun n ↦ 2 * n) (fun n ↦ 2 * n) := by
  intro h
  have h_even_range : Set.range (fun n : ℕ ↦ 2 * n) = {n : ℕ | Even n} := by
    ext n
    simp only [Set.mem_range, Set.mem_ofPred_eq, even_iff_exists_two_mul, eq_comm]
  have h_quarter : HasDoubleDensity (Set.range (fun n ↦ 2 * n) ×ˢ Set.range (fun n ↦ 2 * n))
      ((1 / 2) * (1 / 2)) := by
    rw [h_even_range]
    exact hasDoubleDensity_prod ProbabilityTheory.hasAsymptoticDensity_even
      ProbabilityTheory.hasAsymptoticDensity_even
  have h14 : (1 : ℝ) = (1 / 2) * (1 / 2) := h.hasDoubleDensity.unique h_quarter
  norm_num at h14

end DenseDoubleSubseq

/-! ### Concrete parity, square, and non-existence witnesses -/

section ConcreteWitnesses

/-- The set of pairs $(m, n) \in \mathbb{N} \times \mathbb{N}$ with even sum $m + n$ has double
natural density $1 / 2$. -/
theorem hasDoubleDensity_even_add_even :
    HasDoubleDensity {p : ℕ × ℕ | Even (p.1 + p.2)} (1 / 2) := by
  let E : Set ℕ := {n : ℕ | Even n}
  let O : Set ℕ := {n : ℕ | Odd n}
  have hE : ProbabilityTheory.HasAsymptoticDensity E (1 / 2) :=
    ProbabilityTheory.hasAsymptoticDensity_even
  have hO_eq : O = Eᶜ := by
    ext n
    simp only [O, E, Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.not_even_iff_odd]
  have hO : ProbabilityTheory.HasAsymptoticDensity O (1 / 2) := by
    simpa only [hO_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hE.compl
  have hset : {p : ℕ × ℕ | Even (p.1 + p.2)} = (E ×ˢ E) ∪ (O ×ˢ O) := by
    ext ⟨m, n⟩
    simp only [E, O, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Nat.even_add,
      ← Nat.not_even_iff_odd]
    tauto
  have hdisj : Disjoint (E ×ˢ E) (O ×ˢ O) := by
    rw [Set.disjoint_left]
    rintro ⟨m, n⟩ ⟨hmE, _⟩ ⟨hmO, _⟩
    exact (Nat.not_even_iff_odd.mpr hmO) hmE
  rw [hset, show (1 / 2 : ℝ) = (1 / 2) * (1 / 2) + (1 / 2) * (1 / 2) by norm_num]
  exact (hasDoubleDensity_prod hE hE).union_disjoint hdisj (hasDoubleDensity_prod hO hO)

/-- The set of pairs $(m, n) \in \mathbb{N} \times \mathbb{N}$ with odd sum $m + n$ has double
natural density $1 / 2$. -/
theorem hasDoubleDensity_odd_add_odd :
    HasDoubleDensity {p : ℕ × ℕ | Odd (p.1 + p.2)} (1 / 2) := by
  have hcomp : {p : ℕ × ℕ | Odd (p.1 + p.2)} = {p : ℕ × ℕ | Even (p.1 + p.2)}ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.not_even_iff_odd]
  rw [hcomp, show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
  exact hasDoubleDensity_even_add_even.compl

private lemma hasAsymptoticDensity_squares_zero :
    ProbabilityTheory.HasAsymptoticDensity {k : ℕ | ∃ i : ℕ, k = i ^ 2} 0 := by
  let S : Set ℕ := {k : ℕ | ∃ i : ℕ, k = i ^ 2}
  have h_upper : Filter.Tendsto (fun m : ℕ ↦ (Real.sqrt m + 1) / (m : ℝ)) Filter.atTop (𝓝 0) := by
    have h_inv_sqrt : Filter.Tendsto (fun m : ℕ ↦ (Real.sqrt m)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h_inv : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_sum : Filter.Tendsto (fun m : ℕ ↦ (Real.sqrt m)⁻¹ + (m : ℝ)⁻¹)
        Filter.atTop (𝓝 0) := by
      simpa only [add_zero] using h_inv_sqrt.add h_inv
    refine h_sum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
    have hrt0 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
    field_simp
    calc
      (m : ℝ) + Real.sqrt m = Real.sqrt m * Real.sqrt m + Real.sqrt m := by rw [hsq]
      _ = Real.sqrt m * (Real.sqrt m + 1) := by ring
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.Eventually.of_forall (ProbabilityTheory.natInitialDensity_nonneg S)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcount : ProbabilityTheory.natInitialCount S m ≤ Nat.sqrt m + 1 := by
    classical
    rw [ProbabilityTheory.natInitialCount_eq_card_filter, ← Set.ncard_coe_finset]
    have hsub : ((Finset.range m).filter (· ∈ S) : Set ℕ) ⊆
        (fun i : ℕ ↦ i ^ 2) '' Set.Iic (Nat.sqrt m) := by
      rintro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      rw [Set.mem_Iic, Nat.le_sqrt, ← sq]
      exact hk.1.le
    have hc : ((fun i : ℕ ↦ i ^ 2) '' Set.Iic (Nat.sqrt m)).ncard ≤ Nat.sqrt m + 1 := by
      refine (Set.ncard_image_le (Set.finite_Iic (Nat.sqrt m))).trans ?_
      rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact (Set.ncard_le_ncard hsub ((Set.finite_Iic (Nat.sqrt m)).image _)).trans hc
  have hsqrt_le : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hm0.le, sq, ← Nat.cast_mul]
    exact_mod_cast Nat.sqrt_le m
  rw [ProbabilityTheory.natInitialDensity_def]
  refine div_le_div_of_nonneg_right ?_ hm0.le
  have hcast : (ProbabilityTheory.natInitialCount S m : ℝ) ≤ (Nat.sqrt m : ℝ) + 1 := by
    exact_mod_cast hcount
  linarith

/-- The set of pairs $(m, n) \in \mathbb{N} \times \mathbb{N}$ where at least one coordinate is a
perfect square has double natural density $0$. -/
theorem hasDoubleDensity_square_or_square_zero :
    HasDoubleDensity {p : ℕ × ℕ | (∃ i : ℕ, p.1 = i ^ 2) ∨ (∃ i : ℕ, p.2 = i ^ 2)} 0 := by
  let S : Set ℕ := {k : ℕ | ∃ i : ℕ, k = i ^ 2}
  have h1 : HasDoubleDensity (S ×ˢ Set.univ) 0 := by
    simpa only [zero_mul] using
      hasDoubleDensity_prod hasAsymptoticDensity_squares_zero
        ProbabilityTheory.hasAsymptoticDensity_univ
  have h2 : HasDoubleDensity (Set.univ ×ˢ S) 0 := by
    simpa only [one_mul] using
      hasDoubleDensity_prod ProbabilityTheory.hasAsymptoticDensity_univ
        hasAsymptoticDensity_squares_zero
  have hset : {p : ℕ × ℕ | (∃ i : ℕ, p.1 = i ^ 2) ∨ (∃ i : ℕ, p.2 = i ^ 2)} =
      (S ×ˢ Set.univ) ∪ (Set.univ ×ˢ S) := by
    ext ⟨m, n⟩
    simp [S]
  rw [hset]
  exact h1.union_zero h2

/-- The set of pairs $(m, n) \in \mathbb{N} \times \mathbb{N}$ where both coordinates are perfect
squares has double natural density $0$. -/
theorem hasDoubleDensity_square_and_square_zero :
    HasDoubleDensity {p : ℕ × ℕ | (∃ i : ℕ, p.1 = i ^ 2) ∧ (∃ i : ℕ, p.2 = i ^ 2)} 0 :=
  hasDoubleDensity_square_or_square_zero.zero_of_subset fun _ ⟨h1, _⟩ ↦ Or.inl h1

/-- There exists a subset $K \subseteq \mathbb{N} \times \mathbb{N}$ admitting no double natural
density. -/
theorem exists_not_exists_hasDoubleDensity :
    ∃ K : Set (ℕ × ℕ), ¬ ∃ d : ℝ, HasDoubleDensity K d := by
  obtain ⟨B, hB_not, _⟩ := ProbabilityTheory.exists_not_exists_hasAsymptoticDensity
  refine ⟨B ×ˢ Set.univ, ?_⟩
  rintro ⟨d, hd⟩
  have h_diag : Filter.Tendsto (fun m : ℕ ↦ rectDensity (B ×ˢ Set.univ) m m)
      Filter.atTop (𝓝 d) :=
    ((hasDoubleDensity_iff.mp hd).comp
      (Filter.tendsto_id.prodMk Filter.tendsto_id)).congr (fun _ ↦ rfl)
  have h_Icc : Filter.Tendsto (fun m : ℕ ↦ ((B ∩ Set.Icc 1 m).ncard : ℝ) / (m : ℝ))
      Filter.atTop (𝓝 d) := by
    refine h_diag.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [rectDensity_prod, Set.univ_inter, ncard_Icc_one, div_self hm0, mul_one]
  exact hB_not ⟨d, (tendsto_ncard_Icc_div_iff_hasAsymptoticDensity B d).mp h_Icc⟩

end ConcreteWitnesses

end PaperLib.DoubleSequence
