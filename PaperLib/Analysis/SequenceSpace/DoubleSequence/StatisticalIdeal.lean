/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SequenceSpace.DoubleSequence.Density
public import PaperLib.Order.IdealConvergence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strongly Admissible Ideals, the Double Statistical Ideal, and Double Statistical Convergence

This module develops strongly admissible ideals on $\mathbb{N} \times \mathbb{N}$
(`PaperLib.DoubleSequence.IsStronglyAdmissible`), the double statistical ideal
`PaperLib.DoubleSequence.statisticalIdeal` of subsets $A \subseteq \mathbb{N} \times \mathbb{N}$
having double natural density $0$, and double statistical convergence
`PaperLib.DoubleSequence.IsStatisticallyConvergentTo` in pseudometric and metric spaces, together
with sharpness and separation witnesses.

## Main definitions

* `PaperLib.DoubleSequence.IsStronglyAdmissible`: strongly admissible order ideals on
  $\mathbb{N} \times \mathbb{N}$.
* `PaperLib.DoubleSequence.statisticalIdeal`: the double statistical ideal $\mathcal{I}_2$ of
  subsets of $\mathbb{N} \times \mathbb{N}$ of double natural density $0$.
* `PaperLib.DoubleSequence.IsStatisticallyConvergentTo`: double statistical convergence in
  pseudometric spaces.

## Main results

* `PaperLib.DoubleSequence.isStronglyAdmissible_def`,
  `PaperLib.DoubleSequence.isStronglyAdmissible_iff`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.isProper`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.row_mem`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.col_mem`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.singleton_mem`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.finite_mem`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.isNontrivial`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.fst_lt_or_snd_lt_mem`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.cofinal_le`,
  `PaperLib.DoubleSequence.IsStronglyAdmissible.tendsto_toFilter_of_pringsheimTendsto`,
  `PaperLib.DoubleSequence.isStronglyAdmissible_cofinal`,
  `PaperLib.DoubleSequence.isProper_cofinite_toIdeal_prod`,
  `PaperLib.DoubleSequence.finite_mem_cofinite_toIdeal_prod`,
  `PaperLib.DoubleSequence.not_isStronglyAdmissible_cofinite_toIdeal_prod`: strongly admissible
  ideals on $\mathbb{N} \times \mathbb{N}$, cofinality inclusion, Pringsheim-to-ideal convergence
  bridge, and cofinite sharpness witness.
* `PaperLib.DoubleSequence.isIdeal_setOf_hasDoubleDensity_zero`,
  `PaperLib.DoubleSequence.statisticalIdeal_def`,
  `PaperLib.DoubleSequence.mem_statisticalIdeal_iff`,
  `PaperLib.DoubleSequence.instIsProperStatisticalIdeal`,
  `PaperLib.DoubleSequence.isStronglyAdmissible_statisticalIdeal`,
  `PaperLib.DoubleSequence.isNontrivial_statisticalIdeal`,
  `PaperLib.DoubleSequence.cofinal_le_statisticalIdeal`,
  `PaperLib.DoubleSequence.hasDoubleDensity_diag_zero`,
  `PaperLib.DoubleSequence.diag_mem_statisticalIdeal`,
  `PaperLib.DoubleSequence.cofinal_lt_statisticalIdeal`: strong admissibility of $\mathcal{I}_2$
  and strict coarseness over the cofinality ideal on $\mathbb{N} \times \mathbb{N}$.
* `PaperLib.DoubleSequence.isStatisticallyConvergentTo_def`,
  `PaperLib.DoubleSequence.isStatisticallyConvergentTo_iff_mem_statisticalIdeal`,
  `PaperLib.DoubleSequence.isStatisticallyConvergentTo_iff_compl_one`,
  `PaperLib.DoubleSequence.isStatisticallyConvergentTo_iff_tendsto_statisticalIdeal`,
  `PaperLib.DoubleSequence.IsStatisticallyConvergentTo.unique`,
  `PaperLib.DoubleSequence.PringsheimTendsto.isStatisticallyConvergentTo`,
  `PaperLib.DoubleSequence.isStatisticallyConvergentTo_const`,
  `PaperLib.DoubleSequence.exists_isStatisticallyConvergentTo_not_pringsheimTendsto`: double
  statistical convergence, ideal-filter equivalence, metric uniqueness, Pringsheim implication, and
  concrete unbounded-diagonal separation witness.

## References

* P. Das, P. Kostyrko, W. Wilczyński, and P. Malik, *$I$ and $I^*$-convergence of double
  sequences*, Math. Slovaca **58** (2008), no. 5, 605–620, `doi:10.2478/s12175-008-0096-x`.
* P. Kostyrko, T. Šalát, and W. Wilczyński, *$I$-Convergence*, Real Anal. Exchange **26** (2000),
  no. 2, 669, `doi:10.2307/44154069`.
* Mursaleen and O. H. H. Edely, *Statistical convergence of double sequences*, J. Math. Anal.
  Appl. **288** (2003), no. 1, 223–231, `doi:10.1016/j.jmaa.2003.08.004`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press
  (2000), `doi:10.1093/oso/9780198501657.001.0001`.
* Rahul Mondal, Nesar Hossain, *Rough ideal convergence of double sequences in intuitionistic
  fuzzy normed spaces*, arXiv:2303.13970 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### Strongly admissible ideals on $\mathbb{N} \times \mathbb{N}$ -/

namespace PaperLib.DoubleSequence

section StronglyAdmissible

/-- An ideal `I : Order.Ideal (Set (ℕ × ℕ))` is *strongly admissible* if it is proper and
contains every horizontal row `{i} ×ˢ Set.univ` and every vertical column `Set.univ ×ˢ {j}`. -/
@[expose] def IsStronglyAdmissible (I : Order.Ideal (Set (ℕ × ℕ))) : Prop :=
  I.IsProper ∧ (∀ i : ℕ, {i} ×ˢ Set.univ ∈ I) ∧ (∀ j : ℕ, Set.univ ×ˢ {j} ∈ I)

/-- Definitional unfolding of `PaperLib.DoubleSequence.IsStronglyAdmissible`. -/
theorem isStronglyAdmissible_def (I : Order.Ideal (Set (ℕ × ℕ))) :
    IsStronglyAdmissible I =
      (I.IsProper ∧ (∀ i : ℕ, {i} ×ˢ Set.univ ∈ I) ∧ (∀ j : ℕ, Set.univ ×ˢ {j} ∈ I)) :=
  rfl

/-- Characterization of `PaperLib.DoubleSequence.IsStronglyAdmissible`. -/
@[grind =]
theorem isStronglyAdmissible_iff {I : Order.Ideal (Set (ℕ × ℕ))} :
    IsStronglyAdmissible I ↔
      I.IsProper ∧ (∀ i : ℕ, {i} ×ˢ Set.univ ∈ I) ∧ (∀ j : ℕ, Set.univ ×ˢ {j} ∈ I) :=
  Iff.rfl

/-- Every strongly admissible ideal on `ℕ × ℕ` is proper. -/
theorem IsStronglyAdmissible.isProper {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) : I.IsProper :=
  hI.1

/-- Every horizontal row `{i} ×ˢ Set.univ` belongs to a strongly admissible ideal. -/
theorem IsStronglyAdmissible.row_mem {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) (i : ℕ) : {i} ×ˢ Set.univ ∈ I :=
  hI.2.1 i

/-- Every vertical column `Set.univ ×ˢ {j}` belongs to a strongly admissible ideal. -/
theorem IsStronglyAdmissible.col_mem {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) (j : ℕ) : Set.univ ×ˢ {j} ∈ I :=
  hI.2.2 j

/-- Every singleton `{p}` belongs to a strongly admissible ideal on `ℕ × ℕ`. -/
theorem IsStronglyAdmissible.singleton_mem {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) (p : ℕ × ℕ) : {p} ∈ I := by
  have hsub : ({p} : Set (ℕ × ℕ)) ⊆ {p.1} ×ˢ Set.univ := by
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨rfl, trivial⟩
  exact I.lower hsub (hI.row_mem p.1)

/-- Every finite subset of `ℕ × ℕ` belongs to a strongly admissible ideal on `ℕ × ℕ`. -/
theorem IsStronglyAdmissible.finite_mem {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) {A : Set (ℕ × ℕ)} (hA : A.Finite) : A ∈ I := by
  refine Set.Finite.induction_on A hA (motive := fun s _ ↦ s ∈ I) ?_ ?_
  · rw [← Set.bot_eq_empty]
    exact I.bot_mem
  · intro a s _ _ ih
    rw [Set.insert_eq]
    exact I.sup_mem (hI.singleton_mem a) ih

/-- Every strongly admissible ideal on `ℕ × ℕ` is nontrivial (`Order.Ideal.IsNontrivial`). -/
theorem IsStronglyAdmissible.isNontrivial {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) : I.IsNontrivial :=
  Order.Ideal.isNontrivial_iff.mpr
    ⟨⟨{(0, 0)}, hI.singleton_mem (0, 0), Set.singleton_nonempty _⟩, hI.isProper.top_notMem⟩

private lemma fst_lt_mem_of_row_mem {I : Order.Ideal (Set (ℕ × ℕ))}
    (hrow : ∀ i : ℕ, {i} ×ˢ Set.univ ∈ I) (m₀ : ℕ) :
    {p : ℕ × ℕ | p.1 < m₀} ∈ I := by
  induction m₀ with
  | zero =>
    have hempty : {p : ℕ × ℕ | p.1 < 0} = ∅ := Set.ext fun _ ↦ by simp
    rw [hempty, ← Set.bot_eq_empty]
    exact I.bot_mem
  | succ k ih =>
    have hunion : {p : ℕ × ℕ | p.1 < k + 1} =
        {p : ℕ × ℕ | p.1 < k} ∪ ({k} ×ˢ Set.univ) := by
      ext ⟨i, j⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true]
      omega
    rw [hunion]
    exact I.sup_mem ih (hrow k)

private lemma snd_lt_mem_of_col_mem {I : Order.Ideal (Set (ℕ × ℕ))}
    (hcol : ∀ j : ℕ, Set.univ ×ˢ {j} ∈ I) (n₀ : ℕ) :
    {p : ℕ × ℕ | p.2 < n₀} ∈ I := by
  induction n₀ with
  | zero =>
    have hempty : {p : ℕ × ℕ | p.2 < 0} = ∅ := Set.ext fun _ ↦ by simp
    rw [hempty, ← Set.bot_eq_empty]
    exact I.bot_mem
  | succ k ih =>
    have hunion : {p : ℕ × ℕ | p.2 < k + 1} =
        {p : ℕ × ℕ | p.2 < k} ∪ (Set.univ ×ˢ {k}) := by
      ext ⟨i, j⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      omega
    rw [hunion]
    exact I.sup_mem ih (hcol k)

/-- Every coordinate-bounded strip `{p : ℕ × ℕ | p.1 < m₀ ∨ p.2 < n₀}` belongs to a strongly
admissible ideal `I`. -/
theorem IsStronglyAdmissible.fst_lt_or_snd_lt_mem {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) (m₀ n₀ : ℕ) :
    {p : ℕ × ℕ | p.1 < m₀ ∨ p.2 < n₀} ∈ I := by
  have hunion : {p : ℕ × ℕ | p.1 < m₀ ∨ p.2 < n₀} =
      {p : ℕ × ℕ | p.1 < m₀} ∪ {p : ℕ × ℕ | p.2 < n₀} := by
    ext p
    rfl
  rw [hunion]
  exact I.sup_mem (fst_lt_mem_of_row_mem hI.row_mem m₀) (snd_lt_mem_of_col_mem hI.col_mem n₀)

/-- Every strongly admissible ideal on `ℕ × ℕ` contains the cofinality ideal
`Order.Ideal.cofinal (ℕ × ℕ)`. -/
theorem IsStronglyAdmissible.cofinal_le {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) : Order.Ideal.cofinal (ℕ × ℕ) ≤ I := by
  intro A hA
  obtain ⟨p₀, hp₀⟩ := Order.Ideal.mem_cofinal_iff.mp hA
  have hsub : A ⊆ {p : ℕ × ℕ | p.1 < p₀.1 ∨ p.2 < p₀.2} := by
    intro q hq
    have hnot : ¬ (p₀ ≤ q) := fun hle ↦ hp₀ q hle hq
    rw [Prod.le_def] at hnot
    change ¬ (p₀.1 ≤ q.1 ∧ p₀.2 ≤ q.2) at hnot
    change q.1 < p₀.1 ∨ q.2 < p₀.2
    omega
  exact I.lower hsub (hI.fst_lt_or_snd_lt_mem p₀.1 p₀.2)

/-- If `I` is strongly admissible on `ℕ × ℕ`, then every Pringsheim-convergent double sequence
`x : ℕ → ℕ → X` converges to the same limit along `I.toFilter`. -/
theorem IsStronglyAdmissible.tendsto_toFilter_of_pringsheimTendsto
    {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set (ℕ × ℕ))}
    (hI : IsStronglyAdmissible I) {x : ℕ → ℕ → X} {l : X} (hx : PringsheimTendsto x l) :
    Filter.Tendsto (Function.uncurry x) I.toFilter (𝓝 l) := by
  have hle : I.toFilter ≤ Filter.atTop ×ˢ Filter.atTop := by
    rw [Filter.prod_atTop_atTop_eq, ← Order.Ideal.toFilter_cofinal,
      Order.Ideal.toFilter_le_toFilter_iff]
    exact hI.cofinal_le
  exact (pringsheimTendsto_iff.mp hx).mono_left hle

/-- The cofinality ideal `Order.Ideal.cofinal (ℕ × ℕ)` is strongly admissible. -/
theorem isStronglyAdmissible_cofinal :
    IsStronglyAdmissible (Order.Ideal.cofinal (ℕ × ℕ)) := by
  refine ⟨Order.Ideal.isProper_cofinal, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine Order.Ideal.mem_cofinal_iff.mpr ⟨(i + 1, 0), fun q hq hmem ↦ ?_⟩
    rw [Prod.le_def] at hq
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hmem
    omega
  · refine Order.Ideal.mem_cofinal_iff.mpr ⟨(0, j + 1), fun q hq hmem ↦ ?_⟩
    rw [Prod.le_def] at hq
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at hmem
    omega

/-- Sharpness witness: the cofinite ideal `Filter.cofinite.toIdeal` on `ℕ × ℕ` is proper. -/
theorem isProper_cofinite_toIdeal_prod :
    (Filter.cofinite.toIdeal : Order.Ideal (Set (ℕ × ℕ))).IsProper :=
  Filter.isProper_toIdeal_iff.mpr Filter.cofinite_neBot

/-- Sharpness witness: every finite subset of `ℕ × ℕ` belongs to `Filter.cofinite.toIdeal`. -/
theorem finite_mem_cofinite_toIdeal_prod {A : Set (ℕ × ℕ)} (hA : A.Finite) :
    A ∈ (Filter.cofinite.toIdeal : Order.Ideal (Set (ℕ × ℕ))) := by
  rw [Filter.mem_toIdeal_iff, Filter.mem_cofinite, compl_compl]
  exact hA

/-- Sharpness witness: the cofinite ideal `Filter.cofinite.toIdeal` on `ℕ × ℕ` is proper and
contains every finite subset, yet is not strongly admissible because `{0} ×ˢ Set.univ` is
infinite. -/
theorem not_isStronglyAdmissible_cofinite_toIdeal_prod :
    ¬ IsStronglyAdmissible (Filter.cofinite.toIdeal : Order.Ideal (Set (ℕ × ℕ))) := by
  intro hstr
  have hmem := hstr.row_mem 0
  rw [Filter.mem_toIdeal_iff, Filter.mem_cofinite, compl_compl] at hmem
  have hinj : Function.Injective (fun j : ℕ ↦ (0, j)) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  have hsub : Set.range (fun j : ℕ ↦ (0, j)) ⊆ ({0} : Set ℕ) ×ˢ Set.univ := by
    rintro _ ⟨j, rfl⟩
    exact ⟨rfl, trivial⟩
  exact (Set.infinite_range_of_injective hinj).mono hsub hmem

end StronglyAdmissible

/-! ### Double statistical ideal and double statistical convergence -/

section DoubleStatisticalIdeal

/-- The family of subsets of `ℕ × ℕ` with double natural density `0` is an order ideal. -/
theorem isIdeal_setOf_hasDoubleDensity_zero :
    Order.IsIdeal {A : Set (ℕ × ℕ) | HasDoubleDensity A 0} where
  IsLowerSet {_ _} hsub hB := hB.zero_of_subset hsub
  Nonempty := ⟨∅, hasDoubleDensity_empty⟩
  Directed A hA B hB :=
    ⟨A ∪ B, hA.union_zero hB, Set.subset_union_left, Set.subset_union_right⟩

/-- The *double statistical ideal* on `ℕ × ℕ`, consisting of all subsets
$A \subseteq \mathbb{N} \times \mathbb{N}$ of double natural density $0$. -/
@[expose] noncomputable def statisticalIdeal : Order.Ideal (Set (ℕ × ℕ)) :=
  isIdeal_setOf_hasDoubleDensity_zero.toIdeal

/-- Definitional carrier formula for `PaperLib.DoubleSequence.statisticalIdeal`. -/
lemma statisticalIdeal_def :
    (statisticalIdeal : Set (Set (ℕ × ℕ))) = {A : Set (ℕ × ℕ) | HasDoubleDensity A 0} :=
  rfl

/-- Membership characterization for `PaperLib.DoubleSequence.statisticalIdeal`. -/
@[simp, grind =]
lemma mem_statisticalIdeal_iff {A : Set (ℕ × ℕ)} :
    A ∈ statisticalIdeal ↔ HasDoubleDensity A 0 :=
  Iff.rfl

/-- The double statistical ideal `PaperLib.DoubleSequence.statisticalIdeal` is proper. -/
instance instIsProperStatisticalIdeal : statisticalIdeal.IsProper :=
  Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦
    zero_ne_one ((mem_statisticalIdeal_iff.mp htop).unique hasDoubleDensity_univ)

/-- The double statistical ideal `PaperLib.DoubleSequence.statisticalIdeal` is strongly
admissible. -/
theorem isStronglyAdmissible_statisticalIdeal :
    IsStronglyAdmissible statisticalIdeal := by
  refine ⟨instIsProperStatisticalIdeal, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [mem_statisticalIdeal_iff]
    refine (hasDoubleDensity_fst_lt_or_snd_lt_zero (i + 1)).zero_of_subset ?_
    rintro ⟨a, b⟩ ⟨ha, _⟩
    simp only [Set.mem_singleton_iff] at ha
    exact Or.inl (by omega)
  · rw [mem_statisticalIdeal_iff]
    refine (hasDoubleDensity_fst_lt_or_snd_lt_zero (j + 1)).zero_of_subset ?_
    rintro ⟨a, b⟩ ⟨_, hb⟩
    simp only [Set.mem_singleton_iff] at hb
    exact Or.inr (by omega)

/-- The double statistical ideal `PaperLib.DoubleSequence.statisticalIdeal` is nontrivial. -/
theorem isNontrivial_statisticalIdeal : statisticalIdeal.IsNontrivial :=
  isStronglyAdmissible_statisticalIdeal.isNontrivial

/-- Every set in `Order.Ideal.cofinal (ℕ × ℕ)` belongs to
`PaperLib.DoubleSequence.statisticalIdeal`. -/
theorem cofinal_le_statisticalIdeal :
    Order.Ideal.cofinal (ℕ × ℕ) ≤ statisticalIdeal :=
  isStronglyAdmissible_statisticalIdeal.cofinal_le

/-- The main diagonal $\{(m, n) \in \mathbb{N} \times \mathbb{N} \mid m = n\}$ has double natural
density $0$. -/
theorem hasDoubleDensity_diag_zero :
    HasDoubleDensity {p : ℕ × ℕ | p.1 = p.2} 0 := by
  rw [hasDoubleDensity_iff]
  have hinv_snd : Filter.Tendsto (fun p : ℕ × ℕ ↦ (p.2 : ℝ)⁻¹)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Filter.tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_snd
    (Filter.Eventually.of_forall fun p ↦ rectDensity_nonneg _ p.1 p.2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1 |>.prod_mk (Filter.eventually_ge_atTop 1)]
    with p hp
  have hm0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1
  have hn0 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp.2
  have hinj : Function.Injective (fun i : ℕ ↦ (i, i)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  have hsub : {q : ℕ × ℕ | q.1 = q.2} ∩ (Set.Icc 1 p.1 ×ˢ Set.Icc 1 p.2) ⊆
      (fun i : ℕ ↦ (i, i)) '' Set.Icc 1 p.1 := by
    rintro ⟨a, b⟩ ⟨hab, haI, _⟩
    dsimp only [Set.mem_ofPred_eq] at hab
    subst hab
    exact ⟨a, haI, rfl⟩
  have hcnt : rectCount {q : ℕ × ℕ | q.1 = q.2} p.1 p.2 ≤ p.1 := by
    rw [rectCount_def]
    calc
      ({q : ℕ × ℕ | q.1 = q.2} ∩ (Set.Icc 1 p.1 ×ˢ Set.Icc 1 p.2)).ncard
          ≤ ((fun i : ℕ ↦ (i, i)) '' Set.Icc 1 p.1).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_Icc 1 p.1).image _)
      _ = (Set.Icc 1 p.1).ncard := Set.ncard_image_of_injective _ hinj
      _ = p.1 := by
        rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
        omega
  dsimp only [Function.uncurry]
  rw [rectDensity_def]
  have hcast : (rectCount {q : ℕ × ℕ | q.1 = q.2} p.1 p.2 : ℝ) ≤ (p.1 : ℝ) := by
    exact_mod_cast hcnt
  calc
    (rectCount {q : ℕ × ℕ | q.1 = q.2} p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))
        ≤ (p.1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
      div_le_div_of_nonneg_right hcast (mul_pos hm0 hn0).le
    _ = (p.2 : ℝ)⁻¹ := by field_simp

/-- The main diagonal $\{(m, n) \in \mathbb{N} \times \mathbb{N} \mid m = n\}$ belongs to
`PaperLib.DoubleSequence.statisticalIdeal`. -/
theorem diag_mem_statisticalIdeal :
    {p : ℕ × ℕ | p.1 = p.2} ∈ statisticalIdeal :=
  hasDoubleDensity_diag_zero

/-- The cofinality ideal `Order.Ideal.cofinal (ℕ × ℕ)` is strictly contained in
`PaperLib.DoubleSequence.statisticalIdeal`, witnessed by the main diagonal. -/
theorem cofinal_lt_statisticalIdeal :
    Order.Ideal.cofinal (ℕ × ℕ) < statisticalIdeal := by
  refine lt_of_le_of_ne cofinal_le_statisticalIdeal fun heq ↦ ?_
  have hmem : {p : ℕ × ℕ | p.1 = p.2} ∈ Order.Ideal.cofinal (ℕ × ℕ) := by
    rw [heq]
    exact diag_mem_statisticalIdeal
  obtain ⟨p₀, hp₀⟩ := Order.Ideal.mem_cofinal_iff.mp hmem
  let N : ℕ := max p₀.1 p₀.2
  have hle : p₀ ≤ (N, N) := Prod.le_def.mpr ⟨le_max_left _ _, le_max_right _ _⟩
  exact hp₀ (N, N) hle rfl

end DoubleStatisticalIdeal

/-! ### Double statistical convergence in pseudometric and metric spaces -/

section DoubleStatisticalConvergence

/-- A double sequence $x : \mathbb{N} \to \mathbb{N} \to X$ into a pseudometric space $X$
*converges statistically* to $l \in X$ if for every $\varepsilon > 0$, the exception set
$\{(m, n) \in \mathbb{N} \times \mathbb{N} \mid \varepsilon \le d(x(m, n), l)\}$ has double
natural density $0$. -/
@[expose] def IsStatisticallyConvergentTo {X : Type*} [PseudoMetricSpace X]
    (x : ℕ → ℕ → X) (l : X) : Prop :=
  ∀ ε > 0, HasDoubleDensity {p : ℕ × ℕ | ε ≤ dist (x p.1 p.2) l} 0

/-- Definitional unfolding of `PaperLib.DoubleSequence.IsStatisticallyConvergentTo`. -/
theorem isStatisticallyConvergentTo_def {X : Type*} [PseudoMetricSpace X]
    (x : ℕ → ℕ → X) (l : X) :
    IsStatisticallyConvergentTo x l =
      ∀ ε > 0, HasDoubleDensity {p : ℕ × ℕ | ε ≤ dist (x p.1 p.2) l} 0 :=
  rfl

/-- Ideal characterization of `PaperLib.DoubleSequence.IsStatisticallyConvergentTo`: `x`
converges statistically to `l` if and only if `{p | ε ≤ dist (x p.1 p.2) l} ∈ statisticalIdeal`
for every `ε > 0`. -/
@[simp, grind =]
theorem isStatisticallyConvergentTo_iff_mem_statisticalIdeal
    {X : Type*} [PseudoMetricSpace X] {x : ℕ → ℕ → X} {l : X} :
    IsStatisticallyConvergentTo x l ↔
      ∀ ε > 0, {p : ℕ × ℕ | ε ≤ dist (x p.1 p.2) l} ∈ statisticalIdeal :=
  Iff.rfl

/-- Density-one characterization of `PaperLib.DoubleSequence.IsStatisticallyConvergentTo`. -/
theorem isStatisticallyConvergentTo_iff_compl_one
    {X : Type*} [PseudoMetricSpace X] {x : ℕ → ℕ → X} {l : X} :
    IsStatisticallyConvergentTo x l ↔
      ∀ ε > 0, HasDoubleDensity {p : ℕ × ℕ | dist (x p.1 p.2) l < ε} 1 := by
  refine forall₂_congr fun ε _ ↦ ?_
  have hcompl : {p : ℕ × ℕ | dist (x p.1 p.2) l < ε} =
      {p : ℕ × ℕ | ε ≤ dist (x p.1 p.2) l}ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl]
  refine ⟨fun h ↦ by simpa only [sub_zero] using h.compl, fun h ↦ ?_⟩
  have hcc : {p : ℕ × ℕ | ε ≤ dist (x p.1 p.2) l} =
      {p : ℕ × ℕ | ε ≤ dist (x p.1 p.2) l}ᶜᶜ := (compl_compl _).symm
  rw [hcc]
  simpa only [sub_self] using h.compl

/-- Equivalence between `PaperLib.DoubleSequence.IsStatisticallyConvergentTo` and convergence
along the dual filter `statisticalIdeal.toFilter`. -/
theorem isStatisticallyConvergentTo_iff_tendsto_statisticalIdeal
    {X : Type*} [PseudoMetricSpace X] {x : ℕ → ℕ → X} {l : X} :
    IsStatisticallyConvergentTo x l ↔
      Filter.Tendsto (Function.uncurry x) statisticalIdeal.toFilter (𝓝 l) := by
  rw [isStatisticallyConvergentTo_iff_mem_statisticalIdeal, Order.Ideal.tendsto_toFilter_iff_dist]
  rfl

/-- In a metric space $X$, the double statistical limit of a double sequence is unique. -/
theorem IsStatisticallyConvergentTo.unique {X : Type*} [MetricSpace X]
    {x : ℕ → ℕ → X} {l₁ l₂ : X}
    (h₁ : IsStatisticallyConvergentTo x l₁) (h₂ : IsStatisticallyConvergentTo x l₂) :
    l₁ = l₂ :=
  Order.Ideal.tendsto_toFilter_unique instIsProperStatisticalIdeal
    (isStatisticallyConvergentTo_iff_tendsto_statisticalIdeal.mp h₁)
    (isStatisticallyConvergentTo_iff_tendsto_statisticalIdeal.mp h₂)

/-- Every Pringsheim-convergent double sequence in a pseudometric space is statistically
convergent to the same limit. -/
theorem PringsheimTendsto.isStatisticallyConvergentTo
    {X : Type*} [PseudoMetricSpace X] {x : ℕ → ℕ → X} {l : X} (hx : PringsheimTendsto x l) :
    IsStatisticallyConvergentTo x l :=
  isStatisticallyConvergentTo_iff_tendsto_statisticalIdeal.mpr
    (isStronglyAdmissible_statisticalIdeal.tendsto_toFilter_of_pringsheimTendsto hx)

/-- Every constant double sequence converges statistically to its constant value. -/
theorem isStatisticallyConvergentTo_const {X : Type*} [PseudoMetricSpace X] (c : X) :
    IsStatisticallyConvergentTo (fun _ _ ↦ c) c :=
  (pringsheimTendsto_const c).isStatisticallyConvergentTo

/-- Separation witness: there exists a real double sequence that converges statistically to $0$
yet has no Pringsheim limit in $\mathbb{R}$. -/
theorem exists_isStatisticallyConvergentTo_not_pringsheimTendsto :
    ∃ x : ℕ → ℕ → ℝ, IsStatisticallyConvergentTo x 0 ∧ ¬ ∃ l : ℝ, PringsheimTendsto x l := by
  let x : ℕ → ℕ → ℝ := fun m n ↦ if m = n then (m : ℝ) else 0
  refine ⟨x, ?_, ?_⟩
  · intro ε hε
    refine hasDoubleDensity_diag_zero.zero_of_subset fun p hp ↦ ?_
    by_contra hne
    have hxp : x p.1 p.2 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
    change ε ≤ dist (x p.1 p.2) 0 at hp
    rw [hxp, dist_self] at hp
    linarith
  · rintro ⟨l, hl⟩
    have hdiag : Filter.Tendsto (fun n : ℕ ↦ x n n) Filter.atTop (𝓝 l) := hl.tendsto_diag
    have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop (𝓝 l) := by
      refine hdiag.congr fun n ↦ ?_
      simp [x]
    rw [Metric.tendsto_atTop] at hnat
    obtain ⟨N, hN⟩ := hnat 1 zero_lt_one
    let n : ℕ := max N (Nat.ceil |l| + 2)
    have hdist : dist (n : ℝ) l < 1 := hN n (le_max_left _ _)
    rw [Real.dist_eq] at hdist
    have hceil : |l| ≤ (Nat.ceil |l| : ℝ) := Nat.le_ceil |l|
    have hn_ge : (Nat.ceil |l| : ℝ) + 2 ≤ (n : ℝ) := by
      have h1 : Nat.ceil |l| + 2 ≤ n := le_max_right _ _
      exact_mod_cast h1
    have habs : |(n : ℝ) - l| ≥ (n : ℝ) - |l| := by
      have htri : (n : ℝ) ≤ |(n : ℝ) - l| + |l| := by
        simpa [sub_add_cancel] using abs_add_le ((n : ℝ) - l) l
      linarith
    linarith

end DoubleStatisticalConvergence

end PaperLib.DoubleSequence
