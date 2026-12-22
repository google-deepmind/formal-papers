module

public import PaperLib.Order.Filter.Summable
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.Descriptive.SuslinBaire
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Analytic Filters on $\mathbb{N}$, Summable Filters, and Free Ultrafilter Non-Analyticity

This module represents filters on $\mathbb{N}$ as subsets of Cantor space $\mathbb{N} \to
\mathrm{Bool}$ via `Filter.cantorSet`, defines analytic filters (`Filter.IsAnalytic`), connects
them to boldface $\boldsymbol{\Sigma}^1_1$, the finite Borel hierarchy, and the property of Baire
(`BaireMeasurableSet`), proves that `Filter.atTop`, `Filter.cofinite`, and every summable filter
`Filter.summableFilter s` ($s : \mathbb{N} \to \mathbb{R}$) are $F_\sigma$ and hence analytic,
and establishes via the topological $0$–$1$ law on Cantor space that no free ultrafilter on
$\mathbb{N}$ (in particular `Filter.hyperfilter ℕ`) is analytic.

## Main declarations

- `Filter.cantorSet`, `Filter.cantorSet_def`, `Filter.mem_cantorSet_iff`: the subset
  `{ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ F}` of Cantor space representing a filter on `ℕ`.
- `Filter.IsAnalytic`, `Filter.isAnalytic_def`, `Filter.isAnalytic_iff`,
  `Filter.isAnalytic_iff_isProjectiveSigma_one`, `Filter.IsAnalytic.baireMeasurableSet`,
  `Filter.isAnalytic_of_isBoldfaceSigma0`, `Filter.isAnalytic_of_isClosed`,
  `Filter.isAnalytic_iUnion_of_isClosed`: analytic filters on `ℕ`, $\boldsymbol{\Sigma}^1_1$
  characterization, Baire property via Marczewski's theorem, and Borel sufficient criteria.
- `Filter.isAnalytic_atTop`, `Filter.isAnalytic_cofinite`, `Filter.isAnalytic_bot`,
  `Filter.isAnalytic_pure`: analyticity of the Fréchet, improper, and principal filters on `ℕ`.
- `Filter.mem_cantorSet_summableFilter_iff`,
  `Filter.isBoldfaceSigma0_two_cantorSet_summableFilter`, `Filter.isAnalytic_summableFilter`,
  `Filter.isAnalytic_summableFilter_harmonic`, `Filter.isAnalytic_summableFilter_const_one`:
  $F_\sigma$ representation and unconditional analyticity of `Filter.summableFilter s` for every
  `s : ℕ → ℝ`, together with concrete harmonic and constant witnesses.
- `Filter.baireMeasurableSet_isMeagre_or_compl_of_flipAt`, `Ultrafilter.not_isAnalytic_of_isFree`,
  `Filter.not_isAnalytic_hyperfilter_nat`: topological $0$–$1$ law for coordinate-flip-invariant
  Baire-measurable sets in Cantor space and non-analyticity of every free ultrafilter on `ℕ`.

## References

* V. Kadets, M. Manskova, *Norms of partial sums operators for a basis with respect to a
  filter*, arXiv:2509.20002 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace

namespace Filter

section CantorAnalyticDefs

/-- The subset of Cantor space `ℕ → Bool` encoding a filter `F : Filter ℕ` by indicator sequences:
`ω ∈ F.cantorSet ↔ {n : ℕ | ω n = true} ∈ F`. -/
def cantorSet (F : Filter ℕ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ F}

/-- Definitional unfolding of `Filter.cantorSet`. -/
lemma cantorSet_def (F : Filter ℕ) :
    F.cantorSet = {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ F} :=
  rfl

/-- Membership characterization for `Filter.cantorSet`. -/
@[simp, grind =]
lemma mem_cantorSet_iff {F : Filter ℕ} {ω : ℕ → Bool} :
    ω ∈ F.cantorSet ↔ {n : ℕ | ω n = true} ∈ F :=
  Iff.rfl

/-- A filter `F : Filter ℕ` is *analytic* (`Filter.IsAnalytic F`) if its Cantor-space code
`F.cantorSet` is an analytic subset of `ℕ → Bool`. -/
def IsAnalytic (F : Filter ℕ) : Prop :=
  MeasureTheory.AnalyticSet F.cantorSet

/-- Definitional unfolding of `Filter.IsAnalytic`. -/
lemma isAnalytic_def (F : Filter ℕ) :
    F.IsAnalytic = MeasureTheory.AnalyticSet F.cantorSet :=
  rfl

/-- Logical equivalence unfolding `Filter.IsAnalytic`. -/
@[simp, grind =]
lemma isAnalytic_iff {F : Filter ℕ} :
    F.IsAnalytic ↔ MeasureTheory.AnalyticSet F.cantorSet :=
  Iff.rfl

/-- A filter `F` on `ℕ` is analytic if and only if `F.cantorSet` belongs to
$\boldsymbol{\Sigma}^1_1(\mathbb{N} \to \mathrm{Bool})$. -/
theorem isAnalytic_iff_isProjectiveSigma_one {F : Filter ℕ} :
    F.IsAnalytic ↔ Descriptive.IsProjectiveSigma 1 F.cantorSet := by
  rw [isAnalytic_iff, Descriptive.isProjectiveSigma_one_iff_analyticSet]

/-- By Marczewski's theorem, the Cantor-space code of every analytic filter on `ℕ` has the
property of Baire (`BaireMeasurableSet`). -/
theorem IsAnalytic.baireMeasurableSet {F : Filter ℕ} (hF : F.IsAnalytic) :
    BaireMeasurableSet F.cantorSet :=
  MeasureTheory.AnalyticSet.baireMeasurableSet (isAnalytic_iff.mp hF)

/-- Every filter on `ℕ` whose Cantor-space code lies in the finite boldface additive Borel
hierarchy $\boldsymbol{\Sigma}^0_m$ is analytic. -/
theorem isAnalytic_of_isBoldfaceSigma0 {F : Filter ℕ} {m : ℕ}
    (hF : PaperLib.Descriptive.IsBoldfaceSigma0 m F.cantorSet) : F.IsAnalytic :=
  isAnalytic_iff_isProjectiveSigma_one.mpr
    (PaperLib.Descriptive.IsBoldfaceSigma0.isProjectiveDelta_one hF).isProjectiveSigma

/-- Every filter on `ℕ` whose Cantor-space code lies in $\boldsymbol{\Pi}^0_m$ is analytic. -/
theorem isAnalytic_of_isBoldfacePi0 {F : Filter ℕ} {m : ℕ}
    (hF : PaperLib.Descriptive.IsBoldfacePi0 m F.cantorSet) : F.IsAnalytic :=
  isAnalytic_iff_isProjectiveSigma_one.mpr
    (PaperLib.Descriptive.IsBoldfacePi0.isProjectiveDelta_one hF).isProjectiveSigma

/-- Every filter on `ℕ` whose Cantor-space code lies in $\boldsymbol{\Delta}^0_m$ is analytic. -/
theorem isAnalytic_of_isBoldfaceDelta0 {F : Filter ℕ} {m : ℕ}
    (hF : PaperLib.Descriptive.IsBoldfaceDelta0 m F.cantorSet) : F.IsAnalytic :=
  isAnalytic_of_isBoldfaceSigma0 hF.isBoldfaceSigma0

/-- Every filter on `ℕ` whose Cantor-space code is closed is analytic. -/
theorem isAnalytic_of_isClosed {F : Filter ℕ} (hF : IsClosed F.cantorSet) : F.IsAnalytic :=
  isAnalytic_iff_isProjectiveSigma_one.mpr hF.isProjectiveSigma_one

/-- Every filter on `ℕ` whose Cantor-space code is a countable union of closed sets ($F_\sigma$) is
analytic. -/
theorem isAnalytic_iUnion_of_isClosed {F : Filter ℕ} {C : ℕ → Set (ℕ → Bool)}
    (hC : ∀ k : ℕ, IsClosed (C k)) (hEq : F.cantorSet = ⋃ k : ℕ, C k) : F.IsAnalytic := by
  rw [isAnalytic_iff_isProjectiveSigma_one, hEq]
  exact Descriptive.isProjectiveSigma_one_iUnion_of_isClosed C hC

/-- `Filter.atTop` on `ℕ` is analytic (in fact $F_\sigma$). -/
theorem isAnalytic_atTop : (Filter.atTop : Filter ℕ).IsAnalytic := by
  let C : ℕ → Set (ℕ → Bool) := fun N ↦ ⋂ n : ℕ, ⋂ (_ : N ≤ n), {ω : ℕ → Bool | ω n = true}
  have hC_closed : ∀ N : ℕ, IsClosed (C N) := fun N ↦
    isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ by
      change IsClosed ((fun ω : ℕ → Bool ↦ ω n) ⁻¹' {true})
      exact (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply n)
  refine isAnalytic_iUnion_of_isClosed hC_closed ?_
  ext ω
  simp only [mem_cantorSet_iff, Filter.mem_atTop_sets, mem_iUnion, C, mem_iInter,
    Set.mem_ofPred_eq]

/-- `Filter.cofinite` on `ℕ` is analytic. -/
theorem isAnalytic_cofinite : (Filter.cofinite : Filter ℕ).IsAnalytic := by
  rw [Nat.cofinite_eq_atTop]
  exact isAnalytic_atTop

/-- The improper filter `(⊥ : Filter ℕ)` is analytic. -/
theorem isAnalytic_bot : (⊥ : Filter ℕ).IsAnalytic := by
  refine isAnalytic_of_isClosed ?_
  have hEq : (⊥ : Filter ℕ).cantorSet = Set.univ := by
    ext ω
    simp [Filter.mem_bot]
  rw [hEq]
  exact isClosed_univ

/-- Every principal filter `pure k` on `ℕ` is analytic. -/
theorem isAnalytic_pure (k : ℕ) : (pure k : Filter ℕ).IsAnalytic := by
  refine isAnalytic_of_isClosed ?_
  have hEq : (pure k : Filter ℕ).cantorSet = (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true} := by
    ext ω
    simp
  rw [hEq]
  exact (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply k)

end CantorAnalyticDefs

section SummableFilterAnalytic

/-- Uniform finite-partial-sum characterization of `Filter.summableFilter`: for any `s : ℕ → ℝ`
and `ω : ℕ → Bool`, `ω ∈ (Filter.summableFilter s).cantorSet` holds if and only if there is a
natural bound `M` dominating all partial sums `∑ k ∈ Finset.range N, (if ω k = false then |s k|
else 0)`. -/
theorem mem_cantorSet_summableFilter_iff (s : ℕ → ℝ) (ω : ℕ → Bool) :
    ω ∈ (summableFilter s).cantorSet ↔
      ∃ M : ℕ, ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (if ω k = false then |s k| else 0) ≤ (M : ℝ) := by
  rw [mem_cantorSet_iff, ← summableFilter_abs s, mem_summableFilter_iff_summable_ite]
  have hfn : (fun k : ℕ ↦ if k ∈ {n : ℕ | ω n = true} then (0 : ℝ) else |s k|) =
      fun k : ℕ ↦ if ω k = false then |s k| else 0 := by
    ext k
    simp only [Set.mem_ofPred_eq]
    by_cases h : ω k = true <;> simp [h]
  rw [hfn]
  have hnonneg : ∀ k : ℕ, 0 ≤ (if ω k = false then |s k| else 0) := fun k ↦ by
    split_ifs <;> positivity
  refine ⟨fun hsum ↦ ?_, fun ⟨M, hM⟩ ↦ summable_of_sum_range_le hnonneg hM⟩
  obtain ⟨M : ℕ, hM⟩ := exists_nat_ge (∑' k : ℕ, if ω k = false then |s k| else 0)
  exact ⟨M, fun N ↦ (hsum.sum_le_tsum (Finset.range N) (fun k _ ↦ hnonneg k)).trans hM⟩

/-- For every `s : ℕ → ℝ`, `(Filter.summableFilter s).cantorSet` belongs to
$\boldsymbol{\Sigma}^0_2(\mathbb{N} \to \mathrm{Bool})$ ($F_\sigma$). -/
theorem isBoldfaceSigma0_two_cantorSet_summableFilter (s : ℕ → ℝ) :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 (summableFilter s).cantorSet := by
  let C : ℕ → Set (ℕ → Bool) := fun M ↦
    ⋂ N : ℕ, {ω : ℕ → Bool | ∑ k ∈ Finset.range N, (if ω k = false then |s k| else 0) ≤ (M : ℝ)}
  have hC_closed : ∀ M : ℕ, IsClosed (C M) := by
    intro M
    refine isClosed_iInter fun N ↦ ?_
    have hcont : Continuous (fun ω : ℕ → Bool ↦
        ∑ k ∈ Finset.range N, (if ω k = false then |s k| else 0)) := by
      induction N with
      | zero => simpa using continuous_const
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add
          ((continuous_of_discreteTopology
            (f := fun b : Bool ↦ if b = false then |s N| else 0)).comp (continuous_apply N))
    exact isClosed_Iic.preimage hcont
  rw [PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨C, hC_closed, ?_⟩
  ext ω
  simp only [mem_cantorSet_summableFilter_iff, mem_iUnion, mem_iInter, Set.mem_ofPred_eq, C]

/-- **Analyticity of summable filters**: for every `s : ℕ → ℝ`, `Filter.summableFilter s` is an
analytic filter on `ℕ`. -/
theorem isAnalytic_summableFilter (s : ℕ → ℝ) : (summableFilter s).IsAnalytic :=
  isAnalytic_of_isBoldfaceSigma0 (isBoldfaceSigma0_two_cantorSet_summableFilter s)

/-- Positive witness: the harmonic summable filter on `ℕ` is analytic. -/
theorem isAnalytic_summableFilter_harmonic :
    (summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).IsAnalytic :=
  isAnalytic_summableFilter _

/-- Positive witness: the constant-one summable filter on `ℕ` is analytic. -/
theorem isAnalytic_summableFilter_const_one :
    (summableFilter (fun _ : ℕ ↦ (1 : ℝ))).IsAnalytic :=
  isAnalytic_summableFilter _

end SummableFilterAnalytic

section FreeUltrafilterNonAnalytic

private def bitComplHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun ω n := !ω n
  invFun ω n := !ω n
  left_inv ω := by ext n; simp
  right_inv ω := by ext n; simp
  continuous_toFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)
  continuous_invFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)

private def flipFinsetHomeomorph (S : Finset ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun ω n := if n ∈ S then !ω n else ω n
  invFun ω n := if n ∈ S then !ω n else ω n
  left_inv ω := by ext n; by_cases hn : n ∈ S <;> simp [hn]
  right_inv ω := by ext n; by_cases hn : n ∈ S <;> simp [hn]
  continuous_toFun := continuous_pi fun n ↦ by
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte]
      exact (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)
    · simp only [hn, ↓reduceIte]
      exact continuous_apply n
  continuous_invFun := continuous_pi fun n ↦ by
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte]
      exact (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)
    · simp only [hn, ↓reduceIte]
      exact continuous_apply n

private lemma flipFinsetHomeomorph_preimage_eq {A : Set (ℕ → Bool)}
    (hflip : ∀ k : ℕ, PiNat.flipAt k ⁻¹' A = A) (S : Finset ℕ) :
    flipFinsetHomeomorph S ⁻¹' A = A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext ω
    have hself : flipFinsetHomeomorph ∅ ω = ω := by
      ext n
      simp [flipFinsetHomeomorph]
    simp only [mem_preimage, hself]
  | @insert a S ha ih =>
    have hcomp : (flipFinsetHomeomorph (insert a S) : (ℕ → Bool) → ℕ → Bool) =
        flipFinsetHomeomorph S ∘ PiNat.flipAt a := by
      ext ω n
      rcases eq_or_ne n a with rfl | hna
      · simp [flipFinsetHomeomorph, ha]
      · simp [flipFinsetHomeomorph, hna]
    rw [hcomp, Set.preimage_comp, ih, hflip a]

/-- **Topological $0$–$1$ law on Cantor space**: every subset `A ⊆ ℕ → Bool` having the property
of Baire (`BaireMeasurableSet A`) that is invariant under every single-coordinate bit flip
`PiNat.flipAt k` is either meager (`IsMeagre A`) or comeager (`IsMeagre Aᶜ`). -/
theorem baireMeasurableSet_isMeagre_or_compl_of_flipAt {A : Set (ℕ → Bool)}
    (hA : BaireMeasurableSet A) (hflip : ∀ k : ℕ, PiNat.flipAt k ⁻¹' A = A) :
    IsMeagre A ∨ IsMeagre Aᶜ := by
  obtain ⟨V, hVo, hAV⟩ := Descriptive.baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff.mp hA
  rcases eq_empty_or_nonempty V with rfl | ⟨x, hxV⟩
  · exact Or.inl (hAV.mono fun y hy ↦ Or.inl ⟨hy, Set.notMem_empty y⟩)
  · rcases isOpen_pi_iff.mp hVo x hxV with ⟨I, u, hu, hIsub⟩
    let n : ℕ := I.sup id + 1
    let w : List Bool := (PiNat.res x n).reverse
    have hw_sub : PiNat.wordCylinder w ⊆ V := by
      intro y hy
      rw [PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff] at hy
      refine hIsub fun i hi ↦ ?_
      have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [hy i hi_lt]
      exact (hu i hi).2
    have hw_diff_meagre : IsMeagre (PiNat.wordCylinder w \ A) :=
      hAV.mono fun y ⟨hyw, hyA⟩ ↦ Or.inr ⟨hw_sub hyw, hyA⟩
    have hcompl_sub : Aᶜ ⊆
        ⋃ S ∈ (Finset.range n).powerset, flipFinsetHomeomorph S ⁻¹' (PiNat.wordCylinder w \ A) := by
      intro y hyA
      let S : Finset ℕ := (Finset.range n).filter (fun k ↦ y k ≠ x k)
      have hS_pow : S ∈ (Finset.range n).powerset :=
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      refine mem_biUnion hS_pow ⟨?_, ?_⟩
      · rw [PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff]
        intro k hk
        dsimp [flipFinsetHomeomorph]
        by_cases hne : y k = x k
        · have hkS : k ∉ S := by simp [S, hne]
          simp [hkS, hne]
        · have hkS : k ∈ S := by simp [S, hk, hne]
          simp only [hkS, ↓reduceIte]
          cases hyk : y k <;> cases hxk : x k <;> simp_all
      · intro hy_in
        have hy' : y ∈ flipFinsetHomeomorph S ⁻¹' A := hy_in
        rw [flipFinsetHomeomorph_preimage_eq hflip S] at hy'
        exact hyA hy'
    refine Or.inr ?_
    refine (isMeagre_biUnion (Finset.finite_toSet _).countable fun S _ ↦ ?_).mono hcompl_sub
    exact hw_diff_meagre.preimage_of_isOpenMap
      (flipFinsetHomeomorph S).continuous (flipFinsetHomeomorph S).isOpenMap

end FreeUltrafilterNonAnalytic

end Filter

namespace Ultrafilter

/-- **Non-analyticity of free ultrafilters**: no free ultrafilter `U : Ultrafilter ℕ` has an
analytic Cantor-space code (`¬ (U : Filter ℕ).IsAnalytic`). -/
theorem not_isAnalytic_of_isFree {U : Ultrafilter ℕ} (hU : U.IsFree) :
    ¬ (U : Filter ℕ).IsAnalytic := by
  intro hAn
  have hBaire : BaireMeasurableSet (U : Filter ℕ).cantorSet := hAn.baireMeasurableSet
  have hU_free : (U : Filter ℕ).IsFree := (Ultrafilter.isFree_iff_coe_isFree U).mp hU
  have hflip : ∀ k : ℕ, PiNat.flipAt k ⁻¹' (U : Filter ℕ).cantorSet = (U : Filter ℕ).cantorSet := by
    intro k
    ext ω
    simp only [mem_preimage, Filter.mem_cantorSet_iff]
    have hcompl_k : ({k}ᶜ : Set ℕ) ∈ (U : Filter ℕ) :=
      hU_free.compl_mem_of_finite (Set.finite_singleton k)
    have hinter_eq :
        {n : ℕ | PiNat.flipAt k ω n = true} ∩ ({k}ᶜ : Set ℕ) =
          {n : ℕ | ω n = true} ∩ ({k}ᶜ : Set ℕ) := by
      ext n
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
      refine and_congr_left fun hnk ↦ ?_
      rw [PiNat.coe_flipAt, TauCeti.bitFlip_apply_of_ne hnk]
    refine ⟨fun h ↦ Filter.mem_of_superset
        (hinter_eq ▸ Filter.inter_mem h hcompl_k) Set.inter_subset_left,
      fun h ↦ Filter.mem_of_superset
        (hinter_eq.symm ▸ Filter.inter_mem h hcompl_k) Set.inter_subset_left⟩
  have hcomp_eq :
      Filter.bitComplHomeomorph ⁻¹' (U : Filter ℕ).cantorSet = ((U : Filter ℕ).cantorSet)ᶜ := by
    ext ω
    simp only [mem_preimage, mem_compl_iff, Filter.mem_cantorSet_iff]
    have hset : {n : ℕ | Filter.bitComplHomeomorph ω n = true} = ({n : ℕ | ω n = true})ᶜ := by
      ext n
      simp [Filter.bitComplHomeomorph]
    rw [hset, Ultrafilter.mem_coe, Ultrafilter.compl_mem_iff_notMem, Ultrafilter.mem_coe]
  have hsymm : IsMeagre (U : Filter ℕ).cantorSet ↔ IsMeagre ((U : Filter ℕ).cantorSet)ᶜ := by
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rw [← hcomp_eq]
      exact hm.preimage_of_isOpenMap Filter.bitComplHomeomorph.continuous
        Filter.bitComplHomeomorph.isOpenMap
    · have hm' : IsMeagre (Filter.bitComplHomeomorph ⁻¹' ((U : Filter ℕ).cantorSet)ᶜ) :=
        hm.preimage_of_isOpenMap Filter.bitComplHomeomorph.continuous
          Filter.bitComplHomeomorph.isOpenMap
      rwa [Set.preimage_compl, hcomp_eq, compl_compl] at hm'
  have hmeagre_pair : IsMeagre (U : Filter ℕ).cantorSet ∧ IsMeagre ((U : Filter ℕ).cantorSet)ᶜ := by
    rcases Filter.baireMeasurableSet_isMeagre_or_compl_of_flipAt hBaire hflip with h | h
    · exact ⟨h, hsymm.mp h⟩
    · exact ⟨hsymm.mpr h, h⟩
  have huniv_meagre : IsMeagre (Set.univ : Set (ℕ → Bool)) := by
    rw [← Set.union_compl_self (U : Filter ℕ).cantorSet]
    exact hmeagre_pair.1.union hmeagre_pair.2
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty huniv_meagre

end Ultrafilter

namespace Filter

/-- Negative non-analyticity witness: Mathlib's `Filter.hyperfilter ℕ` is not analytic. -/
theorem not_isAnalytic_hyperfilter_nat :
    ¬ ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).IsAnalytic :=
  Ultrafilter.not_isAnalytic_of_isFree (Ultrafilter.isFree_hyperfilter ℕ)

end Filter


