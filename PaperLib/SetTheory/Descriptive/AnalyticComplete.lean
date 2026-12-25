module

public import TauCeti.SetTheory.Descriptive.BorelReducibility
public import Mathlib.Topology.InductiveDimension.Classes
public import PaperLib.SetTheory.Descriptive.TreeTopology
public import PaperLib.SetTheory.FineStructureDeterminacy.AnalyticDeterminacy
public import PaperLib.Topology.Hyperspace.Polish
public import PaperLib.Topology.Metrizable.HilbertCube

import PaperLib.SetTheory.Descriptive.BaireCantorEmbedding
import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Borel Reducibility, $\boldsymbol{\Sigma}^1_1$- and $\boldsymbol{\Pi}^1_1$-Completeness

This module develops completeness theory for analytic ($\boldsymbol{\Sigma}^1_1$) and coanalytic
($\boldsymbol{\Pi}^1_1$) sets over TauCeti's canonical `Set.BorelReducible`
(`TauCeti.SetTheory.Descriptive.BorelReducibility`):

1. **Continuous-to-Borel reduction bridge (`Set.BorelReducible.of_continuous`)**:
   every continuous Wadge reduction between an `OpensMeasurableSpace` and a `BorelSpace` is a
   `Set.BorelReducible` reduction.
2. **Analytic and coanalytic completeness (`Descriptive`)**:
   `Descriptive.IsAnalyticHard`, `Descriptive.IsAnalyticComplete`, `Descriptive.IsCoanalyticHard`,
   `Descriptive.IsCoanalyticComplete`, and continuous zero-dimensional Wadge completeness
   `Descriptive.IsSigma11Complete`, together with the unification bridge
   `Descriptive.IsSigma11Complete.isAnalyticComplete`, universe lifting via
   `TopologicalSpace.HilbertCube` and Baire-space embedding
   `Descriptive.exists_continuous_injective_baire`, reduction-preservation theorems, and
   non-Borelness of hard sets (`not_borel`).
3. **Ill-founded trees over $\omega$ (`Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat`,
   `Descriptive.Tree.isSigma11Complete_illFoundedSet_nat`)**:
   $\mathrm{IF}_\omega$ is $\boldsymbol{\Sigma}^1_1$-complete (both continuously and under Borel
   reductions) in `Descriptive.tree ℕ` (cf. Srivastava, *A Course on Borel Sets*, 1998,
   Example 4.2.1), proved via uncountable Polish Borel isomorphism and `fiberTree` normal
   representation.
4. **Uncountable compact subsets (`TopologicalSpace.Compacts.isAnalyticComplete_uncountable`)**:
   for every uncountable Polish space `X`, the hyperspace subset `Compacts.uncountable X` of
   uncountable compact subsets is $\boldsymbol{\Sigma}^1_1$-complete (cf. Srivastava, 1998,
   Proposition 4.2.5), proved via Cantor binary tree schemes and an explicit continuous reduction
   from `illFoundedSet ℕ` to `Compacts (ℕ → Bool)`.
5. **Domain-authentic witnesses**:
   non-Borelness and completeness witnesses on `tree ℕ`, `Compacts (ℕ → Bool)`, and `ℝ`.

## Main declarations

- `Set.BorelReducible.of_continuous`.
- `Descriptive.IsAnalyticHard`, `Descriptive.IsAnalyticComplete`, `Descriptive.IsCoanalyticHard`,
  `Descriptive.IsCoanalyticComplete`, `Descriptive.IsSigma11Complete`,
  `Descriptive.IsSigma11Complete.isAnalyticComplete`,
  `Descriptive.IsAnalyticHard.borelReducible_of_polishSpace`,
  `Descriptive.IsAnalyticComplete.of_borelReducible`, `Descriptive.IsAnalyticHard.not_borel`.
- `Descriptive.Tree.continuous_fiberTree`,
  `Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat`,
  `Descriptive.Tree.isSigma11Complete_illFoundedSet_nat`.
- `TopologicalSpace.Compacts.uncountable`,
  `TopologicalSpace.Compacts.analyticSet_uncountable`,
  `TopologicalSpace.Compacts.isAnalyticHard_uncountable`,
  `TopologicalSpace.Compacts.isAnalyticComplete_uncountable`.
- `Descriptive.not_measurableSet_illFoundedSet_nat`,
  `Descriptive.not_isAnalyticHard_univ_nat`,
  `TopologicalSpace.Compacts.isAnalyticComplete_uncountable_real`.

## References

* Łukasz Mazurkiewicz, Szymon Żeberski, *Ideal Analytic sets*, arXiv:2310.07693 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory PiNat Set TopologicalSpace Topology
open scoped Descriptive.Tree

namespace Set

/-- Every continuous Wadge reduction is a Borel reduction. -/
lemma BorelReducible.of_continuous {Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set Y} {A : Set X} {f : Y → X} (hf : Continuous f) (hpre : B = f ⁻¹' A) :
    B.BorelReducible A :=
  hpre ▸ Set.borelReducible_preimage hf.measurable A

end Set

namespace Descriptive

section AnalyticCompleteness

/-- `Descriptive.IsAnalyticHard A` means every analytic subset `B` of every Polish space `Y : Type`
is Borel reducible to `A` (with respect to the intrinsic Borel $\sigma$-algebras `borel Y` and
`borel X`). -/
@[expose] def IsAnalyticHard {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y] (B : Set Y),
    AnalyticSet B → @Set.BorelReducible Y X (borel Y) (borel X) B A

/-- `Descriptive.IsAnalyticComplete A` means `A` is analytic and
$\boldsymbol{\Sigma}^1_1$-hard. -/
@[expose] def IsAnalyticComplete {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  AnalyticSet A ∧ IsAnalyticHard A

/-- `Descriptive.IsCoanalyticHard A` means `Aᶜ` is $\boldsymbol{\Sigma}^1_1$-hard. -/
@[expose] def IsCoanalyticHard {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsAnalyticHard Aᶜ

/-- `Descriptive.IsCoanalyticComplete A` means `Aᶜ` is $\boldsymbol{\Sigma}^1_1$-complete. -/
@[expose] def IsCoanalyticComplete {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsAnalyticComplete Aᶜ

/-- A subset `Z` of a topological space `W` is continuously $\boldsymbol{\Sigma}^1_1$-complete
(`Descriptive.IsSigma11Complete Z`) if `Z` is analytic (`MeasureTheory.AnalyticSet Z`) and every
analytic subset `Z'` of a zero-dimensional Polish space `W'` (`ZeroDimensionalSpace W'`) reduces
continuously to `Z` via `Z' = f ⁻¹' Z`. -/
@[expose] def IsSigma11Complete {W : Type*} [TopologicalSpace W] (Z : Set W) : Prop :=
  AnalyticSet Z ∧
    ∀ (W' : Type) [TopologicalSpace W'] [PolishSpace W'] [ZeroDimensionalSpace W'],
      ∀ Z' : Set W', AnalyticSet Z' → ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z

section API

variable {X : Type*} [TopologicalSpace X]

lemma isAnalyticHard_def (A : Set X) :
    IsAnalyticHard A =
      ∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y] (B : Set Y),
        AnalyticSet B → @Set.BorelReducible Y X (borel Y) (borel X) B A := rfl

lemma isAnalyticComplete_def (A : Set X) :
    IsAnalyticComplete A = (AnalyticSet A ∧ IsAnalyticHard A) := rfl

lemma isCoanalyticHard_def (A : Set X) : IsCoanalyticHard A = IsAnalyticHard Aᶜ := rfl

lemma isCoanalyticComplete_def (A : Set X) :
    IsCoanalyticComplete A = IsAnalyticComplete Aᶜ := rfl

@[simp, grind =]
lemma isCoanalyticComplete_iff {A : Set X} :
    IsCoanalyticComplete A ↔ CoanalyticSet A ∧ IsCoanalyticHard A := by
  rw [isCoanalyticComplete_def, isAnalyticComplete_def, coanalyticSet_iff, isCoanalyticHard_def]

lemma IsAnalyticComplete.analyticSet {A : Set X} (h : IsAnalyticComplete A) : AnalyticSet A :=
  h.1

lemma IsAnalyticComplete.isAnalyticHard {A : Set X} (h : IsAnalyticComplete A) :
    IsAnalyticHard A := h.2

lemma IsCoanalyticComplete.coanalyticSet {A : Set X} (h : IsCoanalyticComplete A) :
    CoanalyticSet A :=
  (isCoanalyticComplete_iff.mp h).1

lemma IsCoanalyticComplete.isCoanalyticHard {A : Set X} (h : IsCoanalyticComplete A) :
    IsCoanalyticHard A :=
  (isCoanalyticComplete_iff.mp h).2

/-- Universe-polymorphic lifting: $\boldsymbol{\Sigma}^1_1$-hardness reduces analytic subsets of
Polish spaces in `Type*` via Urysohn's embedding into `TopologicalSpace.HilbertCube`. -/
theorem IsAnalyticHard.borelReducible_of_polishSpace {A : Set X} (hA : IsAnalyticHard A)
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] {B : Set Y} (hB : AnalyticSet B) :
    @Set.BorelReducible Y X (borel Y) (borel X) B A := by
  obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube Y
  let _ : PolishSpace HilbertCube := polishSpace_hilbertCube
  have himg : AnalyticSet (j '' B) := hB.image_of_continuous hj.continuous
  borelize Y HilbertCube X
  obtain ⟨f, hf, hpre⟩ := Set.borelReducible_iff.mp (hA HilbertCube (j '' B) himg)
  refine Set.borelReducible_iff.mpr ⟨f ∘ j, hf.comp hj.continuous.measurable, ?_⟩
  rw [Set.preimage_comp, ← hpre, hj.injective.preimage_image]

/-- Hardness transfers forward along Borel reductions. -/
theorem IsAnalyticHard.of_borelReducible {Y : Type*} [TopologicalSpace Y]
    {B : Set Y} {A : Set X} (hB : IsAnalyticHard B)
    (hred : @Set.BorelReducible Y X (borel Y) (borel X) B A) :
    IsAnalyticHard A := fun Z _ _ C hC ↦ by
  borelize Z Y X
  exact (hB Z C hC).trans hred

/-- If `A` is analytic and some $\boldsymbol{\Sigma}^1_1$-hard set `B` is Borel reducible to `A`,
then `A` is $\boldsymbol{\Sigma}^1_1$-complete. -/
theorem IsAnalyticComplete.of_borelReducible {Y : Type*} [TopologicalSpace Y]
    {B : Set Y} {A : Set X} (hA : AnalyticSet A)
    (hred : @Set.BorelReducible Y X (borel Y) (borel X) B A)
    (hB : IsAnalyticHard B) : IsAnalyticComplete A :=
  ⟨hA, hB.of_borelReducible hred⟩

/-- Coanalytic hardness transfers forward along Borel reductions. -/
theorem IsCoanalyticHard.of_borelReducible {Y : Type*} [TopologicalSpace Y]
    {B : Set Y} {A : Set X} (hB : IsCoanalyticHard B)
    (hred : @Set.BorelReducible Y X (borel Y) (borel X) B A) :
    IsCoanalyticHard A := by
  borelize Y X
  exact IsAnalyticHard.of_borelReducible hB hred.compl

/-- If `A` is coanalytic and some $\boldsymbol{\Pi}^1_1$-hard set `B` is Borel reducible to `A`,
then `A` is $\boldsymbol{\Pi}^1_1$-complete. -/
theorem IsCoanalyticComplete.of_borelReducible {Y : Type*} [TopologicalSpace Y]
    {B : Set Y} {A : Set X} (hA : CoanalyticSet A)
    (hred : @Set.BorelReducible Y X (borel Y) (borel X) B A)
    (hB : IsCoanalyticHard B) : IsCoanalyticComplete A :=
  isCoanalyticComplete_iff.mpr ⟨hA, hB.of_borelReducible hred⟩

/-- Every $\boldsymbol{\Sigma}^1_1$-hard set is non-Borel. -/
theorem IsAnalyticHard.not_borel {A : Set X} (hA : IsAnalyticHard A) :
    ¬ @MeasurableSet X (borel X) A := by
  intro hAm
  obtain ⟨S, -, hS_not_meas, hS_an, -, -, -⟩ :=
    exists_not_measurableSet_and_isGδ_cantor_proj (X := ℝ) Cardinal.not_countable_real
  have hSm : MeasurableSet S := by
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact @Set.BorelReducible.measurableSet ℝ X (borel ℝ) (borel X) S A (hA ℝ S hS_an) hAm
  exact hS_not_meas hSm

/-- Every $\boldsymbol{\Pi}^1_1$-hard set is non-Borel. -/
theorem IsCoanalyticHard.not_borel {A : Set X} (hA : IsCoanalyticHard A) :
    ¬ @MeasurableSet X (borel X) A := by
  intro hAm
  exact IsAnalyticHard.not_borel hA hAm.compl

lemma isSigma11Complete_def {W : Type*} [TopologicalSpace W] (Z : Set W) :
    IsSigma11Complete Z =
      (AnalyticSet Z ∧
        ∀ (W' : Type) [TopologicalSpace W'] [PolishSpace W'] [ZeroDimensionalSpace W'],
          ∀ Z' : Set W', AnalyticSet Z' → ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z) :=
  rfl

@[simp, grind =]
lemma isSigma11Complete_iff {W : Type*} [TopologicalSpace W] {Z : Set W} :
    IsSigma11Complete Z ↔
      AnalyticSet Z ∧
        ∀ (W' : Type) [TopologicalSpace W'] [PolishSpace W'] [ZeroDimensionalSpace W'],
          ∀ Z' : Set W', AnalyticSet Z' → ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z :=
  Iff.rfl

/-- Every continuously $\boldsymbol{\Sigma}^1_1$-complete set is analytic. -/
theorem IsSigma11Complete.analyticSet {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : AnalyticSet Z :=
  hZ.1

/-- Every second-countable $T_1$ zero-dimensional topological space `W'` in any universe admits a
continuous injection into Baire space `ℕ → ℕ`. -/
theorem exists_continuous_injective_baire {W' : Type*} [TopologicalSpace W'] [T1Space W']
    [SecondCountableTopology W'] [ZeroDimensionalSpace W'] :
    ∃ ι : W' → (ℕ → ℕ), Continuous ι ∧ Injective ι := by
  rcases isEmpty_or_nonempty W' with hEmpty | hNonempty
  · exact ⟨fun w ↦ hEmpty.elim w, continuous_of_discreteTopology, fun w ↦ hEmpty.elim w⟩
  obtain ⟨w₀⟩ := hNonempty
  have hBasis : IsTopologicalBasis {s : Set W' | IsClopen s} := isTopologicalBasis_isClopen
  obtain ⟨𝓒, h𝓒_sub, h𝓒_count, h𝓒_basis⟩ := hBasis.exists_countable
  obtain ⟨s₀, hs₀, -, -⟩ := h𝓒_basis.exists_subset_of_mem_open (mem_univ w₀) isOpen_univ
  obtain ⟨C, rfl⟩ := h𝓒_count.exists_eq_range ⟨s₀, hs₀⟩
  classical
  have hC_clopen : ∀ k : ℕ, IsClopen (C k) :=
    fun k ↦ h𝓒_sub (mem_range_self k)
  let ι : W' → (ℕ → ℕ) := fun w k ↦ if w ∈ C k then 1 else 0
  refine ⟨ι, continuous_pi fun k ↦ continuous_def.mpr fun U _ ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases h1 : (1 : ℕ) ∈ U <;> by_cases h0 : (0 : ℕ) ∈ U
    · convert isOpen_univ; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
    · convert (hC_clopen k).isOpen; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
    · convert (hC_clopen k).compl.isOpen; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
    · convert isOpen_empty; ext w; by_cases hw : w ∈ C k <;> simp [ι, hw, h1, h0]
  · by_contra hne
    obtain ⟨s, ⟨k, rfl⟩, hxC, hs_sub⟩ :=
      h𝓒_basis.exists_subset_of_mem_open (mem_compl_singleton_iff.mpr hne) isOpen_compl_singleton
    have hyC : y ∉ C k := fun hyC ↦ mem_compl_singleton_iff.mp (hs_sub hyC) rfl
    have hval := congrFun hxy k
    simp [ι, hxC, hyC] at hval

private lemma zeroDimensionalSpace_pi_discrete (ι : Type*) (α : Type*) [TopologicalSpace α]
    [DiscreteTopology α] : ZeroDimensionalSpace (ι → α) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis (u := {S | ∃ (U : ∀ _ : ι, Set α)
    (F : Finset ι), (∀ i, i ∈ F → U i ∈ {s : Set α | ∃ x : α, s = {x}}) ∧ S = (F : Set ι).pi U})
    ?_ (isTopologicalBasis_pi fun _ ↦ isTopologicalBasis_singletons α)
  rintro S ⟨U, F, _, rfl⟩
  rw [Set.pi_def]
  exact F.finite_toSet.isClopen_biInter fun i _ ↦
    (isClopen_discrete (U i)).preimage (continuous_apply i)

/-- **Baire-space characterization of continuous $\boldsymbol{\Sigma}^1_1$-completeness**: an
analytic subset `Z ⊆ W` is `IsSigma11Complete` if and only if every analytic subset of Baire space
`ℕ → ℕ` is a continuous preimage of `Z`. -/
theorem isSigma11Complete_iff_baire {W : Type*} [TopologicalSpace W] {Z : Set W} :
    IsSigma11Complete Z ↔
      AnalyticSet Z ∧
        ∀ A : Set (ℕ → ℕ), AnalyticSet A → ∃ f : (ℕ → ℕ) → W, Continuous f ∧ A = f ⁻¹' Z := by
  have : ZeroDimensionalSpace (ℕ → ℕ) := zeroDimensionalSpace_pi_discrete ℕ ℕ
  refine ⟨fun hZ ↦ ⟨hZ.1, hZ.2 (ℕ → ℕ)⟩, fun ⟨hZ_an, hBaire⟩ ↦ ⟨hZ_an, fun W' _ _ _ Z' hZ' ↦ ?_⟩⟩
  obtain ⟨ι, hι_cont, hι_inj⟩ := exists_continuous_injective_baire (W' := W')
  obtain ⟨g, hg_cont, hg_eq⟩ := hBaire (ι '' Z') (hZ'.image_of_continuous hι_cont)
  refine ⟨g ∘ ι, hg_cont.comp hι_cont, ?_⟩
  rw [preimage_comp, ← hg_eq, preimage_image_eq Z' hι_inj]

/-- **Universe-polymorphic continuous reduction**: if `Z ⊆ W` satisfies `IsSigma11Complete Z`,
then every analytic subset `Z'` of a zero-dimensional Polish space `W' : Type*` in an arbitrary
universe is a continuous preimage of `Z`. -/
theorem IsSigma11Complete.exists_continuous_preimage {W : Type*} [TopologicalSpace W]
    {Z : Set W} (hZ : IsSigma11Complete Z) {W' : Type*} [TopologicalSpace W'] [PolishSpace W']
    [ZeroDimensionalSpace W'] {Z' : Set W'} (hZ' : AnalyticSet Z') :
    ∃ f : W' → W, Continuous f ∧ Z' = f ⁻¹' Z := by
  obtain ⟨ι, hι_cont, hι_inj⟩ := exists_continuous_injective_baire (W' := W')
  obtain ⟨g, hg_cont, hg_eq⟩ :=
    (isSigma11Complete_iff_baire.mp hZ).2 (ι '' Z') (hZ'.image_of_continuous hι_cont)
  refine ⟨g ∘ ι, hg_cont.comp hι_cont, ?_⟩
  rw [preimage_comp, ← hg_eq, preimage_image_eq Z' hι_inj]

/-- Continuous $\boldsymbol{\Sigma}^1_1$-completeness transfers forward along any continuous map
`g : W₀ → W` into an analytic target `Z ⊆ W` satisfying `Z₀ = g ⁻¹' Z`. -/
theorem IsSigma11Complete.of_continuous_preimage {W₀ W : Type*} [TopologicalSpace W₀]
    [TopologicalSpace W] {Z₀ : Set W₀} (hZ₀ : IsSigma11Complete Z₀) {Z : Set W}
    (hZ : AnalyticSet Z) {g : W₀ → W} (hg : Continuous g) (hpre : Z₀ = g ⁻¹' Z) :
    IsSigma11Complete Z := by
  refine ⟨hZ, fun W' _ _ _ Z' hZ' ↦ ?_⟩
  obtain ⟨f, hf_cont, hf_eq⟩ := hZ₀.2 W' Z' hZ'
  exact ⟨g ∘ f, hg.comp hf_cont, by rw [hf_eq, hpre, preimage_comp]⟩

end API

end AnalyticCompleteness

namespace Tree

section IllFoundedNatComplete

private lemma not_countable_baire : ¬ Countable (ℕ → ℕ) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hf (fun k ↦ f k k + 1)
  have hnn := congrFun hn n
  omega

/-- For every `T : Descriptive.tree ℕ`, the fiber map `fiberTree T : (ℕ → ℕ) → tree ℕ` is
continuous. -/
theorem continuous_fiberTree (T : tree ℕ) : Continuous (fiberTree T) := by
  rw [continuous_iff_isClopen_cylinder]
  intro v
  have hopen1 : IsOpen {x : ℕ → ℕ | v ∈ fiberTree T x} := by
    have heq : {x : ℕ → ℕ | v ∈ fiberTree T x} =
        ⋃ w : {w : List ℕ // w.length = v.length ∧ w.zipWith Nat.pair v ∈ T},
          wordCylinder w.val := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_fiberTree_iff, Set.mem_iUnion,
        mem_wordCylinder_iff_seqPrefix_eq, Subtype.exists]
      refine ⟨fun h ↦ ⟨seqPrefix x v.length, ⟨length_seqPrefix x v.length, h⟩,
          by simp [length_seqPrefix]⟩, fun ⟨w, ⟨hlen, hT⟩, hpre⟩ ↦ ?_⟩
      rwa [← hlen, hpre]
    rw [heq]
    exact isOpen_iUnion fun w ↦ isOpen_wordCylinder w.val
  have hopen2 : IsOpen {x : ℕ → ℕ | v ∈ fiberTree T x}ᶜ := by
    have heq : {x : ℕ → ℕ | v ∈ fiberTree T x}ᶜ =
        ⋃ w : {w : List ℕ // w.length = v.length ∧ w.zipWith Nat.pair v ∉ T},
          wordCylinder w.val := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_fiberTree_iff, Set.mem_iUnion,
        mem_wordCylinder_iff_seqPrefix_eq, Subtype.exists]
      refine ⟨fun h ↦ ⟨seqPrefix x v.length, ⟨length_seqPrefix x v.length, h⟩,
          by simp [length_seqPrefix]⟩, fun ⟨w, ⟨hlen, hT⟩, hpre⟩ ↦ ?_⟩
      rwa [← hlen, hpre]
    rw [heq]
    exact isOpen_iUnion fun w ↦ isOpen_wordCylinder w.val
  exact ⟨by simpa only [compl_compl] using isClosed_compl_iff.mpr hopen2, hopen1⟩

/-- The set `illFoundedSet ℕ` (`IF_ω`) of ill-founded descriptive trees over `ℕ` is continuously
$\boldsymbol{\Sigma}^1_1$-complete (`IsSigma11Complete`) in `Descriptive.tree ℕ`. -/
theorem isSigma11Complete_illFoundedSet_nat : IsSigma11Complete (illFoundedSet ℕ) := by
  rw [isSigma11Complete_iff_baire]
  refine ⟨analyticSet_illFoundedSet, fun A hA ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_tree_compl_eq_setOf_isWellFounded_fiberTree
    (isProjectiveSigma_one_iff_analyticSet.mpr hA)
  refine ⟨fiberTree T, continuous_fiberTree T, ?_⟩
  ext x
  rw [Set.mem_preimage, mem_illFoundedSet_iff]
  have hc := congrArg (x ∈ ·) hT
  simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using
    (not_congr (iff_of_eq hc))

/-- The set `illFoundedSet ℕ` (`IF_ω`) of ill-founded descriptive trees over `ℕ` is
$\boldsymbol{\Sigma}^1_1$-complete in `Descriptive.tree ℕ`. -/
theorem isAnalyticComplete_illFoundedSet_nat : IsAnalyticComplete (illFoundedSet ℕ) := by
  refine ⟨analyticSet_illFoundedSet, fun Y _ _ B hB ↦ ?_⟩
  borelize Y ↥(tree ℕ)
  by_cases hcnt : Countable Y
  · have hBm : MeasurableSet B := by
      have hBi : B = ⋃ y : B, ({y.val} : Set Y) := by ext z; simp
      rw [hBi]
      exact MeasurableSet.iUnion fun _ ↦ isClosed_singleton.measurableSet
    exact hBm.borelReducible top_mem_illFoundedSet (y₀ := (⊥ : tree ℕ)) (by simp)
  · let e : Y ≃ᵐ (ℕ → ℕ) := PolishSpace.measurableEquivOfNotCountable hcnt not_countable_baire
    have he_an : AnalyticSet (e.symm ⁻¹' B) :=
      (Set.borelReducible_preimage e.symm.measurable B).analyticSet hB
    obtain ⟨T, hT⟩ := exists_tree_compl_eq_setOf_isWellFounded_fiberTree
      (isProjectiveSigma_one_iff_analyticSet.mpr he_an)
    refine Set.borelReducible_iff.mpr
      ⟨fiberTree T ∘ e, (continuous_fiberTree T).measurable.comp e.measurable, ?_⟩
    ext y
    have hmem : e y ∈ e.symm ⁻¹' B ↔ y ∈ B := by simp
    rw [Set.mem_preimage, Function.comp_apply, mem_illFoundedSet_iff, ← hmem]
    have hc := congrArg (e y ∈ ·) hT
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using
      (not_congr (iff_of_eq hc))

end IllFoundedNatComplete

end Tree

section CompletenessBridge

private lemma zeroDimensionalSpace_tree_nat : ZeroDimensionalSpace (tree ℕ) := by
  have : ZeroDimensionalSpace (List ℕ → Bool) := zeroDimensionalSpace_pi_discrete (List ℕ) Bool
  have hB : IsTopologicalBasis
      (Set.preimage Tree.toBool '' {s : Set (List ℕ → Bool) | IsClopen s}) :=
    Tree.isClosedEmbedding_toBool.isInducing.isTopologicalBasis isTopologicalBasis_isClopen
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_ hB
  rintro _ ⟨s, hs, rfl⟩
  exact hs.preimage Tree.continuous_toBool

/-- Unification of completeness predicates: every continuously $\boldsymbol{\Sigma}^1_1$-complete
set (`IsSigma11Complete`) is $\boldsymbol{\Sigma}^1_1$-hard (`IsAnalyticHard`) under Borel
reductions. -/
theorem IsSigma11Complete.isAnalyticHard {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : IsAnalyticHard Z := by
  have : ZeroDimensionalSpace (tree ℕ) := zeroDimensionalSpace_tree_nat
  intro Y _ _ B hB
  have hB_if : @Set.BorelReducible Y (tree ℕ) (borel Y) (borel (tree ℕ)) B
      (Tree.illFoundedSet ℕ) :=
    Tree.isAnalyticComplete_illFoundedSet_nat.isAnalyticHard Y B hB
  obtain ⟨f, hf_cont, hf_pre⟩ :=
    hZ.exists_continuous_preimage (Tree.analyticSet_illFoundedSet (A := ℕ))
  borelize Y ↥(tree ℕ) W
  exact hB_if.trans (Set.BorelReducible.of_continuous hf_cont hf_pre)

/-- Unification of completeness predicates: every continuously $\boldsymbol{\Sigma}^1_1$-complete
set (`IsSigma11Complete`) is $\boldsymbol{\Sigma}^1_1$-complete (`IsAnalyticComplete`). -/
theorem IsSigma11Complete.isAnalyticComplete {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : IsAnalyticComplete Z :=
  ⟨hZ.analyticSet, hZ.isAnalyticHard⟩

/-- Every continuously $\boldsymbol{\Sigma}^1_1$-complete set is non-Borel. -/
theorem IsSigma11Complete.not_borel {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : IsSigma11Complete Z) : ¬ @MeasurableSet W (borel W) Z :=
  hZ.isAnalyticHard.not_borel

end CompletenessBridge

end Descriptive

namespace TopologicalSpace.Compacts

section UncountableCompactsComplete

/-- The set `U(X) = {K : Compacts X | ¬ (K : Set X).Countable}` of uncountable compact subsets
of `X`. -/
@[expose] def uncountable (X : Type*) [TopologicalSpace X] : Set (Compacts X) :=
  {K : Compacts X | ¬ (K : Set X).Countable}

lemma uncountable_def (X : Type*) [TopologicalSpace X] :
    uncountable X = {K : Compacts X | ¬ (K : Set X).Countable} := rfl

@[simp, grind =]
lemma mem_uncountable_iff {X : Type*} [TopologicalSpace X] {K : Compacts X} :
    K ∈ uncountable X ↔ ¬ (K : Set X).Countable := Iff.rfl

private lemma not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
  have hnn := congrFun hn n
  cases hb : f n n <;> simp [hb] at hnn

private lemma isClosed_subset_compacts {X : Type*} [TopologicalSpace X] [PolishSpace X] :
    IsClosed {p : Compacts X × Compacts X | (p.1 : Set X) ⊆ p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨K₁, K₂⟩ hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset] at hp
  rcases hp with ⟨x, hx₁, hx₂⟩
  obtain ⟨U, V, hU, hV, hxU, hK₂V, hdisj⟩ := normal_separation
    isClosed_singleton K₂.isCompact.isClosed (Set.disjoint_singleton_left.mpr hx₂)
  refine ⟨vietorisLower U ×ˢ vietorisUpper V, ?_,
    (isOpen_vietorisLower hU).prod (isOpen_vietorisUpper hV),
    ⟨⟨x, hx₁, hxU rfl⟩, hK₂V⟩⟩
  rintro ⟨L₁, L₂⟩ ⟨⟨z, hz₁, hzU⟩, hLV⟩ hsub
  exact Set.disjoint_left.mp hdisj hzU (hLV (hsub hz₁))

/-- In any Polish space `X`, `Compacts.uncountable X` is analytic (`AnalyticSet`). -/
theorem analyticSet_uncountable (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    AnalyticSet (uncountable X) := by
  classical
  let E : Set (Compacts X × (List Bool → Compacts X)) :=
    {p | (p.2 [] : Set X) ⊆ p.1 ∧
      ∀ u : List Bool, (p.2 u : Set X).Nonempty ∧
        (p.2 (u ++ [false]) : Set X) ⊆ p.2 u ∧
        (p.2 (u ++ [true]) : Set X) ⊆ p.2 u ∧
        Disjoint (p.2 (u ++ [false]) : Set X) (p.2 (u ++ [true]) : Set X)}
  have heq : uncountable X = Prod.fst '' E := by
    ext K
    simp only [mem_uncountable_iff, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · intro hunc
      obtain ⟨f, hfrng, hfcont, hfinj⟩ :=
        K.isCompact.isClosed.exists_nat_bool_injection_of_not_countable hunc
      let S : List Bool → Compacts X := fun u ↦
        Compacts.map f hfcont ⟨wordCylinder u, (isClosed_wordCylinder u).isCompact⟩
      refine ⟨S, ?_, fun u ↦ ⟨?_, ?_, ?_, ?_⟩⟩
      · simp only [S, Compacts.coe_map, Compacts.coe_mk, wordCylinder_nil, Set.image_univ]
        exact hfrng
      · exact ⟨f (prependWord u (fun _ ↦ false)),
          ⟨_, prependWord_mem_wordCylinder u _, rfl⟩⟩
      · refine Set.image_mono fun x hx ↦ mem_wordCylinder_iff.mpr fun i hi ↦ ?_
        have hxi := mem_wordCylinder_iff.mp hx i (by simp only [List.length_append]; omega)
        simpa [List.getElem_append_left hi] using hxi
      · refine Set.image_mono fun x hx ↦ mem_wordCylinder_iff.mpr fun i hi ↦ ?_
        have hxi := mem_wordCylinder_iff.mp hx i (by simp only [List.length_append]; omega)
        simpa [List.getElem_append_left hi] using hxi
      · refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
        obtain rfl := hfinj heq
        have h1 := mem_wordCylinder_iff.mp hx₁ u.length (by simp)
        have h2 := mem_wordCylinder_iff.mp hx₂ u.length (by simp)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          at h1 h2
        exact Bool.false_ne_true (h1.symm.trans h2)
    · rintro ⟨S, hS0, hS⟩ hcnt
      have hx_ne : ∀ x : ℕ → Bool,
          (⋂ n : ℕ, (S (Descriptive.seqPrefix x n) : Set X)).Nonempty := by
        intro x
        refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun n ↦ (S (Descriptive.seqPrefix x n) : Set X)) ?_ (fun n ↦ (hS _).1)
          (S (Descriptive.seqPrefix x 0)).isCompact
          (fun n ↦ (S (Descriptive.seqPrefix x n)).isCompact.isClosed)
        intro n
        rw [Descriptive.seqPrefix_succ]
        cases x n
        · exact (hS _).2.1
        · exact (hS _).2.2.1
      choose g hg using hx_ne
      have hg_rng : Set.range g ⊆ K := by
        rintro _ ⟨x, rfl⟩
        exact hS0 (by simpa [Descriptive.seqPrefix_zero] using Set.mem_iInter.mp (hg x) 0)
      have hg_inj : Injective g := by
        intro x y hxy
        by_contra hne
        have hdiff : ∃ k : ℕ, x k ≠ y k := Function.ne_iff.mp hne
        let k := Nat.find hdiff
        have hpref : Descriptive.seqPrefix x k = Descriptive.seqPrefix y k :=
          List.ext_getElem (by simp) fun i hi _ ↦ by
            simp only [Descriptive.length_seqPrefix] at hi
            simp only [Descriptive.getElem_seqPrefix]
            exact not_not.mp (Nat.find_min hdiff hi)
        have hx1 := Set.mem_iInter.mp (hg x) (k + 1)
        have hy1 := Set.mem_iInter.mp (hg y) (k + 1)
        rw [Descriptive.seqPrefix_succ] at hx1 hy1
        rw [← hpref] at hy1
        have hne_k : x k ≠ y k := Nat.find_spec hdiff
        cases hxk : x k <;> cases hyk : y k <;> simp [hxk, hyk] at hne_k
        · have hdisj := (hS (Descriptive.seqPrefix x k)).2.2.2
          rw [hxk] at hx1; rw [hyk] at hy1
          exact (Set.disjoint_left.mp hdisj hx1 (hxy ▸ hy1)).elim
        · have hdisj := (hS (Descriptive.seqPrefix x k)).2.2.2
          rw [hxk] at hx1; rw [hyk] at hy1
          exact (Set.disjoint_left.mp hdisj hy1 (hxy ▸ hx1)).elim
      have hcnt_rng : (Set.range g).Countable := hcnt.mono hg_rng
      have : Countable (Set.range g) := hcnt_rng.to_subtype
      exact not_countable_cantor (Function.Injective.countable
        (f := fun x ↦ (⟨g x, ⟨x, rfl⟩⟩ : Set.range g))
        fun x y h ↦ hg_inj (congrArg Subtype.val h))
  rw [heq]
  have hpol_pi : PolishSpace (List Bool → Compacts X) := PolishSpace.mk
  have hE_meas : @MeasurableSet (Compacts X × (List Bool → Compacts X)) (borel _) E := by
    borelize (Compacts X × (List Bool → Compacts X))
    have hE_eq : E =
        {p : Compacts X × (List Bool → Compacts X) | (p.2 [] : Set X) ⊆ p.1} ∩
          ⋂ u : List Bool,
            ({p | (p.2 u : Set X).Nonempty} ∩
              {p | (p.2 (u ++ [false]) : Set X) ⊆ p.2 u} ∩
              {p | (p.2 (u ++ [true]) : Set X) ⊆ p.2 u} ∩
              {p | Disjoint (p.2 (u ++ [false]) : Set X) (p.2 (u ++ [true]) : Set X)}) := by
      ext ⟨K, S⟩
      simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    rw [hE_eq]
    have h0 : IsClosed {p : Compacts X × (List Bool → Compacts X) | (p.2 [] : Set X) ⊆ p.1} :=
      isClosed_subset_compacts.preimage (f := fun p : Compacts X × (List Bool → Compacts X) ↦
        (p.2 [], p.1))
        (((continuous_apply []).comp continuous_snd).prodMk continuous_fst)
    have h1 (u : List Bool) :
        IsOpen {p : Compacts X × (List Bool → Compacts X) | (p.2 u : Set X).Nonempty} := by
      have heq1 : {p : Compacts X × (List Bool → Compacts X) | (p.2 u : Set X).Nonempty} =
          (fun p : Compacts X × (List Bool → Compacts X) ↦ p.2 u) ⁻¹'
            vietorisLower (Set.univ : Set X) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_vietorisLower_iff, Set.inter_univ]
      rw [heq1]
      exact (isOpen_vietorisLower (X := X) isOpen_univ).preimage
        ((continuous_apply u).comp continuous_snd)
    have h2 (u : List Bool) : IsClosed {p : Compacts X × (List Bool → Compacts X) |
        (p.2 (u ++ [false]) : Set X) ⊆ p.2 u} :=
      isClosed_subset_compacts.preimage (f := fun p : Compacts X × (List Bool → Compacts X) ↦
        (p.2 (u ++ [false]), p.2 u))
        (((continuous_apply (u ++ [false])).comp continuous_snd).prodMk
          ((continuous_apply u).comp continuous_snd))
    have h3 (u : List Bool) : IsClosed {p : Compacts X × (List Bool → Compacts X) |
        (p.2 (u ++ [true]) : Set X) ⊆ p.2 u} :=
      isClosed_subset_compacts.preimage (f := fun p : Compacts X × (List Bool → Compacts X) ↦
        (p.2 (u ++ [true]), p.2 u))
        (((continuous_apply (u ++ [true])).comp continuous_snd).prodMk
          ((continuous_apply u).comp continuous_snd))
    have h4 (u : List Bool) : IsOpen {p : Compacts X × (List Bool → Compacts X) |
        Disjoint (p.2 (u ++ [false]) : Set X) (p.2 (u ++ [true]) : Set X)} :=
      isOpen_setOfPred_disjoint_coe.preimage
        (f := fun p : Compacts X × (List Bool → Compacts X) ↦
          (p.2 (u ++ [false]), p.2 (u ++ [true])))
        (((continuous_apply (u ++ [false])).comp continuous_snd).prodMk
          ((continuous_apply (u ++ [true])).comp continuous_snd))
    exact h0.measurableSet.inter (MeasurableSet.iInter fun u ↦
      ((((h1 u).measurableSet.inter (h2 u).measurableSet).inter (h3 u).measurableSet).inter
        (h4 u).measurableSet))
  have hE_an : AnalyticSet E := by
    borelize (Compacts X × (List Bool → Compacts X))
    exact hE_meas.analyticSet
  exact hE_an.image_of_continuous continuous_fst

/-! ### Explicit continuous reduction `IF_ω ≤_B U(2^ω)` via state-machine tree coding -/

private def stepCodeState : (List ℕ × ℕ × Bool) → Bool → (List ℕ × ℕ × Bool)
  | (acc, m, false), false => (acc, m + 1, false)
  | (acc, m, false), true => (acc, m, true)
  | (acc, m, true), _ => (acc ++ [m], 0, false)

private def reqFromState : (List ℕ × ℕ × Bool) → List ℕ
  | (acc, m, true) => acc ++ [m]
  | (acc, _, false) => acc

private def codeState (w : List Bool) : List ℕ × ℕ × Bool :=
  w.foldl stepCodeState ([], 0, false)

private def reqWord (w : List Bool) : List ℕ :=
  reqFromState (codeState w)

private lemma reqFromState_prefix_step (s : List ℕ × ℕ × Bool) (b : Bool) :
    reqFromState s <+: reqFromState (stepCodeState s b) := by
  rcases s with ⟨acc, m, hasOne⟩
  cases hasOne <;> cases b <;> simp [stepCodeState, reqFromState]

private lemma reqFromState_step_false (s : List ℕ × ℕ × Bool) :
    reqFromState (stepCodeState s false) = reqFromState s := by
  rcases s with ⟨acc, m, hasOne⟩
  cases hasOne <;> rfl

private lemma fst_prefix_step (s : List ℕ × ℕ × Bool) (b : Bool) :
    s.1 <+: (stepCodeState s b).1 := by
  rcases s with ⟨acc, m, hasOne⟩
  cases hasOne <;> cases b <;> simp [stepCodeState]

private lemma fst_prefix_reqFromState (s : List ℕ × ℕ × Bool) :
    s.1 <+: reqFromState s := by
  rcases s with ⟨acc, m, hasOne⟩
  cases hasOne <;> simp [reqFromState]

private lemma reqWord_prefix_append (w : List Bool) (b : Bool) :
    reqWord w <+: reqWord (w ++ [b]) := by
  simp only [reqWord, codeState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact reqFromState_prefix_step _ b

private lemma reqWord_prefix_of_prefix {u v : List Bool} (h : u <+: v) :
    reqWord u <+: reqWord v := by
  obtain ⟨r, rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r b ih =>
    rw [← List.append_assoc]
    exact ih.trans (reqWord_prefix_append (u ++ r) b)

private lemma reqWord_append_false (w : List Bool) :
    reqWord (w ++ [false]) = reqWord w := by
  simp only [reqWord, codeState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact reqFromState_step_false _

private lemma fst_codeState_prefix_of_le (y : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (codeState (Descriptive.seqPrefix y m)).1 <+: (codeState (Descriptive.seqPrefix y n)).1 := by
  obtain ⟨r, hr⟩ := Descriptive.seqPrefix_prefix_of_le y hmn
  rw [← hr]
  clear hr hmn
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r b ih =>
    rw [← List.append_assoc]
    refine ih.trans ?_
    simpa [codeState, List.foldl_append] using fst_prefix_step _ b

private lemma length_fst_codeState_succ2_of_true (y : ℕ → Bool) {n : ℕ} (hy : y n = true) :
    (codeState (Descriptive.seqPrefix y n)).1.length + 1 ≤
      (codeState (Descriptive.seqPrefix y (n + 2))).1.length := by
  have h1 : Descriptive.seqPrefix y (n + 1) = Descriptive.seqPrefix y n ++ [true] := by
    rw [Descriptive.seqPrefix_succ, hy]
  have h2 : Descriptive.seqPrefix y (n + 2) =
      Descriptive.seqPrefix y (n + 1) ++ [y (n + 1)] :=
    Descriptive.seqPrefix_succ y (n + 1)
  have hfold : codeState (Descriptive.seqPrefix y (n + 2)) =
      stepCodeState (stepCodeState (codeState (Descriptive.seqPrefix y n)) true) (y (n + 1)) := by
    simp [codeState, h2, h1, List.foldl_append]
  rw [hfold]
  rcases hs : codeState (Descriptive.seqPrefix y n) with ⟨acc, m, hasOne⟩
  cases hasOne <;> cases y (n + 1) <;> simp [stepCodeState]

private lemma fst_codeState_mem_of_mem_body {T : Descriptive.tree ℕ} {y : ℕ → Bool}
    (hy : ∀ n, reqWord (Descriptive.seqPrefix y n) ∈ T) (n : ℕ) :
    (codeState (Descriptive.seqPrefix y n)).1 ∈ T :=
  Descriptive.Tree.mem_of_prefix (fst_prefix_reqFromState _) (hy n)

private def codeTree (T : Descriptive.tree ℕ) : Descriptive.tree Bool where
  val := {w : List Bool | reqWord w ∈ T}
  property := fun w b hw ↦ Descriptive.Tree.mem_of_prefix (reqWord_prefix_append w b) hw

private lemma isPruned_codeTree (T : Descriptive.tree ℕ) :
    Descriptive.Tree.IsPruned (codeTree T) := by
  intro w hw
  refine ⟨false, ?_⟩
  change reqWord (w ++ [false]) ∈ T
  rw [reqWord_append_false]
  exact hw

private noncomputable def codeBody (T : Descriptive.tree ℕ) : Compacts (ℕ → Bool) :=
  ⟨PaperLib.SetTheory.Descriptive.body (codeTree T), Descriptive.Tree.isCompact_body (codeTree T)⟩

private lemma continuous_codeBody : Continuous codeBody := by
  rw [isTopologicalBasis_vietorisSplitBasis.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  have hU₀_open : IsOpen (codeBody ⁻¹' vietorisUpper U₀) := by
    have heq : codeBody ⁻¹' vietorisUpper U₀ =
        ⋃ n : ℕ, ⋂ v : {v : Fin n → Bool // ¬ wordCylinder (List.ofFn v) ⊆ U₀},
          {T : Descriptive.tree ℕ | reqWord (List.ofFn v.val) ∉ T} := by
      ext T
      simp only [Set.mem_preimage, mem_vietorisUpper_iff, codeBody, Compacts.coe_mk,
        Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, not_imp_not]
      constructor
      · intro hsub
        let F : ℕ → Set (ℕ → Bool) := fun n ↦
          U₀ᶜ ∩ ⋂ m ≤ n, ⋃ v : {v : Fin m → Bool // reqWord (List.ofFn v) ∈ T},
            wordCylinder (List.ofFn v.val)
        by_contra! hne_all
        have hF_nonempty : ∀ n : ℕ, (F n).Nonempty := by
          intro n
          obtain ⟨v, hvT, hv_sub⟩ := hne_all n
          obtain ⟨y, hy_cyl, hyU₀⟩ := Set.not_subset.mp hv_sub
          refine ⟨y, hyU₀, Set.mem_iInter₂.mpr fun m hm ↦ ?_⟩
          refine Set.mem_iUnion.mpr ⟨⟨fun i ↦ y i.val, ?_⟩, ?_⟩
          · have hpref : List.ofFn (fun i : Fin m ↦ y i.val) <+: List.ofFn v := by
              have hyw : y ∈ wordCylinder (List.ofFn v) := hy_cyl
              have hlen : m ≤ (List.ofFn v).length := by simpa using hm
              rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq] at hyw
              have : Descriptive.seqPrefix y m = List.ofFn (fun i : Fin m ↦ y i.val) := rfl
              rw [← this, ← hyw]
              simpa [List.length_ofFn] using Descriptive.seqPrefix_prefix_of_le y hm
            exact Descriptive.Tree.mem_of_prefix (reqWord_prefix_of_prefix hpref) hvT
          · change y ∈ wordCylinder (Descriptive.seqPrefix y m)
            exact Descriptive.self_mem_wordCylinder_seqPrefix y m
        have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
          hU₀.isClosed_compl.inter (isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
            isClosed_iUnion_of_finite fun v ↦ isClosed_wordCylinder (List.ofFn v.val))
        have hF_step : ∀ n : ℕ, F (n + 1) ⊆ F n := by
          intro n y hy
          exact ⟨hy.1, Set.mem_iInter₂.mpr fun m hm ↦ Set.mem_iInter₂.mp hy.2 m (by omega)⟩
        obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          F hF_step hF_nonempty (hF_closed 0).isCompact hF_closed
        have hy₀ : y ∈ U₀ᶜ := (Set.mem_iInter.mp hy 0).1
        have hy_body : y ∈ PaperLib.SetTheory.Descriptive.body (codeTree T) := by
          intro n
          have hmem := Set.mem_iInter₂.mp (Set.mem_iInter.mp hy n).2 n le_rfl
          rcases Set.mem_iUnion.mp hmem with ⟨⟨v, hvT⟩, hycyl⟩
          have heqv : Descriptive.seqPrefix y n = List.ofFn v := by
            have := Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hycyl
            simpa using this
          change reqWord (Descriptive.seqPrefix y n) ∈ T
          rwa [heqv]
        exact hy₀ (hsub hy_body)
      · rintro ⟨n, hn⟩ y hy
        have hyn : reqWord (Descriptive.seqPrefix y n) ∈ T := hy n
        let v : Fin n → Bool := fun i ↦ y i.val
        have hv : List.ofFn v = Descriptive.seqPrefix y n := rfl
        have hcyl : wordCylinder (List.ofFn v) ⊆ U₀ := hn v (hv ▸ hyn)
        exact hcyl (hv ▸ Descriptive.self_mem_wordCylinder_seqPrefix y n)
    rw [heq]
    refine isOpen_iUnion fun n ↦ isOpen_iInter_of_finite fun v ↦ ?_
    exact Descriptive.Tree.isOpen_compl_cylinder (reqWord (List.ofFn v.val))
  have hU_open : ∀ i : Fin k, IsOpen (codeBody ⁻¹' vietorisLower (U i)) := by
    intro i
    have heq : codeBody ⁻¹' vietorisLower (U i) =
        ⋃ v : {v : List Bool // wordCylinder v ⊆ U i},
          Descriptive.Tree.cylinder (reqWord v.val) := by
      ext T
      simp only [Set.mem_preimage, mem_vietorisLower_iff, codeBody, Compacts.coe_mk,
        Set.mem_iUnion, Descriptive.Tree.mem_cylinder_iff, Subtype.exists]
      constructor
      · rintro ⟨y, hy_body, hyU⟩
        obtain ⟨n, hn⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset (hU i) hyU
        refine ⟨Descriptive.seqPrefix y n, hn, hy_body n⟩
      · rintro ⟨v, hvU, hvT⟩
        have hv_code : v ∈ codeTree T := hvT
        have hpruned : Descriptive.Tree.IsPruned (Descriptive.Tree.subAt (codeTree T) v) :=
          (isPruned_codeTree T).subAt v
        obtain ⟨z, hz⟩ := hpruned.nonempty_body (by simpa using hv_code)
        rw [Descriptive.Tree.body_subAt] at hz
        exact ⟨prependWord v z, hz, hvU (prependWord_mem_wordCylinder v z)⟩
    rw [heq]
    exact isOpen_iUnion fun v ↦ Descriptive.Tree.isOpen_cylinder (reqWord v.val)
  have hpre : codeBody ⁻¹' vietorisBasicOpen U₀ U =
      (codeBody ⁻¹' vietorisUpper U₀) ∩ ⋂ i : Fin k, (codeBody ⁻¹' vietorisLower (U i)) := by
    ext T
    simp [mem_vietorisBasicOpen_iff]
  rw [hpre]
  exact hU₀_open.inter (isOpen_iInter_of_finite hU_open)

private def encodePrefix (α : ℕ → ℕ) (β : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => encodePrefix α β m ++ (List.replicate (α m) false ++ [true, β m])

private lemma length_encodePrefix_ge (α : ℕ → ℕ) (β : ℕ → Bool) (m : ℕ) :
    2 * m ≤ (encodePrefix α β m).length := by
  induction m with
  | zero => simp [encodePrefix]
  | succ m ih =>
    simp only [encodePrefix, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega

private lemma encodePrefix_prefix_of_le (α : ℕ → ℕ) (β : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    encodePrefix α β a <+: encodePrefix α β b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    refine ih.trans ?_
    rw [← add_assoc]
    exact List.prefix_append _ _

private lemma codeState_replicate_false (acc : List ℕ) (a : ℕ) :
    (List.replicate a false).foldl stepCodeState (acc, 0, false) = (acc, a, false) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    rfl

private lemma codeState_encodePrefix (α : ℕ → ℕ) (β : ℕ → Bool) (m : ℕ) :
    codeState (encodePrefix α β m) = (Descriptive.seqPrefix α m, 0, false) := by
  induction m with
  | zero => simp [codeState, encodePrefix, Descriptive.seqPrefix_zero]
  | succ m ih =>
    simp only [codeState, encodePrefix, List.foldl_append] at ih ⊢
    rw [ih, codeState_replicate_false]
    simp [stepCodeState, Descriptive.seqPrefix_succ]

private def encodeBranch (α : ℕ → ℕ) (β : ℕ → Bool) (n : ℕ) : Bool :=
  (encodePrefix α β (n + 1))[n]'(by
    have := length_encodePrefix_ge α β (n + 1)
    omega)

private lemma seqPrefix_encodeBranch_length (α : ℕ → ℕ) (β : ℕ → Bool) (m : ℕ) :
    Descriptive.seqPrefix (encodeBranch α β) (encodePrefix α β m).length = encodePrefix α β m := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix]
  simp only [encodeBranch]
  rcases le_or_gt m (i + 1) with hle | hgt
  · exact ((encodePrefix_prefix_of_le α β hle).getElem _).symm
  · exact (encodePrefix_prefix_of_le α β hgt.le).getElem _

private lemma encodeBranch_mem_codeTree_body {T : Descriptive.tree ℕ} {α : ℕ → ℕ}
    (hα : α ∈ PaperLib.SetTheory.Descriptive.body T) (β : ℕ → Bool) :
    encodeBranch α β ∈ PaperLib.SetTheory.Descriptive.body (codeTree T) := by
  intro n
  have hle : n ≤ (encodePrefix α β (n + 1)).length := by
    have := length_encodePrefix_ge α β (n + 1)
    omega
  have hpref : Descriptive.seqPrefix (encodeBranch α β) n <+: encodePrefix α β (n + 1) := by
    rw [← seqPrefix_encodeBranch_length α β (n + 1)]
    exact Descriptive.seqPrefix_prefix_of_le (encodeBranch α β) hle
  have hreq : reqWord (encodePrefix α β (n + 1)) = Descriptive.seqPrefix α (n + 1) := by
    simp [reqWord, codeState_encodePrefix, reqFromState]
  change reqWord (Descriptive.seqPrefix (encodeBranch α β) n) ∈ T
  exact Descriptive.Tree.mem_of_prefix
    ((reqWord_prefix_of_prefix hpref).trans (hreq ▸ List.prefix_refl _)) (hα (n + 1))

private lemma encodeBranch_injective (α : ℕ → ℕ) :
    Injective (fun β : ℕ → Bool ↦ encodeBranch α β) := by
  intro β₁ β₂ h
  funext k
  have hind : ∀ n : ℕ, (∀ i < n, β₁ i = β₂ i) ∧ encodePrefix α β₁ n = encodePrefix α β₂ n := by
    intro n
    induction n with
    | zero => exact ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, rfl⟩
    | succ n ih =>
      rcases ih with ⟨ihβ, ihpre⟩
      let idx := (encodePrefix α β₁ n).length + α n + 1
      have hidx1 : idx < (encodePrefix α β₁ (n + 1)).length := by
        simp [idx, encodePrefix]
        omega
      have hidx2 : idx < (encodePrefix α β₂ (n + 1)).length := by
        simp [idx, encodePrefix, ihpre]
        omega
      have heq_idx : encodeBranch α β₁ idx = encodeBranch α β₂ idx := congrFun h idx
      have hget1 : encodeBranch α β₁ idx = (encodePrefix α β₁ (n + 1))[idx]'hidx1 := by
        have h1 := Descriptive.getElem_seqPrefix (encodeBranch α β₁)
          (encodePrefix α β₁ (n + 1)).length idx (by simpa using hidx1)
        simp only [seqPrefix_encodeBranch_length] at h1
        exact h1.symm
      have hget2 : encodeBranch α β₂ idx = (encodePrefix α β₂ (n + 1))[idx]'hidx2 := by
        have h2 := Descriptive.getElem_seqPrefix (encodeBranch α β₂)
          (encodePrefix α β₂ (n + 1)).length idx (by simpa using hidx2)
        simp only [seqPrefix_encodeBranch_length] at h2
        exact h2.symm
      have hb1 : (encodePrefix α β₁ (n + 1))[idx]'hidx1 = β₁ n := by
        have heq : encodePrefix α β₁ (n + 1) =
            (encodePrefix α β₁ n ++ List.replicate (α n) false) ++ [true, β₁ n] := by
          simp [encodePrefix, List.append_assoc]
        have hlen : (encodePrefix α β₁ n ++ List.replicate (α n) false).length ≤ idx := by
          simp [idx]
        have hi1 : idx - ((encodePrefix α β₁ n).length + α n) = 1 := by simp [idx]
        have hget := (List.getElem_of_eq heq hidx1).trans (List.getElem_append_right hlen)
        simpa [hi1] using hget
      have hb2 : (encodePrefix α β₂ (n + 1))[idx]'hidx2 = β₂ n := by
        have heq : encodePrefix α β₂ (n + 1) =
            (encodePrefix α β₂ n ++ List.replicate (α n) false) ++ [true, β₂ n] := by
          simp [encodePrefix, List.append_assoc]
        have hlen : (encodePrefix α β₂ n ++ List.replicate (α n) false).length ≤ idx := by
          simp [idx, ihpre]
        have hi2 : idx - ((encodePrefix α β₂ n).length + α n) = 1 := by simp [idx, ihpre]
        have hget := (List.getElem_of_eq heq hidx2).trans (List.getElem_append_right hlen)
        simpa [hi2] using hget
      have hbn : β₁ n = β₂ n :=
        hb1.symm.trans (hget1.symm.trans (heq_idx.trans (hget2.trans hb2)))
      have hall : ∀ i < n + 1, β₁ i = β₂ i := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ihβ i hlt
        · exact hbn
      refine ⟨hall, ?_⟩
      simp only [encodePrefix, ihpre, hbn]
  exact (hind (k + 1)).1 k (Nat.lt_succ_self k)

private lemma codeBody_mem_uncountable_iff (T : Descriptive.tree ℕ) :
    codeBody T ∈ uncountable (ℕ → Bool) ↔ T ∈ Descriptive.Tree.illFoundedSet ℕ := by
  rw [mem_uncountable_iff, Descriptive.Tree.mem_illFoundedSet_iff_nonempty_body]
  constructor
  · intro hunc
    let evFalse : Set (ℕ → Bool) := {y : ℕ → Bool | ∃ N : ℕ, ∀ i ≥ N, y i = false}
    have hcnt_evFalse : evFalse.Countable := by
      have heq : evFalse = ⋃ N : ℕ, ⋃ w : List Bool,
          {y : ℕ → Bool | y = fun i ↦ if hi : i < N then w.getD i false else false} := by
        ext y
        simp only [evFalse, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨N, hN⟩
          refine ⟨N, Descriptive.seqPrefix y N, funext fun i ↦ ?_⟩
          by_cases hi : i < N
          · simp [hi, List.getD_eq_getElem?_getD,
              Descriptive.getElem_seqPrefix y N i (by simpa using hi)]
          · simp [hi, hN i (Nat.le_of_not_lt hi)]
        · rintro ⟨N, w, rfl⟩
          exact ⟨N, fun i hi ↦ by simp [Nat.not_lt.mpr hi]⟩
      rw [heq]
      exact Set.countable_iUnion fun N ↦ Set.countable_iUnion fun w ↦ Set.countable_singleton _
    have hdiff : ((codeBody T : Set (ℕ → Bool)) \ evFalse).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hunc (hcnt_evFalse.mono hempty)
    rcases hdiff with ⟨y, hy_body, hy_not_ev⟩
    simp only [evFalse, Set.mem_ofPred_eq, not_exists, not_forall] at hy_not_ev
    have hstep_inf : ∀ k : ℕ, ∃ n : ℕ, k ≤ (codeState (Descriptive.seqPrefix y n)).1.length := by
      intro k
      induction k with
      | zero => exact ⟨0, by omega⟩
      | succ k ih =>
        obtain ⟨n₀, hn₀⟩ := ih
        obtain ⟨m, hm_ge, hm_true⟩ := hy_not_ev n₀
        refine ⟨m + 2, ?_⟩
        have hm1 : (codeState (Descriptive.seqPrefix y m)).1.length + 1 ≤
            (codeState (Descriptive.seqPrefix y (m + 2))).1.length :=
          length_fst_codeState_succ2_of_true y (Bool.eq_true_of_not_eq_false hm_true)
        have hmono : (codeState (Descriptive.seqPrefix y n₀)).1.length ≤
            (codeState (Descriptive.seqPrefix y m)).1.length :=
          (fst_codeState_prefix_of_le y hm_ge).length_le
        omega
    choose witness hwitness using hstep_inf
    let α : ℕ → ℕ := fun k ↦
      (codeState (Descriptive.seqPrefix y (witness (k + 1)))).1[k]'(by
        have := hwitness (k + 1)
        omega)
    refine ⟨α, fun n ↦ ?_⟩
    have hpre :
        Descriptive.seqPrefix α n <+: (codeState (Descriptive.seqPrefix y (witness n))).1 := by
      refine List.prefix_iff_eq_take.mpr ?_
      refine List.ext_getElem (by
        have := hwitness n
        simp [this]) fun i hi _ ↦ ?_
      simp only [Descriptive.length_seqPrefix] at hi
      simp only [Descriptive.getElem_seqPrefix, List.getElem_take, α]
      have hmax : witness (i + 1) ≤ witness n ∨ witness n ≤ witness (i + 1) := le_total _ _
      rcases hmax with hle | hge
      · exact (fst_codeState_prefix_of_le y hle).getElem _
      · exact ((fst_codeState_prefix_of_le y hge).getElem _).symm
    exact Descriptive.Tree.mem_of_prefix hpre (fst_codeState_mem_of_mem_body hy_body (witness n))
  · rintro ⟨α, hα⟩ hcnt
    have hrng : Set.range (encodeBranch α) ⊆ (codeBody T : Set (ℕ → Bool)) := by
      rintro _ ⟨β, rfl⟩
      exact encodeBranch_mem_codeTree_body hα β
    have hcnt_rng : (Set.range (encodeBranch α)).Countable := hcnt.mono hrng
    have : Countable (Set.range (encodeBranch α)) := hcnt_rng.to_subtype
    exact not_countable_cantor (Function.Injective.countable
      (f := fun β ↦ (⟨encodeBranch α β, ⟨β, rfl⟩⟩ : Set.range (encodeBranch α)))
      fun β₁ β₂ h ↦ encodeBranch_injective α (congrArg Subtype.val h))

/-- For every uncountable Polish space `X`, `Compacts.uncountable X` is
$\boldsymbol{\Sigma}^1_1$-hard in `Compacts X`. -/
theorem isAnalyticHard_uncountable (X : Type*) [TopologicalSpace X] [PolishSpace X]
    (hunc : ¬ (Set.univ : Set X).Countable) :
    Descriptive.IsAnalyticHard (uncountable X) := by
  have hhard_cantor : Descriptive.IsAnalyticHard (uncountable (ℕ → Bool)) := by
    refine
      Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat.isAnalyticHard.of_borelReducible ?_
    borelize ↥(Descriptive.tree ℕ) (Compacts (ℕ → Bool))
    exact Set.BorelReducible.of_continuous continuous_codeBody (by
      ext T
      exact (codeBody_mem_uncountable_iff T).symm)
  obtain ⟨j, -, hjcont, hjinj⟩ :=
    isClosed_univ.exists_nat_bool_injection_of_not_countable hunc
  refine hhard_cantor.of_borelReducible ?_
  borelize (Compacts (ℕ → Bool)) (Compacts X)
  refine Set.BorelReducible.of_continuous (f := Compacts.map j hjcont)
    hjcont.compacts_map ?_
  ext K
  simp only [Set.mem_preimage, mem_uncountable_iff, Compacts.coe_map]
  exact not_congr
    ⟨fun h ↦ h.image j, fun h ↦ (h.preimage hjinj).mono (Set.subset_preimage_image j _)⟩

/-- For every uncountable Polish space `X`, `Compacts.uncountable X` (`{K ∈ K(X) | K uncountable}`)
is $\boldsymbol{\Sigma}^1_1$-complete in `Compacts X`. -/
theorem isAnalyticComplete_uncountable (X : Type*) [TopologicalSpace X] [PolishSpace X]
    (hunc : ¬ (Set.univ : Set X).Countable) :
    Descriptive.IsAnalyticComplete (uncountable X) :=
  ⟨analyticSet_uncountable X, isAnalyticHard_uncountable X hunc⟩

end UncountableCompactsComplete

end TopologicalSpace.Compacts

section Witnesses

/-- Domain-authentic positive witness: `illFoundedSet ℕ` is non-Borel in `Descriptive.tree ℕ`. -/
theorem Descriptive.not_measurableSet_illFoundedSet_nat :
    ¬ @MeasurableSet (Descriptive.tree ℕ) (borel (Descriptive.tree ℕ))
      (Descriptive.Tree.illFoundedSet ℕ) :=
  Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat.isAnalyticHard.not_borel

/-- Domain-authentic positive witness: `Compacts.uncountable ℝ` is $\boldsymbol{\Sigma}^1_1$-
complete in `Compacts ℝ`. -/
theorem TopologicalSpace.Compacts.isAnalyticComplete_uncountable_real :
    Descriptive.IsAnalyticComplete (TopologicalSpace.Compacts.uncountable ℝ) :=
  TopologicalSpace.Compacts.isAnalyticComplete_uncountable ℝ Cardinal.not_countable_real

/-- Domain-authentic negative witness: the Borel set `Set.univ : Set (Descriptive.tree ℕ)` is
not $\boldsymbol{\Sigma}^1_1$-hard. -/
theorem Descriptive.not_isAnalyticHard_univ_nat :
    ¬ Descriptive.IsAnalyticHard (Set.univ : Set (Descriptive.tree ℕ)) := fun h ↦
  h.not_borel MeasurableSet.univ

end Witnesses
