module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Free Ideals, Almost Disjoint Families, and Ideal Convergence

Foundational theory of free ideals on infinite sets, coideals, dual filters, maximal free
ideals and associated free ultrafilters, canonical free ideals on $\mathbb{N}$ (Fréchet, summable,
and upper-density-zero ideals), $\mathcal{I}$-almost disjoint families and Cantor-tree continuum
almost disjoint families, and $\mathcal{I}$-convergence with maximal-ideal limits.

## Main declarations

- `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal`, `PaperLib.SetTheory.CantorIdeal.coideal`,
  `PaperLib.SetTheory.CantorIdeal.idealDualFilter`,
  `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal.dualFilter`,
  `PaperLib.SetTheory.CantorIdeal.isFreeIdeal_iInter`,
  `PaperLib.SetTheory.CantorIdeal.isFreeIdeal_sInter`.
- `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal`,
  `PaperLib.SetTheory.CantorIdeal.isMaximalFreeIdeal_iff_mem_or_compl_mem`,
  `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal.exists_subset_isMaximalFreeIdeal`,
  `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal.exists_subset_isMaximalFreeIdeal_compl_mem`,
  `PaperLib.SetTheory.CantorIdeal.exists_isMaximalFreeIdeal`,
  `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal.ultrafilter`.
- `PaperLib.SetTheory.CantorIdeal.frechetIdeal`, `PaperLib.SetTheory.CantorIdeal.summableIdeal`,
  `PaperLib.SetTheory.CantorIdeal.upperDensityZeroIdeal`,
  `PaperLib.SetTheory.CantorIdeal.isFreeIdeal_frechetIdeal`,
  `PaperLib.SetTheory.CantorIdeal.isFreeIdeal_summableIdeal`,
  `PaperLib.SetTheory.CantorIdeal.isFreeIdeal_upperDensityZeroIdeal`.
- `PaperLib.SetTheory.CantorIdeal.IsIdealAD`, `PaperLib.SetTheory.CantorIdeal.IsMaximalIdealAD`,
  `PaperLib.SetTheory.CantorIdeal.IsMaximalIdealAD.exists_inter_notMem`,
  `PaperLib.SetTheory.CantorIdeal.IsIdealAD.exists_subset_isMaximalIdealAD`,
  `PaperLib.SetTheory.CantorIdeal.IsIdealAD.exists_subset_isMaximalIdealAD_card_continuum`,
  `PaperLib.SetTheory.CantorIdeal.cantorBranchSet`,
  `PaperLib.SetTheory.CantorIdeal.exists_card_continuum_isIdealAD_frechetIdeal`.
- `PaperLib.SetTheory.CantorIdeal.TendstoIdeal`,
  `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal.tendstoIdeal_iff_tendsto_dualFilter`,
  `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal.existsUnique_tendstoIdeal_of_bdd`,
  `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal.idealLim`.

## References

* Rafał Filipów, Jacek Tryba, *Densities for sets of natural numbers vanishing on a given
  family*, arXiv:2309.00982 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SetTheory.CantorIdeal

section FreeIdeal

/-- A family $\mathcal{I} \subseteq \mathcal{P}(\alpha)$ is a *free ideal* on $\alpha$ if it is
closed under binary unions and subsets, contains every finite subset, and omits $\alpha$. -/
@[expose] def IsFreeIdeal {α : Type*} (ℐ : Set (Set α)) : Prop :=
  (∀ ⦃A B : Set α⦄, A ∈ ℐ → B ∈ ℐ → A ∪ B ∈ ℐ) ∧
    (∀ ⦃A B : Set α⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) ∧
    (∀ ⦃F : Set α⦄, F.Finite → F ∈ ℐ) ∧
    Set.univ ∉ ℐ

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal`. -/
lemma isFreeIdeal_def {α : Type*} (ℐ : Set (Set α)) :
    IsFreeIdeal ℐ =
      ((∀ ⦃A B : Set α⦄, A ∈ ℐ → B ∈ ℐ → A ∪ B ∈ ℐ) ∧
        (∀ ⦃A B : Set α⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) ∧
        (∀ ⦃F : Set α⦄, F.Finite → F ∈ ℐ) ∧
        Set.univ ∉ ℐ) := by rfl

/-- Logical characterization of `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal`. -/
@[grind =]
theorem isFreeIdeal_iff {α : Type*} {ℐ : Set (Set α)} :
    IsFreeIdeal ℐ ↔
      (∀ ⦃A B : Set α⦄, A ∈ ℐ → B ∈ ℐ → A ∪ B ∈ ℐ) ∧
        (∀ ⦃A B : Set α⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ) ∧
        (∀ ⦃F : Set α⦄, F.Finite → F ∈ ℐ) ∧
        Set.univ ∉ ℐ := by rfl

/-- A free ideal is closed under binary unions. -/
theorem IsFreeIdeal.union_mem {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) {A B : Set α}
    (hA : A ∈ ℐ) (hB : B ∈ ℐ) : A ∪ B ∈ ℐ := hℐ.1 hA hB

/-- A free ideal is downward closed under set inclusion. -/
theorem IsFreeIdeal.subset_mem {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) {A B : Set α}
    (hAB : A ⊆ B) (hB : B ∈ ℐ) : A ∈ ℐ := hℐ.2.1 hAB hB

/-- Every finite subset belongs to a free ideal. -/
theorem IsFreeIdeal.finite_mem {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) {F : Set α}
    (hF : F.Finite) : F ∈ ℐ := hℐ.2.2.1 hF

/-- The ambient set `Set.univ` never belongs to a free ideal. -/
theorem IsFreeIdeal.univ_notMem {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) :
    Set.univ ∉ ℐ := hℐ.2.2.2

/-- The empty set belongs to every free ideal. -/
theorem IsFreeIdeal.empty_mem {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) : ∅ ∈ ℐ :=
  hℐ.finite_mem Set.finite_empty

/-- Every singleton subset belongs to a free ideal. -/
theorem IsFreeIdeal.singleton_mem {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) (a : α) :
    {a} ∈ ℐ := hℐ.finite_mem (Set.finite_singleton a)

/-- A free ideal is closed under finite indexed unions over a `Finset`. -/
theorem IsFreeIdeal.biUnion_finset_mem {α ι : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ)
    {s : Finset ι} {f : ι → Set α} (hf : ∀ i ∈ s, f i ∈ ℐ) : (⋃ i ∈ s, f i) ∈ ℐ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hℐ.empty_mem
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hℐ.union_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any type admitting a free ideal is infinite. -/
theorem IsFreeIdeal.infinite {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) : Infinite α := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact hℐ.univ_notMem (hℐ.finite_mem Set.finite_univ)

/-- Every subset outside a free ideal is infinite. -/
theorem IsFreeIdeal.infinite_of_notMem {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ)
    {A : Set α} (hA : A ∉ ℐ) : A.Infinite :=
  fun hfin ↦ hA (hℐ.finite_mem hfin)

/-- The intersection of a nonempty indexed family of free ideals is a free ideal. -/
theorem isFreeIdeal_iInter {α ι : Type*} [Nonempty ι] {ℐ : ι → Set (Set α)}
    (hℐ : ∀ i, IsFreeIdeal (ℐ i)) : IsFreeIdeal (⋂ i, ℐ i) := by
  refine ⟨fun A B hA hB ↦ Set.mem_iInter.mpr fun i ↦
      (hℐ i).union_mem (Set.mem_iInter.mp hA i) (Set.mem_iInter.mp hB i),
    fun A B hAB hB ↦
      Set.mem_iInter.mpr fun i ↦ (hℐ i).subset_mem hAB (Set.mem_iInter.mp hB i),
    fun F hF ↦ Set.mem_iInter.mpr fun i ↦ (hℐ i).finite_mem hF, fun huniv ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (hℐ i₀).univ_notMem (Set.mem_iInter.mp huniv i₀)

/-- The intersection of a nonempty set of free ideals is a free ideal. -/
theorem isFreeIdeal_sInter {α : Type*} {ℱ : Set (Set (Set α))} (hℱ_ne : ℱ.Nonempty)
    (hℱ : ∀ ℐ ∈ ℱ, IsFreeIdeal ℐ) : IsFreeIdeal (⋂₀ ℱ) := by
  refine ⟨fun A B hA hB ℐ hℐ ↦ (hℱ ℐ hℐ).union_mem (hA ℐ hℐ) (hB ℐ hℐ),
    fun A B hAB hB ℐ hℐ ↦ (hℱ ℐ hℐ).subset_mem hAB (hB ℐ hℐ),
    fun F hF ℐ hℐ ↦ (hℱ ℐ hℐ).finite_mem hF, fun huniv ↦ ?_⟩
  obtain ⟨ℐ₀, hℐ₀⟩ := hℱ_ne
  exact (hℱ ℐ₀ hℐ₀).univ_notMem (huniv ℐ₀ hℐ₀)

/-- The *coideal* $\mathcal{I}^+ = \{A \subseteq \alpha : A \notin \mathcal{I}\}$ of
$\mathcal{I}$-positive subsets of $\alpha$. -/
@[expose] def coideal {α : Type*} (ℐ : Set (Set α)) : Set (Set α) := {A | A ∉ ℐ}

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.coideal`. -/
lemma coideal_def {α : Type*} (ℐ : Set (Set α)) : coideal ℐ = {A | A ∉ ℐ} := by rfl

/-- Membership in `PaperLib.SetTheory.CantorIdeal.coideal ℐ` is non-membership in `ℐ`. -/
@[simp, grind =]
theorem mem_coideal_iff {α : Type*} {ℐ : Set (Set α)} {A : Set α} : A ∈ coideal ℐ ↔ A ∉ ℐ := by rfl

/-- The set-theoretic *dual filter carrier* $\{A \subseteq \alpha : A^c \in \mathcal{I}\}$. -/
@[expose] def idealDualFilter {α : Type*} (ℐ : Set (Set α)) : Set (Set α) := {A | Aᶜ ∈ ℐ}

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.idealDualFilter`. -/
lemma idealDualFilter_def {α : Type*} (ℐ : Set (Set α)) : idealDualFilter ℐ = {A | Aᶜ ∈ ℐ} := by rfl

/-- A set belongs to `PaperLib.SetTheory.CantorIdeal.idealDualFilter ℐ` if and only if its
complement lies in `ℐ`. -/
@[simp, grind =]
theorem mem_idealDualFilter_iff {α : Type*} {ℐ : Set (Set α)} {A : Set α} :
    A ∈ idealDualFilter ℐ ↔ Aᶜ ∈ ℐ := by rfl

/-- The bundled `Filter α` dual to a free ideal $\mathcal{I}$, with carrier `idealDualFilter ℐ`. -/
@[expose] def IsFreeIdeal.dualFilter {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) :
    Filter α where
  sets := idealDualFilter ℐ
  univ_sets := by simpa [idealDualFilter_def] using hℐ.empty_mem
  sets_of_superset hA hAB := hℐ.subset_mem (Set.compl_subset_compl.mpr hAB) hA
  inter_sets {A B} hA hB := by
    change (A ∩ B)ᶜ ∈ ℐ
    rw [Set.compl_inter]
    exact hℐ.union_mem hA hB

/-- The underlying set family of `hℐ.dualFilter` is `idealDualFilter ℐ`. -/
lemma IsFreeIdeal.dualFilter_sets {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) :
    hℐ.dualFilter.sets = idealDualFilter ℐ := by rfl

/-- Membership in the bundled dual filter `hℐ.dualFilter` is membership of the complement in `ℐ`. -/
@[simp, grind =]
theorem mem_dualFilter_iff {α : Type*} {ℐ : Set (Set α)} {hℐ : IsFreeIdeal ℐ} {A : Set α} :
    A ∈ hℐ.dualFilter ↔ Aᶜ ∈ ℐ := by rfl

/-- The dual filter of any free ideal is nontrivial (`Filter.NeBot`). -/
theorem IsFreeIdeal.dualFilter_neBot {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) :
    hℐ.dualFilter.NeBot :=
  ⟨fun hbot ↦ hℐ.univ_notMem
    (by simpa [mem_dualFilter_iff] using Filter.empty_mem_iff_bot.mpr hbot)⟩

/-- Because a free ideal contains all finite sets, its dual filter refines `Filter.cofinite`. -/
theorem IsFreeIdeal.le_cofinite_dualFilter {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) :
    hℐ.dualFilter ≤ Filter.cofinite :=
  fun _ hA ↦ hℐ.finite_mem hA

/-- Intersecting an $\mathcal{I}$-positive set with a set in `idealDualFilter ℐ` yields an
$\mathcal{I}$-positive set. -/
theorem IsFreeIdeal.inter_notMem_of_mem_idealDualFilter {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) {A B : Set α} (hA : A ∉ ℐ) (hB : B ∈ idealDualFilter ℐ) :
    A ∩ B ∉ ℐ := fun hAB ↦
  hA (hℐ.subset_mem (fun x hx ↦ (Classical.em (x ∈ B)).imp (⟨hx, ·⟩) id) (hℐ.union_mem hAB hB))

/-- A family $\mathcal{I} \subseteq \mathcal{P}(\alpha)$ is a *maximal free ideal* if it is a free
ideal and admits no proper free-ideal extension. -/
@[expose] def IsMaximalFreeIdeal {α : Type*} (ℐ : Set (Set α)) : Prop :=
  IsFreeIdeal ℐ ∧ ∀ ⦃𝒥 : Set (Set α)⦄, IsFreeIdeal 𝒥 → ℐ ⊆ 𝒥 → ℐ = 𝒥

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal`. -/
lemma isMaximalFreeIdeal_def {α : Type*} (ℐ : Set (Set α)) :
    IsMaximalFreeIdeal ℐ =
      (IsFreeIdeal ℐ ∧ ∀ ⦃𝒥 : Set (Set α)⦄, IsFreeIdeal 𝒥 → ℐ ⊆ 𝒥 → ℐ = 𝒥) := by rfl

/-- Logical characterization of `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal`. -/
@[grind =]
theorem isMaximalFreeIdeal_iff {α : Type*} {ℐ : Set (Set α)} :
    IsMaximalFreeIdeal ℐ ↔
      IsFreeIdeal ℐ ∧ ∀ ⦃𝒥 : Set (Set α)⦄, IsFreeIdeal 𝒥 → ℐ ⊆ 𝒥 → ℐ = 𝒥 := by rfl

/-- Every maximal free ideal is a free ideal. -/
theorem IsMaximalFreeIdeal.isFreeIdeal {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) : IsFreeIdeal ℐ := hℐ.1

/-- Any free ideal containing a maximal free ideal $\mathcal{I}$ equals $\mathcal{I}$. -/
theorem IsMaximalFreeIdeal.eq_of_subset {α : Type*} {ℐ 𝒥 : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) (h𝒥 : IsFreeIdeal 𝒥) (hsub : ℐ ⊆ 𝒥) : ℐ = 𝒥 :=
  hℐ.2 h𝒥 hsub

private lemma isFreeIdeal_adjoinCompl_of_notMem {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) {B : Set α} (hB : B ∉ ℐ) :
    IsFreeIdeal {X : Set α | ∃ I ∈ ℐ, X ⊆ I ∪ Bᶜ} ∧
      ℐ ⊆ {X : Set α | ∃ I ∈ ℐ, X ⊆ I ∪ Bᶜ} ∧
      Bᶜ ∈ {X : Set α | ∃ I ∈ ℐ, X ⊆ I ∪ Bᶜ} := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun I hI ↦ ⟨I, hI, Set.subset_union_left⟩,
    ⟨∅, hℐ.empty_mem, Set.subset_union_right⟩⟩
  · rintro X₁ X₂ ⟨I₁, hI₁, hsub₁⟩ ⟨I₂, hI₂, hsub₂⟩
    refine ⟨I₁ ∪ I₂, hℐ.union_mem hI₁ hI₂, fun x hx ↦ ?_⟩
    rcases hx with hx₁ | hx₂
    · exact (hsub₁ hx₁).imp Or.inl id
    · exact (hsub₂ hx₂).imp Or.inr id
  · rintro X₁ X₂ hX₁₂ ⟨I, hI, hsub⟩
    exact ⟨I, hI, hX₁₂.trans hsub⟩
  · exact fun F hF ↦ ⟨F, hℐ.finite_mem hF, Set.subset_union_left⟩
  · rintro ⟨I, hI, huniv⟩
    refine hB (hℐ.subset_mem (fun x hxB ↦ ?_) hI)
    exact (huniv (Set.mem_univ x)).resolve_right fun hxBc ↦ hxBc hxB

/-- A free ideal $\mathcal{I}$ on $\alpha$ is maximal if and only if for every $A \subseteq \alpha$,
either $A \in \mathcal{I}$ or $A^c \in \mathcal{I}$. -/
theorem isMaximalFreeIdeal_iff_mem_or_compl_mem {α : Type*} {ℐ : Set (Set α)} :
    IsMaximalFreeIdeal ℐ ↔ IsFreeIdeal ℐ ∧ ∀ A : Set α, A ∈ ℐ ∨ Aᶜ ∈ ℐ := by
  constructor
  · intro hmax
    refine ⟨hmax.isFreeIdeal, fun A ↦ ?_⟩
    by_contra! h
    obtain ⟨h𝒥, hsub, hAc_mem⟩ := isFreeIdeal_adjoinCompl_of_notMem hmax.isFreeIdeal h.1
    rw [← hmax.eq_of_subset h𝒥 hsub] at hAc_mem
    exact h.2 hAc_mem
  · rintro ⟨hℐ, hor⟩
    refine ⟨hℐ, fun 𝒥 h𝒥 hsub ↦ Set.Subset.antisymm hsub fun X hX ↦ ?_⟩
    rcases hor X with hXℐ | hXcℐ
    · exact hXℐ
    · exact False.elim (h𝒥.univ_notMem
        (by simpa [Set.union_compl_self] using h𝒥.union_mem hX (hsub hXcℐ)))

/-- Partition dichotomy for a maximal free ideal: every subset or its complement lies in
$\mathcal{I}$. -/
theorem IsMaximalFreeIdeal.mem_or_compl_mem {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) (A : Set α) : A ∈ ℐ ∨ Aᶜ ∈ ℐ :=
  (isMaximalFreeIdeal_iff_mem_or_compl_mem.mp hℐ).2 A

/-- For a maximal free ideal $\mathcal{I}$, $A^c \in \mathcal{I}$ if and only if $A \notin
\mathcal{I}$. -/
theorem IsMaximalFreeIdeal.compl_mem_iff_notMem {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) {A : Set α} : Aᶜ ∈ ℐ ↔ A ∉ ℐ :=
  ⟨fun hAc hA ↦ hℐ.isFreeIdeal.univ_notMem
    (by simpa [Set.union_compl_self] using hℐ.isFreeIdeal.union_mem hA hAc),
    fun hA ↦ (hℐ.mem_or_compl_mem A).resolve_left hA⟩

/-- For a maximal free ideal, the coideal $\mathcal{I}^+$ coincides with `idealDualFilter ℐ`. -/
theorem IsMaximalFreeIdeal.coideal_eq_idealDualFilter {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) : coideal ℐ = idealDualFilter ℐ := by
  ext A
  simp [hℐ.compl_mem_iff_notMem]

/-- If a free ideal $\mathcal{I}$ satisfies $\mathcal{I}^+ = \mathcal{I}^*$, then $\mathcal{I}$ is a
maximal free ideal. -/
theorem IsFreeIdeal.isMaximalFreeIdeal_of_coideal_eq_idealDualFilter {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) (heq : coideal ℐ = idealDualFilter ℐ) : IsMaximalFreeIdeal ℐ := by
  rw [isMaximalFreeIdeal_iff_mem_or_compl_mem]
  refine ⟨hℐ, fun A ↦ by_contra fun h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := not_or.mp h
  have hA : A ∈ idealDualFilter ℐ := heq ▸ mem_coideal_iff.mpr h1
  exact h2 (mem_idealDualFilter_iff.mp hA)

/-- A free ideal $\mathcal{I}$ is maximal if and only if $\mathcal{I}^+ = \mathcal{I}^*$. -/
theorem IsFreeIdeal.isMaximalFreeIdeal_iff_coideal_eq_idealDualFilter {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) : IsMaximalFreeIdeal ℐ ↔ coideal ℐ = idealDualFilter ℐ :=
  ⟨IsMaximalFreeIdeal.coideal_eq_idealDualFilter,
    hℐ.isMaximalFreeIdeal_of_coideal_eq_idealDualFilter⟩

/-- Every free ideal can be extended to a maximal free ideal by Zorn's lemma. -/
theorem IsFreeIdeal.exists_subset_isMaximalFreeIdeal {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) : ∃ 𝒥 : Set (Set α), IsMaximalFreeIdeal 𝒥 ∧ ℐ ⊆ 𝒥 := by
  have hzorn : ∀ 𝒞 ⊆ {𝒥 : Set (Set α) | IsFreeIdeal 𝒥},
      IsChain (· ⊆ ·) 𝒞 → 𝒞.Nonempty →
      ∃ ub ∈ {𝒥 : Set (Set α) | IsFreeIdeal 𝒥}, ∀ s ∈ 𝒞, s ⊆ ub := by
    intro 𝒞 h𝒞 hchain h𝒞_ne
    refine ⟨⋃₀ 𝒞, ⟨?_, ?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro A B ⟨𝒥₁, h𝒥₁, hA⟩ ⟨𝒥₂, h𝒥₂, hB⟩
      rcases hchain.total h𝒥₁ h𝒥₂ with h12 | h21
      · exact ⟨𝒥₂, h𝒥₂, (h𝒞 h𝒥₂).union_mem (h12 hA) hB⟩
      · exact ⟨𝒥₁, h𝒥₁, (h𝒞 h𝒥₁).union_mem hA (h21 hB)⟩
    · rintro A B hAB ⟨𝒥, h𝒥, hB⟩
      exact ⟨𝒥, h𝒥, (h𝒞 h𝒥).subset_mem hAB hB⟩
    · intro F hF
      obtain ⟨𝒥₀, h𝒥₀⟩ := h𝒞_ne
      exact ⟨𝒥₀, h𝒥₀, (h𝒞 h𝒥₀).finite_mem hF⟩
    · rintro ⟨𝒥, h𝒥, huniv⟩
      exact (h𝒞 h𝒥).univ_notMem huniv
  obtain ⟨𝒥, hsub, hmax⟩ := zorn_subset_nonempty {𝒥 : Set (Set α) | IsFreeIdeal 𝒥} hzorn ℐ hℐ
  exact ⟨𝒥, ⟨hmax.prop, fun 𝒦 h𝒦 h𝒥𝒦 ↦ (hmax.eq_of_ge h𝒦 h𝒥𝒦).symm⟩, hsub⟩

/-- Given a free ideal $\mathcal{I}$ and an $\mathcal{I}$-positive set $B \notin \mathcal{I}$, there
exists a maximal free ideal $\mathcal{J} \supseteq \mathcal{I}$ containing $B^c$. -/
theorem IsFreeIdeal.exists_subset_isMaximalFreeIdeal_compl_mem {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) {B : Set α} (hB : B ∉ ℐ) :
    ∃ 𝒥 : Set (Set α), IsMaximalFreeIdeal 𝒥 ∧ ℐ ⊆ 𝒥 ∧ Bᶜ ∈ 𝒥 := by
  obtain ⟨h𝒥₀, hsub₀, hBc₀⟩ := isFreeIdeal_adjoinCompl_of_notMem hℐ hB
  obtain ⟨𝒥, hmax, hsub⟩ := h𝒥₀.exists_subset_isMaximalFreeIdeal
  exact ⟨𝒥, hmax, hsub₀.trans hsub, hsub hBc₀⟩

/-- Every infinite type admits a maximal free ideal. -/
theorem exists_isMaximalFreeIdeal (α : Type*) [Infinite α] :
    ∃ 𝒥 : Set (Set α), IsMaximalFreeIdeal 𝒥 := by
  have hfin : IsFreeIdeal {A : Set α | A.Finite} :=
    ⟨fun _ _ hA hB ↦ hA.union hB, fun _ _ hAB hB ↦ hB.subset hAB, fun _ hF ↦ hF,
      Set.infinite_univ⟩
  obtain ⟨𝒥, h𝒥, -⟩ := hfin.exists_subset_isMaximalFreeIdeal
  exact ⟨𝒥, h𝒥⟩

/-- The `Ultrafilter α` canonically associated to a maximal free ideal $\mathcal{I}$, whose
underlying filter is `hℐ.isFreeIdeal.dualFilter`. -/
@[expose] noncomputable def IsMaximalFreeIdeal.ultrafilter {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) : Ultrafilter α :=
  Ultrafilter.ofComplNotMemIff hℐ.isFreeIdeal.dualFilter fun A ↦ by
    simp only [mem_dualFilter_iff, compl_compl]
    exact hℐ.compl_mem_iff_notMem.symm

/-- Coercing `hℐ.ultrafilter` to `Filter α` recovers `hℐ.isFreeIdeal.dualFilter`. -/
@[simp]
theorem IsMaximalFreeIdeal.coe_ultrafilter {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) :
    (hℐ.ultrafilter : Filter α) = hℐ.isFreeIdeal.dualFilter := by rfl

/-- The ultrafilter associated to a maximal free ideal is nonprincipal (contains all cofinite
subsets). -/
theorem IsMaximalFreeIdeal.ultrafilter_le_cofinite {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) :
    (hℐ.ultrafilter : Filter α) ≤ Filter.cofinite :=
  hℐ.isFreeIdeal.le_cofinite_dualFilter

/-- A set belongs to `hℐ.ultrafilter` if and only if its complement belongs to $\mathcal{I}$. -/
theorem IsMaximalFreeIdeal.mem_ultrafilter_iff {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsMaximalFreeIdeal ℐ) {A : Set α} :
    A ∈ hℐ.ultrafilter ↔ Aᶜ ∈ ℐ := by
  rw [← Ultrafilter.mem_coe, hℐ.coe_ultrafilter, mem_dualFilter_iff]

/-- If the dual filter `hℐ.dualFilter` of a free ideal $\mathcal{I}$ coincides with an ultrafilter
$U$, then $\mathcal{I}$ is a maximal free ideal. -/
theorem IsFreeIdeal.isMaximalFreeIdeal_of_dualFilter_eq_ultrafilter {α : Type*} {ℐ : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) (U : Ultrafilter α) (hU : (U : Filter α) = hℐ.dualFilter) :
    IsMaximalFreeIdeal ℐ := by
  rw [isMaximalFreeIdeal_iff_mem_or_compl_mem]
  refine ⟨hℐ, fun A ↦ ?_⟩
  rcases U.mem_or_compl_mem A with hA | hAc
  · right
    have hmem : A ∈ hℐ.dualFilter := hU ▸ (Ultrafilter.mem_coe.mpr hA)
    exact mem_dualFilter_iff.mp hmem
  · left
    have hmem : Aᶜ ∈ hℐ.dualFilter := hU ▸ (Ultrafilter.mem_coe.mpr hAc)
    simpa using mem_dualFilter_iff.mp hmem

/-- A free ideal $\mathcal{I}$ is maximal if and only if its dual filter `hℐ.dualFilter` is a
nonprincipal ultrafilter. -/
theorem IsFreeIdeal.isMaximalFreeIdeal_iff_exists_ultrafilter_eq_dualFilter {α : Type*}
    {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) :
    IsMaximalFreeIdeal ℐ ↔
      ∃ U : Ultrafilter α, (U : Filter α) = hℐ.dualFilter ∧ (U : Filter α) ≤ Filter.cofinite :=
  ⟨fun hmax ↦ ⟨hmax.ultrafilter, hmax.coe_ultrafilter, hmax.ultrafilter_le_cofinite⟩,
    fun ⟨U, hU, _⟩ ↦ hℐ.isMaximalFreeIdeal_of_dualFilter_eq_ultrafilter U hU⟩

end FreeIdeal

section CanonicalIdeals

/-- The *Fréchet ideal* $\mathrm{Fin}(\alpha) = \{A \subseteq \alpha : A\text{ is finite}\}$ of all
finite subsets of $\alpha$. -/
@[expose] def frechetIdeal (α : Type*) : Set (Set α) := {A : Set α | A.Finite}

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.frechetIdeal`. -/
lemma frechetIdeal_def (α : Type*) : frechetIdeal α = {A : Set α | A.Finite} := by rfl

/-- Membership in `PaperLib.SetTheory.CantorIdeal.frechetIdeal α` is finiteness. -/
@[simp, grind =]
theorem mem_frechetIdeal_iff {α : Type*} {A : Set α} : A ∈ frechetIdeal α ↔ A.Finite := by rfl

/-- On an infinite type $\alpha$, the Fréchet ideal `frechetIdeal α` is a free ideal. -/
theorem isFreeIdeal_frechetIdeal {α : Type*} [Infinite α] : IsFreeIdeal (frechetIdeal α) :=
  ⟨fun _ _ hA hB ↦ hA.union hB, fun _ _ hAB hB ↦ hB.subset hAB, fun _ hF ↦ hF,
    Set.infinite_univ⟩

/-- The Fréchet ideal `frechetIdeal α` is a free ideal if and only if $\alpha$ is infinite. -/
theorem isFreeIdeal_frechetIdeal_iff {α : Type*} : IsFreeIdeal (frechetIdeal α) ↔ Infinite α :=
  ⟨fun h ↦ h.infinite, fun h ↦ @isFreeIdeal_frechetIdeal α h⟩

/-- The Fréchet ideal is contained in every free ideal on $\alpha$. -/
theorem IsFreeIdeal.frechetIdeal_subset {α : Type*} {ℐ : Set (Set α)} (hℐ : IsFreeIdeal ℐ) :
    frechetIdeal α ⊆ ℐ := fun _ hF ↦ hℐ.finite_mem hF

/-- The *summable ideal* $\mathcal{I}_f = \{A \subseteq \mathbb{N} : \sum_{n \in A} f(n) < \infty\}$
associated to a weight function $f : \mathbb{N} \to \mathbb{R}$. -/
@[expose] def summableIdeal (f : ℕ → ℝ) : Set (Set ℕ) :=
  {A : Set ℕ | Summable (fun x : A ↦ f x.val)}

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.summableIdeal`. -/
lemma summableIdeal_def (f : ℕ → ℝ) :
    summableIdeal f = {A : Set ℕ | Summable (fun x : A ↦ f x.val)} := by rfl

/-- Membership in `PaperLib.SetTheory.CantorIdeal.summableIdeal f` is summability of
`fun x : A ↦ f x.1`. -/
@[simp, grind =]
theorem mem_summableIdeal_iff {f : ℕ → ℝ} {A : Set ℕ} :
    A ∈ summableIdeal f ↔ Summable (fun x : A ↦ f x.val) := by rfl

/-- Membership in `summableIdeal f` is equivalent to summability of `A.indicator f`. -/
theorem mem_summableIdeal_iff_indicator {f : ℕ → ℝ} {A : Set ℕ} :
    A ∈ summableIdeal f ↔ Summable (A.indicator f) :=
  summable_subtype_iff_indicator

/-- Every finite subset of $\mathbb{N}$ belongs to `summableIdeal f` (`frechetIdeal ℕ ⊆
summableIdeal f`). -/
theorem frechetIdeal_subset_summableIdeal (f : ℕ → ℝ) :
    frechetIdeal ℕ ⊆ summableIdeal f := fun F hF ↦ by
  have hF_fin : F.Finite := mem_frechetIdeal_iff.mp hF
  rw [mem_summableIdeal_iff_indicator]
  exact summable_of_ne_finset_zero (s := hF_fin.toFinset) fun n hn ↦
    Set.indicator_of_notMem (by simpa using hn) f

/-- Downward closure of `summableIdeal f` for a nonnegative sequence $f : \mathbb{N} \to
\mathbb{R}$. -/
theorem subset_mem_summableIdeal {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) {A B : Set ℕ}
    (hAB : A ⊆ B) (hB : B ∈ summableIdeal f) : A ∈ summableIdeal f := by
  rw [mem_summableIdeal_iff_indicator] at hB ⊢
  refine Summable.of_nonneg_of_le
    (fun n ↦ by by_cases hn : n ∈ A <;> simp [hn, hf_nonneg n])
    (fun n ↦ ?_) hB
  by_cases hnA : n ∈ A
  · simp [hnA, hAB hnA]
  · by_cases hnB : n ∈ B <;> simp [hnA, hnB, hf_nonneg n]

/-- Closure under binary unions of `summableIdeal f` for a nonnegative sequence
$f : \mathbb{N} \to \mathbb{R}$. -/
theorem union_mem_summableIdeal {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) {A B : Set ℕ}
    (hA : A ∈ summableIdeal f) (hB : B ∈ summableIdeal f) : A ∪ B ∈ summableIdeal f := by
  rw [mem_summableIdeal_iff_indicator] at hA hB ⊢
  refine Summable.of_nonneg_of_le
    (fun n ↦ by by_cases hn : n ∈ A ∪ B <;> simp [hn, hf_nonneg n])
    (fun n ↦ ?_) (hA.add hB)
  by_cases hnA : n ∈ A <;> by_cases hnB : n ∈ B <;> simp [hnA, hnB, hf_nonneg n]

/-- For a nonnegative sequence $f : \mathbb{N} \to \mathbb{R}$ that is not summable on $\mathbb{N}$,
`summableIdeal f` is a free ideal on $\mathbb{N}$. -/
theorem isFreeIdeal_summableIdeal {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_not_summable : ¬ Summable f) : IsFreeIdeal (summableIdeal f) :=
  ⟨fun _ _ ↦ union_mem_summableIdeal hf_nonneg,
    fun _ _ ↦ subset_mem_summableIdeal hf_nonneg,
    fun _ hF ↦ frechetIdeal_subset_summableIdeal f hF,
    fun huniv ↦ hf_not_summable (by
      rwa [mem_summableIdeal_iff_indicator, Set.indicator_univ] at huniv)⟩

/-- For a nonnegative sequence $f : \mathbb{N} \to \mathbb{R}$, `summableIdeal f` is a free ideal on
$\mathbb{N}$ if and only if $f$ is not summable. -/
theorem isFreeIdeal_summableIdeal_iff {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) :
    IsFreeIdeal (summableIdeal f) ↔ ¬ Summable f :=
  ⟨fun hfree hf ↦ hfree.univ_notMem (by
      rwa [mem_summableIdeal_iff_indicator, Set.indicator_univ]),
    isFreeIdeal_summableIdeal hf_nonneg⟩

/-- The *upper-density-zero ideal* $\{A \subseteq \mathbb{N} : \overline{d}(A) = 0\}$. -/
@[expose] def upperDensityZeroIdeal : Set (Set ℕ) :=
  {A : Set ℕ | Dynamics.upperNaturalDensity A = 0}

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.upperDensityZeroIdeal`. -/
lemma upperDensityZeroIdeal_def :
    upperDensityZeroIdeal = {A : Set ℕ | Dynamics.upperNaturalDensity A = 0} := by rfl

/-- Membership in `PaperLib.SetTheory.CantorIdeal.upperDensityZeroIdeal` means
`Dynamics.upperNaturalDensity A = 0`. -/
@[simp, grind =]
theorem mem_upperDensityZeroIdeal_iff {A : Set ℕ} :
    A ∈ upperDensityZeroIdeal ↔ Dynamics.upperNaturalDensity A = 0 := by rfl

private lemma upperNaturalDensity_union_le (A B : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∪ B) ≤
      Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B := by
  have hcard : ∀ N : ℕ, Dynamics.prefixCardIcc (A ∪ B) N ≤
      Dynamics.prefixCardIcc A N + Dynamics.prefixCardIcc B N := fun N ↦ by
    rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def,
      Set.union_inter_distrib_right]
    exact Set.ncard_union_le _ _
  calc Dynamics.upperNaturalDensity (A ∪ B)
      ≤ Filter.limsup
          ((fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) +
            (fun N : ℕ ↦ (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)))
          Filter.atTop :=
        Filter.limsup_le_limsup
          (Filter.Eventually.of_forall fun N ↦ by
            change (Dynamics.prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ) ≤
              (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) +
                (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hcard N) (Nat.cast_nonneg N))
          (Dynamics.isCoboundedUnder_prefixCardIcc_div (A ∪ B))
          (Filter.isBoundedUnder_le_add
            (Dynamics.isBoundedUnder_prefixCardIcc_div A)
            (Dynamics.isBoundedUnder_prefixCardIcc_div B))
    _ ≤ Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B :=
        limsup_add_le (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg A⟩)
          (Dynamics.isBoundedUnder_prefixCardIcc_div A)
          (Dynamics.isCoboundedUnder_prefixCardIcc_div B)
          (Dynamics.isBoundedUnder_prefixCardIcc_div B)

/-- The upper-density-zero family `upperDensityZeroIdeal` is a free ideal on $\mathbb{N}$. -/
theorem isFreeIdeal_upperDensityZeroIdeal : IsFreeIdeal upperDensityZeroIdeal := by
  refine ⟨fun A B hA hB ↦ ?_, fun A B hAB hB ↦ ?_,
    fun F hF ↦ Dynamics.upperNaturalDensity_eq_zero_of_finite hF, fun huniv ↦ ?_⟩
  · rw [mem_upperDensityZeroIdeal_iff] at hA hB ⊢
    refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg (A ∪ B))
    simpa [hA, hB] using upperNaturalDensity_union_le A B
  · rw [mem_upperDensityZeroIdeal_iff] at hB ⊢
    exact le_antisymm ((Dynamics.upperNaturalDensity_mono hAB).trans_eq hB)
      (Dynamics.upperNaturalDensity_nonneg A)
  · rw [mem_upperDensityZeroIdeal_iff, Dynamics.upperNaturalDensity_univ] at huniv
    exact one_ne_zero huniv

end CanonicalIdeals

section AlmostDisjoint

/-- A family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is *$\mathcal{I}$-almost disjoint* if every
member lies in $\mathcal{I}^+$ and distinct members have intersection in $\mathcal{I}$. -/
@[expose] def IsIdealAD {α : Type*} (ℐ : Set (Set α)) (𝒜 : Set (Set α)) : Prop :=
  𝒜 ⊆ coideal ℐ ∧ ∀ ⦃A : Set α⦄, A ∈ 𝒜 → ∀ ⦃B : Set α⦄, B ∈ 𝒜 → A ≠ B → A ∩ B ∈ ℐ

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.IsIdealAD`. -/
lemma isIdealAD_def {α : Type*} (ℐ 𝒜 : Set (Set α)) :
    IsIdealAD ℐ 𝒜 =
      (𝒜 ⊆ coideal ℐ ∧ ∀ ⦃A : Set α⦄, A ∈ 𝒜 → ∀ ⦃B : Set α⦄, B ∈ 𝒜 → A ≠ B → A ∩ B ∈ ℐ) := by rfl

/-- Logical characterization of `PaperLib.SetTheory.CantorIdeal.IsIdealAD`. -/
@[grind =]
theorem isIdealAD_iff {α : Type*} {ℐ 𝒜 : Set (Set α)} :
    IsIdealAD ℐ 𝒜 ↔
      𝒜 ⊆ coideal ℐ ∧ ∀ ⦃A : Set α⦄, A ∈ 𝒜 → ∀ ⦃B : Set α⦄, B ∈ 𝒜 → A ≠ B → A ∩ B ∈ ℐ := by rfl

/-- Every member of an $\mathcal{I}$-almost disjoint family is $\mathcal{I}$-positive. -/
theorem IsIdealAD.notMem_of_mem {α : Type*} {ℐ 𝒜 : Set (Set α)} (h𝒜 : IsIdealAD ℐ 𝒜)
    {A : Set α} (hA : A ∈ 𝒜) : A ∉ ℐ := h𝒜.1 hA

/-- Distinct members of an $\mathcal{I}$-almost disjoint family meet in $\mathcal{I}$. -/
theorem IsIdealAD.inter_mem {α : Type*} {ℐ 𝒜 : Set (Set α)} (h𝒜 : IsIdealAD ℐ 𝒜)
    {A B : Set α} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hne : A ≠ B) : A ∩ B ∈ ℐ := h𝒜.2 hA hB hne

/-- Subfamilies of an $\mathcal{I}$-almost disjoint family remain $\mathcal{I}$-almost disjoint. -/
theorem IsIdealAD.mono {α : Type*} {ℐ 𝒜 ℬ : Set (Set α)} (hℬ : IsIdealAD ℐ ℬ)
    (hsub : 𝒜 ⊆ ℬ) : IsIdealAD ℐ 𝒜 :=
  ⟨hsub.trans hℬ.1, fun _ hA _ hB hne ↦ hℬ.2 (hsub hA) (hsub hB) hne⟩

/-- A family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is *maximal $\mathcal{I}$-almost disjoint*
if it is $\mathcal{I}$-almost disjoint and admits no proper $\mathcal{I}$-almost disjoint
superset. -/
@[expose] def IsMaximalIdealAD {α : Type*} (ℐ : Set (Set α)) (𝒜 : Set (Set α)) : Prop :=
  IsIdealAD ℐ 𝒜 ∧ ∀ ⦃ℬ : Set (Set α)⦄, IsIdealAD ℐ ℬ → 𝒜 ⊆ ℬ → 𝒜 = ℬ

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.IsMaximalIdealAD`. -/
lemma isMaximalIdealAD_def {α : Type*} (ℐ 𝒜 : Set (Set α)) :
    IsMaximalIdealAD ℐ 𝒜 =
      (IsIdealAD ℐ 𝒜 ∧ ∀ ⦃ℬ : Set (Set α)⦄, IsIdealAD ℐ ℬ → 𝒜 ⊆ ℬ → 𝒜 = ℬ) := by rfl

/-- Logical characterization of `PaperLib.SetTheory.CantorIdeal.IsMaximalIdealAD`. -/
@[grind =]
theorem isMaximalIdealAD_iff {α : Type*} {ℐ 𝒜 : Set (Set α)} :
    IsMaximalIdealAD ℐ 𝒜 ↔
      IsIdealAD ℐ 𝒜 ∧ ∀ ⦃ℬ : Set (Set α)⦄, IsIdealAD ℐ ℬ → 𝒜 ⊆ ℬ → 𝒜 = ℬ := by rfl

/-- Every maximal $\mathcal{I}$-almost disjoint family is $\mathcal{I}$-almost disjoint. -/
theorem IsMaximalIdealAD.isIdealAD {α : Type*} {ℐ 𝒜 : Set (Set α)}
    (h𝒜 : IsMaximalIdealAD ℐ 𝒜) : IsIdealAD ℐ 𝒜 := h𝒜.1

/-- Maximality projection for `PaperLib.SetTheory.CantorIdeal.IsMaximalIdealAD`. -/
theorem IsMaximalIdealAD.eq_of_subset {α : Type*} {ℐ 𝒜 ℬ : Set (Set α)}
    (h𝒜 : IsMaximalIdealAD ℐ 𝒜) (hℬ : IsIdealAD ℐ ℬ) (hsub : 𝒜 ⊆ ℬ) : 𝒜 = ℬ :=
  h𝒜.2 hℬ hsub

/-- Every $\mathcal{I}$-positive set $S \notin \mathcal{I}$ meets some member $A \in \mathcal{A}$ of
a maximal $\mathcal{I}$-almost disjoint family in an $\mathcal{I}$-positive intersection. -/
theorem IsMaximalIdealAD.exists_inter_notMem {α : Type*} {ℐ 𝒜 : Set (Set α)}
    (h𝒜 : IsMaximalIdealAD ℐ 𝒜) {S : Set α} (hS : S ∉ ℐ) :
    ∃ A ∈ 𝒜, A ∩ S ∉ ℐ := by
  by_cases hS𝒜 : S ∈ 𝒜
  · exact ⟨S, hS𝒜, by simpa using hS⟩
  · by_contra! hall
    have hinsert : IsIdealAD ℐ (insert S 𝒜) := by
      refine ⟨fun X hX ↦ ?_, fun X hX Y hY hXY ↦ ?_⟩
      · rcases Set.mem_insert_iff.mp hX with rfl | hX𝒜
        · exact hS
        · exact h𝒜.isIdealAD.notMem_of_mem hX𝒜
      · rcases Set.mem_insert_iff.mp hX with rfl | hX𝒜 <;>
          rcases Set.mem_insert_iff.mp hY with rfl | hY𝒜
        · exact False.elim (hXY rfl)
        · rw [Set.inter_comm]
          exact hall Y hY𝒜
        · exact hall X hX𝒜
        · exact h𝒜.isIdealAD.inter_mem hX𝒜 hY𝒜 hXY
    have heq : 𝒜 = insert S 𝒜 := h𝒜.eq_of_subset hinsert (Set.subset_insert S 𝒜)
    exact hS𝒜 (heq.symm ▸ Set.mem_insert S 𝒜)

/-- An $\mathcal{I}$-almost disjoint family $\mathcal{A}$ is maximal if and only if every
$\mathcal{I}$-positive set $S \notin \mathcal{I}$ meets some member $A \in \mathcal{A}$ in an
$\mathcal{I}$-positive intersection. -/
theorem IsIdealAD.isMaximalIdealAD_iff_forall_exists_inter_notMem {α : Type*}
    {ℐ 𝒜 : Set (Set α)} (h𝒜 : IsIdealAD ℐ 𝒜) :
    IsMaximalIdealAD ℐ 𝒜 ↔ ∀ ⦃S : Set α⦄, S ∉ ℐ → ∃ A ∈ 𝒜, A ∩ S ∉ ℐ := by
  refine ⟨fun hmax _ hS ↦ hmax.exists_inter_notMem hS, fun hpos ↦ ⟨h𝒜, fun ℬ hℬ hsub ↦ ?_⟩⟩
  refine Set.Subset.antisymm hsub fun S hSℬ ↦ by_contra fun hS𝒜 ↦ ?_
  obtain ⟨A, hA𝒜, hAS⟩ := hpos (hℬ.notMem_of_mem hSℬ)
  exact hAS (hℬ.inter_mem (hsub hA𝒜) hSℬ fun hAS_eq ↦ hS𝒜 (hAS_eq ▸ hA𝒜))

/-- Every maximal $\mathcal{I}$-almost disjoint family for a free ideal $\mathcal{I}$ is
nonempty. -/
theorem IsMaximalIdealAD.nonempty {α : Type*} {ℐ 𝒜 : Set (Set α)}
    (hℐ : IsFreeIdeal ℐ) (h𝒜 : IsMaximalIdealAD ℐ 𝒜) : 𝒜.Nonempty := by
  obtain ⟨A, hA, -⟩ := h𝒜.exists_inter_notMem hℐ.univ_notMem
  exact ⟨A, hA⟩

/-- Every $\mathcal{I}$-almost disjoint family extends to a maximal $\mathcal{I}$-almost disjoint
family by Zorn's lemma. -/
theorem IsIdealAD.exists_subset_isMaximalIdealAD {α : Type*} {ℐ 𝒜 : Set (Set α)}
    (h𝒜 : IsIdealAD ℐ 𝒜) : ∃ ℳ : Set (Set α), IsMaximalIdealAD ℐ ℳ ∧ 𝒜 ⊆ ℳ := by
  have hzorn : ∀ 𝒞 ⊆ {ℬ : Set (Set α) | IsIdealAD ℐ ℬ},
      IsChain (· ⊆ ·) 𝒞 → 𝒞.Nonempty →
      ∃ ub ∈ {ℬ : Set (Set α) | IsIdealAD ℐ ℬ}, ∀ s ∈ 𝒞, s ⊆ ub := by
    intro 𝒞 h𝒞 hchain _
    refine ⟨⋃₀ 𝒞, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro A ⟨ℬ, hℬ, hA⟩
      exact (h𝒞 hℬ).notMem_of_mem hA
    · rintro A ⟨ℬ₁, hℬ₁, hA⟩ B ⟨ℬ₂, hℬ₂, hB⟩ hne
      rcases hchain.total hℬ₁ hℬ₂ with h12 | h21
      · exact (h𝒞 hℬ₂).inter_mem (h12 hA) hB hne
      · exact (h𝒞 hℬ₁).inter_mem hA (h21 hB) hne
  obtain ⟨ℳ, hsub, hmax⟩ := zorn_subset_nonempty {ℬ : Set (Set α) | IsIdealAD ℐ ℬ} hzorn 𝒜 h𝒜
  exact ⟨ℳ, ⟨hmax.prop, fun ℬ hℬ hℳℬ ↦ (hmax.eq_of_ge hℬ hℳℬ).symm⟩, hsub⟩

/-- On $\mathbb{N}$, any $\mathcal{I}$-almost disjoint family of cardinality $\mathfrak{c}$ extends
to a maximal $\mathcal{I}$-almost disjoint family of cardinality $\mathfrak{c}$. -/
theorem IsIdealAD.exists_subset_isMaximalIdealAD_card_continuum {ℐ 𝒜 : Set (Set ℕ)}
    (h𝒜 : IsIdealAD ℐ 𝒜) (hcard : Cardinal.mk 𝒜 = Cardinal.continuum) :
    ∃ ℳ : Set (Set ℕ), IsMaximalIdealAD ℐ ℳ ∧ 𝒜 ⊆ ℳ ∧ Cardinal.mk ℳ = Cardinal.continuum := by
  obtain ⟨ℳ, hℳ, hsub⟩ := h𝒜.exists_subset_isMaximalIdealAD
  refine ⟨ℳ, hℳ, hsub, le_antisymm ?_ ?_⟩
  · calc Cardinal.mk ℳ ≤ Cardinal.mk (Set ℕ) := Cardinal.mk_subtype_le fun A ↦ A ∈ ℳ
      _ = 2 ^ Cardinal.aleph0 := by rw [Cardinal.mk_set, Cardinal.mk_nat]
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  · rw [← hcard]
    exact Cardinal.mk_le_mk_of_subset hsub

/-- The infinite subset of $\mathbb{N}$ encoding all finite initial prefixes of a binary branch
$x : \mathbb{N} \to \mathrm{Bool}$ via `Encodable.encode`. -/
@[expose] def cantorBranchSet (x : ℕ → Bool) : Set ℕ :=
  Set.range (fun k : ℕ ↦ Encodable.encode (List.ofFn fun i : Fin k ↦ x i))

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.cantorBranchSet`. -/
lemma cantorBranchSet_def (x : ℕ → Bool) :
    cantorBranchSet x =
      Set.range (fun k : ℕ ↦ Encodable.encode (List.ofFn fun i : Fin k ↦ x i)) := by rfl

/-- Membership characterization for `PaperLib.SetTheory.CantorIdeal.cantorBranchSet`. -/
@[grind =]
theorem mem_cantorBranchSet_iff {x : ℕ → Bool} {n : ℕ} :
    n ∈ cantorBranchSet x ↔
      ∃ k : ℕ, Encodable.encode (List.ofFn fun i : Fin k ↦ x i) = n := by rfl

private lemma eq_and_prefix_eq_of_encode_ofFn_eq {x y : ℕ → Bool} {k₁ k₂ : ℕ}
    (h : Encodable.encode (List.ofFn fun i : Fin k₁ ↦ x i) =
      Encodable.encode (List.ofFn fun i : Fin k₂ ↦ y i)) :
    k₁ = k₂ ∧ ∀ j : ℕ, j < k₁ → x j = y j := by
  have hlist : (List.ofFn fun i : Fin k₁ ↦ x i) = (List.ofFn fun i : Fin k₂ ↦ y i) :=
    Encodable.encode_injective h
  have hlen : k₁ = k₂ := by simpa [List.length_ofFn] using congr_arg List.length hlist
  refine ⟨hlen, fun j hj ↦ ?_⟩
  have hget := congr_arg (fun l : List Bool ↦ l[j]?) hlist
  have hj₂ : j < k₂ := hlen ▸ hj
  simpa [List.getElem?_ofFn, hj, hj₂] using hget

/-- Distinct branches $x, y : \mathbb{N} \to \mathrm{Bool}$ determine distinct branch sets. -/
theorem cantorBranchSet_injective : Function.Injective cantorBranchSet := by
  intro x y hxy
  funext j
  have hmem : Encodable.encode (List.ofFn fun i : Fin (j + 1) ↦ x i) ∈ cantorBranchSet y := by
    rw [← hxy]
    exact ⟨j + 1, rfl⟩
  obtain ⟨k, hk⟩ := hmem
  exact (eq_and_prefix_eq_of_encode_ofFn_eq hk.symm).2 j (Nat.lt_succ_self j)

/-- Every branch set `cantorBranchSet x` is an infinite subset of $\mathbb{N}$. -/
theorem cantorBranchSet_infinite (x : ℕ → Bool) : (cantorBranchSet x).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ (eq_and_prefix_eq_of_encode_ofFn_eq h).1

/-- For any two distinct branches $x \ne y$ in $2^{\mathbb{N}}$, the intersection
`cantorBranchSet x ∩ cantorBranchSet y` is finite. -/
theorem cantorBranchSet_inter_finite {x y : ℕ → Bool} (hne : x ≠ y) :
    (cantorBranchSet x ∩ cantorBranchSet y).Finite := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
  refine ((Set.finite_Iic m).image
    (fun k : ℕ ↦ Encodable.encode (List.ofFn fun i : Fin k ↦ x i))).subset ?_
  rintro n ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
  obtain ⟨_, hpref⟩ := eq_and_prefix_eq_of_encode_ofFn_eq hk₂.symm
  exact ⟨k₁, le_of_not_gt fun hmk ↦ hm (hpref m hmk), rfl⟩

/-- There exists a `frechetIdeal ℕ`-almost disjoint family of infinite subsets of $\mathbb{N}$ of
cardinality $\mathfrak{c}$. -/
theorem exists_card_continuum_isIdealAD_frechetIdeal :
    ∃ 𝒜 : Set (Set ℕ), IsIdealAD (frechetIdeal ℕ) 𝒜 ∧ Cardinal.mk 𝒜 = Cardinal.continuum := by
  refine ⟨Set.range cantorBranchSet, ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ cantorBranchSet_infinite x,
    fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ hne ↦ hx ▸ hy ▸ cantorBranchSet_inter_finite
      fun hxy ↦ hne (hx ▸ hy ▸ congr_arg cantorBranchSet hxy)⟩, ?_⟩
  have hrange : Cardinal.mk (Set.range cantorBranchSet) = Cardinal.mk (ℕ → Bool) := by
    simpa using Cardinal.mk_range_eq_of_injective cantorBranchSet_injective
  exact hrange.trans ((by simp : Cardinal.mk (ℕ → Bool) = 2 ^ Cardinal.aleph0).trans
    Cardinal.two_power_aleph0)

/-- There exists a maximal `frechetIdeal ℕ`-almost disjoint family of infinite subsets of
$\mathbb{N}$ of cardinality $\mathfrak{c}$. -/
theorem exists_card_continuum_isMaximalIdealAD_frechetIdeal :
    ∃ ℳ : Set (Set ℕ),
      IsMaximalIdealAD (frechetIdeal ℕ) ℳ ∧ Cardinal.mk ℳ = Cardinal.continuum := by
  obtain ⟨𝒜, h𝒜, hcard⟩ := exists_card_continuum_isIdealAD_frechetIdeal
  obtain ⟨ℳ, hℳ, -, hℳ_card⟩ := h𝒜.exists_subset_isMaximalIdealAD_card_continuum hcard
  exact ⟨ℳ, hℳ, hℳ_card⟩

end AlmostDisjoint

section IdealConvergence

/-- A real sequence $x : \mathbb{N} \to \mathbb{R}$ *$\mathcal{I}$-converges* to $L \in \mathbb{R}$
if $\{n : |x_n - L| \ge \varepsilon\} \in \mathcal{I}$ for every $\varepsilon > 0$. -/
@[expose] def TendstoIdeal (ℐ : Set (Set ℕ)) (x : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ |x n - L|} ∈ ℐ

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.TendstoIdeal`. -/
lemma tendstoIdeal_def (ℐ : Set (Set ℕ)) (x : ℕ → ℝ) (L : ℝ) :
    TendstoIdeal ℐ x L = (∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ |x n - L|} ∈ ℐ) := by rfl

/-- Logical characterization of `PaperLib.SetTheory.CantorIdeal.TendstoIdeal`. -/
@[grind =]
theorem tendstoIdeal_iff {ℐ : Set (Set ℕ)} {x : ℕ → ℝ} {L : ℝ} :
    TendstoIdeal ℐ x L ↔ ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ |x n - L|} ∈ ℐ := by rfl

/-- Enlarging the ideal preserves ideal convergence. -/
theorem TendstoIdeal.mono_ideal {ℐ 𝒥 : Set (Set ℕ)} (hsub : ℐ ⊆ 𝒥) {x : ℕ → ℝ} {L : ℝ}
    (hx : TendstoIdeal ℐ x L) : TendstoIdeal 𝒥 x L :=
  fun ε hε ↦ hsub (hx ε hε)

/-- For a free ideal $\mathcal{I}$ on $\mathbb{N}$, $\mathcal{I}$-convergence of $x$ to $L$ is
equivalent to `Filter.Tendsto x hℐ.dualFilter (nhds L)`. -/
theorem IsFreeIdeal.tendstoIdeal_iff_tendsto_dualFilter {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ)
    {x : ℕ → ℝ} {L : ℝ} :
    TendstoIdeal ℐ x L ↔ Filter.Tendsto x hℐ.dualFilter (nhds L) := by
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcompl : {n : ℕ | dist (x n) L < ε}ᶜ = {n : ℕ | ε ≤ |x n - L|} := by
    ext n
    simp [Real.dist_eq]
  rw [Filter.Eventually, mem_dualFilter_iff, hcompl]

/-- On an infinite type $\alpha$, the dual filter of `frechetIdeal α` is `Filter.cofinite`. -/
@[simp]
theorem dualFilter_frechetIdeal {α : Type*} [Infinite α] :
    (isFreeIdeal_frechetIdeal (α := α)).dualFilter = Filter.cofinite := by
  ext A
  simp [Filter.mem_cofinite]

/-- Convergence with respect to `frechetIdeal ℕ` coincides with ordinary sequential convergence
along `Filter.atTop`. -/
theorem tendstoIdeal_frechetIdeal_iff {x : ℕ → ℝ} {L : ℝ} :
    TendstoIdeal (frechetIdeal ℕ) x L ↔ Filter.Tendsto x Filter.atTop (nhds L) := by
  rw [(isFreeIdeal_frechetIdeal (α := ℕ)).tendstoIdeal_iff_tendsto_dualFilter,
    dualFilter_frechetIdeal, Nat.cofinite_eq_atTop]

/-- Ordinary sequence convergence along `Filter.atTop` implies $\mathcal{I}$-convergence for every
free ideal $\mathcal{I}$ on $\mathbb{N}$. -/
theorem IsFreeIdeal.tendstoIdeal_of_tendsto_atTop {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ)
    {x : ℕ → ℝ} {L : ℝ} (hx : Filter.Tendsto x Filter.atTop (nhds L)) :
    TendstoIdeal ℐ x L :=
  (tendstoIdeal_frechetIdeal_iff.mpr hx).mono_ideal hℐ.frechetIdeal_subset

/-- Uniqueness of $\mathcal{I}$-limits for any free ideal $\mathcal{I}$ on $\mathbb{N}$. -/
theorem IsFreeIdeal.tendstoIdeal_unique {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ) {x : ℕ → ℝ}
    {L₁ L₂ : ℝ} (h₁ : TendstoIdeal ℐ x L₁) (h₂ : TendstoIdeal ℐ x L₂) : L₁ = L₂ := by
  have : hℐ.dualFilter.NeBot := hℐ.dualFilter_neBot
  exact tendsto_nhds_unique
    ((hℐ.tendstoIdeal_iff_tendsto_dualFilter).mp h₁)
    ((hℐ.tendstoIdeal_iff_tendsto_dualFilter).mp h₂)

/-- Pointwise addition preserves $\mathcal{I}$-convergence for any free ideal $\mathcal{I}$. -/
theorem TendstoIdeal.add {ℐ : Set (Set ℕ)} {x y : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hx : TendstoIdeal ℐ x L₁) (hy : TendstoIdeal ℐ y L₂) (hℐ : IsFreeIdeal ℐ) :
    TendstoIdeal ℐ (fun n ↦ x n + y n) (L₁ + L₂) := by
  rw [hℐ.tendstoIdeal_iff_tendsto_dualFilter] at hx hy ⊢
  exact hx.add hy

/-- Pointwise subtraction preserves $\mathcal{I}$-convergence for any free ideal $\mathcal{I}$. -/
theorem TendstoIdeal.sub {ℐ : Set (Set ℕ)} {x y : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hx : TendstoIdeal ℐ x L₁) (hy : TendstoIdeal ℐ y L₂) (hℐ : IsFreeIdeal ℐ) :
    TendstoIdeal ℐ (fun n ↦ x n - y n) (L₁ - L₂) := by
  rw [hℐ.tendstoIdeal_iff_tendsto_dualFilter] at hx hy ⊢
  exact hx.sub hy

/-- Scalar multiplication by a real constant preserves $\mathcal{I}$-convergence for any free ideal
$\mathcal{I}$. -/
theorem TendstoIdeal.const_mul {ℐ : Set (Set ℕ)} {x : ℕ → ℝ} {L : ℝ} (c : ℝ)
    (hx : TendstoIdeal ℐ x L) (hℐ : IsFreeIdeal ℐ) :
    TendstoIdeal ℐ (fun n ↦ c * x n) (c * L) := by
  rw [hℐ.tendstoIdeal_iff_tendsto_dualFilter] at hx ⊢
  exact hx.const_mul c

/-- Order preservation for $\mathcal{I}$-limits: if $x$ and $y$ $\mathcal{I}$-converge to $L_1$ and
$L_2$ for a free ideal $\mathcal{I}$ and $\{n \in \mathbb{N} : y_n < x_n\} \in \mathcal{I}$, then
$L_1 \le L_2$. -/
theorem IsFreeIdeal.le_of_tendstoIdeal {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ) {x y : ℕ → ℝ}
    {L₁ L₂ : ℝ} (hx : TendstoIdeal ℐ x L₁) (hy : TendstoIdeal ℐ y L₂)
    (hle : {n : ℕ | y n < x n} ∈ ℐ) : L₁ ≤ L₂ := by
  have : hℐ.dualFilter.NeBot := hℐ.dualFilter_neBot
  have hev : ∀ᶠ n : ℕ in hℐ.dualFilter, x n ≤ y n := by
    rw [Filter.Eventually, mem_dualFilter_iff]
    convert hle using 1
    ext n
    simp
  exact le_of_tendsto_of_tendsto
    ((hℐ.tendstoIdeal_iff_tendsto_dualFilter).mp hx)
    ((hℐ.tendstoIdeal_iff_tendsto_dualFilter).mp hy) hev

/-- Every $\mathcal{J}$-bounded real sequence $x : \mathbb{N} \to \mathbb{R}$ (satisfying
$\{n : x_n < a\} \in \mathcal{J}$ and $\{n : b < x_n\} \in \mathcal{J}$) admits a unique
$\mathcal{J}$-limit $L \in [a, b]$ with respect to a maximal free ideal $\mathcal{J}$. -/
theorem IsMaximalFreeIdeal.existsUnique_tendstoIdeal_of_bdd {𝒥 : Set (Set ℕ)}
    (h𝒥 : IsMaximalFreeIdeal 𝒥) {x : ℕ → ℝ} {a b : ℝ}
    (ha : {n : ℕ | x n < a} ∈ 𝒥) (hb : {n : ℕ | b < x n} ∈ 𝒥) :
    ∃! L : ℝ, TendstoIdeal 𝒥 x L ∧ L ∈ Set.Icc a b := by
  have hcompl : {n : ℕ | x n ∈ Set.Icc a b}ᶜ = {n : ℕ | x n < a} ∪ {n : ℕ | b < x n} := by
    ext n
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_union, not_and_or, not_le]
  have hmem : {n : ℕ | x n ∈ Set.Icc a b} ∈ h𝒥.ultrafilter :=
    h𝒥.mem_ultrafilter_iff.mpr (hcompl ▸ h𝒥.isFreeIdeal.union_mem ha hb)
  have hle_prin : (Ultrafilter.map x h𝒥.ultrafilter : Filter ℝ) ≤
      Filter.principal (Set.Icc a b) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff]; exact hmem
  obtain ⟨L, hL_mem, hL_lim⟩ := isCompact_Icc.ultrafilter_le_nhds
    (Ultrafilter.map x h𝒥.ultrafilter) hle_prin
  have hL_tendsto : TendstoIdeal 𝒥 x L :=
    h𝒥.isFreeIdeal.tendstoIdeal_iff_tendsto_dualFilter.mpr (h𝒥.coe_ultrafilter ▸ hL_lim)
  exact ⟨L, ⟨hL_tendsto, hL_mem⟩,
    fun L' ⟨hL'_tendsto, _⟩ ↦ h𝒥.isFreeIdeal.tendstoIdeal_unique hL'_tendsto hL_tendsto⟩

/-- If $\{n \in \mathbb{N} : x_n < a\} \in \mathcal{J}$ and $\{n \in \mathbb{N} : b < x_n\} \in
\mathcal{J}$ for a free ideal $\mathcal{J}$ on $\mathbb{N}$, then $a \le b$. -/
theorem IsFreeIdeal.le_of_bdd {𝒥 : Set (Set ℕ)} (h𝒥 : IsFreeIdeal 𝒥) {x : ℕ → ℝ} {a b : ℝ}
    (ha : {n : ℕ | x n < a} ∈ 𝒥) (hb : {n : ℕ | b < x n} ∈ 𝒥) : a ≤ b := by
  by_contra! hba
  refine h𝒥.univ_notMem (h𝒥.subset_mem (fun n _ ↦ ?_) (h𝒥.union_mem ha hb))
  rcases lt_or_ge (x n) a with hna | han
  · exact Or.inl hna
  · exact Or.inr (hba.trans_le han)

/-- The topological limit `Filter.limUnder h𝒥.isFreeIdeal.dualFilter x` of a real sequence $x$
along the dual filter of a maximal free ideal $\mathcal{J}$ on $\mathbb{N}$. -/
@[expose] noncomputable def IsMaximalFreeIdeal.idealLim {𝒥 : Set (Set ℕ)}
    (h𝒥 : IsMaximalFreeIdeal 𝒥) (x : ℕ → ℝ) : ℝ :=
  Filter.limUnder h𝒥.isFreeIdeal.dualFilter x

/-- Unfolding equation for `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal.idealLim`. -/
lemma IsMaximalFreeIdeal.idealLim_def {𝒥 : Set (Set ℕ)} (h𝒥 : IsMaximalFreeIdeal 𝒥) (x : ℕ → ℝ) :
    h𝒥.idealLim x = Filter.limUnder h𝒥.isFreeIdeal.dualFilter x := by rfl

/-- Whenever $x$ $\mathcal{J}$-converges to $L$ for a maximal free ideal $\mathcal{J}$,
`h𝒥.idealLim x` equals $L$. -/
theorem IsMaximalFreeIdeal.idealLim_eq_of_tendstoIdeal {𝒥 : Set (Set ℕ)}
    (h𝒥 : IsMaximalFreeIdeal 𝒥) {x : ℕ → ℝ} {L : ℝ} (hx : TendstoIdeal 𝒥 x L) :
    h𝒥.idealLim x = L := by
  have : h𝒥.isFreeIdeal.dualFilter.NeBot := h𝒥.isFreeIdeal.dualFilter_neBot
  exact ((h𝒥.isFreeIdeal.tendstoIdeal_iff_tendsto_dualFilter).mp hx).limUnder_eq

/-- Every $\mathcal{J}$-bounded real sequence $\mathcal{J}$-converges to `h𝒥.idealLim x`. -/
theorem IsMaximalFreeIdeal.tendstoIdeal_idealLim_of_bdd {𝒥 : Set (Set ℕ)}
    (h𝒥 : IsMaximalFreeIdeal 𝒥) {x : ℕ → ℝ} {a b : ℝ}
    (ha : {n : ℕ | x n < a} ∈ 𝒥) (hb : {n : ℕ | b < x n} ∈ 𝒥) :
    TendstoIdeal 𝒥 x (h𝒥.idealLim x) := by
  obtain ⟨L, ⟨hL, -⟩, -⟩ := h𝒥.existsUnique_tendstoIdeal_of_bdd ha hb
  rwa [h𝒥.idealLim_eq_of_tendstoIdeal hL]

/-- For a $\mathcal{J}$-bounded real sequence with $\{n : x_n < a\} \in \mathcal{J}$ and
$\{n : b < x_n\} \in \mathcal{J}$, its maximal-ideal limit `h𝒥.idealLim x` lies in $[a, b]$. -/
theorem IsMaximalFreeIdeal.idealLim_mem_Icc_of_bdd {𝒥 : Set (Set ℕ)}
    (h𝒥 : IsMaximalFreeIdeal 𝒥) {x : ℕ → ℝ} {a b : ℝ}
    (ha : {n : ℕ | x n < a} ∈ 𝒥) (hb : {n : ℕ | b < x n} ∈ 𝒥) :
    h𝒥.idealLim x ∈ Set.Icc a b := by
  obtain ⟨L, ⟨hL, hmem⟩, -⟩ := h𝒥.existsUnique_tendstoIdeal_of_bdd ha hb
  rwa [h𝒥.idealLim_eq_of_tendstoIdeal hL]

/-- Additivity of `h𝒥.idealLim` on $\mathcal{J}$-bounded real sequences. -/
theorem IsMaximalFreeIdeal.idealLim_add_of_bdd {𝒥 : Set (Set ℕ)}
    (h𝒥 : IsMaximalFreeIdeal 𝒥) {x y : ℕ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : {n : ℕ | x n < a₁} ∈ 𝒥) (hb₁ : {n : ℕ | b₁ < x n} ∈ 𝒥)
    (ha₂ : {n : ℕ | y n < a₂} ∈ 𝒥) (hb₂ : {n : ℕ | b₂ < y n} ∈ 𝒥) :
    h𝒥.idealLim (fun n ↦ x n + y n) = h𝒥.idealLim x + h𝒥.idealLim y :=
  h𝒥.idealLim_eq_of_tendstoIdeal
    ((h𝒥.tendstoIdeal_idealLim_of_bdd ha₁ hb₁).add
      (h𝒥.tendstoIdeal_idealLim_of_bdd ha₂ hb₂) h𝒥.isFreeIdeal)

/-- Monotonicity of `h𝒥.idealLim` on $\mathcal{J}$-bounded real sequences: if
$\{n \in \mathbb{N} : y_n < x_n\} \in \mathcal{J}$, then
`h𝒥.idealLim x ≤ h𝒥.idealLim y`. -/
theorem IsMaximalFreeIdeal.idealLim_mono_of_bdd {𝒥 : Set (Set ℕ)}
    (h𝒥 : IsMaximalFreeIdeal 𝒥) {x y : ℕ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : {n : ℕ | x n < a₁} ∈ 𝒥) (hb₁ : {n : ℕ | b₁ < x n} ∈ 𝒥)
    (ha₂ : {n : ℕ | y n < a₂} ∈ 𝒥) (hb₂ : {n : ℕ | b₂ < y n} ∈ 𝒥)
    (hle : {n : ℕ | y n < x n} ∈ 𝒥) :
    h𝒥.idealLim x ≤ h𝒥.idealLim y :=
  h𝒥.isFreeIdeal.le_of_tendstoIdeal
    (h𝒥.tendstoIdeal_idealLim_of_bdd ha₁ hb₁)
    (h𝒥.tendstoIdeal_idealLim_of_bdd ha₂ hb₂) hle

end IdealConvergence

end PaperLib.SetTheory.CantorIdeal
