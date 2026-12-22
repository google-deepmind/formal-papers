module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.SetTheory.Descriptive.SuslinBaire
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.SetTheory.Descriptive.EZero

/-!
# Cantor Topology on Ideals, Sierpiński's Theorem, Talagrand's Criterion, and Plewik's Theorem

Topological and descriptive-set-theoretic theory of ideals on $\mathbb{N}$ via the Cantor space
characteristic bijection $\chi : \mathcal{P}(\mathbb{N}) \xrightarrow{\sim} (\mathbb{N} \to
\mathrm{Bool})$: coordinatewise complementation and flip homeomorphisms, Sierpiński's zero–one and
meagreness theorem for Baire-property free ideals, non-Baire-measurability of maximal free ideals
and nonprincipal ultrafilters, the Jalali-Naini–Talagrand finite-interval characterization of
Baire-property free ideals with unbounded block lengths and continuum $\mathcal{I}$-almost disjoint
families, boldface Borel complexity ($\boldsymbol{\Sigma}^0_2$ and $\boldsymbol{\Pi}^0_3$) of
canonical ideals, and Plewik's countable intersection theorem.

## Main declarations

- `PaperLib.SetTheory.CantorIdeal.charSeqEquiv`, `PaperLib.SetTheory.CantorIdeal.complHomeomorph`,
  `PaperLib.SetTheory.CantorIdeal.flipAt_charSeqEquiv`,
  `PaperLib.SetTheory.CantorIdeal.HasCantorBaireProperty`,
  `PaperLib.SetTheory.CantorIdeal.IsCantorMeagre`,
  `PaperLib.SetTheory.CantorIdeal.IsCantorComeagre`, `PaperLib.SetTheory.CantorIdeal.IsCantorBorel`.
- `PaperLib.SetTheory.CantorIdeal.isMeagre_or_mem_residual_of_forall_flipAt_mem`,
  `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal.isCantorMeagre_of_hasCantorBaireProperty`,
  `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal.hasCantorBaireProperty_iff_isCantorMeagre`,
  `PaperLib.SetTheory.CantorIdeal.IsMaximalFreeIdeal.not_hasCantorBaireProperty`.
- `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal.hasCantorBaireProperty_iff_exists_strictMono_Ico`,
  `PaperLib.SetTheory.CantorIdeal.isIdealAD_image_biUnion_Ico`, unbounded Talagrand block lengths
  and continuum-sized $\mathcal{I}$-almost disjoint families (`IsFreeIdeal` extensions).
- `PaperLib.SetTheory.CantorIdeal.isBoldfaceSigma0_two_charSeqEquiv_frechetIdeal`,
  `PaperLib.SetTheory.CantorIdeal.isBoldfaceSigma0_two_charSeqEquiv_summableIdeal`,
  `PaperLib.SetTheory.CantorIdeal.isBoldfacePi0_three_charSeqEquiv_upperDensityZeroIdeal`,
  `PaperLib.SetTheory.CantorIdeal.not_hasCantorBaireProperty_iInter`,
  `PaperLib.SetTheory.CantorIdeal.not_hasCantorBaireProperty_sInter`.

## References

* Rafał Filipów, Jacek Tryba, *Densities for sets of natural numbers vanishing on a given
  family*, arXiv:2309.00982 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SetTheory.CantorIdeal

section CharSeqEquiv

/-- Characteristic sequence bijection $\chi : \mathcal{P}(\alpha) \xrightarrow{\sim}
(\alpha \to \mathrm{Bool})$ sending $A \subseteq \alpha$ to its boolean indicator function and
$x : \alpha \to \mathrm{Bool}$ to $\{a \in \alpha : x(a) = \mathrm{true}\}$. -/
@[expose] noncomputable def charSeqEquiv (α : Type*) : Set α ≃ (α → Bool) where
  toFun A a := @decide (a ∈ A) (Classical.propDecidable _)
  invFun x := {a : α | x a = true}
  left_inv A := by ext a; exact @decide_eq_true_iff (a ∈ A) (Classical.propDecidable _)
  right_inv x := funext fun a ↦ by
    cases h : x a
    · exact (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (by simp [h])
    · exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr (by simp [h])

lemma charSeqEquiv_def (α : Type*) (A : Set α) (a : α) :
    charSeqEquiv α A a = @decide (a ∈ A) (Classical.propDecidable _) := by rfl

@[simp, grind =]
theorem charSeqEquiv_apply_eq_true_iff {α : Type*} {A : Set α} {a : α} :
    charSeqEquiv α A a = true ↔ a ∈ A :=
  @decide_eq_true_iff (a ∈ A) (Classical.propDecidable _)

@[simp, grind =]
theorem charSeqEquiv_apply_eq_false_iff {α : Type*} {A : Set α} {a : α} :
    charSeqEquiv α A a = false ↔ a ∉ A := by
  rw [Bool.eq_false_iff, Ne, charSeqEquiv_apply_eq_true_iff]

@[simp, grind =]
theorem charSeqEquiv_symm_apply {α : Type*} (x : α → Bool) :
    (charSeqEquiv α).symm x = {a : α | x a = true} := by rfl

/-- Image under `charSeqEquiv α` coincides with preimage under `(charSeqEquiv α).symm`. -/
theorem image_charSeqEquiv_eq_preimage {α : Type*} (ℱ : Set (Set α)) :
    charSeqEquiv α '' ℱ = (charSeqEquiv α).symm ⁻¹' ℱ :=
  (charSeqEquiv α).image_eq_preimage_symm ℱ

end CharSeqEquiv

end PaperLib.SetTheory.CantorIdeal

namespace PaperLib.SetTheory.CantorIdeal

section Symmetries

open PiNat

/-- Coordinatewise boolean negation homeomorphism $\Phi : (\alpha \to \mathrm{Bool}) \simeq_t
(\alpha \to \mathrm{Bool})$ sending $x$ to `fun a ↦ !x a`. -/
@[expose] def complHomeomorph (α : Type*) : (α → Bool) ≃ₜ (α → Bool) where
  toFun x a := !x a
  invFun x a := !x a
  left_inv x := by funext a; simp
  right_inv x := by funext a; simp
  continuous_toFun :=
    continuous_pi fun a ↦ continuous_of_discreteTopology.comp (continuous_apply a)
  continuous_invFun :=
    continuous_pi fun a ↦ continuous_of_discreteTopology.comp (continuous_apply a)

lemma complHomeomorph_def (α : Type*) (x : α → Bool) : complHomeomorph α x = fun a ↦ !x a := by rfl

@[simp, grind =]
theorem complHomeomorph_apply {α : Type*} (x : α → Bool) (a : α) :
    complHomeomorph α x a = !x a := by rfl

@[simp, grind =]
theorem complHomeomorph_symm_apply {α : Type*} (x : α → Bool) :
    (complHomeomorph α).symm x = complHomeomorph α x := by rfl

@[simp, grind =]
theorem complHomeomorph_complHomeomorph {α : Type*} (x : α → Bool) :
    complHomeomorph α (complHomeomorph α x) = x :=
  (complHomeomorph α).symm_apply_apply x

/-- Coordinatewise boolean negation intertwines
`PaperLib.SetTheory.CantorIdeal.charSeqEquiv` with set
complementation. -/
@[simp, grind =]
theorem complHomeomorph_charSeqEquiv {α : Type*} (A : Set α) :
    complHomeomorph α (charSeqEquiv α A) = charSeqEquiv α Aᶜ :=
  funext fun a ↦ by rw [Bool.eq_iff_iff]; simp

/-- Flipping the $m$-th coordinate of $\chi(A)$ corresponds to the symmetric difference
$A \triangle \{m\}$. -/
@[simp, grind =]
theorem flipAt_charSeqEquiv (m : ℕ) (A : Set ℕ) :
    flipAt m (charSeqEquiv ℕ A) = charSeqEquiv ℕ (symmDiff A {m}) :=
  funext fun n ↦ by
    rw [Bool.eq_iff_iff]
    rcases eq_or_ne n m with rfl | hne
    · simp [Set.mem_symmDiff]
    · simp [Set.mem_symmDiff, hne]

private lemma mem_of_diff_subset_finset {B : Set (ℕ → Bool)}
    (hflip : ∀ m : ℕ, ∀ x ∈ B, flipAt m x ∈ B) :
    ∀ (s : Finset ℕ) {x y : ℕ → Bool}, x ∈ B → {m : ℕ | x m ≠ y m} ⊆ ↑s → y ∈ B := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y hx hsub
    obtain rfl : x = y := funext fun m ↦ by
      by_contra hne; exact Finset.notMem_empty m (hsub hne)
    exact hx
  | insert a s _ ih =>
    intro x y hx hsub
    by_cases hxa : x a = y a
    · exact ih hx fun m hm ↦ (Finset.mem_insert.mp (hsub hm)).resolve_left fun hma ↦ hm (hma ▸ hxa)
    · refine ih (hflip a x hx) fun m hm ↦ ?_
      rw [Set.mem_ofPred_eq] at hm
      rcases eq_or_ne m a with rfl | hma
      · exfalso; cases hx_val : x m <;> cases hy_val : y m <;> simp_all
      · rw [coe_flipAt, TauCeti.bitFlip_apply_of_ne hma] at hm
        exact (Finset.mem_insert.mp (hsub hm)).resolve_left hma

/-- **Topological zero–one law for coordinate-flip-invariant sets**: a subset $B \subseteq
(\mathbb{N} \to \mathrm{Bool})$ with the Baire property that is closed under every coordinate flip
`flipAt m` is either meagre or comeagre in Cantor space. -/
theorem isMeagre_or_mem_residual_of_forall_flipAt_mem {B : Set (ℕ → Bool)}
    (hB : BaireMeasurableSet B) (hflip : ∀ m : ℕ, ∀ x ∈ B, flipAt m x ∈ B) :
    IsMeagre B ∨ B ∈ residual (ℕ → Bool) := by
  refine TauCeti.isMeagre_or_mem_residual_of_eZero_invariant hB
    (Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _))
  rintro y ⟨x, hxB, hxy_quot⟩
  have hfin : {m : ℕ | x m ≠ y m}.Finite := TauCeti.eZero_iff_finite.mp (Quotient.exact hxy_quot)
  exact mem_of_diff_subset_finset hflip hfin.toFinset hxB fun m hm ↦ hfin.mem_toFinset.mpr hm

end Symmetries

end PaperLib.SetTheory.CantorIdeal

namespace PaperLib.SetTheory.CantorIdeal

section CantorDescriptivePredicates

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ has the *Cantor Baire property* if its
characteristic image $\chi(\mathcal{F})$ is Baire measurable in $\mathbb{N} \to \mathrm{Bool}$. -/
@[expose] def HasCantorBaireProperty (ℱ : Set (Set ℕ)) : Prop :=
  BaireMeasurableSet (charSeqEquiv ℕ '' ℱ)

lemma hasCantorBaireProperty_def (ℱ : Set (Set ℕ)) :
    HasCantorBaireProperty ℱ = BaireMeasurableSet (charSeqEquiv ℕ '' ℱ) := by rfl

@[simp, grind =]
theorem hasCantorBaireProperty_iff {ℱ : Set (Set ℕ)} :
    HasCantorBaireProperty ℱ ↔ BaireMeasurableSet (charSeqEquiv ℕ '' ℱ) := by rfl

/-- Preimage characterization of `PaperLib.SetTheory.CantorIdeal.HasCantorBaireProperty` via
`(charSeqEquiv ℕ).symm`. -/
theorem hasCantorBaireProperty_iff_preimage {ℱ : Set (Set ℕ)} :
    HasCantorBaireProperty ℱ ↔ BaireMeasurableSet ((charSeqEquiv ℕ).symm ⁻¹' ℱ) := by
  rw [hasCantorBaireProperty_iff, image_charSeqEquiv_eq_preimage]

/-- Symmetric-difference characterization of
`PaperLib.SetTheory.CantorIdeal.HasCantorBaireProperty` via open subsets
of
Cantor space. -/
theorem hasCantorBaireProperty_iff_exists_isOpen_isMeagre_symmDiff {ℱ : Set (Set ℕ)} :
    HasCantorBaireProperty ℱ ↔
      ∃ U : Set (ℕ → Bool), IsOpen U ∧ IsMeagre (symmDiff (charSeqEquiv ℕ '' ℱ) U) :=
  Descriptive.baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ is *Cantor-meagre* if its
characteristic image $\chi(\mathcal{F})$ is meagre in $\mathbb{N} \to \mathrm{Bool}$. -/
@[expose] def IsCantorMeagre (ℱ : Set (Set ℕ)) : Prop := IsMeagre (charSeqEquiv ℕ '' ℱ)

lemma isCantorMeagre_def (ℱ : Set (Set ℕ)) :
    IsCantorMeagre ℱ = IsMeagre (charSeqEquiv ℕ '' ℱ) := by rfl

@[simp, grind =]
theorem isCantorMeagre_iff {ℱ : Set (Set ℕ)} :
    IsCantorMeagre ℱ ↔ IsMeagre (charSeqEquiv ℕ '' ℱ) := by rfl

/-- Subfamilies of a Cantor-meagre family are Cantor-meagre. -/
theorem IsCantorMeagre.mono {ℱ 𝒢 : Set (Set ℕ)} (h𝒢 : IsCantorMeagre 𝒢) (hsub : ℱ ⊆ 𝒢) :
    IsCantorMeagre ℱ := IsMeagre.mono (Set.image_mono hsub) h𝒢

/-- Every Cantor-meagre family has the Cantor Baire property. -/
theorem IsCantorMeagre.hasCantorBaireProperty {ℱ : Set (Set ℕ)} (hℱ : IsCantorMeagre ℱ) :
    HasCantorBaireProperty ℱ := IsMeagre.baireMeasurableSet hℱ

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ is *Cantor-comeagre* if its
characteristic image $\chi(\mathcal{F})$ belongs to `residual (ℕ → Bool)`. -/
@[expose] def IsCantorComeagre (ℱ : Set (Set ℕ)) : Prop := charSeqEquiv ℕ '' ℱ ∈ residual (ℕ → Bool)

lemma isCantorComeagre_def (ℱ : Set (Set ℕ)) :
    IsCantorComeagre ℱ = (charSeqEquiv ℕ '' ℱ ∈ residual (ℕ → Bool)) := by rfl

@[simp, grind =]
theorem isCantorComeagre_iff {ℱ : Set (Set ℕ)} :
    IsCantorComeagre ℱ ↔ charSeqEquiv ℕ '' ℱ ∈ residual (ℕ → Bool) := by rfl

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ is *Cantor-Borel* if its
characteristic image $\chi(\mathcal{F})$ is Borel measurable in $\mathbb{N} \to \mathrm{Bool}$. -/
@[expose] def IsCantorBorel (ℱ : Set (Set ℕ)) : Prop := MeasurableSet (charSeqEquiv ℕ '' ℱ)

lemma isCantorBorel_def (ℱ : Set (Set ℕ)) :
    IsCantorBorel ℱ = MeasurableSet (charSeqEquiv ℕ '' ℱ) := by rfl

@[simp, grind =]
theorem isCantorBorel_iff {ℱ : Set (Set ℕ)} :
    IsCantorBorel ℱ ↔ MeasurableSet (charSeqEquiv ℕ '' ℱ) := by rfl

/-- Every Cantor-Borel family has the Cantor Baire property. -/
theorem IsCantorBorel.hasCantorBaireProperty {ℱ : Set (Set ℕ)} (hℱ : IsCantorBorel ℱ) :
    HasCantorBaireProperty ℱ := MeasurableSet.baireMeasurableSet hℱ

private lemma preimage_complHomeomorph_image_charSeqEquiv (ℐ : Set (Set ℕ)) :
    complHomeomorph ℕ ⁻¹' (charSeqEquiv ℕ '' ℐ) =
      charSeqEquiv ℕ '' idealDualFilter ℐ := by
  ext x
  refine ⟨?_, fun ⟨A, hA, hAx⟩ ↦
    ⟨Aᶜ, hA, hAx ▸ (complHomeomorph_charSeqEquiv A).symm⟩⟩
  rintro ⟨B, hB, hBx⟩
  exact ⟨Bᶜ, by simpa using hB, by simpa using congr_arg (complHomeomorph ℕ) hBx⟩

private lemma image_charSeqEquiv_coideal (ℐ : Set (Set ℕ)) :
    charSeqEquiv ℕ '' coideal ℐ = (charSeqEquiv ℕ '' ℐ)ᶜ := by
  ext x
  refine ⟨fun ⟨A, hA, hAx⟩ ⟨B, hB, hBx⟩ ↦ hA ((charSeqEquiv ℕ).injective (hBx.trans hAx.symm) ▸ hB),
    fun hx ↦ ⟨(charSeqEquiv ℕ).symm x,
      fun hmem ↦ hx ⟨_, hmem, (charSeqEquiv ℕ).apply_symm_apply x⟩,
      (charSeqEquiv ℕ).apply_symm_apply x⟩⟩

end CantorDescriptivePredicates

section SierpinskiAndMaximalIdeals

/-- **Sierpiński's theorem**: every free ideal on $\mathbb{N}$ with the Cantor Baire property is
Cantor-meagre. -/
theorem IsFreeIdeal.isCantorMeagre_of_hasCantorBaireProperty {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) (hBP : HasCantorBaireProperty ℐ) : IsCantorMeagre ℐ := by
  have hflip :
      ∀ m : ℕ, ∀ x ∈ charSeqEquiv ℕ '' ℐ, PiNat.flipAt m x ∈ charSeqEquiv ℕ '' ℐ := by
    rintro m _ ⟨A, hA, rfl⟩
    exact flipAt_charSeqEquiv m A ▸ ⟨symmDiff A {m},
      hℐ.subset_mem Set.symmDiff_subset_union (hℐ.union_mem hA (hℐ.singleton_mem m)), rfl⟩
  refine (isMeagre_or_mem_residual_of_forall_flipAt_mem hBP hflip).resolve_right
    fun hres ↦ ?_
  have hres_dual :
      complHomeomorph ℕ ⁻¹' (charSeqEquiv ℕ '' ℐ) ∈ residual (ℕ → Bool) :=
    tendsto_residual_of_isOpenMap (complHomeomorph ℕ).continuous
      (complHomeomorph ℕ).isOpenMap hres
  obtain ⟨_, ⟨A, hA, rfl⟩, hx_dual⟩ :=
    (dense_of_mem_residual (Filter.inter_mem hres hres_dual)).nonempty
  rw [Set.mem_preimage, complHomeomorph_charSeqEquiv,
    (charSeqEquiv ℕ).injective.mem_set_image] at hx_dual
  exact hℐ.univ_notMem (by simpa [Set.union_compl_self] using hℐ.union_mem hA hx_dual)

/-- A free ideal on $\mathbb{N}$ has the Cantor Baire property if and only if it is
Cantor-meagre. -/
theorem IsFreeIdeal.hasCantorBaireProperty_iff_isCantorMeagre {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) : HasCantorBaireProperty ℐ ↔ IsCantorMeagre ℐ :=
  ⟨hℐ.isCantorMeagre_of_hasCantorBaireProperty, IsCantorMeagre.hasCantorBaireProperty⟩

/-- Every free ideal on $\mathbb{N}$ is either Cantor-meagre or lacks the Cantor Baire property. -/
theorem IsFreeIdeal.isCantorMeagre_or_not_hasCantorBaireProperty {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) : IsCantorMeagre ℐ ∨ ¬ HasCantorBaireProperty ℐ :=
  (Classical.em (HasCantorBaireProperty ℐ)).imp hℐ.isCantorMeagre_of_hasCantorBaireProperty id

/-- The dual filter of a free ideal on $\mathbb{N}$ with the Cantor Baire property is
Cantor-meagre. -/
theorem IsFreeIdeal.isCantorMeagre_idealDualFilter_of_hasCantorBaireProperty {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) (hBP : HasCantorBaireProperty ℐ) :
    IsCantorMeagre (idealDualFilter ℐ) := by
  rw [isCantorMeagre_iff, ← preimage_complHomeomorph_image_charSeqEquiv]
  exact (hℐ.isCantorMeagre_of_hasCantorBaireProperty hBP).preimage_of_isOpenMap
    (complHomeomorph ℕ).continuous (complHomeomorph ℕ).isOpenMap

/-- The coideal of a free ideal on $\mathbb{N}$ with the Cantor Baire property is
Cantor-comeagre. -/
theorem IsFreeIdeal.isCantorComeagre_coideal_of_hasCantorBaireProperty {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) (hBP : HasCantorBaireProperty ℐ) : IsCantorComeagre (coideal ℐ) := by
  rw [isCantorComeagre_iff, image_charSeqEquiv_coideal]
  exact hℐ.isCantorMeagre_of_hasCantorBaireProperty hBP

/-- No maximal free ideal on $\mathbb{N}$ has the Cantor Baire property. -/
theorem IsMaximalFreeIdeal.not_hasCantorBaireProperty {ℐ : Set (Set ℕ)}
    (hℐ : IsMaximalFreeIdeal ℐ) : ¬ HasCantorBaireProperty ℐ := by
  intro hBP
  have hm₁ := hℐ.isFreeIdeal.isCantorMeagre_of_hasCantorBaireProperty hBP
  have hm₂ := hℐ.isFreeIdeal.isCantorMeagre_idealDualFilter_of_hasCantorBaireProperty hBP
  have hcover :
      (charSeqEquiv ℕ '' ℐ) ∪ (charSeqEquiv ℕ '' idealDualFilter ℐ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact (hℐ.mem_or_compl_mem ((charSeqEquiv ℕ).symm x)).imp
      (⟨_, ·, (charSeqEquiv ℕ).apply_symm_apply x⟩) (⟨_, ·, (charSeqEquiv ℕ).apply_symm_apply x⟩)
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty (hcover ▸ hm₁.union hm₂)

/-- No nonprincipal ultrafilter carrier `idealDualFilter ℐ` associated to a maximal free ideal on
$\mathbb{N}$ has the Cantor Baire property. -/
theorem IsMaximalFreeIdeal.not_hasCantorBaireProperty_idealDualFilter {ℐ : Set (Set ℕ)}
    (hℐ : IsMaximalFreeIdeal ℐ) : ¬ HasCantorBaireProperty (idealDualFilter ℐ) := by
  intro hBP
  have hpre := hBP.preimage (complHomeomorph ℕ).continuous
    (complHomeomorph ℕ).isOpenMap
  have heq : complHomeomorph ℕ ⁻¹' (charSeqEquiv ℕ '' idealDualFilter ℐ) =
      charSeqEquiv ℕ '' ℐ := by
    rw [← preimage_complHomeomorph_image_charSeqEquiv, ← Set.preimage_comp]
    have hcomp : complHomeomorph ℕ ∘ complHomeomorph ℕ = id :=
      funext complHomeomorph_complHomeomorph
    rw [hcomp, Set.preimage_id]
  refine hℐ.not_hasCantorBaireProperty ?_
  rwa [hasCantorBaireProperty_iff, ← heq]

end SierpinskiAndMaximalIdeals

section TalagrandCharacterization

private def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (binaryWords k).map (false :: ·) ++ (binaryWords k).map (true :: ·)

private lemma mem_binaryWords (s : List Bool) : s ∈ binaryWords s.length := by
  induction s with
  | nil => simp [binaryWords]
  | cons b t ih => cases b <;> simp [binaryWords, ih]

private lemma exists_word_extension_subset_dense_open {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    (hWd : Dense W) (p : List Bool) :
    ∃ u : List Bool, PiNat.wordCylinder (p ++ u) ⊆ W := by
  obtain ⟨x, hxp, hxW⟩ :=
    hWd.inter_open_nonempty _ (PiNat.isOpen_wordCylinder p)
      (PiNat.wordCylinder_nonempty p)
  obtain ⟨-, ⟨z, m, rfl⟩, hxz, hzW⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hxW hWo
  let M : ℕ := max m p.length
  let w' : List Bool := List.ofFn fun i : Fin M ↦ x i
  have hw'_eq : (PiNat.res x M).reverse = w' := PiNat.reverse_res x M
  have hx_cyl : PiNat.cylinder x M ⊆ W := fun y hy ↦
    hzW (PiNat.mem_cylinder_iff.mpr fun i hi ↦
      (PiNat.mem_cylinder_iff.mp hy i (lt_of_lt_of_le hi (le_max_left m p.length))).trans
        (PiNat.mem_cylinder_iff.mp hxz i hi))
  refine ⟨w'.drop p.length, ?_⟩
  have htake : w'.take p.length = p := List.ext_getElem (by simp [w', M]) fun i _ hi₂ ↦ by
    simp only [List.getElem_take, w', List.getElem_ofFn]
    exact PiNat.mem_wordCylinder_iff.mp hxp i hi₂
  have hpref : p ++ w'.drop p.length = w' := by
    nth_rw 1 [← htake]; exact List.take_append_drop p.length w'
  rwa [hpref, ← hw'_eq, PiNat.wordCylinder_reverse_res]

private lemma exists_common_word_for_list {W : Set (ℕ → Bool)} (hWo : IsOpen W) (hWd : Dense W)
    (L : List (List Bool)) (w₀ : List Bool) :
    ∃ w : List Bool, w₀ <+: w ∧ ∀ s ∈ L, PiNat.wordCylinder (s ++ w) ⊆ W := by
  induction L generalizing w₀ with
  | nil => exact ⟨w₀, List.prefix_refl w₀, by simp⟩
  | cons s L' ih =>
    obtain ⟨u, hu⟩ := exists_word_extension_subset_dense_open hWo hWd (s ++ w₀)
    rw [List.append_assoc] at hu
    obtain ⟨w, hw_pref, hwL'⟩ := ih (w₀ ++ u)
    refine ⟨w, (List.prefix_append w₀ u).trans hw_pref, fun t ht ↦ ?_⟩
    rcases List.mem_cons.mp ht with rfl | htL'
    · obtain ⟨v, rfl⟩ := hw_pref
      rw [← List.append_assoc t (w₀ ++ u) v]
      exact (List.prefix_append (t ++ (w₀ ++ u)) v).wordCylinder_subset.trans hu
    · exact hwL' t htL'

private lemma exists_talagrand_block {W : Set (ℕ → Bool)} (hWo : IsOpen W) (hWd : Dense W)
    (K : ℕ) :
    ∃ w : List Bool, 0 < w.length ∧
      ∀ s : List Bool, s.length = K → PiNat.wordCylinder (s ++ w) ⊆ W := by
  obtain ⟨w, hw_pref, hw⟩ := exists_common_word_for_list hWo hWd (binaryWords K) [false]
  have hlen := hw_pref.length_le
  exact ⟨w, by simp at hlen; omega, fun s hs ↦ hw s (hs ▸ mem_binaryWords s)⟩

private lemma exists_antitone_dense_open_disjoint_of_isMeagre {E : Set (ℕ → Bool)}
    (hE : IsMeagre E) :
    ∃ V : ℕ → Set (ℕ → Bool), (∀ n, IsOpen (V n)) ∧ (∀ n, Dense (V n)) ∧
      Antitone V ∧ Disjoint E (⋂ n, V n) := by
  obtain ⟨S, hSo, hSd, hSc, hsub⟩ := mem_residual_iff.mp hE
  have hexU : ∃ U : ℕ → Set (ℕ → Bool),
      (∀ m, IsOpen (U m)) ∧ (∀ m, Dense (U m)) ∧ ⋂ m, U m ⊆ Eᶜ := by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ ↦ dense_univ, by simpa using hsub⟩
    · obtain ⟨U, rfl⟩ := hSc.exists_eq_range hSne
      exact ⟨U, fun m ↦ hSo _ ⟨m, rfl⟩, fun m ↦ hSd _ ⟨m, rfl⟩,
        (Set.sInter_range U).symm ▸ hsub⟩
  obtain ⟨U, hUo, hUd, hUsub⟩ := hexU
  let V : ℕ → Set (ℕ → Bool) := Nat.rec (U 0) fun n Vn ↦ Vn ∩ U (n + 1)
  have hVo : ∀ n, IsOpen (V n) := Nat.rec (hUo 0) fun n ih ↦ ih.inter (hUo (n + 1))
  have hVd : ∀ n, Dense (V n) :=
    Nat.rec (hUd 0) fun n ih ↦ ih.inter_of_isOpen_left (hUd (n + 1)) (hVo n)
  have hVU : ∀ n, V n ⊆ U n := fun n ↦ by cases n <;> simp [V]
  exact ⟨V, hVo, hVd, antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left,
    Set.disjoint_left.mpr fun _ hxE hxV ↦
      hUsub (Set.mem_iInter.mpr fun m ↦ hVU m (Set.mem_iInter.mp hxV m)) hxE⟩

private lemma isMeagre_of_strictMono_finite_Ico {ℐ : Set (Set ℕ)} {k : ℕ → ℕ} (hk : StrictMono k)
    (hfin : ∀ A ∈ ℐ, {n : ℕ | Set.Ico (k n) (k (n + 1)) ⊆ A}.Finite) :
    IsCantorMeagre ℐ := by
  let F : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋂ (n : ℕ) (_ : m ≤ n), ⋃ j ∈ Finset.Ico (k n) (k (n + 1)), {x : ℕ → Bool | x j = false}
  have hF_closed : ∀ m, IsClosed (F m) := fun m ↦
    isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦
        isClosed_singleton.preimage (continuous_apply j)
  have hF_nd : ∀ m, IsNowhereDense (F m) := fun m ↦ by
    rw [(hF_closed m).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨-, ⟨z, ℓ, rfl⟩, -, hzF⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
        hx isOpen_interior
    let y : ℕ → Bool := fun i ↦ if i < ℓ then z i else true
    have hyF : y ∈ F m := interior_subset
      (hzF (PiNat.mem_cylinder_iff.mpr fun i hi ↦ by simp [y, hi]))
    have hy_ex :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hyF (max m ℓ)) (le_max_left m ℓ)
    simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_ofPred_eq] at hy_ex
    obtain ⟨j, ⟨hkj, _⟩, hyj⟩ := hy_ex
    have hℓj : ¬ j < ℓ := not_lt.mpr ((le_max_right m ℓ).trans ((hk.id_le _).trans hkj))
    simp [y, hℓj] at hyj
  refine (isMeagre_iUnion fun m ↦ (hF_nd m).isMeagre).mono ?_
  rintro _ ⟨A, hA, rfl⟩
  have hSA := hfin A hA
  refine Set.mem_iUnion.mpr ⟨hSA.toFinset.sup id + 1,
    Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun hmn ↦ ?_⟩
  have hn_not : ¬ Set.Ico (k n) (k (n + 1)) ⊆ A := fun hsub ↦ by
    have hle : n ≤ hSA.toFinset.sup id := Finset.le_sup (f := id) (hSA.mem_toFinset.mpr hsub)
    omega
  obtain ⟨j, hjIco, hjA⟩ := Set.not_subset.mp hn_not
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr hjIco,
    charSeqEquiv_apply_eq_false_iff.mpr hjA⟩⟩

/-- **Jalali-Naini–Talagrand theorem**: a free ideal $\mathcal{I}$ on $\mathbb{N}$ has the Cantor
Baire property if and only if there exists a strictly increasing sequence $k : \mathbb{N} \to
\mathbb{N}$ such that every subset $A \subseteq \mathbb{N}$ containing $[k_n, k_{n+1})$ for
infinitely many $n \in \mathbb{N}$ belongs to `coideal ℐ`. -/
theorem IsFreeIdeal.hasCantorBaireProperty_iff_exists_strictMono_Ico {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) :
    HasCantorBaireProperty ℐ ↔
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ A : Set ℕ, {n : ℕ | Set.Ico (k n) (k (n + 1)) ⊆ A}.Infinite → A ∈ coideal ℐ := by
  constructor
  · intro hBP
    obtain ⟨V, hVo, hVd, hVanti, hVdisj⟩ :=
      exists_antitone_dense_open_disjoint_of_isMeagre
        (hℐ.isCantorMeagre_of_hasCantorBaireProperty hBP)
    choose block hblock_pos hblock_sub using fun n K ↦ exists_talagrand_block (hVo n) (hVd n) K
    let pref : ℕ → List Bool := Nat.rec [] fun n p ↦ p ++ block n p.length
    let k : ℕ → ℕ := fun n ↦ (pref n).length
    let w : ℕ → List Bool := fun n ↦ block n (k n)
    have hk_succ : ∀ n, k (n + 1) = k n + (w n).length := fun n ↦ by simp [k, pref, w]
    have hk : StrictMono k := strictMono_nat_of_lt_succ fun n ↦ by
      rw [hk_succ n]; exact Nat.lt_add_of_pos_right (hblock_pos n (k n))
    have hpref_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → pref m₁ <+: pref m₂ := fun hle ↦
      Nat.le_induction (List.prefix_refl _) (fun _ _ ih ↦ ih.trans (List.prefix_append _ _)) _ hle
    let z : ℕ → Bool := fun j ↦
      (pref (j + 1))[j]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hk.id_le (j + 1)))
    have hz_Ico : ∀ (n j : ℕ) (h₁ : k n ≤ j) (h₂ : j < k (n + 1)),
        z j = (w n)[j - k n]'(by have := hk_succ n; omega) := fun n j h₁ h₂ ↦
      (le_total (j + 1) (n + 1)).elim
        (fun hle ↦ ((hpref_mono hle).getElem _).trans (List.getElem_append_right h₁))
        (fun hle ↦ (((hpref_mono hle).getElem h₂).symm).trans (List.getElem_append_right h₁))
    let Z : Set ℕ := (charSeqEquiv ℕ).symm z
    have hZ_char : charSeqEquiv ℕ Z = z := (charSeqEquiv ℕ).apply_symm_apply z
    refine ⟨k, hk, fun A hA_inf hA_mem ↦ ?_⟩
    let y : ℕ → Bool := charSeqEquiv ℕ (A ∩ Z)
    have hy_mem_V : ∀ n : ℕ, Set.Ico (k n) (k (n + 1)) ⊆ A → y ∈ V n := fun n hnA ↦ by
      let s : List Bool := List.ofFn fun i : Fin (k n) ↦ y i
      have hs_len : s.length = k n := List.length_ofFn
      refine hblock_sub n (k n) s hs_len (PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_)
      rcases lt_or_ge i s.length with his | his
      · rw [List.getElem_append_left his]; simp [s]
      · rw [List.getElem_append_right his]
        have hi₁ : k n ≤ i := hs_len ▸ his
        have hi₂ : i < k (n + 1) := by
          rw [List.length_append, hs_len] at hi; simpa [hk_succ n] using hi
        have hiA : i ∈ A := hnA ⟨hi₁, hi₂⟩
        have hyz : y i = z i := by rw [← hZ_char, Bool.eq_iff_iff]; simp [y, hiA]
        rw [hyz, hz_Ico n i hi₁ hi₂]; congr 1; rw [hs_len]
    have hy_inter : y ∈ ⋂ m : ℕ, V m := Set.mem_iInter.mpr fun m ↦ by
      obtain ⟨n, hnS, hmn⟩ := hA_inf.exists_gt m
      exact hVanti hmn.le (hy_mem_V n hnS)
    exact Set.disjoint_left.mp hVdisj
      ⟨A ∩ Z, hℐ.subset_mem Set.inter_subset_left hA_mem, rfl⟩ hy_inter
  · rintro ⟨k, hk, hco⟩
    exact (isMeagre_of_strictMono_finite_Ico hk
      fun A hA ↦ Set.not_infinite.mp fun hinf ↦ hco A hinf hA).hasCantorBaireProperty

/-- Dual finiteness formulation of the Jalali-Naini–Talagrand theorem: a free ideal $\mathcal{I}$
on $\mathbb{N}$ has the Cantor Baire property if and only if there exists a strictly increasing
sequence $k : \mathbb{N} \to \mathbb{N}$ such that every $A \in \mathcal{I}$ contains only finitely
many intervals $[k_n, k_{n+1})$. -/
theorem IsFreeIdeal.hasCantorBaireProperty_iff_exists_strictMono_finite_Ico {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) :
    HasCantorBaireProperty ℐ ↔
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ A ∈ ℐ, {n : ℕ | Set.Ico (k n) (k (n + 1)) ⊆ A}.Finite := by
  rw [hℐ.hasCantorBaireProperty_iff_exists_strictMono_Ico]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦
    ⟨fun h A hA ↦ Set.not_infinite.mp fun hinf ↦ h A hinf hA,
      fun h A hinf hA ↦ hinf (h A hA)⟩

end TalagrandCharacterization

section UnboundedGapsAndContinuumAD

private lemma strictMono_sub_le {r : ℕ → ℕ} (hr : StrictMono r) {a b : ℕ} (hab : a ≤ b) :
    b - a ≤ r b - r a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hle ih =>
    have hlt : r b < r (b + 1) := hr (Nat.lt_succ_self b)
    have hale : r a ≤ r b := hr.monotone hle; omega

/-- Every free ideal $\mathcal{I}$ on $\mathbb{N}$ with the Cantor Baire property admits a strictly
increasing Talagrand cutpoint sequence $k : \mathbb{N} \to \mathbb{N}$ whose block lengths
$k(n + 1) - k(n)$ diverge to $+\infty$. -/
theorem IsFreeIdeal.exists_strictMono_tendsto_sub_atTop_of_hasCantorBaireProperty
    {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ) (hBP : HasCantorBaireProperty ℐ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Filter.Tendsto (fun n ↦ k (n + 1) - k n) Filter.atTop Filter.atTop ∧
      ∀ A : Set ℕ, {n : ℕ | Set.Ico (k n) (k (n + 1)) ⊆ A}.Infinite → A ∈ coideal ℐ := by
  obtain ⟨r, hr, hrco⟩ := hℐ.hasCantorBaireProperty_iff_exists_strictMono_Ico.mp hBP
  have hsq : StrictMono (fun n : ℕ ↦ n * n) := fun _ _ hab ↦ Nat.mul_self_lt_mul_self hab
  refine ⟨fun n ↦ r (n * n), hr.comp hsq,
    Filter.tendsto_atTop_mono (fun n ↦ ?_) Filter.tendsto_id, fun A hA_inf ↦ hrco A ?_⟩
  · have hdiff := strictMono_sub_le hr (hsq.monotone (Nat.le_add_right n 1))
    have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    dsimp only [id]; omega
  · refine (hA_inf.image hsq.injective.injOn).mono ?_
    rintro _ ⟨n, hnS, rfl⟩
    exact (Set.Ico_subset_Ico_right (hr.monotone (by nlinarith))).trans hnS

private lemma mem_biUnion_Ico_apply_iff {k : ℕ → ℕ} (hk : StrictMono k) {S : Set ℕ} {m : ℕ} :
    k m ∈ (⋃ n ∈ S, Set.Ico (k n) (k (n + 1))) ↔ m ∈ S := by
  simp only [Set.mem_iUnion, Set.mem_Ico]
  refine ⟨fun ⟨n, hnS, hle, hlt⟩ ↦ ?_, fun hm ↦ ⟨m, hm, le_rfl, hk (Nat.lt_succ_self m)⟩⟩
  exact le_antisymm (Nat.lt_succ_iff.mp (hk.lt_iff_lt.mp hlt)) (hk.le_iff_le.mp hle) ▸ hnS

private lemma biUnion_Ico_inter {k : ℕ → ℕ} (hk : StrictMono k) (S T : Set ℕ) :
    (⋃ n ∈ S, Set.Ico (k n) (k (n + 1))) ∩ (⋃ m ∈ T, Set.Ico (k m) (k (m + 1))) =
      ⋃ n ∈ S ∩ T, Set.Ico (k n) (k (n + 1)) := by
  ext j; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ico]
  refine ⟨?_, fun ⟨n, ⟨hnS, hnT⟩, hn₁, hn₂⟩ ↦ ⟨⟨n, hnS, hn₁, hn₂⟩, ⟨n, hnT, hn₁, hn₂⟩⟩⟩
  rintro ⟨⟨n, hnS, hn₁, hn₂⟩, ⟨m, hmT, hm₁, hm₂⟩⟩
  obtain rfl : n = m := le_antisymm
    (Nat.lt_succ_iff.mp (hk.lt_iff_lt.mp (lt_of_le_of_lt hn₁ hm₂)))
    (Nat.lt_succ_iff.mp (hk.lt_iff_lt.mp (lt_of_le_of_lt hm₁ hn₂)))
  exact ⟨n, ⟨hnS, hmT⟩, hn₁, hn₂⟩

/-- For a strictly increasing sequence $k : \mathbb{N} \to \mathbb{N}$, the interval-union map
$S \mapsto \bigcup_{n \in S} [k_n, k_{n+1})$ is injective on $\mathcal{P}(\mathbb{N})$. -/
theorem biUnion_Ico_injective {k : ℕ → ℕ} (hk : StrictMono k) :
    Function.Injective (fun S : Set ℕ ↦ ⋃ n ∈ S, Set.Ico (k n) (k (n + 1))) := by
  intro S T hST; dsimp only at hST; ext m
  rw [← mem_biUnion_Ico_apply_iff hk, hST, mem_biUnion_Ico_apply_iff hk]

/-- Transporting any family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ along the interval-union
map $S \mapsto \bigcup_{n \in S} [k_n, k_{n+1})$ for strictly increasing $k$ preserves
cardinality. -/
theorem mk_image_biUnion_Ico {k : ℕ → ℕ} (hk : StrictMono k) (ℱ : Set (Set ℕ)) :
    Cardinal.mk ((fun S : Set ℕ ↦ ⋃ n ∈ S, Set.Ico (k n) (k (n + 1))) '' ℱ) =
      Cardinal.mk ℱ :=
  Cardinal.mk_image_eq (biUnion_Ico_injective hk)

/-- Transporting a `frechetIdeal ℕ`-almost disjoint family along $S \mapsto \bigcup_{n \in S}
[k_n, k_{n+1})$ for a Talagrand sequence $k$ of a free ideal $\mathcal{I}$ produces an
$\mathcal{I}$-almost disjoint family. -/
theorem isIdealAD_image_biUnion_Ico {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ) {k : ℕ → ℕ}
    (hk : StrictMono k)
    (hco : ∀ A : Set ℕ, {n : ℕ | Set.Ico (k n) (k (n + 1)) ⊆ A}.Infinite → A ∈ coideal ℐ)
    {ℱ : Set (Set ℕ)} (hℱ : IsIdealAD (frechetIdeal ℕ) ℱ) :
    IsIdealAD ℐ ((fun S : Set ℕ ↦ ⋃ n ∈ S, Set.Ico (k n) (k (n + 1))) '' ℱ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    have hS_inf : S.Infinite := by simpa using hℱ.notMem_of_mem hS
    exact hco _ (hS_inf.mono fun n hn ↦
      Set.subset_biUnion_of_mem (u := fun m ↦ Set.Ico (k m) (k (m + 1))) hn)
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
    have hST_fin : (S ∩ T).Finite := hℱ.inter_mem hS hT fun hEq ↦ hne (hEq ▸ rfl)
    rw [biUnion_Ico_inter hk]
    exact hℐ.finite_mem (hST_fin.biUnion fun _ _ ↦ Set.finite_Ico _ _)

/-- Every free ideal $\mathcal{I}$ on $\mathbb{N}$ with the Cantor Baire property admits an
$\mathcal{I}$-almost disjoint family of cardinality $\mathfrak{c}$. -/
theorem IsFreeIdeal.exists_card_continuum_isIdealAD_of_hasCantorBaireProperty
    {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ) (hBP : HasCantorBaireProperty ℐ) :
    ∃ 𝒜 : Set (Set ℕ), IsIdealAD ℐ 𝒜 ∧ Cardinal.mk 𝒜 = Cardinal.continuum := by
  obtain ⟨k, hk, hco⟩ := hℐ.hasCantorBaireProperty_iff_exists_strictMono_Ico.mp hBP
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_card_continuum_isIdealAD_frechetIdeal
  exact ⟨(fun S : Set ℕ ↦ ⋃ n ∈ S, Set.Ico (k n) (k (n + 1))) '' ℱ,
    isIdealAD_image_biUnion_Ico hℐ hk hco hℱ, (mk_image_biUnion_Ico hk ℱ).trans hcard⟩

/-- Every free ideal $\mathcal{I}$ on $\mathbb{N}$ with the Cantor Baire property admits a maximal
$\mathcal{I}$-almost disjoint family of cardinality $\mathfrak{c}$. -/
theorem IsFreeIdeal.exists_card_continuum_isMaximalIdealAD_of_hasCantorBaireProperty
    {ℐ : Set (Set ℕ)} (hℐ : IsFreeIdeal ℐ) (hBP : HasCantorBaireProperty ℐ) :
    ∃ ℳ : Set (Set ℕ), IsMaximalIdealAD ℐ ℳ ∧ Cardinal.mk ℳ = Cardinal.continuum := by
  obtain ⟨𝒜, h𝒜, hcard⟩ := hℐ.exists_card_continuum_isIdealAD_of_hasCantorBaireProperty hBP
  obtain ⟨ℳ, hℳ, -, hℳ_card⟩ := h𝒜.exists_subset_isMaximalIdealAD_card_continuum hcard
  exact ⟨ℳ, hℳ, hℳ_card⟩

end UnboundedGapsAndContinuumAD

section CanonicalIdealsComplexity

private lemma isClosed_of_eq_on_Iio {S : Set (ℕ → Bool)} (K : ℕ)
    (hS : ∀ ⦃x y : ℕ → Bool⦄, (∀ i < K, x i = y i) → x ∈ S → y ∈ S) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset
    ((PiNat.isOpen_cylinder _ x K).mem_nhds (PiNat.self_mem_cylinder x K))
      fun y hy hyS ↦
      hx (hS (fun i hi ↦ PiNat.mem_cylinder_iff.mp hy i hi) hyS)

/-- The characteristic image of the Fréchet ideal `frechetIdeal ℕ` belongs to
$\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) in Cantor space. -/
theorem isBoldfaceSigma0_two_charSeqEquiv_frechetIdeal :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 (charSeqEquiv ℕ '' frechetIdeal ℕ) := by
  rw [PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun m ↦ ⋂ (n : ℕ) (_ : m ≤ n), {x : ℕ → Bool | x n = false},
    fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_apply n), ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨hA.toFinset.sup id + 1, fun n hmn ↦ charSeqEquiv_apply_eq_false_iff.mpr fun hnA ↦ ?_⟩
    have hle : n ≤ hA.toFinset.sup id := Finset.le_sup (f := id) (hA.mem_toFinset.mpr hnA)
    omega
  · rintro ⟨m, hm⟩
    refine ⟨(charSeqEquiv ℕ).symm x, (Set.finite_Iio m).subset fun n hn ↦
      lt_of_not_ge fun hmn ↦ Bool.noConfusion (hn.symm.trans (hm n hmn)),
      (charSeqEquiv ℕ).apply_symm_apply x⟩

/-- The Fréchet ideal `frechetIdeal ℕ` is Cantor-Borel. -/
theorem isCantorBorel_frechetIdeal : IsCantorBorel (frechetIdeal ℕ) :=
  isBoldfaceSigma0_two_charSeqEquiv_frechetIdeal.measurableSet

/-- The Fréchet ideal `frechetIdeal ℕ` has the Cantor Baire property. -/
theorem hasCantorBaireProperty_frechetIdeal : HasCantorBaireProperty (frechetIdeal ℕ) :=
  isCantorBorel_frechetIdeal.hasCantorBaireProperty

/-- The Fréchet ideal `frechetIdeal ℕ` is Cantor-meagre. -/
theorem isCantorMeagre_frechetIdeal : IsCantorMeagre (frechetIdeal ℕ) :=
  isFreeIdeal_frechetIdeal.isCantorMeagre_of_hasCantorBaireProperty
    hasCantorBaireProperty_frechetIdeal

/-- For any nonnegative weight sequence $f : \mathbb{N} \to \mathbb{R}$, the characteristic image of
the summable ideal `summableIdeal f` belongs to $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) in Cantor
space. -/
theorem isBoldfaceSigma0_two_charSeqEquiv_summableIdeal {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 (charSeqEquiv ℕ '' summableIdeal f) := by
  rw [PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun M ↦ ⋂ N : ℕ,
      {x : ℕ → Bool | ∑ n ∈ Finset.range N, (if x n then f n else 0) ≤ (M : ℝ)},
    fun M ↦ isClosed_iInter fun N ↦ isClosed_of_eq_on_Iio N fun x y hxy hx ↦
      (Finset.sum_congr rfl fun n hn ↦ by rw [hxy n (Finset.mem_range.mp hn)]).trans_le hx, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  have hind_eq : ∀ (A : Set ℕ) (n : ℕ),
      (if charSeqEquiv ℕ A n then f n else 0) = A.indicator f n := fun A n ↦ by
    by_cases hn : n ∈ A <;> simp [hn]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [mem_summableIdeal_iff_indicator] at hA
    refine ⟨⌈∑' n, A.indicator f n⌉₊, fun N ↦ ?_⟩
    simp_rw [hind_eq]
    exact (hA.sum_le_tsum (Finset.range N) fun n _ ↦
      Set.indicator_nonneg (fun k _ ↦ hf k) n).trans (Nat.le_ceil _)
  · rintro ⟨M, hM⟩
    let A : Set ℕ := (charSeqEquiv ℕ).symm x
    have hxA : charSeqEquiv ℕ A = x := (charSeqEquiv ℕ).apply_symm_apply x
    refine ⟨A, mem_summableIdeal_iff_indicator.mpr
      (summable_of_sum_range_le (c := (M : ℝ))
        (fun n ↦ Set.indicator_nonneg (fun k _ ↦ hf k) n)
        fun N ↦ (Finset.sum_congr rfl fun n _ ↦ by rw [← hind_eq A n, hxA]).trans_le (hM N)), hxA⟩

/-- For any nonnegative weight sequence $f : \mathbb{N} \to \mathbb{R}$, `summableIdeal f` is
Cantor-Borel. -/
theorem isCantorBorel_summableIdeal {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    IsCantorBorel (summableIdeal f) :=
  (isBoldfaceSigma0_two_charSeqEquiv_summableIdeal hf).measurableSet

/-- For any nonnegative weight sequence $f : \mathbb{N} \to \mathbb{R}$, `summableIdeal f` has the
Cantor Baire property. -/
theorem hasCantorBaireProperty_summableIdeal {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    HasCantorBaireProperty (summableIdeal f) :=
  (isCantorBorel_summableIdeal hf).hasCantorBaireProperty

/-- For any nonnegative non-summable weight sequence $f : \mathbb{N} \to \mathbb{R}$,
`summableIdeal f` is Cantor-meagre. -/
theorem isCantorMeagre_summableIdeal {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hf_not_summable : ¬ Summable f) : IsCantorMeagre (summableIdeal f) :=
  (isFreeIdeal_summableIdeal hf hf_not_summable).isCantorMeagre_of_hasCantorBaireProperty
    (hasCantorBaireProperty_summableIdeal hf)

private lemma prefixCardIcc_eq_sum_charSeqEquiv (A : Set ℕ) (N : ℕ) :
    Dynamics.prefixCardIcc A N = ∑ j ∈ Finset.Icc 1 N, if charSeqEquiv ℕ A j then 1 else 0 := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ A <;> simp [hj]

private lemma upperNaturalDensity_eq_zero_iff_forall_nat {A : Set ℕ} :
    Dynamics.upperNaturalDensity A = 0 ↔
      ∀ p : ℕ, ∃ N₀ : ℕ, ∀ k : ℕ,
        (Dynamics.prefixCardIcc A (N₀ + 1 + k) : ℝ) ≤
          ((N₀ + 1 + k : ℕ) : ℝ) / ((p : ℝ) + 1) := by
  constructor
  · intro hd p
    have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hlt : Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ))
        Filter.atTop < 1 / ((p : ℝ) + 1) := by
      rw [← Dynamics.upperNaturalDensity_def, hd]; positivity
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt hlt (Dynamics.isBoundedUnder_prefixCardIcc_div A))
    refine ⟨N₀, fun k ↦ ?_⟩
    have hN_pos : (0 : ℝ) < ((N₀ + 1 + k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N₀ + 1 + k by omega)
    have hdiv := (div_le_div_iff₀ hN_pos hp_pos).mp (hN₀ (N₀ + 1 + k) (by omega)).le
    rw [le_div_iff₀ hp_pos]; linarith
  · intro hall
    refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg A)
    by_contra! hd_pos
    let p : ℕ := ⌈1 / Dynamics.upperNaturalDensity A⌉₊
    have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    obtain ⟨N₀, hN₀⟩ := hall p
    have hd_le : Dynamics.upperNaturalDensity A ≤ 1 / ((p : ℝ) + 1) :=
      Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc
        (Filter.eventually_atTop.mpr ⟨N₀ + 1, fun N hN ↦ by
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          have hle := hN₀ (N - (N₀ + 1))
          have hN_eq : N₀ + 1 + (N - (N₀ + 1)) = N := by omega
          rw [hN_eq, le_div_iff₀ hp_pos] at hle
          rw [div_le_div_iff₀ hN_pos hp_pos]; linarith⟩)
    have hceil : 1 / Dynamics.upperNaturalDensity A ≤ (p : ℝ) := Nat.le_ceil _
    have h2 := (div_lt_iff₀ hd_pos).mp (show 1 / Dynamics.upperNaturalDensity A < p + 1 by linarith)
    have hle_p := (le_div_iff₀ hp_pos).mp hd_le; linarith

/-- The characteristic image of `upperDensityZeroIdeal` belongs to $\boldsymbol{\Pi}^0_3$
($F_{\sigma\delta}$) in Cantor space. -/
theorem isBoldfacePi0_three_charSeqEquiv_upperDensityZeroIdeal :
    PaperLib.Descriptive.IsBoldfacePi0 3 (charSeqEquiv ℕ '' upperDensityZeroIdeal) := by
  let C : ℕ → ℕ → Set (ℕ → Bool) := fun p N ↦
    {x : ℕ → Bool |
      ((∑ j ∈ Finset.Icc 1 N, if x j then 1 else 0 : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) + 1)}
  have hC_closed : ∀ p N, IsClosed (C p N) := fun p N ↦
    isClosed_of_eq_on_Iio (N + 1) fun x y hxy hx ↦
      (congr_arg Nat.cast (Finset.sum_congr rfl fun j hj ↦ by
        rw [hxy j (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)])).trans_le hx
  have hEq : charSeqEquiv ℕ '' upperDensityZeroIdeal =
      ⋂ p : ℕ, ⋃ N₀ : ℕ, ⋂ k : ℕ, C p (N₀ + 1 + k) := by
    ext x; simp only [Set.mem_iInter, Set.mem_iUnion, C, Set.mem_ofPred_eq]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨A, hA, rfl⟩ p
      obtain ⟨N₀, hN₀⟩ := (upperNaturalDensity_eq_zero_iff_forall_nat.mp
        (mem_upperDensityZeroIdeal_iff.mp hA)) p
      exact ⟨N₀, fun k ↦ prefixCardIcc_eq_sum_charSeqEquiv A (N₀ + 1 + k) ▸ hN₀ k⟩
    · let A : Set ℕ := (charSeqEquiv ℕ).symm x
      have hxA : charSeqEquiv ℕ A = x := (charSeqEquiv ℕ).apply_symm_apply x
      refine ⟨A, mem_upperDensityZeroIdeal_iff.mpr
        (upperNaturalDensity_eq_zero_iff_forall_nat.mpr fun p ↦ ?_), hxA⟩
      obtain ⟨N₀, hN₀⟩ := hx p
      exact ⟨N₀, fun k ↦ by rw [prefixCardIcc_eq_sum_charSeqEquiv, hxA]; exact hN₀ k⟩
  rw [hEq]
  refine PaperLib.Descriptive.IsBoldfacePi0.iInter_nat fun p ↦
    (PaperLib.Descriptive.IsBoldfaceSigma0.iUnion_nat fun N₀ ↦
      (PaperLib.Descriptive.IsBoldfacePi0.iInter_nat fun k ↦
        PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr
          (hC_closed p (N₀ + 1 + k))).isBoldfaceSigma0_succ
      ).isBoldfacePi0_succ

/-- The upper-density-zero ideal `upperDensityZeroIdeal` is Cantor-Borel. -/
theorem isCantorBorel_upperDensityZeroIdeal : IsCantorBorel upperDensityZeroIdeal :=
  isBoldfacePi0_three_charSeqEquiv_upperDensityZeroIdeal.measurableSet

/-- The upper-density-zero ideal `upperDensityZeroIdeal` has the Cantor Baire property. -/
theorem hasCantorBaireProperty_upperDensityZeroIdeal :
    HasCantorBaireProperty upperDensityZeroIdeal :=
  isCantorBorel_upperDensityZeroIdeal.hasCantorBaireProperty

/-- The upper-density-zero ideal `upperDensityZeroIdeal` is Cantor-meagre. -/
theorem isCantorMeagre_upperDensityZeroIdeal : IsCantorMeagre upperDensityZeroIdeal :=
  isFreeIdeal_upperDensityZeroIdeal.isCantorMeagre_of_hasCantorBaireProperty
    hasCantorBaireProperty_upperDensityZeroIdeal

end CanonicalIdealsComplexity

section PlewikIntersection

private lemma exists_coarsened_witness_of_not_hasCantorBaireProperty {ℐ : Set (Set ℕ)}
    (hℐ : IsFreeIdeal ℐ) (hBP : ¬ HasCantorBaireProperty ℐ) {k : ℕ → ℕ} (hk : StrictMono k)
    {S : Set ℕ} (hS : S.Infinite) :
    ∃ B ∈ ℐ, ∃ S' : Set ℕ, S'.Infinite ∧ S' ⊆ S ∧
      ∀ n ∈ S', Set.Ico (k n) (k (n + 1)) ⊆ B := by
  let s : ℕ → ℕ := Nat.nth (· ∈ S)
  have hs_mono : StrictMono s := Nat.nth_strictMono hS
  have hs_mem : ∀ i, s i ∈ S := Nat.nth_mem_of_infinite hS
  let r : ℕ → ℕ := fun i ↦ k (s i)
  have hnot_all : ¬ ∀ B ∈ ℐ, {i : ℕ | Set.Ico (r i) (r (i + 1)) ⊆ B}.Finite := fun hall ↦
    hBP (hℐ.hasCantorBaireProperty_iff_exists_strictMono_finite_Ico.mpr ⟨r, hk.comp hs_mono, hall⟩)
  push Not at hnot_all
  obtain ⟨B, hBℐ, hT⟩ := hnot_all
  have hT_inf : {i : ℕ | Set.Ico (r i) (r (i + 1)) ⊆ B}.Infinite := hT
  refine ⟨B, hBℐ, s '' {i : ℕ | Set.Ico (r i) (r (i + 1)) ⊆ B},
    hT_inf.image hs_mono.injective.injOn, ?_, ?_⟩
  · rintro _ ⟨i, -, rfl⟩; exact hs_mem i
  · rintro _ ⟨i, hiT, rfl⟩
    exact (Set.Ico_subset_Ico_right (hk.monotone (hs_mono (Nat.lt_succ_self i)))).trans hiT

/-- **Plewik's theorem**: the intersection of any nonempty countable indexed family of free ideals
on $\mathbb{N}$, none of which has the Cantor Baire property, lacks the Cantor Baire property. -/
theorem not_hasCantorBaireProperty_iInter {ι : Type*} [Nonempty ι] [Countable ι]
    {ℐ : ι → Set (Set ℕ)} (hℐ : ∀ i, IsFreeIdeal (ℐ i))
    (hBP : ∀ i, ¬ HasCantorBaireProperty (ℐ i)) :
    ¬ HasCantorBaireProperty (⋂ i, ℐ i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let ℐ' : ℕ → Set (Set ℕ) := fun m ↦ ℐ (e m)
  have hInter_eq : (⋂ i, ℐ i) = ⋂ m : ℕ, ℐ' m := by
    ext A; simp only [Set.mem_iInter, ℐ']
    exact ⟨fun h m ↦ h (e m), fun h i ↦ let ⟨m, hm⟩ := he i; hm ▸ h m⟩
  rw [hInter_eq]
  have h𝒦 : IsFreeIdeal (⋂ m : ℕ, ℐ' m) := isFreeIdeal_iInter fun m ↦ hℐ (e m)
  intro h𝒦_BP
  obtain ⟨k, hk, hco⟩ := h𝒦.hasCantorBaireProperty_iff_exists_strictMono_Ico.mp h𝒦_BP
  choose Bw hBw_mem Sw hSw_inf hSw_sub hSw_Ico using fun (m : ℕ) (S : {T : Set ℕ // T.Infinite}) ↦
    exists_coarsened_witness_of_not_hasCantorBaireProperty (hℐ (e m)) (hBP (e m)) hk S.property
  let U₀ : {T : Set ℕ // T.Infinite} := ⟨Set.univ, Set.infinite_univ⟩
  let Sseq : ℕ → {T : Set ℕ // T.Infinite} :=
    Nat.rec ⟨Sw 0 U₀, hSw_inf 0 U₀⟩ fun m Sm ↦ ⟨Sw (m + 1) Sm, hSw_inf (m + 1) Sm⟩
  let Bseq : ℕ → Set ℕ := fun m ↦ match m with | 0 => Bw 0 U₀ | m + 1 => Bw (m + 1) (Sseq m)
  have hB_mem : ∀ m, Bseq m ∈ ℐ' m := fun m ↦ by cases m <;> exact hBw_mem _ _
  have hB_sub : ∀ m, ∀ n ∈ (Sseq m).val, Set.Ico (k n) (k (n + 1)) ⊆ Bseq m := fun m ↦ by
    cases m <;> exact hSw_Ico _ _
  have hS_anti : Antitone (fun m ↦ (Sseq m).val) :=
    antitone_nat_of_succ_le fun m ↦ hSw_sub (m + 1) (Sseq m)
  choose next hnext_mem hnext_gt using fun (j : ℕ) (d : ℕ) ↦ (Sseq (j + 1)).property.exists_gt d
  let diag : ℕ → ℕ := Nat.rec (Classical.choose (Sseq 0).property.nonempty) next
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun j ↦ hnext_gt j (diag j)
  have hdiag_mem : ∀ j, diag j ∈ (Sseq j).val :=
    Nat.rec (Classical.choose_spec (Sseq 0).property.nonempty) fun j _ ↦ hnext_mem j (diag j)
  let A : Set ℕ := ⋃ j : ℕ, Set.Ico (k (diag j)) (k (diag j + 1))
  have hA_notMem : A ∉ ⋂ m : ℕ, ℐ' m := by
    refine hco A ((Set.infinite_range_of_injective hdiag_mono.injective).mono ?_)
    rintro _ ⟨j, rfl⟩
    exact Set.subset_iUnion (fun i ↦ Set.Ico (k (diag i)) (k (diag i + 1))) j
  refine hA_notMem (Set.mem_iInter.mpr fun m ↦ ?_)
  have hsub : A ⊆ (⋃ j ∈ Finset.range m, Set.Ico (k (diag j)) (k (diag j + 1))) ∪ Bseq m :=
    Set.iUnion_subset fun j ↦ (lt_or_ge j m).elim
      (fun hjm ↦
        (Set.subset_biUnion_of_mem
          (u := fun i ↦ Set.Ico (k (diag i)) (k (diag i + 1)))
          (Finset.mem_range.mpr hjm)).trans Set.subset_union_left)
      (fun hmj ↦
        (hB_sub m (diag j) (hS_anti hmj (hdiag_mem j))).trans Set.subset_union_right)
  have hfin_init : (⋃ j ∈ Finset.range m, Set.Ico (k (diag j)) (k (diag j + 1))).Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ ↦ Set.finite_Ico _ _
  exact (hℐ (e m)).subset_mem hsub
    ((hℐ (e m)).union_mem ((hℐ (e m)).finite_mem hfin_init) (hB_mem m))

/-- Set-indexed **Plewik theorem**: the intersection `⋂₀ ℱ` of a nonempty countable set of free
ideals on $\mathbb{N}$ without the Cantor Baire property lacks the Cantor Baire property. -/
theorem not_hasCantorBaireProperty_sInter {ℱ : Set (Set (Set ℕ))} (hℱ_ne : ℱ.Nonempty)
    (hℱ_cnt : ℱ.Countable) (hℐ : ∀ ℐ ∈ ℱ, IsFreeIdeal ℐ)
    (hBP : ∀ ℐ ∈ ℱ, ¬ HasCantorBaireProperty ℐ) :
    ¬ HasCantorBaireProperty (⋂₀ ℱ) := by
  rw [Set.sInter_eq_iInter]
  have := hℱ_ne.to_subtype; have := hℱ_cnt.to_subtype
  exact not_hasCantorBaireProperty_iInter (fun x ↦ hℐ x.val x.property)
      (fun x ↦ hBP x.val x.property)

/-- The intersection of any nonempty countable indexed family of maximal free ideals on
$\mathbb{N}$ lacks the Cantor Baire property. -/
theorem not_hasCantorBaireProperty_iInter_of_isMaximalFreeIdeal {ι : Type*} [Nonempty ι]
    [Countable ι] {𝒥 : ι → Set (Set ℕ)} (h𝒥 : ∀ i, IsMaximalFreeIdeal (𝒥 i)) :
    ¬ HasCantorBaireProperty (⋂ i, 𝒥 i) :=
  not_hasCantorBaireProperty_iInter (fun i ↦ (h𝒥 i).isFreeIdeal)
    (fun i ↦ (h𝒥 i).not_hasCantorBaireProperty)

/-- The intersection `⋂₀ ℱ` of any nonempty countable set of maximal free ideals on $\mathbb{N}$
lacks the Cantor Baire property. -/
theorem not_hasCantorBaireProperty_sInter_of_isMaximalFreeIdeal {ℱ : Set (Set (Set ℕ))}
    (hℱ_ne : ℱ.Nonempty) (hℱ_cnt : ℱ.Countable)
    (h𝒥 : ∀ 𝒥 ∈ ℱ, IsMaximalFreeIdeal 𝒥) :
    ¬ HasCantorBaireProperty (⋂₀ ℱ) :=
  not_hasCantorBaireProperty_sInter hℱ_ne hℱ_cnt
    (fun 𝒥 h ↦ (h𝒥 𝒥 h).isFreeIdeal) (fun 𝒥 h ↦ (h𝒥 𝒥 h).not_hasCantorBaireProperty)

end PlewikIntersection

end PaperLib.SetTheory.CantorIdeal
