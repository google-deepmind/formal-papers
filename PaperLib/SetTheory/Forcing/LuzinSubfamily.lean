/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Forcing.InfiniteSunflower
public import PaperLib.SetTheory.Forcing.Closure
public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.ChainCondition
public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import PaperLib.Topology.Cardinal.OmegaOneFree

import Mathlib.Data.Finset.Sort

/-!
# Luzin Subfamily Forcing and Two-Step Properness over Countably Closed Bases

This module develops combinatorial Luzin families of subsets of `ℕ`, the Dow–Shelah finite-support
forcing poset adding an uncountable Luzin subfamily to an `ω₁`-indexed family under an ultrafilter
non-splitting hypothesis, a general two-step properness criterion combining a countably closed base
poset with a forced-`ccc` fibered forcing family, and the Boolean-valued two-step forced Luzin
subfamily theorem over countably closed forcing preorders:

1. **Almost disjoint and Luzin families (`namespace PaperLib.Set`)**:
   indexed almost disjointness `PaperLib.Set.IsAlmostDisjoint`, the Luzin finite-intersection
   property `PaperLib.Set.HasLuzinIntersectionProperty`, and `ω₁`-indexed Luzin families
   `PaperLib.Set.IsLuzinFamily` (`IsAlmostDisjoint a ∧ HasLuzinIntersectionProperty a`), with
   pullbacks, separation witnesses, and Luzin's existence theorem under standard Lean axioms.
2. **Dow–Shelah Luzin subfamily poset (`namespace PaperLib.Forcing`)**:
   the finite-condition partial order `PaperLib.Forcing.LuzinSubfamilyPoset` with `bound : ℕ`
   ordered monotonically (`p.bound ≤ q.bound` for `q ≤ p`), cross-pair compatibility, cofinal index
   and threshold density lemmas, failure of `IsOmegaClosed`, and the Dow–Shelah `ccc` theorem
   `PaperLib.Forcing.hasCCC_luzinSubfamilyPoset`.
3. **Two-step properness over `ω`-closed bases (`namespace PaperLib.Forcing`)**:
   `PaperLib.Forcing.TwoStep.isProper_of_isOmegaClosed_of_hasForcedChainCondition`, proving that
   if `P` is `ω`-closed and `F : FiberedForcing P Q` satisfies `HasAntichainMixing` and
   `HasForcedChainCondition ℵ₁`, then `TwoStep F` is proper.
4. **Boolean-valued two-step forced Luzin subfamily theorem (`namespace PaperLib.Forcing`)**:
   `PaperLib.Forcing.exists_proper_twoStep_luzinSubfamily`, constructing a proper two-step extension
   `TwoStep F` over any `[IsOmegaClosed P]` carrying regular-open names for an `ω₁`-family of
   infinite subsets of `ℕ` and a ground-deciding ultrafilter-like tail predicate `u`.

## Main declarations

- `PaperLib.Set.IsAlmostDisjoint`, `PaperLib.Set.HasLuzinIntersectionProperty`,
  `PaperLib.Set.IsLuzinFamily`, `PaperLib.Set.IsLuzinFamily.comp_strictMono`,
  `PaperLib.Set.hasLuzinIntersectionProperty_const_univ`,
  `PaperLib.Set.not_isLuzinFamily_const_univ`, `PaperLib.Set.exists_isLuzinFamily`
- `PaperLib.Forcing.LuzinSubfamilyPoset`, `PaperLib.Forcing.LuzinSubfamilyPoset.compat_of_cross`,
  `PaperLib.Forcing.LuzinSubfamilyPoset.compat_iff_cross`,
  `PaperLib.Forcing.isDense_luzinSubfamilyPoset_ge`,
  `PaperLib.Forcing.isDense_luzinSubfamilyPoset_bound_ge`,
  `PaperLib.Forcing.not_isOmegaClosed_luzinSubfamilyPoset`,
  `PaperLib.Forcing.hasCCC_luzinSubfamilyPoset`,
  `PaperLib.Forcing.hasCCC_luzinSubfamilyPoset_const_univ`
- `PaperLib.Forcing.TwoStep.isProper_of_isOmegaClosed_of_hasForcedChainCondition`,
  `PaperLib.Forcing.nontrivial_isProper_twoStep_alephOneCohenBase_luzinConstUniv`
- `PaperLib.Forcing.exists_proper_twoStep_luzinSubfamily`
## References
* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (CC BY 4.0). -/

public section

open scoped Cardinal Ordinal

universe u

namespace PaperLib

/-! ### 1. Almost disjoint and Luzin set families -/

namespace Set

open _root_.Set

section Families

/-- An indexed family `a : ι → _root_.Set α` of subsets of `α` is *almost disjoint* if
`a i ∩ a j` is finite whenever `i ≠ j`. -/
def IsAlmostDisjoint {ι α : Type*} (a : ι → _root_.Set α) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → (a i ∩ a j).Finite

theorem isAlmostDisjoint_def {ι α : Type*} (a : ι → _root_.Set α) :
    IsAlmostDisjoint a = ∀ ⦃i j : ι⦄, i ≠ j → (a i ∩ a j).Finite := by rfl

@[grind =]
theorem isAlmostDisjoint_iff {ι α : Type*} {a : ι → _root_.Set α} :
    IsAlmostDisjoint a ↔ ∀ ⦃i j : ι⦄, i ≠ j → (a i ∩ a j).Finite := by rfl

/-- Equivalence between `PaperLib.Set.IsAlmostDisjoint` and `Pairwise` finiteness of
intersections. -/
theorem isAlmostDisjoint_iff_pairwise {ι α : Type*} {a : ι → _root_.Set α} :
    IsAlmostDisjoint a ↔ Pairwise fun i j ↦ (a i ∩ a j).Finite := by rfl

/-- Symmetry of finite pairwise intersections in an almost disjoint family. -/
theorem IsAlmostDisjoint.symm {ι α : Type*} {a : ι → _root_.Set α} (ha : IsAlmostDisjoint a)
    {i j : ι} (hij : i ≠ j) : (a j ∩ a i).Finite := ha hij.symm

/-- Pointwise shrinking `b i ⊆ a i` preserves `PaperLib.Set.IsAlmostDisjoint`. -/
theorem IsAlmostDisjoint.mono {ι α : Type*} {a b : ι → _root_.Set α} (ha : IsAlmostDisjoint a)
    (hsub : ∀ i, b i ⊆ a i) : IsAlmostDisjoint b :=
  fun _ _ hij ↦ (ha hij).subset (inter_subset_inter (hsub _) (hsub _))

/-- Precomposing an almost disjoint family with an injective index map preserves
`PaperLib.Set.IsAlmostDisjoint`. -/
theorem IsAlmostDisjoint.comp_injective {κ ι α : Type*} {a : ι → _root_.Set α}
    (ha : IsAlmostDisjoint a) {f : κ → ι} (hf : Function.Injective f) :
    IsAlmostDisjoint (a ∘ f) := fun _ _ hij ↦ ha (hf.ne hij)

/-- The singleton family `x ↦ {x}` on any type `α` is almost disjoint. -/
theorem isAlmostDisjoint_singleton (α : Type*) :
    IsAlmostDisjoint (fun x : α ↦ ({x} : _root_.Set α)) :=
  fun x _ _ ↦ (finite_singleton x).subset inter_subset_left

/-- An `ω₁`-indexed family `a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ` satisfies the
*Luzin finite-intersection property* if every `a α` is infinite and for every `α < ω₁` and `n : ℕ`
only finitely many `β < α` satisfy `a β ∩ a α ⊆ _root_.Set.Iio n`. -/
def HasLuzinIntersectionProperty
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ) : Prop :=
  (∀ α, (a α).Infinite) ∧
    ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ),
      {β : (Ordinal.omega 1 : Ordinal.{u}).ToType | β < α ∧ a β ∩ a α ⊆ Iio n}.Finite

theorem hasLuzinIntersectionProperty_def
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ) :
    HasLuzinIntersectionProperty a = ((∀ α, (a α).Infinite) ∧
      ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ),
        {β : (Ordinal.omega 1 : Ordinal.{u}).ToType | β < α ∧ a β ∩ a α ⊆ Iio n}.Finite) := by rfl

@[grind =]
theorem hasLuzinIntersectionProperty_iff
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ} :
    HasLuzinIntersectionProperty a ↔ (∀ α, (a α).Infinite) ∧
      ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ),
        {β : (Ordinal.omega 1 : Ordinal.{u}).ToType | β < α ∧ a β ∩ a α ⊆ Iio n}.Finite := by rfl

/-- Precomposing with a strictly monotone map on `(Ordinal.omega 1).ToType` preserves
`PaperLib.Set.HasLuzinIntersectionProperty`. -/
theorem HasLuzinIntersectionProperty.comp_strictMono
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}
    (ha : HasLuzinIntersectionProperty a)
    {φ : (Ordinal.omega 1 : Ordinal.{u}).ToType → (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hφ : StrictMono φ) : HasLuzinIntersectionProperty (a ∘ φ) := by
  rw [hasLuzinIntersectionProperty_iff] at ha ⊢
  exact ⟨fun ξ ↦ ha.1 (φ ξ), fun ξ n ↦
    ((ha.2 (φ ξ) n).preimage hφ.injective.injOn).subset fun _ ⟨hηξ, hsub⟩ ↦ ⟨hφ hηξ, hsub⟩⟩

/-- The constant family `fun _ ↦ _root_.Set.univ` satisfies
`PaperLib.Set.HasLuzinIntersectionProperty` without being almost disjoint. -/
theorem hasLuzinIntersectionProperty_const_univ :
    HasLuzinIntersectionProperty
      (fun _ : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦ (univ : _root_.Set ℕ)) := by
  rw [hasLuzinIntersectionProperty_iff]
  exact ⟨fun _ ↦ infinite_univ, fun _ n ↦ finite_empty.subset fun _ ⟨_, hsub⟩ ↦
    False.elim (lt_irrefl n (mem_Iio.mp (hsub ⟨trivial, trivial⟩)))⟩

/-- An `ω₁`-indexed family `a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ` is a
*Luzin family* if it is almost disjoint and satisfies `PaperLib.Set.HasLuzinIntersectionProperty`
(every `a α` is infinite, `a α ∩ a β` is finite for `α ≠ β`, and for every `α < ω₁` and `n : ℕ`
only finitely many `β < α` satisfy `a β ∩ a α ⊆ _root_.Set.Iio n`). -/
def IsLuzinFamily (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ) : Prop :=
  IsAlmostDisjoint a ∧ HasLuzinIntersectionProperty a

theorem isLuzinFamily_def (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ) :
    IsLuzinFamily a = (IsAlmostDisjoint a ∧ HasLuzinIntersectionProperty a) := by rfl

@[grind =]
theorem isLuzinFamily_iff {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ} :
    IsLuzinFamily a ↔ IsAlmostDisjoint a ∧ (∀ α, (a α).Infinite) ∧
      ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ),
        {β : (Ordinal.omega 1 : Ordinal.{u}).ToType | β < α ∧ a β ∩ a α ⊆ Iio n}.Finite := by rfl

/-- Every Luzin family is almost disjoint. -/
theorem IsLuzinFamily.isAlmostDisjoint {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}
    (ha : IsLuzinFamily a) : IsAlmostDisjoint a := ha.1

/-- Every Luzin family satisfies `PaperLib.Set.HasLuzinIntersectionProperty`. -/
theorem IsLuzinFamily.hasLuzinIntersectionProperty
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}
    (ha : IsLuzinFamily a) : HasLuzinIntersectionProperty a := ha.2

/-- Every member of a Luzin family is infinite. -/
theorem IsLuzinFamily.infinite {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}
    (ha : IsLuzinFamily a) (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) : (a α).Infinite := ha.2.1 α

/-- Distinct members of a Luzin family have finite intersection. -/
theorem IsLuzinFamily.finite_inter {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}
    (ha : IsLuzinFamily a) {α β : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hne : α ≠ β) :
    (a α ∩ a β).Finite := ha.1 hne

/-- Every Luzin family is injective. -/
theorem IsLuzinFamily.injective {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}
    (ha : IsLuzinFamily a) : Function.Injective a := fun α β heq ↦ by
  by_contra hne; have hfin := ha.finite_inter hne; rw [heq, inter_self] at hfin
  exact ha.infinite β hfin

/-- Precomposing a Luzin family with a strictly monotone map on `(Ordinal.omega 1).ToType`
preserves `PaperLib.Set.IsLuzinFamily`. -/
theorem IsLuzinFamily.comp_strictMono {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}
    (ha : IsLuzinFamily a)
    {φ : (Ordinal.omega 1 : Ordinal.{u}).ToType → (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hφ : StrictMono φ) : IsLuzinFamily (a ∘ φ) :=
  ⟨ha.1.comp_injective hφ.injective, ha.2.comp_strictMono hφ⟩

/-- The constant family `fun _ ↦ _root_.Set.univ` on `(Ordinal.omega 1).ToType` is not almost
disjoint. -/
theorem not_isAlmostDisjoint_const_univ :
    ¬ IsAlmostDisjoint
      (fun _ : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦ (univ : _root_.Set ℕ)) := by
  rw [isAlmostDisjoint_iff]; intro h
  obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  have hfin := h (Ordinal.lt_omegaOneSucc ω₀).ne
  rw [univ_inter] at hfin; exact infinite_univ hfin

/-- Sharpness witness: `fun _ ↦ _root_.Set.univ` satisfies
`PaperLib.Set.HasLuzinIntersectionProperty` but is not a `PaperLib.Set.IsLuzinFamily`. -/
theorem not_isLuzinFamily_const_univ :
    ¬ IsLuzinFamily
      (fun _ : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦ (univ : _root_.Set ℕ)) :=
  fun h ↦ not_isAlmostDisjoint_const_univ h.isAlmostDisjoint

private noncomputable def enumIio (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (hfin : ¬ (Iio α).Finite) : ℕ ≃ ↥(Iio α) :=
  have : Countable ↥(Iio α) := (Ordinal.countable_Iio_omegaOneToType α).to_subtype
  have : Infinite ↥(Iio α) := infinite_coe_iff.mpr hfin
  (nonempty_equiv_of_countable (α := ℕ) (β := ↥(Iio α))).some

private noncomputable def luzinStep (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (rec : ∀ β < α, _root_.Set ℕ) : _root_.Set ℕ := by
  classical
  exact if hfin : (Iio α).Finite then range (Nat.pair (Nat.card ↥(Iio α)))
  else
    let e := enumIio α hfin
    let cand : ℕ → _root_.Set ℕ := fun m ↦
      (rec (e m).val (e m).property \ ⋃ j < m, rec (e j).val (e j).property) ∩ Ici m
    if hcand : ∀ m : ℕ, (cand m).Nonempty then range fun m : ℕ ↦ (hcand m).choose else univ

private noncomputable def luzinWitness :
    (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ :=
  WellFounded.fix wellFounded_lt luzinStep

private lemma luzinWitness_eq (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    luzinWitness α = luzinStep α (fun β _ ↦ luzinWitness β) :=
  WellFounded.fix_eq wellFounded_lt luzinStep α

private lemma luzinWitness_invariant (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    ((luzinWitness α).Infinite ∧ ∀ β < α, (luzinWitness β ∩ luzinWitness α).Finite) ∧
      ∀ n : ℕ, {β | β < α ∧ luzinWitness β ∩ luzinWitness α ⊆ Iio n}.Finite := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases hfin : (Iio α).Finite
    · have haα : luzinWitness α = range (Nat.pair (Nat.card ↥(Iio α))) := by
        rw [luzinWitness_eq, luzinStep, dite_eq_left hfin]
      refine ⟨⟨haα ▸ infinite_range_of_injective (fun _ _ h ↦ by
          simpa [Nat.unpair_pair] using congr_arg (fun p ↦ (Nat.unpair p).2) h),
        fun β hβα ↦ ?_⟩, fun _ ↦ hfin.subset fun _ hβ ↦ hβ.1⟩
      have hfinβ : (Iio β).Finite := hfin.subset (Iio_subset_Iio hβα.le)
      have haβ : luzinWitness β = range (Nat.pair (Nat.card ↥(Iio β))) := by
        rw [luzinWitness_eq, luzinStep, dite_eq_left hfinβ]
      let _ : Fintype ↥(Iio α) := hfin.fintype; let _ : Fintype ↥(Iio β) := hfinβ.fintype
      have hlt : Nat.card ↥(Iio β) < Nat.card ↥(Iio α) := by
        simpa [Nat.card_eq_fintype_card] using card_lt_card
          (show Iio β ⊂ Iio α from ⟨Iio_subset_Iio hβα.le, fun h ↦ lt_irrefl β (h hβα)⟩)
      rw [haβ, haα]
      refine finite_empty.subset fun z ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ ↦ hlt.ne ?_
      simpa [Nat.unpair_pair] using congr_arg (fun p ↦ (Nat.unpair p).1) (hm₁.trans hm₂.symm)
    · let e := enumIio α hfin
      have hcand : ∀ m : ℕ, ((luzinWitness (e m).val \
          ⋃ j < m, luzinWitness (e j).val) ∩ Ici m).Nonempty := fun m ↦ by
        have hpair : ∀ j < m, (luzinWitness (e m).val ∩ luzinWitness (e j).val).Finite :=
            fun j hj ↦ by
          rcases lt_or_gt_of_ne (fun h ↦ hj.ne' (e.injective (Subtype.ext h))) with hlt | hgt
          · exact (ih (e j).val (e j).property).1.2 (e m).val hlt
          · rw [inter_comm]; exact (ih (e m).val (e m).property).1.2 (e j).val hgt
        have hbad : ((⋃ j < m, luzinWitness (e m).val ∩ luzinWitness (e j).val) ∪ Iio m).Finite :=
          ((finite_Iio m).biUnion hpair).union (finite_Iio m)
        obtain ⟨y, hyA, hyn⟩ := ((ih (e m).val (e m).property).1.1.sdiff hbad).nonempty
        exact ⟨y, ⟨hyA, fun hyU ↦ let ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hyU
          hyn (Or.inl (mem_iUnion₂.mpr ⟨j, hj, hyA, hyj⟩))⟩,
          mem_Ici.mpr (not_lt.mp fun hlt ↦ hyn (Or.inr (mem_Iio.mpr hlt)))⟩
      let x : ℕ → ℕ := fun m ↦ (hcand m).choose
      have haα : luzinWitness α = range x := by
        rw [luzinWitness_eq, luzinStep, dite_eq_right hfin, dite_eq_left hcand]
      have hx : ∀ m : ℕ, (x m ∈ luzinWitness (e m).val ∧
          ∀ j < m, x m ∉ luzinWitness (e j).val) ∧ m ≤ x m := fun m ↦
        let hm := (hcand m).choose_spec
        ⟨⟨hm.1.1, fun j hj hmem ↦ hm.1.2 (mem_iUnion₂.mpr ⟨j, hj, hmem⟩)⟩, mem_Ici.mp hm.2⟩
      refine ⟨⟨haα ▸ fun hfr ↦ ?_, fun β hβα ↦ ?_⟩, fun n ↦ ?_⟩
      · obtain ⟨M, hM⟩ := hfr.bddAbove; have := (hx (M + 1)).2
        have := hM (mem_range_self (M + 1)); omega
      · rw [haα]; let j₀ := e.symm ⟨β, hβα⟩
        have hej₀ : (e j₀).val = β := congr_arg Subtype.val (e.apply_symm_apply ⟨β, hβα⟩)
        refine ((finite_Iic j₀).image x).subset ?_; rintro z ⟨hzβ, m, rfl⟩
        refine ⟨m, ?_, rfl⟩; by_contra hgt
        exact (hx m).1.2 j₀ (Nat.lt_of_not_ge hgt) (hej₀.symm ▸ hzβ)
      · rw [haα]; refine ((finite_Iio n).image fun m ↦ (e m).val).subset ?_
        rintro β ⟨hβα, hsub⟩; let m := e.symm ⟨β, hβα⟩
        have hem : (e m).val = β := congr_arg Subtype.val (e.apply_symm_apply ⟨β, hβα⟩)
        exact ⟨m, Nat.lt_of_le_of_lt (hx m).2
          (hsub ⟨hem ▸ (hx m).1.1, mem_range_self m⟩), hem⟩

/-- **Luzin's existence theorem**: under standard Lean axioms, there exists an `ω₁`-indexed
Luzin family `a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ`. -/
theorem exists_isLuzinFamily :
    ∃ a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ, IsLuzinFamily a := by
  refine ⟨luzinWitness.{u}, fun α β hne ↦ ?_, fun α ↦ (luzinWitness_invariant α).1.1,
    fun α n ↦ (luzinWitness_invariant α).2 n⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (luzinWitness_invariant β).1.2 α hlt
  · simpa [inter_comm] using (luzinWitness_invariant α).1.2 β hgt

end Families
end Set

/-! ### 2. Dow–Shelah Luzin subfamily forcing poset -/

namespace Forcing

open _root_.Forcing

section LuzinSubfamilyPoset

/-- **Dow–Shelah Luzin Subfamily Poset**: given `a : (Ordinal.omega 1).ToType → Set ℕ`, a condition
consists of a finite set `dom` of selected indices below `ω₁` together with a single uniform
threshold `bound : ℕ`. Strengthening `q ≤ p` enlarges `dom`, increases `bound`
(`p.bound ≤ q.bound`), and requires every newly added `β ∈ q.dom \ p.dom` below `α ∈ p.dom` to meet
`a α` at or above `p.bound`. -/
@[ext]
structure LuzinSubfamilyPoset (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ) where
  /-- Finite set of selected ordinals below `ω₁`. -/
  dom : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType
  /-- Uniform natural-number lower bound imposed on future lower-index intersections. -/
  bound : ℕ

namespace LuzinSubfamilyPoset

variable {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → _root_.Set ℕ}

/-- Forcing partial order on `PaperLib.Forcing.LuzinSubfamilyPoset a`: `q ≤ p` holds iff
`p.dom ⊆ q.dom`, `p.bound ≤ q.bound`, and `¬ (a β ∩ a α ⊆ Set.Iio p.bound)` whenever `α ∈ p.dom`,
`β ∈ q.dom`, `β ∉ p.dom`, and `β < α`. -/
instance instPartialOrder : PartialOrder (LuzinSubfamilyPoset a) where
  le q p := p.dom ⊆ q.dom ∧ p.bound ≤ q.bound ∧
    ∀ α ∈ p.dom, ∀ β ∈ q.dom, β ∉ p.dom → β < α → ¬ (a β ∩ a α ⊆ _root_.Set.Iio p.bound)
  le_refl _ := ⟨Finset.Subset.refl _, le_rfl, fun _ _ _ h hnot ↦ False.elim (hnot h)⟩
  le_trans r q p hrq hqp := by
    refine ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun α hαp β hβr hβnotp hβα ↦ ?_⟩
    by_cases hβq : β ∈ q.dom
    · exact hqp.2.2 α hαp β hβq hβnotp hβα
    · exact fun hsub ↦
        hrq.2.2 α (hqp.1 hαp) β hβr hβq hβα (hsub.trans (_root_.Set.Iio_subset_Iio hqp.2.1))
  le_antisymm q p hqp hpq :=
    LuzinSubfamilyPoset.ext (Finset.Subset.antisymm hpq.1 hqp.1) (Nat.le_antisymm hpq.2.1 hqp.2.1)

theorem le_def {q p : LuzinSubfamilyPoset a} :
    (q ≤ p) = (p.dom ⊆ q.dom ∧ p.bound ≤ q.bound ∧
      ∀ α ∈ p.dom, ∀ β ∈ q.dom, β ∉ p.dom → β < α →
        ¬ (a β ∩ a α ⊆ _root_.Set.Iio p.bound)) := by rfl

@[grind =]
theorem le_iff {q p : LuzinSubfamilyPoset a} :
    q ≤ p ↔ p.dom ⊆ q.dom ∧ p.bound ≤ q.bound ∧
      ∀ α ∈ p.dom, ∀ β ∈ q.dom, β ∉ p.dom → β < α →
        ¬ (a β ∩ a α ⊆ _root_.Set.Iio p.bound) := by rfl

/-- Greatest (empty) condition `⊤ = ⟨∅, 0⟩` of `PaperLib.Forcing.LuzinSubfamilyPoset a`. -/
instance instOrderTop : OrderTop (LuzinSubfamilyPoset a) where
  top := ⟨∅, 0⟩
  le_top _ := ⟨Finset.empty_subset _, Nat.zero_le _,
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

@[simp, grind =] theorem top_dom : (⊤ : LuzinSubfamilyPoset a).dom = ∅ := by rfl

@[simp, grind =] theorem top_bound : (⊤ : LuzinSubfamilyPoset a).bound = 0 := by rfl

/-- `PaperLib.Forcing.LuzinSubfamilyPoset a` is nonempty, witnessed by `⊤`. -/
instance instNonempty : Nonempty (LuzinSubfamilyPoset a) := ⟨⊤⟩

/-- `PaperLib.Forcing.LuzinSubfamilyPoset a` is nontrivial (`⟨∅, 0⟩ ≠ ⟨∅, 1⟩`). -/
instance instNontrivial : Nontrivial (LuzinSubfamilyPoset a) :=
  ⟨⟨∅, 0⟩, ⟨∅, 1⟩, fun h ↦ Nat.zero_ne_one (congrArg LuzinSubfamilyPoset.bound h)⟩

/-- Cross-pair compatibility criterion: if every `β ∈ q.dom \ p.dom` below `α ∈ p.dom` meets `a α`
outside `Set.Iio p.bound` and symmetrically for `p` and `q` swapped, then `p` and `q` admit the
common strengthening `⟨p.dom ∪ q.dom, max p.bound q.bound⟩`. -/
theorem compat_of_cross {p q : LuzinSubfamilyPoset a}
    (hpq : ∀ α ∈ p.dom, ∀ β ∈ q.dom, β ∉ p.dom → β < α →
      ¬ (a β ∩ a α ⊆ _root_.Set.Iio p.bound))
    (hqp : ∀ α ∈ q.dom, ∀ β ∈ p.dom, β ∉ q.dom → β < α →
      ¬ (a β ∩ a α ⊆ _root_.Set.Iio q.bound)) :
    Compat p q := by
  classical
  exact compat_iff.mpr ⟨⟨p.dom ∪ q.dom, max p.bound q.bound⟩,
    ⟨Finset.subset_union_left, le_max_left _ _, fun α hαp β hβu hβnotp hβα ↦
      hpq α hαp β ((Finset.mem_union.mp hβu).resolve_left hβnotp) hβnotp hβα⟩,
    ⟨Finset.subset_union_right, le_max_right _ _, fun α hαq β hβu hβnotq hβα ↦
      hqp α hαq β ((Finset.mem_union.mp hβu).resolve_right hβnotq) hβnotq hβα⟩⟩

/-- Exact characterization of compatibility in `PaperLib.Forcing.LuzinSubfamilyPoset a` by
cross-pair intersection bounds. -/
theorem compat_iff_cross {p q : LuzinSubfamilyPoset a} :
    Compat p q ↔
      (∀ α ∈ p.dom, ∀ β ∈ q.dom, β ∉ p.dom → β < α → ¬ (a β ∩ a α ⊆ _root_.Set.Iio p.bound)) ∧
      (∀ α ∈ q.dom, ∀ β ∈ p.dom, β ∉ q.dom → β < α → ¬ (a β ∩ a α ⊆ _root_.Set.Iio q.bound)) :=
  ⟨fun ⟨_, hrp, hrq⟩ ↦
    ⟨fun α hαp β hβq hβnotp hβα ↦ hrp.2.2 α hαp β (hrq.1 hβq) hβnotp hβα,
     fun α hαq β hβp hβnotq hβα ↦ hrq.2.2 α hαq β (hrp.1 hβp) hβnotq hβα⟩,
   fun ⟨hpq, hqp⟩ ↦ compat_of_cross hpq hqp⟩

end LuzinSubfamilyPoset

/-- For every `γ < ω₁`, the set `{p | ∃ β ∈ p.dom, γ ≤ β}` is dense in `LuzinSubfamilyPoset a`. -/
theorem isDense_luzinSubfamilyPoset_ge (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ)
    (γ : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsDense {p : LuzinSubfamilyPoset a | ∃ β ∈ p.dom, γ ≤ β} := isDense_iff.mpr fun p ↦ by
  classical
  obtain ⟨δ, hδ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
    (p.dom.finite_toSet.countable.insert γ)
  exact ⟨⟨insert δ p.dom, p.bound⟩, ⟨Finset.subset_insert δ p.dom, le_rfl,
      fun α hα β hβq hβnotp hβα ↦ False.elim (lt_asymm
        (((Finset.mem_insert.mp hβq).resolve_right hβnotp) ▸ hβα) (hδ α (Or.inr hα)))⟩,
    δ, Finset.mem_insert_self δ p.dom, (hδ γ (Or.inl rfl)).le⟩

/-- For every `n : ℕ`, the set `{p | n ≤ p.bound}` is dense in `LuzinSubfamilyPoset a`. -/
theorem isDense_luzinSubfamilyPoset_bound_ge (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ)
    (n : ℕ) : IsDense {p : LuzinSubfamilyPoset a | n ≤ p.bound} :=
  isDense_iff.mpr fun p ↦ ⟨⟨p.dom, max p.bound n⟩,
    ⟨Finset.Subset.refl _, le_max_left p.bound n, fun _ _ _ h hnot ↦ False.elim (hnot h)⟩,
    show n ≤ max p.bound n from le_max_right p.bound n⟩

/-- `LuzinSubfamilyPoset a` is never `ω`-closed because the empty-domain threshold sequence
`n ↦ ⟨∅, n⟩` is descending and unbounded in `bound`. -/
theorem not_isOmegaClosed_luzinSubfamilyPoset (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ) :
    ¬ IsOmegaClosed (LuzinSubfamilyPoset a) := fun hclosed ↦ by
  obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat (fun n : ℕ ↦ (⟨∅, n⟩ : LuzinSubfamilyPoset a))
    (fun _ _ hmn ↦ ⟨Finset.Subset.refl _, hmn, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩)
  exact Nat.not_succ_le_self q.bound (hq (q.bound + 1)).2.1

/-- **Dow–Shelah `ccc` Theorem for `LuzinSubfamilyPoset`**: if every `a α` is infinite and for
every `A : Set ℕ`, whenever uncountably many `α < ω₁` satisfy `(a α \ A).Finite` then all but
countably many `α < ω₁` do, `Forcing.LuzinSubfamilyPoset a` satisfies `Forcing.HasCCC`. -/
theorem hasCCC_luzinSubfamilyPoset {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ}
    (hinf : ∀ α, (a α).Infinite)
    (hns : ∀ A : Set ℕ,
      ¬ {α : (Ordinal.omega 1 : Ordinal.{u}).ToType | (a α \ A).Finite}.Countable →
        {α : (Ordinal.omega 1 : Ordinal.{u}).ToType | (a α \ A).Finite}ᶜ.Countable) :
    HasCCC (LuzinSubfamilyPoset a) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  refine ⟨fun U hanti ↦ ?_⟩
  by_contra hU_unc
  obtain ⟨⟨k₀, N⟩, hU₀_unc⟩ := Set.exists_uncountable_fiber_of_countable hU_unc
    (fun p : LuzinSubfamilyPoset a ↦ (p.dom.card, p.bound))
  let U₀ : Set (LuzinSubfamilyPoset a) := {p ∈ U | (p.dom.card, p.bound) = (k₀, N)}
  obtain ⟨R, T₁, hT₁U₀, hT₁_unc, hT₁_sun⟩ :=
    Finset.exists_uncountable_pairwise_inter_eq hU₀_unc (fun p : LuzinSubfamilyPoset a ↦ p.dom)
  obtain ⟨k, hT₂_unc⟩ := Set.exists_uncountable_fiber_of_countable hT₁_unc
    (fun p : LuzinSubfamilyPoset a ↦ (p.dom \ R).card)
  let T₂ : Set (LuzinSubfamilyPoset a) := {p ∈ T₁ | (p.dom \ R).card = k}
  have hk_pos : 0 < k := by
    by_contra hk0; have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    have hnt : T₂.Nontrivial := by
      by_contra hnot; exact hT₂_unc (Set.not_nontrivial_iff.mp hnot).countable
    obtain ⟨p, hp, q, hq, hpq⟩ := hnt
    have hp_sub : p.dom ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (hk0' ▸ hp.2))
    have hq_sub : q.dom ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (hk0' ▸ hq.2))
    have hcap : p.dom ∩ q.dom = R := hT₁_sun hp.1 hq.1 hpq
    exact hpq (LuzinSubfamilyPoset.ext
      ((Finset.Subset.antisymm hp_sub (hcap ▸ Finset.inter_subset_left)).trans
        (Finset.Subset.antisymm hq_sub (hcap ▸ Finset.inter_subset_right)).symm)
      ((congrArg Prod.snd (hT₁U₀ hp.1).2).trans (congrArg Prod.snd (hT₁U₀ hq.1).2).symm))
  have hmeet_cnt : ∀ δ : Ω, {p ∈ T₂ | ∃ α ∈ p.dom \ R, α ≤ δ}.Countable := fun δ ↦ by
    have hsub : {p ∈ T₂ | ∃ α ∈ p.dom \ R, α ≤ δ} ⊆ ⋃ α ∈ Set.Iic δ, {p ∈ T₂ | α ∈ p.dom \ R} :=
      fun _ ⟨hp, α, hα, hαδ⟩ ↦ Set.mem_iUnion₂.mpr ⟨α, hαδ, hp, hα⟩
    refine ((Ordinal.countable_Iic_omegaOneToType δ).biUnion fun α _ ↦ ?_).mono hsub
    refine Set.Subsingleton.countable fun p hp q hq ↦ ?_; by_contra hpq
    exact (Finset.mem_sdiff.mp hp.2).2 ((hT₁_sun hp.1.1 hq.1.1 hpq) ▸
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hp.2).1, (Finset.mem_sdiff.mp hq.2).1⟩)
  obtain ⟨δR, hδR⟩ := Ordinal.exists_gt_of_countable_omegaOneToType R.finite_toSet.countable
  have hex_P : ∀ (ξ : Ω) (ih : ∀ η : Ω, η < ξ → LuzinSubfamilyPoset a),
      ∃ p : LuzinSubfamilyPoset a, p ∈ T₂ ∧ (∀ α ∈ p.dom \ R, δR < α) ∧
        (∀ (η : Ω) (hη : η < ξ), ∀ β ∈ (ih η hη).dom, ∀ α ∈ p.dom \ R, β < α) := fun ξ ih ↦ by
    have : Countable {η : Ω // η < ξ} := (Ordinal.countable_Iio_omegaOneToType ξ).to_subtype
    have hprev_cnt : (⋃ η : {η : Ω // η < ξ}, ((ih η.val η.property).dom : Set Ω)).Countable :=
      Set.countable_iUnion fun η ↦ (ih η.val η.property).dom.finite_toSet.countable
    obtain ⟨δ, hδ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType (hprev_cnt.insert δR)
    obtain ⟨p, hpT₂, hpnot⟩ := Set.not_subset.mp fun hsub ↦ hT₂_unc ((hmeet_cnt δ).mono hsub)
    have hgt : ∀ α ∈ p.dom \ R, δ < α := fun α hα ↦ by
      by_contra hle; exact hpnot ⟨hpT₂, α, hα, le_of_not_gt hle⟩
    exact ⟨p, hpT₂, fun α hα ↦ (hδ δR (Or.inl rfl)).trans (hgt α hα),
      fun η hη β hβ α hα ↦ (hδ β (Or.inr (Set.mem_iUnion.mpr ⟨⟨η, hη⟩, hβ⟩))).trans (hgt α hα)⟩
  let stepP : ∀ (ξ : Ω), (∀ η : Ω, η < ξ → LuzinSubfamilyPoset a) → LuzinSubfamilyPoset a :=
    fun ξ ih ↦ (hex_P ξ ih).choose
  let Pseq : Ω → LuzinSubfamilyPoset a := WellFounded.fix wellFounded_lt stepP
  have hP : ∀ ξ : Ω, Pseq ξ ∈ T₂ ∧ (∀ α ∈ (Pseq ξ).dom \ R, δR < α) ∧
      (∀ η : Ω, η < ξ → ∀ β ∈ (Pseq η).dom, ∀ α ∈ (Pseq ξ).dom \ R, β < α) := fun ξ ↦ by
    have hfix : Pseq ξ = stepP ξ (fun η _ ↦ Pseq η) := WellFounded.fix_eq wellFounded_lt stepP ξ
    have hspec := (hex_P ξ (fun η _ ↦ Pseq η)).choose_spec
    dsimp only [stepP] at hfix; rw [← hfix] at hspec; exact hspec
  have hP_ne : ∀ {ξ η : Ω}, ξ ≠ η → Pseq ξ ≠ Pseq η := fun {ξ η} hne heq ↦ by
    obtain ⟨α, hα⟩ := Finset.card_pos.mp ((hP ξ).1.2.trans_gt hk_pos)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl α ((hP η).2.2 ξ hlt α (Finset.mem_sdiff.mp hα).1 α (heq ▸ hα))
    · exact lt_irrefl α ((hP ξ).2.2 η hgt α (Finset.mem_sdiff.mp (heq ▸ hα)).1 α hα)
  have hcard_pet : ∀ ξ : Ω, ((Pseq ξ).dom \ R).card = k := fun ξ ↦ (hP ξ).1.2
  let γ : Ω → Fin k → Ω := fun ξ i ↦ ((Pseq ξ).dom \ R).orderEmbOfFin (hcard_pet ξ) i
  have hγ_mem : ∀ ξ i, γ ξ i ∈ (Pseq ξ).dom \ R := fun ξ i ↦
    Finset.orderEmbOfFin_mem ((Pseq ξ).dom \ R) (hcard_pet ξ) i
  have hγ_surj : ∀ ξ, ∀ α ∈ (Pseq ξ).dom \ R, ∃ i : Fin k, γ ξ i = α := fun ξ α hα ↦
    Set.mem_range.mp ((Finset.range_orderEmbOfFin ((Pseq ξ).dom \ R) (hcard_pet ξ)).symm ▸ hα)
  have hγ_inj : ∀ i : Fin k, Function.Injective (fun ξ : Ω ↦ γ ξ i) := fun i ξ η heq ↦ by
    by_contra hne
    have hcap : (Pseq ξ).dom ∩ (Pseq η).dom = R := hT₁_sun (hP ξ).1.1 (hP η).1.1 (hP_ne hne)
    have hmemη : γ ξ i ∈ (Pseq η).dom := by
      change γ ξ i = γ η i at heq; rw [heq]; exact (Finset.mem_sdiff.mp (hγ_mem η i)).1
    exact (Finset.mem_sdiff.mp (hγ_mem ξ i)).2
      (hcap ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (hγ_mem ξ i)).1, hmemη⟩)
  let K : ℕ := k * k; let e : Fin K ≃ Fin k × Fin k := finProdFinEquiv.symm
  let S : ∀ r : ℕ, (Fin r → ℕ) → Set Ω := fun r m ↦
    {η : Ω | ∀ (t : Fin r) (ht : t.val < K), N ≤ m t ∧ m t ∈ a (γ η (e ⟨t.val, ht⟩).2)}
  let M : ∀ (r : ℕ), r < K → (Fin r → ℕ) → Set ℕ := fun r hr m ↦
    {n : ℕ | N ≤ n ∧ ¬ {η ∈ S r m | n ∈ a (γ η (e ⟨r, hr⟩).2)}.Countable}
  have hM_cofin : ∀ (r : ℕ) (hr : r < K) (m : Fin r → ℕ),
      ¬ (S r m).Countable → {α : Ω | (a α \ M r hr m).Finite}ᶜ.Countable := fun r hr m hS_unc ↦ by
    refine hns (M r hr m) ?_; let j : Fin k := (e ⟨r, hr⟩).2
    have hbad_cnt : {η ∈ S r m | ¬ (a (γ η j) \ M r hr m).Finite}.Countable := by
      have hsub : {η ∈ S r m | ¬ (a (γ η j) \ M r hr m).Finite} ⊆
          ⋃ n ∈ (M r hr m)ᶜ ∩ Set.Ici N, {η ∈ S r m | n ∈ a (γ η j)} := by
        rintro η ⟨hηS, hnotfin⟩
        have hinf₁ : (a (γ η j) \ M r hr m).Infinite := hnotfin
        obtain ⟨n, ⟨hn_a, hn_notM⟩, hn_notlt⟩ := (hinf₁.sdiff (Set.finite_lt_nat N)).nonempty
        exact Set.mem_iUnion₂.mpr
          ⟨n, ⟨hn_notM, not_lt.mp fun hlt ↦ hn_notlt (Set.mem_Iio.mpr hlt)⟩, hηS, hn_a⟩
      exact ((Set.to_countable _).biUnion fun n hn ↦ by
        by_contra hunc; exact hn.1 ⟨hn.2, hunc⟩).mono hsub
    have hgood_unc : ¬ {η ∈ S r m | (a (γ η j) \ M r hr m).Finite}.Countable := fun hcnt ↦
      hS_unc ((hcnt.union hbad_cnt).mono fun η hη ↦
        if h : (a (γ η j) \ M r hr m).Finite then Or.inl ⟨hη, h⟩ else Or.inr ⟨hη, h⟩)
    exact fun hcnt ↦ hgood_unc (Set.countable_of_injective_of_countable_image (hγ_inj j).injOn
      (hcnt.mono (by rintro _ ⟨η, hη, rfl⟩; exact hη.2)))
  let badSet : ∀ (r : Fin K), (Fin r.val → ℕ) → Fin k → Set Ω := fun r m i ↦
    if (S r.val m).Countable then ∅ else {ξ : Ω | ¬ (a (γ ξ i) \ M r.val r.isLt m).Finite}
  have hall_bad_cnt : (⋃ (r : Fin K) (m : Fin r.val → ℕ) (i : Fin k), badSet r m i).Countable :=
    Set.countable_iUnion fun r ↦ Set.countable_iUnion fun m ↦ Set.countable_iUnion fun i ↦ by
      dsimp only [badSet]; split_ifs with h
      · exact Set.countable_empty
      · exact Set.countable_of_injective_of_countable_image (hγ_inj i).injOn
          ((hM_cofin r.val r.isLt m h).mono (by rintro _ ⟨ξ, hξ, rfl⟩; exact hξ))
  obtain ⟨ξ, hξ_gt⟩ := Ordinal.exists_gt_of_countable_omegaOneToType hall_bad_cnt
  have hξ_good : ∀ (r : Fin K) (m : Fin r.val → ℕ) (i : Fin k),
      ¬ (S r.val m).Countable → (a (γ ξ i) \ M r.val r.isLt m).Finite := fun r m i hS_unc ↦ by
    by_contra hnot
    have hbad_eq : badSet r m i = {ξ : Ω | ¬ (a (γ ξ i) \ M r.val r.isLt m).Finite} :=
      ite_eq_right_iff.mpr fun hcnt ↦ False.elim (hS_unc hcnt)
    exact lt_irrefl ξ (hξ_gt ξ
      (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨i, hbad_eq ▸ hnot⟩⟩⟩))
  have hind : ∀ r : ℕ, r ≤ K →
      ∃ m : Fin r → ℕ, ¬ (S r m).Countable ∧
        ∀ (t : Fin r) (ht : t.val < K), N ≤ m t ∧ m t ∈ a (γ ξ (e ⟨t.val, ht⟩).1) := fun r ↦ by
    induction r with
    | zero =>
      refine fun _ ↦ ⟨Fin.elim0, ?_, fun t ↦ Fin.elim0 t⟩
      have hSuniv : S 0 Fin.elim0 = Set.univ := by ext η; simp [S]
      exact hSuniv ▸ fun hcnt ↦
        Ordinal.not_countable_Ici_omegaOneToType ξ (hcnt.mono (Set.subset_univ _))
    | succ r ih =>
      intro hrle; have hr : r < K := Nat.lt_of_succ_le hrle
      obtain ⟨m, hS_unc, hm_ξ⟩ := ih hr.le
      let i : Fin k := (e ⟨r, hr⟩).1
      obtain ⟨n, hna, hnot⟩ := ((hinf (γ ξ i)).sdiff (hξ_good ⟨r, hr⟩ m i hS_unc)).nonempty
      have hn_M : n ∈ M r hr m := by by_contra hnotM; exact hnot ⟨hna, hnotM⟩
      obtain ⟨hn_N, hn_unc⟩ := hn_M; let m' : Fin (r + 1) → ℕ := Fin.snoc m n
      have hS_sub : {η ∈ S r m | n ∈ a (γ η (e ⟨r, hr⟩).2)} ⊆ S (r + 1) m' := fun η ⟨hηS, hηn⟩ ↦
        Fin.lastCases (fun _ ↦ by simpa [m'] using ⟨hn_N, hηn⟩)
          (fun t₀ ht ↦ by simpa [m'] using hηS t₀ ht)
      refine ⟨m', fun hcnt ↦ hn_unc (hcnt.mono hS_sub),
        Fin.lastCases (fun _ ↦ by simpa [m'] using ⟨hn_N, hna⟩)
          (fun t₀ ht ↦ by simpa [m'] using hm_ξ t₀ ht)⟩
  obtain ⟨m, hSK_unc, hm_ξ⟩ := hind K le_rfl
  obtain ⟨η, hηS, hξη⟩ := not_bddAbove_iff.mp
    (mt Ordinal.countable_iff_bddAbove_omegaOneToType.mpr hSK_unc) ξ
  have hcompat : Compat (Pseq ξ) (Pseq η) := by
    refine LuzinSubfamilyPoset.compat_of_cross ?_ ?_
    · intro α hαξ β hβη hβnotξ hβα
      have hβ_notR : β ∉ R := fun hβR ↦ hβnotξ
        (Finset.mem_inter.mp ((hT₁_sun (hP ξ).1.1 (hP η).1.1 (hP_ne hξη.ne)).symm ▸ hβR)).1
      exact False.elim
        (lt_asymm hβα ((hP η).2.2 ξ hξη α hαξ β (Finset.mem_sdiff.mpr ⟨hβη, hβ_notR⟩)))
    · intro α hαη β hβξ hβnotη hβα
      have hβ_notR : β ∉ R := fun hβR ↦ hβnotη
        (Finset.mem_inter.mp ((hT₁_sun (hP ξ).1.1 (hP η).1.1 (hP_ne hξη.ne)).symm ▸ hβR)).2
      have hα_notR : α ∉ R := fun hαR ↦
        lt_asymm hβα ((hδR α hαR).trans ((hP ξ).2.1 β (Finset.mem_sdiff.mpr ⟨hβξ, hβ_notR⟩)))
      obtain ⟨i, hi⟩ := hγ_surj ξ β (Finset.mem_sdiff.mpr ⟨hβξ, hβ_notR⟩)
      obtain ⟨j, hj⟩ := hγ_surj η α (Finset.mem_sdiff.mpr ⟨hαη, hα_notR⟩)
      let t : Fin K := e.symm (i, j)
      have he_t : e ⟨t.val, t.isLt⟩ = (i, j) := by simp [t]
      have hmt_ξ : N ≤ m t ∧ m t ∈ a β := by
        have h := hm_ξ t t.isLt; rw [he_t] at h; exact ⟨h.1, hi ▸ h.2⟩
      have hmt_η : m t ∈ a α := by
        have h := hηS t t.isLt; rw [he_t] at h; exact hj ▸ h.2
      exact fun hsub ↦ not_lt_of_ge ((congrArg Prod.snd (hT₁U₀ (hP η).1.1).2).trans_le hmt_ξ.1)
        (Set.mem_Iio.mp (hsub ⟨hmt_ξ.2, hmt_η⟩))
  exact isAntichain_compat_iff.mp hanti (hT₁U₀ (hP ξ).1.1).1 (hT₁U₀ (hP η).1.1).1
    (hP_ne hξη.ne) hcompat

/-- Unconditional `[Nontrivial]` witness under standard Lean axioms:
`LuzinSubfamilyPoset (fun _ ↦ Set.univ)` satisfies `Forcing.HasCCC`. -/
theorem hasCCC_luzinSubfamilyPoset_const_univ :
    HasCCC
      (LuzinSubfamilyPoset
        (fun _ : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦ (Set.univ : Set ℕ))) := by
  refine hasCCC_luzinSubfamilyPoset (fun _ ↦ Set.infinite_univ) fun A hunc ↦ ?_
  by_cases hfin : (Set.univ \ A).Finite
  · exact Set.countable_empty.mono fun _ hα ↦ hα hfin
  · exact False.elim (hunc (Set.countable_empty.mono fun _ hα ↦ hfin hα))

end LuzinSubfamilyPoset

/-! ### 3. Two-step properness over `[IsOmegaClosed P]` with forced-`ccc` fiber -/

section TwoStepProperOfOmegaClosed

private lemma exists_maxAntichain_in_lowerSet {P : Type u} [Preorder P] {S₀ : Set P}
    (hlow : IsLowerSet S₀) :
    ∃ A ⊆ S₀, IsAntichain Compat A ∧ ∀ d ∈ S₀, ∃ a ∈ A, Compat d a := by
  obtain ⟨M, hM⟩ := exists_maxAntichain_compat (P := S₀)
  obtain ⟨hanti, hpre⟩ := isMaxAntichain_compat_iff.mp hM
  refine ⟨Subtype.val '' M, by simp, ?_, fun d hd ↦ ?_⟩
  · rw [isAntichain_compat_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hc
    obtain ⟨r, hra, hrb⟩ := compat_iff.mp hc
    exact isAntichain_compat_iff.mp hanti ha hb (fun h ↦ hne (congrArg Subtype.val h))
      (compat_iff.mpr ⟨⟨r, hlow hra a.property⟩, hra, hrb⟩)
  · obtain ⟨a, ha, hc⟩ := isPredense_iff.mp hpre ⟨d, hd⟩
    obtain ⟨r, hrd, hra⟩ := compat_iff.mp hc
    exact ⟨a.val, Set.mem_image_of_mem _ ha, compat_iff.mpr ⟨r.val, hrd, hra⟩⟩

private lemma countable_lt_aleph_one_ord (α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    Countable {β : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType // β < α} := by
  let αo := Ordinal.ToType.toOrd α
  have hlt : αo.val < (Ordinal.omega 1 : Ordinal.{u}) := by
      simpa [Cardinal.ord_aleph] using αo.property
  have : Countable (Set.Iio αo.val) := (Cardinal.countable_Iio_of_lt_omega_one hlt).to_subtype
  exact (show Function.Injective (fun p : {β // β < α} ↦
      (⟨(Ordinal.ToType.toOrd p.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr p.property⟩ :
        Set.Iio αo.val)) from fun _ _ hpq ↦ Subtype.ext (Ordinal.ToType.mk.symm.injective
    (Subtype.ext (congrArg (Subtype.val : Set.Iio αo.val → _) hpq)))).countable

private lemma exists_countable_same_fst_predense
    {P : Type u} [Preorder P] [IsOmegaClosed P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q} (hmix : F.HasAntichainMixing)
    (hforced : F.HasForcedChainCondition (Cardinal.aleph 1))
    (p₀ : P) {E : Set (TwoStep F)} (hEdense : IsDense E) (hElow : IsLowerSet E) :
    ∃ (p' : P), p' ≤ p₀ ∧ ∃ y : ℕ → Q p', (∀ n : ℕ, (⟨p', y n⟩ : TwoStep F) ∈ E) ∧
      ∀ t : TwoStep F, t.fst ≤ p' → ∃ n : ℕ, Compat t ⟨p', y n⟩ := by
  classical
  by_contra hno
  let Ω := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  let L : Q p₀ → Set P := fun z ↦
    {r : P | (∃ hr : r ≤ p₀, (⟨r, F.res hr z⟩ : TwoStep F) ∈ E) ∨ ¬ Compat r p₀}
  have hL_low : ∀ z : Q p₀, IsLowerSet (L z) := fun z _ _ hsr hrL ↦
    hrL.elim (fun ⟨hr, hmem⟩ ↦ Or.inl ⟨hsr.trans hr, hElow ⟨hsr, (F.res_trans hsr hr z).ge⟩ hmem⟩)
      fun hnc ↦ Or.inr fun hc ↦ hnc (hc.of_le_left hsr)
  let StepData := {z : Q p₀ // IsDense (L z)}
  have hex_step : ∀ (α : Ω) (ih : ∀ β : Ω, β < α → StepData),
      ∃ s : StepData, ∀ (r : P) (hr : r ≤ p₀) (β : Ω) (hβ : β < α),
        ¬ Compat (F.res hr s.val) (F.res hr (ih β hβ).val) := fun α ih ↦ by
    have havoid_dense : ∀ r₀ ≤ p₀, ∃ r ≤ r₀, ∃ w : Q r,
        (⟨r, w⟩ : TwoStep F) ∈ E ∧
          ∀ (β : Ω) (hβ : β < α), ¬ Compat (⟨r, w⟩ : TwoStep F) ⟨p₀, (ih β hβ).val⟩ := by
      intro r₀ hr₀; by_contra hall; push Not at hall
      let Sub := {β : Ω // β < α}; have : Countable Sub := countable_lt_aleph_one_ord α
      rcases isEmpty_or_nonempty Sub with hEmp | hNe
      · obtain ⟨t₁, ht₁, ht₁E⟩ := isDense_iff.mp hEdense ⟨r₀, ⊤⟩
        obtain ⟨β, hβ, -⟩ := hall t₁.fst ht₁.1 t₁.snd ht₁E; exact hEmp.false ⟨β, hβ⟩
      · obtain ⟨e, he⟩ := exists_surjective_nat Sub
        have hd_inter : IsDense (⋂ u : Sub, L (ih u.val u.property).val) :=
          isDense_iInter_countable (fun u ↦ (ih u.val u.property).property) (fun _ ↦ hL_low _)
        obtain ⟨p', hp'r₀, hp'mem⟩ := isDense_iff.mp hd_inter r₀
        have hp'₀ : p' ≤ p₀ := hp'r₀.trans hr₀
        have hp'E : ∀ u : Sub, (⟨p', F.res hp'₀ (ih u.val u.property).val⟩ : TwoStep F) ∈ E :=
            fun u ↦
          (Set.mem_iInter.mp hp'mem u).elim (fun ⟨_, hmem⟩ ↦ hmem)
            fun hnc ↦ False.elim (hnc (compat_of_le_right hp'₀))
        let y : ℕ → Q p' := fun m ↦ F.res hp'₀ (ih (e m).val (e m).property).val
        refine hno ⟨p', hp'₀, y, fun m ↦ hp'E (e m), fun t ht ↦ ?_⟩
        obtain ⟨s, hst, hsE⟩ := isDense_iff.mp hEdense t
        obtain ⟨β, hβ, hc⟩ := hall s.fst ((hst.1.trans ht).trans hp'r₀) s.snd hsE
        obtain ⟨n, hn⟩ := he ⟨β, hβ⟩; obtain ⟨v, hvs, hvp₀⟩ := compat_iff.mp hc
        have hvp' : v.fst ≤ p' := (hvs.1.trans hst.1).trans ht
        have hyn : y n = F.res hp'₀ (ih β hβ).val := by dsimp only [y]; rw [hn]
        refine ⟨n, compat_iff.mpr ⟨v, hvs.trans hst, hvp', ?_⟩⟩
        change v.snd ≤ F.res hvp' (y n); rw [hyn, F.res_trans hvp' hp'₀]; exact hvp₀.2
    let U : Set P := {r : P | r ≤ p₀ ∧ ∃ w : Q r, (⟨r, w⟩ : TwoStep F) ∈ E ∧
      ∀ (β : Ω) (hβ : β < α), ¬ Compat (⟨r, w⟩ : TwoStep F) ⟨p₀, (ih β hβ).val⟩}
    have hU_low : IsLowerSet U := by
      rintro r s hsr ⟨hrp₀, w, hwE, hw_inc⟩
      have hle : (⟨s, F.res hsr w⟩ : TwoStep F) ≤ ⟨r, w⟩ := ⟨hsr, le_rfl⟩
      exact ⟨hsr.trans hrp₀, F.res hsr w, hElow hle hwE,
        fun β hβ hc ↦ hw_inc β hβ (hc.of_le_left hle)⟩
    obtain ⟨A, hAU, hA_anti, hA_meet⟩ := exists_maxAntichain_in_lowerSet hU_low
    have hA_le : ∀ a ∈ A, a ≤ p₀ := fun a ha ↦ (hAU ha).1
    have hA_pre : ∀ r₀ ≤ p₀, ∃ a ∈ A, Compat r₀ a := fun r₀ hr₀ ↦ by
      obtain ⟨r, hrr₀, w, hwE, hw_inc⟩ := havoid_dense r₀ hr₀
      obtain ⟨a, haA, hca⟩ := hA_meet r ⟨hrr₀.trans hr₀, w, hwE, hw_inc⟩
      exact ⟨a, haA, hca.of_le_left hrr₀⟩
    choose w hwE hw_inc using fun a : A ↦ (hAU a.property).2
    obtain ⟨z, -, hz⟩ := hmix p₀ ⊤ A hA_le hA_anti w (fun _ ↦ le_top.trans_eq (F.res_top _).symm)
    have hz_dense : IsDense (L z) := isDense_iff.mpr fun s ↦ by
      by_cases hcs : Compat s p₀
      · obtain ⟨r₀, hr₀s, hr₀p₀⟩ := compat_iff.mp hcs
        obtain ⟨a, haA, hca⟩ := hA_pre r₀ hr₀p₀; obtain ⟨r₁, hr₁r₀, hr₁a⟩ := compat_iff.mp hca
        have hr₁p₀ : r₁ ≤ p₀ := hr₁a.trans (hA_le a haA)
        have hle_a : (⟨r₁, F.res hr₁p₀ z⟩ : TwoStep F) ≤ ⟨a, w ⟨a, haA⟩⟩ := ⟨hr₁a, by
          rw [← F.res_trans hr₁a (hA_le a haA)]; exact (F.res hr₁a).monotone (hz ⟨a, haA⟩).1⟩
        exact ⟨r₁, hr₁r₀.trans hr₀s, Or.inl ⟨hr₁p₀, hElow hle_a (hwE ⟨a, haA⟩)⟩⟩
      · exact ⟨s, le_rfl, Or.inr hcs⟩
    refine ⟨⟨z, hz_dense⟩, fun r hr β hβ hc ↦ ?_⟩
    obtain ⟨a, haA, hca⟩ := hA_pre r hr; obtain ⟨r₁, hr₁r, hr₁a⟩ := compat_iff.mp hca
    obtain ⟨u₀, hu₀z, hu₀β⟩ := compat_iff.mp hc; let u₁ : Q r₁ := F.res hr₁r u₀
    have hle_a : (⟨r₁, u₁⟩ : TwoStep F) ≤ ⟨a, w ⟨a, haA⟩⟩ := ⟨hr₁a, by
      have h₁ : u₁ ≤ F.res (hr₁r.trans hr) z := by
        change F.res hr₁r u₀ ≤ F.res (hr₁r.trans hr) z
        rw [← F.res_trans hr₁r hr]; exact (F.res hr₁r).monotone hu₀z
      exact h₁.trans (by
        rw [← F.res_trans hr₁a (hA_le a haA)]; exact (F.res hr₁a).monotone (hz ⟨a, haA⟩).1)⟩
    have hle_β : (⟨r₁, u₁⟩ : TwoStep F) ≤ ⟨p₀, (ih β hβ).val⟩ := ⟨hr₁r.trans hr, by
      change F.res hr₁r u₀ ≤ F.res (hr₁r.trans hr) (ih β hβ).val
      rw [← F.res_trans hr₁r hr]; exact (F.res hr₁r).monotone hu₀β⟩
    exact hw_inc ⟨a, haA⟩ β hβ (compat_iff.mpr ⟨⟨r₁, u₁⟩, hle_a, hle_β⟩)
  let step : ∀ (α : Ω), (∀ β : Ω, β < α → StepData) → StepData :=
    fun α ih ↦ (hex_step α ih).choose
  let zSeq : Ω → StepData := WellFounded.fix wellFounded_lt step
  have hzSeq_inc : ∀ (ζ : Ω) (r : P) (hr : r ≤ p₀) (ξ : Ω), ξ < ζ →
      ¬ Compat (F.res hr (zSeq ζ).val) (F.res hr (zSeq ξ).val) := fun ζ ↦ by
    have hfix : zSeq ζ = step ζ (fun ξ _ ↦ zSeq ξ) := WellFounded.fix_eq wellFounded_lt step ζ
    have hspec := (hex_step ζ (fun ξ _ ↦ zSeq ξ)).choose_spec
    dsimp only [step] at hfix; rw [← hfix] at hspec; exact fun r hr ξ hξ ↦ hspec r hr ξ hξ
  obtain ⟨r, hr, ξ, ζ, hne, hc⟩ := hforced p₀ (fun α ↦ (zSeq α).val)
  exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ hzSeq_inc ζ r hr ξ hlt hc.symm)
    fun hgt ↦ hzSeq_inc ξ r hr ζ hgt hc

/-- **Two-Step Properness over `[IsOmegaClosed P]` with Forced-`ccc` Fiber**: if `P` is `ω`-closed
and `F : FiberedForcing P Q` satisfies `HasAntichainMixing` and `HasForcedChainCondition ℵ₁`, then
`TwoStep F` is proper. -/
theorem TwoStep.isProper_of_isOmegaClosed_of_hasForcedChainCondition
    {P : Type u} [Preorder P] [IsOmegaClosed P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing) (hforced : F.HasForcedChainCondition (Cardinal.aleph 1)) :
    IsProper (TwoStep F) where
  exists_club_master I D hd hlow := by
    choose stepP hstepP_le stepY hstepY_mem hstepY_pre using fun (i : I) (p : P) ↦
      exists_countable_same_fst_predense hmix hforced p (hd i) (hlow i)
    let emit : I → P → Set.CountableSubset (I ⊕ TwoStep F) := fun i p ↦
      ⟨Set.range (fun n : ℕ ↦ (Sum.inr ⟨stepP i p, stepY i p n⟩ : I ⊕ TwoStep F)),
        Set.countable_range _⟩
    let h : List (I ⊕ TwoStep F) → Set.CountableSubset (I ⊕ TwoStep F)
      | [Sum.inl i, Sum.inr q] => emit i q.fst
      | _ => ⊥
    refine ⟨Set.CountableSubset.skolemClosedSet h, Set.CountableSubset.isClub_skolemClosedSet h,
      fun Z hZ q₀ hq₀Z ↦ ?_⟩
    let ZI : Set I := Sum.inl ⁻¹' (Z : Set (I ⊕ TwoStep F))
    rcases ZI.eq_empty_or_nonempty with hEmpty | hNe
    · exact ⟨q₀, le_rfl, fun _ ⟨i, hiZ, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hEmpty i hiZ)⟩
    · have hZI_cnt : ZI.Countable :=
        (Set.CountableSubset.countable_coe Z).preimage Sum.inl_injective
      obtain ⟨e, he⟩ := hZI_cnt.exists_eq_range hNe
      let seq : ℕ → {q : TwoStep F // Sum.inr q ∈ Z} := Nat.rec ⟨q₀, hq₀Z⟩ fun k cur ↦
        ⟨⟨stepP (e k) cur.val.fst, stepY (e k) cur.val.fst 0⟩,
          hZ [Sum.inl (e k), Sum.inr cur.val] (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨by change e k ∈ ZI; rw [he]; exact Set.mem_range_self k, cur.property⟩) ⟨0, rfl⟩⟩
      obtain ⟨pStar, hpStar⟩ := IsOmegaClosed.exists_lowerBound_nat (fun k ↦ (seq k).val.fst)
        (antitone_nat_of_succ_le fun k ↦ hstepP_le (e k) (seq k).val.fst)
      refine ⟨⟨pStar, F.res (hpStar 0) q₀.snd⟩, ⟨hpStar 0, le_rfl⟩, ?_⟩
      rintro _ ⟨i, hiZ, rfl⟩ r hrq; obtain ⟨k, rfl⟩ : i ∈ Set.range e := he ▸ hiZ
      let qk := (seq k).val
      obtain ⟨n, hcompat⟩ := hstepY_pre (e k) qk.fst r (hrq.1.trans (hpStar (k + 1)))
      have hsZ : Sum.inr (⟨stepP (e k) qk.fst, stepY (e k) qk.fst n⟩ : TwoStep F) ∈ Z :=
        hZ [Sum.inl (e k), Sum.inr qk] (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨by change e k ∈ ZI; rw [he]; exact ⟨k, rfl⟩, (seq k).property⟩) ⟨n, rfl⟩
      exact ⟨⟨stepP (e k) qk.fst, stepY (e k) qk.fst n⟩, ⟨hstepY_mem (e k) qk.fst n, hsZ⟩, hcompat⟩

/-- Concrete `[Nontrivial]` witness under standard Lean axioms for
`PaperLib.Forcing.TwoStep.isProper_of_isOmegaClosed_of_hasForcedChainCondition`: iterating
`AlephOneCohenBase` with maximal-antichain names in the uncountable poset
`LuzinSubfamilyPoset (fun _ ↦ Set.univ)` yields a `[Nontrivial]` proper two-step poset that
simultaneously fails `HasCCC` and `IsOmegaClosed`. -/
theorem nontrivial_isProper_twoStep_alephOneCohenBase_luzinConstUniv :
    let R₀ : Type := LuzinSubfamilyPoset (fun _ ↦ Set.univ)
    let F₀ := MaxAntichainName.fiberedForcing AlephOneCohenBase R₀
    Nontrivial (TwoStep F₀) ∧ IsProper (TwoStep F₀) ∧
      ¬ Countable R₀ ∧ ¬ HasCCC (TwoStep F₀) ∧ ¬ IsOmegaClosed (TwoStep F₀) := by
  intro R₀ F₀; let Ω₀ : Type := (Ordinal.omega 1).ToType
  have hcompat_all : ∀ c₁ c₂ : R₀, Compat c₁ c₂ := fun c₁ c₂ ↦
    LuzinSubfamilyPoset.compat_of_cross
      (fun _ _ _ _ _ _ hsub ↦ lt_irrefl c₁.bound (Set.mem_Iio.mp (hsub ⟨trivial, trivial⟩)))
      (fun _ _ _ _ _ _ hsub ↦ lt_irrefl c₂.bound (Set.mem_Iio.mp (hsub ⟨trivial, trivial⟩)))
  have hforced : F₀.HasForcedChainCondition (Cardinal.aleph 1) := by
    intro p₀ z; let C₀ : Type := (Cardinal.aleph 1).ord.ToType
    let eOrd : Ω₀ ≃ C₀ := Equiv.cast (congrArg Ordinal.ToType (Cardinal.ord_aleph 1).symm)
    obtain ⟨ω₀⟩ : Nonempty Ω₀ := Ordinal.nonempty_omegaOneToType
    let ξ := eOrd ω₀; let ζ := eOrd (Ordinal.omegaOneSucc ω₀)
    obtain ⟨r₁, hr₁, c₁, hc₁⟩ := MaxAntichainName.exists_const_eq_res (z ξ)
    obtain ⟨r₂, hr₂, c₂, hc₂⟩ := MaxAntichainName.exists_const_eq_res (F₀.res hr₁ (z ζ))
    obtain ⟨c₃, hc₃₁, hc₃₂⟩ := compat_iff.mp (hcompat_all c₁ c₂)
    refine ⟨r₂, hr₂.trans hr₁, ξ, ζ, eOrd.injective.ne (Ordinal.lt_omegaOneSucc ω₀).ne,
      compat_iff.mpr ⟨MaxAntichainName.const r₂ c₃, ?_, ?_⟩⟩
    · rw [← F₀.res_trans hr₂ hr₁, hc₁, MaxAntichainName.res_const]
      exact MaxAntichainName.const_le_const_iff.mpr hc₃₁
    · rw [← F₀.res_trans hr₂ hr₁, hc₂]; exact MaxAntichainName.const_le_const_iff.mpr hc₃₂
  have hprop : IsProper (TwoStep F₀) := TwoStep.isProper_of_isOmegaClosed_of_hasForcedChainCondition
    (MaxAntichainName.hasAntichainMixing _ _) hforced
  have hunc_R₀ : ¬ Countable R₀ := fun hcnt ↦ by
    have : Countable Ω₀ := (show Function.Injective (fun α : Ω₀ ↦ (⟨{α}, 0⟩ : R₀)) from
      fun _ _ h ↦ Finset.singleton_injective (congrArg LuzinSubfamilyPoset.dom h)).countable
    obtain ⟨ω₀⟩ : Nonempty Ω₀ := Ordinal.nonempty_omegaOneToType
    exact Ordinal.not_countable_Ici_omegaOneToType ω₀ (Set.to_countable _)
  have hnot_ccc : ¬ HasCCC (TwoStep F₀) := fun hccc ↦ by
    have : HasCCC AlephOneCohenBase := @TwoStep.hasCCC_base_of_twoStep _ _ _ _ _ F₀ hccc
    exact nontrivial_isProper_not_hasCCC_not_isOmegaClosed_separationPoset.2.2.1
      ((SeparationFiber.isDenseEmbedding_toTwoStep
        (MaxAntichainName.hasAntichainMixing _ _)).isCompleteEmbedding.hasCCC
        (Q := TwoStep SeparationFiber))
  have hnot_closed : ¬ IsOmegaClosed (TwoStep F₀) := fun hclosed ↦
    not_isOmegaClosed_luzinSubfamilyPoset (fun _ : Ω₀ ↦ Set.univ) ⟨fun f hf ↦ by
      obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat
        (fun n ↦ (⟨⊤, MaxAntichainName.const ⊤ (f n)⟩ : TwoStep F₀))
        (fun _ _ hmn ↦ ⟨le_rfl, by
          rw [MaxAntichainName.res_const, MaxAntichainName.const_le_const_iff]; exact hf hmn⟩)
      obtain ⟨r, hr, c, hc⟩ := MaxAntichainName.exists_const_eq_res q.snd
      refine ⟨c, fun n ↦ ?_⟩; obtain ⟨hqn_fst, hqn_snd⟩ := hq n
      have hle : F₀.res hr q.snd ≤ MaxAntichainName.const r (f n) :=
        ((F₀.res hr).monotone hqn_snd).trans_eq
          (by rw [F₀.res_trans hr hqn_fst, MaxAntichainName.res_const])
      rwa [hc, MaxAntichainName.const_le_const_iff] at hle⟩
  exact ⟨TwoStep.nontrivial_of_fiber (F := F₀) ⊤, hprop, hunc_R₀, hnot_ccc, hnot_closed⟩

end TwoStepProperOfOmegaClosed

/-! ### 4. Boolean-valued two-step forced Luzin subfamily theorem -/

section TwoStepLuzinSubfamily

private lemma exists_le_toRegularOpen_le_of_inf_ne_bot {P : Type*} [Preorder P]
    {r : P} {w : RegularOpenAlgebra P} (hne : toRegularOpen r ⊓ w ≠ ⊥) :
    ∃ r' ≤ r, toRegularOpen r' ≤ w := by
  obtain ⟨s₀, hs₀⟩ := exists_toRegularOpen_le hne
  obtain ⟨r', hr's₀, hr'r⟩ :=
    compat_iff.mp ((toRegularOpen_le_iff.mp (hs₀.trans inf_le_left)) s₀ le_rfl)
  exact ⟨r', hr'r, (toRegularOpen.monotone hr's₀).trans (hs₀.trans inf_le_right)⟩

private lemma exists_le_of_le_iSup {P : Type*} [Preorder P] {ι : Sort*}
    {r : P} {f : ι → RegularOpenAlgebra P} (hle : toRegularOpen r ≤ ⨆ i : ι, f i) :
    ∃ (i : ι), ∃ r' ≤ r, toRegularOpen r' ≤ f i := by
  by_contra hno; push Not at hno
  have hbot : ∀ i : ι, toRegularOpen r ⊓ f i = ⊥ := fun i ↦ by
    by_contra hne; obtain ⟨r', hr'r, hr'f⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot hne
    exact hno i r' hr'r hr'f
  exact toRegularOpen_ne_bot r (by
    calc toRegularOpen r = toRegularOpen r ⊓ ⨆ i : ι, f i := (inf_eq_left.mpr hle).symm
      _ = ⨆ i : ι, (toRegularOpen r ⊓ f i) := inf_iSup_eq (toRegularOpen r) f
      _ = ⊥ := iSup_eq_bot.mpr hbot)

private lemma exists_le_of_le_biSup {P : Type*} [Preorder P] {ι : Type*} {p : ι → Prop}
    {r : P} {f : ι → RegularOpenAlgebra P} (hle : toRegularOpen r ≤ ⨆ (i : ι) (_ : p i), f i) :
    ∃ i : ι, p i ∧ ∃ r' ≤ r, toRegularOpen r' ≤ f i := by
  obtain ⟨i, r₁, hr₁r, hr₁⟩ := exists_le_of_le_iSup hle
  obtain ⟨hi, r', hr'r₁, hr'⟩ := exists_le_of_le_iSup hr₁
  exact ⟨i, hi, r', hr'r₁.trans hr₁r, hr'⟩

private lemma exists_le_compl_of_not_toRegularOpen_le {P : Type*} [Preorder P]
    {r : P} {w : RegularOpenAlgebra P} (hnot : ¬ toRegularOpen r ≤ w) :
    ∃ r' ≤ r, toRegularOpen r' ≤ wᶜ :=
  exists_le_toRegularOpen_le_of_inf_ne_bot
    (by rw [← sdiff_eq]; exact fun hbot ↦ hnot (sdiff_eq_bot_iff.mp hbot))

private lemma toRegularOpen_le_of_forall_le_exists {P : Type*} [Preorder P]
    {r : P} {w : RegularOpenAlgebra P}
    (h : ∀ r₁ ≤ r, ∃ r₂ ≤ r₁, toRegularOpen r₂ ≤ w) : toRegularOpen r ≤ w := by
  by_contra hnot; obtain ⟨r₁, hr₁r, hr₁c⟩ := exists_le_compl_of_not_toRegularOpen_le hnot
  obtain ⟨r₂, hr₂r₁, hr₂w⟩ := h r₁ hr₁r
  exact toRegularOpen_ne_bot r₂ (le_bot_iff.mp
    ((le_inf hr₂w ((toRegularOpen.monotone hr₂r₁).trans hr₁c)).trans_eq inf_compl_eq_bot))

private lemma eq_top_of_forall_exists_toRegularOpen_le {P : Type*} [Preorder P]
    {w : RegularOpenAlgebra P} (h : ∀ r : P, ∃ r' ≤ r, toRegularOpen r' ≤ w) : w = ⊤ := by
  by_contra hne
  have hne_bot : wᶜ ≠ ⊥ := fun hc ↦ hne (by simpa using congrArg Compl.compl hc)
  obtain ⟨r, hr⟩ := exists_toRegularOpen_le hne_bot
  obtain ⟨r', hr'r, hr'w⟩ := h r
  exact toRegularOpen_ne_bot r' (le_bot_iff.mp
    ((le_inf hr'w ((toRegularOpen.monotone hr'r).trans hr)).trans_eq inf_compl_eq_bot))

private abbrev LuzinCond : Type u := Finset (Ordinal.omega 1 : Ordinal.{u}).ToType × ℕ

private def CondForcesLe {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    (s : P) (c₂ c₁ : LuzinCond.{u}) : Prop :=
  c₁.1 ⊆ c₂.1 ∧ c₁.2 ≤ c₂.2 ∧ ∀ α ∈ c₁.1, ∀ β ∈ c₂.1, β ∉ c₁.1 → β < α →
    toRegularOpen s ≤ ⨆ m ≥ c₁.2, a β m ⊓ a α m

private lemma condForcesLe_mono {P : Type u} [Preorder P]
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P}
    {s t : P} (hts : t ≤ s) {c₂ c₁ : LuzinCond.{u}} (h : CondForcesLe a s c₂ c₁) :
    CondForcesLe a t c₂ c₁ :=
  ⟨h.1, h.2.1,
    fun α hα β hβ hβnot hβα ↦ (toRegularOpen.monotone hts).trans (h.2.2 α hα β hβ hβnot hβα)⟩

private lemma condForcesLe_refl {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    (s : P) (c : LuzinCond.{u}) : CondForcesLe a s c c :=
  ⟨Finset.Subset.refl _, le_rfl, fun _ _ _ h hnot ↦ False.elim (hnot h)⟩

private lemma condForcesLe_trans {P : Type u} [Preorder P]
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P}
    {s : P} {c₃ c₂ c₁ : LuzinCond.{u}}
    (h₃₂ : CondForcesLe a s c₃ c₂) (h₂₁ : CondForcesLe a s c₂ c₁) :
    CondForcesLe a s c₃ c₁ := by
  refine ⟨h₂₁.1.trans h₃₂.1, h₂₁.2.1.trans h₃₂.2.1, fun α hα₁ β hβ₃ hβnot₁ hβα ↦ ?_⟩
  by_cases hβ₂ : β ∈ c₂.1
  · exact h₂₁.2.2 α hα₁ β hβ₂ hβnot₁ hβα
  · exact (h₃₂.2.2 α (h₂₁.1 hα₁) β hβ₃ hβ₂ hβα).trans
      (iSup₂_le fun m hm ↦ le_iSup₂_of_le m (h₂₁.2.1.trans hm) le_rfl)

private lemma condForcesLe_top {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    (s : P) (c : LuzinCond.{u}) : CondForcesLe a s c (∅, 0) :=
  ⟨Finset.empty_subset _, Nat.zero_le _, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

private def LuzinName {P : Type u} [Preorder P]
    (_a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P) (p : P) : Type u :=
  Quotient (maxAntichainNameSetoid P LuzinCond.{u} p)

private def LuzinRawLe {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P) {p : P}
    (y x : {f : P → Option LuzinCond.{u} // IsLocalName p f}) : Prop :=
  ∀ r ≤ p, ∃ s ≤ r, ∃ cy cx : LuzinCond.{u},
    y.val s = some cy ∧ x.val s = some cx ∧ CondForcesLe a s cy cx

private lemma luzinRawLe_congr {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P) {p : P}
    {y₁ y₂ x₁ x₂ : {f : P → Option LuzinCond.{u} // IsLocalName p f}}
    (hy : (maxAntichainNameSetoid P LuzinCond.{u} p).r y₁ y₂)
    (hx : (maxAntichainNameSetoid P LuzinCond.{u} p).r x₁ x₂) :
    LuzinRawLe a y₁ x₁ ↔ LuzinRawLe a y₂ x₂ := by
  have aux : ∀ {u₁ u₂ v₁ v₂ : {f : P → Option LuzinCond.{u} // IsLocalName p f}},
      (maxAntichainNameSetoid P LuzinCond.{u} p).r u₁ u₂ →
      (maxAntichainNameSetoid P LuzinCond.{u} p).r v₁ v₂ →
      LuzinRawLe a u₁ v₁ → LuzinRawLe a u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv huv r hrp
    obtain ⟨s₁, hs₁r, cu, hu₁, hu₂⟩ := hu r hrp
    obtain ⟨s₂, hs₂s₁, cu', cv', hu₁', hv₁', hle⟩ := huv s₁ (hs₁r.trans hrp)
    obtain ⟨s₃, hs₃s₂, cv, hv₁, hv₂⟩ := hv s₂ ((hs₂s₁.trans hs₁r).trans hrp)
    have hcu : cu = cu' := Option.some.inj ((u₁.property.1 hs₂s₁ hu₁).symm.trans hu₁')
    have hcv : cv' = cv := Option.some.inj ((v₁.property.1 hs₃s₂ hv₁').symm.trans hv₁)
    exact ⟨s₃, (hs₃s₂.trans hs₂s₁).trans hs₁r, cu, cv, u₂.property.1 (hs₃s₂.trans hs₂s₁) hu₂, hv₂,
      condForcesLe_mono hs₃s₂ (hcu ▸ hcv ▸ hle)⟩
  exact ⟨aux hy hx, aux ((maxAntichainNameSetoid P LuzinCond.{u} p).symm hy)
    ((maxAntichainNameSetoid P LuzinCond.{u} p).symm hx)⟩

private instance instPreorderLuzinName {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P) (p : P) :
    Preorder (LuzinName a p) where
  le := Quotient.lift₂ (LuzinRawLe a) fun _ _ _ _ hy hx ↦ propext (luzinRawLe_congr a hy hx)
  le_refl := Quotient.ind fun x r hrp ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r hrp; ⟨s, hsr, c, c, hs, hs, condForcesLe_refl a s c⟩
  le_trans := Quotient.ind fun z ↦ Quotient.ind fun y ↦ Quotient.ind fun x hzy hyx r hrp ↦ by
    obtain ⟨s₁, hs₁r, cz, cy₁, hz₁, hy₁, hle₁⟩ := hzy r hrp
    obtain ⟨s₂, hs₂s₁, cy₂, cx, hy₂, hx₂, hle₂⟩ := hyx s₁ (hs₁r.trans hrp)
    have hcy : cy₁ = cy₂ := Option.some.inj ((y.property.1 hs₂s₁ hy₁).symm.trans hy₂)
    exact ⟨s₂, hs₂s₁.trans hs₁r, cz, cx, z.property.1 hs₂s₁ hz₁, hx₂,
      condForcesLe_trans (condForcesLe_mono hs₂s₁ hle₁) (hcy ▸ hle₂)⟩

private def luzinConst {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    (p : P) (c : LuzinCond.{u}) : LuzinName a p :=
  Quotient.mk'' ⟨fun _ ↦ some c, fun _ _ _ _ h ↦ h, fun r _ ↦ ⟨r, le_rfl, c, rfl⟩⟩

private instance instOrderTopLuzinName {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P) (p : P) :
    OrderTop (LuzinName a p) where
  top := luzinConst a p (∅, 0)
  le_top := Quotient.ind fun x r hrp ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r hrp; ⟨s, hsr, c, (∅, 0), hs, rfl, condForcesLe_top a s c⟩

private lemma luzinConst_le_luzinConst_iff {P : Type u} [Preorder P]
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P}
    {p : P} {c₂ c₁ : LuzinCond.{u}} :
    luzinConst a p c₂ ≤ luzinConst a p c₁ ↔ CondForcesLe a p c₂ c₁ := by
  refine ⟨fun h ↦ ?_, fun h r hrp ↦ ⟨r, le_rfl, c₂, c₁, rfl, rfl, condForcesLe_mono hrp h⟩⟩
  obtain ⟨_, _, cy₀, cx₀, h₂₀, h₁₀, hle₀⟩ := h p le_rfl
  obtain rfl : c₂ = cy₀ := Option.some.inj h₂₀; obtain rfl : c₁ = cx₀ := Option.some.inj h₁₀
  refine ⟨hle₀.1, hle₀.2.1, fun α hα β hβ hβnot hβα ↦
    toRegularOpen_le_of_forall_le_exists fun r hrp ↦ ?_⟩
  obtain ⟨s, hsr, cy, cx, h₂, h₁, hle⟩ := h r hrp
  obtain rfl : c₂ = cy := Option.some.inj h₂; obtain rfl : c₁ = cx := Option.some.inj h₁
  exact ⟨s, hsr, hle.2.2 α hα β hβ hβnot hβα⟩

private def luzinFiberedForcing {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P) :
    FiberedForcing P (LuzinName a) where
  res {_ _} h :=
    { toFun := Quotient.map' (fun x ↦ ⟨x.val, x.property.1, fun r hr ↦ x.property.2 r (hr.trans h)⟩)
        fun _ _ hx r hr ↦ hx r (hr.trans h)
      monotone' := Quotient.ind₂ fun _ _ hyx r hr ↦ hyx r (hr.trans h) }
  res_refl _ := Quotient.ind fun x ↦ Quotient.sound' fun r hr ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r hr; ⟨s, hsr, c, hs, hs⟩
  res_trans {_ _ _} h₂ h₁ := Quotient.ind fun x ↦ Quotient.sound' fun r hr ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r ((hr.trans h₂).trans h₁); ⟨s, hsr, c, hs, hs⟩
  res_top {_ _} _ := Quotient.sound' fun r _ ↦ ⟨r, le_rfl, (∅, 0), rfl, rfl⟩

private lemma luzinRes_const {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    {p' p : P} (h : p' ≤ p) (c : LuzinCond.{u}) :
    (luzinFiberedForcing a).res h (luzinConst a p c) = luzinConst a p' c :=
  Quotient.sound' fun r _ ↦ ⟨r, le_rfl, c, rfl, rfl⟩

private lemma exists_luzinConst_eq_res {P : Type u} [Preorder P]
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P}
    {p : P} (x : LuzinName a p) :
    ∃ (r : P) (hr : r ≤ p) (c : LuzinCond.{u}),
      (luzinFiberedForcing a).res hr x = luzinConst a r c := by
  obtain ⟨x_raw, rfl⟩ := Quotient.exists_rep x
  obtain ⟨s, hsp, c, hs⟩ := x_raw.property.2 p le_rfl
  exact ⟨s, hsp, c, Quotient.sound' fun r hrs ↦ ⟨r, le_rfl, c, x_raw.property.1 hrs hs, rfl⟩⟩

private lemma hasAntichainMixing_luzinFiberedForcing {P : Type u} [Preorder P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P) :
    (luzinFiberedForcing a).HasAntichainMixing := by
  classical
  intro p x₀ A hA hanti y₀ hy₀; obtain ⟨x, rfl⟩ := Quotient.exists_rep x₀
  choose y hy_rep using fun b : A ↦ Quotient.exists_rep (y₀ b)
  let Br : P → LuzinCond.{u} → Prop := fun s c ↦ ∃ b : A, s ≤ b.val ∧ (y b).val s = some c
  have hBr_uniq : ∀ {s : P} {c₁ c₂ : LuzinCond.{u}}, Br s c₁ → Br s c₂ → c₁ = c₂ := by
    rintro s c₁ c₂ ⟨b₁, hs₁, hc₁⟩ ⟨b₂, hs₂, hc₂⟩
    obtain rfl : b₁ = b₂ :=
        Subtype.ext (hanti.eq b₁.property b₂.property (compat_iff.mpr ⟨s, hs₁, hs₂⟩))
    exact Option.some.inj (hc₁.symm.trans hc₂)
  let g : P → Option LuzinCond.{u} := fun s ↦
    if hb : ∃ c, Br s c then some (Classical.choose hb)
    else if ∀ b ∈ A, ¬ Compat s b then x.val s else none
  have hg_br : ∀ {s : P} {c : LuzinCond.{u}}, Br s c → g s = some c := fun hc ↦ by
    have hb : ∃ c', Br _ c' := ⟨_, hc⟩
    dsimp only [g]; rw [dite_eq_left hb]
    exact congrArg some (hBr_uniq (Classical.choose_spec hb) hc)
  have hg_disj : ∀ {s : P}, (∀ b ∈ A, ¬ Compat s b) → g s = x.val s := fun hd ↦ by
    have hnb : ¬ ∃ c, Br _ c := fun ⟨_, b, hsb, _⟩ ↦ hd b.val b.property (compat_of_le_right hsb)
    dsimp only [g]; rw [dite_eq_right hnb, ite_eq_left hd]
  have hg_loc : IsLocalName p g := by
    refine ⟨fun {s t c} hts hs ↦ ?_, fun r hrp ↦ ?_⟩
    · by_cases hb : ∃ c', Br s c'
      · obtain ⟨c', b, hsb, hc'⟩ := hb
        exact (hg_br ⟨b, hts.trans hsb, (y b).property.1 hts hc'⟩).trans
          ((hg_br ⟨b, hsb, hc'⟩).symm.trans hs)
      · by_cases hd : ∀ b ∈ A, ¬ Compat s b
        · rw [hg_disj hd] at hs
          rw [hg_disj fun b hb hc ↦ hd b hb (hc.of_le_left hts)]; exact x.property.1 hts hs
        · simp only [g, hb, hd, ↓reduceDIte, ↓reduceIte] at hs; cases hs
    · by_cases hm : ∃ b ∈ A, Compat r b
      · obtain ⟨b, hb, hc⟩ := hm; obtain ⟨s₁, hs₁r, hs₁b⟩ := compat_iff.mp hc
        obtain ⟨s, hss₁, c, hs⟩ := (y ⟨b, hb⟩).property.2 s₁ hs₁b
        exact ⟨s, hss₁.trans hs₁r, c, hg_br ⟨⟨b, hb⟩, hss₁.trans hs₁b, hs⟩⟩
      · push Not at hm; obtain ⟨s, hsr, c, hs⟩ := x.property.2 r hrp
        exact ⟨s, hsr, c, (hg_disj fun b hb hc ↦ hm b hb (hc.of_le_left hsr)).trans hs⟩
  refine ⟨Quotient.mk'' ⟨g, hg_loc⟩, fun r hrp ↦ ?_, fun b₀ ↦ ?_⟩
  · by_cases hm : ∃ b ∈ A, Compat r b
    · obtain ⟨b, hb, hc⟩ := hm; obtain ⟨s₁, hs₁r, hs₁b⟩ := compat_iff.mp hc
      have hy_le : LuzinRawLe a (y ⟨b, hb⟩)
          ⟨x.val, x.property.1, fun r hr ↦ x.property.2 r (hr.trans (hA b hb))⟩ := by
        have h := hy₀ ⟨b, hb⟩; rwa [← hy_rep ⟨b, hb⟩] at h
      obtain ⟨s, hss₁, cy, cx, hys, hxs, hle⟩ := hy_le s₁ hs₁b
      exact ⟨s, hss₁.trans hs₁r, cy, cx, hg_br ⟨⟨b, hb⟩, hss₁.trans hs₁b, hys⟩, hxs, hle⟩
    · push Not at hm; obtain ⟨s, hsr, c, hs⟩ := x.property.2 r hrp
      exact ⟨s, hsr, c, c, (hg_disj fun b hb hc ↦ hm b hb (hc.of_le_left hsr)).trans hs, hs,
        condForcesLe_refl a s c⟩
  · have h_eq : (luzinFiberedForcing a).res (hA b₀.val b₀.property) (Quotient.mk'' ⟨g, hg_loc⟩) =
        y₀ b₀ := by
      rw [← hy_rep b₀]; refine Quotient.sound' fun r hrb₀ ↦ ?_
      obtain ⟨s, hsr, c, hys⟩ := (y b₀).property.2 r hrb₀
      exact ⟨s, hsr, c, hg_br ⟨b₀, hsr.trans hrb₀, hys⟩, hys⟩
    exact ⟨h_eq.le, h_eq.ge⟩

private lemma hasForcedChainCondition_luzinFiberedForcing
    {P : Type u} [Preorder P] [IsOmegaClosed P]
    {a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P}
    {u : Set ℕ → RegularOpenAlgebra P}
    (ha_inf : ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (m : ℕ), ⨆ n ≥ m, a α n = ⊤)
    (hu_compl : ∀ A : Set ℕ, u A ⊔ u Aᶜ = ⊤)
    (hu_tail : ∀ A : Set ℕ, u A ≤
      ⨆ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
        ⨅ α ≥ γ, ⨆ N : ℕ, ⨅ n ≥ N,
          a α n ⇨ @ite (RegularOpenAlgebra P) (n ∈ A) (Classical.propDecidable _) ⊤ ⊥) :
    (luzinFiberedForcing a).HasForcedChainCondition (Cardinal.aleph 1) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType; let F := luzinFiberedForcing a
  obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  let eOrd : Ω ≃ (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
    Equiv.cast (congrArg Ordinal.ToType (Cardinal.ord_aleph 1).symm)
  intro p₀ z₀; let z : Ω → LuzinName a p₀ := fun η ↦ z₀ (eOrd η)
  let Decides : P → Ω → LuzinCond.{u} → Prop :=
    fun r η c ↦ ∃ hr : r ≤ p₀, F.res hr (z η) = luzinConst a r c
  have hDec_mono : ∀ {r' r : P} {η : Ω} {c : LuzinCond.{u}},
      r' ≤ r → Decides r η c → Decides r' η c := by
    rintro r' r η c hr' ⟨hr, heq⟩
    exact ⟨hr'.trans hr, by rw [← F.res_trans hr' hr, heq, luzinRes_const]⟩
  have hDec_dense : ∀ {r : P}, r ≤ p₀ → ∀ η : Ω, ∃ s ≤ r, ∃ c : LuzinCond.{u}, Decides s η c := by
    intro r hr η; obtain ⟨s, hsr, c, hc⟩ := exists_luzinConst_eq_res (F.res hr (z η))
    exact ⟨s, hsr, c, hsr.trans hr, by rw [← F.res_trans hsr hr]; exact hc⟩
  let CohUnb : P → Finset Ω → ℕ → ℕ → Prop := fun r₀ R m N ↦
    r₀ ≤ p₀ ∧ ∀ r' ≤ r₀, ∀ γ₀ : Ω, ∃ r'' ≤ r', ∃ η : Ω, γ₀ ≤ η ∧
      ∃ dom : Finset Ω, R ⊆ dom ∧ dom.card = m ∧ Decides r'' η (dom, N)
  have hex_mN : ∃ (r₀ : P) (m N : ℕ), CohUnb r₀ ∅ m N := by
    by_contra hno; push Not at hno
    have hkill : ∀ (q : {q : P // q ≤ p₀}) (t : ℕ),
        ∃ (q' : {q : P // q ≤ p₀}), q'.val ≤ q.val ∧ ∃ γ₀ : Ω,
          ∀ r'' ≤ q'.val, ∀ η : Ω, γ₀ ≤ η → ∀ dom : Finset Ω,
            ¬ (dom.card = (Nat.unpair t).1 ∧ Decides r'' η (dom, (Nat.unpair t).2)) := by
      intro q t; have hnot := hno q.val (Nat.unpair t).1 (Nat.unpair t).2
      dsimp only [CohUnb] at hnot; push Not at hnot; obtain ⟨r', hr'q, γ₀, hγ₀⟩ := hnot q.property
      exact ⟨⟨r', hr'q.trans q.property⟩, hr'q, γ₀, fun r'' hr'' η hη dom ⟨hcard, hdec⟩ ↦
        hγ₀ r'' hr'' η hη dom (Finset.empty_subset dom) hcard hdec⟩
    choose nextQ hnextQ_le γKill hγKill using hkill
    let pSeq : ℕ → {q : P // q ≤ p₀} := Nat.rec ⟨p₀, le_rfl⟩ fun t cur ↦ nextQ cur t
    obtain ⟨qStar, hqStar⟩ := IsOmegaClosed.exists_lowerBound_nat (fun t ↦ (pSeq t).val)
      (antitone_nat_of_succ_le fun t ↦ hnextQ_le (pSeq t) t)
    obtain ⟨γStar, hγStar⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      (Set.countable_range fun t ↦ γKill (pSeq t) t)
    obtain ⟨r'', hr'', c, hdec⟩ := hDec_dense (hqStar 0) γStar
    let t := Nat.pair c.1.card c.2
    have hunp : Nat.unpair t = (c.1.card, c.2) := Nat.unpair_pair c.1.card c.2
    exact hγKill (pSeq t) t r'' (hr''.trans (hqStar (t + 1))) γStar
      (hγStar _ ⟨t, rfl⟩).le c.1 ⟨by simp [hunp], by simpa [hunp] using hdec⟩
  obtain ⟨r₀, m, N, hcoh₀⟩ := hex_mN
  have hmax_root : ∀ (fuel : ℕ) (R₀ : Finset Ω) (q₀ : P),
      CohUnb q₀ R₀ m N → m - R₀.card ≤ fuel →
      ∃ (r₁ : P) (R : Finset Ω), r₁ ≤ q₀ ∧ CohUnb r₁ R m N ∧
        ∀ r' ≤ r₁, ∀ α : Ω, α ∉ R → ¬ CohUnb r' (insert α R) m N := by
    intro fuel; induction fuel with
    | zero =>
      intro R₀ q₀ hcoh hle; refine ⟨q₀, R₀, le_rfl, hcoh, fun r' _ α hαR hc_ins ↦ ?_⟩
      obtain ⟨_, _, _, _, dom, hsub, hcard, -⟩ := hc_ins.2 r' le_rfl ω₀
      exact not_lt_of_ge (Finset.card_le_card hsub)
        (by rw [Finset.card_insert_of_notMem hαR, hcard]; omega)
    | succ fuel ih =>
      intro R₀ q₀ hcoh _
      by_cases hex : ∃ r' ≤ q₀, ∃ α : Ω, α ∉ R₀ ∧ CohUnb r' (insert α R₀) m N
      · obtain ⟨r', hr'q₀, α, hαR, hc_ins⟩ := hex
        obtain ⟨_, _, _, _, dom, hsub, hcard, -⟩ := hc_ins.2 r' le_rfl ω₀
        have hcard_le : (insert α R₀).card ≤ m := hcard ▸ Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hαR] at hcard_le
        have hfuel : m - (insert α R₀).card ≤ fuel := by
          rw [Finset.card_insert_of_notMem hαR]; omega
        obtain ⟨r₁, R, hr₁r', hcoh₁, hmax⟩ := ih (insert α R₀) r' hc_ins hfuel
        exact ⟨r₁, R, hr₁r'.trans hr'q₀, hcoh₁, hmax⟩
      · push Not at hex; exact ⟨q₀, R₀, le_rfl, hcoh, hex⟩
  obtain ⟨r₁, R, -, hcohR, hR_max⟩ := hmax_root m ∅ r₀ hcoh₀ (by simp)
  obtain ⟨_, _, _, _, dom₀, hRdom₀, hcard₀, -⟩ := hcohR.2 r₁ le_rfl ω₀
  have hR_le_m : R.card ≤ m := hcard₀ ▸ Finset.card_le_card hRdom₀
  let k : ℕ := m - R.card
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hR_eq_m : R.card = m := by omega
    obtain ⟨r₂, hr₂r₁, ξ, -, dom₁, hR₁, hc₁, hdec₁⟩ := hcohR.2 r₁ le_rfl ω₀
    obtain ⟨r₃, hr₃r₂, η, hηgt, dom₂, hR₂, hc₂, hdec₂⟩ := hcohR.2 r₂ hr₂r₁ (Ordinal.omegaOneSucc ξ)
    have hdom₁ : dom₁ = R := (Finset.eq_of_subset_of_card_le hR₁ (hc₁.trans hR_eq_m.symm).le).symm
    have hdom₂ : dom₂ = R := (Finset.eq_of_subset_of_card_le hR₂ (hc₂.trans hR_eq_m.symm).le).symm
    obtain ⟨hr₃p₀, heq₁⟩ := hDec_mono hr₃r₂ (hdom₁ ▸ hdec₁); obtain ⟨_, heq₂⟩ := hdom₂ ▸ hdec₂
    refine ⟨r₃, hr₃p₀, eOrd ξ, eOrd η, eOrd.injective.ne (Ordinal.omegaOneSucc_le_iff.mp hηgt).ne,
      ?_⟩
    change Compat (F.res hr₃p₀ (z ξ)) (F.res hr₃p₀ (z η)); rw [heq₁, heq₂]
  · have hpetal_unb : ∀ r' ≤ r₁, ∀ γ₀ : Ω, ∃ r'' ≤ r', ∃ η : Ω, γ₀ ≤ η ∧
        ∃ dom : Finset Ω, R ⊆ dom ∧ (dom \ R).card = k ∧
          (∀ β ∈ dom \ R, γ₀ ≤ β) ∧ Decides r'' η (dom, N) := by
      intro r' hr'r₁ γ₀; let Sprev : Set Ω := {α : Ω | α < γ₀ ∧ α ∉ R}
      rcases Sprev.eq_empty_or_nonempty with hEmp | hNe
      · obtain ⟨r'', hr'', η, hη, dom, hRdom, hcard, hdec⟩ := hcohR.2 r' hr'r₁ γ₀
        refine ⟨r'', hr'', η, hη, dom, hRdom, by rw [Finset.card_sdiff_of_subset hRdom, hcard],
          fun β hβ ↦ ?_, hdec⟩
        by_contra hlt; exact Set.eq_empty_iff_forall_notMem.mp hEmp β
          ⟨lt_of_not_ge hlt, (Finset.mem_sdiff.mp hβ).2⟩
      · have hScnt : Sprev.Countable := (Ordinal.countable_Iio_omegaOneToType γ₀).mono fun _ h ↦ h.1
        obtain ⟨eS, heS⟩ := hScnt.exists_eq_range hNe
        have hkill_α : ∀ (q : {q : P // q ≤ r'}) (t : ℕ),
            ∃ (q' : {q : P // q ≤ r'}), q'.val ≤ q.val ∧ ∃ δ : Ω,
              ∀ q'' ≤ q'.val, ∀ η : Ω, δ ≤ η → ∀ dom : Finset Ω,
                ¬ (insert (eS t) R ⊆ dom ∧ dom.card = m ∧ Decides q'' η (dom, N)) := by
          intro q t; have heS_mem : eS t ∈ Sprev := heS ▸ Set.mem_range_self t
          have hnot := hR_max q.val (q.property.trans hr'r₁) (eS t) heS_mem.2
          dsimp only [CohUnb] at hnot; push Not at hnot
          obtain ⟨q₁, hq₁q, δ, hδ⟩ := hnot ((q.property.trans hr'r₁).trans hcohR.1)
          exact ⟨⟨q₁, hq₁q.trans q.property⟩, hq₁q, δ,
            fun q'' hq'' η hη dom ⟨hsub, hcard, hdec⟩ ↦ hδ q'' hq'' η hη dom hsub hcard hdec⟩
        choose nextQ hnextQ_le δKill hδKill using hkill_α
        let qSeq : ℕ → {q : P // q ≤ r'} := Nat.rec ⟨r', le_rfl⟩ fun t cur ↦ nextQ cur t
        obtain ⟨qStar, hqStar⟩ := IsOmegaClosed.exists_lowerBound_nat (fun t ↦ (qSeq t).val)
          (antitone_nat_of_succ_le fun t ↦ hnextQ_le (qSeq t) t)
        obtain ⟨δStar, hδStar⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
          ((Set.countable_range fun t ↦ δKill (qSeq t) t).insert γ₀)
        obtain ⟨r'', hr''q, η, hη, dom, hRdom, hcard, hdec⟩ :=
          hcohR.2 qStar ((hqStar 0).trans hr'r₁) δStar
        refine ⟨r'', hr''q.trans (hqStar 0), η, (hδStar γ₀ (Or.inl rfl)).le.trans hη,
          dom, hRdom, by rw [Finset.card_sdiff_of_subset hRdom, hcard], fun β hβ ↦ ?_, hdec⟩
        by_contra hlt; obtain ⟨t, rfl⟩ : β ∈ Set.range eS :=
          heS.symm ▸ ⟨lt_of_not_ge hlt, (Finset.mem_sdiff.mp hβ).2⟩
        exact hδKill (qSeq t) t r'' (hr''q.trans (hqStar (t + 1))) η
          ((hδStar _ (Or.inr ⟨t, rfl⟩)).le.trans hη) dom
          ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hβ).1, hRdom⟩, hcard, hdec⟩
    let K : ℕ := k * k; let pairIdx : Fin K ≃ Fin k × Fin k := finProdFinEquiv.symm
    let petal : ∀ (dom : Finset Ω), (dom \ R).card = k → Fin k → Ω :=
      fun dom hcard j ↦ (dom \ R).orderEmbOfFin hcard j
    let SeqType := Sigma fun len : ℕ ↦ Fin len → ℕ
    let Match : SeqType → P → Ω → Ω → Prop := fun s r η γ₀ ↦
      ∃ dom : Finset Ω, ∃ hcard : (dom \ R).card = k,
        R ⊆ dom ∧ (∀ β ∈ dom \ R, γ₀ ≤ β) ∧ γ₀ ≤ η ∧ Decides r η (dom, N) ∧
          ∀ (t : Fin s.1) (ht : t.val < K),
            N ≤ s.2 t ∧ toRegularOpen r ≤ a (petal dom hcard (pairIdx ⟨t.val, ht⟩).2) (s.2 t)
    let Unblocked : P → SeqType → Prop := fun q₀ s ↦
      ∀ q' ≤ q₀, ∀ γ₀ : Ω, ∃ q'' ≤ q', ∃ η : Ω, Match s q'' η γ₀
    obtain ⟨eSeq, heSeq⟩ := exists_surjective_nat SeqType
    have hstep_seq : ∀ (q : {q : P // q ≤ r₁}) (idx : ℕ),
        ∃ (q' : {q : P // q ≤ r₁}), q'.val ≤ q.val ∧ ∃ γ₀ : Ω, ¬ Unblocked q.val (eSeq idx) →
          ∀ q'' ≤ q'.val, ∀ η : Ω, ¬ Match (eSeq idx) q'' η γ₀ := fun q idx ↦ by
      by_cases hunb : Unblocked q.val (eSeq idx)
      · exact ⟨q, le_rfl, ω₀, fun hnot ↦ False.elim (hnot hunb)⟩
      · dsimp only [Unblocked] at hunb; push Not at hunb; obtain ⟨q', hq'q, γ₀, hγ₀⟩ := hunb
        exact ⟨⟨q', hq'q.trans q.property⟩, hq'q, γ₀, fun _ ↦ hγ₀⟩
    choose nextSeq hnextSeq_le γSeq hγSeq using hstep_seq
    let rSeq : ℕ → {q : P // q ≤ r₁} := Nat.rec ⟨r₁, le_rfl⟩ fun idx cur ↦ nextSeq cur idx
    obtain ⟨rStar, hrStar⟩ := IsOmegaClosed.exists_lowerBound_nat (fun idx ↦ (rSeq idx).val)
      (antitone_nat_of_succ_le fun idx ↦ hnextSeq_le (rSeq idx) idx)
    obtain ⟨δStar, hδStar⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      (Set.countable_range fun idx ↦ γSeq (rSeq idx) idx)
    have hStar_dichot : ∀ s : SeqType, ¬ Unblocked rStar s →
        ∀ q ≤ rStar, ∀ η : Ω, ¬ Match s q η δStar := fun s hnot q hq η hmatch ↦ by
      obtain ⟨idx, rfl⟩ := heSeq s
      have hnot_idx : ¬ Unblocked (rSeq idx).val (eSeq idx) :=
        fun hunb ↦ hnot fun q' hq' γ₀ ↦ hunb q' (hq'.trans (hrStar idx)) γ₀
      have hle_δ : γSeq (rSeq idx) idx ≤ δStar := (hδStar _ ⟨idx, rfl⟩).le
      obtain ⟨dom, hcard, hRdom, hβge, hηge, hdec, ht⟩ := hmatch
      exact hγSeq (rSeq idx) idx hnot_idx q (hq.trans (hrStar (idx + 1))) η
        ⟨dom, hcard, hRdom, fun β hβ ↦ hle_δ.trans (hβge β hβ), hle_δ.trans hηge, hdec, ht⟩
    have hunb_nil : Unblocked rStar ⟨0, Fin.elim0⟩ := fun q' hq' γ₀ ↦ by
      obtain ⟨q'', hq'', η, hη, dom, hRdom, hcard, hβge, hdec⟩ :=
        hpetal_unb q' (hq'.trans (hrStar 0)) γ₀
      exact ⟨q'', hq'', η, dom, hcard, hRdom, hβge, hη, hdec, fun t ↦ Fin.elim0 t⟩
    let snocSeq : SeqType → ℕ → SeqType := fun s n ↦ ⟨s.1 + 1, Fin.snoc s.2 n⟩
    let Mset : SeqType → Set ℕ := fun s ↦ {n : ℕ | N ≤ n ∧ Unblocked rStar (snocSeq s n)}
    have hrStar_le_u : ∀ s : SeqType, s.1 < K → Unblocked rStar s →
        toRegularOpen rStar ≤ u (Mset s) := fun s hs_lt hs_unb ↦ by
      by_contra hnot_le
      obtain ⟨q₁, hq₁_star, hq₁_c⟩ := exists_le_compl_of_not_toRegularOpen_le hnot_le
      have hcompl_le : (u (Mset s))ᶜ ≤ u (Mset s)ᶜ :=
        himp_eq_top_iff.mp (by rw [himp_eq, compl_compl, sup_comm]; exact hu_compl _)
      obtain ⟨γ₁, q₂, hq₂q₁, hq₂_tail⟩ :=
        exists_le_of_le_iSup ((hq₁_c.trans hcompl_le).trans (hu_tail (Mset s)ᶜ))
      obtain ⟨q₃, hq₃q₂, η, dom, hcard, hRdom, hβge, hηge, hdec, hprev⟩ :=
        hs_unb q₂ (hq₂q₁.trans hq₁_star) (max δStar γ₁)
      let βj : Ω := petal dom hcard (pairIdx ⟨s.1, hs_lt⟩).2
      have hγ₁_βj : γ₁ ≤ βj := (le_max_right δStar γ₁).trans
        (hβge βj (Finset.orderEmbOfFin_mem (dom \ R) hcard _))
      obtain ⟨N₀, q₄, hq₄q₃, hq₄⟩ := exists_le_of_le_iSup ((toRegularOpen.monotone hq₃q₂).trans
        (hq₂_tail.trans (iInf_le_of_le βj (iInf_le _ hγ₁_βj))))
      obtain ⟨n, hn_max, q₅, hq₅q₄, hq₅_a⟩ := exists_le_of_le_biSup (show toRegularOpen q₄ ≤
        ⨆ n ≥ max N N₀, a βj n by rw [ha_inf βj (max N N₀)]; exact le_top)
      have hn_N : N ≤ n := (le_max_left N N₀).trans hn_max
      have hn_notM : n ∉ Mset s := fun hnM ↦ by
        have hnot_compl : n ∉ (Mset s)ᶜ := fun hc ↦ hc hnM
        have hq₅_c : toRegularOpen q₅ ≤ (a βj n)ᶜ := by
          have h := (toRegularOpen.monotone hq₅q₄).trans
            (hq₄.trans (iInf_le_of_le n (iInf_le _ ((le_max_right N N₀).trans hn_max))))
          simpa [hnot_compl] using h
        exact toRegularOpen_ne_bot q₅
          (le_bot_iff.mp ((le_inf hq₅_a hq₅_c).trans_eq inf_compl_eq_bot))
      refine hStar_dichot (snocSeq s n) (fun hunb ↦ hn_notM ⟨hn_N, hunb⟩) q₅
        ((((hq₅q₄.trans hq₄q₃).trans hq₃q₂).trans hq₂q₁).trans hq₁_star) η
        ⟨dom, hcard, hRdom, fun β hβ ↦ (le_max_left δStar γ₁).trans (hβge β hβ),
          (le_max_left δStar γ₁).trans hηge, hDec_mono (hq₅q₄.trans hq₄q₃) hdec,
          Fin.lastCases (fun _ ↦ by simpa [snocSeq] using ⟨hn_N, hq₅_a⟩)
            (fun t₀ ht ↦ by simpa [snocSeq] using ⟨(hprev t₀ ht).1,
              (toRegularOpen.monotone (hq₅q₄.trans hq₄q₃)).trans (hprev t₀ ht).2⟩)⟩
    let R_tail : ℕ → P → Ω → Prop := fun idx p γ ↦
      ((eSeq idx).1 < K → Unblocked rStar (eSeq idx) →
        toRegularOpen p ≤ ⨅ α ≥ γ, ⨆ N₀ : ℕ, ⨅ n ≥ N₀,
          a α n ⇨ @ite (RegularOpenAlgebra P) (n ∈ Mset (eSeq idx))
            (Classical.propDecidable _) ⊤ ⊥) ∨ ¬ Compat p rStar
    have hR_persist : ∀ idx {p q : P} {γ : Ω}, q ≤ p → R_tail idx p γ → R_tail idx q γ :=
      fun _ {_ _ _} hqp hR ↦ hR.elim
        (fun hle ↦ Or.inl fun hlt hunb ↦ (toRegularOpen.monotone hqp).trans (hle hlt hunb))
        fun hnc ↦ Or.inr fun hc ↦ hnc (hc.of_le_left hqp)
    have hR_dense : ∀ idx (p : P), ∃ q ≤ p, ∃ γ : Ω, R_tail idx q γ := fun idx p ↦ by
      by_cases hcp : Compat p rStar
      · obtain ⟨p₁, hp₁p, hp₁s⟩ := compat_iff.mp hcp
        by_cases hcond : (eSeq idx).1 < K ∧ Unblocked rStar (eSeq idx)
        · obtain ⟨γ, q, hqp₁, hq_tail⟩ := exists_le_of_le_iSup
            (((toRegularOpen.monotone hp₁s).trans
              (hrStar_le_u (eSeq idx) hcond.1 hcond.2)).trans (hu_tail _))
          exact ⟨q, hqp₁.trans hp₁p, γ, Or.inl fun _ _ ↦ hq_tail⟩
        · exact ⟨p₁, hp₁p, ω₀, Or.inl fun hlt hunb ↦ False.elim (hcond ⟨hlt, hunb⟩)⟩
      · exact ⟨p, le_rfl, ω₀, Or.inr hcp⟩
    obtain ⟨rStar2, hrStar2, γTail, hγTail⟩ :=
      exists_ground_seq_of_isOmegaClosed R_tail hR_persist hR_dense rStar
    obtain ⟨Γ, hΓ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      (((Set.countable_range γTail).union R.finite_toSet.countable).insert δStar)
    obtain ⟨r_ξ, hr_ξ_s2, ξ, dom_ξ, hcard_ξ, hR_ξ, hβ_ξ_ge, -, hdec_ξ, -⟩ :=
      hunb_nil rStar2 hrStar2 Γ
    have hbuild : ∀ len : ℕ, len ≤ K → ∃ (q : P) (mSeq : Fin len → ℕ),
        q ≤ r_ξ ∧ Unblocked rStar ⟨len, mSeq⟩ ∧ ∀ (t : Fin len) (ht : t.val < K),
          N ≤ mSeq t ∧ toRegularOpen q ≤ a (petal dom_ξ hcard_ξ (pairIdx ⟨t.val, ht⟩).1) (mSeq t) :=
      fun len ↦ by
      induction len with
      | zero => exact fun _ ↦ ⟨r_ξ, Fin.elim0, le_rfl, hunb_nil, fun t ↦ Fin.elim0 t⟩
      | succ len ih =>
        intro hlen_le; have hlen : len < K := Nat.lt_of_succ_le hlen_le
        obtain ⟨q, mSeq, hq_ξ, hunb_s, hprev_ξ⟩ := ih hlen.le
        let s : SeqType := ⟨len, mSeq⟩; obtain ⟨idx, hidx⟩ := heSeq s
        let αi : Ω := petal dom_ξ hcard_ξ (pairIdx ⟨len, hlen⟩).1
        have hγ_αi : γTail idx ≤ αi := (hΓ _ (Or.inr (Or.inl ⟨idx, rfl⟩))).le.trans
          (hβ_ξ_ge αi (Finset.orderEmbOfFin_mem (dom_ξ \ R) hcard_ξ _))
        have hrStar2_s : toRegularOpen rStar2 ≤ ⨆ N₀ : ℕ, ⨅ n ≥ N₀,
            a αi n ⇨ @ite (RegularOpenAlgebra P) (n ∈ Mset s) (Classical.propDecidable _) ⊤ ⊥ := by
          rcases hγTail idx with hle | hnc
          · have h := (hle (hidx ▸ hlen) (hidx ▸ hunb_s)).trans (iInf_le_of_le αi (iInf_le _ hγ_αi))
            rwa [hidx] at h
          · exact False.elim (hnc (compat_of_le_right hrStar2))
        obtain ⟨N₀, q₁, hq₁q, hq₁⟩ := exists_le_of_le_iSup
          ((toRegularOpen.monotone (hq_ξ.trans hr_ξ_s2)).trans hrStar2_s)
        obtain ⟨n, hn_max, q₂, hq₂q₁, hq₂_a⟩ := exists_le_of_le_biSup (show toRegularOpen q₁ ≤
          ⨆ n ≥ max N N₀, a αi n by rw [ha_inf αi (max N N₀)]; exact le_top)
        have hn_N : N ≤ n := (le_max_left N N₀).trans hn_max
        have hn_M : n ∈ Mset s := by
          by_contra hn_notM
          have hq₂_c : toRegularOpen q₂ ≤ (a αi n)ᶜ := by
            have h := (toRegularOpen.monotone hq₂q₁).trans
              (hq₁.trans (iInf_le_of_le n (iInf_le _ ((le_max_right N N₀).trans hn_max))))
            simpa [hn_notM] using h
          exact toRegularOpen_ne_bot q₂
            (le_bot_iff.mp ((le_inf hq₂_a hq₂_c).trans_eq inf_compl_eq_bot))
        exact ⟨q₂, Fin.snoc mSeq n, (hq₂q₁.trans hq₁q).trans hq_ξ, hn_M.2,
          Fin.lastCases (fun _ ↦ by simpa using ⟨hn_N, hq₂_a⟩)
            (fun t₀ ht ↦ by simpa using ⟨(hprev_ξ t₀ ht).1,
              (toRegularOpen.monotone (hq₂q₁.trans hq₁q)).trans (hprev_ξ t₀ ht).2⟩)⟩
    obtain ⟨q_ξ, mFull, hq_ξ_le, hunb_full, hmFull_ξ⟩ := hbuild K le_rfl
    obtain ⟨Γ_η, hΓ_η⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      (dom_ξ.finite_toSet.countable.insert ξ)
    obtain ⟨r_η, hr_η_q, η, dom_η, hcard_η, hR_η, hβ_η_ge, hη_ge, hdec_η, hmFull_η⟩ :=
      hunb_full q_ξ ((hq_ξ_le.trans hr_ξ_s2).trans hrStar2) Γ_η
    obtain ⟨hr_η_p₀, heq_ξ⟩ := hDec_mono (hr_η_q.trans hq_ξ_le) hdec_ξ; obtain ⟨_, heq_η⟩ := hdec_η
    refine ⟨r_η, hr_η_p₀, eOrd ξ, eOrd η,
      eOrd.injective.ne ((hΓ_η ξ (Or.inl rfl)).trans_le hη_ge).ne, ?_⟩
    change Compat (F.res hr_η_p₀ (z ξ)) (F.res hr_η_p₀ (z η)); rw [heq_ξ, heq_η]
    refine compat_iff.mpr ⟨luzinConst a r_η (dom_ξ ∪ dom_η, N),
      luzinConst_le_luzinConst_iff.mpr ⟨Finset.subset_union_left, le_rfl, ?_⟩,
      luzinConst_le_luzinConst_iff.mpr ⟨Finset.subset_union_right, le_rfl, ?_⟩⟩
    · intro α hαξ β hβu hβnotξ hβα
      have hβη : β ∈ dom_η := (Finset.mem_union.mp hβu).resolve_left hβnotξ
      exact False.elim (lt_asymm hβα ((hΓ_η α (Or.inr hαξ)).trans_le
        (hβ_η_ge β (Finset.mem_sdiff.mpr ⟨hβη, fun hβR ↦ hβnotξ (hR_ξ hβR)⟩))))
    · intro α hαη β hβu hβnotη hβα
      have hβξ : β ∈ dom_ξ := (Finset.mem_union.mp hβu).resolve_right hβnotη
      have hβnotR : β ∉ R := fun hβR ↦ hβnotη (hR_η hβR)
      have hαnotR : α ∉ R := fun hαR ↦ lt_asymm hβα ((hΓ α (Or.inr (Or.inr hαR))).trans_le
        (hβ_ξ_ge β (Finset.mem_sdiff.mpr ⟨hβξ, hβnotR⟩)))
      obtain ⟨i, hi⟩ : β ∈ Set.range ((dom_ξ \ R).orderEmbOfFin hcard_ξ) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_sdiff.mpr ⟨hβξ, hβnotR⟩
      obtain ⟨j, hj⟩ : α ∈ Set.range ((dom_η \ R).orderEmbOfFin hcard_η) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_sdiff.mpr ⟨hαη, hαnotR⟩
      let t : Fin K := pairIdx.symm (i, j)
      have he_t : pairIdx ⟨t.val, t.isLt⟩ = (i, j) := by simp [t]
      have hm_ξ := hmFull_ξ t t.isLt; rw [he_t] at hm_ξ
      have hm_η := (hmFull_η t t.isLt).2; rw [he_t] at hm_η
      exact le_iSup₂_of_le (mFull t) hm_ξ.1
        (le_inf ((toRegularOpen.monotone hr_η_q).trans (hi ▸ hm_ξ.2)) (hj ▸ hm_η))

/-- **Boolean-Valued Two-Step Forced Luzin Subfamily Theorem**: over any `ω`-closed forcing preorder
`(P, ≤)`, let `a : (Ordinal.omega 1).ToType → ℕ → RegularOpenAlgebra P` name an `ω₁`-family of
infinite subsets of `ℕ` and let `u : Set ℕ → RegularOpenAlgebra P` satisfy complement completeness
and eventual `ω₁`-tail inclusion. Then there exist a fibered forcing family `F : FiberedForcing P Q`
and a Boolean-valued subfamily `I : (Ordinal.omega 1).ToType → RegularOpenAlgebra (TwoStep F)` such
that `TwoStep F` is proper, `I` is forced to be cofinal in `ω₁`, and `I` satisfies the forced Luzin
finite-exception property. -/
theorem exists_proper_twoStep_luzinSubfamily
    (P : Type u) [Preorder P] [IsOmegaClosed P]
    (a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    (u : Set ℕ → RegularOpenAlgebra P)
    (ha_inf : ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (m : ℕ), ⨆ n ≥ m, a α n = ⊤)
    (hu_compl : ∀ A : Set ℕ, u A ⊔ u Aᶜ = ⊤)
    (hu_tail : ∀ A : Set ℕ, u A ≤
      ⨆ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
        ⨅ α ≥ γ, ⨆ N : ℕ, ⨅ n ≥ N,
          a α n ⇨ @ite (RegularOpenAlgebra P) (n ∈ A) (Classical.propDecidable _) ⊤ ⊥) :
    ∃ (Q : P → Type u) (_ : ∀ p, Preorder (Q p)) (_ : ∀ p, OrderTop (Q p))
      (F : FiberedForcing P Q)
      (I : (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra (TwoStep F)),
      IsProper (TwoStep F) ∧
      (∀ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ α ≥ γ, I α = ⊤) ∧
      ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ),
        I α ≤ ⨆ F_fin : Finset {β : (Ordinal.omega 1 : Ordinal.{u}).ToType // β < α},
          ⨅ β : {β : (Ordinal.omega 1 : Ordinal.{u}).ToType // β < α},
            @ite (RegularOpenAlgebra (TwoStep F)) (β ∈ F_fin) (Classical.propDecidable _) ⊤
              (I β.val ⇨
                ⨆ m ≥ n, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom
                    (a β.val m ⊓ a α m)) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let F : FiberedForcing P (LuzinName a) := luzinFiberedForcing a
  let emb := TwoStep.isCompleteEmbedding_inl F
  let I : Ω → RegularOpenAlgebra (TwoStep F) := fun α ↦
    ⨆ (p : P) (c : LuzinCond.{u}) (_ : α ∈ c.1), toRegularOpen (⟨p, luzinConst a p c⟩ : TwoStep F)
  refine ⟨LuzinName a, instPreorderLuzinName a, instOrderTopLuzinName a, F, I,
    TwoStep.isProper_of_isOmegaClosed_of_hasForcedChainCondition
      (hasAntichainMixing_luzinFiberedForcing a)
      (hasForcedChainCondition_luzinFiberedForcing ha_inf hu_compl hu_tail),
    fun γ ↦ eq_top_of_forall_exists_toRegularOpen_le fun t ↦ ?_,
    fun α n ↦ iSup_le fun p ↦ iSup_le fun c ↦ iSup_le fun hαc ↦ ?_⟩
  · obtain ⟨r, hr, c, hc⟩ := exists_luzinConst_eq_res t.snd
    obtain ⟨δ, hδ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      (c.1.finite_toSet.countable.insert γ)
    let c' : LuzinCond.{u} := (insert δ c.1, c.2)
    have hc'c : (⟨r, luzinConst a r c'⟩ : TwoStep F) ≤ ⟨r, luzinConst a r c⟩ :=
      ⟨le_rfl, (luzinRes_const a le_rfl c).symm ▸ luzinConst_le_luzinConst_iff.mpr
        ⟨Finset.subset_insert δ c.1, le_rfl, fun α₀ hα₀ β hβ hβnot hβα₀ ↦ False.elim
          (lt_asymm (((Finset.mem_insert.mp hβ).resolve_right hβnot) ▸ hβα₀)
            (hδ α₀ (Or.inr hα₀)))⟩⟩
    exact ⟨⟨r, luzinConst a r c'⟩, hc'c.trans ⟨hr, hc.symm.le⟩,
      le_iSup₂_of_le δ (hδ γ (Or.inl rfl)).le
        (le_iSup_of_le r (le_iSup_of_le c' (le_iSup_of_le (Finset.mem_insert_self δ c.1) le_rfl)))⟩
  · refine toRegularOpen_le_of_forall_le_exists fun t₁ ht₁ ↦ ?_
    obtain ⟨r, hr, c₁, hc₁⟩ := exists_luzinConst_eq_res t₁.snd
    have hs₁_t₁ : (⟨r, luzinConst a r c₁⟩ : TwoStep F) ≤ t₁ := ⟨hr, hc₁.symm.le⟩
    obtain ⟨hrp, hs₁_snd⟩ := hs₁_t₁.trans ht₁
    have hαc₁ : α ∈ c₁.1 := (luzinConst_le_luzinConst_iff.mp
      (hs₁_snd.trans_eq (luzinRes_const a hrp c))).1 hαc
    let d : LuzinCond.{u} := (c₁.1, max c₁.2 n); let t₂ : TwoStep F := ⟨r, luzinConst a r d⟩
    have ht₂_s₁ : t₂ ≤ ⟨r, luzinConst a r c₁⟩ :=
      ⟨le_rfl, (luzinRes_const a le_rfl c₁).symm ▸ luzinConst_le_luzinConst_iff.mpr
        ⟨Finset.Subset.refl _, le_max_left c₁.2 n, fun _ _ _ h hnot ↦ False.elim (hnot h)⟩⟩
    let F_fin : Finset {β : Ω // β < α} := c₁.1.subtype (· < α)
    refine ⟨t₂, ht₂_s₁.trans hs₁_t₁, le_iSup_of_le F_fin (le_iInf fun β ↦ ?_)⟩
    by_cases hβF : β ∈ F_fin
    · simp [hβF]
    · simp only [hβF, ↓reduceIte]
      have hβnot : β.val ∉ d.1 := fun hmem ↦ hβF (Finset.mem_subtype.mpr hmem)
      let W : RegularOpenAlgebra (TwoStep F) := ⨆ m ≥ n, emb.regularOpenHom (a β.val m ⊓ a α m)
      change toRegularOpen t₂ ≤ I β.val ⇨ W; rw [himp_eq]
      refine toRegularOpen_le_of_forall_le_exists fun u₁ hu₁ ↦ ?_
      by_cases hu₁_c : toRegularOpen u₁ ≤ (I β.val)ᶜ
      · exact ⟨u₁, le_rfl, hu₁_c.trans le_sup_right⟩
      · obtain ⟨u₂, hu₂u₁, hu₂I⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot
          (fun hbot ↦ hu₁_c (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot)))
        obtain ⟨p', u₃, hu₃u₂, hu₃⟩ := exists_le_of_le_iSup hu₂I
        obtain ⟨c', u₄, hu₄u₃, hu₄⟩ := exists_le_of_le_iSup hu₃
        obtain ⟨hβc', u₅, hu₅u₄, hu₅_ro⟩ := exists_le_of_le_iSup hu₄
        obtain ⟨u₆, hu₆u₅, hu₆p'⟩ := compat_iff.mp ((toRegularOpen_le_iff.mp hu₅_ro) u₅ le_rfl)
        obtain ⟨r₇, hr₇, c₇, hc₇⟩ := exists_luzinConst_eq_res u₆.snd
        let s₇ : TwoStep F := ⟨r₇, luzinConst a r₇ c₇⟩
        have hs₇_u₆ : s₇ ≤ u₆ := ⟨hr₇, hc₇.symm.le⟩
        have hs₇_u₁ : s₇ ≤ u₁ :=
          ((((hs₇_u₆.trans hu₆u₅).trans hu₅u₄).trans hu₄u₃).trans hu₃u₂).trans hu₂u₁
        obtain ⟨hr₇_r, hs₇_t₂_snd⟩ := hs₇_u₁.trans hu₁
        obtain ⟨hr₇_p', hs₇_p'_snd⟩ := hs₇_u₆.trans hu₆p'
        have hc₇_d : CondForcesLe a r₇ c₇ d :=
          luzinConst_le_luzinConst_iff.mp (hs₇_t₂_snd.trans_eq (luzinRes_const a hr₇_r d))
        have hc₇_c' : CondForcesLe a r₇ c₇ c' :=
          luzinConst_le_luzinConst_iff.mp (hs₇_p'_snd.trans_eq (luzinRes_const a hr₇_p' c'))
        obtain ⟨m, hm_d, r₈, hr₈r₇, hr₈_a⟩ :=
          exists_le_of_le_biSup (hc₇_d.2.2 α hαc₁ β.val (hc₇_c'.1 hβc') hβnot β.property)
        let s₈ : TwoStep F := ⟨r₈, luzinConst a r₈ c₇⟩
        have hs₈_inl : s₈ ≤ TwoStep.inl F r₈ := ⟨le_rfl, (F.res_top le_rfl).symm ▸ le_top⟩
        have hs₈_W : toRegularOpen s₈ ≤ W :=
          ((toRegularOpen.monotone hs₈_inl).trans (emb.toRegularOpen_le_regularOpenHom r₈)).trans
            (le_iSup₂_of_le m ((le_max_right c₁.2 n).trans hm_d)
              (OrderHomClass.mono emb.regularOpenHom hr₈_a))
        exact ⟨s₈, (show s₈ ≤ s₇ from ⟨hr₈r₇, (luzinRes_const a hr₈r₇ c₇).ge⟩).trans hs₇_u₁,
          hs₈_W.trans le_sup_left⟩

end TwoStepLuzinSubfamily

end Forcing

end PaperLib
