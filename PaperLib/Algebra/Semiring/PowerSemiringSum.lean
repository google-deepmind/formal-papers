/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Semiring.PowerSemiring
public import PaperLib.Algebra.Semiring.TwoElementIdempotent

/-!
# Power Semiring Functoriality, Finite Subset Sum Homomorphism, and Separation Witnesses

This module develops covariant direct-image functoriality for `PowerSemiring` and
`NonemptyPowerSemiring` along semigroup homomorphisms (`PowerSemiring.mapHom`,
`NonemptyPowerSemiring.mapHom`), finite subset sums in constant-free additively idempotent
semirings (`AddIdempSemiring.setFinSum`), the surjective evaluation homomorphism
`NonemptyPowerSemiring.sumHom A : NonemptyPowerSemiring A →[addIdempSemiring] A` on any finite
constant-free additively idempotent semiring `A` together with its induced variety inclusions, and
concrete separation and non-vacuity models on `Unit`, `Bool`, `AddIdempSemiring.D2`, and
`AddIdempSemiring.M2`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PowerSemiring.mapHom`, `NonemptyPowerSemiring.mapHom`: covariant `addIdempSemiring`-homomorphisms
  `𝒫(S) → 𝒫(T)` and `𝒫⁺(S) → 𝒫⁺(T)` induced by a semigroup homomorphism `S →ₙ* T`.
- `AddIdempSemiring.setFinSum`: finite nonempty subset sum in any constant-free additively
  idempotent semiring.
- `NonemptyPowerSemiring.sumHom`: canonical surjective evaluation homomorphism
  `NonemptyPowerSemiring A →[addIdempSemiring] A` for finite ai-semirings `A`.
- `PowerSemiring.unitEquivD2`, `NonemptyPowerSemiring.instUniqueOfUnique`,
  `NonemptyPowerSemiring.BoolConj`, `NonemptyPowerSemiring.BoolConj.equivBool`: concrete
  isomorphism `𝒫(Unit) ≃ D2`, uniqueness of `𝒫⁺(S)` on `Unique S`, and the two-element semigroup
  `BoolConj` under Boolean conjunction.

## Main results

- `PowerSemiring.mapHom_id`, `PowerSemiring.mapHom_comp`, `PowerSemiring.mapHom_injective`,
  `PowerSemiring.mapHom_surjective`, `PowerSemiring.variety_subset_of_injective`,
  `PowerSemiring.variety_subset_of_surjective`: functoriality and variety inclusions for
  `PowerSemiring`.
- `NonemptyPowerSemiring.toPowerSemiringEmb_comp_mapHom`, `NonemptyPowerSemiring.mapHom_id`,
  `NonemptyPowerSemiring.mapHom_comp`, `NonemptyPowerSemiring.mapHom_injective`,
  `NonemptyPowerSemiring.mapHom_surjective`, `NonemptyPowerSemiring.variety_subset_of_injective`,
  `NonemptyPowerSemiring.variety_subset_of_surjective`: functoriality, naturality with
  `toPowerSemiringEmb`, and variety inclusions for `NonemptyPowerSemiring`.
- `AddIdempSemiring.setFinSum_singleton`, `AddIdempSemiring.natLE_setFinSum`,
  `AddIdempSemiring.setFinSum_natLE_iff`, `AddIdempSemiring.setFinSum_mono`,
  `AddIdempSemiring.setFinSum_union`, `AddIdempSemiring.setFinSum_mul`: join characterization,
  monotonicity, union, and pointwise-product laws for finite subset sums.
- `NonemptyPowerSemiring.sumHom_singleton`, `NonemptyPowerSemiring.sumHom_mono`,
  `NonemptyPowerSemiring.sumHom_surjective`, `NonemptyPowerSemiring.finEqTheory_subset_of_finite`,
  `AddIdempSemiring.bundled_mem_variety_nonemptyPowerSemiring`,
  `AddIdempSemiring.variety_subset_variety_nonemptyPowerSemiring`,
  `AddIdempSemiring.bundled_mem_variety_powerSemiring`,
  `AddIdempSemiring.variety_subset_variety_powerSemiring`: surjectivity of `sumHom` and generated
  variety inclusions `V(A) ⊆ V(𝒫⁺(A)) ⊆ V(𝒫(A))`.
- `PowerSemiring.card_unit`, `PowerSemiring.variety_nonemptyPowerSemiring_unit_ssubset`,
  `NonemptyPowerSemiring.card_boolConj`, `NonemptyPowerSemiring.nontrivial_boolConj`,
  `PowerSemiring.card_boolConj`, `NonemptyPowerSemiring.sumHom_M2_surjective`,
  `NonemptyPowerSemiring.sumHom_M2_univ`, `NonemptyPowerSemiring.not_injective_sumHom_M2`: strict
  variety separation `V(𝒫⁺(Unit)) ⊂ V(𝒫(Unit))`, cardinality counts on `BoolConj`, and
  non-injectivity of `sumHom M2`.

## References

* J. S. Golan, *Semirings and their Applications* (1999), Kluwer Academic Publishers, Ch. 1–2,
  doi:10.1007/978-94-015-9333-5, ISBN 978-0-7923-5786-5.
* M. Kuřil and L. Polák, *On varieties of semilattice-ordered semigroups*, Semigroup Forum
  **71** (2005), no. 1, 27–48, doi:10.1007/s00233-004-0176-3.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  Ch. 2–3, ISBN 1-85233-587-4, Zbl 1003.00001.
* Lili Wang, Qingrui Yin, Aifa Wang, *The strong nonfinite basis property of $S_7$*,
  arXiv:2610.13980 (2026) (source licensed under CC BY 4.0).

## Tags

power semiring, nonempty power semiring, additively idempotent semiring, equational variety,
finite subset sum
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

/-! ### Covariant Functoriality Along Semigroup Homomorphisms -/

namespace PowerSemiring

section Functoriality

open scoped Pointwise

variable {S : Type u} {T : Type v} {U : Type w} [Semigroup S] [Semigroup T] [Semigroup U]

/-- Direct-image `addIdempSemiring`-homomorphism `𝒫(S) → 𝒫(T)` induced by a semigroup homomorphism
`f : S →ₙ* T`. -/
@[expose]
def mapHom (f : S →ₙ* T) : PowerSemiring S →[addIdempSemiring] PowerSemiring T :=
  AddIdempSemiring.mkHom (fun X ↦ ⟨f '' (X : Set S)⟩)
    (fun X Y ↦ SetLike.coe_injective (Set.image_union f (X : Set S) (Y : Set S)))
    (fun _ _ ↦ SetLike.coe_injective (Set.image_image2_distrib (map_mul f)))

/-- Definitional unfolding of `PowerSemiring.mapHom`. -/
theorem mapHom_def (f : S →ₙ* T) (X : PowerSemiring S) : mapHom f X = ⟨f '' (X : Set S)⟩ := rfl

/-- The underlying set of `PowerSemiring.mapHom f X` is `f '' (X : Set S)`. -/
@[simp, grind =]
theorem coe_mapHom (f : S →ₙ* T) (X : PowerSemiring S) :
    ((mapHom f X : PowerSemiring T) : Set T) = f '' (X : Set S) := rfl

/-- Membership characterization for `PowerSemiring.mapHom f X`. -/
@[simp, grind =]
theorem mem_mapHom {f : S →ₙ* T} {X : PowerSemiring S} {y : T} :
    y ∈ mapHom f X ↔ ∃ x ∈ X, f x = y := Set.mem_image f (X : Set S) y

/-- `PowerSemiring.mapHom f` maps `empty` to `empty`. -/
@[simp, grind =]
theorem mapHom_empty (f : S →ₙ* T) : mapHom f empty = empty :=
  SetLike.coe_injective (Set.image_empty f)

/-- `PowerSemiring.mapHom f` maps `singleton a` to `singleton (f a)`. -/
@[simp, grind =]
theorem mapHom_singleton (f : S →ₙ* T) (a : S) :
    mapHom f (singleton a) = singleton (f a) := SetLike.coe_injective Set.image_singleton

/-- Identity functoriality of `PowerSemiring.mapHom`. -/
@[simp]
theorem mapHom_id : mapHom (MulHom.id S) = Hom.id addIdempSemiring (PowerSemiring S) := by
  ext X x
  simp

/-- Composition functoriality of `PowerSemiring.mapHom`. -/
theorem mapHom_comp (g : T →ₙ* U) (f : S →ₙ* T) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext X : 1
  apply SetLike.coe_injective
  simp only [coe_mapHom, Hom.comp_apply, MulHom.coe_comp, Set.image_comp]

/-- `PowerSemiring.mapHom f` is injective whenever `f` is injective. -/
theorem mapHom_injective {f : S →ₙ* T} (hf : Function.Injective f) :
    Function.Injective (mapHom f) :=
  fun _ _ h ↦ SetLike.coe_injective (hf.image_injective (congrArg SetLike.coe h))

/-- `PowerSemiring.mapHom f` is surjective whenever `f` is surjective. -/
theorem mapHom_surjective {f : S →ₙ* T} (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) :=
  fun Z ↦ ⟨⟨f ⁻¹' (Z : Set T)⟩, SetLike.coe_injective (hf.image_preimage (Z : Set T))⟩

/-- Variety inclusion `V(𝒫(S)) ⊆ V(𝒫(T))` along an injective semigroup homomorphism `S →ₙ* T` in
the same universe. -/
theorem variety_subset_of_injective {S' T' : Type u} [Semigroup S'] [Semigroup T']
    {f : S' →ₙ* T'} (hf : Function.Injective f) :
    AddIdempSemiring.variety (PowerSemiring S') ⊆ AddIdempSemiring.variety (PowerSemiring T') :=
  fun _ hA ↦ AddIdempSemiring.mem_variety_iff.mpr fun e he ↦
    AddIdempSemiring.mem_variety_iff.mp hA e
      (SatisfiesEquation.of_injective (mapHom f) (mapHom_injective hf) he)

/-- Variety inclusion `V(𝒫(T)) ⊆ V(𝒫(S))` along a surjective semigroup homomorphism `S →ₙ* T` in
the same universe. -/
theorem variety_subset_of_surjective {S' T' : Type u} [Semigroup S'] [Semigroup T']
    {f : S' →ₙ* T'} (hf : Function.Surjective f) :
    AddIdempSemiring.variety (PowerSemiring T') ⊆ AddIdempSemiring.variety (PowerSemiring S') :=
  fun _ hA ↦ AddIdempSemiring.mem_variety_iff.mpr fun e he ↦
    AddIdempSemiring.mem_variety_iff.mp hA e
      (SatisfiesEquation.of_surjective (mapHom f) (mapHom_surjective hf) he)

end Functoriality

end PowerSemiring

namespace NonemptyPowerSemiring

section Functoriality

variable {S : Type u} {T : Type v} {U : Type w} [Semigroup S] [Semigroup T] [Semigroup U]

/-- Direct-image `addIdempSemiring`-homomorphism `𝒫⁺(S) → 𝒫⁺(T)` induced by a semigroup
homomorphism `f : S →ₙ* T`. -/
@[expose]
def mapHom (f : S →ₙ* T) : NonemptyPowerSemiring S →[addIdempSemiring] NonemptyPowerSemiring T :=
  AddIdempSemiring.mkHom (fun X ↦ ⟨PowerSemiring.mapHom f X.val, X.coe_nonempty.image f⟩)
    (fun X Y ↦ Subtype.ext ((PowerSemiring.mapHom f).map_fun addIdempAddFunc ![X.val, Y.val]))
    (fun X Y ↦ Subtype.ext ((PowerSemiring.mapHom f).map_fun addIdempMulFunc ![X.val, Y.val]))

/-- Definitional unfolding of `NonemptyPowerSemiring.mapHom`. -/
theorem mapHom_def (f : S →ₙ* T) (X : NonemptyPowerSemiring S) :
    mapHom f X = ⟨PowerSemiring.mapHom f X.val, X.coe_nonempty.image f⟩ := rfl

/-- Underlying `PowerSemiring` value of `NonemptyPowerSemiring.mapHom f X`. -/
@[simp, grind =]
theorem val_mapHom (f : S →ₙ* T) (X : NonemptyPowerSemiring S) :
    (mapHom f X).val = PowerSemiring.mapHom f X.val := rfl

/-- The underlying set of `NonemptyPowerSemiring.mapHom f X` is `f '' (X : Set S)`. -/
@[simp, grind =]
theorem coe_mapHom (f : S →ₙ* T) (X : NonemptyPowerSemiring S) :
    ((mapHom f X : NonemptyPowerSemiring T) : Set T) = f '' (X : Set S) := rfl

/-- Membership characterization for `NonemptyPowerSemiring.mapHom f X`. -/
@[simp, grind =]
theorem mem_mapHom {f : S →ₙ* T} {X : NonemptyPowerSemiring S} {y : T} :
    y ∈ mapHom f X ↔ ∃ x ∈ X, f x = y := Set.mem_image f (X : Set S) y

/-- `NonemptyPowerSemiring.mapHom f` maps `singleton a` to `singleton (f a)`. -/
@[simp, grind =]
theorem mapHom_singleton (f : S →ₙ* T) (a : S) :
    mapHom f (singleton a) = singleton (f a) := Subtype.ext (PowerSemiring.mapHom_singleton f a)

/-- Naturality of `toPowerSemiringEmb` with respect to `mapHom`. -/
theorem toPowerSemiringEmb_comp_mapHom (f : S →ₙ* T) :
    (toPowerSemiringEmb T).toHom.comp (mapHom f) =
      (PowerSemiring.mapHom f).comp (toPowerSemiringEmb S).toHom := rfl

/-- Identity functoriality of `NonemptyPowerSemiring.mapHom`. -/
@[simp]
theorem mapHom_id :
    mapHom (MulHom.id S) = Hom.id addIdempSemiring (NonemptyPowerSemiring S) := by
  ext X x
  simp

/-- Composition functoriality of `NonemptyPowerSemiring.mapHom`. -/
theorem mapHom_comp (g : T →ₙ* U) (f : S →ₙ* T) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext X : 1
  apply SetLike.coe_injective
  simp only [coe_mapHom, Hom.comp_apply, MulHom.coe_comp, Set.image_comp]

/-- `NonemptyPowerSemiring.mapHom f` is injective whenever `f` is injective. -/
theorem mapHom_injective {f : S →ₙ* T} (hf : Function.Injective f) :
    Function.Injective (mapHom f) :=
  fun _ _ h ↦ Subtype.ext (PowerSemiring.mapHom_injective hf (congrArg Subtype.val h))

/-- `NonemptyPowerSemiring.mapHom f` is surjective whenever `f` is surjective. -/
theorem mapHom_surjective {f : S →ₙ* T} (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) := fun Z ↦ by
  obtain ⟨y, hy⟩ := Z.coe_nonempty
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨⟨f ⁻¹' (Z : Set T)⟩, ⟨x, hy⟩⟩, SetLike.coe_injective (hf.image_preimage (Z : Set T))⟩

/-- Variety inclusion `V(𝒫⁺(S)) ⊆ V(𝒫⁺(T))` along an injective semigroup homomorphism `S →ₙ* T` in
the same universe. -/
theorem variety_subset_of_injective {S' T' : Type u} [Semigroup S'] [Semigroup T']
    {f : S' →ₙ* T'} (hf : Function.Injective f) :
    AddIdempSemiring.variety (NonemptyPowerSemiring S') ⊆
      AddIdempSemiring.variety (NonemptyPowerSemiring T') :=
  fun _ hA ↦ AddIdempSemiring.mem_variety_iff.mpr fun e he ↦
    AddIdempSemiring.mem_variety_iff.mp hA e
      (SatisfiesEquation.of_injective (mapHom f) (mapHom_injective hf) he)

/-- Variety inclusion `V(𝒫⁺(T)) ⊆ V(𝒫⁺(S))` along a surjective semigroup homomorphism `S →ₙ* T` in
the same universe. -/
theorem variety_subset_of_surjective {S' T' : Type u} [Semigroup S'] [Semigroup T']
    {f : S' →ₙ* T'} (hf : Function.Surjective f) :
    AddIdempSemiring.variety (NonemptyPowerSemiring T') ⊆
      AddIdempSemiring.variety (NonemptyPowerSemiring S') :=
  fun _ hA ↦ AddIdempSemiring.mem_variety_iff.mpr fun e he ↦
    AddIdempSemiring.mem_variety_iff.mp hA e
      (SatisfiesEquation.of_surjective (mapHom f) (mapHom_surjective hf) he)

end Functoriality

end NonemptyPowerSemiring

/-! ### Finite Subset Sums in AI-Semirings and the Surjective Evaluation Homomorphism -/

namespace AddIdempSemiring

section SetFinSum

open scoped Pointwise

variable {A : Type u} [AddIdempSemiring A]

/-- Sum of a finite nonempty subset `U : Set A` in an additively idempotent semiring `A`, computed
via `AddIdempSemiring.finsetSum` on `hfin.toFinset`. -/
@[expose]
noncomputable def setFinSum (U : Set A) (hfin : U.Finite) (hne : U.Nonempty) : A :=
  finsetSum hfin.toFinset (hfin.toFinset_nonempty.mpr hne) id

/-- Definitional unfolding of `AddIdempSemiring.setFinSum`. -/
theorem setFinSum_def (U : Set A) (hfin : U.Finite) (hne : U.Nonempty) :
    setFinSum U hfin hne = finsetSum hfin.toFinset (hfin.toFinset_nonempty.mpr hne) id := rfl

/-- `setFinSum` is independent of the finiteness and nonemptiness witnesses and respects subset
equality. -/
theorem setFinSum_congr {U V : Set A} (hUfin : U.Finite) (hUne : U.Nonempty)
    (hVfin : V.Finite) (hVne : V.Nonempty) (hUV : U = V) :
    setFinSum U hUfin hUne = setFinSum V hVfin hVne :=
  finsetSum_congr _ _ (by ext x; simp [hUV]) fun _ _ ↦ rfl

/-- Every element `u ∈ U` lies below `setFinSum U hfin hne` in the natural order `natLE`. -/
theorem natLE_setFinSum {U : Set A} (hfin : U.Finite) (hne : U.Nonempty) {u : A} (hu : u ∈ U) :
    natLE u (setFinSum U hfin hne) :=
  natLE_finsetSum (hfin.toFinset_nonempty.mpr hne) id (hfin.mem_toFinset.mpr hu)

/-- `setFinSum U hfin hne` lies below `b` in `natLE` iff every `u ∈ U` lies below `b`. -/
@[grind =]
theorem setFinSum_natLE_iff {U : Set A} (hfin : U.Finite) (hne : U.Nonempty)
    {b : A} : natLE (setFinSum U hfin hne) b ↔ ∀ u ∈ U, natLE u b := by
  rw [setFinSum_def, finsetSum_natLE_iff]
  exact ⟨fun h u hu ↦ h u (hfin.mem_toFinset.mpr hu), fun h u hu ↦ h u (hfin.mem_toFinset.mp hu)⟩

/-- `setFinSum` of a singleton `{a}` equals `a`. -/
@[simp, grind =]
theorem setFinSum_singleton (a : A) (hfin : ({a} : Set A).Finite)
    (hne : ({a} : Set A).Nonempty) : setFinSum ({a} : Set A) hfin hne = a :=
  natLE_antisymm
    ((setFinSum_natLE_iff hfin hne).mpr fun _ hu ↦ Set.mem_singleton_iff.mp hu ▸ natLE_refl a)
    (natLE_setFinSum hfin hne (Set.mem_singleton a))

/-- `setFinSum` is monotone with respect to subset inclusion and `natLE`. -/
theorem setFinSum_mono {U V : Set A} (hUfin : U.Finite) (hUne : U.Nonempty)
    (hVfin : V.Finite) (hVne : V.Nonempty) (hsub : U ⊆ V) :
    natLE (setFinSum U hUfin hUne) (setFinSum V hVfin hVne) :=
  (setFinSum_natLE_iff hUfin hUne).mpr fun _ hu ↦ natLE_setFinSum hVfin hVne (hsub hu)

/-- `setFinSum` converts set union of finite nonempty subsets into addition in `A`. -/
theorem setFinSum_union {U V : Set A} (hUfin : U.Finite) (hUne : U.Nonempty)
    (hVfin : V.Finite) (hVne : V.Nonempty) :
    setFinSum (U ∪ V) (hUfin.union hVfin) (hUne.mono Set.subset_union_left) =
      setFinSum U hUfin hUne + setFinSum V hVfin hVne :=
  natLE_antisymm
    ((setFinSum_natLE_iff _ _).mpr fun _ hx ↦ hx.elim
      (fun hxU ↦ natLE_trans (natLE_setFinSum hUfin hUne hxU) (natLE_add_left _ _))
      (fun hxV ↦ natLE_trans (natLE_setFinSum hVfin hVne hxV) (natLE_add_right _ _)))
    (add_natLE_iff.mpr ⟨setFinSum_mono hUfin hUne _ _ Set.subset_union_left,
      setFinSum_mono hVfin hVne _ _ Set.subset_union_right⟩)

/-- `setFinSum` converts pointwise multiplication of finite nonempty subsets into multiplication in
`A`. -/
theorem setFinSum_mul {U V : Set A} (hUfin : U.Finite) (hUne : U.Nonempty)
    (hVfin : V.Finite) (hVne : V.Nonempty) :
    setFinSum (U * V) (hUfin.mul hVfin) (hUne.mul hVne) =
      setFinSum U hUfin hUne * setFinSum V hVfin hVne := by
  refine natLE_antisymm ((setFinSum_natLE_iff _ _).mpr ?_) ?_
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact mul_natLE_mul (natLE_setFinSum hUfin hUne hu) (natLE_setFinSum hVfin hVne hv)
  · rw [setFinSum_def U, setFinSum_def V, finsetSum_mul, finsetSum_natLE_iff]
    intro u hu
    rw [mul_finsetSum, finsetSum_natLE_iff]
    intro v hv
    exact natLE_setFinSum (hUfin.mul hVfin) (hUne.mul hVne)
      (Set.mul_mem_mul (hUfin.mem_toFinset.mp hu) (hVfin.mem_toFinset.mp hv))

end SetFinSum

end AddIdempSemiring

namespace NonemptyPowerSemiring

section SumHom

variable {A : Type u} [AddIdempSemiring A] [Finite A]

variable (A) in
/-- Canonical surjective `addIdempSemiring`-homomorphism `𝒫⁺(A) → A` on any finite ai-semiring `A`,
sending each nonempty subset `U` to the finite sum of its elements in `A`. -/
@[expose]
noncomputable def sumHom : NonemptyPowerSemiring A →[addIdempSemiring] A :=
  AddIdempSemiring.mkHom
    (fun U ↦ AddIdempSemiring.finsetSum (Set.toFinite (U : Set A)).toFinset
      ((Set.toFinite (U : Set A)).toFinset_nonempty.mpr U.coe_nonempty) id)
    (fun U V ↦ AddIdempSemiring.setFinSum_union (Set.toFinite (U : Set A)) U.coe_nonempty
      (Set.toFinite (V : Set A)) V.coe_nonempty)
    (fun U V ↦ AddIdempSemiring.setFinSum_mul (Set.toFinite (U : Set A)) U.coe_nonempty
      (Set.toFinite (V : Set A)) V.coe_nonempty)

/-- Definitional unfolding of `NonemptyPowerSemiring.sumHom`. -/
theorem sumHom_def (U : NonemptyPowerSemiring A) :
    sumHom A U = AddIdempSemiring.finsetSum (Set.toFinite (U : Set A)).toFinset
      ((Set.toFinite (U : Set A)).toFinset_nonempty.mpr U.coe_nonempty) id := rfl

/-- `sumHom A U` coincides with `AddIdempSemiring.setFinSum` on the underlying finite nonempty
subset `(U : Set A)`. -/
theorem sumHom_eq_setFinSum (U : NonemptyPowerSemiring A) :
    sumHom A U = AddIdempSemiring.setFinSum (U : Set A) (Set.toFinite (U : Set A)) U.coe_nonempty :=
  rfl

/-- `sumHom A` preserves addition. -/
@[simp, grind =]
theorem sumHom_add (U V : NonemptyPowerSemiring A) :
    sumHom A (U + V) = sumHom A U + sumHom A V := (sumHom A).map_fun addIdempAddFunc ![U, V]

/-- `sumHom A` preserves multiplication. -/
@[simp, grind =]
theorem sumHom_mul (U V : NonemptyPowerSemiring A) :
    sumHom A (U * V) = sumHom A U * sumHom A V := (sumHom A).map_fun addIdempMulFunc ![U, V]

/-- `sumHom A` maps `singleton a` to `a`. -/
@[simp, grind =]
theorem sumHom_singleton (a : A) : sumHom A (singleton a) = a :=
  AddIdempSemiring.setFinSum_singleton a (Set.toFinite _) (singleton a).coe_nonempty

/-- Every member `u ∈ U` lies below `sumHom A U` in `AddIdempSemiring.natLE`. -/
theorem natLE_sumHom {U : NonemptyPowerSemiring A} {u : A} (hu : u ∈ U) :
    AddIdempSemiring.natLE u (sumHom A U) :=
  AddIdempSemiring.natLE_setFinSum (Set.toFinite _) U.coe_nonempty hu

/-- `sumHom A U` lies below `b` in `natLE` iff every member of `U` lies below `b`. -/
@[grind =]
theorem sumHom_natLE_iff {U : NonemptyPowerSemiring A} {b : A} :
    AddIdempSemiring.natLE (sumHom A U) b ↔ ∀ u ∈ U, AddIdempSemiring.natLE u b :=
  AddIdempSemiring.setFinSum_natLE_iff (Set.toFinite _) U.coe_nonempty

/-- `sumHom A` is monotone from subset inclusion `≤` on `NonemptyPowerSemiring A` to
`AddIdempSemiring.natLE` on `A`. -/
theorem sumHom_mono {U V : NonemptyPowerSemiring A} (hUV : U ≤ V) :
    AddIdempSemiring.natLE (sumHom A U) (sumHom A V) :=
  AddIdempSemiring.setFinSum_mono (Set.toFinite _) U.coe_nonempty
    (Set.toFinite _) V.coe_nonempty hUV

variable (A) in
/-- **Surjectivity of `sumHom`**: for any finite ai-semiring `A`, `sumHom A : 𝒫⁺(A) → A` is
surjective. -/
theorem sumHom_surjective : Function.Surjective (sumHom A) :=
  fun a ↦ ⟨singleton a, sumHom_singleton a⟩

variable (A) in
/-- Every finitary identity of `NonemptyPowerSemiring A` holds in the finite ai-semiring `A`. -/
theorem finEqTheory_subset_of_finite :
    finEqTheory addIdempSemiring (NonemptyPowerSemiring A) ⊆ finEqTheory addIdempSemiring A :=
  finEqTheory_subset_of_surjective (sumHom A) (sumHom_surjective A)

end SumHom

end NonemptyPowerSemiring

namespace AddIdempSemiring

section VarietyInclusions

variable (A : Type u) [AddIdempSemiring A] [Finite A]

/-- Every finite ai-semiring `A` belongs to the variety generated by `NonemptyPowerSemiring A`. -/
theorem bundled_mem_variety_nonemptyPowerSemiring :
    bundled A ∈ variety (NonemptyPowerSemiring A) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (isEquationalVariety_variety (NonemptyPowerSemiring A))
  exact hcl.1 ⟨bundled (NonemptyPowerSemiring A), subset_classHSP _ (Set.mem_singleton _),
    NonemptyPowerSemiring.sumHom A, NonemptyPowerSemiring.sumHom_surjective A⟩

/-- **Variety inclusion (`𝒫⁺(A)`)**: for any finite ai-semiring `A`, `V(A) ⊆ V(𝒫⁺(A))`. -/
theorem variety_subset_variety_nonemptyPowerSemiring :
    variety A ⊆ variety (NonemptyPowerSemiring A) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (isEquationalVariety_variety (NonemptyPowerSemiring A))
  rw [variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
  exact bundled_mem_variety_nonemptyPowerSemiring A

/-- Every finite ai-semiring `A` belongs to the variety generated by `PowerSemiring A`. -/
theorem bundled_mem_variety_powerSemiring :
    bundled A ∈ variety (PowerSemiring A) :=
  NonemptyPowerSemiring.variety_subset_variety_powerSemiring A
    (bundled_mem_variety_nonemptyPowerSemiring A)

/-- **Variety inclusion (`𝒫(A)`)**: for any finite ai-semiring `A`, `V(A) ⊆ V(𝒫(A))`. -/
theorem variety_subset_variety_powerSemiring :
    variety A ⊆ variety (PowerSemiring A) :=
  (variety_subset_variety_nonemptyPowerSemiring A).trans
    (NonemptyPowerSemiring.variety_subset_variety_powerSemiring A)

end VarietyInclusions

end AddIdempSemiring

/-! ### Concrete Separation and Non-Vacuity Witnesses -/

namespace NonemptyPowerSemiring

/-- When `S` is a one-element type (`Unique S`), `NonemptyPowerSemiring S` has a unique element
`singleton default`. -/
instance instUniqueOfUnique {S : Type u} [Unique S] : Unique (NonemptyPowerSemiring S) where
  default := singleton default
  uniq X := ext fun x ↦ by
    rw [Subsingleton.elim x default, mem_singleton_iff]
    obtain ⟨y, hy⟩ := X.coe_nonempty
    exact iff_of_true (Subsingleton.elim y default ▸ hy) rfl

end NonemptyPowerSemiring

namespace PowerSemiring

/-- Exact cardinality `|𝒫(Unit)| = 2`. -/
@[simp]
theorem card_unit : Fintype.card (PowerSemiring Unit) = 2 := by
  rw [card_eq, Fintype.card_unit, pow_one]

/-- Canonical `addIdempSemiring`-isomorphism `PowerSemiring Unit ≃ AddIdempSemiring.D2` sending
`empty` (`∅`) to `D2.zero` and `singleton ()` (`{()}`) to `D2.one`. -/
@[expose]
noncomputable def unitEquivD2 : PowerSemiring Unit ≃[addIdempSemiring] AddIdempSemiring.D2 := by
  classical
  refine AddIdempSemiring.mkEquiv
    { toFun := fun X ↦ if () ∈ X then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero
      invFun := fun y ↦ AddIdempSemiring.D2.casesOn y empty (singleton ())
      left_inv := fun X ↦ by
        by_cases h : () ∈ X <;> simp only [h, ↓reduceIte] <;>
          exact ext fun u ↦ by cases u; simp [h]
      right_inv := fun y ↦ by cases y <;> simp }
    (fun X Y ↦ by by_cases hX : () ∈ X <;> by_cases hY : () ∈ Y <;> simp [hX, hY])
    (fun X Y ↦ by
      have hmul : (() ∈ X * Y) ↔ (() ∈ X ∧ () ∈ Y) := by
        rw [mem_mul]
        exact ⟨fun ⟨(), hx, (), hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨(), hx, (), hy, rfl⟩⟩
      by_cases hX : () ∈ X <;> by_cases hY : () ∈ Y <;> simp [hmul, hX, hY])

/-- `unitEquivD2` sends `empty` to `AddIdempSemiring.D2.zero`. -/
@[simp]
theorem unitEquivD2_empty : unitEquivD2 empty = AddIdempSemiring.D2.zero := by
  classical
  change (if () ∈ (empty : PowerSemiring Unit) then AddIdempSemiring.D2.one else .zero) = .zero
  simp

/-- `unitEquivD2` sends `singleton ()` to `AddIdempSemiring.D2.one`. -/
@[simp]
theorem unitEquivD2_singleton : unitEquivD2 (singleton ()) = AddIdempSemiring.D2.one := by
  classical
  change (if () ∈ (singleton () : PowerSemiring Unit) then AddIdempSemiring.D2.one else .zero) =
    .one
  simp

/-- `unitEquivD2.symm` sends `AddIdempSemiring.D2.zero` to `empty`. -/
@[simp]
theorem unitEquivD2_symm_zero : unitEquivD2.symm AddIdempSemiring.D2.zero = empty := rfl

/-- `unitEquivD2.symm` sends `AddIdempSemiring.D2.one` to `singleton ()`. -/
@[simp]
theorem unitEquivD2_symm_one :
    unitEquivD2.symm AddIdempSemiring.D2.one = singleton () := rfl

/-- **Strict variety separation on `Unit`**: `V(𝒫⁺(Unit)) ⊂ V(𝒫(Unit))`, because `𝒫⁺(Unit)` is
trivial (`Unique`) and satisfies `x₀ ≈ x₁`, whereas `𝒫(Unit) ≃ D2` is nontrivial. -/
theorem variety_nonemptyPowerSemiring_unit_ssubset :
    AddIdempSemiring.variety (NonemptyPowerSemiring Unit) ⊂
      AddIdempSemiring.variety (PowerSemiring Unit) := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨NonemptyPowerSemiring.variety_subset_variety_powerSemiring Unit, fun hEq ↦ ?_⟩
  have hD2_mem : AddIdempSemiring.bundled AddIdempSemiring.D2 ∈
      AddIdempSemiring.variety (PowerSemiring Unit) := by
    rw [AddIdempSemiring.variety_eq_of_equiv unitEquivD2]
    exact subset_classHSP _ (Set.mem_singleton _)
  rw [← hEq, AddIdempSemiring.mem_variety_iff] at hD2_mem
  have htriv : SatisfiesEquation (NonemptyPowerSemiring Unit)
      (.var 0 : addIdempSemiring.Term (Fin 2)) (.var 1) := fun _ ↦ Subsingleton.elim _ _
  have hD2_triv : AddIdempSemiring.D2.zero = .one :=
    hD2_mem ⟨2, .var 0, .var 1⟩ htriv ![.zero, .one]
  exact absurd hD2_triv (by decide)

end PowerSemiring

namespace NonemptyPowerSemiring

/-- `Bool` equipped with Boolean conjunction `&&` as its semigroup multiplication, packaged as a
type synonym to avoid polluting `Bool` with a global `Semigroup` instance. -/
@[expose]
def BoolConj : Type := Bool

namespace BoolConj

/-- Equivalence between `BoolConj` and `Bool`. -/
@[expose]
def equivBool : BoolConj ≃ Bool := Equiv.refl Bool

/-- `DecidableEq` on `BoolConj`. -/
instance instDecidableEq : DecidableEq BoolConj := inferInstanceAs (DecidableEq Bool)

/-- `Fintype` on `BoolConj`. -/
instance instFintype : Fintype BoolConj := inferInstanceAs (Fintype Bool)

/-- `Nontrivial` on `BoolConj`. -/
instance instNontrivial : Nontrivial BoolConj := inferInstanceAs (Nontrivial Bool)

/-- Semigroup structure on `BoolConj` given by Boolean conjunction `&&`. -/
instance instCommSemigroup : CommSemigroup BoolConj :=
  { mul := Bool.and, mul_assoc := Bool.and_assoc, mul_comm := Bool.and_comm }

/-- Exact cardinality `|BoolConj| = 2`. -/
@[simp]
theorem card_eq : Fintype.card BoolConj = 2 := rfl

end BoolConj

/-- `NonemptyPowerSemiring BoolConj` (`Bool` under `&&`) has cardinality `3`. -/
theorem card_boolConj : Fintype.card (NonemptyPowerSemiring BoolConj) = 3 := by
  rw [card_eq, BoolConj.card_eq]
  rfl

/-- `NonemptyPowerSemiring BoolConj` (`Bool` under `&&`) is a nontrivial ai-semiring. -/
theorem nontrivial_boolConj : Nontrivial (NonemptyPowerSemiring BoolConj) := inferInstance

/-- Concrete witness: `sumHom AddIdempSemiring.M2` is surjective onto the nontrivial two-element
ai-semiring `M2`. -/
theorem sumHom_M2_surjective :
    Function.Surjective (sumHom AddIdempSemiring.M2) ∧ Nontrivial AddIdempSemiring.M2 :=
  ⟨sumHom_surjective AddIdempSemiring.M2, inferInstance⟩

/-- `sumHom AddIdempSemiring.M2` evaluates the full subset `univ = {0, 1}` to `M2.one`. -/
@[simp]
theorem sumHom_M2_univ :
    sumHom AddIdempSemiring.M2 univ = AddIdempSemiring.M2.one := by
  have huniv : (univ : NonemptyPowerSemiring AddIdempSemiring.M2) =
      singleton .zero + singleton .one := by
    ext x
    cases x <;> simp
  rw [huniv, sumHom_add, sumHom_singleton, sumHom_singleton, AddIdempSemiring.M2.zero_add]

/-- `sumHom AddIdempSemiring.M2` is not injective (`univ` and `singleton M2.one` both map to
`M2.one`). -/
theorem not_injective_sumHom_M2 : ¬ Function.Injective (sumHom AddIdempSemiring.M2) := fun hinj ↦
  have hEq : (univ : NonemptyPowerSemiring AddIdempSemiring.M2) =
      singleton AddIdempSemiring.M2.one :=
    hinj (sumHom_M2_univ.trans (sumHom_singleton AddIdempSemiring.M2.one).symm)
  have hmem : AddIdempSemiring.M2.zero ∈
      (singleton AddIdempSemiring.M2.one : NonemptyPowerSemiring AddIdempSemiring.M2) :=
    hEq ▸ mem_univ AddIdempSemiring.M2.zero
  absurd (mem_singleton_iff.mp hmem) (by decide)

end NonemptyPowerSemiring

namespace PowerSemiring

/-- `PowerSemiring BoolConj` (`Bool` under `&&`) has cardinality `4`. -/
theorem card_boolConj : Fintype.card (PowerSemiring NonemptyPowerSemiring.BoolConj) = 4 := by
  rw [card_eq, NonemptyPowerSemiring.BoolConj.card_eq]
  rfl

end PowerSemiring
