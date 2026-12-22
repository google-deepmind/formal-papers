module

public import PaperLib.CategoryTheory.AInfinity.Iso
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Minimal
public import TauCeti.CategoryTheory.AInfinity.Cohomology
public import TauCeti.CategoryTheory.AInfinity.DG.Basic
public import TauCeti.CategoryTheory.AInfinity.SingleObj

import PaperLib.CategoryTheory.AInfinity.Unital

/-!
# Minimal A-Infinity Categories, Whitehead Rigidity, and Strict Cohomology Categories

This module develops minimal `A∞` categories (`m₁ = 0`), proves the categorical Whitehead rigidity
theorem between minimal `A∞` categories, and constructs the covariant functor of strict cohomology
`A∞` categories `𝒞.cohomologyCategory`:

1. **Minimal `A∞` categories and categorical Whitehead rigidity**:
   characterizes `𝒞.IsMinimal` via vanishing of every `𝒞.homDifferential X Y` and minimality of
   every `𝒞.homAlgebra X Y`, proves strict chain-level associativity of `𝒞.comp` (even when
   `m₃ ≠ 0`) and strict multiplicativity of `ℱ.map` between minimal `A∞` categories, identifies
   quasi-full faithfulness between minimal `A∞` categories with Hom-wise bijectivity of `ℱ.map`,
   and deduces `AInfinityFunctor.isIso_iff_isQuasiFullyFaithful_and_obj_bijective`.
2. **Strict cohomology `A∞` category `𝒞.cohomologyCategory` and functoriality**:
   equips `TotalHom R 𝒞.CohomologyQuiver` with Keller-ordered binary cohomology composition
   `[g] ∘ [f] := [g ∘ f]` and zero differential as a graded nonunital differential graded algebra,
   packaging `𝒞.cohomologyCategory : AInfinityCategory R 𝒞.CohomologyQuiver` with `m 1 = 0`,
   `[g] ∘ [f] = [g ∘ f]`, and `m n = 0` for `n ≥ 3`. Cohomological units of `𝒞` descend to a
   `StrictUnit` on `𝒞.cohomologyCategory`, and every `A∞` functor `ℱ : ℬ ⟶ 𝒞` induces a covariant
   strict functor `ℱ.mapCohomologyCategory : ℬ.cohomologyCategory ⟶ 𝒞.cohomologyCategory` which is
   an `A∞` isomorphism whenever `ℱ` is quasi-fully faithful and bijective on objects.

## Main declarations

* `TauCeti.AInfinityCategory.isMinimal_iff_homDifferential_eq_zero`,
  `TauCeti.AInfinityCategory.isMinimal_iff_forall_homAlgebra_isMinimal`,
  `TauCeti.AInfinityCategory.IsMinimal.homDifferential_eq_zero`,
  `TauCeti.AInfinityCategory.IsMinimal.homDifferential_apply_eq_zero`,
  `TauCeti.AInfinityCategory.IsMinimal.isMinimal_homAlgebra`,
  `TauCeti.AInfinityCategory.IsMinimal.comp_assoc`,
  `TauCeti.AInfinityCategory.IsMinimal.induced`,
  `TauCeti.AInfinitySingleObj.isMinimal_aInfinityCategory_iff`,
  `TauCeti.DGCategory.isMinimal_toAInfinityCategory_iff`,
  `TauCeti.AInfinityCategory.exists_isMinimal_and_not_isMinimal_nontrivial`
* `TauCeti.AInfinityFunctor.map_comp_of_isMinimal`,
  `TauCeti.AInfinityFunctor.isQuasiFullyFaithful_iff_map_bijective_of_isMinimal`,
  `TauCeti.AInfinityFunctor.isIso_iff_isQuasiFullyFaithful_and_obj_bijective`,
  `TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.isIso_of_isMinimal`
* `TauCeti.AInfinityCategory.cohomologyCategory`,
  `TauCeti.AInfinityCategory.homDifferential_cohomologyCategory`,
  `TauCeti.AInfinityCategory.isMinimal_cohomologyCategory`,
  `TauCeti.AInfinityCategory.cohomologyCategory_comp_cohomologyClass`,
  `TauCeti.AInfinityCategory.cohomologyCategory_m_of_three_le`,
  `TauCeti.AInfinityCategory.cohomologyCategory_m_add_three`,
  `TauCeti.AInfinityCategory.cohomologyCategory_m_eq_zero_of_ne_two`,
  `TauCeti.AInfinityCategory.CohomologicalUnits.strictUnit_cohomologyCategory`,
  `TauCeti.AInfinityCategory.CohomologicallyUnital.strictlyUnital_cohomologyCategory`
* `TauCeti.AInfinityFunctor.mapCohomologyCategory`,
  `TauCeti.AInfinityFunctor.mapCohomologyCategory_obj`,
  `TauCeti.AInfinityFunctor.homInclusion_mapCohomologyCategory_map_cohomologyClass`,
  `TauCeti.AInfinityFunctor.mapCohomologyCategory_id`,
  `TauCeti.AInfinityFunctor.mapCohomologyCategory_comp`,
  `TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.mapCohomologyCategory_map_bijective`,
  `TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.isIso_mapCohomologyCategory`
-/

public section

namespace TauCeti

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver

universe u₀ u₁ u₂ u₃ v₀ v₁ v₂ w

/-! ### Part 1: Minimal `A∞` Categories and Categorical Whitehead Rigidity -/

section Minimal

variable {R : Type w} [CommRing R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]

namespace AInfinityCategory

variable (𝒞 : AInfinityCategory R C)

/-- **Characterization of minimal `A∞` categories via Hom differentials**: an `A∞` category `𝒞` is
minimal (`𝒞.toAInfinityAlgebra.IsMinimal`) if and only if every Hom differential
`𝒞.homDifferential X Y` vanishes. -/
theorem isMinimal_iff_homDifferential_eq_zero :
    𝒞.IsMinimal ↔ ∀ X Y : C, 𝒞.homDifferential X Y = 0 := by
  rw [AInfinityAlgebra.isMinimal_def]
  refine ⟨fun h X Y ↦ LinearMap.ext fun f ↦ homInclusion_injective X Y ?_, fun h ↦ ?_⟩
  · rw [𝒞.homInclusion_homDifferential, h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · refine totalHom_linearMap_ext fun X Y f ↦ ?_
    rw [← 𝒞.homInclusion_homDifferential, h X Y, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]

/-- **Characterization of minimal `A∞` categories via Hom sub-`A∞` algebras**: an `A∞` category `𝒞`
is minimal if and only if every Hom sub-`A∞` algebra `𝒞.homAlgebra X Y` is minimal. -/
theorem isMinimal_iff_forall_homAlgebra_isMinimal :
    𝒞.IsMinimal ↔ ∀ X Y : C, (𝒞.homAlgebra X Y).IsMinimal := by
  rw [𝒞.isMinimal_iff_homDifferential_eq_zero]
  refine forall₂_congr fun X Y ↦ ?_
  rw [AInfinityAlgebra.isMinimal_def, 𝒞.homAlgebra_differential]

namespace IsMinimal

variable {𝒞} (h𝒞 : 𝒞.IsMinimal)
include h𝒞

/-- Every Hom differential of a minimal `A∞` category vanishes. -/
theorem homDifferential_eq_zero (X Y : C) : 𝒞.homDifferential X Y = 0 :=
  (𝒞.isMinimal_iff_homDifferential_eq_zero).1 h𝒞 X Y

/-- Evaluating the Hom differential of a minimal `A∞` category gives zero. -/
@[simp]
theorem homDifferential_apply_eq_zero (X Y : C) (f : homModule (R := R) X Y) :
    𝒞.homDifferential X Y f = 0 := by
  rw [homDifferential_eq_zero h𝒞, LinearMap.zero_apply]

/-- Every Hom sub-`A∞` algebra of a minimal `A∞` category is minimal. -/
theorem isMinimal_homAlgebra (X Y : C) : (𝒞.homAlgebra X Y).IsMinimal :=
  (𝒞.isMinimal_iff_forall_homAlgebra_isMinimal).1 h𝒞 X Y

/-- **Strict chain-level associativity in minimal `A∞` categories**: if `𝒞` is minimal (`m₁ = 0`),
then binary composition `𝒞.comp` is strictly associative on chains—`(k ∘ g) ∘ f = k ∘ (g ∘ f)`—even
when `m₃ ≠ 0`, because the arity-three Stasheff associator `m₁(m₃(k, g, f)) ± m₃(m₁ ..., ...)`
vanishes identically. -/
theorem comp_assoc {W X Y Z : C} (k : homModule (R := R) Y Z)
    (g : homModule (R := R) X Y) (f : homModule (R := R) W X) :
    𝒞.comp W X Z (𝒞.comp X Y Z k g) f = 𝒞.comp W Y Z k (𝒞.comp W X Y g f) := by
  apply homInclusion_injective W Z
  simp only [homInclusion_comp]
  apply h𝒞.cohomologyEquiv.injective
  rw [h𝒞.cohomologyEquiv_m_two, h𝒞.cohomologyEquiv_m_two, h𝒞.cohomologyEquiv_m_two,
    h𝒞.cohomologyEquiv_m_two, mul_assoc]

end IsMinimal

/-- Pulling back a minimal `A∞` category along any object map yields a minimal `A∞` category. -/
theorem IsMinimal.induced {E : Type u₃} {𝒞 : AInfinityCategory R C} (h𝒞 : 𝒞.IsMinimal)
    (F : E → C) : (𝒞.induced F).IsMinimal := by
  rw [isMinimal_iff_homDifferential_eq_zero]
  intro X Y
  ext f
  rw [homDifferential_induced, IsMinimal.homDifferential_apply_eq_zero h𝒞, LinearMap.zero_apply]

end AInfinityCategory

namespace AInfinitySingleObj

/-- A single-object `A∞` category is minimal if and only if the underlying `A∞` algebra is
minimal. -/
@[simp]
theorem isMinimal_aInfinityCategory_iff
    {A : Type v₁} [AddCommGroup A] [Module R A] (𝒜 : AInfinityAlgebra R A) :
    (aInfinityCategory 𝒜).IsMinimal ↔ 𝒜.IsMinimal := by
  rw [AInfinityCategory.isMinimal_iff_homDifferential_eq_zero,
    AInfinityAlgebra.isMinimal_iff_m_one_eq_zero]
  constructor
  · intro h a
    have ha := LinearMap.congr_fun (h (star 𝒜) (star 𝒜)) a
    rwa [homDifferential_aInfinityCategory, LinearMap.zero_apply] at ha
  · intro h X Y
    ext a
    rw [homDifferential_aInfinityCategory, h a, LinearMap.zero_apply]

end AInfinitySingleObj

namespace AInfinityFunctor

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D} (ℱ : AInfinityFunctor ℬ 𝒞)

/-- **Strict multiplicativity of unary functor maps between minimal `A∞` categories**: if both `ℬ`
and `𝒞` are minimal, then `ℱ.map` preserves binary composition strictly on chains:
`ℱ.map X Z (ℬ.comp X Y Z g f) =`
`𝒞.comp (ℱ.obj X) (ℱ.obj Y) (ℱ.obj Z) (ℱ.map Y Z g) (ℱ.map X Y f)`. -/
theorem map_comp_of_isMinimal (hℬ : ℬ.IsMinimal) (h𝒞 : 𝒞.IsMinimal) {X Y Z : C}
    (g : homModule (R := R) Y Z) (f : homModule (R := R) X Y) :
    ℱ.map X Z (ℬ.comp X Y Z g f) =
      𝒞.comp (ℱ.obj X) (ℱ.obj Y) (ℱ.obj Z) (ℱ.map Y Z g) (ℱ.map X Y f) := by
  have hmem := ℱ.map_comp_sub_comp_mem_range
    (AInfinityCategory.IsMinimal.homDifferential_apply_eq_zero hℬ Y Z g)
    (AInfinityCategory.IsMinimal.homDifferential_apply_eq_zero hℬ X Y f)
  rw [AInfinityCategory.IsMinimal.homDifferential_eq_zero h𝒞, LinearMap.range_zero,
    Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- **Quasi-full faithfulness between minimal `A∞` categories**: if both `ℬ` and `𝒞` are minimal,
then `ℱ : ℬ ⟶ 𝒞` is quasi-fully faithful if and only if every unary Hom map `ℱ.map X Y` is
bijective. -/
theorem isQuasiFullyFaithful_iff_map_bijective_of_isMinimal (hℬ : ℬ.IsMinimal)
    (h𝒞 : 𝒞.IsMinimal) :
    ℱ.IsQuasiFullyFaithful ↔ ∀ X Y : C, Function.Bijective (ℱ.map X Y) := by
  rw [ℱ.isQuasiFullyFaithful_iff]
  refine forall₂_congr fun X Y ↦ ?_
  simp only [AInfinityCategory.IsMinimal.homDifferential_eq_zero hℬ,
    AInfinityCategory.IsMinimal.homDifferential_eq_zero h𝒞, LinearMap.zero_apply,
    LinearMap.range_zero, Submodule.mem_bot, true_imp_iff, true_and, sub_eq_zero]
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨(injective_iff_map_eq_zero _).2 hinj, fun g ↦ ?_⟩,
    fun ⟨hinj, hsurj⟩ ↦ ⟨fun f hf ↦ (injective_iff_map_eq_zero _).1 hinj f hf, fun g ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := hsurj g
    exact ⟨f, hf.symm⟩
  · obtain ⟨f, hf⟩ := hsurj g
    exact ⟨f, hf.symm⟩

/-- **Categorical Whitehead Theorem for Minimal `A∞` Categories**: between minimal `A∞` categories
`ℬ` and `𝒞`, an `A∞` functor `ℱ : ℬ ⟶ 𝒞` is an `A∞` isomorphism if and only if `ℱ` is quasi-fully
faithful and `ℱ.obj` is bijective. -/
theorem isIso_iff_isQuasiFullyFaithful_and_obj_bijective (hℬ : ℬ.IsMinimal)
    (h𝒞 : 𝒞.IsMinimal) :
    ℱ.IsIso ↔ ℱ.IsQuasiFullyFaithful ∧ Function.Bijective ℱ.obj := by
  rw [ℱ.isIso_iff, ℱ.isQuasiFullyFaithful_iff_map_bijective_of_isMinimal hℬ h𝒞, and_comm]

/-- A quasi-fully faithful `A∞` functor with bijective object map between minimal `A∞` categories
is an `A∞` isomorphism. -/
theorem IsQuasiFullyFaithful.isIso_of_isMinimal {ℱ : AInfinityFunctor ℬ 𝒞}
    (hℬ : ℬ.IsMinimal) (h𝒞 : 𝒞.IsMinimal) (hℱ : ℱ.IsQuasiFullyFaithful)
    (hobj : Function.Bijective ℱ.obj) : ℱ.IsIso :=
  (ℱ.isIso_iff_isQuasiFullyFaithful_and_obj_bijective hℬ h𝒞).2 ⟨hℱ, hobj⟩

end AInfinityFunctor

end Minimal

section DGMinimal

/-- The `A∞` category of a differential graded category is minimal if and only if its differential
vanishes in every degree and between every pair of objects. -/
theorem DGCategory.isMinimal_toAInfinityCategory_iff
    {R : Type v₁} [CommRing R] {C : Type u₁} [DGCategory R C] :
    (DGCategory.toAInfinityCategory R C).IsMinimal ↔
      ∀ (X Y : C) (n : ℤ), dgDifferential R (X := X) (Y := Y) n = 0 := by
  rw [AInfinityCategory.isMinimal_iff_homDifferential_eq_zero]
  constructor
  · intro h X Y n
    ext f
    have hf := LinearMap.congr_fun (h X Y) (DGCategory.homLof X Y n f)
    rw [DGCategory.homDifferential_toAInfinityCategory_homLof, LinearMap.zero_apply] at hf
    apply (DGCategory.grHomEquiv X Y (n + 1)).injective
    apply Subtype.ext
    rw [DGCategory.coe_grHomEquiv, hf, LinearMap.zero_apply, map_zero, Submodule.coe_zero]
  · intro h X Y
    ext f
    rw [LinearMap.zero_apply]
    induction f using DGCategory.homModule_induction with
    | zero => rw [map_zero]
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
    | homLof n g =>
      rw [DGCategory.homDifferential_toAInfinityCategory_homLof, h X Y n, LinearMap.zero_apply,
        map_zero]

end DGMinimal

/-! ### Part 2: Strict Cohomology `A∞` Category `𝒞.cohomologyCategory` -/

namespace AInfinityCategory

section CohomologyCategory

variable {R : Type w} [CommRing R] {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]
  (𝒞 : AInfinityCategory R C)

private noncomputable def homAlgebraCyclesComp (X Y Z : 𝒞.CohomologyQuiver) :
    (𝒞.homAlgebra Y.obj Z.obj).cycles →ₗ[R]
      (𝒞.homAlgebra X.obj Y.obj).cycles →ₗ[R] (𝒞.homAlgebra X.obj Z.obj).Cohomology :=
  let dXZ := 𝒞.homAlgebra X.obj Z.obj
  LinearMap.mk₂ R
    (fun g f ↦ dXZ.cohomologyClass (𝒞.comp_mem_homAlgebra_cycles g.property f.property))
    (fun g g' f ↦ by
      have h := dXZ.cohomologyClass_add (𝒞.comp_mem_homAlgebra_cycles g.property f.property)
        (𝒞.comp_mem_homAlgebra_cycles g'.property f.property)
      rw [← h]
      exact dXZ.cohomologyClass_congr _ _
        (LinearMap.map_add₂ (𝒞.comp X.obj Y.obj Z.obj) g.val g'.val f.val))
    (fun r g f ↦ by
      have h := dXZ.cohomologyClass_smul r (𝒞.comp_mem_homAlgebra_cycles g.property f.property)
      rw [← h]
      exact dXZ.cohomologyClass_congr _ _
        (LinearMap.map_smul₂ (𝒞.comp X.obj Y.obj Z.obj) r g.val f.val))
    (fun g f f' ↦ by
      have h := dXZ.cohomologyClass_add (𝒞.comp_mem_homAlgebra_cycles g.property f.property)
        (𝒞.comp_mem_homAlgebra_cycles g.property f'.property)
      rw [← h]
      exact dXZ.cohomologyClass_congr _ _
        (map_add (𝒞.comp X.obj Y.obj Z.obj g.val) f.val f'.val))
    (fun r g f ↦ by
      have h := dXZ.cohomologyClass_smul r (𝒞.comp_mem_homAlgebra_cycles g.property f.property)
      rw [← h]
      exact dXZ.cohomologyClass_congr _ _
        (map_smul (𝒞.comp X.obj Y.obj Z.obj g.val) r f.val))

private theorem homAlgebraCyclesComp_boundaries_left (X Y Z : 𝒞.CohomologyQuiver) :
    (𝒞.homAlgebra Y.obj Z.obj).boundariesInCycles ≤
      LinearMap.ker (𝒞.homAlgebraCyclesComp X Y Z) :=
  fun g hg ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun f ↦ by
    change (𝒞.homAlgebra X.obj Z.obj).cohomologyClass
      (𝒞.comp_mem_homAlgebra_cycles g.property f.property) = 0
    rw [(𝒞.homAlgebra X.obj Z.obj).cohomologyClass_eq_zero_iff, 𝒞.homAlgebra_boundaries]
    have hg' : (g : homModule (R := R) Y.obj Z.obj) ∈
        LinearMap.range (𝒞.homDifferential Y.obj Z.obj) := by
      rwa [(𝒞.homAlgebra Y.obj Z.obj).mem_boundariesInCycles, 𝒞.homAlgebra_boundaries] at hg
    exact 𝒞.comp_mem_range_homDifferential_of_left hg' (𝒞.mem_homAlgebra_cycles.1 f.property)

private theorem homAlgebraCyclesComp_boundaries_right (X Y Z : 𝒞.CohomologyQuiver) :
    (𝒞.homAlgebra X.obj Y.obj).boundariesInCycles ≤
      LinearMap.ker (𝒞.homAlgebraCyclesComp X Y Z).flip :=
  fun f hf ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun g ↦ by
    change (𝒞.homAlgebra X.obj Z.obj).cohomologyClass
      (𝒞.comp_mem_homAlgebra_cycles g.property f.property) = 0
    rw [(𝒞.homAlgebra X.obj Z.obj).cohomologyClass_eq_zero_iff, 𝒞.homAlgebra_boundaries]
    have hf' : (f : homModule (R := R) X.obj Y.obj) ∈
        LinearMap.range (𝒞.homDifferential X.obj Y.obj) := by
      rwa [(𝒞.homAlgebra X.obj Y.obj).mem_boundariesInCycles, 𝒞.homAlgebra_boundaries] at hf
    exact 𝒞.comp_mem_range_homDifferential_of_right (𝒞.mem_homAlgebra_cycles.1 g.property) hf'

/-- Bilinear binary composition on Hom cohomology modules of `𝒞`: sends `[g] ∈ H*(Y, Z)` and
`[f] ∈ H*(X, Y)` to `[g ∘ f] ∈ H*(X, Z)`. -/
private noncomputable def homAlgebraCohomologyComp (X Y Z : 𝒞.CohomologyQuiver) :
    homModule (R := R) Y Z →ₗ[R] homModule (R := R) X Y →ₗ[R] homModule (R := R) X Z :=
  (𝒞.homAlgebraCyclesComp X Y Z).liftQ₂ (𝒞.homAlgebra Y.obj Z.obj).boundariesInCycles
    (𝒞.homAlgebra X.obj Y.obj).boundariesInCycles
    (𝒞.homAlgebraCyclesComp_boundaries_left X Y Z)
    (𝒞.homAlgebraCyclesComp_boundaries_right X Y Z)

private theorem homAlgebraCohomologyComp_cohomologyClass {X Y Z : 𝒞.CohomologyQuiver}
    {g : homModule (R := R) Y.obj Z.obj} {f : homModule (R := R) X.obj Y.obj}
    (hg : g ∈ (𝒞.homAlgebra Y.obj Z.obj).cycles)
    (hf : f ∈ (𝒞.homAlgebra X.obj Y.obj).cycles) :
    𝒞.homAlgebraCohomologyComp X Y Z ((𝒞.homAlgebra Y.obj Z.obj).cohomologyClass hg)
        ((𝒞.homAlgebra X.obj Y.obj).cohomologyClass hf) =
      (𝒞.homAlgebra X.obj Z.obj).cohomologyClass (𝒞.comp_mem_homAlgebra_cycles hg hf) := by
  have hmk := LinearMap.liftQ₂_mk (f := 𝒞.homAlgebraCyclesComp X Y Z)
    (hM' := 𝒞.homAlgebraCyclesComp_boundaries_left X Y Z)
    (hN' := 𝒞.homAlgebraCyclesComp_boundaries_right X Y Z) ⟨g, hg⟩ ⟨f, hf⟩
  rw [AInfinityAlgebra.cohomologyClass_eq_mk (𝒞.homAlgebra Y.obj Z.obj) hg,
    AInfinityAlgebra.cohomologyClass_eq_mk (𝒞.homAlgebra X.obj Y.obj) hf,
    homAlgebraCohomologyComp]
  exact hmk

private theorem homAlgebraCohomologyComp_assoc {W X Y Z : 𝒞.CohomologyQuiver}
    (k : homModule (R := R) Y Z) (g : homModule (R := R) X Y) (f : homModule (R := R) W X) :
    𝒞.homAlgebraCohomologyComp W X Z (𝒞.homAlgebraCohomologyComp X Y Z k g) f =
      𝒞.homAlgebraCohomologyComp W Y Z k (𝒞.homAlgebraCohomologyComp W X Y g f) := by
  obtain ⟨k₀, hk₀, rfl⟩ := (𝒞.homAlgebra Y.obj Z.obj).exists_cohomologyClass_eq k
  obtain ⟨g₀, hg₀, rfl⟩ := (𝒞.homAlgebra X.obj Y.obj).exists_cohomologyClass_eq g
  obtain ⟨f₀, hf₀, rfl⟩ := (𝒞.homAlgebra W.obj X.obj).exists_cohomologyClass_eq f
  simp only [homAlgebraCohomologyComp_cohomologyClass]
  rw [(𝒞.homAlgebra W.obj Z.obj).cohomologyClass_eq_iff, 𝒞.homAlgebra_boundaries,
    ← 𝒞.homInclusion_mem_boundaries_iff, map_sub, 𝒞.homInclusion_comp, 𝒞.homInclusion_comp,
    𝒞.homInclusion_comp, 𝒞.homInclusion_comp]
  have hk_tot : homInclusion Y.obj Z.obj k₀ ∈ 𝒞.toAInfinityAlgebra.cycles :=
    𝒞.homInclusion_mem_cycles (𝒞.mem_homAlgebra_cycles.1 hk₀)
  have hg_tot : homInclusion X.obj Y.obj g₀ ∈ 𝒞.toAInfinityAlgebra.cycles :=
    𝒞.homInclusion_mem_cycles (𝒞.mem_homAlgebra_cycles.1 hg₀)
  have hf_tot : homInclusion W.obj X.obj f₀ ∈ 𝒞.toAInfinityAlgebra.cycles :=
    𝒞.homInclusion_mem_cycles (𝒞.mem_homAlgebra_cycles.1 hf₀)
  have hassoc := 𝒞.toAInfinityAlgebra.cohomologyMul_assoc
    (𝒞.toAInfinityAlgebra.cohomologyClass hk_tot)
    (𝒞.toAInfinityAlgebra.cohomologyClass hg_tot)
    (𝒞.toAInfinityAlgebra.cohomologyClass hf_tot)
  simpa only [AInfinityAlgebra.cohomologyMul_cohomologyClass,
    AInfinityAlgebra.cohomologyClass_eq_iff] using hassoc

private theorem homAlgebraCohomologyComp_mem_piece {X Y Z : 𝒞.CohomologyQuiver} {p q : ℤ}
    {g : homModule (R := R) Y Z} {f : homModule (R := R) X Y}
    (hg : g ∈ (grading (R := R) Y Z).piece p) (hf : f ∈ (grading (R := R) X Y).piece q) :
    𝒞.homAlgebraCohomologyComp X Y Z g f ∈ (grading (R := R) X Z).piece (p + q) := by
  rw [grading_cohomologyQuiver] at hg hf ⊢
  obtain ⟨g₀, hg₀, hgp, rfl⟩ := (𝒞.homAlgebra Y.obj Z.obj).mem_cohomologyGrading_piece_iff.1 hg
  obtain ⟨f₀, hf₀, hfq, rfl⟩ := (𝒞.homAlgebra X.obj Y.obj).mem_cohomologyGrading_piece_iff.1 hf
  rw [homAlgebra_grading] at hgp hfq
  rw [homAlgebraCohomologyComp_cohomologyClass]
  refine (𝒞.homAlgebra X.obj Z.obj).cohomologyClass_mem_cohomologyGrading_piece _ ?_
  rw [homAlgebra_grading]
  exact 𝒞.comp_mem_piece hgp hfq

/-- Total binary multiplication on `TotalHom R 𝒞.CohomologyQuiver`, extending
`homAlgebraCohomologyComp` by zero on non-composable pairs. -/
private noncomputable def totalCohomologyMul :
    TotalHom R 𝒞.CohomologyQuiver →ₗ[R] TotalHom R 𝒞.CohomologyQuiver →ₗ[R]
      TotalHom R 𝒞.CohomologyQuiver := by
  classical
  exact DirectSum.toModule R (𝒞.CohomologyQuiver × 𝒞.CohomologyQuiver) _ fun a ↦
    (DirectSum.toModule R (𝒞.CohomologyQuiver × 𝒞.CohomologyQuiver) _ fun b ↦
      (((𝒞.homAlgebraCohomologyComp b.1 a.1 a.2).compr₂ (homInclusion b.1 a.2)).compl₂
        (homProjection b.1 a.1 ∘ₗ homInclusion b.1 b.2)).flip).flip

private theorem totalCohomologyMul_homInclusion_homInclusion
    {X Y' Y Z : 𝒞.CohomologyQuiver} (g : homModule (R := R) Y Z)
    (f : homModule (R := R) X Y') :
    𝒞.totalCohomologyMul (homInclusion Y Z g) (homInclusion X Y' f) =
      homInclusion X Z (𝒞.homAlgebraCohomologyComp X Y Z g
        (homProjection X Y (homInclusion X Y' f))) := by
  classical
  conv_lhs => rw [homInclusion_eq_lof Y Z, homInclusion_eq_lof X Y']
  simp [totalCohomologyMul]

private theorem totalCohomologyMul_homInclusion_self
    {X Y Z : 𝒞.CohomologyQuiver} (g : homModule (R := R) Y Z) (f : homModule (R := R) X Y) :
    𝒞.totalCohomologyMul (homInclusion Y Z g) (homInclusion X Y f) =
      homInclusion X Z (𝒞.homAlgebraCohomologyComp X Y Z g f) := by
  rw [totalCohomologyMul_homInclusion_homInclusion, homProjection_homInclusion]

private theorem totalCohomologyMul_homInclusion_of_ne
    {X Y' Y Z : 𝒞.CohomologyQuiver} (h : Y' ≠ Y) (g : homModule (R := R) Y Z)
    (f : homModule (R := R) X Y') :
    𝒞.totalCohomologyMul (homInclusion Y Z g) (homInclusion X Y' f) = 0 := by
  rw [totalCohomologyMul_homInclusion_homInclusion,
    homProjection_homInclusion_of_ne (fun e ↦ h (Prod.mk.inj e).2), map_zero, map_zero]

private theorem totalCohomologyMul_assoc (x y z : TotalHom R 𝒞.CohomologyQuiver) :
    𝒞.totalCohomologyMul (𝒞.totalCohomologyMul x y) z =
      𝒞.totalCohomologyMul x (𝒞.totalCohomologyMul y z) := by
  induction x using totalHom_induction with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | homInclusion Y₂ Z h =>
  induction y using totalHom_induction with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | homInclusion X₂ Y₁ g =>
  induction z using totalHom_induction with
  | zero => simp
  | add z z' hz hz' => simp [hz, hz']
  | homInclusion W X₁ f =>
  by_cases hY : Y₁ = Y₂
  · subst hY
    by_cases hX : X₁ = X₂
    · subst hX
      rw [totalCohomologyMul_homInclusion_self, totalCohomologyMul_homInclusion_self,
        totalCohomologyMul_homInclusion_self, totalCohomologyMul_homInclusion_self,
        homAlgebraCohomologyComp_assoc]
    · rw [totalCohomologyMul_homInclusion_self, totalCohomologyMul_homInclusion_of_ne 𝒞 hX,
        totalCohomologyMul_homInclusion_of_ne 𝒞 hX, map_zero]
  · rw [totalCohomologyMul_homInclusion_of_ne 𝒞 hY, map_zero, LinearMap.zero_apply]
    by_cases hX : X₁ = X₂
    · subst hX
      rw [totalCohomologyMul_homInclusion_self, totalCohomologyMul_homInclusion_of_ne 𝒞 hY]
    · rw [totalCohomologyMul_homInclusion_of_ne 𝒞 hX, map_zero]

private noncomputable abbrev totalCohomologyNonUnitalRing :
    NonUnitalRing (TotalHom R 𝒞.CohomologyQuiver) where
  __ := (inferInstance : AddCommGroup (TotalHom R 𝒞.CohomologyQuiver))
  mul x y := 𝒞.totalCohomologyMul x y
  left_distrib x y z := map_add (𝒞.totalCohomologyMul x) y z
  right_distrib x y z := LinearMap.map_add₂ 𝒞.totalCohomologyMul x y z
  zero_mul x := LinearMap.map_zero₂ 𝒞.totalCohomologyMul x
  mul_zero x := map_zero (𝒞.totalCohomologyMul x)
  mul_assoc := 𝒞.totalCohomologyMul_assoc

section TotalCohomologyAlgebra

attribute [local instance] totalCohomologyNonUnitalRing

private theorem cohomologyMul_eq_totalCohomologyMul (x y : TotalHom R 𝒞.CohomologyQuiver) :
    x * y = 𝒞.totalCohomologyMul x y :=
  (rfl)

private theorem totalCohomologyIsScalarTower :
    IsScalarTower R (TotalHom R 𝒞.CohomologyQuiver) (TotalHom R 𝒞.CohomologyQuiver) :=
  ⟨fun r x y ↦ by
    simp only [smul_eq_mul, cohomologyMul_eq_totalCohomologyMul, map_smul, LinearMap.smul_apply]⟩

private theorem totalCohomologySMulCommClass :
    SMulCommClass R (TotalHom R 𝒞.CohomologyQuiver) (TotalHom R 𝒞.CohomologyQuiver) :=
  ⟨fun r x y ↦ by simp only [smul_eq_mul, cohomologyMul_eq_totalCohomologyMul, map_smul]⟩

private theorem totalCohomologyGradedMul :
    SetLike.GradedMul (totalGrading R 𝒞.CohomologyQuiver).piece where
  mul_mem {i j x y} hx hy := by
    refine totalGrading_piece_induction
      (P := fun x ↦ x * y ∈ (totalGrading R 𝒞.CohomologyQuiver).piece (i + j))
      (by simp) (fun x x' hx hx' ↦ by rw [add_mul]; exact add_mem hx hx')
      (fun Y Z g hg ↦ ?_) hx
    refine totalGrading_piece_induction
      (P := fun y ↦ homInclusion Y Z g * y ∈ (totalGrading R 𝒞.CohomologyQuiver).piece (i + j))
      (by simp) (fun y y' hy hy' ↦ by rw [mul_add]; exact add_mem hy hy')
      (fun X Y' f hf ↦ ?_) hy
    by_cases h : Y' = Y
    · subst h
      rw [cohomologyMul_eq_totalCohomologyMul, totalCohomologyMul_homInclusion_self,
        homInclusion_mem_totalGrading_piece_iff]
      exact 𝒞.homAlgebraCohomologyComp_mem_piece hg hf
    · rw [cohomologyMul_eq_totalCohomologyMul, totalCohomologyMul_homInclusion_of_ne 𝒞 h]
      exact zero_mem _

attribute [local instance]
  totalCohomologyIsScalarTower totalCohomologySMulCommClass totalCohomologyGradedMul

/-- **The strict cohomology `A∞` category `𝒞.cohomologyCategory`** on `𝒞.CohomologyQuiver`:
minimal (`m 1 = 0`), with binary composition `[g] ∘ [f] = [g ∘ f]` on Hom cohomology classes and
`m n = 0` for all `n ≥ 3`. -/
noncomputable def cohomologyCategory : AInfinityCategory R 𝒞.CohomologyQuiver where
  __ := (isNonUnitalDGAlgebra_zero (totalGrading R 𝒞.CohomologyQuiver).piece).toAInfinityAlgebra
  grading_eq := by
    rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_grading]
    exact InternalGrading.ext fun p ↦ by rw [InternalGrading.ofDecomposition_piece]
  isPathCompatible_m_of_pos n hn := by
    match n, hn with
    | 1, _ =>
      refine ⟨fun X x ↦ ?_, fun s t x i j hij hne ↦ by omega⟩
      rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_one_apply, LinearMap.zero_apply]
      exact zero_mem _
    | 2, _ =>
      refine ⟨fun X x ↦ ?_, fun s t x i j hij hne ↦ ?_⟩
      · rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply,
          cohomologyMul_eq_totalCohomologyMul, totalCohomologyMul_homInclusion_homInclusion]
        exact ⟨_, rfl⟩
      · obtain rfl : i = 0 := Fin.ext (by omega)
        obtain rfl : j = 1 := Fin.ext (by omega)
        rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply,
          cohomologyMul_eq_totalCohomologyMul, totalCohomologyMul_homInclusion_of_ne 𝒞 hne]
    | n + 3, _ =>
      rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_add_three]
      exact ⟨fun _ _ ↦ zero_mem _, fun _ _ _ _ _ _ _ ↦ rfl⟩

private theorem cohomologyCategory_m_one (x : Fin 1 → TotalHom R 𝒞.CohomologyQuiver) :
    𝒞.cohomologyCategory.m 1 x = 0 := by
  change (isNonUnitalDGAlgebra_zero (totalGrading R 𝒞.CohomologyQuiver).piece).toAInfinityAlgebra.m
    1 x = 0
  rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_one_apply, LinearMap.zero_apply]

private theorem cohomologyCategory_m_two (x : Fin 2 → TotalHom R 𝒞.CohomologyQuiver) :
    𝒞.cohomologyCategory.m 2 x = 𝒞.totalCohomologyMul (x 0) (x 1) := by
  change (isNonUnitalDGAlgebra_zero (totalGrading R 𝒞.CohomologyQuiver).piece).toAInfinityAlgebra.m
    2 x = 𝒞.totalCohomologyMul (x 0) (x 1)
  rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply, cohomologyMul_eq_totalCohomologyMul]

/-- Simp normal form for the vanishing of higher operations in `𝒞.cohomologyCategory`. -/
@[simp]
theorem cohomologyCategory_m_add_three (n : ℕ) :
    𝒞.cohomologyCategory.m (n + 3) = 0 := by
  change (isNonUnitalDGAlgebra_zero (totalGrading R 𝒞.CohomologyQuiver).piece).toAInfinityAlgebra.m
    (n + 3) = 0
  exact IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_add_three _ n

end TotalCohomologyAlgebra

/-- The Hom differential of `𝒞.cohomologyCategory` vanishes identically. -/
@[simp]
theorem homDifferential_cohomologyCategory (X Y : 𝒞.CohomologyQuiver) :
    𝒞.cohomologyCategory.homDifferential X Y = 0 := by
  ext a
  apply homInclusion_injective X Y
  rw [homInclusion_homDifferential, AInfinityAlgebra.differential_apply,
    cohomologyCategory_m_one, LinearMap.zero_apply, map_zero]

/-- The strict cohomology `A∞` category `𝒞.cohomologyCategory` is minimal. -/
@[simp]
theorem isMinimal_cohomologyCategory : 𝒞.cohomologyCategory.IsMinimal :=
  (𝒞.cohomologyCategory.isMinimal_iff_homDifferential_eq_zero).2
    𝒞.homDifferential_cohomologyCategory

/-- Binary composition in `𝒞.cohomologyCategory` on cohomology classes is induced by `𝒞.comp`:
`[g] ∘ [f] = [g ∘ f]`. -/
@[simp]
theorem cohomologyCategory_comp_cohomologyClass {X Y Z : 𝒞.CohomologyQuiver}
    {g : homModule (R := R) Y.obj Z.obj} {f : homModule (R := R) X.obj Y.obj}
    (hg : g ∈ (𝒞.homAlgebra Y.obj Z.obj).cycles)
    (hf : f ∈ (𝒞.homAlgebra X.obj Y.obj).cycles) :
    𝒞.cohomologyCategory.comp X Y Z ((𝒞.homAlgebra Y.obj Z.obj).cohomologyClass hg)
        ((𝒞.homAlgebra X.obj Y.obj).cohomologyClass hf) =
      (𝒞.homAlgebra X.obj Z.obj).cohomologyClass (𝒞.comp_mem_homAlgebra_cycles hg hf) := by
  apply homInclusion_injective X Z
  rw [homInclusion_comp, cohomologyCategory_m_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, totalCohomologyMul_homInclusion_self,
    homAlgebraCohomologyComp_cohomologyClass]

/-- All operations of arity `n ≥ 3` in `𝒞.cohomologyCategory` vanish. -/
theorem cohomologyCategory_m_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    𝒞.cohomologyCategory.m n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact 𝒞.cohomologyCategory_m_add_three k

/-- All non-binary operations of `𝒞.cohomologyCategory` vanish (`m n = 0` for `n ≠ 2`). -/
theorem cohomologyCategory_m_eq_zero_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    𝒞.cohomologyCategory.m n = 0 := by
  match n with
  | 0 => exact 𝒞.cohomologyCategory.m_zero
  | 1 => exact MultilinearMap.ext 𝒞.cohomologyCategory_m_one
  | 2 => exact absurd rfl hn
  | n + 3 => exact 𝒞.cohomologyCategory_m_add_three n

/-- Any family of cohomological unit representatives `e` of `𝒞` descends to a `StrictUnit` of
`𝒞.cohomologyCategory`. -/
theorem CohomologicalUnits.strictUnit_cohomologyCategory {𝒞 : AInfinityCategory R C}
    {e : ∀ X : C, homModule (R := R) X X} (he : 𝒞.CohomologicalUnits e) :
    𝒞.cohomologyCategory.StrictUnit fun X : 𝒞.CohomologyQuiver ↦
      (𝒞.homAlgebra X.obj X.obj).cohomologyClass
        (𝒞.mem_homAlgebra_cycles.2 (𝒞.mem_homCyclesZero.1 (he.cycle X.obj)).2) where
  degree_zero X := by
    rw [grading_cohomologyQuiver]
    refine (𝒞.homAlgebra X.obj X.obj).cohomologyClass_mem_cohomologyGrading_piece _ ?_
    rw [homAlgebra_grading]
    exact (𝒞.mem_homCyclesZero.1 (he.cycle X.obj)).1
  binary_left X Y a := by
    obtain ⟨f, hf, rfl⟩ := (𝒞.homAlgebra X.obj Y.obj).exists_cohomologyClass_eq a
    rw [cohomologyCategory_comp_cohomologyClass, (𝒞.homAlgebra X.obj Y.obj).cohomologyClass_eq_iff,
      𝒞.homAlgebra_boundaries]
    exact he.left_unit X.obj Y.obj f (𝒞.mem_homAlgebra_cycles.1 hf)
  binary_right X Y a := by
    obtain ⟨f, hf, rfl⟩ := (𝒞.homAlgebra X.obj Y.obj).exists_cohomologyClass_eq a
    rw [cohomologyCategory_comp_cohomologyClass, (𝒞.homAlgebra X.obj Y.obj).cohomologyClass_eq_iff,
      𝒞.homAlgebra_boundaries]
    exact he.right_unit X.obj Y.obj f (𝒞.mem_homAlgebra_cycles.1 hf)
  higher n hn x _ := by
    rw [𝒞.cohomologyCategory_m_eq_zero_of_ne_two hn, zero_apply]

/-- If `𝒞` is cohomologically unital, then `𝒞.cohomologyCategory` is strictly unital. -/
theorem CohomologicallyUnital.strictlyUnital_cohomologyCategory {𝒞 : AInfinityCategory R C}
    (h𝒞 : 𝒞.CohomologicallyUnital) : 𝒞.cohomologyCategory.StrictlyUnital := by
  obtain ⟨e, he⟩ := 𝒞.cohomologicallyUnital_iff.1 h𝒞
  exact ⟨_, he.strictUnit_cohomologyCategory⟩

end CohomologyCategory

end AInfinityCategory

/-! ### Part 3: Functoriality `AInfinityFunctor.mapCohomologyCategory` -/

namespace AInfinityFunctor

section MapCohomologyCategory

variable {R : Type w} [CommRing R] {B : Type u₀} {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₀, v₀, w} R B] [GradedLinearQuiver.{u₁, v₁, w} R C]
  [GradedLinearQuiver.{u₂, v₂, w} R D]
  {𝒜 : AInfinityCategory R B} {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}

/-- The graded linear map on Hom cohomology modules `(ℬ.homAlgebra X Y).Cohomology ⟶
(𝒞.homAlgebra (ℱ.obj X) (ℱ.obj Y)).Cohomology` induced by `ℱ.map X Y`. -/
private noncomputable def homAlgebraCohomologyMap (ℱ : AInfinityFunctor ℬ 𝒞)
    (X Y : ℬ.CohomologyQuiver) :
    homModule (R := R) X Y →ₗ[R]
      homModule (R := R) (⟨ℱ.obj X.obj⟩ : 𝒞.CohomologyQuiver) ⟨ℱ.obj Y.obj⟩ :=
  (𝒞.homAlgebraCohomologyEquiv (ℱ.obj X.obj) (ℱ.obj Y.obj)).symm.toLinearMap ∘ₗ
    ℱ.homCohomologyMap X.obj Y.obj ∘ₗ
      (ℬ.homAlgebraCohomologyEquiv X.obj Y.obj).toLinearMap

private theorem homAlgebraCohomologyMap_cohomologyClass (ℱ : AInfinityFunctor ℬ 𝒞)
    {X Y : ℬ.CohomologyQuiver} {f : homModule (R := R) X.obj Y.obj}
    (hf : f ∈ (ℬ.homAlgebra X.obj Y.obj).cycles) :
    homAlgebraCohomologyMap ℱ X Y ((ℬ.homAlgebra X.obj Y.obj).cohomologyClass hf) =
      (𝒞.homAlgebra (ℱ.obj X.obj) (ℱ.obj Y.obj)).cohomologyClass
        (𝒞.mem_homAlgebra_cycles.2
          (ℱ.homDifferential_map_eq_zero (ℬ.mem_homAlgebra_cycles.1 hf))) := by
  apply (𝒞.homAlgebraCohomologyEquiv (ℱ.obj X.obj) (ℱ.obj Y.obj)).injective
  change 𝒞.homAlgebraCohomologyEquiv (ℱ.obj X.obj) (ℱ.obj Y.obj)
      ((𝒞.homAlgebraCohomologyEquiv (ℱ.obj X.obj) (ℱ.obj Y.obj)).symm
        (ℱ.homCohomologyMap X.obj Y.obj
          (ℬ.homAlgebraCohomologyEquiv X.obj Y.obj
            ((ℬ.homAlgebra X.obj Y.obj).cohomologyClass hf)))) = _
  rw [LinearEquiv.apply_symm_apply, ℬ.homAlgebraCohomologyEquiv_cohomologyClass,
    homCohomologyMap_mk, 𝒞.homAlgebraCohomologyEquiv_cohomologyClass]

private theorem homAlgebraCohomologyMap_mem (ℱ : AInfinityFunctor ℬ 𝒞)
    (X Y : ℬ.CohomologyQuiver) {p : ℤ} {a : homModule (R := R) X Y}
    (ha : a ∈ (grading (R := R) X Y).piece p) :
    homAlgebraCohomologyMap ℱ X Y a ∈
      (grading (R := R) (⟨ℱ.obj X.obj⟩ : 𝒞.CohomologyQuiver) ⟨ℱ.obj Y.obj⟩).piece p := by
  rw [AInfinityCategory.grading_cohomologyQuiver] at ha ⊢
  obtain ⟨f, hf, hfp, rfl⟩ := (ℬ.homAlgebra X.obj Y.obj).mem_cohomologyGrading_piece_iff.1 ha
  rw [AInfinityCategory.homAlgebra_grading] at hfp
  rw [homAlgebraCohomologyMap_cohomologyClass]
  refine (𝒞.homAlgebra (ℱ.obj X.obj) (ℱ.obj Y.obj)).cohomologyClass_mem_cohomologyGrading_piece
    _ ?_
  rw [AInfinityCategory.homAlgebra_grading]
  exact ℱ.map_mem X.obj Y.obj hfp

private theorem homAlgebraCohomologyMap_comp (ℱ : AInfinityFunctor ℬ 𝒞)
    (X Y Z : ℬ.CohomologyQuiver) (g : homModule (R := R) Y Z) (f : homModule (R := R) X Y) :
    homAlgebraCohomologyMap ℱ X Z (ℬ.cohomologyCategory.comp X Y Z g f) =
      𝒞.cohomologyCategory.comp ⟨ℱ.obj X.obj⟩ ⟨ℱ.obj Y.obj⟩ ⟨ℱ.obj Z.obj⟩
        (homAlgebraCohomologyMap ℱ Y Z g) (homAlgebraCohomologyMap ℱ X Y f) := by
  obtain ⟨g₀, hg₀, rfl⟩ := (ℬ.homAlgebra Y.obj Z.obj).exists_cohomologyClass_eq g
  obtain ⟨f₀, hf₀, rfl⟩ := (ℬ.homAlgebra X.obj Y.obj).exists_cohomologyClass_eq f
  rw [AInfinityCategory.cohomologyCategory_comp_cohomologyClass,
    homAlgebraCohomologyMap_cohomologyClass, homAlgebraCohomologyMap_cohomologyClass,
    homAlgebraCohomologyMap_cohomologyClass,
    AInfinityCategory.cohomologyCategory_comp_cohomologyClass,
    (𝒞.homAlgebra (ℱ.obj X.obj) (ℱ.obj Z.obj)).cohomologyClass_eq_iff,
    𝒞.homAlgebra_boundaries]
  exact ℱ.map_comp_sub_comp_mem_range (ℬ.mem_homAlgebra_cycles.1 hg₀)
    (ℬ.mem_homAlgebra_cycles.1 hf₀)

/-- **Covariant functoriality on strict cohomology categories**: every `A∞` functor `ℱ : ℬ ⟶ 𝒞`
induces a strict `A∞` functor `ℱ.mapCohomologyCategory : ℬ.cohomologyCategory ⟶
𝒞.cohomologyCategory` sending `⟨X⟩ ↦ ⟨ℱ.obj X⟩` and `[f] ↦ [ℱ.map X Y f]`. -/
noncomputable def mapCohomologyCategory (ℱ : AInfinityFunctor ℬ 𝒞) :
    AInfinityStrictFunctor ℬ.cohomologyCategory 𝒞.cohomologyCategory :=
  AInfinityStrictFunctor.ofHomDifferentialComp
    (fun _ hn ↦ ℬ.cohomologyCategory_m_of_three_le hn)
    (fun _ hn ↦ 𝒞.cohomologyCategory_m_of_three_le hn)
    (fun X ↦ ⟨ℱ.obj X.obj⟩)
    (fun X Y ↦ homAlgebraCohomologyMap ℱ X Y)
    (fun X Y {_ _} ha ↦ homAlgebraCohomologyMap_mem ℱ X Y ha)
    (fun X Y a ↦ by simp)
    (fun X Y Z g f ↦ homAlgebraCohomologyMap_comp ℱ X Y Z g f)

/-- Object map of `ℱ.mapCohomologyCategory`. -/
@[simp]
theorem mapCohomologyCategory_obj (ℱ : AInfinityFunctor ℬ 𝒞) (X : ℬ.CohomologyQuiver) :
    ℱ.mapCohomologyCategory.obj X = ⟨ℱ.obj X.obj⟩ :=
  (rfl)

/-- `ℱ.mapCohomologyCategory` acts on cohomology classes by `[f] ↦ [ℱ.map X Y f]`, expressed in
the total Hom module of `𝒞.CohomologyQuiver`. -/
@[simp]
theorem homInclusion_mapCohomologyCategory_map_cohomologyClass (ℱ : AInfinityFunctor ℬ 𝒞)
    {X Y : ℬ.CohomologyQuiver} {f : homModule (R := R) X.obj Y.obj}
    (hf : f ∈ (ℬ.homAlgebra X.obj Y.obj).cycles) :
    homInclusion (ℱ.mapCohomologyCategory.obj X) (ℱ.mapCohomologyCategory.obj Y)
        (ℱ.mapCohomologyCategory.map X Y ((ℬ.homAlgebra X.obj Y.obj).cohomologyClass hf)) =
      homInclusion (R := R) (C := 𝒞.CohomologyQuiver) ⟨ℱ.obj X.obj⟩ ⟨ℱ.obj Y.obj⟩
        ((𝒞.homAlgebra (ℱ.obj X.obj) (ℱ.obj Y.obj)).cohomologyClass
          (𝒞.mem_homAlgebra_cycles.2
            (ℱ.homDifferential_map_eq_zero (ℬ.mem_homAlgebra_cycles.1 hf)))) :=
  congrArg (homInclusion (R := R) (C := 𝒞.CohomologyQuiver) ⟨ℱ.obj X.obj⟩ ⟨ℱ.obj Y.obj⟩)
    (homAlgebraCohomologyMap_cohomologyClass ℱ hf)

/-- Passage to strict cohomology categories preserves identity functors. -/
@[simp]
theorem mapCohomologyCategory_id (ℬ : AInfinityCategory R C) :
    (AInfinityFunctor.id ℬ).mapCohomologyCategory =
      AInfinityStrictFunctor.id ℬ.cohomologyCategory := by
  have hobj_eq : (AInfinityFunctor.id ℬ).mapCohomologyCategory.obj =
      (AInfinityStrictFunctor.id ℬ.cohomologyCategory).obj := by
    funext X; rw [mapCohomologyCategory_obj, AInfinityStrictFunctor.id_obj]; rfl
  refine AInfinityStrictFunctor.ext_of_obj_eq hobj_eq fun X Y a ↦ ?_
  apply homInclusion_injective (R := R) (C := ℬ.CohomologyQuiver) X Y
  have hpt : ∀ (G₁ G₂ : ℬ.CohomologyQuiver → ℬ.CohomologyQuiver) (hG : G₁ = G₂)
      (m : homModule (R := R) (G₁ X) (G₁ Y)),
      homInclusion (G₂ X) (G₂ Y) (hG ▸ m) = homInclusion (G₁ X) (G₁ Y) m := by
    intro G₁ G₂ hG m; cases hG; rfl
  change homInclusion ((AInfinityStrictFunctor.id ℬ.cohomologyCategory).obj X)
      ((AInfinityStrictFunctor.id ℬ.cohomologyCategory).obj Y)
      (hobj_eq ▸ (AInfinityFunctor.id ℬ).mapCohomologyCategory.map X Y a) =
    homInclusion X Y a
  rw [hpt _ _ hobj_eq ((AInfinityFunctor.id ℬ).mapCohomologyCategory.map X Y a)]
  obtain ⟨f, hf, rfl⟩ := (ℬ.homAlgebra X.obj Y.obj).exists_cohomologyClass_eq a
  rw [homInclusion_mapCohomologyCategory_map_cohomologyClass]
  obtain ⟨x₀⟩ := X; obtain ⟨y₀⟩ := Y
  exact congrArg (homInclusion (R := R) (C := ℬ.CohomologyQuiver) ⟨x₀⟩ ⟨y₀⟩)
    ((ℬ.homAlgebra x₀ y₀).cohomologyClass_congr _ _ (id_map_apply ℬ f))

/-- Passage to strict cohomology categories preserves composition of `A∞` functors. -/
@[simp]
theorem mapCohomologyCategory_comp (𝒢 : AInfinityFunctor ℬ 𝒞) (ℱ : AInfinityFunctor 𝒜 ℬ) :
    (𝒢.comp ℱ).mapCohomologyCategory =
      𝒢.mapCohomologyCategory.comp ℱ.mapCohomologyCategory := by
  have hobj_eq : (𝒢.comp ℱ).mapCohomologyCategory.obj =
      (𝒢.mapCohomologyCategory.comp ℱ.mapCohomologyCategory).obj := by
    funext X
    rw [mapCohomologyCategory_obj, AInfinityStrictFunctor.comp_obj,
      mapCohomologyCategory_obj, mapCohomologyCategory_obj]
    rfl
  refine AInfinityStrictFunctor.ext_of_obj_eq hobj_eq fun X Y a ↦ ?_
  apply homInclusion_injective (R := R) (C := 𝒞.CohomologyQuiver)
    ((𝒢.mapCohomologyCategory.comp ℱ.mapCohomologyCategory).obj X)
    ((𝒢.mapCohomologyCategory.comp ℱ.mapCohomologyCategory).obj Y)
  have hpt : ∀ (G₁ G₂ : 𝒜.CohomologyQuiver → 𝒞.CohomologyQuiver) (hG : G₁ = G₂)
      (m : homModule (R := R) (G₁ X) (G₁ Y)),
      homInclusion (G₂ X) (G₂ Y) (hG ▸ m) = homInclusion (G₁ X) (G₁ Y) m := by
    intro G₁ G₂ hG m; cases hG; rfl
  rw [hpt _ _ hobj_eq ((𝒢.comp ℱ).mapCohomologyCategory.map X Y a)]
  obtain ⟨f, hf, rfl⟩ := (𝒜.homAlgebra X.obj Y.obj).exists_cohomologyClass_eq a
  rw [homInclusion_mapCohomologyCategory_map_cohomologyClass]
  have hR_step : homInclusion ((𝒢.mapCohomologyCategory.comp ℱ.mapCohomologyCategory).obj X)
        ((𝒢.mapCohomologyCategory.comp ℱ.mapCohomologyCategory).obj Y)
        ((𝒢.mapCohomologyCategory.comp ℱ.mapCohomologyCategory).map X Y
          ((𝒜.homAlgebra X.obj Y.obj).cohomologyClass hf)) =
      homInclusion (R := R) (C := 𝒞.CohomologyQuiver) ⟨𝒢.obj (ℱ.obj X.obj)⟩ ⟨𝒢.obj (ℱ.obj Y.obj)⟩
        ((𝒞.homAlgebra (𝒢.obj (ℱ.obj X.obj)) (𝒢.obj (ℱ.obj Y.obj))).cohomologyClass
          (𝒞.mem_homAlgebra_cycles.2
            (𝒢.homDifferential_map_eq_zero
              (ℱ.homDifferential_map_eq_zero (𝒜.mem_homAlgebra_cycles.1 hf))))) := by
    change homInclusion
        (𝒢.mapCohomologyCategory.obj (ℱ.mapCohomologyCategory.obj X))
        (𝒢.mapCohomologyCategory.obj (ℱ.mapCohomologyCategory.obj Y))
        (𝒢.mapCohomologyCategory.map (ℱ.mapCohomologyCategory.obj X)
          (ℱ.mapCohomologyCategory.obj Y)
          (ℱ.mapCohomologyCategory.map X Y ((𝒜.homAlgebra X.obj Y.obj).cohomologyClass hf))) = _
    have hℱ_eq := homInclusion_mapCohomologyCategory_map_cohomologyClass ℱ hf
    have hcast_map : ∀ (U₀ V₀ U₁ V₁ : ℬ.CohomologyQuiver) (pU : U₀ = U₁) (pV : V₀ = V₁)
        (m₀ : homModule (R := R) U₀ V₀) (m₁ : homModule (R := R) U₁ V₁),
        homInclusion U₀ V₀ m₀ = homInclusion U₁ V₁ m₁ →
        homInclusion (𝒢.mapCohomologyCategory.obj U₀) (𝒢.mapCohomologyCategory.obj V₀)
          (𝒢.mapCohomologyCategory.map U₀ V₀ m₀) =
        homInclusion (𝒢.mapCohomologyCategory.obj U₁) (𝒢.mapCohomologyCategory.obj V₁)
          (𝒢.mapCohomologyCategory.map U₁ V₁ m₁) := by
      intro U₀ V₀ U₁ V₁ pU pV m₀ m₁ hm
      cases pU; cases pV; rw [homInclusion_injective U₀ V₀ hm]
    rw [hcast_map _ _ ⟨ℱ.obj X.obj⟩ ⟨ℱ.obj Y.obj⟩ (mapCohomologyCategory_obj ℱ X)
      (mapCohomologyCategory_obj ℱ Y) _ _ hℱ_eq]
    exact homInclusion_mapCohomologyCategory_map_cohomologyClass 𝒢 _
  rw [hR_step]
  exact congrArg (homInclusion (R := R) (C := 𝒞.CohomologyQuiver)
    ⟨𝒢.obj (ℱ.obj X.obj)⟩ ⟨𝒢.obj (ℱ.obj Y.obj)⟩)
    ((𝒞.homAlgebra (𝒢.obj (ℱ.obj X.obj)) (𝒢.obj (ℱ.obj Y.obj))).cohomologyClass_congr _ _
      (𝒢.comp_map_apply ℱ f))

/-- If `ℱ : ℬ ⟶ 𝒞` is quasi-fully faithful, then every Hom map of `ℱ.mapCohomologyCategory` is
bijective. -/
theorem IsQuasiFullyFaithful.mapCohomologyCategory_map_bijective {ℱ : AInfinityFunctor ℬ 𝒞}
    (hℱ : ℱ.IsQuasiFullyFaithful) (X Y : ℬ.CohomologyQuiver) :
    Function.Bijective (ℱ.mapCohomologyCategory.map X Y) := by
  change Function.Bijective (homAlgebraCohomologyMap ℱ X Y)
  rw [homAlgebraCohomologyMap, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (𝒞.homAlgebraCohomologyEquiv (ℱ.obj X.obj) (ℱ.obj Y.obj)).symm.bijective.comp
    (((ℱ.isQuasiFullyFaithful_def.1 hℱ) X.obj Y.obj).comp
      (ℬ.homAlgebraCohomologyEquiv X.obj Y.obj).bijective)

/-- If `ℱ : ℬ ⟶ 𝒞` is quasi-fully faithful and bijective on objects, then
`ℱ.mapCohomologyCategory.toAInfinityFunctor` is an `A∞` isomorphism. -/
theorem IsQuasiFullyFaithful.isIso_mapCohomologyCategory {ℱ : AInfinityFunctor ℬ 𝒞}
    (hℱ : ℱ.IsQuasiFullyFaithful) (hobj : Function.Bijective ℱ.obj) :
    ℱ.mapCohomologyCategory.toAInfinityFunctor.IsIso := by
  refine (ℱ.mapCohomologyCategory.isIso_toAInfinityFunctor_iff).2
    ⟨⟨fun X Y h ↦ ?_, fun Y ↦ ?_⟩, hℱ.mapCohomologyCategory_map_bijective⟩
  · rw [mapCohomologyCategory_obj, mapCohomologyCategory_obj] at h
    exact AInfinityCategory.CohomologyQuiver.ext
      (hobj.1 (congrArg AInfinityCategory.CohomologyQuiver.obj h))
  · obtain ⟨X, hX⟩ := hobj.2 Y.obj
    refine ⟨⟨X⟩, ?_⟩
    rw [mapCohomologyCategory_obj]
    exact AInfinityCategory.CohomologyQuiver.ext hX

end MapCohomologyCategory

end AInfinityFunctor

section MinimalityWitness

/-- Over any nontrivial commutative ring `R`, there exist `A∞` categories `𝒞₁` and `𝒞₂` over `R`
with nontrivial morphism modules such that `𝒞₁` is minimal while `𝒞₂` is not minimal. -/
theorem AInfinityCategory.exists_isMinimal_and_not_isMinimal_nontrivial
    (R : Type w) [CommRing R] [Nontrivial R] :
    ∃ (C₁ C₂ : Type) (_ : GradedLinearQuiver.{0, w, w} R C₁)
      (_ : GradedLinearQuiver.{0, w, w} R C₂)
      (𝒞₁ : AInfinityCategory R C₁) (𝒞₂ : AInfinityCategory R C₂),
      (∃ X : C₁, Nontrivial (homModule (R := R) X X)) ∧
      (∃ Y : C₂, Nontrivial (homModule (R := R) Y Y)) ∧
      𝒞₁.IsMinimal ∧ ¬ 𝒞₂.IsMinimal := by
  let 𝒜₁ : AInfinityAlgebra R R :=
    (isDGAlgebra_trivialGrading R).toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  let 𝒜₂ : AInfinityAlgebra R (R × R) := AInfinityAlgebra.acyclicTwoTerm R
  let 𝒞₁ := AInfinitySingleObj.aInfinityCategory 𝒜₁
  let 𝒞₂ := AInfinitySingleObj.aInfinityCategory 𝒜₂
  refine ⟨AInfinitySingleObj 𝒜₁, AInfinitySingleObj 𝒜₂, inferInstance, inferInstance, 𝒞₁, 𝒞₂,
    ⟨AInfinitySingleObj.star 𝒜₁, inferInstanceAs (Nontrivial R)⟩,
    ⟨AInfinitySingleObj.star 𝒜₂, inferInstanceAs (Nontrivial (R × R))⟩, ?_, ?_⟩
  · rw [AInfinitySingleObj.isMinimal_aInfinityCategory_iff,
      AInfinityAlgebra.isMinimal_iff_m_one_eq_zero]
    intro x
    simp [𝒜₁]
  · intro hmin
    have hdiff := AInfinityCategory.IsMinimal.homDifferential_apply_eq_zero hmin
      (AInfinitySingleObj.star 𝒜₂) (AInfinitySingleObj.star 𝒜₂) ((1 : R), (0 : R))
    rw [AInfinitySingleObj.homDifferential_aInfinityCategory,
      AInfinityAlgebra.acyclicTwoTerm_m_one] at hdiff
    exact one_ne_zero (congrArg Prod.snd hdiff)

end MinimalityWitness

end TauCeti
