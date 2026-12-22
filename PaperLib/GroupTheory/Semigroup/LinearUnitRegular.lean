/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import PaperLib.GroupTheory.Semigroup.UnitRegular
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Kernel Transversals, Linear Unit-Regularity, and Clifford–Preston Criteria

This module extends `PaperLib.GroupTheory.Semigroup.UnitRegular` with kernel-transversal and
linear-endomorphism infrastructure for restriction semigroups and unit-regular linear maps:

1. **Kernel transversals and linear complements (`Setoid`)**: existence of transversals,
   characterization of kernel transversals via `Set.InjOn` and `Set.range`, the induced bijection
   onto `Set.range f`, and equivalence with linear complements of `LinearMap.ker f`.
2. **Homomorphic closure of unions of groups and regular subsemigroups (`Semigroup`)**: surjective
   homomorphic preservation of `Semigroup.IsUnionOfGroups`, subgroup characterization of nonempty
   regular subsemigroups of groups, and automatic bijectivity of regular subsemigroups of
   surjective transformations or surjective linear endomorphisms.
3. **Clifford–Preston subgroup criterion in `(Function.End X)ᵐᵒᵖ`**: equivalence of `MemSubgroup`,
   `Set.range α` being a kernel transversal, and `Set.BijOn α (Set.range α) (Set.range α)`.
4. **Ehrlich's unit-regularity theorem for linear endomorphisms**: characterization of unit-regular
   elements in `(Module.End K V)ᵐᵒᵖ` by `Module.rank K (LinearMap.ker f) =
   Module.rank K (V ⧸ LinearMap.range f)` and unit-regularity of `(Module.End K V)ᵐᵒᵖ` by
   `FiniteDimensional K V`, together with concrete examples on `Fin 2 → ℝ` and `ℕ →₀ ℝ`.

## Main definitions

* `Setoid.IsTransversal.equivRange`: canonical bijection `T ≃ Set.range f` obtained by
  restricting `f : X → Y` to a transversal `T` of `Setoid.ker f`.

## Main results

* `Setoid.exists_isTransversal`, `Setoid.isTransversal_ker_iff`,
  `Setoid.isTransversal_ker_eq_univ_of_injective`, `Setoid.isTransversal_ker_coe_iff_isCompl`:
  existence, injectivity/image characterization, and linear-complement equivalence for kernel
  transversals.
* `Semigroup.IsUnionOfGroups.of_surjective`, `Semigroup.IsRegularSubsemigroup.inv_mem`,
  `Semigroup.IsRegularSubsemigroup.one_mem`, `Semigroup.isRegularSubsemigroup_iff_exists_subgroup`,
  `Semigroup.isUnit_of_mem_isRegularSubsemigroup_endOp_of_surjective`,
  `Semigroup.isUnit_of_mem_isRegularSubsemigroup_moduleEndOp_of_surjective`:
  homomorphic closure of unions of groups and subgroup/unit criteria for regular subsemigroups.
* `Semigroup.memSubgroup_endOp_iff_isTransversal_range`,
  `Semigroup.memSubgroup_endOp_iff_bijOn_range`: Clifford–Preston subgroup criterion in
  `(Function.End X)ᵐᵒᵖ`.
* `Semigroup.isUnitRegularElem_moduleEndOp_iff_rank_ker_eq_rank_quot`,
  `Semigroup.exists_injective_not_surjective_moduleEnd`,
  `Semigroup.isUnitRegular_moduleEndOp_iff_finiteDimensional`: Ehrlich's nullity-corank criterion
  and finite-dimensionality characterization of unit-regularity in `(Module.End K V)ᵐᵒᵖ`.
* `Semigroup.isUnitRegular_moduleEndOp_fin2`,
  `Semigroup.exists_not_isUnit_isUnitRegularElem_moduleEndOp_fin2`,
  `Semigroup.not_isUnitRegularElem_moduleEndOp_finsuppShift`,
  `Semigroup.not_isUnitRegular_moduleEndOp_finsupp`: concrete linear examples on `Fin 2 → ℝ` and
  `ℕ →₀ ℝ`.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Chapters 2 and 4, ISBN 0-19-851194-9 (following A. H. Clifford and G. B. Preston,
  *The Algebraic Theory of Semigroups, Vol. I*, AMS, 1961).
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics 189,
  Chapter 1, Sections 1--2, doi:10.1007/978-1-4612-0525-8 (following G. Ehrlich, *Units and
  one-sided units in regular rings*, Trans. Amer. Math. Soc. 216 (1976), 81--90).
* Mosarof Sarkar, Shubh N. Singh, *Semigroups of (linear) transformations whose restrictions
  belong to a given semigroup*, arXiv:2303.03861 (2023) (source licensed under CC BY 4.0).

## Tags

semigroup, unit-regular, Ehrlich criterion, Clifford-Preston, kernel transversal, transformation
monoid
-/

public section

/-! ### 1. Kernel Transversals and Linear Complements -/

namespace Setoid

section KernelTransversal

/-- Every equivalence relation `r : Setoid X` admits a transversal `T : Set X`. -/
theorem exists_isTransversal {X : Type*} (r : Setoid X) : ∃ T : Set X, r.IsTransversal T :=
  ⟨Set.range (Quotient.out : Quotient r → X), isTransversal_range_out r⟩

/-- A subset `T : Set X` is a transversal of `Setoid.ker f` iff `f` is injective on `T` and
`f '' T = Set.range f`. -/
theorem isTransversal_ker_iff {X Y : Type*} {f : X → Y} {T : Set X} :
    (Setoid.ker f).IsTransversal T ↔ Set.InjOn f T ∧ f '' T = Set.range f := by
  rw [isTransversal_iff_existsUnique_rel]
  refine ⟨fun hT ↦ ⟨fun t₁ ht₁ t₂ ht₂ hfeq ↦ ?_, Set.Subset.antisymm (Set.image_subset_range f T)
      ?_⟩, fun ⟨hinj, himg⟩ y ↦ ?_⟩
  · obtain ⟨t, -, huniq⟩ := hT t₂
    have h1 : t₁ = t := huniq t₁ ⟨hfeq, ht₁⟩
    have h2 : t₂ = t := huniq t₂ ⟨rfl, ht₂⟩
    exact h1.trans h2.symm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, ⟨hxy, hxT⟩, -⟩ := hT y
    exact ⟨x, hxT, hxy⟩
  · have hy : f y ∈ f '' T := himg.symm ▸ ⟨y, rfl⟩
    obtain ⟨x, hxT, hfx⟩ := hy
    exact ⟨x, ⟨hfx, hxT⟩, fun z ⟨hzy, hzT⟩ ↦ hinj hzT hxT (hzy.trans hfx.symm)⟩

/-- If `f : X → Y` is injective, then the only transversal of `Setoid.ker f` is `Set.univ`. -/
theorem isTransversal_ker_eq_univ_of_injective {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) {T : Set X} (hT : (Setoid.ker f).IsTransversal T) :
    T = Set.univ := by
  rw [isTransversal_iff_existsUnique_rel] at hT
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨t, ⟨htf, htT⟩, -⟩ := hT x
  exact hf htf ▸ htT

/-- Restriction of `f : X → Y` to a transversal `T` of `Setoid.ker f` yields a bijection
`T ≃ Set.range f`. -/
@[expose] noncomputable def IsTransversal.equivRange {X Y : Type*} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) : T ≃ Set.range f :=
  Equiv.ofBijective (fun t : T ↦ (⟨f t.val, ⟨t.val, rfl⟩⟩ : Set.range f)) <| by
    have ⟨hinj, himg⟩ := isTransversal_ker_iff.mp hT
    refine ⟨fun t₁ t₂ h ↦ Subtype.ext (hinj t₁.property t₂.property
        (congrArg Subtype.val h)), fun y ↦ ?_⟩
    have hy : y.val ∈ f '' T := himg.symm ▸ y.property
    obtain ⟨t, htT, hft⟩ := hy
    exact ⟨⟨t, htT⟩, Subtype.ext hft⟩

/-- Definitional characterization of `Setoid.IsTransversal.equivRange` on underlying values. -/
lemma IsTransversal.equivRange_def {X Y : Type*} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) :
    (fun t : T ↦ (hT.equivRange t : Y)) = fun t : T ↦ f t.val := rfl

/-- Forward evaluation of `Setoid.IsTransversal.equivRange`. -/
@[simp, grind =] theorem IsTransversal.equivRange_apply {X Y : Type*} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) (t : T) :
    (hT.equivRange t : Y) = f t.val := rfl

/-- Inverse evaluation of `Setoid.IsTransversal.equivRange` under `f`. -/
theorem IsTransversal.apply_equivRange_symm {X Y : Type*} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) (y : Set.range f) :
    f (hT.equivRange.symm y).val = y.val :=
  congrArg Subtype.val (hT.equivRange.apply_symm_apply y)

/-- Inverse evaluation of `Setoid.IsTransversal.equivRange` on a point of `T`. -/
@[simp, grind =] theorem IsTransversal.equivRange_symm_apply {X Y : Type*} {f : X → Y}
    {T : Set X} (hT : (Setoid.ker f).IsTransversal T) {x : X} (hx : x ∈ T)
    (hfx : f x ∈ Set.range f) :
    hT.equivRange.symm ⟨f x, hfx⟩ = ⟨x, hx⟩ :=
  hT.equivRange.symm_apply_apply ⟨x, hx⟩

/-- For a linear map `f : V →ₗ[K] W` over a ring `K` and a submodule `U : Submodule K V`,
`(U : Set V)` is a transversal of `Setoid.ker f` iff `U` is a complement of
`LinearMap.ker f`. -/
theorem isTransversal_ker_coe_iff_isCompl {K V W : Type*} [Ring K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] W} {U : Submodule K V} :
    (Setoid.ker f).IsTransversal (U : Set V) ↔ IsCompl (LinearMap.ker f) U := by
  rw [isTransversal_ker_iff, isCompl_iff]
  refine ⟨fun ⟨hinj, himg⟩ ↦ ⟨?_, ?_⟩, fun ⟨hdisj, hcodisj⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hvker, hvU⟩
    exact hinj hvU U.zero_mem ((LinearMap.mem_ker.mp hvker).trans (map_zero f).symm)
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    have hfv : f v ∈ f '' (U : Set V) := himg.symm ▸ ⟨v, rfl⟩
    obtain ⟨u, huU, hfu⟩ := hfv
    have hsub : v - u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hfu, sub_self]
    exact sub_add_cancel v u ▸ Submodule.add_mem_sup hsub huU
  · intro u₁ hu₁ u₂ hu₂ hfeq
    have hker : u₁ - u₂ ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hfeq, sub_self]
    have hsub : u₁ - u₂ ∈ LinearMap.ker f ⊓ U := ⟨hker, U.sub_mem hu₁ hu₂⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  · refine Set.Subset.antisymm (Set.image_subset_range f (U : Set V)) ?_
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ LinearMap.ker f ⊔ U := by
      rw [codisjoint_iff.mp hcodisj]; exact Submodule.mem_top
    obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨u, hu, by rw [map_add, LinearMap.mem_ker.mp hk, zero_add]⟩

end KernelTransversal

end Setoid

/-! ### 2. Unions of Groups and Regular Subsemigroups -/

namespace Semigroup

section UnionOfGroupsAndRegularSubsemigroups

/-- **Homomorphic image closure of unions of groups**: every surjective multiplicative homomorphic
image of a union of groups is a union of groups. -/
theorem IsUnionOfGroups.of_surjective {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : IsUnionOfGroups S) (f : S →ₙ* T) (hf : Function.Surjective f) :
    IsUnionOfGroups T := fun b ↦ by
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨G, hG, haG⟩ := hS a
  exact ⟨f '' G, hG.image f, ⟨a, haG, rfl⟩⟩

/-- Every regular subsemigroup of a group `G` is closed under inversion. -/
theorem IsRegularSubsemigroup.inv_mem {G : Type*} [Group G] {S : Subsemigroup G}
    (hS : IsRegularSubsemigroup S) {a : G} (ha : a ∈ S) : a⁻¹ ∈ S := by
  obtain ⟨x, hxS, haxa⟩ := isRegularSubsemigroup_iff.mp hS a ha
  have hx_eq : x = a⁻¹ := by
    have h1 : x * a = 1 := mul_left_cancel (show a * (x * a) = a * 1 by
      rw [← mul_assoc, haxa, mul_one])
    exact eq_inv_of_mul_eq_one_left h1
  exact hx_eq ▸ hxS

/-- Every nonempty regular subsemigroup of a group `G` contains `1`. -/
theorem IsRegularSubsemigroup.one_mem {G : Type*} [Group G] {S : Subsemigroup G}
    (hS : IsRegularSubsemigroup S) (hne : (S : Set G).Nonempty) : (1 : G) ∈ S := by
  obtain ⟨a, ha⟩ := hne
  exact mul_inv_cancel a ▸ S.mul_mem ha (hS.inv_mem ha)

/-- A nonempty subsemigroup of a group `G` is regular iff it is the underlying subsemigroup of a
subgroup of `G`. -/
theorem isRegularSubsemigroup_iff_exists_subgroup {G : Type*} [Group G] {S : Subsemigroup G}
    (hne : (S : Set G).Nonempty) :
    IsRegularSubsemigroup S ↔ ∃ H : Subgroup G, H.toSubmonoid.toSubsemigroup = S := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · refine ⟨{ carrier := S
              mul_mem' := S.mul_mem'
              one_mem' := hS.one_mem hne
              inv_mem' := fun ha ↦ hS.inv_mem ha }, rfl⟩
  · rintro ⟨H, rfl⟩
    exact H.isRegularSubsemigroup

private lemma bijective_of_comp_self_of_surjective {X : Type*} {f g : X → X}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfgf : ∀ x, f (g (f x)) = f x) : Function.Bijective f := by
  have hfg : Function.LeftInverse f g := fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact hfgf x
  refine ⟨fun x₁ x₂ hfx ↦ ?_, hf⟩
  obtain ⟨y₁, rfl⟩ := hg x₁
  obtain ⟨y₂, rfl⟩ := hg x₂
  have hy : y₁ = y₂ := by rw [← hfg y₁, hfx, hfg y₂]
  rw [hy]

/-- If `S : Subsemigroup (Function.End X)ᵐᵒᵖ` is regular and every element of `S` is surjective,
then every element of `S` is a unit (bijective). -/
theorem isUnit_of_mem_isRegularSubsemigroup_endOp_of_surjective {X : Type*}
    {S : Subsemigroup (Function.End X)ᵐᵒᵖ} (hS : IsRegularSubsemigroup S)
    (hsurj : ∀ f ∈ S, Function.Surjective f.unop) {f : (Function.End X)ᵐᵒᵖ} (hf : f ∈ S) :
    IsUnit f := by
  obtain ⟨g, hgS, hfgf⟩ := isRegularSubsemigroup_iff.mp hS f hf
  rw [← MulOpposite.op_unop f, isUnit_endOp_iff_bijective]
  exact bijective_of_comp_self_of_surjective (hsurj f hf) (hsurj g hgS) fun x ↦
    congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) hfgf

/-- If `S : Subsemigroup (Module.End K V)ᵐᵒᵖ` is regular and every element of `S` is surjective,
then every element of `S` is a unit (bijective). -/
theorem isUnit_of_mem_isRegularSubsemigroup_moduleEndOp_of_surjective {K V : Type*}
    [Semiring K] [AddCommMonoid V] [Module K V]
    {S : Subsemigroup (Module.End K V)ᵐᵒᵖ} (hS : IsRegularSubsemigroup S)
    (hsurj : ∀ f ∈ S, Function.Surjective f.unop) {f : (Module.End K V)ᵐᵒᵖ} (hf : f ∈ S) :
    IsUnit f := by
  obtain ⟨g, hgS, hfgf⟩ := isRegularSubsemigroup_iff.mp hS f hf
  have hbij : Function.Bijective f.unop :=
    bijective_of_comp_self_of_surjective (hsurj f hf) (hsurj g hgS) fun x ↦
      congrArg (fun γ : (Module.End K V)ᵐᵒᵖ ↦ γ.unop x) hfgf
  let e : V ≃ₗ[K] V := LinearEquiv.ofBijective f.unop hbij
  refine ⟨⟨f, MulOpposite.op e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · exact MulOpposite.unop_injective (LinearMap.ext fun x ↦ e.symm_apply_apply x)
  · exact MulOpposite.unop_injective (LinearMap.ext fun x ↦ e.apply_symm_apply x)

end UnionOfGroupsAndRegularSubsemigroups

/-! ### 3. Clifford–Preston Subgroup Criterion in `(Function.End X)ᵐᵒᵖ` -/

section CliffordPrestonSubgroup

/-- **Clifford–Preston subgroup criterion**: a transformation `MulOpposite.op α` belongs to a
subgroup of `(Function.End X)ᵐᵒᵖ` iff `Set.range α` is a transversal of `Setoid.ker α`. -/
theorem memSubgroup_endOp_iff_isTransversal_range {X : Type*} {α : Function.End X} :
    MemSubgroup (MulOpposite.op α) ↔ (Setoid.ker α).IsTransversal (Set.range α) := by
  rw [memSubgroup_iff_exists_idempotent_greenH]
  refine ⟨?_, fun hT ↦ ?_⟩
  · rintro ⟨e, hH, he⟩
    rw [← MulOpposite.op_unop e] at hH
    have hHr := endOp_greenH_iff.mp hH
    have hid : ∀ x : X, e.unop (e.unop x) = e.unop x := fun x ↦
      congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) he.eq
    rw [hHr.1, hHr.2, Setoid.isTransversal_iff_existsUnique_rel]
    intro y
    refine ⟨e.unop y, ⟨hid y, ⟨y, rfl⟩⟩, ?_⟩
    rintro t ⟨hxy, ⟨z, rfl⟩⟩
    change e.unop (e.unop z) = e.unop y at hxy
    rw [hid z] at hxy
    exact hxy
  · let e : Set.range α ≃ Set.range α := hT.equivRange
    let ε : Function.End X := fun x ↦ (e.symm ⟨α x, ⟨x, rfl⟩⟩).val
    have hαε : ∀ x : X, α (ε x) = α x := fun x ↦
      hT.apply_equivRange_symm ⟨α x, ⟨x, rfl⟩⟩
    have hε_idem : IsIdempotentElem (MulOpposite.op ε) :=
      MulOpposite.unop_injective (funext fun x ↦ by
        change ε (ε x) = ε x
        have hsub : (⟨α (ε x), ⟨ε x, rfl⟩⟩ : Set.range α) = ⟨α x, ⟨x, rfl⟩⟩ :=
          Subtype.ext (hαε x)
        exact congrArg (fun z : Set.range α ↦ (e.symm z).val) hsub)
    refine ⟨MulOpposite.op ε, endOp_greenH_iff.mpr ⟨?_, ?_⟩, hε_idem⟩
    · ext y
      refine ⟨fun hy ↦ ⟨y, ?_⟩, fun ⟨x, hx⟩ ↦ hx ▸ (e.symm ⟨α x, ⟨x, rfl⟩⟩).property⟩
      exact congrArg Subtype.val (hT.equivRange_symm_apply hy ⟨y, rfl⟩)
    · ext x y
      change α x = α y ↔ ε x = ε y
      refine ⟨fun hxy ↦ ?_, fun hεxy ↦ by rw [← hαε x, hεxy, hαε y]⟩
      have hsub : (⟨α x, ⟨x, rfl⟩⟩ : Set.range α) = ⟨α y, ⟨y, rfl⟩⟩ := Subtype.ext hxy
      exact congrArg (fun z : Set.range α ↦ (e.symm z).val) hsub

/-- A transformation `MulOpposite.op α` belongs to a subgroup of `(Function.End X)ᵐᵒᵖ` iff `α`
maps `Set.range α` bijectively onto itself. -/
theorem memSubgroup_endOp_iff_bijOn_range {X : Type*} {α : Function.End X} :
    MemSubgroup (MulOpposite.op α) ↔ Set.BijOn α (Set.range α) (Set.range α) := by
  rw [memSubgroup_endOp_iff_isTransversal_range, Setoid.isTransversal_ker_iff (f := α)]
  refine ⟨fun ⟨hinj, himg⟩ ↦ ⟨fun _ _ ↦ ⟨_, rfl⟩, hinj, himg.symm.subset⟩, fun hbij ↦ ?_⟩
  exact ⟨hbij.injOn, Set.Subset.antisymm (Set.image_subset_range α (Set.range α)) hbij.surjOn⟩

end CliffordPrestonSubgroup

/-! ### 4. Ehrlich's Unit-Regularity Criterion in `(Module.End K V)ᵐᵒᵖ` -/

section LinearUnitRegular

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma isCompl_ker_map_range {f : Module.End K V} (e : V ≃ₗ[K] V)
    (hpt : ∀ x : V, f (e (f x)) = f x) :
    IsCompl (LinearMap.ker f) ((LinearMap.range f).map e.toLinearMap) := by
  rw [← Setoid.isTransversal_ker_coe_iff_isCompl, Setoid.isTransversal_ker_iff (f := f)]
  refine ⟨?_, Set.Subset.antisymm (Set.image_subset_range f _) ?_⟩
  · rintro _ ⟨_, ⟨x₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, rfl⟩, rfl⟩ hfeq
    change f (e (f x₁)) = f (e (f x₂)) at hfeq
    rw [hpt x₁, hpt x₂] at hfeq
    exact congrArg e hfeq
  · rintro _ ⟨x, rfl⟩
    exact ⟨e (f x), ⟨f x, ⟨x, rfl⟩, rfl⟩, hpt x⟩

private lemma bijective_domRestrict_codRestrict_of_isCompl {f : Module.End K V}
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker f) C) :
    Function.Bijective
      ((f.domRestrict C).codRestrict (LinearMap.range f) fun x ↦ ⟨x.val, rfl⟩) := by
  have hT : (Setoid.ker f).IsTransversal (C : Set V) :=
    Setoid.isTransversal_ker_coe_iff_isCompl.mpr hC
  have ⟨hinj, himg⟩ := (Setoid.isTransversal_ker_iff (f := f)).mp hT
  refine ⟨fun c₁ c₂ h ↦ Subtype.ext (hinj c₁.property c₂.property
      (congrArg Subtype.val h)), fun y ↦ ?_⟩
  have hy : y.val ∈ f '' (C : Set V) := himg.symm ▸ y.property
  obtain ⟨c, hcC, hfc⟩ := hy
  exact ⟨⟨c, hcC⟩, Subtype.ext hfc⟩

/-- **Ehrlich's unit-regularity criterion in `(Module.End K V)ᵐᵒᵖ`**: a linear endomorphism
`MulOpposite.op f` is unit-regular iff `Module.rank K (LinearMap.ker f) =
Module.rank K (V ⧸ LinearMap.range f)`. -/
theorem isUnitRegularElem_moduleEndOp_iff_rank_ker_eq_rank_quot {f : Module.End K V} :
    Monoid.IsUnitRegularElem (MulOpposite.op f) ↔
      Module.rank K (LinearMap.ker f) = Module.rank K (V ⧸ LinearMap.range f) := by
  rw [Monoid.isUnitRegularElem_iff_exists_isUnit]
  refine ⟨?_, fun hrank ↦ ?_⟩
  · -- Forward: a unit `u` with `f ∘ u ∘ f = f` identifies `ker f` with `V / range f`.
    rintro ⟨u, hu, hfuf⟩
    have hbij : Function.Bijective u.unop := by
      rw [← MulOpposite.op_unop u, isUnit_moduleEndOp_iff_bijective] at hu
      exact hu
    let e : V ≃ₗ[K] V := LinearEquiv.ofBijective u.unop hbij
    have hpt : ∀ x : V, f (e (f x)) = f x := fun x ↦
      congrArg (fun γ : (Module.End K V)ᵐᵒᵖ ↦ γ.unop x) hfuf
    let U : Submodule K V := (LinearMap.range f).map e.toLinearMap
    have hcompl_U : IsCompl (LinearMap.ker f) U := isCompl_ker_map_range e hpt
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
    have hQ_map : IsCompl U (Q.map e.toLinearMap) := by
      have hmap_inf : U ⊓ Q.map e.toLinearMap = ⊥ := by
        rw [← Submodule.map_inf _ e.injective, hQ.inf_eq_bot, Submodule.map_bot]
      have hmap_sup : U ⊔ Q.map e.toLinearMap = ⊤ := by
        rw [← Submodule.map_sup, hQ.sup_eq_top, Submodule.map_top, LinearMap.range_eq_top.mpr
          e.surjective]
      exact ⟨disjoint_iff.mpr hmap_inf, codisjoint_iff.mpr hmap_sup⟩
    have hker_equiv_quotU : LinearMap.ker f ≃ₗ[K] V ⧸ U :=
      (U.quotientEquivOfIsCompl (LinearMap.ker f) hcompl_U.symm).symm
    have hQmap_equiv_quotU : Q.map e.toLinearMap ≃ₗ[K] V ⧸ U :=
      (U.quotientEquivOfIsCompl (Q.map e.toLinearMap) hQ_map).symm
    have hQ_equiv_Qmap : Q ≃ₗ[K] Q.map e.toLinearMap := e.submoduleMap Q
    have hQ_equiv_quotR : Q ≃ₗ[K] V ⧸ LinearMap.range f :=
      ((LinearMap.range f).quotientEquivOfIsCompl Q hQ).symm
    exact (hker_equiv_quotU.trans
      (hQmap_equiv_quotU.symm.trans (hQ_equiv_Qmap.symm.trans hQ_equiv_quotR))).rank_eq
  · -- Backward: combine `(f|_C)⁻¹ : range f ≃ₗ C` with `Q ≃ₗ ker f` across complements.
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
    have hrank_Q : Module.rank K Q = Module.rank K (LinearMap.ker f) :=
      ((LinearMap.range f).quotientEquivOfIsCompl Q hQ).symm.rank_eq.trans hrank.symm
    let e_Q : Q ≃ₗ[K] LinearMap.ker f := LinearEquiv.ofRankEq Q (LinearMap.ker f) hrank_Q
    let f₀ : C →ₗ[K] LinearMap.range f :=
      (f.domRestrict C).codRestrict (LinearMap.range f) fun x ↦ ⟨x.val, rfl⟩
    have hf₀_bij : Function.Bijective f₀ := bijective_domRestrict_codRestrict_of_isCompl hC
    let e_R : LinearMap.range f ≃ₗ[K] C := (LinearEquiv.ofBijective f₀ hf₀_bij).symm
    let e_dom : V ≃ₗ[K] (LinearMap.range f × Q) :=
      ((LinearMap.range f).prodEquivOfIsCompl Q hQ).symm
    let e_cod : (C × LinearMap.ker f) ≃ₗ[K] V := C.prodEquivOfIsCompl (LinearMap.ker f) hC.symm
    let e : V ≃ₗ[K] V := e_dom.trans ((e_R.prodCongr e_Q).trans e_cod)
    refine ⟨MulOpposite.op e.toLinearMap,
      isUnit_moduleEndOp_iff_bijective.mpr e.bijective,
      MulOpposite.unop_injective (LinearMap.ext fun x ↦ ?_)⟩
    change f (e (f x)) = f x
    let y : LinearMap.range f := ⟨f x, ⟨x, rfl⟩⟩
    have hdom_y : e_dom y.val = (y, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left (LinearMap.range f) Q hQ y
    have he_y : e y.val = (e_R y).val := by
      change e_cod ((e_R.prodCongr e_Q) (e_dom y.val)) = (e_R y).val
      rw [hdom_y, LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
    rw [he_y]
    exact congrArg Subtype.val ((LinearEquiv.ofBijective f₀ hf₀_bij).apply_symm_apply y)

private lemma surjective_of_isUnitRegularElem_op_of_injective {f : Module.End K V}
    (hinj : Function.Injective f) (hur : Monoid.IsUnitRegularElem (MulOpposite.op f)) :
    Function.Surjective f := by
  have hrank := isUnitRegularElem_moduleEndOp_iff_rank_ker_eq_rank_quot.mp hur
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hzero : Module.rank K (V ⧸ LinearMap.range f) = 0 := by
    rw [← hrank, hker]
    exact rank_bot K V
  have hsub : Subsingleton (V ⧸ LinearMap.range f) := rank_zero_iff.mp hzero
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub)

/-- On any infinite-dimensional vector space `V` over a division ring `K`, there exists an
injective linear endomorphism `ψ : Module.End K V` that is not surjective. -/
theorem exists_injective_not_surjective_moduleEnd (hinf : ¬ FiniteDimensional K V) :
    ∃ ψ : Module.End K V, Function.Injective ψ ∧ ¬ Function.Surjective ψ := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex K V
  let b : Module.Basis ι K V := Module.Basis.ofVectorSpace K V
  let _ : Infinite ι := by
    by_contra hfin
    have _ : Finite ι := not_infinite_iff_finite.mp hfin
    exact hinf (Module.Finite.of_basis b)
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let σ : ι → ι := fun i ↦ if hi : i ∈ Set.range emb then emb (Classical.choose hi + 1) else i
  have hσ_inj : Function.Injective σ := fun i₁ i₂ h ↦ by
    by_cases h1 : i₁ ∈ Set.range emb <;> by_cases h2 : i₂ ∈ Set.range emb
    · simp only [σ, h1, h2, ↓reduceDIte] at h
      have hnat : Classical.choose h1 = Classical.choose h2 := Nat.succ.inj (emb.injective h)
      exact (Classical.choose_spec h1).symm.trans (hnat ▸ Classical.choose_spec h2)
    · simp only [σ, h1, h2, ↓reduceDIte] at h
      exact absurd ⟨Classical.choose h1 + 1, h⟩ h2
    · simp only [σ, h1, h2, ↓reduceDIte] at h
      exact absurd ⟨Classical.choose h2 + 1, h.symm⟩ h1
    · simpa only [σ, h1, h2, ↓reduceDIte] using h
  have h0_nmem : emb 0 ∉ Set.range σ := by
    rintro ⟨i, hi⟩
    by_cases h1 : i ∈ Set.range emb
    · simp only [σ, h1, ↓reduceDIte] at hi
      exact Nat.succ_ne_zero _ (emb.injective hi)
    · simp only [σ, h1, ↓reduceDIte] at hi
      exact h1 ⟨0, hi.symm⟩
  let ψ : Module.End K V :=
    b.repr.symm.toLinearMap ∘ₗ (Finsupp.lmapDomain K K σ) ∘ₗ b.repr.toLinearMap
  have hψ_inj : Function.Injective ψ :=
    b.repr.symm.injective.comp ((Finsupp.mapDomain_injective hσ_inj).comp b.repr.injective)
  have hψ_nsurj : ¬ Function.Surjective ψ := fun hsurj ↦ by
    obtain ⟨v, hv⟩ := hsurj (b (emb 0))
    have hrepr : Finsupp.mapDomain σ (b.repr v) = Finsupp.single (emb 0) (1 : K) := by
      have h1 := congrArg b.repr hv
      simpa only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Finsupp.lmapDomain_apply, Module.Basis.repr_self] using h1
    have hval := congrArg (fun f : ι →₀ K ↦ f (emb 0)) hrepr
    rw [Finsupp.mapDomain_of_notMem_range _ _ h0_nmem, Finsupp.single_eq_same] at hval
    exact zero_ne_one hval
  exact ⟨ψ, hψ_inj, hψ_nsurj⟩

/-- **Unit-regularity of `(Module.End K V)ᵐᵒᵖ`**: over a division ring `K`, `(Module.End K V)ᵐᵒᵖ`
is unit-regular iff `V` is finite-dimensional over `K`. -/
theorem isUnitRegular_moduleEndOp_iff_finiteDimensional :
    Monoid.IsUnitRegular (Module.End K V)ᵐᵒᵖ ↔ FiniteDimensional K V := by
  refine ⟨fun hUR ↦ ?_, fun _ a ↦ ?_⟩
  · by_contra hinf
    obtain ⟨ψ, hψ_inj, hψ_nsurj⟩ := exists_injective_not_surjective_moduleEnd (K := K) (V := V) hinf
    exact hψ_nsurj
      (surjective_of_isUnitRegularElem_op_of_injective hψ_inj (hUR (MulOpposite.op ψ)))
  · let f : Module.End K V := a.unop
    rw [← MulOpposite.op_unop a, isUnitRegularElem_moduleEndOp_iff_rank_ker_eq_rank_quot]
    have h1 : Module.rank K (LinearMap.range f) + Module.rank K (LinearMap.ker f) =
        Module.rank K V := LinearMap.rank_range_add_rank_ker f
    have h2 : Module.rank K (LinearMap.range f) + Module.rank K (V ⧸ LinearMap.range f) =
        Module.rank K V := by
      rw [add_comm]
      exact Submodule.rank_quotient_add_rank (LinearMap.range f)
    have hlt : Module.rank K (LinearMap.range f) < Cardinal.aleph0 :=
      lt_of_le_of_lt (Submodule.rank_le _) (Module.rank_lt_aleph0 K V)
    exact Cardinal.eq_of_add_eq_add_left (h1.trans h2.symm) hlt

end LinearUnitRegular

/-! ### 5. Concrete Linear Examples -/

section LinearUnitRegularExamples

/-- The linear endomorphism monoid `(Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ` is unit-regular. -/
theorem isUnitRegular_moduleEndOp_fin2 :
    Monoid.IsUnitRegular (Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ :=
  isUnitRegular_moduleEndOp_iff_finiteDimensional.mpr inferInstance

private def fin2Proj0 : Module.End ℝ (Fin 2 → ℝ) where
  toFun x i := if i = 0 then x 0 else 0
  map_add' x y := funext fun i ↦ by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte, Pi.add_apply, add_zero]
  map_smul' c x := funext fun i ↦ by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero,
      RingHom.id_apply]

/-- In `(Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ`, there exists an element that is unit-regular yet not a
unit. -/
theorem exists_not_isUnit_isUnitRegularElem_moduleEndOp_fin2 :
    ∃ a : (Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ, ¬ IsUnit a ∧ Monoid.IsUnitRegularElem a := by
  refine ⟨MulOpposite.op fin2Proj0, ?_, isUnitRegular_moduleEndOp_fin2 _⟩
  rw [isUnit_moduleEndOp_iff_bijective]
  intro hbij
  have h01 : (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) = 0 := hbij.1 <| by
    ext i
    fin_cases i <;>
      simp only [fin2Proj0, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta,
        Fin.reduceEq, ↓reduceIte, Pi.zero_apply]
  have h1 := congrFun h01 1
  simp only [↓reduceIte, Pi.zero_apply, one_ne_zero] at h1

/-- The forward shift `Finsupp.lmapDomain ℝ ℝ Nat.succ` is a von Neumann regular element of
`(Module.End ℝ (ℕ →₀ ℝ))ᵐᵒᵖ` that is not unit-regular. -/
theorem not_isUnitRegularElem_moduleEndOp_finsuppShift :
    IsVonNeumannRegularElem (MulOpposite.op (Finsupp.lmapDomain ℝ ℝ Nat.succ :
      Module.End ℝ (ℕ →₀ ℝ))) ∧
      ¬ Monoid.IsUnitRegularElem (MulOpposite.op (Finsupp.lmapDomain ℝ ℝ Nat.succ :
        Module.End ℝ (ℕ →₀ ℝ))) := by
  let shift : Module.End ℝ (ℕ →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Nat.succ
  refine ⟨isRegular_moduleEndOp _, fun hUR ↦ ?_⟩
  have hsurj : Function.Surjective shift :=
    surjective_of_isUnitRegularElem_op_of_injective (Finsupp.mapDomain_injective Nat.succ_injective)
      hUR
  obtain ⟨v, hv⟩ := hsurj (Finsupp.single 0 (1 : ℝ))
  have hval := congrArg (fun f : ℕ →₀ ℝ ↦ f 0) hv
  have h0 : (0 : ℕ) ∉ Set.range Nat.succ := fun ⟨n, hn⟩ ↦ Nat.succ_ne_zero n hn
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ h0,
    Finsupp.single_eq_same] at hval
  exact zero_ne_one hval

/-- The linear endomorphism monoid `(Module.End ℝ (ℕ →₀ ℝ))ᵐᵒᵖ` is not unit-regular. -/
theorem not_isUnitRegular_moduleEndOp_finsupp :
    ¬ Monoid.IsUnitRegular (Module.End ℝ (ℕ →₀ ℝ))ᵐᵒᵖ :=
  fun h ↦ not_isUnitRegularElem_moduleEndOp_finsuppShift.2 (h _)

end LinearUnitRegularExamples

end Semigroup
