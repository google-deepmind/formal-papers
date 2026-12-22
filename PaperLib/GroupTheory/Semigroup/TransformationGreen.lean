module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Setoid.Partition

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Green's Relations and Regularity for Transformation and Linear Endomorphism Monoids

This module develops the Clifford–Preston characterization of Green's relations, units, and von
Neumann regularity for full and singular transformation semigroups and linear endomorphism monoids,
realized via `MulOpposite` so that multiplication follows diagram order
`((op α * op β).unop) x = β (α x)`:

1. **Full transformation monoid `(Function.End X)ᵐᵒᵖ`**: regularity (`isRegular_endOp`), Green's
   $\mathcal{L}$-preorder and $\mathcal{L}$-equivalence via ranges
   (`endOp_greenLLE_iff_range_subset`, `endOp_greenL_iff_range_eq`), Green's
   $\mathcal{R}$-preorder and $\mathcal{R}$-equivalence via kernel setoids and
   `KernelPartitionOrder` (`endOp_greenRLE_iff_ker_le`, `endOp_greenR_iff_ker_eq`), units as
   bijections (`isUnit_endOp_iff_bijective`), and the finite singular subsemigroup
   (`singularEndOp`, `isRegular_singularEndOp`).
2. **Linear endomorphism monoid `(Module.End K V)ᵐᵒᵖ`**: regularity over any division ring `K` via
   `Submodule.exists_isCompl` (`isRegular_moduleEndOp`), Green's $\mathcal{L}$-relation via ranges
   (`moduleEndOp_greenLLE_iff_range_le`, `moduleEndOp_greenL_iff_range_eq`), Green's
   $\mathcal{R}$-relation via kernels (`moduleEndOp_greenRLE_iff_ker_le`,
   `moduleEndOp_greenR_iff_ker_eq`), units as bijective linear endomorphisms
   (`isUnit_moduleEndOp_iff_bijective`), and the finite-dimensional singular subsemigroup
   (`singularModuleEndOp`, `isRegular_singularModuleEndOp`).
3. **Concrete `[Nontrivial]` separation witnesses**: explicit witnesses separating `GreenL` and
   `GreenR` on `(Function.End (Fin 2))ᵐᵒᵖ`, `singularEndOp (Fin 2)`, and
   `(Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ`.

## Main declarations

- `Semigroup.KernelPartitionOrder`, `Semigroup.toKernelPartitionOrder`,
  `Semigroup.kernelPartitionOrderIso`: dual-refinement order on equivalence relations and
  partitions.
- `Semigroup.isRegular_endOp`, `Semigroup.endOp_greenLLE_iff_range_subset`,
  `Semigroup.endOp_greenL_iff_range_eq`, `Semigroup.endOp_greenRLE_iff_ker_le`,
  `Semigroup.endOp_greenRLE_iff_toKernelPartitionOrder_le`, `Semigroup.endOp_greenR_iff_ker_eq`,
  `Semigroup.endOp_greenH_iff`, `Semigroup.isUnit_endOp_iff_bijective`: Green's relations,
  regularity, and units in `(Function.End X)ᵐᵒᵖ`.
- `Semigroup.singularEndOp`, `Semigroup.mem_singularEndOp_iff`,
  `Semigroup.mem_singularEndOp_iff_not_bijective`, `Semigroup.isRegular_singularEndOp`: the
  singular transformation semigroup on a finite type and its regularity.
- `Semigroup.isRegular_moduleEndOp`, `Semigroup.moduleEndOp_greenLLE_iff_range_le`,
  `Semigroup.moduleEndOp_greenL_iff_range_eq`, `Semigroup.moduleEndOp_greenRLE_iff_ker_le`,
  `Semigroup.moduleEndOp_greenR_iff_ker_eq`, `Semigroup.moduleEndOp_greenH_iff`,
  `Semigroup.isUnit_moduleEndOp_iff_bijective`: Green's relations, regularity, and units in
  `(Module.End K V)ᵐᵒᵖ`.
- `Semigroup.singularModuleEndOp`, `Semigroup.mem_singularModuleEndOp_iff`,
  `Semigroup.mem_singularModuleEndOp_iff_not_bijective`,
  `Semigroup.isRegular_singularModuleEndOp`: the singular linear endomorphism semigroup in finite
  dimension and its regularity.
- `Semigroup.nontrivial_singularEndOp_fin2`, `Semigroup.exists_greenR_and_not_greenL_endOp_fin2`,
  `Semigroup.exists_greenR_and_not_greenL_singularEndOp_fin2`,
  `Semigroup.exists_greenR_and_not_greenL_moduleEndOp_fin2`,
  `Semigroup.exists_greenL_and_not_greenR_moduleEndOp_fin2`: `[Nontrivial]` separation witnesses.

## References

* P. A. Azeef Muhammed, Gracinda M. S. Gomes, *Left reductive regular semigroups*,
  arXiv:2501.06676 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

section TransformationGreen

/-- The order on equivalence relations on `X` dual to refinement (`OrderDual (Setoid X)`), under
which `GreenRLE (MulOpposite.op α) (MulOpposite.op β)` matches
`toKernelPartitionOrder α ≤ toKernelPartitionOrder β`. -/
abbrev KernelPartitionOrder (X : Type*) : Type _ := (Setoid X)ᵒᵈ

/-- Maps a self-map `α : Function.End X` to its kernel equivalence relation in
`Semigroup.KernelPartitionOrder X`. -/
def toKernelPartitionOrder {X : Type*} (α : Function.End X) : KernelPartitionOrder X :=
  OrderDual.toDual (Setoid.ker α)

/-- Definitional unfolding of `Semigroup.toKernelPartitionOrder`. -/
lemma toKernelPartitionOrder_def {X : Type*} (α : Function.End X) :
    toKernelPartitionOrder α = OrderDual.toDual (Setoid.ker α) := rfl

/-- Unwrapping `OrderDual.ofDual` on `Semigroup.toKernelPartitionOrder`. -/
@[simp, grind =] theorem ofDual_toKernelPartitionOrder {X : Type*} (α : Function.End X) :
    OrderDual.ofDual (toKernelPartitionOrder α) = Setoid.ker α := rfl

/-- Order isomorphism identifying `Semigroup.KernelPartitionOrder X` with `(Setoid.Partitions X)ᵒᵈ`.
-/
noncomputable def kernelPartitionOrderIso (X : Type*) :
    KernelPartitionOrder X ≃o (Setoid.Partitions X)ᵒᵈ :=
  (Setoid.Partition.orderIso X).dual

/-- Definitional unfolding of `Semigroup.kernelPartitionOrderIso`. -/
lemma kernelPartitionOrderIso_def (X : Type*) :
    kernelPartitionOrderIso X = (Setoid.Partition.orderIso X).dual := rfl

/-- Every full transformation monoid `(Function.End X)ᵐᵒᵖ` is von Neumann regular. -/
theorem isRegular_endOp (X : Type*) : IsRegular (Function.End X)ᵐᵒᵖ := by
  classical
  intro a
  let α : X → X := a.unop
  let β : Function.End X := fun y ↦ if hy : y ∈ Set.range α then Classical.choose hy else y
  refine ⟨MulOpposite.op β, MulOpposite.unop_injective (funext fun x ↦ ?_)⟩
  change α (β (α x)) = α x
  have hx : α x ∈ Set.range α := ⟨x, rfl⟩
  simp only [β, hx, ↓reduceDIte]
  exact Classical.choose_spec hx

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenLLE (op α) (op β)` holds iff `Set.range α ⊆ Set.range β`. -/
theorem endOp_greenLLE_iff_range_subset {X : Type*} {α β : Function.End X} :
    GreenLLE (MulOpposite.op α) (MulOpposite.op β) ↔ Set.range α ⊆ Set.range β := by
  classical
  rw [greenLLE_monoid_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, hu⟩ y ⟨x, rfl⟩
    have hfx : β (u.unop x) = α x :=
      congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) hu
    exact ⟨u.unop x, hfx⟩
  · let u : Function.End X := fun x ↦ Classical.choose (h ⟨x, rfl⟩)
    refine ⟨MulOpposite.op u, MulOpposite.unop_injective (funext fun x ↦ ?_)⟩
    change β (u x) = α x
    exact Classical.choose_spec (h (⟨x, rfl⟩ : α x ∈ Set.range α))

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenL (op α) (op β)` holds iff `Set.range α = Set.range β`. -/
theorem endOp_greenL_iff_range_eq {X : Type*} {α β : Function.End X} :
    GreenL (MulOpposite.op α) (MulOpposite.op β) ↔ Set.range α = Set.range β := by
  rw [greenL_iff, endOp_greenLLE_iff_range_subset, endOp_greenLLE_iff_range_subset,
    Set.Subset.antisymm_iff]

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenRLE (op α) (op β)` holds iff `Setoid.ker β ≤ Setoid.ker α`.
-/
theorem endOp_greenRLE_iff_ker_le {X : Type*} {α β : Function.End X} :
    GreenRLE (MulOpposite.op α) (MulOpposite.op β) ↔ Setoid.ker β ≤ Setoid.ker α := by
  classical
  rw [greenRLE_monoid_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, hu⟩ x y hxy
    have hx : u.unop (β x) = α x :=
      congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) hu
    have hy : u.unop (β y) = α y :=
      congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop y) hu
    change α x = α y
    rw [← hx, ← hy, show β x = β y from hxy]
  · let u : Function.End X := fun y ↦ if hy : y ∈ Set.range β then α (Classical.choose hy) else y
    refine ⟨MulOpposite.op u, MulOpposite.unop_injective (funext fun x ↦ ?_)⟩
    change u (β x) = α x
    have hx : β x ∈ Set.range β := ⟨x, rfl⟩
    have hker : Setoid.ker β (Classical.choose hx) x := Classical.choose_spec hx
    simp only [u, hx, ↓reduceDIte]
    exact h hker

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenRLE (op α) (op β)` holds iff
`toKernelPartitionOrder α ≤ toKernelPartitionOrder β`. -/
theorem endOp_greenRLE_iff_toKernelPartitionOrder_le {X : Type*} {α β : Function.End X} :
    GreenRLE (MulOpposite.op α) (MulOpposite.op β) ↔
      toKernelPartitionOrder α ≤ toKernelPartitionOrder β :=
  endOp_greenRLE_iff_ker_le

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenR (op α) (op β)` holds iff `Setoid.ker α = Setoid.ker β`. -/
theorem endOp_greenR_iff_ker_eq {X : Type*} {α β : Function.End X} :
    GreenR (MulOpposite.op α) (MulOpposite.op β) ↔ Setoid.ker α = Setoid.ker β := by
  rw [greenR_iff, endOp_greenRLE_iff_ker_le, endOp_greenRLE_iff_ker_le, le_antisymm_iff,
    and_comm]

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenR (op α) (op β)` holds iff `α` and `β` induce the same
kernel partition `(Setoid.ker _).classes`. -/
theorem endOp_greenR_iff_classes_eq {X : Type*} {α β : Function.End X} :
    GreenR (MulOpposite.op α) (MulOpposite.op β) ↔
      (Setoid.ker α).classes = (Setoid.ker β).classes :=
  endOp_greenR_iff_ker_eq.trans Setoid.classes_inj

/-- In `(Function.End X)ᵐᵒᵖ`, `GreenH (op α) (op β)` holds iff `α` and `β` have equal ranges and
equal kernels. -/
theorem endOp_greenH_iff {X : Type*} {α β : Function.End X} :
    GreenH (MulOpposite.op α) (MulOpposite.op β) ↔
      Set.range α = Set.range β ∧ Setoid.ker α = Setoid.ker β := by
  rw [greenH_iff, endOp_greenL_iff_range_eq, endOp_greenR_iff_ker_eq]

/-- An element `MulOpposite.op α` in `(Function.End X)ᵐᵒᵖ` is a unit iff `α` is bijective. -/
theorem isUnit_endOp_iff_bijective {X : Type*} {α : Function.End X} :
    IsUnit (MulOpposite.op α) ↔ Function.Bijective α := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hbij ↦ ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨(↑u⁻¹ : (Function.End X)ᵐᵒᵖ).unop, ?_, ?_⟩
    · intro x
      have hmul : (u : (Function.End X)ᵐᵒᵖ) * ↑u⁻¹ = 1 := u.mul_inv
      have hx : ((u : (Function.End X)ᵐᵒᵖ) * ↑u⁻¹).unop x = (1 : (Function.End X)ᵐᵒᵖ).unop x :=
        congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) hmul
      rwa [hu] at hx
    · intro x
      have hmul : (↑u⁻¹ : (Function.End X)ᵐᵒᵖ) * u = 1 := u.inv_mul
      have hx : ((↑u⁻¹ : (Function.End X)ᵐᵒᵖ) * u).unop x = (1 : (Function.End X)ᵐᵒᵖ).unop x :=
        congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) hmul
      rwa [hu] at hx
  · let e : X ≃ X := Equiv.ofBijective α hbij
    refine ⟨{ val := MulOpposite.op α
              inv := MulOpposite.op (e.symm : X → X)
              val_inv := MulOpposite.unop_injective (funext e.symm_apply_apply)
              inv_val := MulOpposite.unop_injective (funext e.apply_symm_apply) }, rfl⟩

/-- The singular transformation semigroup on a finite type `X`, consisting of all non-unit
(non-bijective) elements of `(Function.End X)ᵐᵒᵖ`. -/
def singularEndOp (X : Type*) [Finite X] : Subsemigroup (Function.End X)ᵐᵒᵖ where
  carrier := {a : (Function.End X)ᵐᵒᵖ | ¬ IsUnit a}
  mul_mem' {a b} ha _ hab := ha <| by
    have hbij : Function.Bijective (b.unop ∘ a.unop) := by
      rw [← MulOpposite.op_unop (a * b), isUnit_endOp_iff_bijective] at hab
      exact hab
    rw [← MulOpposite.op_unop a, isUnit_endOp_iff_bijective]
    exact Finite.injective_iff_bijective.mp hbij.1.of_comp

/-- Definitional unfolding of `Semigroup.singularEndOp`. -/
lemma singularEndOp_def (X : Type*) [Finite X] :
    (singularEndOp X : Set (Function.End X)ᵐᵒᵖ) = {a : (Function.End X)ᵐᵒᵖ | ¬ IsUnit a} := rfl

/-- Membership characterization for `Semigroup.singularEndOp`. -/
@[simp, grind =] theorem mem_singularEndOp_iff {X : Type*} [Finite X] {a : (Function.End X)ᵐᵒᵖ} :
    a ∈ singularEndOp X ↔ ¬ IsUnit a := Iff.rfl

/-- An element `MulOpposite.op α` belongs to `Semigroup.singularEndOp X` iff `α` is not
bijective. -/
theorem mem_singularEndOp_iff_not_bijective {X : Type*} [Finite X] {α : Function.End X} :
    MulOpposite.op α ∈ singularEndOp X ↔ ¬ Function.Bijective α :=
  (mem_singularEndOp_iff).trans (not_congr isUnit_endOp_iff_bijective)

/-- The singular transformation semigroup `Semigroup.singularEndOp X` on any finite type `X` is
von Neumann regular. -/
theorem isRegular_singularEndOp (X : Type*) [Finite X] : IsRegular (singularEndOp X) := by
  classical
  intro a
  let α : X → X := a.val.unop
  have ha_mem : MulOpposite.op α ∈ singularEndOp X := by
    change a.val ∈ singularEndOp X; exact a.property
  have hnbij : ¬ Function.Bijective α := mem_singularEndOp_iff_not_bijective.mp ha_mem
  have hnsurj : ¬ Function.Surjective α := fun hsurj ↦
    hnbij (Finite.surjective_iff_bijective.mp hsurj)
  have hex : ∃ y₀ : X, y₀ ∉ Set.range α := by
    by_contra h; push Not at h; exact hnsurj fun y ↦ h y
  obtain ⟨y₀, hy₀⟩ := hex
  have hαy₀ : α y₀ ∈ Set.range α := ⟨y₀, rfl⟩
  let β : Function.End X := fun y ↦
    if hy : y ∈ Set.range α then Classical.choose hy else Classical.choose hαy₀
  have hβ_not_inj : ¬ Function.Injective β := fun hinj ↦ by
    have heq : β y₀ = β (α y₀) := by simp only [β, hy₀, ↓reduceDIte, hαy₀]
    exact hy₀ (hinj heq ▸ hαy₀)
  have hβ_mem : MulOpposite.op β ∈ singularEndOp X :=
    mem_singularEndOp_iff_not_bijective.mpr fun hbij ↦ hβ_not_inj hbij.1
  refine ⟨⟨MulOpposite.op β, hβ_mem⟩, Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))⟩
  change α (β (α x)) = α x
  have hx : α x ∈ Set.range α := ⟨x, rfl⟩
  simp only [β, hx, ↓reduceDIte]
  exact Classical.choose_spec hx

end TransformationGreen

section LinearEndomorphismGreen

section LinearEndomorphismGeneral

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma exists_linear_section_to_range (α : Module.End K V) :
    ∃ σ : LinearMap.range α →ₗ[K] V, ∀ y : LinearMap.range α, α (σ y) = y.val := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker α)
  let α₀ : C →ₗ[K] LinearMap.range α :=
    (α.domRestrict C).codRestrict (LinearMap.range α) (fun x ↦ ⟨x.val, rfl⟩)
  have hinj : Function.Injective α₀ := (LinearMap.ker_eq_bot).mp <| by
    rw [Submodule.eq_bot_iff]
    rintro ⟨c, hcC⟩ hker
    have hker' : α c = 0 := congrArg Subtype.val hker
    have hc_mem : c ∈ LinearMap.ker α ⊓ C := ⟨hker', hcC⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hc_mem
    exact Subtype.ext hc_mem
  have hsurj : Function.Surjective α₀ := by
    rintro ⟨y, x, rfl⟩
    have hx : x ∈ LinearMap.ker α ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change α c = α (k + c)
    rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let e : C ≃ₗ[K] LinearMap.range α := LinearEquiv.ofBijective α₀ ⟨hinj, hsurj⟩
  refine ⟨C.subtype ∘ₗ e.symm.toLinearMap, fun y ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

/-- Every linear endomorphism monoid `(Module.End K V)ᵐᵒᵖ` over a division ring `K` is von
Neumann regular. -/
theorem isRegular_moduleEndOp : IsRegular (Module.End K V)ᵐᵒᵖ := by
  intro a
  let α : Module.End K V := a.unop
  obtain ⟨σ, hσ⟩ := exists_linear_section_to_range α
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range α)
  let β : Module.End K V := σ ∘ₗ (LinearMap.range α).projectionOnto Q hQ
  refine ⟨MulOpposite.op β, MulOpposite.unop_injective (LinearMap.ext fun x ↦ ?_)⟩
  change α (β (α x)) = α x
  have hmem : α x ∈ LinearMap.range α := ⟨x, rfl⟩
  have hproj : (LinearMap.range α).projectionOnto Q hQ (α x) = ⟨α x, hmem⟩ :=
    Submodule.projectionOnto_apply_of_mem_left hQ hmem
  simpa only [β, LinearMap.comp_apply, hproj] using hσ ⟨α x, hmem⟩

/-- In `(Module.End K V)ᵐᵒᵖ`, `GreenLLE (op α) (op β)` holds iff
`LinearMap.range α ≤ LinearMap.range β`. -/
theorem moduleEndOp_greenLLE_iff_range_le {α β : Module.End K V} :
    GreenLLE (MulOpposite.op α) (MulOpposite.op β) ↔ LinearMap.range α ≤ LinearMap.range β := by
  rw [greenLLE_monoid_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, hu⟩ y ⟨x, rfl⟩
    have hfx : β (u.unop x) = α x :=
      congrArg (fun γ : (Module.End K V)ᵐᵒᵖ ↦ γ.unop x) hu
    exact ⟨u.unop x, hfx⟩
  · obtain ⟨σ, hσ⟩ := exists_linear_section_to_range β
    let u : Module.End K V := σ ∘ₗ α.codRestrict (LinearMap.range β) (fun x ↦ h ⟨x, rfl⟩)
    refine ⟨MulOpposite.op u, MulOpposite.unop_injective (LinearMap.ext fun x ↦ ?_)⟩
    change β (σ ⟨α x, h ⟨x, rfl⟩⟩) = α x
    exact hσ ⟨α x, h ⟨x, rfl⟩⟩

/-- In `(Module.End K V)ᵐᵒᵖ`, `GreenL (op α) (op β)` holds iff
`LinearMap.range α = LinearMap.range β`. -/
theorem moduleEndOp_greenL_iff_range_eq {α β : Module.End K V} :
    GreenL (MulOpposite.op α) (MulOpposite.op β) ↔ LinearMap.range α = LinearMap.range β := by
  rw [greenL_iff, moduleEndOp_greenLLE_iff_range_le, moduleEndOp_greenLLE_iff_range_le,
    le_antisymm_iff]

/-- In `(Module.End K V)ᵐᵒᵖ`, `GreenRLE (op α) (op β)` holds iff
`LinearMap.ker β ≤ LinearMap.ker α`. -/
theorem moduleEndOp_greenRLE_iff_ker_le {α β : Module.End K V} :
    GreenRLE (MulOpposite.op α) (MulOpposite.op β) ↔ LinearMap.ker β ≤ LinearMap.ker α := by
  rw [greenRLE_monoid_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, hu⟩ x hx
    have hx' : u.unop (β x) = α x :=
      congrArg (fun γ : (Module.End K V)ᵐᵒᵖ ↦ γ.unop x) hu
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hx', hx, map_zero]
  · obtain ⟨σ, hσ⟩ := exists_linear_section_to_range β
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range β)
    let u : Module.End K V := α ∘ₗ σ ∘ₗ (LinearMap.range β).projectionOnto Q hQ
    refine ⟨MulOpposite.op u, MulOpposite.unop_injective (LinearMap.ext fun x ↦ ?_)⟩
    change u (β x) = α x
    have hmem : β x ∈ LinearMap.range β := ⟨x, rfl⟩
    have hproj : (LinearMap.range β).projectionOnto Q hQ (β x) = ⟨β x, hmem⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hQ hmem
    have hker : σ ⟨β x, hmem⟩ - x ∈ LinearMap.ker β := by
      rw [LinearMap.mem_ker, map_sub, hσ ⟨β x, hmem⟩, sub_self]
    have hα : α (σ ⟨β x, hmem⟩ - x) = 0 := LinearMap.mem_ker.mp (h hker)
    have hα' : α (σ ⟨β x, hmem⟩) = α x := sub_eq_zero.mp (by simpa only [map_sub] using hα)
    simpa only [u, LinearMap.comp_apply, hproj] using hα'

/-- In `(Module.End K V)ᵐᵒᵖ`, `GreenR (op α) (op β)` holds iff `LinearMap.ker α = LinearMap.ker β`.
-/
theorem moduleEndOp_greenR_iff_ker_eq {α β : Module.End K V} :
    GreenR (MulOpposite.op α) (MulOpposite.op β) ↔ LinearMap.ker α = LinearMap.ker β := by
  rw [greenR_iff, moduleEndOp_greenRLE_iff_ker_le, moduleEndOp_greenRLE_iff_ker_le,
    le_antisymm_iff, and_comm]

/-- In `(Module.End K V)ᵐᵒᵖ`, `GreenH (op α) (op β)` holds iff `α` and `β` have equal ranges and
equal kernels. -/
theorem moduleEndOp_greenH_iff {α β : Module.End K V} :
    GreenH (MulOpposite.op α) (MulOpposite.op β) ↔
      LinearMap.range α = LinearMap.range β ∧ LinearMap.ker α = LinearMap.ker β := by
  rw [greenH_iff, moduleEndOp_greenL_iff_range_eq, moduleEndOp_greenR_iff_ker_eq]

/-- An element `MulOpposite.op α` in `(Module.End K V)ᵐᵒᵖ` is a unit iff `α` is bijective. -/
theorem isUnit_moduleEndOp_iff_bijective {α : Module.End K V} :
    IsUnit (MulOpposite.op α) ↔ Function.Bijective α := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hbij ↦ ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨(↑u⁻¹ : (Module.End K V)ᵐᵒᵖ).unop, ?_, ?_⟩
    · intro x
      have hmul : (u : (Module.End K V)ᵐᵒᵖ) * ↑u⁻¹ = 1 := u.mul_inv
      have hx : ((u : (Module.End K V)ᵐᵒᵖ) * ↑u⁻¹).unop x = (1 : (Module.End K V)ᵐᵒᵖ).unop x :=
        congrArg (fun γ : (Module.End K V)ᵐᵒᵖ ↦ γ.unop x) hmul
      rwa [hu] at hx
    · intro x
      have hmul : (↑u⁻¹ : (Module.End K V)ᵐᵒᵖ) * u = 1 := u.inv_mul
      have hx : ((↑u⁻¹ : (Module.End K V)ᵐᵒᵖ) * u).unop x = (1 : (Module.End K V)ᵐᵒᵖ).unop x :=
        congrArg (fun γ : (Module.End K V)ᵐᵒᵖ ↦ γ.unop x) hmul
      rwa [hu] at hx
  · let e : V ≃ₗ[K] V := LinearEquiv.ofBijective α hbij
    refine ⟨{ val := MulOpposite.op α
              inv := MulOpposite.op (e.symm.toLinearMap : Module.End K V)
              val_inv := MulOpposite.unop_injective (LinearMap.ext e.symm_apply_apply)
              inv_val := MulOpposite.unop_injective (LinearMap.ext e.apply_symm_apply) }, rfl⟩

end LinearEndomorphismGeneral

section SingularLinearEndomorphism

/-- The singular linear endomorphism semigroup on a finite-dimensional vector space `V` over a
division ring `K`, consisting of all non-unit (non-bijective) elements of `(Module.End K V)ᵐᵒᵖ`. -/
def singularModuleEndOp (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Subsemigroup (Module.End K V)ᵐᵒᵖ where
  carrier := {a : (Module.End K V)ᵐᵒᵖ | ¬ IsUnit a}
  mul_mem' {a b} ha _ hab := ha <| by
    have hbij : Function.Bijective (b.unop ∘ a.unop) := by
      rw [← MulOpposite.op_unop (a * b), isUnit_moduleEndOp_iff_bijective] at hab
      exact hab
    rw [← MulOpposite.op_unop a, isUnit_moduleEndOp_iff_bijective]
    have hinj : Function.Injective a.unop := hbij.1.of_comp
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Definitional unfolding of `Semigroup.singularModuleEndOp`. -/
lemma singularModuleEndOp_def (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    (singularModuleEndOp K V : Set (Module.End K V)ᵐᵒᵖ) =
      {a : (Module.End K V)ᵐᵒᵖ | ¬ IsUnit a} := rfl

/-- Membership characterization for `Semigroup.singularModuleEndOp`. -/
@[simp, grind =] theorem mem_singularModuleEndOp_iff {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {a : (Module.End K V)ᵐᵒᵖ} :
    a ∈ singularModuleEndOp K V ↔ ¬ IsUnit a := Iff.rfl

/-- An element `MulOpposite.op α` belongs to `Semigroup.singularModuleEndOp K V` iff `α` is not
bijective. -/
theorem mem_singularModuleEndOp_iff_not_bijective {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {α : Module.End K V} :
    MulOpposite.op α ∈ singularModuleEndOp K V ↔ ¬ Function.Bijective α :=
  (mem_singularModuleEndOp_iff).trans (not_congr isUnit_moduleEndOp_iff_bijective)

/-- The singular linear endomorphism semigroup `Semigroup.singularModuleEndOp K V` on any
finite-dimensional vector space `V` over a division ring `K` is von Neumann regular. -/
theorem isRegular_singularModuleEndOp (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : IsRegular (singularModuleEndOp K V) := by
  intro a
  let α : Module.End K V := a.val.unop
  have ha_mem : MulOpposite.op α ∈ singularModuleEndOp K V := by
    change a.val ∈ singularModuleEndOp K V; exact a.property
  have hnbij : ¬ Function.Bijective α := mem_singularModuleEndOp_iff_not_bijective.mp ha_mem
  have hrange_ne : LinearMap.range α ≠ ⊤ := fun htop ↦ by
    have hsurj : Function.Surjective α := LinearMap.range_eq_top.mp htop
    exact hnbij ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  obtain ⟨σ, hσ⟩ := exists_linear_section_to_range α
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range α)
  have hQ_ne : Q ≠ ⊥ := fun hbot ↦ by
    apply hrange_ne
    simpa only [hbot, sup_bot_eq] using hQ.sup_eq_top
  obtain ⟨q, hqQ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ_ne
  let β : Module.End K V := σ ∘ₗ (LinearMap.range α).projectionOnto Q hQ
  have hβq : β q = 0 := by
    simp only [β, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_right hQ hqQ,
      map_zero]
  have hβ_not_inj : ¬ Function.Injective β := fun hinj ↦
    hq0 (hinj (hβq.trans (map_zero β).symm))
  have hβ_mem : MulOpposite.op β ∈ singularModuleEndOp K V :=
    mem_singularModuleEndOp_iff_not_bijective.mpr fun hbij ↦ hβ_not_inj hbij.1
  refine ⟨⟨MulOpposite.op β, hβ_mem⟩,
    Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ ?_))⟩
  change α (β (α x)) = α x
  have hmem : α x ∈ LinearMap.range α := ⟨x, rfl⟩
  have hproj : (LinearMap.range α).projectionOnto Q hQ (α x) = ⟨α x, hmem⟩ :=
    Submodule.projectionOnto_apply_of_mem_left hQ hmem
  simpa only [β, LinearMap.comp_apply, hproj] using hσ ⟨α x, hmem⟩

end SingularLinearEndomorphism

end LinearEndomorphismGreen

section Witnesses

private def fin2Const0 : Function.End (Fin 2) := fun _ ↦ 0

private def fin2Const1 : Function.End (Fin 2) := fun _ ↦ 1

private lemma fin2Const0_not_bijective : ¬ Function.Bijective fin2Const0 := fun h ↦ by
  have : (0 : Fin 2) = 1 := h.1 rfl
  exact absurd this (by decide)

private lemma fin2Const1_not_bijective : ¬ Function.Bijective fin2Const1 := fun h ↦ by
  have : (0 : Fin 2) = 1 := h.1 rfl
  exact absurd this (by decide)

/-- The singular transformation semigroup `singularEndOp (Fin 2)` is nontrivial. -/
theorem nontrivial_singularEndOp_fin2 : Nontrivial (singularEndOp (Fin 2)) := by
  refine ⟨⟨⟨MulOpposite.op fin2Const0,
      mem_singularEndOp_iff_not_bijective.mpr fin2Const0_not_bijective⟩,
    ⟨MulOpposite.op fin2Const1,
      mem_singularEndOp_iff_not_bijective.mpr fin2Const1_not_bijective⟩, fun h ↦ ?_⟩⟩
  have h01 : (0 : Fin 2) = 1 :=
    congrArg (fun γ : singularEndOp (Fin 2) ↦ γ.val.unop 0) h
  exact absurd h01 (by decide)

/-- In `(Function.End (Fin 2))ᵐᵒᵖ`, constant maps `0` and `1` are `GreenR`-related while failing
`GreenL`. -/
theorem exists_greenR_and_not_greenL_endOp_fin2 :
    ∃ a b : (Function.End (Fin 2))ᵐᵒᵖ, GreenR a b ∧ ¬ GreenL a b := by
  refine ⟨MulOpposite.op fin2Const0, MulOpposite.op fin2Const1, ?_, ?_⟩
  · rw [endOp_greenR_iff_ker_eq]
    ext x y
    change fin2Const0 x = fin2Const0 y ↔ fin2Const1 x = fin2Const1 y
    simp only [fin2Const0, fin2Const1]
  · rw [endOp_greenL_iff_range_eq]
    intro h
    have h0 : (0 : Fin 2) ∈ Set.range fin2Const1 := h ▸ ⟨0, rfl⟩
    obtain ⟨w, hx⟩ := h0
    have h10 : (1 : Fin 2) = 0 := hx
    exact absurd h10 (by decide)

/-- In `singularEndOp (Fin 2)`, constant maps `0` and `1` are `GreenR`-related while failing
`GreenL`. -/
theorem exists_greenR_and_not_greenL_singularEndOp_fin2 :
    ∃ a b : singularEndOp (Fin 2), GreenR a b ∧ ¬ GreenL a b := by
  let a : singularEndOp (Fin 2) :=
    ⟨MulOpposite.op fin2Const0, mem_singularEndOp_iff_not_bijective.mpr fin2Const0_not_bijective⟩
  let b : singularEndOp (Fin 2) :=
    ⟨MulOpposite.op fin2Const1, mem_singularEndOp_iff_not_bijective.mpr fin2Const1_not_bijective⟩
  have hab : a * b = b := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))
  have hba : b * a = a := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))
  refine ⟨a, b, ⟨hba ▸ greenRLE_mul_right b a, hab ▸ greenRLE_mul_right a b⟩, fun hL ↦ ?_⟩
  let ι : singularEndOp (Fin 2) →ₙ* (Function.End (Fin 2))ᵐᵒᵖ := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have hL' : GreenL a.val b.val := hL.map ι
  rw [endOp_greenL_iff_range_eq] at hL'
  have h0 : (0 : Fin 2) ∈ Set.range fin2Const1 := hL' ▸ ⟨0, rfl⟩
  obtain ⟨_, hx⟩ := h0
  have h10 : (1 : Fin 2) = 0 := hx
  exact absurd h10 (by decide)

private def fin2LinearProj0 : Module.End ℝ (Fin 2 → ℝ) where
  toFun x i := if i = 0 then x 0 else 0
  map_add' x y := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
  map_smul' c x := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]

private def fin2LinearSwap01 : Module.End ℝ (Fin 2 → ℝ) where
  toFun x i := if i = 1 then x 0 else 0
  map_add' x y := funext fun i ↦ by by_cases hi : i = 1 <;> simp [hi]
  map_smul' c x := funext fun i ↦ by by_cases hi : i = 1 <;> simp [hi]

private def fin2LinearSwap10 : Module.End ℝ (Fin 2 → ℝ) where
  toFun x i := if i = 0 then x 1 else 0
  map_add' x y := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
  map_smul' c x := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]

/-- In `(Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ`, `fin2LinearProj0` and `fin2LinearSwap01` are
`GreenR`-related while failing `GreenL`. -/
theorem exists_greenR_and_not_greenL_moduleEndOp_fin2 :
    ∃ a b : (Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ, GreenR a b ∧ ¬ GreenL a b := by
  refine ⟨MulOpposite.op fin2LinearProj0, MulOpposite.op fin2LinearSwap01, ?_, ?_⟩
  · rw [moduleEndOp_greenR_iff_ker_eq]
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff,
      Fin.forall_fin_two, Fin.forall_fin_two]
    constructor
    · rintro ⟨h0, -⟩
      refine ⟨by simp [fin2LinearSwap01], ?_⟩
      simpa [fin2LinearProj0, fin2LinearSwap01] using h0
    · rintro ⟨-, h1⟩
      refine ⟨?_, by simp [fin2LinearProj0]⟩
      simpa [fin2LinearProj0, fin2LinearSwap01] using h1
  · rw [moduleEndOp_greenL_iff_range_eq]
    intro h
    have hmem : fin2LinearProj0 (fun _ ↦ 1) ∈ LinearMap.range fin2LinearSwap01 :=
      h ▸ ⟨fun _ ↦ 1, rfl⟩
    obtain ⟨x, hx⟩ := hmem
    have h0 := congrFun hx 0
    simp [fin2LinearSwap01, fin2LinearProj0] at h0

/-- In `(Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ`, `fin2LinearProj0` and `fin2LinearSwap10` are
`GreenL`-related while failing `GreenR`. -/
theorem exists_greenL_and_not_greenR_moduleEndOp_fin2 :
    ∃ a b : (Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ, GreenL a b ∧ ¬ GreenR a b := by
  refine ⟨MulOpposite.op fin2LinearProj0, MulOpposite.op fin2LinearSwap10, ?_, ?_⟩
  · rw [moduleEndOp_greenL_iff_range_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨fun _ ↦ x 0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [fin2LinearSwap10, fin2LinearProj0]
    · rintro _ ⟨x, rfl⟩
      refine ⟨fun _ ↦ x 1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [fin2LinearSwap10, fin2LinearProj0]
  · rw [moduleEndOp_greenR_iff_ker_eq]
    intro h
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have he1 : e₁ ∈ LinearMap.ker fin2LinearProj0 := by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp [fin2LinearProj0, e₁]
    have he1' : fin2LinearSwap10 e₁ = 0 := LinearMap.mem_ker.mp (h ▸ he1)
    have h0 := congrFun he1' 0
    simp [fin2LinearSwap10, e₁] at h0

end Witnesses

end Semigroup
