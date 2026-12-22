/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Algebra.Group.FreeTopological
public import PaperLib.Topology.Algebra.RoelckeUniformity

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Free Uniform Topological Groups and Free Uniform Abelian Topological Groups

This module constructs the free uniform topological group
`PaperLib.UniformSpace.FreeUniformTopologicalGroup X` (`F(X, 𝒰)`) and the free uniform abelian
topological group `PaperLib.UniformSpace.FreeUniformAbelianTopologicalGroup X` (`A(X, 𝒰)`) over an
arbitrary uniform space `(X, 𝒰)`, establishes their uniform universal properties, functoriality,
and canonical abelianization, and proves their comparison with Markov's free topological groups
`MarkovFreeTopologicalGroup X` and `FreeAbelianTopologicalGroup X` (including topological
isomorphism over the fine uniformity `PaperLib.TopologicalSpace.fineUniformity X`). All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.UniformSpace.FreeUniformTopologicalGroup`: copy of `FreeGroup X` equipped with the
  finest group topology making `of` uniformly continuous into the bilateral uniformity
  `IsTopologicalGroup.twoSidedUniformSpace`.
* `PaperLib.UniformSpace.FreeUniformTopologicalGroup.lift`, `liftEquiv`, `map`, `congr`,
  `toFreeUniformAbelian`, `toMarkovFree`: universal lift, functoriality, canonical abelianization,
  and comparison homomorphism from `MarkovFreeTopologicalGroup X`.
* `PaperLib.UniformSpace.FreeUniformAbelianTopologicalGroup`: copy of `FreeAbelianGroup X` equipped
  with the finest additive group topology making `of` uniformly continuous into
  `IsTopologicalAddGroup.twoSidedUniformSpace`, together with `lift`, `liftEquiv`, `map`, `congr`,
  and `toFreeAbelian`.
* `PaperLib.TopologicalSpace.fineUniformity`: the finest uniformity inducing a topology at least as
  coarse as a given topology.
* `PaperLib.UniformSpace.FreeUniformTopologicalGroup.equivMarkovOfFineUniformity`,
  `PaperLib.UniformSpace.FreeUniformTopologicalGroup.equivMarkovOfCompletelyRegular`,
  `PaperLib.UniformSpace.FreeUniformAbelianTopologicalGroup.equivFreeAbelianOfFineUniformity`,
  `PaperLib.UniformSpace.FreeUniformAbelianTopologicalGroup.equivFreeAbelianOfCompletelyRegular`:
  topological group isomorphisms with Markov's free topological groups over the fine uniformity.

## Main results

* `PaperLib.UniformSpace.FreeUniformTopologicalGroup.continuous_iff_uniformContinuous_comp_of`:
  a group homomorphism out of `FreeUniformTopologicalGroup X` is continuous iff its restriction
  along `of` is uniformly continuous into the bilateral uniformity.
* `PaperLib.UniformSpace.FreeUniformTopologicalGroup.discreteTopology_of_discreteTopology`:
  discreteness over the discrete uniformity.
* `PaperLib.UniformSpace.FreeUniformAbelianTopologicalGroup`:
  `continuous_iff_uniformContinuous_comp_of` and `discreteTopology_of_discreteTopology`, additive
  analogues for `FreeUniformAbelianTopologicalGroup X`.
* `PaperLib.UniformSpace.FreeUniformTopologicalGroup.toFreeUniformAbelian_surjective`:
  surjectivity of the canonical abelianization.
* `PaperLib.TopologicalSpace.fineUniformity_toTopologicalSpace`,
  `PaperLib.TopologicalSpace.fineUniformity_toTopologicalSpace_of_completelyRegular`,
  `PaperLib.TopologicalSpace.Continuous.uniformContinuous_fineUniformity`: compatibility and
  universal property of `fineUniformity`.

## References

* A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Studies in Mathematics, Atlantis Press, 2008, `doi:10.2991/978-94-91216-35-0`.
* W. Roelcke and S. Dierolf, *Uniform Structures on Topological Groups and Their Quotients*,
  McGraw-Hill International Book Company, 1981, `Zbl 0489.22001`.
* A. Markov, *On free topological groups*, Izv. Akad. Nauk SSSR Ser. Mat. **9** (1945), 3–64,
  `Zbl 0061.04210`.
* Xuan Gong, Dekui Peng, *Cofinal types of topological groups*, arXiv:2605.25445 (2026) (source
  licensed under CC BY 4.0).

## Tags

free uniform topological group, free uniform abelian topological group, fine uniformity, bilateral
uniformity, Markov free topological group
-/

public section

universe u v w

open Filter Set Topology ContinuousMonoidHom
open scoped Uniformity

namespace PaperLib

section BilateralHelpers

@[to_additive uniformContinuous_comp_twoSided_induced_addHom]
private lemma uniformContinuous_comp_twoSided_induced_hom {X H G : Type*} [uX : UniformSpace X]
    [Group H] [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G]
    (φ : H →* G) (g : X → H)
    (hcomp : @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) (φ ∘ g)) :
    let tH : TopologicalSpace H := TopologicalSpace.induced φ tG
    let htH : IsTopologicalGroup H := isTopologicalGroup_induced φ
    @UniformContinuous X H uX (@IsTopologicalGroup.twoSidedUniformSpace H _ tH htH) g := by
  intro tH htH
  refine Filter.tendsto_def.mpr fun s hs ↦ ?_
  rcases (@IsTopologicalGroup.mem_uniformity_twoSided_iff H _ tH htH s).mp hs with
    ⟨U, hU, hUs⟩
  rw [nhds_induced] at hU
  rcases hU with ⟨V, hV, hVU⟩
  have hV1 : V ∈ 𝓝 (1 : G) := by simpa [map_one] using hV
  have hpre : { p : X × X | (φ (g p.1))⁻¹ * φ (g p.2) ∈ V ∧
      φ (g p.2) * (φ (g p.1))⁻¹ ∈ V } ∈ 𝓤 X :=
    hcomp (by
      rw [IsTopologicalGroup.mem_uniformity_twoSided_iff]
      exact ⟨V, hV1, Set.Subset.rfl⟩)
  refine Filter.mem_of_superset hpre ?_
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  apply hUs
  refine ⟨hVU ?_, hVU ?_⟩
  · change φ ((g x)⁻¹ * g y) ∈ V
    rw [map_mul, map_inv]
    exact h1
  · change φ (g y * (g x)⁻¹) ∈ V
    rw [map_mul, map_inv]
    exact h2

end BilateralHelpers

/-! ### Free uniform topological group -/

namespace UniformSpace

/-- The **free uniform topological group** `F(X, 𝒰)` over a uniform space `X`: a copy of the
abstract free group `FreeGroup X` equipped with the finest group topology making the canonical
insertion `of : X → FreeUniformTopologicalGroup X` uniformly continuous into the bilateral
uniformity `IsTopologicalGroup.twoSidedUniformSpace`. -/
@[ext]
structure FreeUniformTopologicalGroup (X : Type u) [UniformSpace X] : Type u where
  /-- Construct an element of `FreeUniformTopologicalGroup X` from `FreeGroup X`. -/
  ofFreeGroup ::
  /-- The underlying element of the abstract free group `FreeGroup X`. -/
  val : FreeGroup X

namespace FreeUniformTopologicalGroup

section Basic

variable {X : Type u} [uX : UniformSpace X]

/-- Group structure on `FreeUniformTopologicalGroup X`, inherited from `FreeGroup X`. -/
instance instGroup : Group (FreeUniformTopologicalGroup X) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  div a b := ⟨a.val / b.val⟩
  npow n a := ⟨a.val ^ n⟩
  zpow z a := ⟨a.val ^ z⟩
  mul_assoc a b c := congrArg ofFreeGroup (mul_assoc a.val b.val c.val)
  one_mul a := congrArg ofFreeGroup (one_mul a.val)
  mul_one a := congrArg ofFreeGroup (mul_one a.val)
  inv_mul_cancel a := congrArg ofFreeGroup (inv_mul_cancel a.val)
  div_eq_mul_inv a b := congrArg ofFreeGroup (div_eq_mul_inv a.val b.val)
  npow_zero a := congrArg ofFreeGroup (Monoid.npow_zero a.val)
  npow_succ n a := congrArg ofFreeGroup (Monoid.npow_succ n a.val)
  zpow_zero' a := congrArg ofFreeGroup (zpow_zero a.val)
  zpow_succ' n a := congrArg ofFreeGroup (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := congrArg ofFreeGroup (DivInvMonoid.zpow_neg' n a.val)

/-- Default inhabited instance on `FreeUniformTopologicalGroup X`. -/
instance instInhabited : Inhabited (FreeUniformTopologicalGroup X) := ⟨1⟩

/-- The canonical algebraic isomorphism between `FreeUniformTopologicalGroup X` and
`FreeGroup X`. -/
@[expose]
def toFreeGroup : FreeUniformTopologicalGroup X ≃* FreeGroup X where
  toFun := val
  invFun := ofFreeGroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The canonical insertion of generators `X → FreeUniformTopologicalGroup X`. -/
@[expose]
def of (x : X) : FreeUniformTopologicalGroup X := ⟨FreeGroup.of x⟩

@[simp]
theorem toFreeGroup_of (x : X) : toFreeGroup (of x) = FreeGroup.of x := rfl

@[simp]
theorem toFreeGroup_symm_of (x : X) : toFreeGroup.symm (FreeGroup.of x) = of x := rfl

/-- The canonical insertion `of : X → FreeUniformTopologicalGroup X` is injective. -/
theorem of_injective : Function.Injective (of : X → FreeUniformTopologicalGroup X) :=
  fun _ _ h ↦ FreeGroup.of_injective (congrArg val h)

@[simp]
theorem of_ne_one (x : X) : of x ≠ 1 := fun h ↦ FreeGroup.of_ne_one x (congrArg val h)

@[simp]
theorem one_ne_of (x : X) : (1 : FreeUniformTopologicalGroup X) ≠ of x :=
  (of_ne_one x).symm

/-- `FreeUniformTopologicalGroup X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (FreeUniformTopologicalGroup X) :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨⟨of x, 1, of_ne_one x⟩⟩

/-- `FreeUniformTopologicalGroup X` is trivial when `X` is empty. -/
instance instUnique [IsEmpty X] : Unique (FreeUniformTopologicalGroup X) where
  uniq a := FreeUniformTopologicalGroup.ext (Subsingleton.elim a.val 1)

/-- The subgroup generated by `Set.range of` is all of `FreeUniformTopologicalGroup X`. -/
theorem closure_range_of :
    Subgroup.closure (Set.range (of : X → FreeUniformTopologicalGroup X)) = ⊤ := by
  have h := congrArg (Subgroup.map toFreeGroup.symm.toMonoidHom) (FreeGroup.closure_range_of X)
  rw [MonoidHom.map_closure, ← Set.range_comp,
    Subgroup.map_top_of_surjective _ toFreeGroup.symm.surjective] at h
  exact h

/-- The finest group topology on `FreeUniformTopologicalGroup X` making `of` uniformly continuous
into the bilateral uniformity. -/
instance instTopologicalSpace : TopologicalSpace (FreeUniformTopologicalGroup X) :=
  ⨅ p : { t : TopologicalSpace (FreeUniformTopologicalGroup X) //
      ∃ ht : @IsTopologicalGroup (FreeUniformTopologicalGroup X) t _,
        @UniformContinuous X (FreeUniformTopologicalGroup X) uX
          (@IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X) _ t ht) of },
    p.val

/-- `FreeUniformTopologicalGroup X` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (FreeUniformTopologicalGroup X) :=
  isTopologicalGroup_iInf fun p ↦ p.property.choose

/-- The canonical insertion `of : X → FreeUniformTopologicalGroup X` is uniformly continuous into
the bilateral uniformity. -/
theorem uniformContinuous_of :
    @UniformContinuous X (FreeUniformTopologicalGroup X) uX
      (IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X)) of := by
  refine Filter.tendsto_def.mpr fun s hs ↦ ?_
  rcases (IsTopologicalGroup.mem_uniformity_twoSided_iff
    (G := FreeUniformTopologicalGroup X)).mp hs with ⟨U, hU, hUs⟩
  have hU_iInf : U ∈ @nhds (FreeUniformTopologicalGroup X) instTopologicalSpace 1 := hU
  rw [nhds_iInf, Filter.mem_iInf] at hU_iInf
  rcases hU_iInf with ⟨I, hI_fin, V, hV_mem, rfl⟩
  have : Finite I := hI_fin
  have hEach : ∀ i : I, { p : X × X | (of p.1)⁻¹ * of p.2 ∈ V i ∧
      of p.2 * (of p.1)⁻¹ ∈ V i } ∈ 𝓤 X := fun i ↦
    i.val.property.choose_spec (by
      rw [IsTopologicalGroup.mem_uniformity_twoSided_iff]
      exact ⟨V i, hV_mem i, Set.Subset.rfl⟩)
  refine Filter.mem_of_superset (Filter.iInter_mem.mpr hEach) ?_
  rintro p hp
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hp
  exact hUs ⟨Set.mem_iInter.mpr fun i ↦ (hp i).1, Set.mem_iInter.mpr fun i ↦ (hp i).2⟩

/-- The canonical insertion `of : X → FreeUniformTopologicalGroup X` is continuous. -/
@[continuity, fun_prop]
theorem continuous_of : Continuous (of : X → FreeUniformTopologicalGroup X) := by
  have hc := @UniformContinuous.continuous X (FreeUniformTopologicalGroup X) uX
    (IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X)) of
    (uniformContinuous_of (X := X))
  rwa [IsTopologicalGroup.twoSidedUniformSpace_toTopologicalSpace_eq] at hc

/-- The topology of `FreeUniformTopologicalGroup X` is finer than any group topology making `of`
uniformly continuous into the bilateral uniformity. -/
theorem topologicalSpace_le (t : TopologicalSpace (FreeUniformTopologicalGroup X))
    (ht : @IsTopologicalGroup (FreeUniformTopologicalGroup X) t _)
    (hof : @UniformContinuous X (FreeUniformTopologicalGroup X) uX
      (@IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X) _ t ht) of) :
    instTopologicalSpace ≤ t :=
  iInf_le (fun p : { t : TopologicalSpace (FreeUniformTopologicalGroup X) //
      ∃ ht : @IsTopologicalGroup (FreeUniformTopologicalGroup X) t _,
        @UniformContinuous X (FreeUniformTopologicalGroup X) uX
          (@IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X) _ t ht) of } ↦
      p.val)
    ⟨t, ht, hof⟩

end Basic

section HomExt

variable {X : Type u} [UniformSpace X]
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Extensionality for continuous homomorphisms out of `FreeUniformTopologicalGroup X`. -/
@[ext]
theorem hom_ext {φ ψ : FreeUniformTopologicalGroup X →ₜ* G}
    (h : ∀ x, φ (of x) = ψ (of x)) : φ = ψ := by
  apply ContinuousMonoidHom.toMonoidHom_injective
  have hcomp : φ.toMonoidHom.comp toFreeGroup.symm.toMonoidHom =
      ψ.toMonoidHom.comp toFreeGroup.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ h
  ext w
  exact congrArg (fun f : FreeGroup X →* G ↦ f w.val) hcomp

end HomExt

section UniversalProperty

variable {X : Type u} [uX : UniformSpace X]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A group homomorphism out of `FreeUniformTopologicalGroup X` into a topological group `G`
is continuous if and only if its precomposition with `of` is uniformly continuous into the
bilateral uniformity of `G`. -/
theorem continuous_iff_uniformContinuous_comp_of (φ : FreeUniformTopologicalGroup X →* G) :
    Continuous φ ↔
      @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) (φ ∘ of) := by
  refine ⟨fun hφ ↦ ?_, fun hcomp ↦ ?_⟩
  · exact @UniformContinuous.comp X (FreeUniformTopologicalGroup X) G uX
      (IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X))
      (IsTopologicalGroup.twoSidedUniformSpace G) (g := φ) (f := of)
      (IsTopologicalGroup.uniformContinuous_twoSided_of_continuous hφ)
      (uniformContinuous_of (X := X))
  · let t : TopologicalSpace (FreeUniformTopologicalGroup X) :=
      TopologicalSpace.induced φ ‹TopologicalSpace G›
    have ht : @IsTopologicalGroup (FreeUniformTopologicalGroup X) t _ :=
      isTopologicalGroup_induced φ
    have hof_uc : @UniformContinuous X (FreeUniformTopologicalGroup X) uX
        (@IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X) _ t ht) of :=
      uniformContinuous_comp_twoSided_induced_hom φ of hcomp
    exact continuous_iff_le_induced.mpr (topologicalSpace_le t ht hof_uc)

/-- Universal lift of a uniformly continuous map `f : X → G` into a topological group `G`
(equipped with its bilateral uniformity) to a continuous group homomorphism
`FreeUniformTopologicalGroup X →ₜ* G`. -/
@[expose]
def lift {f : X → G}
    (hf : @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) f) :
    FreeUniformTopologicalGroup X →ₜ* G where
  toMonoidHom := (FreeGroup.lift f).comp toFreeGroup.toMonoidHom
  continuous_toFun := by
    refine (continuous_iff_uniformContinuous_comp_of _).mpr ?_
    have hcomp : (⇑((FreeGroup.lift f).comp toFreeGroup.toMonoidHom)) ∘ of = f :=
      funext fun _ ↦ FreeGroup.lift_apply_of
    exact hcomp.symm ▸ hf

@[simp]
theorem lift_of {f : X → G}
    (hf : @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) f) (x : X) :
    lift hf (of x) = f x :=
  FreeGroup.lift_apply_of

/-- Uniqueness of the universal lift out of `FreeUniformTopologicalGroup X`. -/
theorem lift_unique {f : X → G}
    (hf : @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) f)
    (φ : FreeUniformTopologicalGroup X →ₜ* G) (hφ : ∀ x, φ (of x) = f x) :
    φ = lift hf :=
  hom_ext fun x ↦ (hφ x).trans (lift_of hf x).symm

/-- Lifting the canonical insertion `of` yields the identity homomorphism on
`FreeUniformTopologicalGroup X`. -/
@[simp]
theorem lift_of_eq_id :
    lift (uniformContinuous_of (X := X)) = ContinuousMonoidHom.id _ :=
  (lift_unique _ (ContinuousMonoidHom.id _) fun _ ↦ rfl).symm

/-- Composition with a continuous group homomorphism commutes with `lift`. -/
theorem comp_lift {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ψ : G →ₜ* H) {f : X → G}
    (hf : @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) f) :
    ψ.comp (lift hf) = lift (@UniformContinuous.comp X G H uX
      (IsTopologicalGroup.twoSidedUniformSpace G) (IsTopologicalGroup.twoSidedUniformSpace H)
      ψ f (IsTopologicalGroup.uniformContinuous_twoSided_of_continuous (f := ψ) ψ.continuous)
      hf) :=
  hom_ext fun x ↦ by simp

/-- Canonical equivalence between uniformly continuous maps `X → G` (into the bilateral
uniformity) and continuous group homomorphisms `FreeUniformTopologicalGroup X →ₜ* G`. -/
@[expose]
def liftEquiv :
    { f : X → G // @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) f } ≃
      (FreeUniformTopologicalGroup X →ₜ* G) where
  toFun f := lift f.property
  invFun φ := ⟨φ ∘ of, (continuous_iff_uniformContinuous_comp_of φ.toMonoidHom).mp φ.continuous⟩
  left_inv f := Subtype.ext (funext fun x ↦ lift_of f.property x)
  right_inv φ := (lift_unique _ φ fun _ ↦ rfl).symm

@[simp]
theorem liftEquiv_apply
    (f : { f : X → G // @UniformContinuous X G uX (IsTopologicalGroup.twoSidedUniformSpace G) f }) :
    liftEquiv f = lift f.property := rfl

@[simp]
theorem liftEquiv_symm_apply (φ : FreeUniformTopologicalGroup X →ₜ* G) (x : X) :
    (liftEquiv.symm φ).val x = φ (of x) := rfl

/-- Functorial action of a uniformly continuous map `f : X → Y` on free uniform topological
groups. -/
@[expose]
def map {Y : Type v} [uY : UniformSpace Y] {f : X → Y}
    (hf : @UniformContinuous X Y uX uY f) :
    FreeUniformTopologicalGroup X →ₜ* FreeUniformTopologicalGroup Y :=
  lift (G := FreeUniformTopologicalGroup Y)
    (@UniformContinuous.comp X Y (FreeUniformTopologicalGroup Y) uX uY
      (IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup Y))
      (g := @of Y uY) (f := f) (@uniformContinuous_of Y uY) hf)

@[simp]
theorem map_of {Y : Type v} [uY : UniformSpace Y] {f : X → Y}
    (hf : @UniformContinuous X Y uX uY f) (x : X) :
    map hf (of x) = of (f x) :=
  lift_of _ x

/-- The functorial action of the identity map is the identity homomorphism. -/
@[simp]
theorem map_id : map (uniformContinuous_id : UniformContinuous (id : X → X)) =
    ContinuousMonoidHom.id _ :=
  hom_ext fun x ↦ by simp

/-- Functoriality of `map` with respect to composition. -/
theorem map_comp {Y : Type v} [UniformSpace Y] {Z : Type w} [UniformSpace Z]
    {g : Y → Z} {f : X → Y} (hg : UniformContinuous g) (hf : UniformContinuous f) :
    map (hg.comp hf) = (map hg).comp (map hf) :=
  hom_ext fun x ↦ by simp

/-- Precomposing a `lift` with `map` lifts the composed map. -/
theorem lift_comp_map {Y : Type v} [UniformSpace Y] {f : X → Y} (hf : UniformContinuous f)
    {g : Y → G}
    (hg : @UniformContinuous Y G _ (IsTopologicalGroup.twoSidedUniformSpace G) g) :
    (lift hg).comp (map hf) = lift (@UniformContinuous.comp X Y G _ _
      (IsTopologicalGroup.twoSidedUniformSpace G) g f hg hf) :=
  hom_ext fun x ↦ by simp

/-- Uniform homeomorphisms induce topological group isomorphisms on free uniform topological
groups. -/
@[expose]
def congr {Y : Type v} [uY : UniformSpace Y] (e : X ≃ᵤ Y) :
    FreeUniformTopologicalGroup X ≃ₜ* FreeUniformTopologicalGroup Y where
  toFun := map (uY := uY) e.uniformContinuous
  invFun := map (uX := uY) (uY := uX) e.symm.uniformContinuous
  left_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map (uX := uY) (uY := uX) e.symm.uniformContinuous).comp
        (map (uY := uY) e.uniformContinuous))
      (ψ := ContinuousMonoidHom.id _) fun x ↦ by simp) w
  right_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map (uY := uY) e.uniformContinuous).comp
        (map (uX := uY) (uY := uX) e.symm.uniformContinuous))
      (ψ := ContinuousMonoidHom.id _) fun y ↦ by simp) w
  map_mul' := (map (uY := uY) e.uniformContinuous).map_mul
  continuous_toFun := (map (uY := uY) e.uniformContinuous).continuous
  continuous_invFun := (map (uX := uY) (uY := uX) e.symm.uniformContinuous).continuous

@[simp]
theorem congr_of {Y : Type v} [UniformSpace Y] (e : X ≃ᵤ Y) (x : X) :
    congr e (of x) = of (e x) :=
  map_of e.uniformContinuous x

@[simp]
theorem congr_symm {Y : Type v} [UniformSpace Y] (e : X ≃ᵤ Y) :
    (congr e).symm = congr e.symm := rfl

@[simp]
theorem congr_refl :
    congr (UniformEquiv.refl X) = ContinuousMulEquiv.refl (FreeUniformTopologicalGroup X) :=
  ContinuousMulEquiv.ext fun w ↦ DFunLike.congr_fun (map_id (X := X)) w

/-- Compatibility of `congr` with composition of uniform equivalences. -/
theorem congr_trans {Y : Type v} [UniformSpace Y] {Z : Type w} [UniformSpace Z]
    (e₁ : X ≃ᵤ Y) (e₂ : Y ≃ᵤ Z) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  ContinuousMulEquiv.ext fun w ↦
    DFunLike.congr_fun (map_comp e₂.uniformContinuous e₁.uniformContinuous) w

/-- If `X` carries the discrete uniformity, then `FreeUniformTopologicalGroup X` is discrete. -/
theorem discreteTopology_of_discreteTopology (hu : uX = ⊥) :
    DiscreteTopology (FreeUniformTopologicalGroup X) := by
  refine ⟨le_bot_iff.mp <| topologicalSpace_le ⊥
    (⊥ : GroupTopology (FreeUniformTopologicalGroup X)).toIsTopologicalGroup ?_⟩
  refine Filter.tendsto_def.mpr fun s hs ↦ ?_
  have hdiag : { p : X × X | p.1 = p.2 } ∈ 𝓤 X := by
    rw [hu]
    exact Filter.mem_principal.mpr fun _ h ↦ h
  refine Filter.mem_of_superset hdiag ?_
  rintro ⟨x, y⟩ (hxy : x = y)
  subst hxy
  exact @refl_mem_uniformity (FreeUniformTopologicalGroup X)
    (@IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X) _ ⊥
      (⊥ : GroupTopology (FreeUniformTopologicalGroup X)).toIsTopologicalGroup) (of x) s hs

end UniversalProperty

end FreeUniformTopologicalGroup

/-! ### Free uniform abelian topological group -/

/-- The **free uniform abelian topological group** `A(X, 𝒰)` over a uniform space `X`: a copy of
the abstract free abelian group `FreeAbelianGroup X` equipped with the finest additive group
topology making `of : X → FreeUniformAbelianTopologicalGroup X` uniformly continuous into the
bilateral uniformity `IsTopologicalAddGroup.twoSidedUniformSpace`. -/
@[ext]
structure FreeUniformAbelianTopologicalGroup (X : Type u) [UniformSpace X] : Type u where
  /-- Construct an element of `FreeUniformAbelianTopologicalGroup X` from `FreeAbelianGroup X`. -/
  ofFreeAbelianGroup ::
  /-- The underlying element of the abstract free abelian group `FreeAbelianGroup X`. -/
  val : FreeAddCommGroup X

namespace FreeUniformAbelianTopologicalGroup

section Basic

variable {X : Type u} [uX : UniformSpace X]

/-- Additive commutative group structure on `FreeUniformAbelianTopologicalGroup X`. -/
instance instAddCommGroup : AddCommGroup (FreeUniformAbelianTopologicalGroup X) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := congrArg ofFreeAbelianGroup (add_assoc a.val b.val c.val)
  zero_add a := congrArg ofFreeAbelianGroup (zero_add a.val)
  add_zero a := congrArg ofFreeAbelianGroup (add_zero a.val)
  nsmul_zero a := congrArg ofFreeAbelianGroup (zero_nsmul a.val)
  nsmul_succ n a := congrArg ofFreeAbelianGroup (succ_nsmul a.val n)
  zsmul_zero' a := congrArg ofFreeAbelianGroup (zero_zsmul a.val)
  zsmul_succ' n a := congrArg ofFreeAbelianGroup (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg ofFreeAbelianGroup (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg ofFreeAbelianGroup (neg_add_cancel a.val)
  add_comm a b := congrArg ofFreeAbelianGroup (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg ofFreeAbelianGroup (sub_eq_add_neg a.val b.val)

/-- Default inhabited instance on `FreeUniformAbelianTopologicalGroup X`. -/
instance instInhabited : Inhabited (FreeUniformAbelianTopologicalGroup X) := ⟨0⟩

/-- Canonical algebraic isomorphism with `FreeAbelianGroup X`. -/
@[expose]
def toFreeAbelianGroup : FreeUniformAbelianTopologicalGroup X ≃+ FreeAddCommGroup X where
  toFun := val
  invFun := ofFreeAbelianGroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The canonical insertion of generators `X → FreeUniformAbelianTopologicalGroup X`. -/
@[expose]
def of (x : X) : FreeUniformAbelianTopologicalGroup X := ⟨FreeAddCommGroup.of x⟩

@[simp]
theorem toFreeAbelianGroup_of (x : X) :
    toFreeAbelianGroup (of x) = FreeAddCommGroup.of x := rfl

@[simp]
theorem toFreeAbelianGroup_symm_of (x : X) :
    toFreeAbelianGroup.symm (FreeAddCommGroup.of x) = of x := rfl

/-- The canonical insertion `of : X → FreeUniformAbelianTopologicalGroup X` is injective. -/
theorem of_injective : Function.Injective (of : X → FreeUniformAbelianTopologicalGroup X) :=
  fun _ _ h ↦ FreeAddCommGroup.of_injective (congrArg val h)

@[simp]
theorem of_ne_zero (x : X) : of x ≠ 0 :=
  fun h ↦ FreeAddCommGroup.of_ne_zero x (congrArg val h)

@[simp]
theorem zero_ne_of (x : X) : (0 : FreeUniformAbelianTopologicalGroup X) ≠ of x :=
  (of_ne_zero x).symm

/-- `FreeUniformAbelianTopologicalGroup X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (FreeUniformAbelianTopologicalGroup X) :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨⟨of x, 0, of_ne_zero x⟩⟩

/-- `FreeUniformAbelianTopologicalGroup X` is trivial when `X` is empty. -/
instance instUnique [IsEmpty X] : Unique (FreeUniformAbelianTopologicalGroup X) where
  uniq a := FreeUniformAbelianTopologicalGroup.ext (Subsingleton.elim a.val 0)

/-- The additive subgroup generated by `Set.range of` is all of
`FreeUniformAbelianTopologicalGroup X`. -/
theorem closure_range_of :
    AddSubgroup.closure (Set.range (of : X → FreeUniformAbelianTopologicalGroup X)) = ⊤ := by
  refine eq_top_iff.mpr fun ⟨w⟩ hw ↦ ?_
  clear hw
  induction w using FreeAddCommGroup.induction_on with
  | zero => exact zero_mem _
  | of x => exact AddSubgroup.subset_closure ⟨x, rfl⟩
  | neg _ hx => exact neg_mem hx
  | add _ _ hx hy => exact add_mem hx hy

/-- The finest additive group topology on `FreeUniformAbelianTopologicalGroup X` making `of`
uniformly continuous into the bilateral uniformity. -/
instance instTopologicalSpace : TopologicalSpace (FreeUniformAbelianTopologicalGroup X) :=
  ⨅ p : { t : TopologicalSpace (FreeUniformAbelianTopologicalGroup X) //
      ∃ ht : @IsTopologicalAddGroup (FreeUniformAbelianTopologicalGroup X) t _,
        @UniformContinuous X (FreeUniformAbelianTopologicalGroup X) uX
          (@IsTopologicalAddGroup.twoSidedUniformSpace
            (FreeUniformAbelianTopologicalGroup X) _ t ht) of },
    p.val

/-- `FreeUniformAbelianTopologicalGroup X` is a topological additive group. -/
instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (FreeUniformAbelianTopologicalGroup X) :=
  isTopologicalAddGroup_iInf fun p ↦ p.property.choose

/-- The canonical insertion `of : X → FreeUniformAbelianTopologicalGroup X` is uniformly continuous
into the bilateral uniformity. -/
theorem uniformContinuous_of :
    @UniformContinuous X (FreeUniformAbelianTopologicalGroup X) uX
      (IsTopologicalAddGroup.twoSidedUniformSpace (FreeUniformAbelianTopologicalGroup X)) of := by
  refine Filter.tendsto_def.mpr fun s hs ↦ ?_
  rcases (IsTopologicalAddGroup.mem_uniformity_twoSided_iff
    (G := FreeUniformAbelianTopologicalGroup X)).mp hs with ⟨U, hU, hUs⟩
  have hU_iInf : U ∈ @nhds (FreeUniformAbelianTopologicalGroup X) instTopologicalSpace 0 := hU
  rw [nhds_iInf, Filter.mem_iInf] at hU_iInf
  rcases hU_iInf with ⟨I, hI_fin, V, hV_mem, rfl⟩
  have : Finite I := hI_fin
  have hEach : ∀ i : I, { p : X × X | -of p.1 + of p.2 ∈ V i ∧
      of p.2 + -of p.1 ∈ V i } ∈ 𝓤 X := fun i ↦
    i.val.property.choose_spec (by
      rw [IsTopologicalAddGroup.mem_uniformity_twoSided_iff]
      exact ⟨V i, hV_mem i, Set.Subset.rfl⟩)
  refine Filter.mem_of_superset (Filter.iInter_mem.mpr hEach) ?_
  rintro p hp
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hp
  exact hUs ⟨Set.mem_iInter.mpr fun i ↦ (hp i).1, Set.mem_iInter.mpr fun i ↦ (hp i).2⟩

/-- The canonical insertion `of : X → FreeUniformAbelianTopologicalGroup X` is continuous. -/
@[continuity, fun_prop]
theorem continuous_of : Continuous (of : X → FreeUniformAbelianTopologicalGroup X) := by
  have hc := @UniformContinuous.continuous X (FreeUniformAbelianTopologicalGroup X) uX
    (IsTopologicalAddGroup.twoSidedUniformSpace (FreeUniformAbelianTopologicalGroup X)) of
    (uniformContinuous_of (X := X))
  rwa [IsTopologicalAddGroup.twoSidedUniformSpace_toTopologicalSpace_eq] at hc

/-- The topology of `FreeUniformAbelianTopologicalGroup X` is finer than any additive group
topology making `of` uniformly continuous into the bilateral uniformity. -/
theorem topologicalSpace_le (t : TopologicalSpace (FreeUniformAbelianTopologicalGroup X))
    (ht : @IsTopologicalAddGroup (FreeUniformAbelianTopologicalGroup X) t _)
    (hof : @UniformContinuous X (FreeUniformAbelianTopologicalGroup X) uX
      (@IsTopologicalAddGroup.twoSidedUniformSpace
        (FreeUniformAbelianTopologicalGroup X) _ t ht) of) :
    instTopologicalSpace ≤ t :=
  iInf_le (fun p : { t : TopologicalSpace (FreeUniformAbelianTopologicalGroup X) //
      ∃ ht : @IsTopologicalAddGroup (FreeUniformAbelianTopologicalGroup X) t _,
        @UniformContinuous X (FreeUniformAbelianTopologicalGroup X) uX
          (@IsTopologicalAddGroup.twoSidedUniformSpace
            (FreeUniformAbelianTopologicalGroup X) _ t ht) of } ↦
      p.val)
    ⟨t, ht, hof⟩

end Basic

section HomExt

variable {X : Type u} [UniformSpace X]
variable {A : Type v} [AddCommGroup A] [TopologicalSpace A]

/-- Extensionality for continuous additive homomorphisms out of
`FreeUniformAbelianTopologicalGroup X`. -/
@[ext]
theorem hom_ext {φ ψ : FreeUniformAbelianTopologicalGroup X →ₜ+ A}
    (h : ∀ x, φ (of x) = ψ (of x)) : φ = ψ := by
  apply ContinuousAddMonoidHom.toAddMonoidHom_injective
  have hcomp : φ.toAddMonoidHom.comp toFreeAbelianGroup.symm.toAddMonoidHom =
      ψ.toAddMonoidHom.comp toFreeAbelianGroup.symm.toAddMonoidHom :=
    FreeAddCommGroup.lift_ext _ _ h
  ext w
  exact congrArg (fun f : FreeAddCommGroup X →+ A ↦ f w.val) hcomp

end HomExt

section UniversalProperty

variable {X : Type u} [uX : UniformSpace X]
variable {A : Type v} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- An additive group homomorphism out of `FreeUniformAbelianTopologicalGroup X` into a
topological abelian group `A` is continuous if and only if its precomposition with `of` is
uniformly continuous into the bilateral uniformity of `A`. -/
theorem continuous_iff_uniformContinuous_comp_of
    (φ : FreeUniformAbelianTopologicalGroup X →+ A) :
    Continuous φ ↔
      @UniformContinuous X A uX (IsTopologicalAddGroup.twoSidedUniformSpace A) (φ ∘ of) := by
  refine ⟨fun hφ ↦ ?_, fun hcomp ↦ ?_⟩
  · exact @UniformContinuous.comp X (FreeUniformAbelianTopologicalGroup X) A uX
      (IsTopologicalAddGroup.twoSidedUniformSpace (FreeUniformAbelianTopologicalGroup X))
      (IsTopologicalAddGroup.twoSidedUniformSpace A) (g := φ) (f := of)
      (IsTopologicalAddGroup.uniformContinuous_twoSided_of_continuous hφ)
      (uniformContinuous_of (X := X))
  · let t : TopologicalSpace (FreeUniformAbelianTopologicalGroup X) :=
      TopologicalSpace.induced φ ‹TopologicalSpace A›
    have ht : @IsTopologicalAddGroup (FreeUniformAbelianTopologicalGroup X) t _ :=
      isTopologicalAddGroup_induced φ
    have hof_uc : @UniformContinuous X (FreeUniformAbelianTopologicalGroup X) uX
        (@IsTopologicalAddGroup.twoSidedUniformSpace
          (FreeUniformAbelianTopologicalGroup X) _ t ht) of :=
      uniformContinuous_comp_twoSided_induced_addHom φ of hcomp
    exact continuous_iff_le_induced.mpr (topologicalSpace_le t ht hof_uc)

/-- Universal lift of a uniformly continuous map `f : X → A` into a topological abelian group `A`
to a continuous additive group homomorphism `FreeUniformAbelianTopologicalGroup X →ₜ+ A`. -/
@[expose]
def lift {f : X → A}
    (hf : @UniformContinuous X A uX (IsTopologicalAddGroup.twoSidedUniformSpace A) f) :
    FreeUniformAbelianTopologicalGroup X →ₜ+ A where
  toAddMonoidHom := (FreeAddCommGroup.lift f).comp toFreeAbelianGroup.toAddMonoidHom
  continuous_toFun := by
    refine (continuous_iff_uniformContinuous_comp_of _).mpr ?_
    have hcomp : (⇑((FreeAddCommGroup.lift f).comp toFreeAbelianGroup.toAddMonoidHom)) ∘ of = f :=
      funext (FreeAddCommGroup.lift_apply_of f)
    exact hcomp.symm ▸ hf

@[simp]
theorem lift_of {f : X → A}
    (hf : @UniformContinuous X A uX (IsTopologicalAddGroup.twoSidedUniformSpace A) f) (x : X) :
    lift hf (of x) = f x :=
  FreeAddCommGroup.lift_apply_of f x

/-- Uniqueness of the universal lift out of `FreeUniformAbelianTopologicalGroup X`. -/
theorem lift_unique {f : X → A}
    (hf : @UniformContinuous X A uX (IsTopologicalAddGroup.twoSidedUniformSpace A) f)
    (φ : FreeUniformAbelianTopologicalGroup X →ₜ+ A) (hφ : ∀ x, φ (of x) = f x) :
    φ = lift hf :=
  hom_ext fun x ↦ (hφ x).trans (lift_of hf x).symm

/-- Lifting the canonical insertion `of` yields the identity homomorphism on
`FreeUniformAbelianTopologicalGroup X`. -/
@[simp]
theorem lift_of_eq_id :
    lift (uniformContinuous_of (X := X)) = ContinuousAddMonoidHom.id _ :=
  (lift_unique _ (ContinuousAddMonoidHom.id _) fun _ ↦ rfl).symm

/-- Composition with a continuous additive group homomorphism commutes with `lift`. -/
theorem comp_lift {B : Type w} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (ψ : A →ₜ+ B) {f : X → A}
    (hf : @UniformContinuous X A uX (IsTopologicalAddGroup.twoSidedUniformSpace A) f) :
    ψ.comp (lift hf) = lift (@UniformContinuous.comp X A B uX
      (IsTopologicalAddGroup.twoSidedUniformSpace A) (IsTopologicalAddGroup.twoSidedUniformSpace B)
      ψ f (IsTopologicalAddGroup.uniformContinuous_twoSided_of_continuous (f := ψ) ψ.continuous)
      hf) :=
  hom_ext fun x ↦ by simp

/-- Canonical equivalence between uniformly continuous maps `X → A` (into the bilateral
uniformity) and continuous additive homomorphisms `FreeUniformAbelianTopologicalGroup X →ₜ+ A`. -/
@[expose]
def liftEquiv :
    { f : X → A // @UniformContinuous X A uX (IsTopologicalAddGroup.twoSidedUniformSpace A) f } ≃
      (FreeUniformAbelianTopologicalGroup X →ₜ+ A) where
  toFun f := lift f.property
  invFun φ :=
    ⟨φ ∘ of, (continuous_iff_uniformContinuous_comp_of φ.toAddMonoidHom).mp φ.continuous⟩
  left_inv f := Subtype.ext (funext fun x ↦ lift_of f.property x)
  right_inv φ := (lift_unique _ φ fun _ ↦ rfl).symm

@[simp]
theorem liftEquiv_apply
    (f : { f : X → A //
      @UniformContinuous X A uX (IsTopologicalAddGroup.twoSidedUniformSpace A) f }) :
    liftEquiv f = lift f.property := rfl

@[simp]
theorem liftEquiv_symm_apply (φ : FreeUniformAbelianTopologicalGroup X →ₜ+ A) (x : X) :
    (liftEquiv.symm φ).val x = φ (of x) := rfl

/-- Functorial action of a uniformly continuous map `f : X → Y` on free uniform abelian
topological groups. -/
@[expose]
def map {Y : Type v} [uY : UniformSpace Y] {f : X → Y}
    (hf : @UniformContinuous X Y uX uY f) :
    FreeUniformAbelianTopologicalGroup X →ₜ+ FreeUniformAbelianTopologicalGroup Y :=
  lift (A := FreeUniformAbelianTopologicalGroup Y)
    (@UniformContinuous.comp X Y (FreeUniformAbelianTopologicalGroup Y) uX uY
      (IsTopologicalAddGroup.twoSidedUniformSpace (FreeUniformAbelianTopologicalGroup Y))
      (g := @of Y uY) (f := f) (@uniformContinuous_of Y uY) hf)

@[simp]
theorem map_of {Y : Type v} [uY : UniformSpace Y] {f : X → Y}
    (hf : @UniformContinuous X Y uX uY f) (x : X) :
    map hf (of x) = of (f x) :=
  lift_of _ x

/-- The functorial action of the identity map is the identity additive homomorphism. -/
@[simp]
theorem map_id : map (uniformContinuous_id : UniformContinuous (id : X → X)) =
    ContinuousAddMonoidHom.id _ :=
  hom_ext fun x ↦ by simp

/-- Functoriality of `map` with respect to composition. -/
theorem map_comp {Y : Type v} [UniformSpace Y] {Z : Type w} [UniformSpace Z]
    {g : Y → Z} {f : X → Y} (hg : UniformContinuous g) (hf : UniformContinuous f) :
    map (hg.comp hf) = (map hg).comp (map hf) :=
  hom_ext fun x ↦ by simp

/-- Precomposing a `lift` with `map` lifts the composed map. -/
theorem lift_comp_map {Y : Type v} [UniformSpace Y] {f : X → Y} (hf : UniformContinuous f)
    {g : Y → A}
    (hg : @UniformContinuous Y A _ (IsTopologicalAddGroup.twoSidedUniformSpace A) g) :
    (lift hg).comp (map hf) = lift (@UniformContinuous.comp X Y A _ _
      (IsTopologicalAddGroup.twoSidedUniformSpace A) g f hg hf) :=
  hom_ext fun x ↦ by simp

/-- Uniform homeomorphisms induce topological additive group isomorphisms on free uniform
abelian topological groups. -/
@[expose]
def congr {Y : Type v} [uY : UniformSpace Y] (e : X ≃ᵤ Y) :
    FreeUniformAbelianTopologicalGroup X ≃ₜ+ FreeUniformAbelianTopologicalGroup Y where
  toFun := map (uY := uY) e.uniformContinuous
  invFun := map (uX := uY) (uY := uX) e.symm.uniformContinuous
  left_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map (uX := uY) (uY := uX) e.symm.uniformContinuous).comp
        (map (uY := uY) e.uniformContinuous))
      (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by simp) w
  right_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map (uY := uY) e.uniformContinuous).comp
        (map (uX := uY) (uY := uX) e.symm.uniformContinuous))
      (ψ := ContinuousAddMonoidHom.id _) fun y ↦ by simp) w
  map_add' := (map (uY := uY) e.uniformContinuous).map_add
  continuous_toFun := (map (uY := uY) e.uniformContinuous).continuous
  continuous_invFun := (map (uX := uY) (uY := uX) e.symm.uniformContinuous).continuous

@[simp]
theorem congr_of {Y : Type v} [UniformSpace Y] (e : X ≃ᵤ Y) (x : X) :
    congr e (of x) = of (e x) :=
  map_of e.uniformContinuous x

@[simp]
theorem congr_symm {Y : Type v} [UniformSpace Y] (e : X ≃ᵤ Y) :
    (congr e).symm = congr e.symm := rfl

@[simp]
theorem congr_refl :
    congr (UniformEquiv.refl X) =
      ContinuousAddEquiv.refl (FreeUniformAbelianTopologicalGroup X) :=
  ContinuousAddEquiv.ext fun w ↦ DFunLike.congr_fun (map_id (X := X)) w

/-- Compatibility of `congr` with composition of uniform equivalences. -/
theorem congr_trans {Y : Type v} [UniformSpace Y] {Z : Type w} [UniformSpace Z]
    (e₁ : X ≃ᵤ Y) (e₂ : Y ≃ᵤ Z) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  ContinuousAddEquiv.ext fun w ↦
    DFunLike.congr_fun (map_comp e₂.uniformContinuous e₁.uniformContinuous) w

/-- If `X` carries the discrete uniformity, then `FreeUniformAbelianTopologicalGroup X` is
discrete. -/
theorem discreteTopology_of_discreteTopology (hu : uX = ⊥) :
    DiscreteTopology (FreeUniformAbelianTopologicalGroup X) := by
  refine ⟨le_bot_iff.mp <| topologicalSpace_le ⊥
    (⊥ : AddGroupTopology (FreeUniformAbelianTopologicalGroup X)).toIsTopologicalAddGroup ?_⟩
  refine Filter.tendsto_def.mpr fun s hs ↦ ?_
  have hdiag : { p : X × X | p.1 = p.2 } ∈ 𝓤 X := by
    rw [hu]
    exact Filter.mem_principal.mpr fun _ h ↦ h
  refine Filter.mem_of_superset hdiag ?_
  rintro ⟨x, y⟩ (hxy : x = y)
  subst hxy
  exact @refl_mem_uniformity (FreeUniformAbelianTopologicalGroup X)
    (@IsTopologicalAddGroup.twoSidedUniformSpace (FreeUniformAbelianTopologicalGroup X) _ ⊥
      (⊥ : AddGroupTopology (FreeUniformAbelianTopologicalGroup X)).toIsTopologicalAddGroup)
    (of x) s hs

end UniversalProperty

end FreeUniformAbelianTopologicalGroup

/-! ### Canonical abelianization and fine-uniformity comparison -/

namespace FreeUniformTopologicalGroup

/-- The canonical continuous abelianization homomorphism from `FreeUniformTopologicalGroup X`
to `Multiplicative (FreeUniformAbelianTopologicalGroup X)`. -/
def toFreeUniformAbelian (X : Type u) [UniformSpace X] :
    FreeUniformTopologicalGroup X →ₜ* Multiplicative (FreeUniformAbelianTopologicalGroup X) :=
  lift (G := Multiplicative (FreeUniformAbelianTopologicalGroup X))
    (f := fun x ↦ Multiplicative.ofAdd (FreeUniformAbelianTopologicalGroup.of x))
    (FreeUniformAbelianTopologicalGroup.uniformContinuous_of (X := X))

section

variable {X : Type u} [uX : UniformSpace X]

@[simp]
theorem toFreeUniformAbelian_of (x : X) :
    toFreeUniformAbelian X (of x) =
      Multiplicative.ofAdd (FreeUniformAbelianTopologicalGroup.of x) :=
  lift_of _ x

/-- The canonical abelianization `toFreeUniformAbelian X` is surjective. -/
theorem toFreeUniformAbelian_surjective : Function.Surjective (toFreeUniformAbelian X) := by
  rintro ⟨a⟩
  have hmem : ∀ b : FreeAddCommGroup X,
      ∃ w : FreeUniformTopologicalGroup X,
        Multiplicative.toAdd (toFreeUniformAbelian X w) = ⟨b⟩ := by
    intro b
    induction b using FreeAddCommGroup.induction_on with
    | zero =>
      refine ⟨1, ?_⟩
      rw [map_one, toAdd_one]
      rfl
    | of x =>
      exact ⟨of x, by simp; rfl⟩
    | neg _ hx =>
      rcases hx with ⟨w, hw⟩
      refine ⟨w⁻¹, ?_⟩
      rw [map_inv, toAdd_inv, hw]
      rfl
    | add _ _ ha hb =>
      rcases ha with ⟨w₁, hw₁⟩
      rcases hb with ⟨w₂, hw₂⟩
      refine ⟨w₁ * w₂, ?_⟩
      rw [map_mul, toAdd_mul, hw₁, hw₂]
      rfl
  rcases hmem a with ⟨w, hw⟩
  exact ⟨w, FreeUniformAbelianTopologicalGroup.ext (congrArg
    FreeUniformAbelianTopologicalGroup.val hw)⟩

end

/-- The canonical continuous identity bijection from `MarkovFreeTopologicalGroup X` onto
`FreeUniformTopologicalGroup X`. -/
@[expose]
def toMarkovFree (X : Type u) [uX : UniformSpace X] :
    @MarkovFreeTopologicalGroup X uX.toTopologicalSpace →ₜ* @FreeUniformTopologicalGroup X uX :=
  @MarkovFreeTopologicalGroup.lift X uX.toTopologicalSpace (@FreeUniformTopologicalGroup X uX) _ _ _
    ⟨@of X uX, @continuous_of X uX⟩

section

variable {X : Type u} [uX : UniformSpace X]

@[simp]
theorem toMarkovFree_of (x : X) :
    toMarkovFree X (@MarkovFreeTopologicalGroup.of X uX.toTopologicalSpace x) = of x :=
  @MarkovFreeTopologicalGroup.lift_of X uX.toTopologicalSpace (@FreeUniformTopologicalGroup X uX)
    _ _ _ ⟨@of X uX, @continuous_of X uX⟩ x

/-- The canonical comparison homomorphism `toMarkovFree X` is bijective. -/
theorem toMarkovFree_bijective : Function.Bijective (toMarkovFree X) := by
  have hcomp : toFreeGroup.toMonoidHom.comp (toMarkovFree X).toMonoidHom =
      (@MarkovFreeTopologicalGroup.toFreeGroup X uX.toTopologicalSpace).toMonoidHom :=
    FreeGroup.ext_hom _ _ fun x ↦ by
      change toFreeGroup (toMarkovFree X (@MarkovFreeTopologicalGroup.of X _ x)) = FreeGroup.of x
      simp [toMarkovFree_of]
  have heq : (toMarkovFree X : MarkovFreeTopologicalGroup X → FreeUniformTopologicalGroup X) =
      toFreeGroup.symm ∘ (@MarkovFreeTopologicalGroup.toFreeGroup X uX.toTopologicalSpace) := by
    funext w
    exact toFreeGroup.injective (DFunLike.congr_fun hcomp w)
  rw [heq]
  exact toFreeGroup.symm.bijective.comp
    (@MarkovFreeTopologicalGroup.toFreeGroup X uX.toTopologicalSpace).bijective

end

end FreeUniformTopologicalGroup

namespace FreeUniformAbelianTopologicalGroup

/-- The canonical continuous identity bijection from `FreeAbelianTopologicalGroup X` onto
`FreeUniformAbelianTopologicalGroup X`. -/
@[expose]
def toFreeAbelian (X : Type u) [uX : UniformSpace X] :
    @FreeAbelianTopologicalGroup X uX.toTopologicalSpace →ₜ+
      @FreeUniformAbelianTopologicalGroup X uX :=
  @FreeAbelianTopologicalGroup.lift X uX.toTopologicalSpace
    (@FreeUniformAbelianTopologicalGroup X uX) _ _ _ ⟨@of X uX, @continuous_of X uX⟩

section

variable {X : Type u} [uX : UniformSpace X]

@[simp]
theorem toFreeAbelian_of (x : X) :
    toFreeAbelian X (@FreeAbelianTopologicalGroup.of X uX.toTopologicalSpace x) = of x :=
  @FreeAbelianTopologicalGroup.lift_of X uX.toTopologicalSpace
    (@FreeUniformAbelianTopologicalGroup X uX) _ _ _ ⟨@of X uX, @continuous_of X uX⟩ x

/-- The canonical comparison homomorphism `toFreeAbelian X` is bijective. -/
theorem toFreeAbelian_bijective : Function.Bijective (toFreeAbelian X) := by
  have hcomp : toFreeAbelianGroup.toAddMonoidHom.comp (toFreeAbelian X).toAddMonoidHom =
      (@FreeAbelianTopologicalGroup.toFreeAbelianGroup X uX.toTopologicalSpace).toAddMonoidHom :=
    FreeAddCommGroup.lift_ext _ _ fun x ↦ by
      change toFreeAbelianGroup (toFreeAbelian X (@FreeAbelianTopologicalGroup.of X _ x)) =
        FreeAddCommGroup.of x
      simp [toFreeAbelian_of]
  have heq :
      (toFreeAbelian X : FreeAbelianTopologicalGroup X → FreeUniformAbelianTopologicalGroup X) =
        toFreeAbelianGroup.symm ∘
          (@FreeAbelianTopologicalGroup.toFreeAbelianGroup X uX.toTopologicalSpace) := by
    funext w
    exact toFreeAbelianGroup.injective (DFunLike.congr_fun hcomp w)
  rw [heq]
  exact toFreeAbelianGroup.symm.bijective.comp
    (@FreeAbelianTopologicalGroup.toFreeAbelianGroup X uX.toTopologicalSpace).bijective

end

end FreeUniformAbelianTopologicalGroup

end UniformSpace

namespace TopologicalSpace

/-- The **fine (universal) uniformity** on a topological space `X`: the infimum (finest) of all
uniformities on `X` whose induced topology is at most `‹TopologicalSpace X›`. -/
@[expose, instance_reducible]
def fineUniformity (X : Type u) [t : TopologicalSpace X] : UniformSpace X :=
  ⨅ u : { u : UniformSpace X // t ≤ u.toTopologicalSpace }, u.val

/-- The fine uniformity induces the given topology whenever `X` is uniformizable. -/
theorem fineUniformity_toTopologicalSpace {X : Type u} [u₀ : UniformSpace X] :
    (@fineUniformity X u₀.toTopologicalSpace).toTopologicalSpace = u₀.toTopologicalSpace := by
  apply le_antisymm
  · rw [fineUniformity, _root_.UniformSpace.toTopologicalSpace_iInf]
    exact iInf_le_of_le ⟨u₀, le_rfl⟩ le_rfl
  · rw [fineUniformity, _root_.UniformSpace.toTopologicalSpace_iInf]
    exact le_iInf fun u ↦ u.property

/-- On any completely regular space (in particular any Tychonoff or compact Hausdorff space),
`PaperLib.TopologicalSpace.fineUniformity X` induces the original topology of `X`. -/
theorem fineUniformity_toTopologicalSpace_of_completelyRegular (X : Type u)
    [t : TopologicalSpace X] [CompletelyRegularSpace X] :
    (@fineUniformity X t).toTopologicalSpace = t := by
  obtain ⟨u, hu⟩ := CompletelyRegularSpace.exists_uniformSpace (X := X)
  exact hu ▸ @fineUniformity_toTopologicalSpace X u

/-- Any continuous map from `X` into a uniform space `Y` is uniformly continuous with respect
to `PaperLib.TopologicalSpace.fineUniformity X`. -/
theorem Continuous.uniformContinuous_fineUniformity {X : Type u} [t : TopologicalSpace X]
    {Y : Type v} [uY : UniformSpace Y] {f : X → Y} (hf : Continuous f) :
    @UniformContinuous X Y (fineUniformity X) uY f := by
  have hle : fineUniformity X ≤ uY.comap f :=
    iInf_le (fun u : { u : UniformSpace X // t ≤ u.toTopologicalSpace } ↦ u.val)
      ⟨uY.comap f, by
        rw [_root_.UniformSpace.toTopologicalSpace_comap]
        exact continuous_iff_le_induced.mp hf⟩
  exact uniformContinuous_comap.mono_left hle

end TopologicalSpace

namespace UniformSpace

namespace FreeUniformTopologicalGroup

/-- The canonical insertion `MarkovFreeTopologicalGroup.of` is uniformly continuous with respect
to `PaperLib.TopologicalSpace.fineUniformity X`. -/
theorem uniformContinuous_fineUniformity_markov (X : Type u) [t : TopologicalSpace X] :
    @UniformContinuous X (@MarkovFreeTopologicalGroup X t)
      (@TopologicalSpace.fineUniformity X t)
      (@IsTopologicalGroup.twoSidedUniformSpace (@MarkovFreeTopologicalGroup X t) _
        (@MarkovFreeTopologicalGroup.instTopologicalSpace X t)
        (@MarkovFreeTopologicalGroup.instIsTopologicalGroup X t))
      (@MarkovFreeTopologicalGroup.of X t) :=
  @TopologicalSpace.Continuous.uniformContinuous_fineUniformity X t
    (@MarkovFreeTopologicalGroup X t)
    (@IsTopologicalGroup.twoSidedUniformSpace (@MarkovFreeTopologicalGroup X t) _
      (@MarkovFreeTopologicalGroup.instTopologicalSpace X t)
      (@MarkovFreeTopologicalGroup.instIsTopologicalGroup X t))
    (@MarkovFreeTopologicalGroup.of X t)
    (@MarkovFreeTopologicalGroup.continuous_of X t)

/-- Over the fine uniformity `PaperLib.TopologicalSpace.fineUniformity X` of a uniformizable
space `X`, `FreeUniformTopologicalGroup X` is topologically isomorphic to
`MarkovFreeTopologicalGroup X`. -/
@[expose]
def equivMarkovOfFineUniformity (X : Type u) [u₀ : UniformSpace X] :
    @MarkovFreeTopologicalGroup X
        (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace).toTopologicalSpace ≃ₜ*
      @FreeUniformTopologicalGroup X (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) :=
  let uFine := @TopologicalSpace.fineUniformity X u₀.toTopologicalSpace
  let tFine := uFine.toTopologicalSpace
  have htFine : tFine = u₀.toTopologicalSpace :=
    @TopologicalSpace.fineUniformity_toTopologicalSpace X u₀
  have hFineEq : @TopologicalSpace.fineUniformity X tFine = uFine :=
    congrArg (fun t ↦ @TopologicalSpace.fineUniformity X t) htFine
  let toF := @toMarkovFree X uFine
  let invF := lift (uX := uFine) (G := @MarkovFreeTopologicalGroup X tFine)
    (f := @MarkovFreeTopologicalGroup.of X tFine)
    (hFineEq ▸ uniformContinuous_fineUniformity_markov X)
  { toFun := toF
    invFun := invF
    left_inv := fun w ↦ DFunLike.congr_fun
      (@MarkovFreeTopologicalGroup.hom_ext X tFine (@MarkovFreeTopologicalGroup X tFine) _ _
        (φ := invF.comp toF) (ψ := ContinuousMonoidHom.id _) fun x ↦ by
          change invF (toF (@MarkovFreeTopologicalGroup.of X tFine x)) =
            @MarkovFreeTopologicalGroup.of X tFine x
          dsimp only [toF, invF]
          rw [toMarkovFree_of, lift_of]) w
    right_inv := fun w ↦ DFunLike.congr_fun
      (@hom_ext X uFine (@FreeUniformTopologicalGroup X uFine) _ _
        (φ := toF.comp invF) (ψ := ContinuousMonoidHom.id _) fun x ↦ by
          change toF (invF (@of X uFine x)) = @of X uFine x
          dsimp only [toF, invF]
          rw [lift_of, toMarkovFree_of]) w
    map_mul' := toF.map_mul
    continuous_toFun := toF.continuous
    continuous_invFun := invF.continuous }

@[simp]
theorem equivMarkovOfFineUniformity_of (X : Type u) [u₀ : UniformSpace X] (x : X) :
    equivMarkovOfFineUniformity X (@MarkovFreeTopologicalGroup.of X _ x) =
      @of X (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) x :=
  @toMarkovFree_of X (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) x

@[simp]
theorem equivMarkovOfFineUniformity_symm_of (X : Type u) [u₀ : UniformSpace X] (x : X) :
    (equivMarkovOfFineUniformity X).symm
        (@of X (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) x) =
      @MarkovFreeTopologicalGroup.of X
        (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace).toTopologicalSpace x :=
  (equivMarkovOfFineUniformity X).symm_apply_eq.mpr
    (equivMarkovOfFineUniformity_of X x).symm

/-- For any completely regular space `X` (in particular any Tychonoff or compact Hausdorff space),
`MarkovFreeTopologicalGroup X` is topologically isomorphic to `FreeUniformTopologicalGroup X` over
the fine uniformity `PaperLib.TopologicalSpace.fineUniformity X`. -/
@[expose]
def equivMarkovOfCompletelyRegular (X : Type u) [t : TopologicalSpace X]
    [CompletelyRegularSpace X] :
    MarkovFreeTopologicalGroup X ≃ₜ*
      @FreeUniformTopologicalGroup X (TopologicalSpace.fineUniformity X) :=
  let uFine := @TopologicalSpace.fineUniformity X t
  have htFine : uFine.toTopologicalSpace = t :=
    TopologicalSpace.fineUniformity_toTopologicalSpace_of_completelyRegular X
  let toF : MarkovFreeTopologicalGroup X →ₜ* @FreeUniformTopologicalGroup X uFine :=
    @MarkovFreeTopologicalGroup.lift X t (@FreeUniformTopologicalGroup X uFine) _ _ _
      ⟨@of X uFine, htFine ▸ @continuous_of X uFine⟩
  let invF : @FreeUniformTopologicalGroup X uFine →ₜ* MarkovFreeTopologicalGroup X :=
    lift (uX := uFine) (G := MarkovFreeTopologicalGroup X)
      (f := MarkovFreeTopologicalGroup.of)
      (uniformContinuous_fineUniformity_markov X)
  { toFun := toF
    invFun := invF
    left_inv := fun w ↦ DFunLike.congr_fun
      (MarkovFreeTopologicalGroup.hom_ext
        (φ := invF.comp toF) (ψ := ContinuousMonoidHom.id _) fun x ↦ by
          change invF (toF (MarkovFreeTopologicalGroup.of x)) = MarkovFreeTopologicalGroup.of x
          dsimp only [toF, invF]
          rw [MarkovFreeTopologicalGroup.lift_of, ContinuousMap.coe_mk, lift_of]) w
    right_inv := fun w ↦ DFunLike.congr_fun
      (@hom_ext X uFine (@FreeUniformTopologicalGroup X uFine) _ _
        (φ := toF.comp invF) (ψ := ContinuousMonoidHom.id _) fun x ↦ by
          change toF (invF (@of X uFine x)) = @of X uFine x
          dsimp only [toF, invF]
          rw [lift_of, MarkovFreeTopologicalGroup.lift_of, ContinuousMap.coe_mk]) w
    map_mul' := toF.map_mul
    continuous_toFun := toF.continuous
    continuous_invFun := invF.continuous }

@[simp]
theorem equivMarkovOfCompletelyRegular_of (X : Type u) [t : TopologicalSpace X]
    [CompletelyRegularSpace X] (x : X) :
    equivMarkovOfCompletelyRegular X (MarkovFreeTopologicalGroup.of x) =
      @of X (TopologicalSpace.fineUniformity X) x := by
  let uFine := @TopologicalSpace.fineUniformity X t
  have htFine : uFine.toTopologicalSpace = t :=
    TopologicalSpace.fineUniformity_toTopologicalSpace_of_completelyRegular X
  change (@MarkovFreeTopologicalGroup.lift X t (@FreeUniformTopologicalGroup X uFine) _ _ _
      ⟨@of X uFine, htFine ▸ @continuous_of X uFine⟩) (MarkovFreeTopologicalGroup.of x) = _
  rw [MarkovFreeTopologicalGroup.lift_of]
  rfl

@[simp]
theorem equivMarkovOfCompletelyRegular_symm_of (X : Type u) [TopologicalSpace X]
    [CompletelyRegularSpace X] (x : X) :
    (equivMarkovOfCompletelyRegular X).symm (@of X (TopologicalSpace.fineUniformity X) x) =
      MarkovFreeTopologicalGroup.of x :=
  (equivMarkovOfCompletelyRegular X).symm_apply_eq.mpr
    (equivMarkovOfCompletelyRegular_of X x).symm

end FreeUniformTopologicalGroup

namespace FreeUniformAbelianTopologicalGroup

/-- The canonical insertion `FreeAbelianTopologicalGroup.of` is uniformly continuous with respect
to `PaperLib.TopologicalSpace.fineUniformity X`. -/
theorem uniformContinuous_fineUniformity_freeAbelian (X : Type u) [t : TopologicalSpace X] :
    @UniformContinuous X (@FreeAbelianTopologicalGroup X t)
      (@TopologicalSpace.fineUniformity X t)
      (@IsTopologicalAddGroup.twoSidedUniformSpace (@FreeAbelianTopologicalGroup X t) _
        (@FreeAbelianTopologicalGroup.instTopologicalSpace X t)
        (@FreeAbelianTopologicalGroup.instIsTopologicalAddGroup X t))
      (@FreeAbelianTopologicalGroup.of X t) :=
  @TopologicalSpace.Continuous.uniformContinuous_fineUniformity X t
    (@FreeAbelianTopologicalGroup X t)
    (@IsTopologicalAddGroup.twoSidedUniformSpace (@FreeAbelianTopologicalGroup X t) _
      (@FreeAbelianTopologicalGroup.instTopologicalSpace X t)
      (@FreeAbelianTopologicalGroup.instIsTopologicalAddGroup X t))
    (@FreeAbelianTopologicalGroup.of X t)
    (@FreeAbelianTopologicalGroup.continuous_of X t)

/-- Over the fine uniformity `PaperLib.TopologicalSpace.fineUniformity X` of a uniformizable
space `X`, `FreeUniformAbelianTopologicalGroup X` is topologically isomorphic to
`FreeAbelianTopologicalGroup X`. -/
@[expose]
def equivFreeAbelianOfFineUniformity (X : Type u) [u₀ : UniformSpace X] :
    @FreeAbelianTopologicalGroup X
        (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace).toTopologicalSpace ≃ₜ+
      @FreeUniformAbelianTopologicalGroup X
        (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) :=
  let uFine := @TopologicalSpace.fineUniformity X u₀.toTopologicalSpace
  let tFine := uFine.toTopologicalSpace
  have htFine : tFine = u₀.toTopologicalSpace :=
    @TopologicalSpace.fineUniformity_toTopologicalSpace X u₀
  have hFineEq : @TopologicalSpace.fineUniformity X tFine = uFine :=
    congrArg (fun t ↦ @TopologicalSpace.fineUniformity X t) htFine
  let toA := @toFreeAbelian X uFine
  let invA := lift (uX := uFine) (A := @FreeAbelianTopologicalGroup X tFine)
    (f := @FreeAbelianTopologicalGroup.of X tFine)
    (hFineEq ▸ uniformContinuous_fineUniformity_freeAbelian X)
  { toFun := toA
    invFun := invA
    left_inv := fun w ↦ DFunLike.congr_fun
      (@FreeAbelianTopologicalGroup.hom_ext X tFine (@FreeAbelianTopologicalGroup X tFine) _ _
        (φ := invA.comp toA) (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
          change invA (toA (@FreeAbelianTopologicalGroup.of X tFine x)) =
            @FreeAbelianTopologicalGroup.of X tFine x
          dsimp only [toA, invA]
          rw [toFreeAbelian_of, lift_of]) w
    right_inv := fun w ↦ DFunLike.congr_fun
      (@hom_ext X uFine (@FreeUniformAbelianTopologicalGroup X uFine) _ _
        (φ := toA.comp invA) (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
          change toA (invA (@of X uFine x)) = @of X uFine x
          dsimp only [toA, invA]
          rw [lift_of, toFreeAbelian_of]) w
    map_add' := toA.map_add
    continuous_toFun := toA.continuous
    continuous_invFun := invA.continuous }

@[simp]
theorem equivFreeAbelianOfFineUniformity_of (X : Type u) [u₀ : UniformSpace X] (x : X) :
    equivFreeAbelianOfFineUniformity X (@FreeAbelianTopologicalGroup.of X _ x) =
      @of X (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) x :=
  @toFreeAbelian_of X (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) x

@[simp]
theorem equivFreeAbelianOfFineUniformity_symm_of (X : Type u) [u₀ : UniformSpace X] (x : X) :
    (equivFreeAbelianOfFineUniformity X).symm
        (@of X (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace) x) =
      @FreeAbelianTopologicalGroup.of X
        (@TopologicalSpace.fineUniformity X u₀.toTopologicalSpace).toTopologicalSpace x :=
  (equivFreeAbelianOfFineUniformity X).symm_apply_eq.mpr
    (equivFreeAbelianOfFineUniformity_of X x).symm

/-- For any completely regular space `X` (in particular any Tychonoff or compact Hausdorff space),
`FreeAbelianTopologicalGroup X` is topologically isomorphic to
`FreeUniformAbelianTopologicalGroup X` over the fine uniformity
`PaperLib.TopologicalSpace.fineUniformity X`. -/
@[expose]
def equivFreeAbelianOfCompletelyRegular (X : Type u) [t : TopologicalSpace X]
    [CompletelyRegularSpace X] :
    FreeAbelianTopologicalGroup X ≃ₜ+
      @FreeUniformAbelianTopologicalGroup X (TopologicalSpace.fineUniformity X) :=
  let uFine := @TopologicalSpace.fineUniformity X t
  have htFine : uFine.toTopologicalSpace = t :=
    TopologicalSpace.fineUniformity_toTopologicalSpace_of_completelyRegular X
  let toA : FreeAbelianTopologicalGroup X →ₜ+ @FreeUniformAbelianTopologicalGroup X uFine :=
    @FreeAbelianTopologicalGroup.lift X t (@FreeUniformAbelianTopologicalGroup X uFine) _ _ _
      ⟨@of X uFine, htFine ▸ @continuous_of X uFine⟩
  let invA : @FreeUniformAbelianTopologicalGroup X uFine →ₜ+ FreeAbelianTopologicalGroup X :=
    lift (uX := uFine) (A := FreeAbelianTopologicalGroup X)
      (f := FreeAbelianTopologicalGroup.of)
      (uniformContinuous_fineUniformity_freeAbelian X)
  { toFun := toA
    invFun := invA
    left_inv := fun w ↦ DFunLike.congr_fun
      (FreeAbelianTopologicalGroup.hom_ext
        (φ := invA.comp toA) (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
          change invA (toA (FreeAbelianTopologicalGroup.of x)) = FreeAbelianTopologicalGroup.of x
          dsimp only [toA, invA]
          rw [FreeAbelianTopologicalGroup.lift_of, ContinuousMap.coe_mk, lift_of]) w
    right_inv := fun w ↦ DFunLike.congr_fun
      (@hom_ext X uFine (@FreeUniformAbelianTopologicalGroup X uFine) _ _
        (φ := toA.comp invA) (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
          change toA (invA (@of X uFine x)) = @of X uFine x
          dsimp only [toA, invA]
          rw [lift_of, FreeAbelianTopologicalGroup.lift_of, ContinuousMap.coe_mk]) w
    map_add' := toA.map_add
    continuous_toFun := toA.continuous
    continuous_invFun := invA.continuous }

@[simp]
theorem equivFreeAbelianOfCompletelyRegular_of (X : Type u) [t : TopologicalSpace X]
    [CompletelyRegularSpace X] (x : X) :
    equivFreeAbelianOfCompletelyRegular X (FreeAbelianTopologicalGroup.of x) =
      @of X (TopologicalSpace.fineUniformity X) x := by
  let uFine := @TopologicalSpace.fineUniformity X t
  have htFine : uFine.toTopologicalSpace = t :=
    TopologicalSpace.fineUniformity_toTopologicalSpace_of_completelyRegular X
  change (@FreeAbelianTopologicalGroup.lift X t (@FreeUniformAbelianTopologicalGroup X uFine) _ _ _
      ⟨@of X uFine, htFine ▸ @continuous_of X uFine⟩) (FreeAbelianTopologicalGroup.of x) = _
  rw [FreeAbelianTopologicalGroup.lift_of]
  rfl

@[simp]
theorem equivFreeAbelianOfCompletelyRegular_symm_of (X : Type u) [TopologicalSpace X]
    [CompletelyRegularSpace X] (x : X) :
    (equivFreeAbelianOfCompletelyRegular X).symm (@of X (TopologicalSpace.fineUniformity X) x) =
      FreeAbelianTopologicalGroup.of x :=
  (equivFreeAbelianOfCompletelyRegular X).symm_apply_eq.mpr
    (equivFreeAbelianOfCompletelyRegular_of X x).symm

end FreeUniformAbelianTopologicalGroup

end UniformSpace

end PaperLib
