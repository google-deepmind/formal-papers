module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Flat Dimension of Modules over Commutative Rings

Homological theory of flat dimension for modules over a commutative ring, following the
`WithBot ℕ∞` conventions of `CategoryTheory.projectiveDimension` and `TauCeti.globalDimension`.
The bridge to `Tor`-based `ModuleCat.flatDimension` and `Ring.weakGlobalDimension` is developed in
`PaperLib.RingTheory.FinitisticDimension.WeakGlobalDimension`.

## Main declarations

* `Module.HasFlatDimensionLE`, `Module.flatDimension`: flat dimension predicate and `WithBot ℕ∞`
  value, with unfolding, monotonicity, subsingleton, and equivalence invariance API.
* `Module.hasFlatDimensionLE_succ_iff_ker`: flat Schanuel / syzygy invariance.
* `Module.hasFlatDimensionLE_ulift_iff`, `Module.flatDimension_ulift`: universe invariance.
* `Module.HasFlatDimensionLE.of_hasProjectiveDimensionLE`,
  `Module.flatDimension_le_projectiveDimension`: comparison with projective dimension.
* `Module.HasFlatDimensionLE.of_exact_middle`, `Module.HasFlatDimensionLE.of_exact_right`,
  `Module.HasFlatDimensionLE.of_exact_left`, `Module.HasFlatDimensionLE.of_retract`,
  `Module.flatDimension_prod`: short exact sequence, retract, and product formulas.
* `Module.HasFlatDimensionLE.baseChange`, `Module.HasFlatDimensionLE.localizedModule`,
  `Module.HasFlatDimensionLE.restrictScalars`, `Module.hasFlatDimensionLE_iff_forall_isMaximal`,
  `Module.hasFlatDimensionLE_prodRing_iff`: base change, localization, restriction of scalars,
  local-to-global principle, and product-ring decomposition.
* `Module.flatDimension_int_zmod_two`, `Module.flatDimension_int_rat`,
  `Module.not_projective_int_rat`: non-vacuity and separation witnesses.
-/

@[expose] public section

universe v v' u u' w

open TensorProduct LinearMap Submodule CategoryTheory

/-! ### Flatness in short exact sequences (private helpers) -/

section FlatExactHelpers

variable {R : Type u} [CommRing R]

section ExactFlat

variable {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

private theorem flat_of_exact_left {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    [Module.Flat R B] [Module.Flat R C] : Module.Flat R A := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  have h1 := LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg I
  have h2 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) I.subtype I.subtype_injective
  have hcomm : (f.lTensor R).comp (I.subtype.rTensor A) =
      (I.subtype.rTensor B).comp (f.lTensor I) := by ext i a; simp
  have h3 : Function.Injective ((f.lTensor R).comp (I.subtype.rTensor A)) := by
    rw [hcomm]; exact h2.comp h1
  exact (I.subtype.lTensor_inj_iff_rTensor_inj A).mpr (Function.Injective.of_comp h3)

private theorem flat_of_exact_middle {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    [Module.Flat R A] [Module.Flat R C] : Module.Flat R B := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hgI : (g.lTensor I) x = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := C) I.subtype I.subtype_injective
    have hcomm : (I.subtype.rTensor C) ((g.lTensor I) x) =
        (g.lTensor R) ((I.subtype.rTensor B) x) := by
      change ((I.subtype.rTensor C).comp (g.lTensor I)) x =
        ((g.lTensor R).comp (I.subtype.rTensor B)) x
      congr 1; ext i b; simp
    rw [hcomm, hx, map_zero, map_zero]
  obtain ⟨y, rfl⟩ := (_root_.lTensor_exact I hfg hg x).mp hgI
  have hcommA : (f.lTensor R) ((I.subtype.rTensor A) y) = 0 := by
    have hsq : (f.lTensor R).comp (I.subtype.rTensor A) =
        (I.subtype.rTensor B).comp (f.lTensor I) := by ext i a; simp
    have hsqy : ((f.lTensor R).comp (I.subtype.rTensor A)) y =
        ((I.subtype.rTensor B).comp (f.lTensor I)) y := by rw [hsq]
    simpa only [LinearMap.comp_apply, hx] using hsqy
  have hy0 : (I.subtype.rTensor A) y = 0 :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R) f hf (by simpa using hcommA)
  have hy : y = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) I.subtype I.subtype_injective
      (by simpa using hy0)
  simp [hy]

end ExactFlat

section Pullback

variable {F₁ F₂ M : Type*} [AddCommGroup F₁] [Module R F₁]
  [AddCommGroup F₂] [Module R F₂] [AddCommGroup M] [Module R M]

private def pullbackSubmodule (f₁ : F₁ →ₗ[R] M) (f₂ : F₂ →ₗ[R] M) : Submodule R (F₁ × F₂) :=
  LinearMap.ker (f₁.comp (LinearMap.fst R F₁ F₂) - f₂.comp (LinearMap.snd R F₁ F₂))

private def pullbackFst (f₁ : F₁ →ₗ[R] M) (f₂ : F₂ →ₗ[R] M) :
    pullbackSubmodule f₁ f₂ →ₗ[R] F₁ :=
  (LinearMap.fst R F₁ F₂).comp (pullbackSubmodule f₁ f₂).subtype

private def pullbackSnd (f₁ : F₁ →ₗ[R] M) (f₂ : F₂ →ₗ[R] M) :
    pullbackSubmodule f₁ f₂ →ₗ[R] F₂ :=
  (LinearMap.snd R F₁ F₂).comp (pullbackSubmodule f₁ f₂).subtype

private lemma mem_pullbackSubmodule_iff {f₁ : F₁ →ₗ[R] M} {f₂ : F₂ →ₗ[R] M} {p : F₁ × F₂} :
    p ∈ pullbackSubmodule f₁ f₂ ↔ f₁ p.1 = f₂ p.2 := by simp [pullbackSubmodule, sub_eq_zero]

private lemma pullbackFst_surjective (f₁ : F₁ →ₗ[R] M) {f₂ : F₂ →ₗ[R] M}
    (hf₂ : Function.Surjective f₂) : Function.Surjective (pullbackFst f₁ f₂) := fun x ↦ by
  obtain ⟨y, hy⟩ := hf₂ (f₁ x); exact ⟨⟨(x, y), mem_pullbackSubmodule_iff.mpr hy.symm⟩, rfl⟩

private lemma pullbackSnd_surjective {f₁ : F₁ →ₗ[R] M} (hf₁ : Function.Surjective f₁)
    (f₂ : F₂ →ₗ[R] M) : Function.Surjective (pullbackSnd f₁ f₂) := fun y ↦ by
  obtain ⟨x, hx⟩ := hf₁ (f₂ y); exact ⟨⟨(x, y), mem_pullbackSubmodule_iff.mpr hx⟩, rfl⟩

private def kerPullbackFstEquiv (f₁ : F₁ →ₗ[R] M) (f₂ : F₂ →ₗ[R] M) :
    LinearMap.ker (pullbackFst f₁ f₂) ≃ₗ[R] LinearMap.ker f₂ where
  toFun p := ⟨p.val.val.2, by
    have h1 : p.val.val.1 = 0 := p.property
    simpa [h1] using (mem_pullbackSubmodule_iff.mp p.val.property).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨(0, y.val), mem_pullbackSubmodule_iff.mpr (by simp)⟩, rfl⟩
  left_inv p := by ext <;> [exact p.property.symm; rfl]
  right_inv _ := rfl

private def kerPullbackSndEquiv (f₁ : F₁ →ₗ[R] M) (f₂ : F₂ →ₗ[R] M) :
    LinearMap.ker (pullbackSnd f₁ f₂) ≃ₗ[R] LinearMap.ker f₁ where
  toFun p := ⟨p.val.val.1, by
    have h1 : p.val.val.2 = 0 := p.property
    simpa [h1] using mem_pullbackSubmodule_iff.mp p.val.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨⟨(x.val, 0), mem_pullbackSubmodule_iff.mpr (by simp)⟩, rfl⟩
  left_inv p := by ext <;> [rfl; exact p.property.symm]
  right_inv _ := rfl

end Pullback

private theorem flat_prod_iff {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Module.Flat R (M × N) ↔ Module.Flat R M ∧ Module.Flat R N := by
  refine ⟨fun _ ↦ ⟨Module.Flat.of_retract (LinearMap.inl R M N) (LinearMap.fst R M N)
        (by ext; simp),
      Module.Flat.of_retract (LinearMap.inr R M N) (LinearMap.snd R M N) (by ext; simp)⟩, ?_⟩
  rintro ⟨_, _⟩
  exact flat_of_exact_middle (f := LinearMap.inl R M N) (g := LinearMap.snd R M N)
    (fun _ _ h ↦ congrArg Prod.fst h) Prod.snd_surjective (fun x ↦ by
      simp only [LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
      exact ⟨fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]⟩)

private theorem flat_of_subsingleton {M : Type*} [AddCommGroup M] [Module R M]
    [Subsingleton M] : Module.Flat R M :=
  Module.Flat.of_retract (0 : M →ₗ[R] R) (0 : R →ₗ[R] M) (by ext x; exact Subsingleton.elim _ _)

section KerComp

variable {F B C : Type*} [AddCommGroup F] [Module R F]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

private def kerCompToKer (p : F →ₗ[R] B) (g : B →ₗ[R] C) :
    LinearMap.ker (g.comp p) →ₗ[R] LinearMap.ker g where
  toFun x := ⟨p x.val, x.property⟩
  map_add' _ _ := by ext; exact map_add p _ _
  map_smul' r x := by ext; exact map_smul p r x.val

private lemma kerCompToKer_surjective {p : F →ₗ[R] B} (hp : Function.Surjective p)
    (g : B →ₗ[R] C) : Function.Surjective (kerCompToKer p g) := fun ⟨b, hb⟩ ↦ by
  obtain ⟨x, hx⟩ := hp b
  exact ⟨⟨x, by rw [LinearMap.mem_ker, LinearMap.comp_apply, hx]; exact hb⟩, Subtype.ext hx⟩

private lemma exact_incl_kerCompToKer (p : F →ₗ[R] B) (g : B →ₗ[R] C) :
    let iK : LinearMap.ker p →ₗ[R] LinearMap.ker (g.comp p) :=
      { toFun := fun x ↦ ⟨x.val, by simp [LinearMap.mem_ker.mp x.property]⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    Function.Injective iK ∧ Function.Exact iK (kerCompToKer p g) := by
  intro iK
  refine ⟨fun x y h ↦ Subtype.ext (congrArg (fun z : LinearMap.ker (g.comp p) ↦ z.val) h), ?_⟩
  rintro ⟨x, hx⟩
  simp only [Set.mem_range]
  refine ⟨fun hpx ↦ ⟨⟨x, congrArg (fun z : LinearMap.ker g ↦ z.val) hpx⟩, rfl⟩, ?_⟩
  rintro ⟨⟨y, hy⟩, hxy⟩
  have hxy' : y = x := congrArg (fun z : LinearMap.ker (g.comp p) ↦ z.val) hxy
  exact Subtype.ext (by change p x = 0; rw [← hxy']; exact hy)

private def kerKerCompToKerEquiv (p : F →ₗ[R] B) (g : B →ₗ[R] C) :
    LinearMap.ker (kerCompToKer p g) ≃ₗ[R] LinearMap.ker p where
  toFun x := ⟨x.val.val, LinearMap.mem_ker.mpr (congrArg Subtype.val x.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨⟨x.val, by simp [LinearMap.mem_ker.mp x.property]⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

end KerComp

private lemma horseshoe_free {A B C FA FC : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup FA] [Module R FA] [AddCommGroup FC] [Module R FC] [Module.Projective R FC]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (pA : FA →ₗ[R] A) (hpA : Function.Surjective pA)
    (pC : FC →ₗ[R] C) (hpC : Function.Surjective pC) :
    ∃ (pB : FA × FC →ₗ[R] B) (iK : LinearMap.ker pA →ₗ[R] LinearMap.ker pB)
      (qK : LinearMap.ker pB →ₗ[R] LinearMap.ker pC),
      Function.Surjective pB ∧ Function.Injective iK ∧ Function.Surjective qK ∧
      Function.Exact iK qK := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g pC hg
  let pB : FA × FC →ₗ[R] B := (f.comp pA).coprod s
  have hpB : Function.Surjective pB := fun b ↦ by
    obtain ⟨c, hc⟩ := hpC (g b)
    obtain ⟨a, ha⟩ := (hfg (b - s c)).mp (by rw [map_sub, ← LinearMap.comp_apply, hs, hc, sub_self])
    obtain ⟨x, rfl⟩ := hpA a
    exact ⟨(x, c), by simp [pB, ha]⟩
  have hgpB : g.comp pB = pC.comp (LinearMap.snd R FA FC) := by
    ext x
    · simp [pB, hfg.apply_apply_eq_zero]
    · change g (pB (0, x)) = pC x; simpa [pB] using LinearMap.congr_fun hs x
  let iK : LinearMap.ker pA →ₗ[R] LinearMap.ker pB :=
    { toFun := fun x ↦ ⟨(x.val, 0), by simp [pB, LinearMap.mem_ker.mp x.property]⟩
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  let qK : LinearMap.ker pB →ₗ[R] LinearMap.ker pC :=
    { toFun := fun y ↦ ⟨y.val.2, by
        have h0 : g (pB y.val) = 0 := by rw [LinearMap.mem_ker.mp y.property, map_zero]
        simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hgpB y.val).symm.trans h0⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨pB, iK, qK, hpB, fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.val.1) h), fun ⟨c, hc⟩ ↦ ?_,
    fun ⟨⟨x, c⟩, hxc⟩ ↦ ?_⟩
  · have hsc : g (s c) = 0 := by
      simpa [LinearMap.comp_apply, LinearMap.mem_ker.mp hc] using LinearMap.congr_fun hs c
    obtain ⟨a, ha⟩ := (hfg (s c)).mp hsc
    obtain ⟨x, hx⟩ := hpA (-a)
    exact ⟨⟨(x, c), by simp [pB, hx, map_neg, ha]⟩, rfl⟩
  · simp only [Set.mem_range]
    exact ⟨fun hc0 ↦ by
      have hc : c = 0 := congrArg Subtype.val hc0
      subst hc; exact ⟨⟨x, hf (by simpa [pB] using hxc)⟩, rfl⟩,
      fun ⟨⟨x', hx'⟩, h⟩ ↦ Subtype.ext (congrArg (fun z ↦ z.val.2) h).symm⟩

section ULiftCover

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private def uliftMap (f : M →ₗ[R] N) : ULift.{w} M →ₗ[R] ULift.{w} N :=
  ULift.moduleEquiv.symm.toLinearMap.comp (f.comp ULift.moduleEquiv.toLinearMap)

private lemma uliftMap_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (uliftMap.{u, w} f) :=
  ULift.moduleEquiv.symm.surjective.comp (hf.comp ULift.moduleEquiv.surjective)

private def uliftKerEquiv (f : M →ₗ[R] N) :
    ULift.{w} (LinearMap.ker f) ≃ₗ[R] LinearMap.ker (uliftMap.{u, w} f) where
  toFun x := ⟨ULift.up x.down.val, by
    rw [LinearMap.mem_ker]; change ULift.up (f x.down.val) = ULift.up 0
    rw [LinearMap.mem_ker.mp x.down.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ULift.up ⟨y.val.down, LinearMap.mem_ker.mpr (congrArg ULift.down y.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ULiftCover

private noncomputable def smallFreeCover [Small.{v} R] (X : Type v)
    [AddCommGroup X] [Module R X] : (X →₀ Shrink.{v} R) →ₗ[R] X :=
  (Finsupp.linearCombination R _root_.id).comp
    (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R)).toLinearMap

private lemma smallFreeCover_surjective [Small.{v} R] (X : Type v)
    [AddCommGroup X] [Module R X] :
    Function.Surjective (smallFreeCover.{v} (R := R) X) := fun x ↦ by
  let eF := Finsupp.mapRange.linearEquiv (α := X) (Shrink.linearEquiv.{v} R R)
  obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective R Function.surjective_id x
  exact ⟨eF.symm y, by
    change (Finsupp.linearCombination R _root_.id) (eF (eF.symm y)) = x
    rw [eF.apply_symm_apply, hy]⟩

private lemma smallFreeCover_projective [Small.{v} R] (X : Type v) :
    Module.Projective R (X →₀ Shrink.{v} R) :=
  Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R)).symm

private lemma smallFreeCover_flat [Small.{v} R] (X : Type v) :
    Module.Flat R (X →₀ Shrink.{v} R) :=
  Module.Flat.of_linearEquiv (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R))

end FlatExactHelpers

/-! ### Flat dimension of modules -/

namespace Module

section Basic

/-- `Module.HasFlatDimensionLE R M n` holds if the `R`-module `M` has flat dimension at most `n`:
for `n = 0`, `M` is flat; for `n + 1`, there is a surjection `f : F →ₗ[R] M` from a flat
`R`-module `F` in the same universe as `M` whose kernel has flat dimension at most `n`. -/
def HasFlatDimensionLE (R : Type u) [CommRing R] :
    ∀ (M : Type v) [AddCommGroup M] [Module R M], ℕ → Prop
  | M, _, _, 0 => Module.Flat R M
  | M, _, _, n + 1 =>
    ∃ (F : Type v) (_ : AddCommGroup F) (_ : Module R F) (f : F →ₗ[R] M),
      Module.Flat R F ∧ Function.Surjective f ∧ HasFlatDimensionLE R (LinearMap.ker f) n

variable {R : Type u} [CommRing R]

/-- Unfolding lemma for `HasFlatDimensionLE R M 0`. -/
@[simp]
theorem hasFlatDimensionLE_zero_iff {M : Type v} [AddCommGroup M] [Module R M] :
    HasFlatDimensionLE R M 0 ↔ Module.Flat R M :=
  Iff.rfl

/-- Unfolding lemma for `HasFlatDimensionLE R M (n + 1)`. -/
theorem hasFlatDimensionLE_succ_iff {M : Type v} [AddCommGroup M] [Module R M] (n : ℕ) :
    HasFlatDimensionLE R M (n + 1) ↔
      ∃ (F : Type v) (_ : AddCommGroup F) (_ : Module R F) (f : F →ₗ[R] M),
        Module.Flat R F ∧ Function.Surjective f ∧ HasFlatDimensionLE R (LinearMap.ker f) n :=
  Iff.rfl

/-- A flat module has flat dimension at most `0`. -/
theorem hasFlatDimensionLE_zero_of_flat {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Flat R M] : HasFlatDimensionLE R M 0 :=
  ‹Module.Flat R M›

/-- Every subsingleton module is flat and hence has flat dimension at most `n`. -/
theorem hasFlatDimensionLE_of_subsingleton {M : Type v} [AddCommGroup M] [Module R M]
    [Subsingleton M] (n : ℕ) : HasFlatDimensionLE R M n := by
  induction n generalizing M with
  | zero => exact flat_of_subsingleton
  | succ n ih =>
    exact ⟨M, inferInstance, inferInstance, LinearMap.id, flat_of_subsingleton,
      Function.surjective_id, ih⟩

/-- Flat dimension at most `n` is invariant under `R`-linear equivalences within the same
universe. See `hasFlatDimensionLE_of_linearEquiv` for the cross-universe version. -/
theorem hasFlatDimensionLE_congr {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ) :
    HasFlatDimensionLE R M n ↔ HasFlatDimensionLE R N n := by
  suffices ∀ {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
      (A ≃ₗ[R] B) → HasFlatDimensionLE R A n → HasFlatDimensionLE R B n by
    exact ⟨this e, this e.symm⟩
  intro A B _ _ _ _ e' hA
  cases n with
  | zero =>
    have : Module.Flat R A := hA
    exact Module.Flat.of_linearEquiv e'.symm
  | succ n =>
    obtain ⟨F, hAG, hMod, f, hF, hf, hker⟩ := hA
    refine ⟨F, hAG, hMod, e'.toLinearMap.comp f, hF, e'.surjective.comp hf, ?_⟩
    have hkeq : LinearMap.ker (e'.toLinearMap.comp f) = LinearMap.ker f := by ext x; simp
    rw [hkeq]
    exact hker

/-- Monotonicity step: `HasFlatDimensionLE R M n → HasFlatDimensionLE R M (n + 1)`. -/
theorem HasFlatDimensionLE.succ {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasFlatDimensionLE R M n) : HasFlatDimensionLE R M (n + 1) := by
  induction n generalizing M with
  | zero =>
    refine ⟨M, inferInstance, inferInstance, LinearMap.id, h, Function.surjective_id, ?_⟩
    have : Subsingleton (LinearMap.ker (LinearMap.id : M →ₗ[R] M)) :=
      ⟨fun a b ↦ Subtype.ext ((a.property : a.val = 0).trans (b.property : b.val = 0).symm)⟩
    exact hasFlatDimensionLE_of_subsingleton 0
  | succ k ihk =>
    obtain ⟨F, hAG, hMod, f, hF, hf, hker⟩ := h
    exact ⟨F, hAG, hMod, f, hF, hf, ihk hker⟩

/-- Monotonicity of `HasFlatDimensionLE` in the degree `n`. -/
theorem hasFlatDimensionLE_of_le {M : Type v} [AddCommGroup M] [Module R M]
    {m n : ℕ} (hmn : m ≤ n) (hm : HasFlatDimensionLE R M m) :
    HasFlatDimensionLE R M n := by
  induction hmn with
  | refl => exact hm
  | step _ ih => exact ih.succ

/-- Universe lifting preserves `HasFlatDimensionLE`. -/
theorem hasFlatDimensionLE_ulift_of {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasFlatDimensionLE R M n) : HasFlatDimensionLE R (ULift.{w} M) n := by
  induction n generalizing M with
  | zero =>
    have : Module.Flat R M := h
    exact Module.Flat.ulift
  | succ n ih =>
    obtain ⟨F, hAG, hMod, f, hF, hf, hker⟩ := h
    exact ⟨ULift.{w} F, inferInstance, inferInstance, uliftMap.{u, w} f,
      Module.Flat.ulift, uliftMap_surjective hf,
      (hasFlatDimensionLE_congr (uliftKerEquiv.{u, w} f) n).mp (ih hker)⟩

/-! ### Exact-sequence induction and flat Schanuel theorem -/

private theorem hasFlatDimensionLE_schanuel_and_ses_small [Small.{v} R] (n : ℕ) :
    (∀ {M F₁ F₂ : Type v} [AddCommGroup M] [Module R M]
        [AddCommGroup F₁] [Module R F₁] [AddCommGroup F₂] [Module R F₂]
        (f₁ : F₁ →ₗ[R] M) (f₂ : F₂ →ₗ[R] M),
        Module.Flat R F₁ → Module.Flat R F₂ →
        Function.Surjective f₁ → Function.Surjective f₂ →
        HasFlatDimensionLE R (LinearMap.ker f₁) n →
        HasFlatDimensionLE R (LinearMap.ker f₂) n) ∧
    (∀ {A B C : Type v} [AddCommGroup A] [Module R A]
        [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
        {f : A →ₗ[R] B} {g : B →ₗ[R] C},
        Function.Injective f → Function.Surjective g → Function.Exact f g →
        HasFlatDimensionLE R A n → HasFlatDimensionLE R C n →
        HasFlatDimensionLE R B n) := by
  induction n with
  | zero =>
    constructor
    · intro M F₁ F₂ _ _ _ _ _ _ f₁ f₂ hF₁ hF₂ hf₁ hf₂ hker₁
      have : Module.Flat R (LinearMap.ker f₁) := hker₁
      have hP : Module.Flat R (pullbackSubmodule f₁ f₂) := by
        have : Module.Flat R (LinearMap.ker (pullbackSnd f₁ f₂)) :=
          Module.Flat.of_linearEquiv (kerPullbackSndEquiv f₁ f₂)
        exact flat_of_exact_middle (f := (LinearMap.ker (pullbackSnd f₁ f₂)).subtype)
          (g := pullbackSnd f₁ f₂) Subtype.val_injective (pullbackSnd_surjective hf₁ f₂)
          (LinearMap.exact_subtype_ker_map _)
      have hkerP : Module.Flat R (LinearMap.ker (pullbackFst f₁ f₂)) :=
        flat_of_exact_left (f := (LinearMap.ker (pullbackFst f₁ f₂)).subtype)
          (g := pullbackFst f₁ f₂) Subtype.val_injective (pullbackFst_surjective f₁ hf₂)
          (LinearMap.exact_subtype_ker_map _)
      exact Module.Flat.of_linearEquiv (kerPullbackFstEquiv f₁ f₂).symm
    · intro A B C _ _ _ _ _ _ f g hf hg hfg hA hC
      have : Module.Flat R A := hA
      have : Module.Flat R C := hC
      exact flat_of_exact_middle hf hg hfg
  | succ n ih =>
    obtain ⟨ihSchanuel, ihMid⟩ := ih
    have hShift : ∀ {M F : Type v} [AddCommGroup M] [Module R M]
        [AddCommGroup F] [Module R F] (f : F →ₗ[R] M),
        Module.Flat R F → Function.Surjective f →
        (HasFlatDimensionLE R M (n + 1) ↔ HasFlatDimensionLE R (LinearMap.ker f) n) :=
      fun f hF hf ↦ ⟨fun ⟨_, _, _, f₁, hF₁, hf₁, hker₁⟩ ↦ ihSchanuel f₁ f hF₁ hF hf₁ hf hker₁,
        fun hker ↦ ⟨_, inferInstance, inferInstance, f, hF, hf, hker⟩⟩
    have hMidSucc : ∀ {A B C : Type v} [AddCommGroup A] [Module R A]
        [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
        {f : A →ₗ[R] B} {g : B →ₗ[R] C},
        Function.Injective f → Function.Surjective g → Function.Exact f g →
        HasFlatDimensionLE R A (n + 1) → HasFlatDimensionLE R C (n + 1) →
        HasFlatDimensionLE R B (n + 1) := by
      intro A B C _ _ _ _ _ _ f g hf hg hfg hA hC
      let pA := smallFreeCover.{v} (R := R) A
      let pC := smallFreeCover.{v} (R := R) C
      have := smallFreeCover_projective.{v} (R := R) C
      have hkerA := (hShift pA (smallFreeCover_flat A) (smallFreeCover_surjective A)).mp hA
      have hkerC := (hShift pC (smallFreeCover_flat C) (smallFreeCover_surjective C)).mp hC
      obtain ⟨pB, iK, qK, hpB, hiK, hqK, hexK⟩ := horseshoe_free hf hg hfg
        pA (smallFreeCover_surjective A) pC (smallFreeCover_surjective C)
      have hFlatProd : Module.Flat R ((A →₀ Shrink.{v} R) × (C →₀ Shrink.{v} R)) :=
        flat_prod_iff.mpr ⟨smallFreeCover_flat A, smallFreeCover_flat C⟩
      exact ⟨_, inferInstance, inferInstance, pB, hFlatProd, hpB, ihMid hiK hqK hexK hkerA hkerC⟩
    have hLeftFlatRight : ∀ {A B C : Type v} [AddCommGroup A] [Module R A]
        [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
        {f : A →ₗ[R] B} {g : B →ₗ[R] C},
        Function.Injective f → Function.Surjective g → Function.Exact f g →
        Module.Flat R C → HasFlatDimensionLE R B (n + 1) → HasFlatDimensionLE R A (n + 1) := by
      intro A B C _ _ _ _ _ _ f g hf hg hfg hC hB
      let p := smallFreeCover.{v} (R := R) B
      have hFP := smallFreeCover_flat.{v} (R := R) B
      have hp := smallFreeCover_surjective.{v} (R := R) B
      have hkerP := (hShift p hFP hp).mp hB
      have hFlatKgp : Module.Flat R (LinearMap.ker (g.comp p)) :=
        flat_of_exact_left (f := (LinearMap.ker (g.comp p)).subtype) (g := g.comp p)
          Subtype.val_injective (hg.comp hp) (LinearMap.exact_subtype_ker_map _)
      have hkerG : HasFlatDimensionLE R (LinearMap.ker g) (n + 1) :=
        ⟨LinearMap.ker (g.comp p), inferInstance, inferInstance, kerCompToKer p g, hFlatKgp,
          kerCompToKer_surjective hp g,
          (hasFlatDimensionLE_congr (kerKerCompToKerEquiv p g) n).mpr hkerP⟩
      let eA : A ≃ₗ[R] LinearMap.ker g :=
        (LinearEquiv.ofInjective f hf).trans
          (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hfg).symm)
      exact (hasFlatDimensionLE_congr eA (n + 1)).mpr hkerG
    refine ⟨?_, hMidSucc⟩
    intro M F₁ F₂ _ _ _ _ _ _ f₁ f₂ hF₁ hF₂ hf₁ hf₂ hker₁
    have hP : HasFlatDimensionLE R (pullbackSubmodule f₁ f₂) (n + 1) :=
      hMidSucc (f := (LinearMap.ker (pullbackSnd f₁ f₂)).subtype) (g := pullbackSnd f₁ f₂)
        Subtype.val_injective (pullbackSnd_surjective hf₁ f₂)
        (LinearMap.exact_subtype_ker_map _)
        ((hasFlatDimensionLE_congr (kerPullbackSndEquiv f₁ f₂) (n + 1)).mpr hker₁)
        (hasFlatDimensionLE_of_le (Nat.zero_le _) hF₂)
    have hkerFst : HasFlatDimensionLE R (LinearMap.ker (pullbackFst f₁ f₂)) (n + 1) :=
      hLeftFlatRight (f := (LinearMap.ker (pullbackFst f₁ f₂)).subtype) (g := pullbackFst f₁ f₂)
        Subtype.val_injective (pullbackFst_surjective f₁ hf₂)
        (LinearMap.exact_subtype_ker_map _) hF₁ hP
    exact (hasFlatDimensionLE_congr (kerPullbackFstEquiv f₁ f₂) (n + 1)).mp hkerFst

/-- **Flat Schanuel / syzygy invariance**: for any surjection `f : F →ₗ[R] M` from a flat
`R`-module `F`, `M` has flat dimension at most `n + 1` if and only if `LinearMap.ker f` has flat
dimension at most `n`. -/
theorem hasFlatDimensionLE_succ_iff_ker [Small.{v} R] {F M : Type v}
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    (f : F →ₗ[R] M) [Module.Flat R F] (hf : Function.Surjective f) (n : ℕ) :
    HasFlatDimensionLE R M (n + 1) ↔ HasFlatDimensionLE R (LinearMap.ker f) n :=
  ⟨fun ⟨_, _, _, f₁, hF₁, hf₁, hker₁⟩ ↦
    (hasFlatDimensionLE_schanuel_and_ses_small (R := R) n).1 f₁ f hF₁ ‹_› hf₁ hf hker₁,
    fun hker ↦ ⟨F, inferInstance, inferInstance, f, ‹_›, hf, hker⟩⟩

/-- **Universe invariance of `HasFlatDimensionLE`**: when `[Small.{v} R]`, lifting `M : Type v`
to `ULift.{w} M` preserves and reflects `HasFlatDimensionLE R M n`. -/
theorem hasFlatDimensionLE_ulift_iff [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M]
    (n : ℕ) : HasFlatDimensionLE R (ULift.{w} M) n ↔ HasFlatDimensionLE R M n := by
  refine ⟨fun h ↦ ?_, hasFlatDimensionLE_ulift_of⟩
  have : Small.{max v w} R :=
    small_of_injective (f := ULift.up.{w} ∘ equivShrink.{v} R)
      (ULift.up_injective.comp (equivShrink.{v} R).injective)
  induction n generalizing M with
  | zero =>
    have : Module.Flat R (ULift.{w} M) := h
    exact Module.Flat.of_ulift
  | succ n ih =>
    let p := smallFreeCover.{v} (R := R) M
    have hp := smallFreeCover_surjective.{v} (R := R) M
    have hFp := smallFreeCover_flat.{v} (R := R) M
    have hFpU : Module.Flat R (ULift.{w} (M →₀ Shrink.{v} R)) := Module.Flat.ulift
    have hkerU : HasFlatDimensionLE R (LinearMap.ker (uliftMap.{u, w} p)) n :=
      (hasFlatDimensionLE_succ_iff_ker (uliftMap.{u, w} p) (uliftMap_surjective hp) n).mp h
    exact ⟨_, inferInstance, inferInstance, p, hFp, hp,
      ih ((hasFlatDimensionLE_congr (uliftKerEquiv.{u, w} p) n).mpr hkerU)⟩

/-- Cross-universe `LinearEquiv` invariance of `HasFlatDimensionLE`. -/
theorem hasFlatDimensionLE_of_linearEquiv [Small.{v} R] [Small.{v'} R]
    {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    HasFlatDimensionLE R M n ↔ HasFlatDimensionLE R N n := by
  rw [← hasFlatDimensionLE_ulift_iff.{v, u, v'} n,
    ← hasFlatDimensionLE_ulift_iff.{v', u, v} n]
  exact hasFlatDimensionLE_congr
    ((ULift.moduleEquiv.trans e).trans ULift.moduleEquiv.symm) n

private theorem flat_of_ringEquiv {A : Type*} {B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {X : Type*} {Y : Type*} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module B Y] (f : X ≃+ Y) (hf : ∀ a x, f (a • x) = e a • f x)
    [Module.Flat A X] : Module.Flat B Y := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module A Y := Module.compHom Y e.toRingHom
  have : IsScalarTower A B Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eXY : X ≃ₗ[A] Y :=
    { toFun := f, map_add' := f.map_add, map_smul' := hf,
      invFun := f.symm, left_inv := f.symm_apply_apply, right_inv := f.apply_symm_apply }
  have : Module.Flat A Y := Module.Flat.of_linearEquiv eXY.symm
  let bil : B →ₗ[B] Y →ₗ[A] Y :=
    { toFun := fun b ↦
        { toFun := fun y ↦ b • y, map_add' := fun _ _ ↦ smul_add b _ _,
          map_smul' := fun a y ↦ by change b • (e a • y) = e a • (b • y); rw [smul_comm] }
      map_add' := fun b₁ b₂ ↦ by ext y; exact add_smul b₁ b₂ y
      map_smul' := fun b₁ b₂ ↦ by ext y; exact mul_smul b₁ b₂ y }
  let liftMap : B ⊗[A] Y →ₗ[B] Y := TensorProduct.AlgebraTensorModule.lift bil
  let eBY : B ⊗[A] Y ≃ₗ[B] Y :=
    { toFun := liftMap, map_add' := liftMap.map_add, map_smul' := liftMap.map_smul,
      invFun := fun y ↦ (1 : B) ⊗ₜ[A] y
      left_inv := fun t ↦ TensorProduct.inductionOn t
        (fun b y ↦ by
          change (1 : B) ⊗ₜ[A] (b • y) = b ⊗ₜ[A] y
          have h1 : b • y = (e.symm b) • y := by
            change b • y = e (e.symm b) • y; rw [e.apply_symm_apply]
          rw [h1, ← TensorProduct.smul_tmul]; congr 1
          change e (e.symm b) * 1 = b; rw [mul_one, e.apply_symm_apply])
        (fun x y hx hy ↦ by
          rw [map_add]; change (1 : B) ⊗ₜ[A] (liftMap x + liftMap y) = x + y
          rw [TensorProduct.tmul_add]; exact congrArg₂ (· + ·) hx hy)
      right_inv := fun y ↦ by simp [liftMap, bil] }
  exact Module.Flat.of_linearEquiv eBY.symm

private theorem hasFlatDimensionLE_of_ringEquiv_sameUniv {A : Type*} {B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) {n : ℕ}
    {X Y : Type w} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module B Y]
    (f : X ≃+ Y) (hf : ∀ a x, f (a • x) = e a • f x) (hX : HasFlatDimensionLE A X n) :
    HasFlatDimensionLE B Y n := by
  induction n generalizing X Y with
  | zero => have : Module.Flat A X := hX; exact flat_of_ringEquiv e f hf
  | succ n ih =>
    obtain ⟨F, hAG, hMod, p, hF, hp, hker⟩ := hX
    let mB : Module B F := Module.compHom F e.symm.toRingHom
    have hFB : @Module.Flat B F _ hAG.toAddCommMonoid mB :=
      @flat_of_ringEquiv A B _ _ e F F hAG hMod hAG mB (AddEquiv.refl F)
        (fun a x ↦ by change a • x = e.symm (e a) • x; rw [e.symm_apply_apply]) hF
    let p' : @LinearMap B B _ _ (RingHom.id B) F Y hAG.toAddCommMonoid _ mB _ :=
      { toFun := fun x ↦ f (p x), map_add' := fun x y ↦ by simp [map_add],
        map_smul' := fun b x ↦ by
          change f (p (e.symm b • x)) = b • f (p x); rw [map_smul, hf, e.apply_symm_apply] }
    let kp : Submodule A F := LinearMap.ker p
    let kp' : @Submodule B F _ hAG.toAddCommMonoid mB := let : Module B F := mB; LinearMap.ker p'
    let fKer : kp ≃+ kp' :=
      { toFun := fun x ↦ ⟨x.val, by
          change f (p x.val) = 0; rw [LinearMap.mem_ker.mp x.property, map_zero]⟩
        invFun := fun y ↦ ⟨y.val, LinearMap.mem_ker.mpr
          (f.injective ((y.property : f (p y.val) = 0).trans (map_zero f).symm))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have hfKer : ∀ a (x : kp), fKer (a • x) = @HSMul.hSMul B kp' kp' _ (e a) (fKer x) :=
      fun a x ↦ Subtype.ext (by change a • x.val = e.symm (e a) • x.val; rw [e.symm_apply_apply])
    exact ⟨F, hAG, mB, p', hFB, f.surjective.comp hp, ih fKer hfKer hker⟩

/-- Cross-universe invariance of `HasFlatDimensionLE` along a `RingEquiv` and a semilinear
additive equivalence. -/
theorem hasFlatDimensionLE_of_ringEquiv {R' : Type u'} [CommRing R']
    (eR : R ≃+* R') {M : Type v} {N : Type v'}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
    [Small.{v} R] [Small.{v'} R']
    (eM : M ≃+ N) (heM : ∀ r m, eM (r • m) = eR r • eM m) (n : ℕ) :
    HasFlatDimensionLE R M n ↔ HasFlatDimensionLE R' N n := by
  rw [← hasFlatDimensionLE_ulift_iff.{v, u, v'} n,
    ← hasFlatDimensionLE_ulift_iff.{v', u', v} n]
  let fU : ULift.{v'} M ≃+ ULift.{v} N :=
    { toFun := fun x ↦ ULift.up (eM x.down), invFun := fun y ↦ ULift.up (eM.symm y.down),
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun x y ↦ by apply ULift.ext; exact eM.map_add x.down y.down }
  have hfU : ∀ r x, fU (r • x) = eR r • fU x := fun r x ↦ by
    apply ULift.ext; exact heM r x.down
  have hfUInv : ∀ r' y, fU.symm (r' • y) = eR.symm r' • fU.symm y := fun r' y ↦ by
    apply ULift.ext
    apply eM.injective
    change eM (eM.symm (r' • y.down)) = eM (eR.symm r' • eM.symm y.down)
    rw [eM.apply_symm_apply, heM, eR.apply_symm_apply, eM.apply_symm_apply]
  exact ⟨hasFlatDimensionLE_of_ringEquiv_sameUniv eR fU hfU,
    hasFlatDimensionLE_of_ringEquiv_sameUniv eR.symm fU.symm hfUInv⟩

end Basic

/-! ### `Module.flatDimension` in `WithBot ℕ∞` -/

section FlatDimension

/-- The flat dimension of an `R`-module `M`, valued in `WithBot ℕ∞`:
`⊥` iff `Subsingleton M`, the least `n : ℕ` with `HasFlatDimensionLE R M n` if one exists,
and `⊤` otherwise. -/
noncomputable def flatDimension (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ |
    (d = ⊥ → Subsingleton M) ∧ ∀ n : ℕ, d ≤ (n : WithBot ℕ∞) → HasFlatDimensionLE R M n}

/-- Unfolding lemma for `Module.flatDimension`. -/
theorem flatDimension_def (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] :
    flatDimension R M =
      sInf {d : WithBot ℕ∞ |
        (d = ⊥ → Subsingleton M) ∧ ∀ n : ℕ, d ≤ (n : WithBot ℕ∞) → HasFlatDimensionLE R M n} :=
  rfl

end FlatDimension

section Basic

variable {R : Type u} [CommRing R]

private lemma flatDimension_mem_set {M : Type v} [AddCommGroup M] [Module R M] :
    (flatDimension R M = ⊥ → Subsingleton M) ∧
      ∀ n : ℕ, flatDimension R M ≤ (n : WithBot ℕ∞) → HasFlatDimensionLE R M n := by
  have hne : {d : WithBot ℕ∞ |
      (d = ⊥ → Subsingleton M) ∧
        ∀ n : ℕ, d ≤ (n : WithBot ℕ∞) → HasFlatDimensionLE R M n}.Nonempty :=
    ⟨⊤, fun htop ↦ absurd htop (by simp), fun n hn ↦ by
      rw [top_le_iff] at hn; exact absurd (WithBot.coe_eq_coe.mp hn) (ENat.natCast_ne_top n)⟩
  exact csInf_mem hne

/-- `flatDimension R M = ⊥` if and only if `M` is a subsingleton (the zero module). -/
@[simp]
theorem flatDimension_eq_bot_iff {M : Type v} [AddCommGroup M] [Module R M] :
    flatDimension R M = ⊥ ↔ Subsingleton M :=
  ⟨flatDimension_mem_set.1, fun _ ↦
    le_bot_iff.mp (sInf_le ⟨fun _ ↦ inferInstance, fun n _ ↦ hasFlatDimensionLE_of_subsingleton n⟩)⟩

/-- `flatDimension R M ≤ n` if and only if `HasFlatDimensionLE R M n`. -/
theorem flatDimension_le_iff {M : Type v} [AddCommGroup M] [Module R M] (n : ℕ) :
    flatDimension R M ≤ (n : WithBot ℕ∞) ↔ HasFlatDimensionLE R M n :=
  ⟨flatDimension_mem_set.2 n, fun h ↦
    sInf_le ⟨fun hbot ↦ absurd hbot (by simp), fun m hm ↦
      hasFlatDimensionLE_of_le (by exact_mod_cast hm) h⟩⟩

/-- `flatDimension R M ≠ ⊤` iff `M` has finite flat dimension. -/
theorem flatDimension_ne_top_iff {M : Type v} [AddCommGroup M] [Module R M] :
    flatDimension R M ≠ ⊤ ↔ ∃ n : ℕ, HasFlatDimensionLE R M n := by
  generalize hd : flatDimension R M = d
  induction d with
  | bot =>
    simp only [ne_eq, bot_ne_top, not_false_eq_true, true_iff]
    exact ⟨0, (flatDimension_le_iff 0).mp (by simp [hd])⟩
  | coe d =>
    induction d with
    | top =>
      simp only [WithBot.coe_top, ne_eq, not_true_eq_false, false_iff, not_exists]
      intro n hn
      have hle : flatDimension R M ≤ (n : WithBot ℕ∞) := (flatDimension_le_iff n).mpr hn
      rw [hd] at hle; change (⊤ : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) at hle
      rw [top_le_iff] at hle; exact ENat.natCast_ne_top n (WithBot.coe_eq_coe.mp hle)
    | coe n =>
      simp only [ne_eq, WithBot.coe_eq_top, ENat.natCast_ne_top, not_false_eq_true, true_iff]
      exact ⟨n, (flatDimension_le_iff n).mp (by exact_mod_cast hd.le)⟩

/-- `0 ≤ flatDimension R M` iff `M` is nontrivial. -/
theorem zero_le_flatDimension_iff {M : Type v} [AddCommGroup M] [Module R M] :
    (0 : WithBot ℕ∞) ≤ flatDimension R M ↔ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, ← flatDimension_eq_bot_iff (R := R) (M := M),
    ← WithBot.lt_zero_iff_eq_bot, not_lt]

/-- `flatDimension R M ≤ 0` iff `M` is flat. -/
theorem flatDimension_le_zero_iff {M : Type v} [AddCommGroup M] [Module R M] :
    flatDimension R M ≤ 0 ↔ Module.Flat R M := by
  simpa using flatDimension_le_iff (R := R) (M := M) 0

/-- `flatDimension R M = 0` iff `M` is flat and nontrivial. -/
theorem flatDimension_eq_zero_iff {M : Type v} [AddCommGroup M] [Module R M] :
    flatDimension R M = 0 ↔ Module.Flat R M ∧ Nontrivial M := by
  rw [le_antisymm_iff, flatDimension_le_zero_iff, zero_le_flatDimension_iff]

private theorem withBot_enat_eq_of_le_iff {a b : WithBot ℕ∞}
    (hbot : a = ⊥ ↔ b = ⊥) (hnat : ∀ n : ℕ, a ≤ n ↔ b ≤ n) : a = b := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  induction d with
  | bot => simpa only [le_bot_iff] using hbot
  | coe d =>
    induction d with
    | top => simp
    | coe n => exact hnat n

private theorem withBot_enat_le_of_le {a b : WithBot ℕ∞}
    (hbot : b = ⊥ → a = ⊥) (hnat : ∀ n : ℕ, b ≤ n → a ≤ n) : a ≤ b := by
  refine le_of_forall_ge fun d ↦ ?_
  induction d with
  | bot => simpa only [le_bot_iff] using hbot
  | coe d =>
    induction d with
    | top => simp
    | coe n => exact hnat n

/-- `flatDimension` is invariant under `R`-linear equivalences within the same universe. -/
theorem flatDimension_congr {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    flatDimension R M = flatDimension R N :=
  withBot_enat_eq_of_le_iff
    (by simp only [flatDimension_eq_bot_iff]; exact e.subsingleton_congr)
    (fun n ↦ by simp only [flatDimension_le_iff]; exact hasFlatDimensionLE_congr e n)

/-- **Universe invariance of `flatDimension`**: when `[Small.{v} R]`, lifting `M : Type v` to
`ULift.{w} M` preserves `flatDimension`. -/
@[simp]
theorem flatDimension_ulift [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] :
    flatDimension R (ULift.{w} M) = flatDimension R M :=
  withBot_enat_eq_of_le_iff
    (by simp only [flatDimension_eq_bot_iff]; exact Equiv.ulift.subsingleton_congr)
    (fun n ↦ by simp only [flatDimension_le_iff]; exact hasFlatDimensionLE_ulift_iff n)

/-- Cross-universe `LinearEquiv` invariance of `flatDimension`. -/
theorem flatDimension_eq_of_linearEquiv [Small.{v} R] [Small.{v'} R]
    {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : flatDimension R M = flatDimension R N :=
  withBot_enat_eq_of_le_iff
    (by simp only [flatDimension_eq_bot_iff]; exact e.subsingleton_congr)
    (fun n ↦ by simp only [flatDimension_le_iff]; exact hasFlatDimensionLE_of_linearEquiv e n)

/-- Invariance of `flatDimension` along a `RingEquiv` and a semilinear additive equivalence. -/
theorem flatDimension_eq_of_ringEquiv {R' : Type u'} [CommRing R']
    (eR : R ≃+* R') {M : Type v} {N : Type v'}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
    [Small.{v} R] [Small.{v'} R']
    (eM : M ≃+ N) (heM : ∀ r m, eM (r • m) = eR r • eM m) :
    flatDimension R M = flatDimension R' N :=
  withBot_enat_eq_of_le_iff
    (by simp only [flatDimension_eq_bot_iff]; exact eM.toEquiv.subsingleton_congr)
    (fun n ↦ by simp only [flatDimension_le_iff]; exact hasFlatDimensionLE_of_ringEquiv eR eM heM n)

/-! ### Comparison with projective dimension -/

/-- Every module of projective dimension at most `n` has flat dimension at most `n`. -/
theorem HasFlatDimensionLE.of_hasProjectiveDimensionLE [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}
    [HasProjectiveDimensionLE (ModuleCat.of R M) n] :
    HasFlatDimensionLE R M n := by
  induction n generalizing M with
  | zero =>
    have hproj : CategoryTheory.Projective (ModuleCat.of R M) :=
      (projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of R M)).mpr ‹_›
    have : Module.Projective R M := (IsProjective.iff_projective (R := R) M).mpr hproj
    exact hasFlatDimensionLE_zero_of_flat
  | succ n ih =>
    let p := smallFreeCover.{v} (R := R) M
    have hp := smallFreeCover_surjective.{v} (R := R) M
    have := smallFreeCover_projective.{v} (R := R) M
    have hkerProj : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker p)) n :=
      (p.hasProjectiveDimensionLE_succ_iff_ker hp n).mp ‹_›
    exact ⟨_, inferInstance, inferInstance, p, smallFreeCover_flat M, hp, ih⟩

/-- The flat dimension of any `R`-module is at most its projective dimension. -/
theorem flatDimension_le_projectiveDimension [Small.{v} R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    flatDimension R M ≤ projectiveDimension (ModuleCat.of R M) :=
  withBot_enat_le_of_le
    (by
      rw [projectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton,
        flatDimension_eq_bot_iff]
      exact _root_.id)
    (fun n h ↦ by
      rw [projectiveDimension_le_iff] at h
      rw [flatDimension_le_iff]
      exact HasFlatDimensionLE.of_hasProjectiveDimensionLE)

/-! ### Short exact sequence bounds and direct products -/

/-- **Short exact sequence (middle term)**: if `0 → A → B → C → 0` is exact with
`HasFlatDimensionLE R A n` and `HasFlatDimensionLE R C n`, then `HasFlatDimensionLE R B n`. -/
theorem HasFlatDimensionLE.of_exact_middle [Small.{v} R] {A B C : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    {n : ℕ} (hA : HasFlatDimensionLE R A n) (hC : HasFlatDimensionLE R C n) :
    HasFlatDimensionLE R B n :=
  (hasFlatDimensionLE_schanuel_and_ses_small (R := R) n).2 hf hg hfg hA hC

/-- **Short exact sequence (right term)**: if `0 → A → B → C → 0` is exact with
`HasFlatDimensionLE R A n` and `HasFlatDimensionLE R B (n + 1)`, then
`HasFlatDimensionLE R C (n + 1)`. -/
theorem HasFlatDimensionLE.of_exact_right [Small.{v} R] {A B C : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    {n : ℕ} (hA : HasFlatDimensionLE R A n) (hB : HasFlatDimensionLE R B (n + 1)) :
    HasFlatDimensionLE R C (n + 1) := by
  obtain ⟨F, hAG, hMod, p, hF, hp, hkerP⟩ := hB
  obtain ⟨hiK, hexK⟩ := exact_incl_kerCompToKer p g
  let eA : A ≃ₗ[R] LinearMap.ker g :=
    (LinearEquiv.ofInjective f hf).trans
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hfg).symm)
  have hkerGP : HasFlatDimensionLE R (LinearMap.ker (g.comp p)) n :=
    HasFlatDimensionLE.of_exact_middle hiK (kerCompToKer_surjective hp g) hexK hkerP
      ((hasFlatDimensionLE_congr eA n).mp hA)
  exact ⟨F, hAG, hMod, g.comp p, hF, hg.comp hp, hkerGP⟩

/-- **Short exact sequence (left term)**: if `0 → A → B → C → 0` is exact with
`HasFlatDimensionLE R B n` and `HasFlatDimensionLE R C (n + 1)`, then
`HasFlatDimensionLE R A n`. -/
theorem HasFlatDimensionLE.of_exact_left [Small.{v} R] {A B C : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    {n : ℕ} (hB : HasFlatDimensionLE R B n) (hC : HasFlatDimensionLE R C (n + 1)) :
    HasFlatDimensionLE R A n := by
  cases n with
  | zero =>
    obtain ⟨F, hAG, hMod, p, hF, hp, hkerP⟩ := hC
    have : Module.Flat R (LinearMap.ker p) := hkerP
    have : Module.Flat R B := hB
    have hE : Module.Flat R (pullbackSubmodule g p) := by
      have : Module.Flat R (LinearMap.ker (pullbackFst g p)) :=
        Module.Flat.of_linearEquiv (kerPullbackFstEquiv g p)
      exact flat_of_exact_middle (f := (LinearMap.ker (pullbackFst g p)).subtype)
        (g := pullbackFst g p) Subtype.val_injective (pullbackFst_surjective g hp)
        (LinearMap.exact_subtype_ker_map _)
    have hkerSnd : Module.Flat R (LinearMap.ker (pullbackSnd g p)) :=
      flat_of_exact_left (f := (LinearMap.ker (pullbackSnd g p)).subtype)
        (g := pullbackSnd g p) Subtype.val_injective (pullbackSnd_surjective hg p)
        (LinearMap.exact_subtype_ker_map _)
    let eA : A ≃ₗ[R] LinearMap.ker (pullbackSnd g p) :=
      (LinearEquiv.ofInjective f hf).trans <|
        (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hfg).symm).trans
          (kerPullbackSndEquiv g p).symm
    exact Module.Flat.of_linearEquiv eA
  | succ n =>
    obtain ⟨F, hAG, hMod, p, hF, hp, hkerP⟩ := hB
    have hkerGP : HasFlatDimensionLE R (LinearMap.ker (g.comp p)) (n + 1) :=
      (hasFlatDimensionLE_succ_iff_ker (g.comp p) (hg.comp hp) (n + 1)).mp hC
    obtain ⟨hiK, hexK⟩ := exact_incl_kerCompToKer p g
    have hkerG : HasFlatDimensionLE R (LinearMap.ker g) (n + 1) :=
      HasFlatDimensionLE.of_exact_right hiK (kerCompToKer_surjective hp g) hexK hkerP hkerGP
    let eA : A ≃ₗ[R] LinearMap.ker g :=
      (LinearEquiv.ofInjective f hf).trans
        (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hfg).symm)
    exact (hasFlatDimensionLE_congr eA (n + 1)).mpr hkerG

/-- Retracts preserve `HasFlatDimensionLE`. -/
theorem HasFlatDimensionLE.of_retract [Small.{v} R] {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (i : M →ₗ[R] N) (r : N →ₗ[R] M) (hri : r.comp i = LinearMap.id)
    {n : ℕ} (hN : HasFlatDimensionLE R N n) : HasFlatDimensionLE R M n := by
  induction n generalizing M N with
  | zero =>
    have : Module.Flat R N := hN
    exact Module.Flat.of_retract i r hri
  | succ n ih =>
    let pM := smallFreeCover.{v} (R := R) M
    let pK := smallFreeCover.{v} (R := R) (LinearMap.ker r)
    let eN : (M × LinearMap.ker r) ≃ₗ[R] N :=
      { toFun := fun x ↦ i x.1 + x.2.val
        map_add' := fun x y ↦ by simp [map_add]; abel
        map_smul' := fun a x ↦ by simp [map_smul]
        invFun := fun y ↦ (r y, ⟨y - i (r y), by
          rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hri]; simp⟩)
        left_inv := fun ⟨m, ⟨k, hk⟩⟩ ↦ by
          ext <;> simp [map_add, ← LinearMap.comp_apply, hri, LinearMap.mem_ker.mp hk]
        right_inv := fun y ↦ by simp }
    let pProd := eN.toLinearMap.comp (pM.prodMap pK)
    have hpProd : Function.Surjective pProd :=
      eN.surjective.comp ((smallFreeCover_surjective M).prodMap (smallFreeCover_surjective _))
    have hFlatProd : Module.Flat R ((M →₀ Shrink.{v} R) × (LinearMap.ker r →₀ Shrink.{v} R)) :=
      flat_prod_iff.mpr ⟨smallFreeCover_flat M, smallFreeCover_flat (LinearMap.ker r)⟩
    have hkerProd : HasFlatDimensionLE R (LinearMap.ker pProd) n :=
      (hasFlatDimensionLE_succ_iff_ker pProd hpProd n).mp hN
    let iKer : LinearMap.ker pM →ₗ[R] LinearMap.ker pProd :=
      { toFun := fun x ↦ ⟨(x.val, 0), by
          rw [LinearMap.mem_ker]
          change eN (pM x.val, pK 0) = 0
          rw [LinearMap.mem_ker.mp x.property, map_zero]
          exact map_zero eN⟩
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let rKer : LinearMap.ker pProd →ₗ[R] LinearMap.ker pM :=
      { toFun := fun y ↦ ⟨y.val.1, by
          have hy : eN (pM y.val.1, pK y.val.2) = 0 := y.property
          have hpair : (pM y.val.1, pK y.val.2) = (0, 0) :=
            eN.injective (hy.trans (map_zero eN).symm)
          exact LinearMap.mem_ker.mpr (congrArg Prod.fst hpair)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨_, inferInstance, inferInstance, pM, smallFreeCover_flat M, smallFreeCover_surjective M,
      ih iKer rKer (by ext; rfl) hkerProd⟩

/-- `HasFlatDimensionLE` for a direct product `M × N` holds iff it holds for both factors. -/
theorem hasFlatDimensionLE_prod_iff [Small.{v} R] {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) :
    HasFlatDimensionLE R (M × N) n ↔ HasFlatDimensionLE R M n ∧ HasFlatDimensionLE R N n :=
  ⟨fun h ↦ ⟨h.of_retract (LinearMap.inl R M N) (LinearMap.fst R M N) (by ext; simp),
      h.of_retract (LinearMap.inr R M N) (LinearMap.snd R M N) (by ext; simp)⟩,
    fun ⟨hM, hN⟩ ↦ HasFlatDimensionLE.of_exact_middle (f := LinearMap.inl R M N)
      (g := LinearMap.snd R M N) (fun _ _ h ↦ congrArg Prod.fst h) Prod.snd_surjective
      (fun x ↦ by
        simp only [LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
        exact ⟨fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]⟩) hM hN⟩

/-- **Flat dimension of a direct product**:
`flatDimension R (M × N) = flatDimension R M ⊔ flatDimension R N`. -/
@[simp]
theorem flatDimension_prod [Small.{v} R] (M N : Type v)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    flatDimension R (M × N) = flatDimension R M ⊔ flatDimension R N :=
  withBot_enat_eq_of_le_iff
    (by
      simp only [flatDimension_eq_bot_iff, sup_eq_bot_iff]
      exact ⟨fun _ ↦ ⟨⟨fun a b ↦ congrArg Prod.fst (Subsingleton.elim (a, (0 : N)) (b, (0 : N)))⟩,
          ⟨fun a b ↦ congrArg Prod.snd (Subsingleton.elim ((0 : M), a) ((0 : M), b))⟩⟩,
        fun ⟨_, _⟩ ↦ inferInstance⟩)
    (fun n ↦ by
      simp only [sup_le_iff, flatDimension_le_iff]
      exact hasFlatDimensionLE_prod_iff n)

/-! ### Base change, localization, restriction of scalars, local-to-global, and product rings -/

/-- **Flat base change**: if `S` is a flat `R`-algebra and `M` has `R`-flat dimension at most `n`,
then `S ⊗[R] M` has `S`-flat dimension at most `n`. -/
theorem HasFlatDimensionLE.baseChange {S : Type u'} [CommRing S] [Algebra R S]
    [Module.Flat R S] {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}
    (hM : HasFlatDimensionLE R M n) :
    HasFlatDimensionLE S (S ⊗[R] M) n := by
  induction n generalizing M with
  | zero =>
    have : Module.Flat R M := hM
    exact Module.Flat.baseChange R S M
  | succ n ih =>
    obtain ⟨F, hAG, hMod, f, hF, hf, hker⟩ := hM
    let fS : S ⊗[R] F →ₗ[S] S ⊗[R] M := AlgebraTensorModule.lTensor S S f
    have hfS : Function.Surjective fS := LinearMap.lTensor_surjective S hf
    have hFS : Module.Flat S (S ⊗[R] F) := Module.Flat.baseChange R S F
    exact ⟨S ⊗[R] F, inferInstance, inferInstance, fS, hFS, hfS,
      (hasFlatDimensionLE_congr (LinearMap.tensorKerEquiv S S f) n).mp (ih hker)⟩

/-- **Localization**: if `S : Submonoid R` and `M` has `R`-flat dimension at most `n`, then
`LocalizedModule S M` has `Localization S`-flat dimension at most `n`. -/
theorem HasFlatDimensionLE.localizedModule (S : Submonoid R)
    {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}
    (hM : HasFlatDimensionLE R M n) :
    HasFlatDimensionLE (Localization S) (LocalizedModule S M) n := by
  have : Module.Flat R (Localization S) := IsLocalization.flat (Localization S) S
  let e : Localization S ⊗[R] M ≃ₗ[Localization S] LocalizedModule S M :=
    ((isLocalizedModule_iff_isBaseChange S (Localization S)
      (LocalizedModule.mkLinearMap S M)).mp
      (localizedModuleIsLocalizedModule S)).equiv
  exact (hasFlatDimensionLE_congr e n).mp hM.baseChange

/-- **Restriction of scalars along a flat algebra**: if `S` is a flat `R`-algebra and `N` is an
`S`-module with `S`-flat dimension at most `n`, then `N` has `R`-flat dimension at most `n`. -/
theorem HasFlatDimensionLE.restrictScalars {S : Type u'} [CommRing S] [Algebra R S]
    [Module.Flat R S] {N : Type v} [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {n : ℕ} (hN : HasFlatDimensionLE S N n) :
    HasFlatDimensionLE R N n := by
  induction n generalizing N with
  | zero =>
    have : Module.Flat S N := hN
    exact Module.Flat.trans R S N
  | succ n ih =>
    obtain ⟨F, hAG, hModS, f, hF, hf, hker⟩ := hN
    let : Module R F := Module.compHom F (algebraMap R S)
    have : IsScalarTower R S F := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hFR : Module.Flat R F := Module.Flat.trans R S F
    let fR : F →ₗ[R] N := f.restrictScalars R
    let eKer : LinearMap.ker f ≃ₗ[R] LinearMap.ker fR :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        invFun := fun y ↦ ⟨y.val, y.property⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact ⟨F, hAG, Module.compHom F (algebraMap R S), fR, hFR, hf,
      (hasFlatDimensionLE_congr eKer n).mp (ih hker)⟩

/-- **Local-to-global principle for flat dimension**: an `R`-module `M` has flat dimension at most
`n` if and only if for every maximal ideal `p` of `R`, its localization `M_p` has flat dimension
at most `n` over `R_p`. -/
theorem hasFlatDimensionLE_iff_forall_isMaximal [Small.{v} R] {M : Type v}
    [AddCommGroup M] [Module R M] (n : ℕ) :
    HasFlatDimensionLE R M n ↔
      ∀ (p : Ideal R) [p.IsMaximal],
        HasFlatDimensionLE (Localization.AtPrime p) (LocalizedModule p.primeCompl M) n := by
  refine ⟨fun h p _ ↦ h.localizedModule p.primeCompl, fun h ↦ ?_⟩
  induction n generalizing M with
  | zero =>
    rw [hasFlatDimensionLE_zero_iff]
    refine Module.flat_of_localized_maximal M fun p hp ↦ ?_
    have : Module.Flat (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := h p
    exact (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl
      (LocalizedModule p.primeCompl M)).mp this
  | succ n ih =>
    let f := smallFreeCover.{v} (R := R) M
    have hf := smallFreeCover_surjective.{v} (R := R) M
    have hF := smallFreeCover_flat.{v} (R := R) M
    refine ⟨_, inferInstance, inferInstance, f, hF, hf, ih fun p hp ↦ ?_⟩
    have hSmallLoc : Small.{max u v} (Localization.AtPrime p) :=
      small_of_surjective Localization.mkHom_surjective
    let fP : LocalizedModule p.primeCompl (M →₀ Shrink.{v} R) →ₗ[Localization.AtPrime p]
        LocalizedModule p.primeCompl M :=
      (LocalizedModule.map p.primeCompl f).extendScalarsOfIsLocalization p.primeCompl
        (Localization.AtPrime p)
    have hfP : Function.Surjective fP := by
      intro y
      obtain ⟨⟨m, s⟩, rfl⟩ :=
        IsLocalizedModule.mk'_surjective p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) y
      obtain ⟨x, rfl⟩ := hf m
      refine ⟨IsLocalizedModule.mk' (LocalizedModule.mkLinearMap p.primeCompl _) x s, ?_⟩
      change LocalizedModule.map p.primeCompl f
          (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap p.primeCompl _) x s) = _
      exact IsLocalizedModule.map_mk' _ _ _ f x s
    have hFP : Module.Flat (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (M →₀ Shrink.{v} R)) := inferInstance
    have hkerP : HasFlatDimensionLE (Localization.AtPrime p) (LinearMap.ker fP) n :=
      (hasFlatDimensionLE_succ_iff_ker fP hfP n).mp (h p)
    have hkeq : (LinearMap.ker f).localized' (Localization.AtPrime p) p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl (M →₀ Shrink.{v} R)) = LinearMap.ker fP :=
      LinearMap.localized'_ker_eq_ker_localizedMap (Localization.AtPrime p) p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl (M →₀ Shrink.{v} R))
        (LocalizedModule.mkLinearMap p.primeCompl M) f
    let eKer : LocalizedModule p.primeCompl (LinearMap.ker f) ≃ₗ[Localization.AtPrime p]
        LinearMap.ker fP :=
      (Submodule.localizedEquiv p.primeCompl (LinearMap.ker f)).symm.trans
        (LinearEquiv.ofEq _ _ hkeq)
    exact (hasFlatDimensionLE_congr eKer n).mpr hkerP

end Basic

/-! ### Modules over a finite product of rings `R × S` -/

section ProdRing

/-- The first idempotent component `e₁ • M = {(1, 0) • m | m ∈ M}` of an `(R × S)`-module `M`. -/
def prodRingFstSubmodule (R : Type u) (S : Type u') [CommRing R] [CommRing S]
    (M : Type v) [AddCommGroup M] [Module (R × S) M] : Submodule (R × S) M :=
  LinearMap.range (LinearMap.lsmul (R × S) M ((1 : R), (0 : S)))

/-- The second idempotent component `e₂ • M = {(0, 1) • m | m ∈ M}` of an `(R × S)`-module `M`. -/
def prodRingSndSubmodule (R : Type u) (S : Type u') [CommRing R] [CommRing S]
    (M : Type v) [AddCommGroup M] [Module (R × S) M] : Submodule (R × S) M :=
  LinearMap.range (LinearMap.lsmul (R × S) M ((0 : R), (1 : S)))

variable {R : Type u} {S : Type u'} [CommRing R] [CommRing S]

/-- The idempotent `(1, 0)` fixes every element of `prodRingFstSubmodule R S M`. -/
@[simp]
theorem smul_fst_idem {M : Type v} [AddCommGroup M] [Module (R × S) M]
    (x : prodRingFstSubmodule R S M) : ((1 : R), (0 : S)) • x.val = x.val := by
  obtain ⟨m, hm⟩ :=
    x.property; change ((1 : R), (0 : S)) • m = x.val at hm; rw [← hm, ← mul_smul]; simp

/-- The idempotent `(0, 1)` fixes every element of `prodRingSndSubmodule R S M`. -/
@[simp]
theorem smul_snd_idem {M : Type v} [AddCommGroup M] [Module (R × S) M]
    (x : prodRingSndSubmodule R S M) : ((0 : R), (1 : S)) • x.val = x.val := by
  obtain ⟨m, hm⟩ :=
    x.property; change ((0 : R), (1 : S)) • m = x.val at hm; rw [← hm, ← mul_smul]; simp

/-- The natural `R`-module structure on `prodRingFstSubmodule R S M`, via `r ↦ (r, 0) • x`. -/
instance instModuleProdRingFst {M : Type v} [AddCommGroup M] [Module (R × S) M] :
    Module R (prodRingFstSubmodule R S M) where
  smul r x := ⟨(r, (0 : S)) • x.val, ⟨(r, (0 : S)) • x.val, by
    change ((1 : R), (0 : S)) • ((r, (0 : S)) • x.val) = _; rw [← mul_smul]; simp⟩⟩
  one_smul x := Subtype.ext (smul_fst_idem x)
  mul_smul r₁ r₂ x := Subtype.ext (by
    change (r₁ * r₂, (0 : S)) • x.val =
      (r₁, (0 : S)) • ((r₂, (0 : S)) • x.val); rw [← mul_smul]; simp)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul r₁ r₂ x := Subtype.ext (by
    change (r₁ + r₂, (0 : S)) • x.val = (r₁, (0 : S)) • x.val + (r₂, (0 : S)) • x.val
    rw [← add_smul]; simp)
  zero_smul x := Subtype.ext (by
    change ((0 : R), (0 : S)) • x.val = 0; exact zero_smul (R × S) x.val)

/-- The natural `S`-module structure on `prodRingSndSubmodule R S M`, via `s ↦ (0, s) • x`. -/
instance instModuleProdRingSnd {M : Type v} [AddCommGroup M] [Module (R × S) M] :
    Module S (prodRingSndSubmodule R S M) where
  smul s x := ⟨((0 : R), s) • x.val, ⟨((0 : R), s) • x.val, by
    change ((0 : R), (1 : S)) • (((0 : R), s) • x.val) = _; rw [← mul_smul]; simp⟩⟩
  one_smul x := Subtype.ext (smul_snd_idem x)
  mul_smul s₁ s₂ x := Subtype.ext (by
    change ((0 : R), s₁ * s₂) • x.val =
      ((0 : R), s₁) • (((0 : R), s₂) • x.val); rw [← mul_smul]; simp)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul s₁ s₂ x := Subtype.ext (by
    change ((0 : R), s₁ + s₂) • x.val = ((0 : R), s₁) • x.val + ((0 : R), s₂) • x.val
    rw [← add_smul]; simp)
  zero_smul x := Subtype.ext (by
    change ((0 : R), (0 : S)) • x.val = 0; exact zero_smul (R × S) x.val)

private theorem flat_prodRing_fst :
    let _ : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
    Module.Flat (R × S) R := by
  let : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
  let i : R →ₗ[R × S] (R × S) :=
    { toFun := fun r ↦ (r, (0 : S)), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun rs r ↦ by change (rs.1 * r, (0 : S)) = (rs.1 * r, rs.2 * 0); simp }
  exact Module.Flat.of_retract i
    { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (by ext; rfl)

private theorem flat_prodRing_snd :
    let _ : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
    Module.Flat (R × S) S := by
  let : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
  let i : S →ₗ[R × S] (R × S) :=
    { toFun := fun s ↦ ((0 : R), s), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun rs s ↦ by change ((0 : R), rs.2 * s) = (rs.1 * 0, rs.2 * s); simp }
  exact Module.Flat.of_retract i
    { toFun := Prod.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (by ext; rfl)

private theorem isScalarTower_prodRing_fst {M : Type v} [AddCommGroup M] [Module (R × S) M] :
    let _ : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
    IsScalarTower (R × S) R (prodRingFstSubmodule R S M) := by
  let : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
  exact IsScalarTower.of_algebraMap_smul fun rs x ↦ Subtype.ext (by
    change (rs.1, (0 : S)) • x.val = rs • x.val
    conv_rhs => rw [← smul_fst_idem x]
    rw [← mul_smul, Prod.mk_mul_mk, mul_one, mul_zero])

private theorem isScalarTower_prodRing_snd {M : Type v} [AddCommGroup M] [Module (R × S) M] :
    let _ : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
    IsScalarTower (R × S) S (prodRingSndSubmodule R S M) := by
  let : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
  exact IsScalarTower.of_algebraMap_smul fun rs x ↦ Subtype.ext (by
    change ((0 : R), rs.2) • x.val = rs • x.val
    conv_rhs => rw [← smul_snd_idem x]
    rw [← mul_smul, Prod.mk_mul_mk, mul_zero, mul_one])

private theorem hasFlatDimensionLE_prodRing_fst {M : Type v} [AddCommGroup M] [Module (R × S) M]
    [Small.{v} R] {n : ℕ} (hM : HasFlatDimensionLE (R × S) M n) :
    HasFlatDimensionLE R (prodRingFstSubmodule R S M) n := by
  let : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
  have : Module.Flat (R × S) R := flat_prodRing_fst
  have : IsScalarTower (R × S) R (prodRingFstSubmodule R S M) := isScalarTower_prodRing_fst
  let bil : R →ₗ[R] M →ₗ[R × S] prodRingFstSubmodule R S M :=
    { toFun := fun r ↦
        { toFun := fun m ↦ ⟨(r, (0 : S)) • m, ⟨(r, (0 : S)) • m, by
            change ((1 : R), (0 : S)) • ((r, (0 : S)) • m) = _; rw [← mul_smul]; simp⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
          map_smul' := fun rs m ↦ Subtype.ext (by
            change (r, (0 : S)) • (rs • m) = rs • ((r, (0 : S)) • m); rw [smul_comm]) }
      map_add' := fun r₁ r₂ ↦ by
        ext m; change (r₁ + r₂, (0 : S)) • m = (r₁, (0 : S)) • m + (r₂, (0 : S)) • m
        rw [← add_smul, Prod.mk_add_mk, add_zero]
      map_smul' := fun r₁ r₂ ↦ by
        ext m; change (r₁ * r₂, (0 : S)) • m = (r₁, (0 : S)) • ((r₂, (0 : S)) • m)
        rw [← mul_smul, Prod.mk_mul_mk, mul_zero] }
  let lift := TensorProduct.AlgebraTensorModule.lift bil
  let eBC : R ⊗[R × S] M ≃ₗ[R] prodRingFstSubmodule R S M :=
    { toFun := lift, map_add' := lift.map_add, map_smul' := lift.map_smul,
      invFun := fun x ↦ (1 : R) ⊗ₜ[R × S] x.val
      left_inv := fun t ↦ TensorProduct.inductionOn t
        (fun r m ↦ by
          change (1 : R) ⊗ₜ[R × S] ((r, (0 : S)) • m) = r ⊗ₜ[R × S] m
          rw [← TensorProduct.smul_tmul]; congr 1; exact mul_one r)
        (fun x y hx hy ↦ by
          rw [map_add]; change (1 : R) ⊗ₜ[R × S] ((lift x).val + (lift y).val) = x + y
          rw [TensorProduct.tmul_add]; exact congrArg₂ (· + ·) hx hy)
      right_inv := fun x ↦ Subtype.ext (smul_fst_idem x) }
  exact (hasFlatDimensionLE_of_linearEquiv eBC n).mp hM.baseChange

/-- **Product-ring decomposition for `HasFlatDimensionLE`**: an `(R × S)`-module `M` has flat
dimension at most `n` over `R × S` if and only if its two idempotent pieces
`prodRingFstSubmodule` and `prodRingSndSubmodule` have flat dimension at most `n` over `R` and
`S` respectively. -/
theorem hasFlatDimensionLE_prodRing_iff [Small.{v} R] [Small.{v} S]
    {M : Type v} [AddCommGroup M] [Module (R × S) M] (n : ℕ) :
    HasFlatDimensionLE (R × S) M n ↔
      HasFlatDimensionLE R (prodRingFstSubmodule R S M) n ∧
      HasFlatDimensionLE S (prodRingSndSubmodule R S M) n := by
  have : Small.{v} (R × S) := inferInstance
  constructor
  · intro hM
    refine ⟨hasFlatDimensionLE_prodRing_fst hM, ?_⟩
    let eSwap : (R × S) ≃+* (S × R) := RingEquiv.prodComm
    let : Module (S × R) M := Module.compHom M eSwap.symm.toRingHom
    have hM' : HasFlatDimensionLE (S × R) M n :=
      (hasFlatDimensionLE_of_ringEquiv eSwap (AddEquiv.refl M) (fun _ _ ↦ rfl) n).mp hM
    let eSub : prodRingFstSubmodule S R M ≃ₗ[S] prodRingSndSubmodule R S M :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        invFun := fun y ↦ ⟨y.val, y.property⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact (hasFlatDimensionLE_congr eSub n).mp (hasFlatDimensionLE_prodRing_fst hM')
  · rintro ⟨h₁, h₂⟩
    let : Algebra (R × S) R := (RingHom.fst R S).toAlgebra
    let : Algebra (R × S) S := (RingHom.snd R S).toAlgebra
    have : Module.Flat (R × S) R := flat_prodRing_fst
    have : Module.Flat (R × S) S := flat_prodRing_snd
    have : IsScalarTower (R × S) R (prodRingFstSubmodule R S M) := isScalarTower_prodRing_fst
    have : IsScalarTower (R × S) S (prodRingSndSubmodule R S M) := isScalarTower_prodRing_snd
    let eDecomp : M ≃ₗ[R × S] (prodRingFstSubmodule R S M × prodRingSndSubmodule R S M) :=
      { toFun := fun m ↦ (⟨((1 : R), (0 : S)) • m, ⟨m, rfl⟩⟩, ⟨((0 : R), (1 : S)) • m, ⟨m, rfl⟩⟩)
        map_add' := fun _ _ ↦ by ext <;> simp [smul_add]
        map_smul' := fun rs m ↦ by
          ext <;> [change ((1 : R), (0 : S)) • (rs • m) = rs • (((1 : R), (0 : S)) • m);
            change ((0 : R), (1 : S)) • (rs • m) = rs • (((0 : R), (1 : S)) • m)] <;> rw [smul_comm]
        invFun := fun p ↦ p.1.val + p.2.val
        left_inv := fun m ↦ by
          change ((1 : R), (0 : S)) • m + ((0 : R), (1 : S)) • m = m
          rw [← add_smul, Prod.mk_add_mk, add_zero, zero_add]; exact one_smul (R × S) m
        right_inv := fun ⟨x, y⟩ ↦ by
          ext
          · change ((1 : R), (0 : S)) • (x.val + y.val) = x.val
            rw [smul_add, smul_fst_idem, ← smul_snd_idem y, ← mul_smul, Prod.mk_mul_mk, mul_zero,
              zero_mul, show ((0 : R), (0 : S)) • y.val = 0 from zero_smul (R × S) y.val, add_zero]
          · change ((0 : R), (1 : S)) • (x.val + y.val) = y.val
            rw [smul_add, smul_snd_idem, ← smul_fst_idem x, ← mul_smul, Prod.mk_mul_mk, zero_mul,
              mul_zero, show ((0 : R), (0 : S)) • x.val =
                0 from zero_smul (R × S) x.val, zero_add] }
    exact (hasFlatDimensionLE_congr eDecomp n).mpr
      ((hasFlatDimensionLE_prod_iff n).mpr ⟨h₁.restrictScalars, h₂.restrictScalars⟩)

end ProdRing

end Module

/-! ### Non-vacuity and flat-vs-projective separation witnesses -/

section Witnesses

private theorem not_flat_int_zmod_two : ¬ Module.Flat ℤ (ZMod 2) := by
  intro hflat
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (by decide))
  exact one_ne_zero (hreg (by decide : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2)))

/-- The `ℤ`-module `ZMod 2` has flat dimension exactly `1`. -/
theorem Module.flatDimension_int_zmod_two : Module.flatDimension ℤ (ZMod 2) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [show (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) from rfl, Module.flatDimension_le_iff]
    exact Module.HasFlatDimensionLE.of_hasProjectiveDimensionLE
  · by_contra hlt
    push Not at hlt
    have hle0 : Module.flatDimension ℤ (ZMod 2) ≤ (0 : ℕ) := by
      generalize hd : Module.flatDimension ℤ (ZMod 2) = d at hlt ⊢
      cases d with
      | bot => exact bot_le
      | coe d => cases d with
        | top => simp at hlt
        | coe n =>
          have hn : n < 1 := by exact_mod_cast hlt
          exact_mod_cast (by omega : n ≤ 0)
    exact not_flat_int_zmod_two ((Module.flatDimension_le_zero_iff).mp hle0)

/-- The rational numbers `ℚ` have flat dimension `0` over `ℤ`. -/
theorem Module.flatDimension_int_rat : Module.flatDimension ℤ ℚ = 0 :=
  (Module.flatDimension_eq_zero_iff (R := ℤ) (M := ℚ)).mpr ⟨inferInstance, inferInstance⟩

/-- Separation witness: `ℚ` is not a projective `ℤ`-module (whereas `Module.flatDimension ℤ ℚ = 0`).
If `ℚ` were projective over `ℤ`, it would embed into a free `ℤ`-module `ℚ →₀ ℤ`, which has no
nonzero infinitely `2`-divisible elements. -/
theorem Module.not_projective_int_rat : ¬ Module.Projective ℤ ℚ := by
  intro hproj
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj
  have hs1 : s 1 ≠ 0 := fun h0 ↦ by have h1 := LinearMap.congr_fun hs (1 : ℚ); simp [h0] at h1
  obtain ⟨q, hq⟩ : ∃ q : ℚ, s 1 q ≠ 0 := by
    by_contra hall; push Not at hall; exact hs1 (Finsupp.ext hall)
  have hdvd : ∀ n : ℕ, (2 : ℤ) ^ n ∣ s 1 q := fun n ↦ by
    have hqeq : ((2 : ℤ) ^ n) • ((1 : ℚ) / (2 : ℚ) ^ n) = (1 : ℚ) := by
      rw [zsmul_eq_mul]; push_cast
      have hne : (2 : ℚ) ^ n ≠ 0 := by positivity
      field_simp [hne]
    refine ⟨s ((1 : ℚ) / (2 : ℚ) ^ n) q, ?_⟩
    conv_lhs => rw [← hqeq]
    rw [map_smul, smul_apply, smul_eq_mul]
  have hd : (2 : ℕ) ^ ((s 1 q).natAbs + 1) ∣ (s 1 q).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (hdvd ((s 1 q).natAbs + 1))
  have hle : (2 : ℕ) ^ ((s 1 q).natAbs + 1) ≤ (s 1 q).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hq) hd
  have hlt : (s 1 q).natAbs < (2 : ℕ) ^ ((s 1 q).natAbs + 1) :=
    lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  omega

end Witnesses
