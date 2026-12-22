/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.ShilovBoundary
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Topology.Algebra.Algebra
import TauCeti.Analysis.Normed.Algebra.Character.Basic

/-!
# Banach Function Algebras, Choquet Boundary, and Bishop's Lemma

This module formalizes commutative unital Banach function algebras on compact Hausdorff spaces,
their uniform closures, naturality, the Choquet boundary and strong boundary (factored through
`FunctionAlgebra.choquetBoundary` and `FunctionAlgebra.strongBoundary`), peak points, Browder's
identification of the strong boundary with the Choquet boundary for uniform algebras, and the
Hatori–Miura–Takagi multiplicative Bishop lemma.

## Main declarations

* `BanachFunctionAlgebra`: a point-separating unital complex subalgebra of `C(X, ℂ)` equipped
  with a complete normed commutative `ℂ`-algebra structure.
* `BanachFunctionAlgebra.ofIsUniformAlgebra`,
  `BanachFunctionAlgebra.IsUniformAlgebra.isUniformAlgebra_carrier`: canonical correspondence
  with `FunctionAlgebra.IsUniformAlgebra`.
* `BanachFunctionAlgebra.supNorm_le_norm`: the supremum norm on `C(X, ℂ)` is bounded above by the
  Banach algebra norm.
* `BanachFunctionAlgebra.IsUniformAlgebra`, `BanachFunctionAlgebra.uniformClosure`: uniform
  algebras and the uniform closure of a Banach function algebra in `C(X, ℂ)`.
* `BanachFunctionAlgebra.IsNatural`, `BanachFunctionAlgebra.nonempty_of_isNatural`: naturality of
  a Banach function algebra (every character is a point evaluation).
* `BanachFunctionAlgebra.choquetBoundary`, `BanachFunctionAlgebra.strongBoundary`,
  `BanachFunctionAlgebra.peakingFunctionsAt`, `BanachFunctionAlgebra.isPeakPoint`: boundary
  notions and peaking functions.
* `BanachFunctionAlgebra.strongBoundary_subset_choquetBoundary`,
  `BanachFunctionAlgebra.isPeakPoint_mem_strongBoundary`,
  `BanachFunctionAlgebra.choquetBoundary_uniformClosure`: general inclusions and invariance under
  uniform closure.
* `BanachFunctionAlgebra.IsUniformAlgebra.strongBoundary_eq_choquetBoundary`: Browder's theorem
  that the strong boundary coincides with the Choquet boundary for uniform algebras.
* `BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking`: the
  Hatori–Miura–Takagi multiplicative Bishop lemma producing a peaking exponential factor.

## References

* A. Browder, *Introduction to Function Algebras*, W. A. Benjamin, New York, 1969,
  Theorems 2.2.1 and 2.3.4.
* O. Hatori, T. Miura, and H. Takagi, *Characterizations of isometric isomorphisms between
  non-selfadjoint operator algebras*, J. Math. Anal. Appl. 326 (2007), 281–296, p. 283.
* Nahid Bayati, Fereshteh Sady, *Multiplicative spectral functions on some Banach function
  algebras*, arXiv:2605.04575 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Set
open scoped ComplexOrder Topology

universe u

/-- A **Banach function algebra** on a compact Hausdorff space `X` is a point-separating unital
complex subalgebra of `C(X, ℂ)` endowed with a complete normed commutative `ℂ`-algebra structure. -/
@[ext]
structure BanachFunctionAlgebra (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] where
  /-- The underlying unital complex subalgebra of `C(X, ℂ)`. -/
  carrier : Subalgebra ℂ C(X, ℂ)
  /-- The subalgebra separates points of `X`. -/
  separatesPoints : ∀ x y : X, x ≠ y → ∃ f ∈ carrier, f x ≠ f y
  /-- The normed commutative ring structure on `carrier`. -/
  normedCommRing : NormedCommRing carrier
  /-- Compatibility of `normedCommRing` with the subalgebra ring operations on `carrier`. -/
  toCommRing_eq : normedCommRing.toCommRing = (inferInstance : CommRing carrier) := by rfl
  /-- Compatibility of the norm with complex scalar multiplication. -/
  normedAlgebra : @NormedAlgebra ℂ carrier _ normedCommRing.toSeminormedRing
  /-- Compatibility of `normedAlgebra` with the subalgebra scalar action on `carrier`. -/
  toSMul_eq : normedAlgebra.toSMul = (inferInstance : SMul ℂ carrier) := by rfl
  /-- Norm completeness of `carrier`. -/
  completeSpace : @CompleteSpace carrier normedCommRing.toUniformSpace

namespace BanachFunctionAlgebra

section Basic

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- An element of a Banach function algebra `A`, wrapped as a distinct type so that its
normed algebra and completeness instances use `A.normedCommRing` rather than the ambient
supremum norm on `A.carrier`. -/
@[ext]
structure Elem (A : BanachFunctionAlgebra X) : Type u where
  /-- The underlying element of `A.carrier`. -/
  val : A.carrier

instance instCoeSort : CoeSort (BanachFunctionAlgebra X) (Type u) := ⟨Elem⟩

instance instCommRing (A : BanachFunctionAlgebra X) : CommRing A :=
  let _ := A.normedCommRing
  { add f g := ⟨f.val + g.val⟩, add_assoc _ _ _ := Elem.ext (add_assoc _ _ _), zero := ⟨0⟩,
    zero_add _ := Elem.ext (zero_add _), add_zero _ := Elem.ext (add_zero _),
    nsmul n f := ⟨n • f.val⟩, nsmul_zero f := Elem.ext (zero_nsmul f.val),
    nsmul_succ n f := Elem.ext (AddMonoid.nsmul_succ n f.val),
    neg f := ⟨-f.val⟩, sub f g := ⟨f.val - g.val⟩,
    sub_eq_add_neg _ _ := Elem.ext (sub_eq_add_neg _ _), zsmul z f := ⟨z • f.val⟩,
    zsmul_zero' f := Elem.ext (SubNegMonoid.zsmul_zero' f.val),
    zsmul_succ' n f := Elem.ext (SubNegMonoid.zsmul_succ' n f.val),
    zsmul_neg' n f := Elem.ext (SubNegMonoid.zsmul_neg' n f.val),
    neg_add_cancel _ := Elem.ext (neg_add_cancel _), add_comm _ _ := Elem.ext (add_comm _ _),
    mul f g := ⟨f.val * g.val⟩, left_distrib _ _ _ := Elem.ext (left_distrib _ _ _),
    right_distrib _ _ _ := Elem.ext (right_distrib _ _ _), zero_mul _ := Elem.ext (zero_mul _),
    mul_zero _ := Elem.ext (mul_zero _), mul_assoc _ _ _ := Elem.ext (mul_assoc _ _ _),
    one := ⟨1⟩, one_mul _ := Elem.ext (one_mul _), mul_one _ := Elem.ext (mul_one _),
    natCast n := ⟨n⟩, natCast_zero := Elem.ext Nat.cast_zero,
    natCast_succ _ := Elem.ext (Nat.cast_succ _), intCast z := ⟨z⟩,
    intCast_ofNat _ := Elem.ext (Int.cast_natCast _),
    intCast_negSucc _ := Elem.ext (Int.cast_negSucc _), mul_comm _ _ := Elem.ext (mul_comm _ _) }

@[simp] theorem val_add {A : BanachFunctionAlgebra X} (f g : A) : (f + g).val = f.val + g.val := rfl
@[simp] theorem val_neg {A : BanachFunctionAlgebra X} (f : A) : (-f).val = -f.val := rfl
@[simp] theorem val_sub {A : BanachFunctionAlgebra X} (f g : A) : (f - g).val = f.val - g.val := rfl
@[simp] theorem val_mul {A : BanachFunctionAlgebra X} (f g : A) : (f * g).val = f.val * g.val := rfl
@[simp] theorem val_one {A : BanachFunctionAlgebra X} : (1 : A).val = 1 := rfl
@[simp] theorem val_pow {A : BanachFunctionAlgebra X} (f : A) (n : ℕ) :
    (f ^ n).val = f.val ^ n := by
  induction n with | zero => rfl | succ n ih => simp [pow_succ, ih]

instance instNormedCommRing (A : BanachFunctionAlgebra X) : NormedCommRing A :=
  let _ := A.normedCommRing
  { norm f := @norm _ A.normedCommRing.toNorm f.val,
    dist f g := @dist _ A.normedCommRing.toDist f.val g.val,
    dist_self f := @dist_self _ A.normedCommRing.toPseudoMetricSpace f.val,
    dist_comm f g := @dist_comm _ A.normedCommRing.toPseudoMetricSpace f.val g.val,
    dist_triangle f g h := @dist_triangle _ A.normedCommRing.toPseudoMetricSpace f.val g.val h.val,
    edist_dist f g := @edist_dist _ A.normedCommRing.toPseudoMetricSpace f.val g.val,
    eq_of_dist_eq_zero h := Elem.ext (@eq_of_dist_eq_zero _ A.normedCommRing.toMetricSpace _ _ h),
    dist_eq f g := by
      have hneg : @Neg.neg _ A.normedCommRing.toNonUnitalNormedRing.toNormedAddCommGroup.toNeg
          f.val = -f.val :=
        congrFun (congrArg (fun (R : CommRing A.carrier) ↦ @Neg.neg _ R.toNeg)
          A.toCommRing_eq) f.val
      have hadd : ∀ a b : A.carrier,
          @HAdd.hAdd _ _ _ (@instHAdd _ A.normedCommRing.toAdd) a b = a + b := fun a b ↦
        congrFun₂ (congrArg (fun (R : CommRing A.carrier) ↦ @HAdd.hAdd _ _ _ (@instHAdd _ R.toAdd))
          A.toCommRing_eq) a b
      have h0 := @NormedAddCommGroup.dist_eq _
        A.normedCommRing.toNonUnitalNormedRing.toNormedAddCommGroup f.val g.val
      rw [hadd, hneg] at h0; exact h0,
    norm_mul_le f g := by
      have hmul : ∀ a b : A.carrier,
          @HMul.hMul _ _ _ (@instHMul _ A.normedCommRing.toMul) a b = a * b := fun a b ↦
        congrFun₂ (congrArg (fun (R : CommRing A.carrier) ↦ @HMul.hMul _ _ _ (@instHMul _ R.toMul))
          A.toCommRing_eq) a b
      have h0 := @norm_mul_le _
        A.normedCommRing.toSeminormedRing.toNonUnitalSeminormedRing f.val g.val
      rw [hmul] at h0; exact h0 }

instance instSMul (A : BanachFunctionAlgebra X) : SMul ℂ A :=
  let _ := A.normedCommRing
  let _ := A.normedAlgebra
  ⟨fun c f ↦ ⟨c • f.val⟩⟩

instance instNormedAlgebra (A : BanachFunctionAlgebra X) : NormedAlgebra ℂ A :=
  { algebraMap :=
      { toFun c := ⟨algebraMap ℂ A.carrier c⟩, map_one' := Elem.ext (map_one _),
        map_mul' c₁ c₂ := Elem.ext (map_mul (algebraMap ℂ A.carrier) c₁ c₂),
        map_zero' := Elem.ext (map_zero _),
        map_add' c₁ c₂ := Elem.ext (map_add (algebraMap ℂ A.carrier) c₁ c₂) },
    commutes' _ _ := Elem.ext (Algebra.commutes' _ _),
    smul_def' _ _ := Elem.ext (Algebra.smul_def' _ _),
    norm_smul_le c f := by
      have hsmul : @SMul.smul ℂ A.carrier A.normedAlgebra.toSMul c f.val = (c • f).val :=
        congrFun₂ (congrArg (@SMul.smul ℂ A.carrier) A.toSMul_eq) c f.val
      dsimp only [norm]; rw [← hsmul]
      exact ((@NormedSpace.toNormSMulClass ℂ A.carrier _
        A.normedCommRing.toSeminormedRing.toNonUnitalSeminormedRing.toSeminormedAddCommGroup
        (@NormedAlgebra.toNormedSpace ℂ A.carrier _ A.normedCommRing.toSeminormedRing
          A.normedAlgebra)).norm_smul c f.val).le }

@[expose] instance instCompleteSpace (A : BanachFunctionAlgebra X) : CompleteSpace A :=
  let _ := A.normedCommRing
  ⟨fun {f} hf ↦ by
    have huc : @UniformContinuous A A.carrier _ A.normedCommRing.toUniformSpace Elem.val :=
      (@Metric.uniformContinuous_iff _ _ _ A.normedCommRing.toPseudoMetricSpace).mpr
        fun ε hε ↦ ⟨ε, hε, fun {a b} h ↦ h⟩
    obtain ⟨x, hx⟩ := @CompleteSpace.complete A.carrier A.normedCommRing.toUniformSpace
      A.completeSpace _
        (@Cauchy.map A A.carrier _ A.normedCommRing.toUniformSpace f Elem.val hf huc)
    exact ⟨⟨x⟩, Metric.tendsto_nhds.mpr fun ε hε ↦
      (@Metric.tendsto_nhds _ _ A.normedCommRing.toPseudoMetricSpace).mp hx ε hε⟩⟩

@[simp] theorem val_smul {A : BanachFunctionAlgebra X} (c : ℂ) (f : A) :
    (c • f).val = c • f.val := rfl
@[simp] theorem val_real_smul {A : BanachFunctionAlgebra X} (r : ℝ) (f : A) :
    (r • f).val = r • f.val := rfl

/-- The canonical embedding of a Banach function algebra `A` into `C(X, ℂ)`. -/
@[expose] def toContinuousMap (A : BanachFunctionAlgebra X) : A →ₐ[ℂ] C(X, ℂ) where
  toFun f := (f.val : C(X, ℂ))
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

theorem toContinuousMap_def (A : BanachFunctionAlgebra X) : A.toContinuousMap =
    { toFun := fun f ↦ (f.val : C(X, ℂ)), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl } := rfl
@[simp, grind =] theorem toContinuousMap_apply (A : BanachFunctionAlgebra X) (f : A) :
    A.toContinuousMap f = (f.val : C(X, ℂ)) := rfl
@[simp] theorem toContinuousMap_mk {A : BanachFunctionAlgebra X} (f : A.carrier) :
    A.toContinuousMap ⟨f⟩ = (f : C(X, ℂ)) := rfl
theorem toContinuousMap_injective (A : BanachFunctionAlgebra X) :
    Function.Injective A.toContinuousMap := fun _ _ h ↦ Elem.ext (Subtype.val_injective h)

/-- Point evaluation at `x : X` as a complex character `A →ₐ[ℂ] ℂ`. -/
@[expose] def evalAlgHom (A : BanachFunctionAlgebra X) (x : X) : A →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ x).comp A.toContinuousMap
theorem evalAlgHom_def (A : BanachFunctionAlgebra X) (x : X) :
    A.evalAlgHom x = (ContinuousMap.evalAlgHom ℂ ℂ x).comp A.toContinuousMap := rfl
@[simp, grind =] theorem evalAlgHom_apply (A : BanachFunctionAlgebra X) (x : X) (f : A) :
    A.evalAlgHom x f = A.toContinuousMap f x := rfl

/-- Every element of a Banach function algebra has supremum norm bounded above by its Banach
algebra norm, since point evaluations are characters and hence contractive. -/
theorem supNorm_le_norm (A : BanachFunctionAlgebra X) (f : A) : ‖A.toContinuousMap f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
    NonUnitalAlgHom.norm_apply_le_self (A.evalAlgHom x).toNonUnitalAlgHom f

/-- A Banach function algebra is a **uniform algebra** if its norm coincides with the supremum
norm on `C(X, ℂ)`. -/
@[expose] def IsUniformAlgebra (A : BanachFunctionAlgebra X) : Prop :=
  ∀ f : A, ‖f‖ = ‖A.toContinuousMap f‖
theorem isUniformAlgebra_def (A : BanachFunctionAlgebra X) :
    A.IsUniformAlgebra ↔ ∀ f : A, ‖f‖ = ‖A.toContinuousMap f‖ := Iff.rfl
@[simp, grind =] theorem isUniformAlgebra_iff (A : BanachFunctionAlgebra X) :
    A.IsUniformAlgebra ↔ ∀ f : A, ‖f‖ = ‖A.toContinuousMap f‖ := Iff.rfl

/-- Construct a `BanachFunctionAlgebra X` from a subalgebra satisfying the canonical
`FunctionAlgebra.IsUniformAlgebra` predicate. -/
@[expose] def ofIsUniformAlgebra {A : Subalgebra ℂ C(X, ℂ)}
    (hA : FunctionAlgebra.IsUniformAlgebra A) : BanachFunctionAlgebra X where
  carrier := A
  separatesPoints := fun _ _ hxy ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hne⟩ := hA.separatesPoints hxy; exact ⟨f, hf, hne⟩
  normedCommRing := inferInstance
  normedAlgebra := inferInstance
  completeSpace := hA.completeSpace

@[simp, grind =] theorem ofIsUniformAlgebra_carrier {A : Subalgebra ℂ C(X, ℂ)}
    (hA : FunctionAlgebra.IsUniformAlgebra A) : (ofIsUniformAlgebra hA).carrier = A := rfl

/-- A `BanachFunctionAlgebra` constructed from `FunctionAlgebra.IsUniformAlgebra` is a uniform
algebra. -/
theorem isUniformAlgebra_ofIsUniformAlgebra {A : Subalgebra ℂ C(X, ℂ)}
    (hA : FunctionAlgebra.IsUniformAlgebra A) : (ofIsUniformAlgebra hA).IsUniformAlgebra :=
  fun _ ↦ rfl

/-- The underlying subalgebra `A.carrier` of any uniform `BanachFunctionAlgebra` is closed in
`C(X, ℂ)`. -/
theorem IsUniformAlgebra.isClosed_carrier {A : BanachFunctionAlgebra X} (hA : A.IsUniformAlgebra) :
    IsClosed (A.carrier : Set C(X, ℂ)) := by
  let e : A ≃ₗᵢ[ℂ] A.carrier :=
    { toFun := fun f ↦ f.val, invFun := fun g ↦ ⟨g⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      norm_map' := fun f ↦ (hA f).symm }
  have : CompleteSpace A.carrier :=
    (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mp inferInstance
  exact (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed

/-- The carrier subalgebra of a uniform `BanachFunctionAlgebra` satisfies the canonical
`FunctionAlgebra.IsUniformAlgebra` predicate. -/
theorem IsUniformAlgebra.isUniformAlgebra_carrier {A : BanachFunctionAlgebra X}
    (hA : A.IsUniformAlgebra) : FunctionAlgebra.IsUniformAlgebra A.carrier :=
  (FunctionAlgebra.isUniformAlgebra_iff A.carrier).mpr ⟨hA.isClosed_carrier, fun x y hxy ↦ by
    obtain ⟨f, hf, hne⟩ := A.separatesPoints x y hxy; exact ⟨f, ⟨f, hf, rfl⟩, hne⟩⟩

/-- The **uniform closure** of a Banach function algebra `A`, obtained by taking the norm closure
of `A.carrier` in `C(X, ℂ)` with the induced supremum norm. -/
@[expose] def uniformClosure (A : BanachFunctionAlgebra X) : BanachFunctionAlgebra X where
  carrier := A.carrier.topologicalClosure
  separatesPoints x y hxy := by
    obtain ⟨f, hf, hne⟩ := A.separatesPoints x y hxy
    exact ⟨f, Subalgebra.le_topologicalClosure A.carrier hf, hne⟩
  normedCommRing := inferInstance; normedAlgebra := inferInstance
  completeSpace := (Subalgebra.isClosed_topologicalClosure A.carrier).completeSpace_coe

@[simp, grind =] theorem uniformClosure_carrier (A : BanachFunctionAlgebra X) :
    A.uniformClosure.carrier = A.carrier.topologicalClosure := rfl

/-- The uniform closure of any Banach function algebra is a uniform algebra. -/
theorem isUniformAlgebra_uniformClosure (A : BanachFunctionAlgebra X) :
    A.uniformClosure.IsUniformAlgebra := fun _ ↦ rfl

/-- A Banach function algebra `A` on `X` is **natural** if every complex algebra homomorphism
`A →ₐ[ℂ] ℂ` is point evaluation at some point of `X`. -/
@[expose] def IsNatural (A : BanachFunctionAlgebra X) : Prop :=
  ∀ ψ : A →ₐ[ℂ] ℂ, ∃ x : X, ∀ f : A, ψ f = A.toContinuousMap f x

theorem isNatural_def (A : BanachFunctionAlgebra X) :
    A.IsNatural ↔ ∀ ψ : A →ₐ[ℂ] ℂ, ∃ x : X, ∀ f : A, ψ f = A.toContinuousMap f x := Iff.rfl
@[simp, grind =] theorem isNatural_iff (A : BanachFunctionAlgebra X) :
    A.IsNatural ↔ ∀ ψ : A →ₐ[ℂ] ℂ, ∃ x : X, ∀ f : A, ψ f = A.toContinuousMap f x := Iff.rfl

/-- Because `A` separates points of `X`, the point representing a character of `A` is unique. -/
theorem IsNatural.unique_point (A : BanachFunctionAlgebra X) (ψ : A →ₐ[ℂ] ℂ) {x y : X}
    (hx : ∀ f : A, ψ f = A.toContinuousMap f x) (hy : ∀ f : A, ψ f = A.toContinuousMap f y) :
    x = y := by
  by_contra hxy
  obtain ⟨f, hf, hne⟩ := A.separatesPoints x y hxy
  exact hne ((hx ⟨⟨f, hf⟩⟩).symm.trans (hy ⟨⟨f, hf⟩⟩))

/-- If a nontrivial Banach function algebra on `X` is natural, then `X` is nonempty. -/
theorem nonempty_of_isNatural (A : BanachFunctionAlgebra X) [Nontrivial A] (_hA : A.IsNatural) :
    Nonempty X := by
  by_contra hX; rw [not_nonempty_iff] at hX; have : Subsingleton C(X, ℂ) := inferInstance
  exact one_ne_zero (A.toContinuousMap_injective (Subsingleton.elim (1 : C(X, ℂ)) 0))

/-- Point evaluation at `x : X` as a continuous `ℂ`-linear functional on `A.carrier.toSubmodule`
equipped with the supremum norm. -/
@[expose] def evalDual (A : BanachFunctionAlgebra X) (x : X) :
    StrongDual ℂ A.carrier.toSubmodule :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f : C(X, ℂ)) x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm (f : C(X, ℂ)) x
theorem evalDual_def (A : BanachFunctionAlgebra X) (x : X) (f : A.carrier.toSubmodule) :
    A.evalDual x f = (f : C(X, ℂ)) x := rfl
@[simp, grind =] theorem evalDual_apply (A : BanachFunctionAlgebra X) (x : X)
    (f : A.carrier.toSubmodule) : A.evalDual x f = (f : C(X, ℂ)) x := rfl
theorem norm_evalDual_le_one (A : BanachFunctionAlgebra X) (x : X) : ‖A.evalDual x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
theorem evalDual_mem_closedBall (A : BanachFunctionAlgebra X) (x : X) :
    A.evalDual x ∈ Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1 :=
  (@mem_closedBall_zero_iff (StrongDual ℂ A.carrier.toSubmodule) _ (A.evalDual x) 1).mpr
    (A.norm_evalDual_le_one x)

/-- The **Choquet boundary** of `A`, delegated to the canonical `FunctionAlgebra.choquetBoundary`
on `A.carrier`. -/
@[expose] def choquetBoundary (A : BanachFunctionAlgebra X) : Set X :=
  FunctionAlgebra.choquetBoundary A.carrier
theorem choquetBoundary_eq_functionAlgebra (A : BanachFunctionAlgebra X) :
    A.choquetBoundary = FunctionAlgebra.choquetBoundary A.carrier := rfl
@[simp, grind =] theorem mem_choquetBoundary_iff (A : BanachFunctionAlgebra X) (x : X) :
    x ∈ A.choquetBoundary ↔ A.evalDual x ∈
      Set.extremePoints ℂ (Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1) := by
  rw [choquetBoundary_eq_functionAlgebra,
    FunctionAlgebra.mem_choquetBoundary_iff_extremePoints_closedBall A.carrier x]
  let e : A.carrier.toSubmodule ≃ₗᵢ[ℂ] A.carrier :=
    { toFun := fun f ↦ ⟨f.val, f.property⟩, invFun := fun f ↦ ⟨f.val, f.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  let Ψ : StrongDual ℂ A.carrier ≃ₗᵢ[ℂ] StrongDual ℂ A.carrier.toSubmodule :=
    { toFun := fun φ ↦ φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap,
      invFun := fun ψ ↦ ψ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl,
      right_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl,
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl,
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl,
      norm_map' := fun φ ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦
          (φ.le_opNorm (e f)).trans_eq (congrArg (‖φ‖ * ·) (e.norm_map f)))
        (ContinuousLinearMap.opNorm_le_bound _
          (norm_nonneg (φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) fun f ↦ by
          have h := (φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm f)
          simpa [e.symm.norm_map] using h) }
  have hΨ_eval :
      Ψ (WeakDual.toStrongDual (FunctionAlgebra.evalState A.carrier x)) = A.evalDual x :=
    ContinuousLinearMap.ext fun g ↦ by
      change WeakDual.toStrongDual (FunctionAlgebra.evalState A.carrier x) (e g) = A.evalDual x g
      simp [e, FunctionAlgebra.evalState_apply]
  have hmem_iff : ∀ φ : StrongDual ℂ A.carrier,
      Ψ φ ∈ Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1 ↔
        φ ∈ Metric.closedBall (0 : StrongDual ℂ A.carrier) 1 := fun φ ↦ by
    rw [@mem_closedBall_zero_iff (StrongDual ℂ A.carrier.toSubmodule) _ (Ψ φ) 1,
      @mem_closedBall_zero_iff (StrongDual ℂ A.carrier) _ φ 1, Ψ.norm_map]
  simp only [mem_extremePoints]; rw [← hΨ_eval]; constructor
  · rintro ⟨h0, hext⟩
    refine ⟨(hmem_iff _).mpr h0, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hst := hext (Ψ.symm ψ₁) ((hmem_iff _).mp (by rwa [Ψ.apply_symm_apply]))
      (Ψ.symm ψ₂) ((hmem_iff _).mp (by rwa [Ψ.apply_symm_apply]))
      ⟨a, b, ha, hb, hab, by
        rw [← Ψ.symm.map_smul, ← Ψ.symm.map_smul, ← Ψ.symm.map_add, hcomb, Ψ.symm_apply_apply]⟩
    exact ⟨Ψ.symm.injective (hst.1.trans (Ψ.symm_apply_apply _).symm),
      Ψ.symm.injective (hst.2.trans (Ψ.symm_apply_apply _).symm)⟩
  · rintro ⟨h0, hext⟩
    refine ⟨(hmem_iff _).mp h0, fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hst := hext (Ψ φ₁) ((hmem_iff φ₁).mpr hφ₁) (Ψ φ₂) ((hmem_iff φ₂).mpr hφ₂)
      ⟨a, b, ha, hb, hab, by rw [← Ψ.map_smul, ← Ψ.map_smul, ← Ψ.map_add, hcomb]⟩
    exact ⟨Ψ.injective hst.1, Ψ.injective hst.2⟩
theorem choquetBoundary_def (A : BanachFunctionAlgebra X) :
    A.choquetBoundary = {x : X | A.evalDual x ∈
      Set.extremePoints ℂ (Metric.closedBall (0 : StrongDual ℂ A.carrier.toSubmodule) 1)} :=
  Set.ext (A.mem_choquetBoundary_iff)

/-- The **strong boundary** of `A`, delegated to the canonical `FunctionAlgebra.strongBoundary` on
`A.carrier`. -/
@[expose] def strongBoundary (A : BanachFunctionAlgebra X) : Set X :=
  FunctionAlgebra.strongBoundary A.carrier
theorem strongBoundary_eq_functionAlgebra (A : BanachFunctionAlgebra X) :
    A.strongBoundary = FunctionAlgebra.strongBoundary A.carrier := rfl
@[simp, grind =] theorem mem_strongBoundary_iff (A : BanachFunctionAlgebra X) (x₀ : X) :
    x₀ ∈ A.strongBoundary ↔ ∀ U ∈ 𝓝 x₀, ∀ ε > 0, ∃ f : A, A.toContinuousMap f x₀ = 1 ∧
      ‖A.toContinuousMap f‖ = 1 ∧ ∀ x ∉ U, ‖A.toContinuousMap f x‖ ≤ ε := by
  rw [strongBoundary_eq_functionAlgebra, FunctionAlgebra.mem_strongBoundary_iff,
    FunctionAlgebra.strongBoundaryPoint_iff_forall_nhds]
  exact ⟨fun h U hU ε hε ↦ by
      obtain ⟨f, hfA, hf⟩ := h U hU ε hε
      exact ⟨⟨⟨f, hfA⟩⟩, hf⟩,
    fun h U hU ε hε ↦ by
      obtain ⟨f, hf⟩ := h U hU ε hε
      exact ⟨f.val.val, f.val.property, hf⟩⟩
theorem strongBoundary_def (A : BanachFunctionAlgebra X) : A.strongBoundary = {x₀ : X |
    ∀ U ∈ 𝓝 x₀, ∀ ε > 0, ∃ f : A, A.toContinuousMap f x₀ = 1 ∧ ‖A.toContinuousMap f‖ = 1 ∧
      ∀ x ∉ U, ‖A.toContinuousMap f x‖ ≤ ε} :=
  Set.ext (A.mem_strongBoundary_iff)

/-- The set of **peaking functions** of `A` at `x₀`: elements `f : A` satisfying `f x₀ = 1` and
`f x ∈ B(0, 1) ∪ {1}` for every `x ∈ X`. -/
@[expose] def peakingFunctionsAt (A : BanachFunctionAlgebra X) (x₀ : X) : Set A :=
  {f : A | A.toContinuousMap f x₀ = 1 ∧
    ∀ x : X, A.toContinuousMap f x ∈ Metric.ball (0 : ℂ) 1 ∪ {1}}
theorem peakingFunctionsAt_def (A : BanachFunctionAlgebra X) (x₀ : X) : A.peakingFunctionsAt x₀ =
    {f : A | A.toContinuousMap f x₀ = 1 ∧
      ∀ x : X, A.toContinuousMap f x ∈ Metric.ball (0 : ℂ) 1 ∪ {1}} := rfl
@[simp, grind =] theorem mem_peakingFunctionsAt_iff (A : BanachFunctionAlgebra X) (x₀ : X)
    (f : A) : f ∈ A.peakingFunctionsAt x₀ ↔
      A.toContinuousMap f x₀ = 1 ∧ ∀ x : X, A.toContinuousMap f x ∈ Metric.ball (0 : ℂ) 1 ∪ {1} :=
  Iff.rfl

/-- A point `x₀ ∈ X` is a **peak point** of `A` if there exists a peaking function `f` at `x₀`
whose modulus/value equals `1` only at `x₀`. -/
@[expose] def isPeakPoint (A : BanachFunctionAlgebra X) (x₀ : X) : Prop :=
  ∃ f ∈ A.peakingFunctionsAt x₀, ∀ x : X, A.toContinuousMap f x = 1 → x = x₀
theorem isPeakPoint_def (A : BanachFunctionAlgebra X) (x₀ : X) : A.isPeakPoint x₀ ↔
    ∃ f ∈ A.peakingFunctionsAt x₀, ∀ x : X, A.toContinuousMap f x = 1 → x = x₀ := Iff.rfl
@[simp, grind =] theorem isPeakPoint_iff (A : BanachFunctionAlgebra X) (x₀ : X) :
    A.isPeakPoint x₀ ↔
      ∃ f ∈ A.peakingFunctionsAt x₀, ∀ x : X, A.toContinuousMap f x = 1 → x = x₀ := Iff.rfl

end Basic

section Boundary

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Every strong boundary point of a Banach function algebra belongs to its Choquet boundary. -/
theorem strongBoundary_subset_choquetBoundary (A : BanachFunctionAlgebra X) :
    A.strongBoundary ⊆ A.choquetBoundary :=
  FunctionAlgebra.strongBoundary_subset_choquetBoundary A.carrier

/-- Every peak point of a Banach function algebra is a strong boundary point. -/
theorem isPeakPoint_mem_strongBoundary (A : BanachFunctionAlgebra X) {x₀ : X}
    (hx₀ : A.isPeakPoint x₀) : x₀ ∈ A.strongBoundary := by
  obtain ⟨f, ⟨hfx₀, hfball⟩, hfuniq⟩ := hx₀
  have hfx₀' : (f.val : C(X, ℂ)) x₀ = 1 := hfx₀
  rw [mem_strongBoundary_iff]; intro U hU ε hε; obtain ⟨V, hVU, hVopen, hx₀V⟩ := mem_nhds_iff.mp hU
  have hfall : ∀ x : X, ‖A.toContinuousMap f x‖ ≤ 1 := fun x ↦ by
    rcases hfball x with hlt | heq
    · rw [Metric.mem_ball, dist_zero_right] at hlt; exact hlt.le
    · rw [mem_singleton_iff] at heq; rw [heq, norm_one]
  by_cases hVc : Vᶜ = ∅
  · refine ⟨f, hfx₀, le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr hfall) ?_,
      fun x hxU ↦ ?_⟩
    · calc (1 : ℝ) = ‖A.toContinuousMap f x₀‖ := by rw [hfx₀, norm_one]
        _ ≤ ‖A.toContinuousMap f‖ := ContinuousMap.norm_coe_le_norm _ x₀
    · have hxVc : x ∈ Vᶜ := fun hxV ↦ hxU (hVU hxV); rw [hVc] at hxVc; exact hxVc.elim
  · obtain ⟨x₁, hx₁Vc, hx₁max⟩ := (isClosed_compl_iff.mpr hVopen).isCompact.exists_isMaxOn
      (Set.ne_empty_iff_nonempty.mp hVc) (A.toContinuousMap f).continuous.norm.continuousOn
    set r := ‖A.toContinuousMap f x₁‖
    have hr1 : r < 1 := by
      have hne : x₁ ≠ x₀ := fun h ↦ hx₁Vc (h ▸ hx₀V)
      rcases hfball x₁ with hlt | heq
      · simpa [r] using hlt
      · exfalso; rw [mem_singleton_iff] at heq; exact hne (hfuniq x₁ heq)
    obtain ⟨n, hrn⟩ : ∃ n : ℕ, r ^ n ≤ ε := by
      rcases eq_or_lt_of_le (norm_nonneg (A.toContinuousMap f x₁)) with hr_eq | hr_pos
      · exact ⟨1, by rw [show r = 0 from hr_eq.symm, zero_pow one_ne_zero]; exact hε.le⟩
      · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr1; exact ⟨k, hk.le⟩
    refine ⟨f ^ n, by simp [hfx₀'], le_antisymm
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
        simp only [map_pow, FunLike.coe_pow, Pi.pow_apply, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hfall x)) ?_, fun x hxU ↦ ?_⟩
    · calc (1 : ℝ) = ‖A.toContinuousMap (f ^ n) x₀‖ := by simp [hfx₀']
        _ ≤ ‖A.toContinuousMap (f ^ n)‖ := ContinuousMap.norm_coe_le_norm _ x₀
    · simp only [map_pow, FunLike.coe_pow, Pi.pow_apply, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hx₁max fun hxV ↦ hxU (hVU hxV)) n).trans hrn

/-- The Choquet boundary of a Banach function algebra coincides with the Choquet boundary of its
uniform closure. -/
theorem choquetBoundary_uniformClosure (A : BanachFunctionAlgebra X) :
    A.uniformClosure.choquetBoundary = A.choquetBoundary :=
  FunctionAlgebra.choquetBoundary_topologicalClosure A.carrier

end Boundary

section Browder

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **Browder's Theorem 2.3.4**: for a uniform algebra on a compact Hausdorff space, the strong
boundary coincides with the Choquet boundary. -/
theorem IsUniformAlgebra.strongBoundary_eq_choquetBoundary
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    A.strongBoundary = A.choquetBoundary :=
  FunctionAlgebra.strongBoundary_eq_choquetBoundary hA.isUniformAlgebra_carrier

private lemma norm_le_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re = 1) : z = 1 := by
  have him0 : z.im = 0 := by
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him0

/-- **Hatori–Miura–Takagi Multiplicative Bishop Lemma**: for a uniform algebra `A` on `X`,
`x₀ ∈ A.choquetBoundary`, and `f : A` with `A.toContinuousMap f x₀ ≠ 0`, there exists a peaking
function `g` at `x₀` in the range of `NormedSpace.exp` such that
`(A.toContinuousMap f x₀)⁻¹ • f * g` is also a peaking function at `x₀`. -/
theorem IsUniformAlgebra.exists_peaking_exp_mul_peaking
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) {x₀ : X}
    (hx₀ : x₀ ∈ A.choquetBoundary) (f : A) (hf : A.toContinuousMap f x₀ ≠ 0) :
    ∃ g ∈ A.peakingFunctionsAt x₀ ∩ Set.range (NormedSpace.exp : A → A),
      (A.toContinuousMap f x₀)⁻¹ • f * g ∈ A.peakingFunctionsAt x₀ := by
  have _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hx₀_sb : x₀ ∈ A.strongBoundary :=
    (IsUniformAlgebra.strongBoundary_eq_choquetBoundary A hA).symm ▸ hx₀
  rw [A.mem_strongBoundary_iff] at hx₀_sb
  set ftilde : A := (A.toContinuousMap f x₀)⁻¹ • f
  have hftilde_x₀ : A.toContinuousMap ftilde x₀ = 1 := by
    simp only [ftilde, toContinuousMap_apply, val_smul, SetLike.val_smul,
      smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hf
  set M : ℝ := max ‖A.toContinuousMap ftilde‖ 2 + 1
  have hM_gt_norm : ‖A.toContinuousMap ftilde‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have hM_ge3 : (3 : ℝ) ≤ M := by linarith [le_max_right ‖A.toContinuousMap ftilde‖ (2 : ℝ)]
  have hM_pos : 0 < M := by linarith
  have hlog_pos : 0 < Real.log M := Real.log_pos (by linarith)
  let U : ℕ → Set X := fun n ↦ {x : X | ‖A.toContinuousMap ftilde x‖ < 1 + (1 / 2 : ℝ) ^ (n + 1)}
  let V : ℕ → Set X := fun k ↦ {x : X | ‖A.toContinuousMap ftilde x - 1‖ < (1 / 2 : ℝ) ^ (k + 1)}
  have hU_nhds : ∀ n : ℕ, U n ∈ 𝓝 x₀ := fun n ↦
    (isOpen_lt (A.toContinuousMap ftilde).continuous.norm continuous_const).mem_nhds
      (by simp only [Set.mem_ofPred_eq, hftilde_x₀, norm_one, lt_add_iff_pos_right]; positivity)
  have hV_nhds : ∀ k : ℕ, V k ∈ 𝓝 x₀ := fun k ↦
    (isOpen_lt ((A.toContinuousMap ftilde).continuous.sub continuous_const).norm
      continuous_const).mem_nhds
      (by simp only [Set.mem_ofPred_eq, Pi.sub_apply, hftilde_x₀, sub_self, norm_zero]; positivity)
  have hv_ex (n : ℕ) := hx₀_sb (U n) (hU_nhds n) ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
  have hw_ex (k : ℕ) := hx₀_sb (V k) (hV_nhds k) ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let v : ℕ → A := fun n ↦ (hv_ex n).choose; have hv_spec (n : ℕ) := (hv_ex n).choose_spec
  let w : ℕ → A := fun k ↦ (hw_ex k).choose; have hw_spec (k : ℕ) := (hw_ex k).choose_spec
  let a : ℕ → ℝ | 0 => 2 * Real.log M + 1 | n + 1 => (1 / 2 : ℝ) ^ n
  let b : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    cases n with | zero => dsimp [a]; linarith | succ _ => dsimp [a]; positivity
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by dsimp [b]; positivity
  have ha_summable : Summable a := by
    rw [← summable_nat_add_iff 1]; simpa [a] using summable_geometric_two
  have hb_summable : Summable b := by
    simpa [b, pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hv_le_one (n : ℕ) (x : X) : ‖A.toContinuousMap (v n) x‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (A.toContinuousMap (v n)) x).trans (hv_spec n).2.1.le
  have hw_le_one (k : ℕ) (x : X) : ‖A.toContinuousMap (w k) x‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (A.toContinuousMap (w k)) x).trans (hw_spec k).2.1.le
  have hseq_re_ge : ∀ (q : ℕ → A) (hq : ∀ n x, ‖A.toContinuousMap (q n) x‖ ≤ 1) (n : ℕ) (x : X),
      0 ≤ 1 - (A.toContinuousMap (q n) x).re := fun q hq n x ↦ by
    have := (Complex.re_le_norm (A.toContinuousMap (q n) x)).trans (hq n x); linarith
  have hv_re_ge := hseq_re_ge v hv_le_one; have hw_re_ge := hseq_re_ge w hw_le_one
  have hsum_A : ∀ (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hcs : Summable c) (q : ℕ → A)
      (hq : ∀ n x, ‖A.toContinuousMap (q n) x‖ ≤ 1),
      Summable fun n : ℕ ↦ (c n : ℂ) • ((1 : A) - q n) := by
    intro c hc hcs q hq; refine Summable.of_norm_bounded (hcs.mul_right 2) fun n ↦ ?_
    rw [hA, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc n).le]
    refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ zero_le_two).mpr fun x ↦ ?_)
      (hc n).le
    simp only [map_sub, map_one, sub_apply, one_apply]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hq n x])
  have hsum_u1 := hsum_A a ha_pos ha_summable v hv_le_one
  have hsum_u2 := hsum_A b hb_pos hb_summable w hw_le_one
  let u : A := (∑' n : ℕ, (a n : ℂ) • ((1 : A) - v n)) + (∑' k : ℕ, (b k : ℂ) • ((1 : A) - w k))
  let g : A := NormedSpace.exp (-u)
  have heval_cont : ∀ x : X, Continuous (A.evalAlgHom x) := fun x ↦
    AddMonoidHomClass.continuous_of_bound (A.evalAlgHom x) 1 fun y ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm (A.toContinuousMap y) x).trans (A.supNorm_le_norm y)
  have hu_apply : ∀ x : X, A.toContinuousMap u x =
      (∑' n : ℕ, (a n : ℂ) * (1 - A.toContinuousMap (v n) x)) +
      (∑' k : ℕ, (b k : ℂ) * (1 - A.toContinuousMap (w k) x)) := fun x ↦ by
    have h1 := (hsum_u1.hasSum.map (A.evalAlgHom x) (heval_cont x)).tsum_eq
    have h2 := (hsum_u2.hasSum.map (A.evalAlgHom x) (heval_cont x)).tsum_eq
    have hadd : A.evalAlgHom x u = A.evalAlgHom x (∑' n : ℕ, (a n : ℂ) • ((1 : A) - v n)) +
        A.evalAlgHom x (∑' k : ℕ, (b k : ℂ) • ((1 : A) - w k)) := map_add _ _ _
    rw [← evalAlgHom_apply, hadd, ← h1, ← h2]; simp [evalAlgHom_apply]
  have hg_apply : ∀ x : X, A.toContinuousMap g x = Complex.exp (-A.toContinuousMap u x) :=
    fun x ↦ by
      change A.evalAlgHom x (NormedSpace.exp (-u)) = _
      rw [NormedSpace.map_exp (A.evalAlgHom x) (heval_cont x) (-u), map_neg]
      exact congrFun Complex.exp_eq_exp_ℂ.symm _
  have hsum_re : ∀ (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hcs : Summable c) (q : ℕ → A)
      (hq : ∀ n x, ‖A.toContinuousMap (q n) x‖ ≤ 1) (x : X),
      Summable fun n : ℕ ↦ c n * (1 - (A.toContinuousMap (q n) x).re) := fun c hc hcs q hq x ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc n).le (hseq_re_ge q hq n x))
      (fun n ↦ mul_le_mul_of_nonneg_left (by
        have := (abs_le.mp ((Complex.abs_re_le_norm (A.toContinuousMap (q n) x)).trans
          (hq n x))).1; linarith) (hc n).le) (hcs.mul_right 2)
  have hsum_re1 := hsum_re a ha_pos ha_summable v hv_le_one
  have hsum_re2 := hsum_re b hb_pos hb_summable w hw_le_one
  have hu_re : ∀ x : X, (A.toContinuousMap u x).re =
      (∑' n : ℕ, a n * (1 - (A.toContinuousMap (v n) x).re)) +
      (∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re)) := fun x ↦ by
    have hpart : ∀ (c : ℕ → ℝ) (q : ℕ → A)
        (hs : Summable fun n : ℕ ↦ (c n : ℂ) • ((1 : A) - q n)),
        (∑' n : ℕ, (c n : ℂ) * (1 - A.toContinuousMap (q n) x)).re =
          ∑' n : ℕ, c n * (1 - (A.toContinuousMap (q n) x).re) := fun c q hs ↦ by
      have s : Summable fun n : ℕ ↦ (c n : ℂ) * (1 - A.toContinuousMap (q n) x) := by
        convert (hs.hasSum.map (A.evalAlgHom x) (heval_cont x)).summable using 1
        ext n; simp [evalAlgHom_apply]
      rw [Complex.re_tsum s]; simp
    rw [hu_apply x, Complex.add_re, hpart a v hsum_u1, hpart b w hsum_u2]
  have hu_re_nonneg : ∀ x : X, 0 ≤ (A.toContinuousMap u x).re := fun x ↦ by
    rw [hu_re x]; exact add_nonneg
      (tsum_nonneg fun n ↦ mul_nonneg (ha_pos n).le (hv_re_ge n x))
      (tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x))
  have hgx₀ : A.toContinuousMap g x₀ = 1 := by
    have hvx₀ (n : ℕ) : ((v n).val : C(X, ℂ)) x₀ = 1 := (hv_spec n).1
    have hwx₀ (k : ℕ) : ((w k).val : C(X, ℂ)) x₀ = 1 := (hw_spec k).1
    have hux₀ : A.toContinuousMap u x₀ = 0 := by rw [hu_apply x₀]; simp [hvx₀, hwx₀]
    rw [hg_apply x₀, hux₀, neg_zero, Complex.exp_zero]
  have hgx_eq_one_imp : ∀ x : X, (A.toContinuousMap u x).re = 0 →
      A.toContinuousMap g x = 1 ∧ A.toContinuousMap ftilde x = 1 := by
    intro x hre0; rw [hu_re x] at hre0
    have hvanish : ∀ {c : ℕ → ℝ} {q : ℕ → A}, (∀ n, 0 < c n) →
        (∀ n y, ‖A.toContinuousMap (q n) y‖ ≤ 1) →
        Summable (fun n ↦ c n * (1 - (A.toContinuousMap (q n) x).re)) →
        (∑' n, c n * (1 - (A.toContinuousMap (q n) x).re)) = 0 →
        ∀ n, A.toContinuousMap (q n) x = 1 := by
      intro c q hc hq hsum htsum0 n
      have h0 : c n * (1 - (A.toContinuousMap (q n) x).re) = 0 :=
        le_antisymm ((hsum.le_tsum n fun j _ ↦ mul_nonneg (hc j).le (hseq_re_ge q hq j x)).trans
          htsum0.le) (mul_nonneg (hc n).le (hseq_re_ge q hq n x))
      exact norm_le_one_of_re_eq_one (hq n x)
        (by have := (mul_eq_zero.mp h0).resolve_left (hc n).ne'; linarith)
    have ht1 : 0 ≤ ∑' n : ℕ, a n * (1 - (A.toContinuousMap (v n) x).re) :=
      tsum_nonneg fun n ↦ mul_nonneg (ha_pos n).le (hv_re_ge n x)
    have ht2 : 0 ≤ ∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re) :=
      tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x)
    have hv1 := hvanish ha_pos hv_le_one (hsum_re1 x) (by linarith)
    have hw1 := hvanish hb_pos hw_le_one (hsum_re2 x) (by linarith)
    have hv1' (n : ℕ) : ((v n).val : C(X, ℂ)) x = 1 := hv1 n
    have hw1' (k : ℕ) : ((w k).val : C(X, ℂ)) x = 1 := hw1 k
    have hux : A.toContinuousMap u x = 0 := by rw [hu_apply x]; simp [hv1', hw1']
    refine ⟨by rw [hg_apply x, hux, neg_zero, Complex.exp_zero], ?_⟩
    have hdiff0 : ‖A.toContinuousMap ftilde x - 1‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have hft_k : ‖A.toContinuousMap ftilde x - 1‖ < (1 / 2 : ℝ) ^ (k + 1) := by
        by_contra hnot
        have hwk_le := (hw_spec k).2.2 x hnot; rw [hw1 k, norm_one] at hwk_le
        have : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
        linarith
      have hk1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
  refine ⟨g, ⟨⟨hgx₀, fun x ↦ ?_⟩, ⟨-u, rfl⟩⟩, ?_⟩
  · rcases eq_or_lt_of_le (hu_re_nonneg x) with h0 | hpos
    · exact Or.inr (hgx_eq_one_imp x h0.symm).1
    · left; rw [Metric.mem_ball, dist_zero_right, hg_apply x, Complex.norm_exp, Complex.neg_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  · rw [mem_peakingFunctionsAt_iff]
    refine ⟨by rw [map_mul, mul_apply, hftilde_x₀, hgx₀, mul_one], fun x ↦ ?_⟩
    rw [map_mul, mul_apply]
    rcases eq_or_lt_of_le (hu_re_nonneg x) with h0 | hpos
    · obtain ⟨hg1, hf1⟩ := hgx_eq_one_imp x h0.symm
      exact Or.inr (by rw [hf1, hg1, mul_one, mem_singleton_iff])
    · left; rw [Metric.mem_ball, dist_zero_right, norm_mul, hg_apply x, Complex.norm_exp,
        Complex.neg_re]
      rcases le_or_gt ‖A.toContinuousMap ftilde x‖ 1 with hle1 | hgt1
      · calc ‖A.toContinuousMap ftilde x‖ * Real.exp (-(A.toContinuousMap u x).re)
            ≤ 1 * Real.exp (-(A.toContinuousMap u x).re) :=
              mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)
          _ < 1 := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)]
      · rcases le_or_gt (1 + (1 / 2 : ℝ) ^ 1) ‖A.toContinuousMap ftilde x‖ with hge32 | hlt32
        · have hv0_le : ‖A.toContinuousMap (v 0) x‖ ≤ (1 / 2 : ℝ) ^ 1 :=
            (hv_spec 0).2.2 x (not_lt.mpr hge32)
          have hv0_re : 1 / 2 ≤ 1 - (A.toContinuousMap (v 0) x).re := by
            have hre := (Complex.re_le_norm (A.toContinuousMap (v 0) x)).trans hv0_le
            have hhalf : (1 / 2 : ℝ) ^ 1 = 1 / 2 := pow_one _; linarith
          have ha0 : a 0 = 2 * Real.log M + 1 := rfl
          have hterm0 : Real.log M + 1 / 2 ≤ a 0 * (1 - (A.toContinuousMap (v 0) x).re) := by
            rw [ha0]; nlinarith
          have hu_gt_log : Real.log M < (A.toContinuousMap u x).re := by
            rw [hu_re x]
            have hle_s1 := (hsum_re1 x).le_tsum 0 fun n _ ↦ mul_nonneg (ha_pos n).le (hv_re_ge n x)
            have ht2 : 0 ≤ ∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re) :=
              tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x)
            linarith
          have hexp_lt : Real.exp (-(A.toContinuousMap u x).re) < M⁻¹ := by
            rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) hM_pos, ← Real.exp_log hM_pos]
            exact Real.exp_lt_exp.mpr hu_gt_log
          calc ‖A.toContinuousMap ftilde x‖ * Real.exp (-(A.toContinuousMap u x).re)
              ≤ ‖A.toContinuousMap ftilde x‖ * M⁻¹ :=
                mul_le_mul_of_nonneg_left hexp_lt.le (norm_nonneg _)
            _ < M * M⁻¹ := mul_lt_mul_of_pos_right
                ((ContinuousMap.norm_coe_le_norm _ x).trans_lt hM_gt_norm) (inv_pos.mpr hM_pos)
            _ = 1 := mul_inv_cancel₀ hM_pos.ne'
        · have hex : ∃ j : ℕ, 1 + (1 / 2 : ℝ) ^ (j + 2) ≤ ‖A.toContinuousMap ftilde x‖ := by
            obtain ⟨j, hj⟩ :=
              exists_pow_lt_of_lt_one (sub_pos.mpr hgt1) (by norm_num : (1 / 2 : ℝ) < 1)
            have hj2 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ j :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            exact ⟨j, by linarith⟩
          classical
          let m := Nat.find hex
          have hm_ge : 1 + (1 / 2 : ℝ) ^ (m + 2) ≤ ‖A.toContinuousMap ftilde x‖ := Nat.find_spec hex
          have hm_lt : ‖A.toContinuousMap ftilde x‖ < 1 + (1 / 2 : ℝ) ^ (m + 1) := by
            cases hm0 : m with
            | zero => simpa using hlt32
            | succ j => exact not_le.mp (Nat.find_min hex (by omega))
          have hvm1_le : ‖A.toContinuousMap (v (m + 1)) x‖ ≤ (1 / 2 : ℝ) ^ (m + 2) :=
            (hv_spec (m + 1)).2.2 x (not_lt.mpr hm_ge)
          have hvm1_re : 1 / 2 ≤ 1 - (A.toContinuousMap (v (m + 1)) x).re := by
            have hhalf : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (show 1 ≤ m + 2 by omega)
            have hre := (Complex.re_le_norm (A.toContinuousMap (v (m + 1)) x)).trans hvm1_le
            have h1 : (1 / 2 : ℝ) ^ 1 = 1 / 2 := pow_one _; linarith
          have hu_ge : (1 / 2 : ℝ) ^ (m + 1) ≤ (A.toContinuousMap u x).re := by
            rw [hu_re x]
            have htermm : (1 / 2 : ℝ) ^ (m + 1) ≤
                a (m + 1) * (1 - (A.toContinuousMap (v (m + 1)) x).re) := by
              change (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m * _
              rw [pow_succ]; exact mul_le_mul_of_nonneg_left hvm1_re (by positivity)
            have hle_s1 := (hsum_re1 x).le_tsum (m + 1) fun n _ ↦
              mul_nonneg (ha_pos n).le (hv_re_ge n x)
            have ht2 : 0 ≤ ∑' k : ℕ, b k * (1 - (A.toContinuousMap (w k) x).re) :=
              tsum_nonneg fun k ↦ mul_nonneg (hb_pos k).le (hw_re_ge k x)
            linarith
          have hadd_lt : ‖A.toContinuousMap ftilde x‖ < Real.exp ((1 / 2 : ℝ) ^ (m + 1)) := by
            linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ^ (m + 1) ≠ 0 by positivity)]
          have hexp_le : Real.exp (-(A.toContinuousMap u x).re) ≤
              (Real.exp ((1 / 2 : ℝ) ^ (m + 1)))⁻¹ := by
            rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr hu_ge
          calc ‖A.toContinuousMap ftilde x‖ * Real.exp (-(A.toContinuousMap u x).re)
              ≤ ‖A.toContinuousMap ftilde x‖ * (Real.exp ((1 / 2 : ℝ) ^ (m + 1)))⁻¹ :=
                mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
            _ < Real.exp ((1 / 2 : ℝ) ^ (m + 1)) * (Real.exp ((1 / 2 : ℝ) ^ (m + 1)))⁻¹ :=
                mul_lt_mul_of_pos_right hadd_lt (inv_pos.mpr (Real.exp_pos _))
            _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
end Browder
end BanachFunctionAlgebra
