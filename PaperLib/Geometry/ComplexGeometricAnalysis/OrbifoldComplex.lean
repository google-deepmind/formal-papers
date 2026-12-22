/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Three-Term Cochain Complexes and Euler Characteristic

Elementary theory of three-term complexes `0 → C0 → C1 → C2 → 0` of `ℂ`-vector spaces,
their cohomology spaces `H⁰, H¹, H²`, morphisms and isomorphisms, the nine-term long exact
sequence of a short exact sequence of three-term complexes, propagation of finite-dimensional
cohomology, and additivity of the Euler characteristic `χ = h⁰ - h¹ + h²`.

## Main declarations

* `Projectivization.ThreeTermComplex`, `Projectivization.ThreeTermComplex.H0`,
  `Projectivization.ThreeTermComplex.H1`, `Projectivization.ThreeTermComplex.H2`,
  `Projectivization.ThreeTermComplex.IsFiniteCohomology`,
  `Projectivization.ThreeTermComplex.eulerChar`,
  `Projectivization.ThreeTermComplex.Hom`, `Projectivization.ThreeTermComplex.Iso`,
  `Projectivization.ThreeTermComplex.IsShortExact`,
  `Projectivization.ThreeTermComplex.isFiniteCohomology_mid`,
  `Projectivization.ThreeTermComplex.isFiniteCohomology_left`,
  `Projectivization.ThreeTermComplex.isFiniteCohomology_right`,
  `Projectivization.ThreeTermComplex.eulerChar_ses`.
-/

@[expose] public section

namespace Projectivization

/-! ### Part 1: Three-term complexes of `ℂ`-vector spaces and the nine-term exact sequence -/

/-- A three-term cochain complex `0 → C0 → C1 → C2 → 0` of `ℂ`-vector spaces. -/
structure ThreeTermComplex where
  /-- Degree-0 cochain space. -/
  C0 : Type
  /-- Degree-1 cochain space. -/
  C1 : Type
  /-- Degree-2 cochain space. -/
  C2 : Type
  /-- Additive group structure on `C0`. -/
  [add0 : AddCommGroup C0]
  /-- `ℂ`-vector space structure on `C0`. -/
  [mod0 : Module ℂ C0]
  /-- Additive group structure on `C1`. -/
  [add1 : AddCommGroup C1]
  /-- `ℂ`-vector space structure on `C1`. -/
  [mod1 : Module ℂ C1]
  /-- Additive group structure on `C2`. -/
  [add2 : AddCommGroup C2]
  /-- `ℂ`-vector space structure on `C2`. -/
  [mod2 : Module ℂ C2]
  /-- First coboundary map `C0 → C1`. -/
  d0 : C0 →ₗ[ℂ] C1
  /-- Second coboundary map `C1 → C2`. -/
  d1 : C1 →ₗ[ℂ] C2
  /-- Cochain condition `d1 ∘ d0 = 0`. -/
  d1_comp_d0 : d1.comp d0 = 0

attribute [instance] ThreeTermComplex.add0 ThreeTermComplex.mod0
  ThreeTermComplex.add1 ThreeTermComplex.mod1
  ThreeTermComplex.add2 ThreeTermComplex.mod2

namespace ThreeTermComplex

/-- Zeroth cohomology `H⁰(K) = ker(d⁰)`. -/
abbrev H0 (K : ThreeTermComplex) : Type := LinearMap.ker K.d0

/-- Image of `d⁰` viewed inside `ker(d¹)`. -/
abbrev B1 (K : ThreeTermComplex) : Submodule ℂ (LinearMap.ker K.d1) :=
  (LinearMap.range K.d0).comap (LinearMap.ker K.d1).subtype

/-- First cohomology `H¹(K) = ker(d¹) / im(d⁰)`. -/
abbrev H1 (K : ThreeTermComplex) : Type := (LinearMap.ker K.d1) ⧸ K.B1

/-- Second cohomology `H²(K) = C² / im(d¹)`. -/
abbrev H2 (K : ThreeTermComplex) : Type := K.C2 ⧸ LinearMap.range K.d1

@[simp] theorem d1_d0 (K : ThreeTermComplex) (x : K.C0) : K.d1 (K.d0 x) = 0 :=
  LinearMap.congr_fun K.d1_comp_d0 x

/-- Predicate that all three cohomology spaces `H⁰, H¹, H²` are finite-dimensional over `ℂ`. -/
def IsFiniteCohomology (K : ThreeTermComplex) : Prop :=
  FiniteDimensional ℂ K.H0 ∧ FiniteDimensional ℂ K.H1 ∧ FiniteDimensional ℂ K.H2

/-- Euler characteristic `χ(K) = dim H⁰(K) - dim H¹(K) + dim H²(K)`. -/
noncomputable def eulerChar (K : ThreeTermComplex) : ℤ :=
  (Module.finrank ℂ K.H0 : ℤ) - (Module.finrank ℂ K.H1 : ℤ) + (Module.finrank ℂ K.H2 : ℤ)

theorem eulerChar_def (K : ThreeTermComplex) :
    K.eulerChar =
      (Module.finrank ℂ K.H0 : ℤ) - (Module.finrank ℂ K.H1 : ℤ) + (Module.finrank ℂ K.H2 : ℤ) :=
  rfl

/-- Morphism of three-term complexes of `ℂ`-vector spaces. -/
structure Hom (A B : ThreeTermComplex) where
  /-- Degree-0 component. -/
  f0 : A.C0 →ₗ[ℂ] B.C0
  /-- Degree-1 component. -/
  f1 : A.C1 →ₗ[ℂ] B.C1
  /-- Degree-2 component. -/
  f2 : A.C2 →ₗ[ℂ] B.C2
  /-- Commutativity with `d0`. -/
  comm0 : f1.comp A.d0 = B.d0.comp f0
  /-- Commutativity with `d1`. -/
  comm1 : f2.comp A.d1 = B.d1.comp f1

@[simp] theorem Hom.comm0_apply {A B : ThreeTermComplex} (f : Hom A B) (x : A.C0) :
    f.f1 (A.d0 x) = B.d0 (f.f0 x) := LinearMap.congr_fun f.comm0 x

@[simp] theorem Hom.comm1_apply {A B : ThreeTermComplex} (f : Hom A B) (x : A.C1) :
    f.f2 (A.d1 x) = B.d1 (f.f1 x) := LinearMap.congr_fun f.comm1 x

/-- Induced map on `H⁰`. -/
def mapH0 {A B : ThreeTermComplex} (f : Hom A B) : A.H0 →ₗ[ℂ] B.H0 :=
  LinearMap.codRestrict (LinearMap.ker B.d0) (f.f0.comp (LinearMap.ker A.d0).subtype) fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← f.comm0_apply,
      LinearMap.mem_ker.mp x.property, map_zero]

/-- Induced map on `H¹`. -/
def mapH1 {A B : ThreeTermComplex} (f : Hom A B) : A.H1 →ₗ[ℂ] B.H1 :=
  Submodule.mapQ A.B1 B.B1
    (LinearMap.codRestrict (LinearMap.ker B.d1) (f.f1.comp (LinearMap.ker A.d1).subtype) fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← f.comm1_apply,
        LinearMap.mem_ker.mp x.property, map_zero])
    (fun x hx ↦ by
      rcases hx with ⟨a0, ha0⟩
      exact ⟨f.f0 a0, by
        change B.d0 (f.f0 a0) = f.f1 x.val
        rw [← f.comm0_apply, ha0]; rfl⟩)

/-- Induced map on `H²`. -/
def mapH2 {A B : ThreeTermComplex} (f : Hom A B) : A.H2 →ₗ[ℂ] B.H2 :=
  Submodule.mapQ (LinearMap.range A.d1) (LinearMap.range B.d1) f.f2 (fun x hx ↦ by
    rcases hx with ⟨a1, rfl⟩
    exact ⟨f.f1 a1, (f.comm1_apply a1).symm⟩)

/-- Isomorphism of three-term complexes. -/
structure Iso (A B : ThreeTermComplex) where
  /-- Degree-0 linear equivalence. -/
  e0 : A.C0 ≃ₗ[ℂ] B.C0
  /-- Degree-1 linear equivalence. -/
  e1 : A.C1 ≃ₗ[ℂ] B.C1
  /-- Degree-2 linear equivalence. -/
  e2 : A.C2 ≃ₗ[ℂ] B.C2
  /-- Commutativity with `d0`. -/
  comm0 : ∀ x, e1 (A.d0 x) = B.d0 (e0 x)
  /-- Commutativity with `d1`. -/
  comm1 : ∀ x, e2 (A.d1 x) = B.d1 (e1 x)

/-- Induced equivalence on `H⁰` from an isomorphism of three-term complexes. -/
def Iso.equivH0 {A B : ThreeTermComplex} (e : Iso A B) : A.H0 ≃ₗ[ℂ] B.H0 :=
  LinearEquiv.ofLinearMap
    (mapH0 ⟨e.e0.toLinearMap, e.e1.toLinearMap, e.e2.toLinearMap,
      LinearMap.ext e.comm0, LinearMap.ext e.comm1⟩)
    (mapH0 ⟨e.e0.symm.toLinearMap, e.e1.symm.toLinearMap, e.e2.symm.toLinearMap,
      LinearMap.ext fun y ↦ e.e1.injective (by simp [e.comm0]),
      LinearMap.ext fun y ↦ e.e2.injective (by simp [e.comm1])⟩)
    (LinearMap.ext fun y ↦ Subtype.ext (e.e0.apply_symm_apply y.val))
    (LinearMap.ext fun x ↦ Subtype.ext (e.e0.symm_apply_apply x.val))

/-- Induced equivalence on `H¹` from an isomorphism of three-term complexes. -/
def Iso.equivH1 {A B : ThreeTermComplex} (e : Iso A B) : A.H1 ≃ₗ[ℂ] B.H1 :=
  LinearEquiv.ofLinearMap
    (mapH1 ⟨e.e0.toLinearMap, e.e1.toLinearMap, e.e2.toLinearMap,
      LinearMap.ext e.comm0, LinearMap.ext e.comm1⟩)
    (mapH1 ⟨e.e0.symm.toLinearMap, e.e1.symm.toLinearMap, e.e2.symm.toLinearMap,
      LinearMap.ext fun y ↦ e.e1.injective (by simp [e.comm0]),
      LinearMap.ext fun y ↦ e.e2.injective (by simp [e.comm1])⟩)
    (LinearMap.ext fun y ↦ by
      obtain ⟨y1, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact congrArg Submodule.Quotient.mk (Subtype.ext (e.e1.apply_symm_apply y1.val)))
    (LinearMap.ext fun x ↦ by
      obtain ⟨x1, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg Submodule.Quotient.mk (Subtype.ext (e.e1.symm_apply_apply x1.val)))

/-- Induced equivalence on `H²` from an isomorphism of three-term complexes. -/
def Iso.equivH2 {A B : ThreeTermComplex} (e : Iso A B) : A.H2 ≃ₗ[ℂ] B.H2 :=
  LinearEquiv.ofLinearMap
    (mapH2 ⟨e.e0.toLinearMap, e.e1.toLinearMap, e.e2.toLinearMap,
      LinearMap.ext e.comm0, LinearMap.ext e.comm1⟩)
    (mapH2 ⟨e.e0.symm.toLinearMap, e.e1.symm.toLinearMap, e.e2.symm.toLinearMap,
      LinearMap.ext fun y ↦ e.e1.injective (by simp [e.comm0]),
      LinearMap.ext fun y ↦ e.e2.injective (by simp [e.comm1])⟩)
    (LinearMap.ext fun y ↦ by
      obtain ⟨y2, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact congrArg Submodule.Quotient.mk (e.e2.apply_symm_apply y2))
    (LinearMap.ext fun x ↦ by
      obtain ⟨x2, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg Submodule.Quotient.mk (e.e2.symm_apply_apply x2))

/-- An isomorphism of three-term complexes preserves finite-dimensional cohomology. -/
theorem Iso.isFiniteCohomology_iff {A B : ThreeTermComplex} (e : Iso A B) :
    A.IsFiniteCohomology ↔ B.IsFiniteCohomology :=
  ⟨fun ⟨_, _, _⟩ ↦ ⟨Module.Finite.equiv e.equivH0, Module.Finite.equiv e.equivH1,
      Module.Finite.equiv e.equivH2⟩,
   fun ⟨_, _, _⟩ ↦ ⟨Module.Finite.equiv e.equivH0.symm, Module.Finite.equiv e.equivH1.symm,
      Module.Finite.equiv e.equivH2.symm⟩⟩

/-- An isomorphism of three-term complexes preserves Euler characteristic. -/
theorem Iso.eulerChar_eq {A B : ThreeTermComplex} (e : Iso A B) :
    A.eulerChar = B.eulerChar := by
  rw [eulerChar_def, eulerChar_def, e.equivH0.finrank_eq, e.equivH1.finrank_eq,
    e.equivH2.finrank_eq]

/-- Short exactness of `0 → A → B → C → 0` for three-term complexes. -/
def IsShortExact {A B C : ThreeTermComplex} (f : Hom A B) (g : Hom B C) : Prop :=
  Function.Injective f.f0 ∧ Function.Injective f.f1 ∧ Function.Injective f.f2 ∧
  Function.Surjective g.f0 ∧ Function.Surjective g.f1 ∧ Function.Surjective g.f2 ∧
  LinearMap.range f.f0 = LinearMap.ker g.f0 ∧
  LinearMap.range f.f1 = LinearMap.ker g.f1 ∧
  LinearMap.range f.f2 = LinearMap.ker g.f2

private lemma finiteDimensional_of_exact {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (α : U →ₗ[ℂ] V) (β : V →ₗ[ℂ] W) (hex : LinearMap.range α = LinearMap.ker β)
    (_hU : FiniteDimensional ℂ U) (_hW : FiniteDimensional ℂ W) :
    FiniteDimensional ℂ V := by
  have h1 : FiniteDimensional ℂ (LinearMap.ker β) := by
    rw [← hex]; exact Module.Finite.range α
  have h2 : FiniteDimensional ℂ (V ⧸ LinearMap.ker β) :=
    Module.Finite.equiv β.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker β)

private lemma finiteDimensional_of_inj {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (α : U →ₗ[ℂ] V) (hα : Function.Injective α) (_hV : FiniteDimensional ℂ V) :
    FiniteDimensional ℂ U :=
  Module.Finite.equiv (LinearEquiv.ofInjective α hα).symm

private lemma finiteDimensional_of_surj {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (α : U →ₗ[ℂ] V) (hα : Function.Surjective α) (_hU : FiniteDimensional ℂ U) :
    FiniteDimensional ℂ V :=
  Module.Finite.of_surjective α hα

private lemma finrank_exact_step {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (α : U →ₗ[ℂ] V) (β : V →ₗ[ℂ] W) (hex : LinearMap.range α = LinearMap.ker β)
    (_hV : FiniteDimensional ℂ V) :
    Module.finrank ℂ V =
      Module.finrank ℂ (LinearMap.range α) + Module.finrank ℂ (LinearMap.range β) := by
  have h := LinearMap.finrank_range_add_finrank_ker β
  rw [← hex] at h; omega

private lemma exists_delta0_lift {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (c : C.H0) :
    ∃ a1 : LinearMap.ker A.d1, ∃ b0 : B.C0, g.f0 b0 = c.val ∧ f.f1 a1.val = B.d0 b0 := by
  obtain ⟨b0, hb0⟩ := h.2.2.2.1 c.val
  have hg1 : g.f1 (B.d0 b0) = 0 := by
    rw [g.comm0_apply, hb0, LinearMap.mem_ker.mp c.property]
  have hmem : B.d0 b0 ∈ LinearMap.range f.f1 := by rw [h.2.2.2.2.2.2.2.1]; exact hg1
  rcases hmem with ⟨a1, ha1⟩
  have hd1 : A.d1 a1 = 0 := h.2.2.1 (by rw [f.comm1_apply, ha1, B.d1_d0, map_zero])
  exact ⟨⟨a1, hd1⟩, b0, hb0, ha1⟩

private lemma delta0_well_defined {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (c : C.H0) (a1 a1' : LinearMap.ker A.d1) (b0 b0' : B.C0)
    (hb0 : g.f0 b0 = c.val) (ha1 : f.f1 a1.val = B.d0 b0)
    (hb0' : g.f0 b0' = c.val) (ha1' : f.f1 a1'.val = B.d0 b0') :
    Submodule.Quotient.mk (p := A.B1) a1 = Submodule.Quotient.mk (p := A.B1) a1' := by
  rw [Submodule.Quotient.eq]
  have hdiff : g.f0 (b0 - b0') = 0 := by rw [map_sub, hb0, hb0', sub_self]
  have hmem0 : b0 - b0' ∈ LinearMap.range f.f0 := by rw [h.2.2.2.2.2.2.1]; exact hdiff
  rcases hmem0 with ⟨a0, ha0⟩
  refine ⟨a0, ?_⟩
  change A.d0 a0 = a1.val - a1'.val
  apply h.2.1
  rw [f.comm0_apply, ha0, map_sub, map_sub, ha1, ha1']

private noncomputable def delta0 {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) : C.H0 →ₗ[ℂ] A.H1 where
  toFun c := Submodule.Quotient.mk (exists_delta0_lift h c).choose
  map_add' c1 c2 := by
    obtain ⟨b1, hb1, ha1⟩ := (exists_delta0_lift h c1).choose_spec
    obtain ⟨b2, hb2, ha2⟩ := (exists_delta0_lift h c2).choose_spec
    obtain ⟨b12, hb12, ha12⟩ := (exists_delta0_lift h (c1 + c2)).choose_spec
    rw [← Submodule.Quotient.mk_add]
    exact delta0_well_defined h (c1 + c2) _ ((exists_delta0_lift h c1).choose +
        (exists_delta0_lift h c2).choose) b12 (b1 + b2)
      hb12 ha12 (by rw [map_add, hb1, hb2]; rfl)
      (by rw [Submodule.coe_add, map_add, map_add, ha1, ha2])
  map_smul' r c := by
    obtain ⟨b, hb, ha⟩ := (exists_delta0_lift h c).choose_spec
    obtain ⟨br, hbr, har⟩ := (exists_delta0_lift h (r • c)).choose_spec
    change Submodule.Quotient.mk (exists_delta0_lift h (r • c)).choose =
      r • Submodule.Quotient.mk (exists_delta0_lift h c).choose
    rw [← Submodule.Quotient.mk_smul]
    exact delta0_well_defined h (r • c) _ (r • (exists_delta0_lift h c).choose) br (r • b)
      hbr har (by rw [map_smul, hb]; rfl)
      (by rw [SetLike.val_smul, map_smul, map_smul, ha])

private lemma delta0_eq {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (c : C.H0) (a1 : LinearMap.ker A.d1) (b0 : B.C0)
    (hb0 : g.f0 b0 = c.val) (ha1 : f.f1 a1.val = B.d0 b0) :
    delta0 h c = Submodule.Quotient.mk a1 := by
  obtain ⟨b', hb', ha'⟩ := (exists_delta0_lift h c).choose_spec
  exact delta0_well_defined h c _ a1 b' b0 hb' ha' hb0 ha1

private lemma exists_delta1_lift {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (c1 : LinearMap.ker C.d1) :
    ∃ a2 : A.C2, ∃ b1 : B.C1, g.f1 b1 = c1.val ∧ f.f2 a2 = B.d1 b1 := by
  obtain ⟨b1, hb1⟩ := h.2.2.2.2.1 c1.val
  have hg2 : g.f2 (B.d1 b1) = 0 := by
    rw [g.comm1_apply, hb1, LinearMap.mem_ker.mp c1.property]
  have hmem : B.d1 b1 ∈ LinearMap.range f.f2 := by rw [h.2.2.2.2.2.2.2.2]; exact hg2
  rcases hmem with ⟨a2, ha2⟩
  exact ⟨a2, b1, hb1, ha2⟩

private lemma delta1_well_defined {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (c1 : LinearMap.ker C.d1) (a2 a2' : A.C2) (b1 b1' : B.C1)
    (hb1 : g.f1 b1 = c1.val) (ha2 : f.f2 a2 = B.d1 b1)
    (hb1' : g.f1 b1' = c1.val) (ha2' : f.f2 a2' = B.d1 b1') :
    Submodule.Quotient.mk (p := LinearMap.range A.d1) a2 =
      Submodule.Quotient.mk (p := LinearMap.range A.d1) a2' := by
  rw [Submodule.Quotient.eq]
  have hdiff : g.f1 (b1 - b1') = 0 := by rw [map_sub, hb1, hb1', sub_self]
  have hmem1 : b1 - b1' ∈ LinearMap.range f.f1 := by rw [h.2.2.2.2.2.2.2.1]; exact hdiff
  rcases hmem1 with ⟨a1, ha1⟩
  refine ⟨a1, ?_⟩
  apply h.2.2.1
  rw [f.comm1_apply, ha1, map_sub, map_sub, ha2, ha2']

private noncomputable def delta1 {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) : C.H1 →ₗ[ℂ] A.H2 :=
  Submodule.liftQ C.B1
    { toFun := fun c1 ↦ Submodule.Quotient.mk (exists_delta1_lift h c1).choose,
      map_add' := fun c1 c2 ↦ by
        obtain ⟨b1, hb1, ha1⟩ := (exists_delta1_lift h c1).choose_spec
        obtain ⟨b2, hb2, ha2⟩ := (exists_delta1_lift h c2).choose_spec
        obtain ⟨b12, hb12, ha12⟩ := (exists_delta1_lift h (c1 + c2)).choose_spec
        rw [← Submodule.Quotient.mk_add]
        exact delta1_well_defined h (c1 + c2) _ ((exists_delta1_lift h c1).choose +
            (exists_delta1_lift h c2).choose) b12 (b1 + b2)
          hb12 ha12 (by rw [map_add, hb1, hb2]; rfl) (by rw [map_add, map_add, ha1, ha2]),
      map_smul' := fun r c1 ↦ by
        obtain ⟨b1, hb1, ha1⟩ := (exists_delta1_lift h c1).choose_spec
        obtain ⟨br, hbr, har⟩ := (exists_delta1_lift h (r • c1)).choose_spec
        change Submodule.Quotient.mk (exists_delta1_lift h (r • c1)).choose =
          r • Submodule.Quotient.mk (exists_delta1_lift h c1).choose
        rw [← Submodule.Quotient.mk_smul]
        exact delta1_well_defined h (r • c1) _ (r • (exists_delta1_lift h c1).choose) br (r • b1)
          hbr har (by rw [map_smul, hb1]; rfl) (by rw [map_smul, map_smul, ha1]) }
    (fun c1 hc1 ↦ by
      rw [LinearMap.mem_ker]
      rcases hc1 with ⟨c0, hc0⟩
      obtain ⟨b0, hb0⟩ := h.2.2.2.1 c0
      obtain ⟨b1, hb1, ha2⟩ := (exists_delta1_lift h c1).choose_spec
      change Submodule.Quotient.mk (p := LinearMap.range A.d1) (exists_delta1_lift h c1).choose =
        Submodule.Quotient.mk (p := LinearMap.range A.d1) 0
      exact delta1_well_defined h c1 _ 0 b1 (B.d0 b0) hb1 ha2
        (by rw [g.comm0_apply, hb0]; exact hc0) (by rw [map_zero, B.d1_d0]))

private lemma delta1_eq {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (c1 : LinearMap.ker C.d1) (a2 : A.C2) (b1 : B.C1)
    (hb1 : g.f1 b1 = c1.val) (ha2 : f.f2 a2 = B.d1 b1) :
    delta1 h (Submodule.Quotient.mk c1) = Submodule.Quotient.mk a2 := by
  obtain ⟨b', hb', ha'⟩ := (exists_delta1_lift h c1).choose_spec
  exact delta1_well_defined h c1 _ a2 b' b1 hb' ha' hb1 ha2

private lemma ses_exact_nine {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) :
    Function.Injective (mapH0 f) ∧
    LinearMap.range (mapH0 f) = LinearMap.ker (mapH0 g) ∧
    LinearMap.range (mapH0 g) = LinearMap.ker (delta0 h) ∧
    LinearMap.range (delta0 h) = LinearMap.ker (mapH1 f) ∧
    LinearMap.range (mapH1 f) = LinearMap.ker (mapH1 g) ∧
    LinearMap.range (mapH1 g) = LinearMap.ker (delta1 h) ∧
    LinearMap.range (delta1 h) = LinearMap.ker (mapH2 f) ∧
    LinearMap.range (mapH2 f) = LinearMap.ker (mapH2 g) ∧
    Function.Surjective (mapH2 g) := by
  have hfg0 : ∀ x, g.f0 (f.f0 x) = 0 := fun x ↦ by
    have : f.f0 x ∈ LinearMap.ker g.f0 := by rw [← h.2.2.2.2.2.2.1]; exact ⟨x, rfl⟩
    exact this
  have hfg1 : ∀ x, g.f1 (f.f1 x) = 0 := fun x ↦ by
    have : f.f1 x ∈ LinearMap.ker g.f1 := by rw [← h.2.2.2.2.2.2.2.1]; exact ⟨x, rfl⟩
    exact this
  have hfg2 : ∀ x, g.f2 (f.f2 x) = 0 := fun x ↦ by
    have : f.f2 x ∈ LinearMap.ker g.f2 := by rw [← h.2.2.2.2.2.2.2.2]; exact ⟨x, rfl⟩
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mapH0 f injective
    intro x y hxy; apply Subtype.ext; exact h.1 (congrArg Subtype.val hxy)
  · -- range (mapH0 f) = ker (mapH0 g)
    ext b; constructor
    · rintro ⟨a, rfl⟩; apply Subtype.ext; exact hfg0 a.val
    · intro hb
      have hg0 : g.f0 b.val = 0 := congrArg Subtype.val hb
      obtain ⟨a0, ha0⟩ := (h.2.2.2.2.2.2.1.symm ▸ hg0 : b.val ∈ LinearMap.range f.f0)
      have ha0_ker : A.d0 a0 = 0 := h.2.1 (by
        rw [f.comm0_apply, ha0, LinearMap.mem_ker.mp b.property, map_zero])
      exact ⟨⟨a0, ha0_ker⟩, Subtype.ext ha0⟩
  · -- range (mapH0 g) = ker (delta0 h)
    ext c; constructor
    · rintro ⟨b, rfl⟩
      rw [LinearMap.mem_ker, delta0_eq h (mapH0 g b) 0 b.val rfl
        (by rw [Submodule.coe_zero, map_zero, LinearMap.mem_ker.mp b.property]),
        Submodule.Quotient.mk_zero]
    · intro hc
      rw [LinearMap.mem_ker] at hc
      obtain ⟨a1, b0, hb0, ha1⟩ := exists_delta0_lift h c
      rw [delta0_eq h c a1 b0 hb0 ha1, Submodule.Quotient.mk_eq_zero] at hc
      rcases hc with ⟨a0, ha0⟩
      have hd0 : B.d0 (b0 - f.f0 a0) = 0 := by
        rw [map_sub, ← f.comm0_apply, ← ha1, ha0, Submodule.coe_subtype, sub_self]
      refine ⟨⟨b0 - f.f0 a0, hd0⟩, Subtype.ext ?_⟩
      change g.f0 (b0 - f.f0 a0) = c.val
      rw [map_sub, hb0, hfg0, sub_zero]
  · -- range (delta0 h) = ker (mapH1 f)
    ext x; obtain ⟨a1, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨a1', b0, hb0, ha1'⟩ := exists_delta0_lift h c
      rw [delta0_eq h c a1' b0 hb0 ha1'] at hc
      rw [LinearMap.mem_ker, ← hc]
      change Submodule.Quotient.mk (p := B.B1) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨b0, ha1'.symm⟩
    · intro hx
      rw [LinearMap.mem_ker] at hx
      change Submodule.Quotient.mk (p := B.B1) _ = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨b0, hb0⟩
      have hc0 : C.d0 (g.f0 b0) = 0 := by
        rw [← g.comm0_apply, hb0]; exact hfg1 a1.val
      refine ⟨⟨g.f0 b0, hc0⟩, delta0_eq h ⟨g.f0 b0, hc0⟩ a1 b0 rfl hb0.symm⟩
  · -- range (mapH1 f) = ker (mapH1 g)
    ext x; obtain ⟨b1, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a1, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [LinearMap.mem_ker, ← hy]
      change Submodule.Quotient.mk (p := C.B1) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨0, by simp [hfg1]⟩
    · intro hx
      rw [LinearMap.mem_ker] at hx
      change Submodule.Quotient.mk (p := C.B1) _ = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨c0, hc0⟩
      obtain ⟨b0, hb0⟩ := h.2.2.2.1 c0
      have hg1 : g.f1 (b1.val - B.d0 b0) = 0 := by
        rw [map_sub, g.comm0_apply, hb0, hc0]; exact sub_self _
      obtain ⟨a1, ha1⟩ := (h.2.2.2.2.2.2.2.1.symm ▸ hg1 : b1.val - B.d0 b0 ∈ LinearMap.range f.f1)
      have ha1_ker : A.d1 a1 = 0 := h.2.2.1 (by
        rw [f.comm1_apply, ha1, map_sub, LinearMap.mem_ker.mp b1.property, B.d1_d0, sub_self,
          map_zero])
      refine ⟨Submodule.Quotient.mk ⟨a1, ha1_ker⟩, ?_⟩
      change Submodule.Quotient.mk (p := B.B1) _ = Submodule.Quotient.mk (p := B.B1) b1
      rw [Submodule.Quotient.eq]
      exact ⟨-b0, by change B.d0 (-b0) = f.f1 a1 - b1.val; rw [map_neg, ha1]; abel⟩
  · -- range (mapH1 g) = ker (delta1 h)
    ext x; obtain ⟨c1, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨b1, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [LinearMap.mem_ker, ← hy]
      change delta1 h (Submodule.Quotient.mk _) = 0
      rw [delta1_eq h _ 0 b1.val rfl (by rw [map_zero, LinearMap.mem_ker.mp b1.property]),
        Submodule.Quotient.mk_zero]
    · intro hx
      rw [LinearMap.mem_ker] at hx
      obtain ⟨a2, b1, hb1, ha2⟩ := exists_delta1_lift h c1
      rw [delta1_eq h c1 a2 b1 hb1 ha2, Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨a1, ha1⟩
      have hd1 : B.d1 (b1 - f.f1 a1) = 0 := by
        rw [map_sub, ← f.comm1_apply, ← ha2, ha1, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨b1 - f.f1 a1, hd1⟩, ?_⟩
      change Submodule.Quotient.mk (p := C.B1) _ = Submodule.Quotient.mk (p := C.B1) c1
      congr 1; apply Subtype.ext
      change g.f1 (b1 - f.f1 a1) = c1.val
      rw [map_sub, hb1, hfg1, sub_zero]
  · -- range (delta1 h) = ker (mapH2 f)
    ext x; obtain ⟨a2, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨c1, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨a2', b1, hb1, ha2'⟩ := exists_delta1_lift h c1
      rw [delta1_eq h c1 a2' b1 hb1 ha2'] at hy
      rw [LinearMap.mem_ker, ← hy]
      change Submodule.Quotient.mk (p := LinearMap.range B.d1) (f.f2 a2') = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨b1, ha2'.symm⟩
    · intro hx
      rw [LinearMap.mem_ker] at hx
      change Submodule.Quotient.mk (p := LinearMap.range B.d1) (f.f2 a2) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨b1, hb1⟩
      have hc1 : C.d1 (g.f1 b1) = 0 := by rw [← g.comm1_apply, hb1]; exact hfg2 a2
      refine ⟨Submodule.Quotient.mk ⟨g.f1 b1, hc1⟩, delta1_eq h ⟨g.f1 b1, hc1⟩ a2 b1 rfl hb1.symm⟩
  · -- range (mapH2 f) = ker (mapH2 g)
    ext x; obtain ⟨b2, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a2, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [LinearMap.mem_ker, ← hy]
      change Submodule.Quotient.mk (p := LinearMap.range C.d1) (g.f2 (f.f2 a2)) = 0
      rw [hfg2, Submodule.Quotient.mk_zero]
    · intro hx
      rw [LinearMap.mem_ker] at hx
      change Submodule.Quotient.mk (p := LinearMap.range C.d1) (g.f2 b2) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨c1, hc1⟩
      obtain ⟨b1, hb1⟩ := h.2.2.2.2.1 c1
      have hg2 : g.f2 (b2 - B.d1 b1) = 0 := by
        rw [map_sub, g.comm1_apply, hb1, hc1, sub_self]
      obtain ⟨a2, ha2⟩ := (h.2.2.2.2.2.2.2.2.symm ▸ hg2 : b2 - B.d1 b1 ∈ LinearMap.range f.f2)
      refine ⟨Submodule.Quotient.mk a2, ?_⟩
      change Submodule.Quotient.mk (p := LinearMap.range B.d1) (f.f2 a2) =
        Submodule.Quotient.mk (p := LinearMap.range B.d1) b2
      rw [Submodule.Quotient.eq]
      exact ⟨-b1, by rw [map_neg, ha2]; abel⟩
  · -- mapH2 g surjective
    intro y
    obtain ⟨c2, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b2, rfl⟩ := h.2.2.2.2.2.1 c2
    exact ⟨Submodule.Quotient.mk b2, rfl⟩

/-- Finite-dimensional cohomology propagates from `A` and `C` to `B` in a short exact sequence. -/
theorem isFiniteCohomology_mid {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (hA : A.IsFiniteCohomology) (hC : C.IsFiniteCohomology) :
    B.IsFiniteCohomology := by
  obtain ⟨_, e0, _, _, e1, _, _, e2, _⟩ := ses_exact_nine h
  exact ⟨finiteDimensional_of_exact _ _ e0 hA.1 hC.1,
    finiteDimensional_of_exact _ _ e1 hA.2.1 hC.2.1,
    finiteDimensional_of_exact _ _ e2 hA.2.2 hC.2.2⟩

/-- Finite-dimensional cohomology propagates from `B` and `C` to `A` in a short exact sequence. -/
theorem isFiniteCohomology_left {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (hB : B.IsFiniteCohomology) (hC : C.IsFiniteCohomology) :
    A.IsFiniteCohomology := by
  obtain ⟨hinj, _, _, e01, _, _, e12, _, _⟩ := ses_exact_nine h
  exact ⟨finiteDimensional_of_inj (mapH0 f) hinj hB.1,
    finiteDimensional_of_exact _ _ e01 hC.1 hB.2.1,
    finiteDimensional_of_exact _ _ e12 hC.2.1 hB.2.2⟩

/-- Finite-dimensional cohomology propagates from `A` and `B` to `C` in a short exact sequence. -/
theorem isFiniteCohomology_right {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (hA : A.IsFiniteCohomology) (hB : B.IsFiniteCohomology) :
    C.IsFiniteCohomology := by
  obtain ⟨_, _, e00, _, _, e11, _, _, hsurj⟩ := ses_exact_nine h
  exact ⟨finiteDimensional_of_exact _ _ e00 hB.1 hA.2.1,
    finiteDimensional_of_exact _ _ e11 hB.2.1 hA.2.2,
    finiteDimensional_of_surj (mapH2 g) hsurj hB.2.2⟩

/-- Additivity of the Euler characteristic on a short exact sequence of three-term complexes. -/
theorem eulerChar_ses {A B C : ThreeTermComplex} {f : Hom A B} {g : Hom B C}
    (h : IsShortExact f g) (hA : A.IsFiniteCohomology) (hB : B.IsFiniteCohomology)
    (hC : C.IsFiniteCohomology) :
    B.eulerChar = A.eulerChar + C.eulerChar := by
  obtain ⟨hinj, e0, e00, e01, e1, e11, e12, e2, hsurj⟩ := ses_exact_nine h
  have rA0 : Module.finrank ℂ A.H0 = Module.finrank ℂ (LinearMap.range (mapH0 f)) :=
    (LinearEquiv.ofInjective (mapH0 f) hinj).finrank_eq
  have rB0 := finrank_exact_step _ _ e0 hB.1
  have rC0 := finrank_exact_step _ _ e00 hC.1
  have rA1 := finrank_exact_step _ _ e01 hA.2.1
  have rB1 := finrank_exact_step _ _ e1 hB.2.1
  have rC1 := finrank_exact_step _ _ e11 hC.2.1
  have rA2 := finrank_exact_step _ _ e12 hA.2.2
  have rB2 := finrank_exact_step _ _ e2 hB.2.2
  have rC2 : Module.finrank ℂ C.H2 = Module.finrank ℂ (LinearMap.range (mapH2 g)) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  rw [eulerChar_def, eulerChar_def, eulerChar_def]
  omega

end ThreeTermComplex

end Projectivization
