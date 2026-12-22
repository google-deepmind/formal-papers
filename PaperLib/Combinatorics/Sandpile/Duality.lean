/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Sandpile.Basic
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Module.CharacterModule

import TauCeti.Algebra.Module.CharacterModule

/-!
# Pontryagin Duality and Canonical Self-Duality of Sandpile Groups

This module develops the circle Pontryagin dual `PontryaginDual A := A →+ AddCircle (1 : ℝ)` for
arbitrary additive abelian groups (including exactness via divisibility of `ℝ/ℤ` and point
separation via `ℚ/ℤ ↪ ℝ/ℤ`, the cardinality identity `Nat.card (PontryaginDual A) = Nat.card A`
for finite `A`, the equivalence between divisibility of `A` and torsion-freeness of
`PontryaginDual A`, and the canonical isomorphism between `PontryaginDual` of a direct limit and
the inverse limit of Pontryagin duals), establishes the canonical symmetric nondegenerate
self-duality `G(Γ) ≃+ PontryaginDual (G(Γ))` of finite connected sandpile groups, derives the
canonical involutive bijection between sandpile monomorphisms and epimorphisms, and provides
explicit nontrivial witnesses on the path `P₃`, the 4-cycle `C₄`, `AddCircle (1 : ℚ)`, and `ℤ`.

## Main declarations

- `Sandpile.PontryaginDual`, `Sandpile.dualMap`, `Sandpile.ratAddCircleToReal`,
  `Sandpile.exists_pontryaginDual_apply_ne_zero`, `Sandpile.eq_zero_of_pontryaginDual_apply`,
  `Sandpile.dualMap_surjective_of_injective`, `Sandpile.dualMap_injective_of_surjective`,
  `Sandpile.injective_of_dualMap_surjective`, `Sandpile.surjective_of_dualMap_injective`,
  `Sandpile.dualMap_surjective_iff_injective`, `Sandpile.dualMap_injective_iff_surjective`,
  `Sandpile.characterModuleEquivPontryaginDual`, `Sandpile.finite_pontryaginDual`,
  `Sandpile.natCard_pontryaginDual_eq`, `Sandpile.divisible_iff_pontryaginDual_torsionFree`,
  `Sandpile.DirectLimitDualInvLimit`, `Sandpile.directLimitDualInvLimit_def`,
  `Sandpile.mem_directLimitDualInvLimit_iff`,
  `Sandpile.pontryaginDualDirectLimitEquivInvLimit`,
  `Sandpile.pontryaginDualDirectLimitEquivInvLimit_apply`,
  `Sandpile.pontryaginDualDirectLimitEquivInvLimit_symm_apply_of`,
  `Sandpile.directLimit_divisible_iff_dualInvLimit_torsionFree`: Pontryagin dual, exactness,
  finite cardinality, divisibility/torsion-free duality, and direct/inverse limit duality.
- `Sandpile.sandpilePairing`, `Sandpile.strictlyHarmonicToPontryaginDual`,
  `Sandpile.strictlyHarmonicEquivPontryaginDual`, `Sandpile.sandpileSelfDuality`,
  `Sandpile.sandpilePairingSelf`, `Sandpile.sandpilePairingSelf_symm`,
  `Sandpile.sandpilePairingSelf_eq_zero_left_iff`,
  `Sandpile.sandpilePairingSelf_eq_zero_right_iff`: canonical symmetric nondegenerate self-duality
  of finite connected sandpile groups.
- `Sandpile.sandpileDualHom`, `Sandpile.sandpilePairingSelf_dualHom_left`,
  `Sandpile.sandpileDualHom_involutive`, `Sandpile.sandpileDualHom_id`,
  `Sandpile.sandpileDualHom_comp`, `Sandpile.sandpileDualHom_surjective_iff_injective`,
  `Sandpile.sandpileDualHom_injective_iff_surjective`, `Sandpile.sandpileMonoEquivEpi`: canonical
  involutive correspondence between sandpile monomorphisms and epimorphisms.
- `Sandpile.pathThreeGraph`, `Sandpile.cycleFourGraph`, and explicit positive/negative witnesses
  for `IsBoundary`, `IsInterior`, `Harmonic`, `StrictlyHarmonic`, `finrank_harmonicR`,
  `SandpileGroup`, `ExtendedSandpileGroup`, `sandpileSelfDuality`,
  `divisible_iff_pontryaginDual_torsionFree`, and `DirectLimitDualInvLimit`.

## References

* Mikhail Shkolnikov, *Algebraic Limits of Sandpiles*, arXiv:2506.09912 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped Graph

universe u v u₁ v₁ u₂ v₂

namespace Sandpile

/-! ### 1. Circle Pontryagin Dual and Exactness -/

section Pontryagin

/-- The circle-valued Pontryagin dual `A* = Hom_ℤ(A, ℝ/ℤ)` of an additive abelian group `A`. -/
abbrev PontryaginDual (A : Type*) [AddCommGroup A] : Type _ :=
  A →+ AddCircle (1 : ℝ)

/-- Contravariant dual homomorphism `f* : B* →+ A*` induced by precomposition with `f : A →+ B`. -/
def dualMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    PontryaginDual B →+ PontryaginDual A where
  toFun χ := χ.comp f
  map_zero' := by ext a; rfl
  map_add' _ _ := by ext a; rfl

@[simp, grind =]
theorem dualMap_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (χ : PontryaginDual B) (a : A) : dualMap f χ a = χ (f a) := rfl

@[simp]
theorem dualMap_id (A : Type*) [AddCommGroup A] :
    dualMap (AddMonoidHom.id A) = AddMonoidHom.id (PontryaginDual A) := by
  ext χ a; rfl

theorem dualMap_comp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) : dualMap (g.comp f) = (dualMap f).comp (dualMap g) := by
  ext χ a; rfl

@[simp]
theorem dualMap_zero (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    dualMap (0 : A →+ B) = 0 := by
  ext χ a; simp

/-- Canonical embedding `ℚ/ℤ ↪ ℝ/ℤ` induced by `ℚ ↪ ℝ`. -/
noncomputable def ratAddCircleToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom)
    fun q hq ↦ by
      rcases AddSubgroup.mem_zmultiples_iff.mp hq with ⟨n, rfl⟩
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩

@[simp, grind =]
theorem ratAddCircleToReal_coe (q : ℚ) :
    ratAddCircleToReal (q : AddCircle (1 : ℚ)) = ((q : ℝ) : AddCircle (1 : ℝ)) := rfl

theorem ratAddCircleToReal_injective : Function.Injective ratAddCircleToReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx
    have hq : q = (n : ℚ) := Rat.cast_injective (α := ℝ) <| by simpa using hn.symm
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨n, by simp [hq]⟩

/-- Every torsion element of `ℝ/ℤ` lies in the image of `ℚ/ℤ ↪ ℝ/ℤ`. -/
theorem exists_ratAddCircleToReal_eq_of_isOfFinAddOrder {x : AddCircle (1 : ℝ)}
    (hx : IsOfFinAddOrder x) : ∃ y : AddCircle (1 : ℚ), ratAddCircleToReal y = x := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    obtain ⟨q, hq⟩ := (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ))).mp hx
    refine ⟨(q : AddCircle (1 : ℚ)), ?_⟩
    rw [ratAddCircleToReal_coe]
    simpa [div_one] using congrArg (fun r : ℝ ↦ (r : AddCircle (1 : ℝ))) hq

/-- Circle-valued characters separate points of every additive abelian group. -/
theorem exists_pontryaginDual_apply_ne_zero {A : Type*} [AddCommGroup A] {a : A} (ha : a ≠ 0) :
    ∃ χ : PontryaginDual A, χ a ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  refine ⟨ratAddCircleToReal.comp c, fun h0 ↦ hc ?_⟩
  exact ratAddCircleToReal_injective <| by
    change ratAddCircleToReal (c a) = 0 at h0
    rw [h0, map_zero]

theorem eq_zero_of_pontryaginDual_apply {A : Type*} [AddCommGroup A] {a : A}
    (h : ∀ χ : PontryaginDual A, χ a = 0) : a = 0 := by
  by_contra ha
  obtain ⟨χ, hχ⟩ := exists_pontryaginDual_apply_ne_zero ha
  exact hχ (h χ)

/-- Exactness (injectivity to surjectivity): if `f` is injective, `dualMap f` is surjective. -/
theorem dualMap_surjective_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Injective f) : Function.Surjective (dualMap f) :=
  (Module.Baer.of_isDivisibleBy (AddCircle (1 : ℝ))).extension_property_addMonoidHom f hf

/-- Exactness (surjectivity to injectivity): if `f` is surjective, `dualMap f` is injective. -/
theorem dualMap_injective_of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Surjective f) : Function.Injective (dualMap f) := by
  intro χ₁ χ₂ h
  ext b
  obtain ⟨a, rfl⟩ := hf b
  exact DFunLike.congr_fun h a

/-- Converse exactness: if `dualMap f` is surjective, then `f` is injective. -/
theorem injective_of_dualMap_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Surjective (dualMap f)) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine eq_zero_of_pontryaginDual_apply fun χ ↦ ?_
  obtain ⟨ψ, rfl⟩ := hf χ
  rw [dualMap_apply, ha, map_zero]

/-- Converse exactness: if `dualMap f` is injective, then `f` is surjective. -/
theorem surjective_of_dualMap_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Injective (dualMap f)) : Function.Surjective f := by
  intro b
  have hq : QuotientAddGroup.mk' f.range b = 0 := by
    refine eq_zero_of_pontryaginDual_apply fun χ ↦ ?_
    let ψ : PontryaginDual B := χ.comp (QuotientAddGroup.mk' f.range)
    have hψ : dualMap f ψ = 0 := by
      ext a
      have hmem : f a ∈ f.range := ⟨a, rfl⟩
      have hz : (QuotientAddGroup.mk' f.range (f a) : B ⧸ f.range) = 0 :=
        (QuotientAddGroup.eq_zero_iff (f a)).mpr hmem
      change χ (QuotientAddGroup.mk' f.range (f a)) = 0
      rw [hz, map_zero]
    have h0 : ψ = 0 := hf (by rwa [map_zero])
    exact DFunLike.congr_fun h0 b
  exact (QuotientAddGroup.eq_zero_iff b).mp hq

/-- `dualMap f` is surjective if and only if `f` is injective. -/
theorem dualMap_surjective_iff_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Function.Surjective (dualMap f) ↔ Function.Injective f :=
  ⟨injective_of_dualMap_surjective, dualMap_surjective_of_injective⟩

/-- `dualMap f` is injective if and only if `f` is surjective. -/
theorem dualMap_injective_iff_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Function.Injective (dualMap f) ↔ Function.Surjective f :=
  ⟨surjective_of_dualMap_injective, dualMap_injective_of_surjective⟩

/-- For any finite abelian group `A`, `CharacterModule A ≃+ PontryaginDual A`. -/
noncomputable def characterModuleEquivPontryaginDual (A : Type*) [AddCommGroup A] [Finite A] :
    CharacterModule A ≃+ PontryaginDual A := by
  let φ : CharacterModule A →+ PontryaginDual A :=
    { toFun := fun c ↦ ratAddCircleToReal.comp c
      map_zero' := by ext a; exact map_zero ratAddCircleToReal
      map_add' := fun _ _ ↦ by ext a; exact map_add ratAddCircleToReal _ _ }
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro c₁ c₂ h
    ext a
    exact ratAddCircleToReal_injective (DFunLike.congr_fun h a)
  · intro χ
    have hrat : ∀ a : A, ∃ y : AddCircle (1 : ℚ), ratAddCircleToReal y = χ a := fun a ↦
      exists_ratAddCircleToReal_eq_of_isOfFinAddOrder
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr <| by
          obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite a)
          exact ⟨n, hn, by rw [← map_nsmul, hna, map_zero]⟩)
    choose g hg using hrat
    let c : CharacterModule A :=
      { toFun := g
        map_zero' := ratAddCircleToReal_injective (by rw [hg, map_zero, map_zero])
        map_add' := fun a b ↦ ratAddCircleToReal_injective (by
          rw [hg, map_add, map_add, hg, hg]) }
    exact ⟨c, by ext a; exact hg a⟩

@[simp, grind =]
theorem characterModuleEquivPontryaginDual_apply {A : Type*} [AddCommGroup A] [Finite A]
    (c : CharacterModule A) (a : A) :
    characterModuleEquivPontryaginDual A c a = ratAddCircleToReal (c a) := rfl

/-- The Pontryagin dual of a finite abelian group is finite. -/
theorem finite_pontryaginDual (A : Type*) [AddCommGroup A] [Finite A] :
    Finite (PontryaginDual A) :=
  Finite.of_equiv (CharacterModule A) (characterModuleEquivPontryaginDual A).toEquiv

/-- The Pontryagin dual of a finite abelian group has the same cardinality as the group. -/
theorem natCard_pontryaginDual_eq (A : Type*) [AddCommGroup A] [Finite A] :
    Nat.card (PontryaginDual A) = Nat.card A := by
  rw [Nat.card_congr (characterModuleEquivPontryaginDual A).toEquiv.symm,
    TauCeti.natCard_characterModule]

/-- An additive abelian group `A` is divisible if and only if its circle Pontryagin dual
`PontryaginDual A` is torsion-free. -/
theorem divisible_iff_pontryaginDual_torsionFree (A : Type*) [AddCommGroup A] :
    (∀ n : ℕ, 0 < n → ∀ a : A, ∃ b : A, n • b = a) ↔
      (∀ n : ℕ, 0 < n → ∀ χ : PontryaginDual A, n • χ = 0 → χ = 0) := by
  refine ⟨fun hdiv n hn χ hχ ↦ ?_, fun htf n hn a ↦ ?_⟩
  · ext a
    obtain ⟨b, rfl⟩ := hdiv n hn a
    rw [map_nsmul]
    simpa only [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply] using DFunLike.congr_fun hχ b
  · let S : AddSubgroup A :=
      { carrier := {x : A | ∃ b : A, n • b = x}
        zero_mem' := ⟨0, nsmul_zero n⟩
        add_mem' := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦ ⟨b₁ + b₂, by rw [smul_add, h₁, h₂]⟩
        neg_mem' := fun ⟨b, h⟩ ↦ ⟨-b, by rw [smul_neg, h]⟩ }
    change a ∈ S
    by_contra ha
    have hq : QuotientAddGroup.mk' S a ≠ 0 := fun h0 ↦ ha ((QuotientAddGroup.eq_zero_iff a).mp h0)
    obtain ⟨ψ, hψ⟩ := exists_pontryaginDual_apply_ne_zero hq
    let χ : PontryaginDual A := ψ.comp (QuotientAddGroup.mk' S)
    have hχ0 : n • χ = 0 := by
      ext x
      have hx : n • x ∈ S := ⟨x, rfl⟩
      have hmk : QuotientAddGroup.mk' S (n • x) = 0 :=
        (QuotientAddGroup.eq_zero_iff (n • x)).mpr hx
      rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply,
        ← map_nsmul, ← map_nsmul, hmk, map_zero]
    exact hψ (DFunLike.congr_fun (htf n hn χ hχ0) a)

/-- The inverse limit of the Pontryagin duals `PontryaginDual (G i)` along the dual transition
maps `dualMap (f i j h)`, realized as the subgroup of compatible families in
`∀ i, PontryaginDual (G i)`. -/
def DirectLimitDualInvLimit {ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (f : ∀ i j, i ≤ j → G i →+ G j) : AddSubgroup (∀ i, PontryaginDual (G i)) where
  carrier := {χ | ∀ i j (h : i ≤ j), dualMap (f i j h) (χ j) = χ i}
  zero_mem' _ _ _ := map_zero _
  add_mem' h₁ h₂ i j h := by
    simp only [Pi.add_apply, map_add, h₁ i j h, h₂ i j h]
  neg_mem' hχ i j h := by
    simp only [Pi.neg_apply, map_neg, hχ i j h]

theorem directLimitDualInvLimit_def {ι : Type*} [Preorder ι] (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] (f : ∀ i j, i ≤ j → G i →+ G j) :
    (DirectLimitDualInvLimit G f : Set (∀ i, PontryaginDual (G i))) =
      {χ | ∀ i j (h : i ≤ j), dualMap (f i j h) (χ j) = χ i} := rfl

@[simp, grind =]
theorem mem_directLimitDualInvLimit_iff {ι : Type*} [Preorder ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] {f : ∀ i j, i ≤ j → G i →+ G j}
    {χ : ∀ i, PontryaginDual (G i)} :
    χ ∈ DirectLimitDualInvLimit G f ↔
      ∀ i j (h : i ≤ j), dualMap (f i j h) (χ j) = χ i := Iff.rfl

/-- Canonical isomorphism between the Pontryagin dual of `AddCommGroup.DirectLimit G f` and the
inverse limit `DirectLimitDualInvLimit G f` of the Pontryagin duals. -/
noncomputable def pontryaginDualDirectLimitEquivInvLimit {ι : Type*} [Preorder ι] [DecidableEq ι]
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] (f : ∀ i j, i ≤ j → G i →+ G j) :
    PontryaginDual (AddCommGroup.DirectLimit G f) ≃+ DirectLimitDualInvLimit G f where
  toFun ψ := ⟨fun i ↦ ψ.comp (AddCommGroup.DirectLimit.of G f i), fun i j h ↦ by
    ext x
    exact congrArg ψ (AddCommGroup.DirectLimit.of_f h x)⟩
  invFun χ := AddCommGroup.DirectLimit.lift G f (AddCircle (1 : ℝ)) χ.val fun i j h x ↦
    DFunLike.congr_fun (χ.property i j h) x
  left_inv ψ := AddCommGroup.DirectLimit.lift_comp_of _ ψ
  right_inv χ := Subtype.ext <| funext fun i ↦ AddMonoidHom.ext fun x ↦
    AddCommGroup.DirectLimit.lift_of (f := f) (AddCircle (1 : ℝ)) χ.val
      (fun i j h y ↦ DFunLike.congr_fun (χ.property i j h) y) i x
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

@[grind =]
theorem pontryaginDualDirectLimitEquivInvLimit_apply {ι : Type*} [Preorder ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, AddCommGroup (G i)] {f : ∀ i j, i ≤ j → G i →+ G j}
    (ψ : PontryaginDual (AddCommGroup.DirectLimit G f)) (i : ι) (x : G i) :
    (pontryaginDualDirectLimitEquivInvLimit G f ψ).val i x =
      ψ (AddCommGroup.DirectLimit.of G f i x) := rfl

@[grind =]
theorem pontryaginDualDirectLimitEquivInvLimit_symm_apply_of {ι : Type*} [Preorder ι]
    [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {f : ∀ i j, i ≤ j → G i →+ G j}
    (χ : DirectLimitDualInvLimit G f) (i : ι) (x : G i) :
    (pontryaginDualDirectLimitEquivInvLimit G f).symm χ
        (AddCommGroup.DirectLimit.of G f i x) = χ.val i x :=
  AddCommGroup.DirectLimit.lift_of (f := f) (AddCircle (1 : ℝ)) χ.val
    (fun i j h y ↦ DFunLike.congr_fun (χ.property i j h) y) i x

/-- `AddCommGroup.DirectLimit G f` is divisible if and only if the inverse limit
`DirectLimitDualInvLimit G f` of Pontryagin duals is torsion-free. -/
theorem directLimit_divisible_iff_dualInvLimit_torsionFree {ι : Type*} [Preorder ι] [DecidableEq ι]
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] (f : ∀ i j, i ≤ j → G i →+ G j) :
    (∀ n : ℕ, 0 < n → ∀ a : AddCommGroup.DirectLimit G f, ∃ b, n • b = a) ↔
      (∀ n : ℕ, 0 < n → ∀ χ : DirectLimitDualInvLimit G f, n • χ = 0 → χ = 0) := by
  rw [divisible_iff_pontryaginDual_torsionFree]
  let e := pontryaginDualDirectLimitEquivInvLimit G f
  refine ⟨fun h n hn χ hχ ↦ ?_, fun h n hn ψ hψ ↦ ?_⟩
  · have hsymm : n • e.symm χ = 0 := by rw [← map_nsmul, hχ, map_zero]
    have h0 := h n hn (e.symm χ) hsymm
    exact e.symm.injective (by rwa [map_zero])
  · have he : n • e ψ = 0 := by rw [← map_nsmul, hψ, map_zero]
    have h0 := h n hn (e ψ) he
    exact e.injective (by rwa [map_zero])

end Pontryagin

/-! ### 2. Canonical Self-Duality of Sandpile Groups -/

section SelfDuality

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G))

/-- Canonical biadditive pairing `Q : G(Γ) × ker(Δ ⊗ ℝ/ℤ) → ℝ/ℤ` given by
`Q([φ], ψ) = ∑ v, φ v • ψ v`. -/
noncomputable def sandpilePairing :
    SandpileGroup G s →+ StrictlyHarmonic G s (AddCircle (1 : ℝ)) →+ AddCircle (1 : ℝ) :=
  let eval : (NonSink G s → ℤ) →ₗ[ℤ]
      (StrictlyHarmonic G s (AddCircle (1 : ℝ)) →ₗ[ℤ] AddCircle (1 : ℝ)) :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ ∑ v : NonSink G s, φ v • ψ.val v
          map_add' := fun ψ₁ ψ₂ ↦ by simp [smul_add, Finset.sum_add_distrib]
          map_smul' := fun c ψ ↦ by
            simp only [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            exact smul_comm (φ v) c (ψ.val v) }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [mul_smul] }
  let lifted : SandpileGroup G s →ₗ[ℤ]
      (StrictlyHarmonic G s (AddCircle (1 : ℝ)) →ₗ[ℤ] AddCircle (1 : ℝ)) :=
    Submodule.liftQ _ eval fun g ⟨u, hu⟩ ↦ by
      rw [LinearMap.mem_ker]
      ext ψ
      change ∑ v : NonSink G s, g v • ψ.val v = 0
      rw [← hu]
      calc
        ∑ v : NonSink G s, reducedLaplacianHom G s ℤ u v • ψ.val v
            = ∑ v : NonSink G s, ∑ w : NonSink G s,
                (reducedLaplacianMatrix G s v w * u w) • ψ.val v := by
              refine Finset.sum_congr rfl fun v _ ↦ by
                rw [reducedLaplacianHom_apply, Finset.sum_smul]
                exact Finset.sum_congr rfl fun w _ ↦ by simp
        _ = ∑ w : NonSink G s, ∑ v : NonSink G s,
              u w • (reducedLaplacianMatrix G s w v • ψ.val v) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              have hsymm := congrFun (congrFun (reducedLaplacianMatrix_isSymm G s) v) w
              rw [Matrix.transpose_apply] at hsymm
              rw [← hsymm, mul_comm, mul_smul]
        _ = ∑ w : NonSink G s, u w • reducedLaplacianHom G s (AddCircle (1 : ℝ)) ψ.val w := by
              refine Finset.sum_congr rfl fun w _ ↦ by
                rw [reducedLaplacianHom_apply, Finset.smul_sum]
        _ = 0 := Finset.sum_eq_zero fun w _ ↦ by
              rw [(mem_strictlyHarmonic_iff G s).mp ψ.property w, smul_zero]
  { toFun := fun x ↦ (lifted x).toAddMonoidHom
    map_zero' := by ext ψ; exact congrArg (fun f ↦ f ψ) (map_zero lifted)
    map_add' := fun x y ↦ by ext ψ; exact congrArg (fun f ↦ f ψ) (map_add lifted x y) }

@[simp, grind =]
theorem sandpilePairing_mk (φ : NonSink G s → ℤ)
    (ψ : StrictlyHarmonic G s (AddCircle (1 : ℝ))) :
    sandpilePairing G s (Submodule.Quotient.mk φ) ψ = ∑ v : NonSink G s, φ v • ψ.val v := rfl

/-- Adjoint homomorphism `ker(Δ ⊗ ℝ/ℤ) →+ G(Γ)*` sending `ψ` to `Q(·, ψ)`. -/
noncomputable def strictlyHarmonicToPontryaginDual :
    StrictlyHarmonic G s (AddCircle (1 : ℝ)) →+ PontryaginDual (SandpileGroup G s) :=
  (sandpilePairing G s).flip

@[simp, grind =]
theorem strictlyHarmonicToPontryaginDual_apply (ψ : StrictlyHarmonic G s (AddCircle (1 : ℝ)))
    (x : SandpileGroup G s) :
    strictlyHarmonicToPontryaginDual G s ψ x = sandpilePairing G s x ψ := rfl

/-- The adjoint map `ker(Δ ⊗ ℝ/ℤ) →+ G(Γ)*` is injective. -/
theorem strictlyHarmonicToPontryaginDual_injective :
    Function.Injective (strictlyHarmonicToPontryaginDual G s) := by
  rw [injective_iff_map_eq_zero]
  intro ψ hψ
  apply Subtype.ext
  ext w
  have hw := DFunLike.congr_fun hψ (Submodule.Quotient.mk (Pi.single w (1 : ℤ)))
  rw [strictlyHarmonicToPontryaginDual_apply, sandpilePairing_mk] at hw
  simpa [Pi.single_apply] using hw

/-- Canonical isomorphism `ker(Δ ⊗ ℝ/ℤ) ≃+ G(Γ)*` for a finite connected multigraph. -/
noncomputable def strictlyHarmonicEquivPontryaginDual [Finite E(G)] (hG : G.Connected) :
    StrictlyHarmonic G s (AddCircle (1 : ℝ)) ≃+ PontryaginDual (SandpileGroup G s) := by
  have : Finite (SandpileGroup G s) := finite_sandpileGroup G s hG
  have : Finite (StrictlyHarmonic G s (AddCircle (1 : ℝ))) :=
    Finite.of_equiv _ (sandpileGroupEquivStrictlyHarmonicCircle G s hG).toEquiv
  have : Finite (PontryaginDual (SandpileGroup G s)) := finite_pontryaginDual _
  let _ : Fintype (StrictlyHarmonic G s (AddCircle (1 : ℝ))) := Fintype.ofFinite _
  let _ : Fintype (PontryaginDual (SandpileGroup G s)) := Fintype.ofFinite _
  refine AddEquiv.ofBijective (strictlyHarmonicToPontryaginDual G s) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨strictlyHarmonicToPontryaginDual_injective G s, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (sandpileGroupEquivStrictlyHarmonicCircle G s hG).toEquiv.symm,
    natCard_pontryaginDual_eq]

@[simp, grind =]
theorem strictlyHarmonicEquivPontryaginDual_apply [Finite E(G)] (hG : G.Connected)
    (ψ : StrictlyHarmonic G s (AddCircle (1 : ℝ))) (x : SandpileGroup G s) :
    strictlyHarmonicEquivPontryaginDual G s hG ψ x = sandpilePairing G s x ψ := rfl

/-- Canonical self-duality isomorphism `G(Γ) ≃+ G(Γ)*` for a finite connected multigraph. -/
noncomputable def sandpileSelfDuality [Finite E(G)] (hG : G.Connected) :
    SandpileGroup G s ≃+ PontryaginDual (SandpileGroup G s) :=
  (sandpileGroupEquivStrictlyHarmonicCircle G s hG).toAddEquiv.trans
    (strictlyHarmonicEquivPontryaginDual G s hG)

/-- The canonical circle-valued self-pairing `B_G : G(Γ) →+ G(Γ) →+ ℝ/ℤ`. -/
noncomputable def sandpilePairingSelf [Finite E(G)] (hG : G.Connected) :
    SandpileGroup G s →+ SandpileGroup G s →+ AddCircle (1 : ℝ) :=
  (sandpileSelfDuality G s hG).toAddMonoidHom

@[simp, grind =]
theorem sandpilePairingSelf_apply [Finite E(G)] (hG : G.Connected) (x y : SandpileGroup G s) :
    sandpilePairingSelf G s hG x y = sandpileSelfDuality G s hG x y := rfl

/-- Explicit real-dot-product formula for the canonical sandpile self-pairing on cosets. -/
theorem sandpilePairingSelf_mk [Finite E(G)] (hG : G.Connected) (φ η : NonSink G s → ℤ) :
    sandpilePairingSelf G s hG (Submodule.Quotient.mk φ) (Submodule.Quotient.mk η) =
      (((fun v ↦ (η v : ℝ)) ⬝ᵥ
        (((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun w ↦ (φ w : ℝ))) : ℝ) :
        AddCircle (1 : ℝ)) := by
  change sandpilePairing G s (Submodule.Quotient.mk η)
    (sandpileGroupEquivStrictlyHarmonicCircle G s hG (Submodule.Quotient.mk φ)) = _
  rw [sandpilePairing_mk]
  simp only [sandpileGroupEquivStrictlyHarmonicCircle_apply_mk, reducedLaplacianREquiv_symm_apply,
    dotProduct]
  rw [show (∑ v : NonSink G s,
      η v • ((((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ
        fun w ↦ (φ w : ℝ)) v : AddCircle (1 : ℝ))) =
      ∑ v : NonSink G s,
        (((η v : ℝ) * (((reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ
          fun w ↦ (φ w : ℝ)) v : ℝ) : AddCircle (1 : ℝ)) from
    Finset.sum_congr rfl fun v _ ↦ by rw [← AddCircle.coe_zsmul, zsmul_eq_mul]]
  exact (QuotientAddGroup.mk_sum _ _).symm

/-- The canonical sandpile self-pairing is symmetric. -/
theorem sandpilePairingSelf_symm [Finite E(G)] (hG : G.Connected) (x y : SandpileGroup G s) :
    sandpilePairingSelf G s hG x y = sandpilePairingSelf G s hG y x := by
  induction x using Submodule.Quotient.induction_on with
  | H φ =>
    induction y using Submodule.Quotient.induction_on with
    | H η =>
      rw [sandpilePairingSelf_mk, sandpilePairingSelf_mk]
      congr 1
      let M : Matrix (NonSink G s) (NonSink G s) ℝ :=
        (reducedLaplacianMatrix G s).map (Int.cast : ℤ → ℝ)
      have hMsymm : Mᵀ = M := by
        ext v w
        simpa [M] using congrArg (Int.cast : ℤ → ℝ)
          (congrFun (congrFun (reducedLaplacianMatrix_isSymm G s) v) w)
      have hMinv : M⁻¹ᵀ = M⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hMsymm]
      calc
        (fun v ↦ (η v : ℝ)) ⬝ᵥ (M⁻¹ *ᵥ fun w ↦ (φ w : ℝ))
            = ((fun v ↦ (η v : ℝ)) ᵥ* M⁻¹) ⬝ᵥ (fun w ↦ (φ w : ℝ)) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = (M⁻¹ᵀ *ᵥ fun v ↦ (η v : ℝ)) ⬝ᵥ (fun w ↦ (φ w : ℝ)) := by
              rw [Matrix.mulVec_transpose]
        _ = (M⁻¹ *ᵥ fun v ↦ (η v : ℝ)) ⬝ᵥ (fun w ↦ (φ w : ℝ)) := by rw [hMinv]
        _ = (fun w ↦ (φ w : ℝ)) ⬝ᵥ (M⁻¹ *ᵥ fun v ↦ (η v : ℝ)) := dotProduct_comm _ _

/-- Left nondegeneracy of the canonical sandpile self-pairing. -/
theorem sandpilePairingSelf_eq_zero_left_iff [Finite E(G)] (hG : G.Connected)
    (x : SandpileGroup G s) :
    (∀ y : SandpileGroup G s, sandpilePairingSelf G s hG x y = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ (sandpileSelfDuality G s hG).injective ?_, fun hx y ↦ by rw [hx, map_zero]; rfl⟩
  rw [map_zero]
  ext y
  exact h y

/-- Right nondegeneracy of the canonical sandpile self-pairing. -/
theorem sandpilePairingSelf_eq_zero_right_iff [Finite E(G)] (hG : G.Connected)
    (y : SandpileGroup G s) :
    (∀ x : SandpileGroup G s, sandpilePairingSelf G s hG x y = 0) ↔ y = 0 := by
  simpa only [sandpilePairingSelf_symm G s hG] using sandpilePairingSelf_eq_zero_left_iff G s hG y

end SelfDuality

/-! ### 3. Canonical Correspondence Between Monomorphisms and Epimorphisms -/

section MonoEpi

variable {α₁ : Type u₁} {β₁ : Type v₁} [DecidableEq α₁] {G₁ : Graph α₁ β₁} [Fintype V(G₁)]
  [Finite E(G₁)] {s₁ : V(G₁)}
variable {α₂ : Type u₂} {β₂ : Type v₂} [DecidableEq α₂] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
  [Finite E(G₂)] {s₂ : V(G₂)}

/-- Canonical sandpile dual homomorphism `f* : G(Γ₂) →+ G(Γ₁)` of `f : G(Γ₁) →+ G(Γ₂)`. -/
noncomputable def sandpileDualHom (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (f : SandpileGroup G₁ s₁ →+ SandpileGroup G₂ s₂) :
    SandpileGroup G₂ s₂ →+ SandpileGroup G₁ s₁ :=
  ((sandpileSelfDuality G₁ s₁ hG₁).symm.toAddMonoidHom.comp (dualMap f)).comp
    (sandpileSelfDuality G₂ s₂ hG₂).toAddMonoidHom

/-- Adjoint identity characterizing `sandpileDualHom`. -/
theorem sandpilePairingSelf_dualHom_left (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (f : SandpileGroup G₁ s₁ →+ SandpileGroup G₂ s₂)
    (x : SandpileGroup G₁ s₁) (y : SandpileGroup G₂ s₂) :
    sandpilePairingSelf G₁ s₁ hG₁ (sandpileDualHom hG₁ hG₂ f y) x =
      sandpilePairingSelf G₂ s₂ hG₂ y (f x) := by
  change sandpileSelfDuality G₁ s₁ hG₁
      ((sandpileSelfDuality G₁ s₁ hG₁).symm (dualMap f (sandpileSelfDuality G₂ s₂ hG₂ y))) x = _
  rw [(sandpileSelfDuality G₁ s₁ hG₁).apply_symm_apply]
  rfl

/-- Sandpile duality on homomorphisms is involutive: `(f*)* = f`. -/
theorem sandpileDualHom_involutive (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (f : SandpileGroup G₁ s₁ →+ SandpileGroup G₂ s₂) :
    sandpileDualHom hG₂ hG₁ (sandpileDualHom hG₁ hG₂ f) = f := by
  ext x
  rw [← sub_eq_zero, ← sandpilePairingSelf_eq_zero_left_iff G₂ s₂ hG₂]
  intro y
  rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero,
    sandpilePairingSelf_dualHom_left hG₂ hG₁,
    sandpilePairingSelf_symm G₁ s₁ hG₁,
    sandpilePairingSelf_dualHom_left hG₁ hG₂,
    sandpilePairingSelf_symm G₂ s₂ hG₂]

@[simp]
theorem sandpileDualHom_id (hG₁ : G₁.Connected) :
    sandpileDualHom hG₁ hG₁ (AddMonoidHom.id (SandpileGroup G₁ s₁)) =
      AddMonoidHom.id (SandpileGroup G₁ s₁) := by
  ext x
  change (sandpileSelfDuality G₁ s₁ hG₁).symm
      (dualMap (AddMonoidHom.id _) (sandpileSelfDuality G₁ s₁ hG₁ x)) = x
  rw [dualMap_id, AddMonoidHom.id_apply, (sandpileSelfDuality G₁ s₁ hG₁).symm_apply_apply]

theorem sandpileDualHom_comp {α₃ β₃ : Type*} [DecidableEq α₃] {G₃ : Graph α₃ β₃} [Fintype V(G₃)]
    [Finite E(G₃)] {s₃ : V(G₃)} (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (hG₃ : G₃.Connected)
    (f : SandpileGroup G₁ s₁ →+ SandpileGroup G₂ s₂)
    (g : SandpileGroup G₂ s₂ →+ SandpileGroup G₃ s₃) :
    sandpileDualHom hG₁ hG₃ (g.comp f) =
      (sandpileDualHom hG₁ hG₂ f).comp (sandpileDualHom hG₂ hG₃ g) := by
  ext z
  rw [← sub_eq_zero, ← sandpilePairingSelf_eq_zero_left_iff G₁ s₁ hG₁]
  intro x
  rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero, AddMonoidHom.comp_apply,
    sandpilePairingSelf_dualHom_left hG₁ hG₃,
    sandpilePairingSelf_dualHom_left hG₁ hG₂,
    sandpilePairingSelf_dualHom_left hG₂ hG₃]
  rfl

/-- `sandpileDualHom f` is surjective if and only if `f` is injective. -/
theorem sandpileDualHom_surjective_iff_injective (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (f : SandpileGroup G₁ s₁ →+ SandpileGroup G₂ s₂) :
    Function.Surjective (sandpileDualHom hG₁ hG₂ f) ↔ Function.Injective f := by
  have hcomp : Function.Surjective (sandpileDualHom hG₁ hG₂ f) ↔ Function.Surjective (dualMap f) :=
    ⟨fun h χ ↦ by
      obtain ⟨y, hy⟩ := h ((sandpileSelfDuality G₁ s₁ hG₁).symm χ)
      exact ⟨sandpileSelfDuality G₂ s₂ hG₂ y, (sandpileSelfDuality G₁ s₁ hG₁).symm.injective hy⟩,
     fun h x ↦ by
      obtain ⟨ψ, hψ⟩ := h (sandpileSelfDuality G₁ s₁ hG₁ x)
      refine ⟨(sandpileSelfDuality G₂ s₂ hG₂).symm ψ, ?_⟩
      change (sandpileSelfDuality G₁ s₁ hG₁).symm
        (dualMap f (sandpileSelfDuality G₂ s₂ hG₂ ((sandpileSelfDuality G₂ s₂ hG₂).symm ψ))) = x
      rw [(sandpileSelfDuality G₂ s₂ hG₂).apply_symm_apply, hψ,
        (sandpileSelfDuality G₁ s₁ hG₁).symm_apply_apply]⟩
  exact hcomp.trans (dualMap_surjective_iff_injective f)

/-- `sandpileDualHom f` is injective if and only if `f` is surjective. -/
theorem sandpileDualHom_injective_iff_surjective (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (f : SandpileGroup G₁ s₁ →+ SandpileGroup G₂ s₂) :
    Function.Injective (sandpileDualHom hG₁ hG₂ f) ↔ Function.Surjective f := by
  have hcomp : Function.Injective (sandpileDualHom hG₁ hG₂ f) ↔ Function.Injective (dualMap f) :=
    ⟨fun h ψ₁ ψ₂ heq ↦ by
      have h1 := h (a₁ := (sandpileSelfDuality G₂ s₂ hG₂).symm ψ₁)
        (a₂ := (sandpileSelfDuality G₂ s₂ hG₂).symm ψ₂) (by
          change (sandpileSelfDuality G₁ s₁ hG₁).symm
            (dualMap f (sandpileSelfDuality G₂ s₂ hG₂ ((sandpileSelfDuality G₂ s₂ hG₂).symm ψ₁))) =
            (sandpileSelfDuality G₁ s₁ hG₁).symm
            (dualMap f (sandpileSelfDuality G₂ s₂ hG₂ ((sandpileSelfDuality G₂ s₂ hG₂).symm ψ₂)))
          simp only [(sandpileSelfDuality G₂ s₂ hG₂).apply_symm_apply, heq])
      exact (sandpileSelfDuality G₂ s₂ hG₂).symm.injective h1,
     fun h y₁ y₂ heq ↦ (sandpileSelfDuality G₂ s₂ hG₂).injective
       (h ((sandpileSelfDuality G₁ s₁ hG₁).symm.injective heq))⟩
  exact hcomp.trans (dualMap_injective_iff_surjective f)

/-- Canonical bijection between monomorphisms `G(Γ₁) ↪ G(Γ₂)` and epimorphisms
`G(Γ₂) ↠ G(Γ₁)`. -/
noncomputable def sandpileMonoEquivEpi (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    {f : SandpileGroup G₁ s₁ →+ SandpileGroup G₂ s₂ // Function.Injective f} ≃
      {g : SandpileGroup G₂ s₂ →+ SandpileGroup G₁ s₁ // Function.Surjective g} where
  toFun f := ⟨sandpileDualHom hG₁ hG₂ f.val,
    (sandpileDualHom_surjective_iff_injective hG₁ hG₂ f.val).mpr f.property⟩
  invFun g := ⟨sandpileDualHom hG₂ hG₁ g.val,
    (sandpileDualHom_injective_iff_surjective hG₂ hG₁ g.val).mpr g.property⟩
  left_inv f := Subtype.ext (sandpileDualHom_involutive hG₁ hG₂ f.val)
  right_inv g := Subtype.ext (sandpileDualHom_involutive hG₂ hG₁ g.val)

end MonoEpi

/-! ### 4. Concrete Nontrivial Witnesses on `P₃` and `C₄` -/

section Witnesses

/-- The 3-vertex path graph `0 - 1 - 2` as a `Graph (Fin 3) (Fin 2)`. -/
def pathThreeGraph : Graph (Fin 3) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e.castSucc ∧ y = e.succ) ∨ (x = e.succ ∧ y = e.castSucc)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e.castSucc, e.succ, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

instance : Fintype V(pathThreeGraph) :=
  inferInstanceAs (Fintype (Set.univ : Set (Fin 3)))

instance : pathThreeGraph.Loopless where
  not_isLoopAt e x h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := h1.symm.trans h2; fin_cases e <;> simp at this)

/-- `pathThreeGraph` is connected. -/
theorem pathThreeGraph_connected : pathThreeGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ z : Fin 3, pathThreeGraph.Reachable 0 z := fun z ↦ by
    have h01 : pathThreeGraph.Reachable 0 1 :=
      Graph.IsLink.reachable (e := (0 : Fin 2)) (Or.inl ⟨rfl, rfl⟩)
    have h12 : pathThreeGraph.Reachable 1 2 :=
      Graph.IsLink.reachable (e := (1 : Fin 2)) (Or.inl ⟨rfl, rfl⟩)
    fin_cases z
    · exact Graph.Reachable.refl (Set.mem_univ _)
    · exact h01
    · exact h01.trans h12
  exact (h0 x).symm.trans (h0 y)

/-- Sink vertex `0` of `pathThreeGraph`. -/
def pathThreeSink : V(pathThreeGraph) := ⟨0, Set.mem_univ _⟩

/-- Non-sink vertex `1` of `pathThreeGraph` (a boundary vertex). -/
def pathThreeV1 : NonSink pathThreeGraph pathThreeSink := ⟨⟨1, Set.mem_univ _⟩, by decide⟩

/-- Non-sink vertex `2` of `pathThreeGraph` (an interior vertex). -/
def pathThreeV2 : NonSink pathThreeGraph pathThreeSink := ⟨⟨2, Set.mem_univ _⟩, by decide⟩

theorem pathThree_isBoundary_v1 : IsBoundary pathThreeGraph pathThreeSink pathThreeV1 :=
  ⟨0, Or.inr ⟨rfl, rfl⟩⟩

theorem pathThree_isInterior_v2 : IsInterior pathThreeGraph pathThreeSink pathThreeV2 := by
  rintro ⟨e, h⟩
  fin_cases e <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pathThreeV2, pathThreeSink] at h1 h2

private lemma pathThree_inc_iff (e : Fin 2) (x : Fin 3) :
    pathThreeGraph.Inc e x ↔ x = e.castSucc ∨ x = e.succ := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rcases h with rfl | rfl
    · exact ⟨e.succ, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e.castSucc, Or.inr ⟨rfl, rfl⟩⟩

private lemma pathThree_diag (v : NonSink pathThreeGraph pathThreeSink) :
    reducedLaplacianMatrix pathThreeGraph pathThreeSink v v =
      -(∑ e : Fin 2, if v.val.val = e.castSucc ∨ v.val.val = e.succ then (1 : ℤ) else 0) := by
  classical
  rw [reducedLaplacianMatrix_apply_self_of_loopless]
  change -(∑ᶠ e ∈ (Set.univ : Set (Fin 2)),
    @ite ℤ (pathThreeGraph.Inc e v.val.val) (Classical.propDecidable _) 1 0) = _
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ if_congr (pathThree_inc_iff e v.val.val) rfl rfl

private lemma pathThree_offdiag {v w : NonSink pathThreeGraph pathThreeSink} (hvw : v ≠ w) :
    reducedLaplacianMatrix pathThreeGraph pathThreeSink v w =
      ∑ e : Fin 2, if (v.val.val = e.castSucc ∧ w.val.val = e.succ) ∨
        (v.val.val = e.succ ∧ w.val.val = e.castSucc) then (1 : ℤ) else 0 := by
  classical
  rw [reducedLaplacianMatrix_apply_of_ne _ _ hvw]
  change (∑ᶠ e ∈ (Set.univ : Set (Fin 2)),
    @ite ℤ (pathThreeGraph.IsLink e v.val.val w.val.val) (Classical.propDecidable _) 1 0) = _
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun e _ ↦ if_congr Iff.rfl rfl rfl

private def pathThreeNonSinkEquiv : Fin 2 ≃ NonSink pathThreeGraph pathThreeSink where
  toFun | 0 => pathThreeV1 | 1 => pathThreeV2
  invFun v := if v.val.val = 1 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by
    rcases v with ⟨⟨x, _⟩, hx⟩
    have hne : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
    fin_cases x
    · exact (hne rfl).elim
    · rfl
    · rfl

/-- On `pathThreeGraph`, `spanningTreeCount = 1`, `Nat.card (SandpileGroup) = 1`, and
`Module.finrank ℝ (HarmonicR) = 1`. -/
theorem pathThree_witness :
    pathThreeGraph.spanningTreeCount = 1 ∧
      Nat.card (SandpileGroup pathThreeGraph pathThreeSink) = 1 ∧
      Module.finrank ℝ (HarmonicR pathThreeGraph pathThreeSink) = 1 := by
  have hM : (reducedLaplacianMatrix pathThreeGraph pathThreeSink).submatrix
      pathThreeNonSinkEquiv pathThreeNonSinkEquiv =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (-2 : ℤ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.submatrix_apply, Matrix.of_apply, pathThreeNonSinkEquiv, Equiv.coe_fn_mk]
    · rw [pathThree_diag]; decide
    · rw [pathThree_offdiag (by decide : pathThreeV1 ≠ pathThreeV2)]; decide
    · rw [pathThree_offdiag (by decide : pathThreeV2 ≠ pathThreeV1)]; decide
    · rw [pathThree_diag]; decide
  have hdet : (reducedLaplacianMatrix pathThreeGraph pathThreeSink).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self pathThreeNonSinkEquiv, hM, Matrix.det_fin_two]
    norm_num
  have hst : pathThreeGraph.spanningTreeCount = 1 := by
    rw [← reducedLaplacianMatrix_det_natAbs_eq_spanningTreeCount pathThreeGraph pathThreeSink, hdet]
    rfl
  have hbdry : Nat.card (Boundary pathThreeGraph pathThreeSink) = 1 := by
    have : Unique (Boundary pathThreeGraph pathThreeSink) :=
      { default := ⟨pathThreeV1, pathThree_isBoundary_v1⟩
        uniq := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
          rcases v with ⟨⟨x, _⟩, hx⟩
          have hne : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
          fin_cases x
          · exact (hne rfl).elim
          · rfl
          · exact (pathThree_isInterior_v2 hv).elim }
    exact Nat.card_unique
  refine ⟨hst, ?_, ?_⟩
  · rw [natCard_sandpileGroup_eq_spanningTreeCount _ _ pathThreeGraph_connected, hst]
  · rw [finrank_harmonicR_eq_natCard _ _ pathThreeGraph_connected, hbdry]

/-- The 4-cycle graph `C₄` on `Fin 4` with edges `{i, i + 1}`. -/
def cycleFourGraph : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

instance : Fintype V(cycleFourGraph) :=
  inferInstanceAs (Fintype (Set.univ : Set (Fin 4)))

instance : cycleFourGraph.Loopless where
  not_isLoopAt e x h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := h1.symm.trans h2; fin_cases e <;> simp at this)

/-- `cycleFourGraph` is connected. -/
theorem cycleFourGraph_connected : cycleFourGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ z : Fin 4, cycleFourGraph.Reachable 0 z := fun z ↦ by
    have h01 : cycleFourGraph.Reachable 0 1 :=
      Graph.IsLink.reachable (e := (0 : Fin 4)) (Or.inl ⟨rfl, rfl⟩)
    have h12 : cycleFourGraph.Reachable 1 2 :=
      Graph.IsLink.reachable (e := (1 : Fin 4)) (Or.inl ⟨rfl, rfl⟩)
    have h23 : cycleFourGraph.Reachable 2 3 :=
      Graph.IsLink.reachable (e := (2 : Fin 4)) (Or.inl ⟨rfl, rfl⟩)
    fin_cases z
    · exact Graph.Reachable.refl (Set.mem_univ _)
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
  exact (h0 x).symm.trans (h0 y)

/-- Sink vertex `0` of `cycleFourGraph`. -/
def cycleFourSink : V(cycleFourGraph) := ⟨0, Set.mem_univ _⟩

/-- Non-sink vertex `1` of `cycleFourGraph` (boundary). -/
def cycleFourV1 : NonSink cycleFourGraph cycleFourSink := ⟨⟨1, Set.mem_univ _⟩, by decide⟩

/-- Non-sink vertex `2` of `cycleFourGraph` (interior). -/
def cycleFourV2 : NonSink cycleFourGraph cycleFourSink := ⟨⟨2, Set.mem_univ _⟩, by decide⟩

/-- Non-sink vertex `3` of `cycleFourGraph` (boundary). -/
def cycleFourV3 : NonSink cycleFourGraph cycleFourSink := ⟨⟨3, Set.mem_univ _⟩, by decide⟩

theorem cycleFour_isBoundary_v1 : IsBoundary cycleFourGraph cycleFourSink cycleFourV1 :=
  ⟨0, Or.inr ⟨rfl, rfl⟩⟩

theorem cycleFour_isBoundary_v3 : IsBoundary cycleFourGraph cycleFourSink cycleFourV3 :=
  ⟨3, Or.inl ⟨rfl, rfl⟩⟩

theorem cycleFour_isInterior_v2 : IsInterior cycleFourGraph cycleFourSink cycleFourV2 := by
  rintro ⟨e, h⟩
  fin_cases e <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [cycleFourV2, cycleFourSink] at h1 h2

theorem cycleFour_not_isInterior_v1 : ¬ IsInterior cycleFourGraph cycleFourSink cycleFourV1 :=
  fun h ↦ h cycleFour_isBoundary_v1

private lemma cycleFour_inc_iff (e x : Fin 4) :
    cycleFourGraph.Inc e x ↔ x = e ∨ x = e + 1 := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
  · rcases h with rfl | rfl
    · exact ⟨x + 1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, Or.inr ⟨rfl, rfl⟩⟩

private lemma cycleFour_diag (v : NonSink cycleFourGraph cycleFourSink) :
    reducedLaplacianMatrix cycleFourGraph cycleFourSink v v =
      -(∑ e : Fin 4, if v.val.val = e ∨ v.val.val = e + 1 then (1 : ℤ) else 0) := by
  classical
  rw [reducedLaplacianMatrix_apply_self_of_loopless]
  change -(∑ᶠ e ∈ (Set.univ : Set (Fin 4)),
    @ite ℤ (cycleFourGraph.Inc e v.val.val) (Classical.propDecidable _) 1 0) = _
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ if_congr (cycleFour_inc_iff e v.val.val) rfl rfl

private lemma cycleFour_offdiag {v w : NonSink cycleFourGraph cycleFourSink} (hvw : v ≠ w) :
    reducedLaplacianMatrix cycleFourGraph cycleFourSink v w =
      ∑ e : Fin 4, if (v.val.val = e ∧ w.val.val = e + 1) ∨ (v.val.val = e + 1 ∧ w.val.val = e) then
        (1 : ℤ) else 0 := by
  classical
  rw [reducedLaplacianMatrix_apply_of_ne _ _ hvw]
  change (∑ᶠ e ∈ (Set.univ : Set (Fin 4)),
    @ite ℤ (cycleFourGraph.IsLink e v.val.val w.val.val) (Classical.propDecidable _) 1 0) = _
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun e _ ↦ if_congr Iff.rfl rfl rfl

private def cycleFourNonSinkEquiv : Fin 3 ≃ NonSink cycleFourGraph cycleFourSink where
  toFun | 0 => cycleFourV1 | 1 => cycleFourV2 | 2 => cycleFourV3
  invFun v := if v.val.val = 1 then 0 else if v.val.val = 2 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by
    rcases v with ⟨⟨x, _⟩, hx⟩
    have hne : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
    fin_cases x
    · exact (hne rfl).elim
    · rfl
    · rfl
    · rfl

private lemma cycleFour_reducedLaplacian_submatrix :
    (reducedLaplacianMatrix cycleFourGraph cycleFourSink).submatrix
      cycleFourNonSinkEquiv cycleFourNonSinkEquiv =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => (-2 : ℤ) | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 1
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, Matrix.of_apply, cycleFourNonSinkEquiv, Equiv.coe_fn_mk]
  · rw [cycleFour_diag]; decide
  · rw [cycleFour_offdiag (by decide : cycleFourV1 ≠ cycleFourV2)]; decide
  · rw [cycleFour_offdiag (by decide : cycleFourV1 ≠ cycleFourV3)]; decide
  · rw [cycleFour_offdiag (by decide : cycleFourV2 ≠ cycleFourV1)]; decide
  · rw [cycleFour_diag]; decide
  · rw [cycleFour_offdiag (by decide : cycleFourV2 ≠ cycleFourV3)]; decide
  · rw [cycleFour_offdiag (by decide : cycleFourV3 ≠ cycleFourV1)]; decide
  · rw [cycleFour_offdiag (by decide : cycleFourV3 ≠ cycleFourV2)]; decide
  · rw [cycleFour_diag]; decide

private lemma cycleFour_laplacian_eval {A : Type*} [AddCommGroup A]
    (f : NonSink cycleFourGraph cycleFourSink → A) :
    reducedLaplacianHom cycleFourGraph cycleFourSink A f cycleFourV1 =
      (-2 : ℤ) • f cycleFourV1 + f cycleFourV2 ∧
    reducedLaplacianHom cycleFourGraph cycleFourSink A f cycleFourV2 =
      f cycleFourV1 + (-2 : ℤ) • f cycleFourV2 + f cycleFourV3 ∧
    reducedLaplacianHom cycleFourGraph cycleFourSink A f cycleFourV3 =
      f cycleFourV2 + (-2 : ℤ) • f cycleFourV3 := by
  have hsum : ∀ v : NonSink cycleFourGraph cycleFourSink,
      reducedLaplacianHom cycleFourGraph cycleFourSink A f v =
        ∑ i : Fin 3, reducedLaplacianMatrix cycleFourGraph cycleFourSink v
          (cycleFourNonSinkEquiv i) • f (cycleFourNonSinkEquiv i) := fun v ↦ by
    rw [reducedLaplacianHom_apply]
    exact (Equiv.sum_comp cycleFourNonSinkEquiv _).symm
  have hE : ∀ i j : Fin 3,
      reducedLaplacianMatrix cycleFourGraph cycleFourSink (cycleFourNonSinkEquiv i)
        (cycleFourNonSinkEquiv j) =
        match i, j with
        | 0, 0 => (-2 : ℤ) | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 1
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -2 := fun i j ↦
    congrFun (congrFun cycleFour_reducedLaplacian_submatrix i) j
  refine ⟨?_, ?_, ?_⟩
  · change reducedLaplacianHom _ _ A f (cycleFourNonSinkEquiv 0) = _
    rw [hsum, Fin.sum_univ_three, hE 0 0, hE 0 1, hE 0 2]
    simp [cycleFourNonSinkEquiv]
  · change reducedLaplacianHom _ _ A f (cycleFourNonSinkEquiv 1) = _
    rw [hsum, Fin.sum_univ_three, hE 1 0, hE 1 1, hE 1 2]
    simp [cycleFourNonSinkEquiv]
  · change reducedLaplacianHom _ _ A f (cycleFourNonSinkEquiv 2) = _
    rw [hsum, Fin.sum_univ_three, hE 2 0, hE 2 1, hE 2 2]
    simp [cycleFourNonSinkEquiv]

/-- Quantitative witnesses on `cycleFourGraph`: spanning-tree count `4`, sandpile and Pontryagin
dual orders `4`, nontriviality of `SandpileGroup` and `ExtendedSandpileGroup`, and real harmonic
dimension `2`. -/
theorem cycleFour_card_and_nontrivial :
    cycleFourGraph.spanningTreeCount = 4 ∧
      Nat.card (SandpileGroup cycleFourGraph cycleFourSink) = 4 ∧
      Nat.card (PontryaginDual (SandpileGroup cycleFourGraph cycleFourSink)) = 4 ∧
      Nontrivial (SandpileGroup cycleFourGraph cycleFourSink) ∧
      Nontrivial (ExtendedSandpileGroup cycleFourGraph cycleFourSink) ∧
      Module.finrank ℝ (HarmonicR cycleFourGraph cycleFourSink) = 2 := by
  have hdet : (reducedLaplacianMatrix cycleFourGraph cycleFourSink).det = -4 := by
    rw [← Matrix.det_submatrix_equiv_self cycleFourNonSinkEquiv,
      cycleFour_reducedLaplacian_submatrix, Matrix.det_fin_three]
    norm_num
  have hst : cycleFourGraph.spanningTreeCount = 4 := by
    rw [← reducedLaplacianMatrix_det_natAbs_eq_spanningTreeCount cycleFourGraph cycleFourSink, hdet]
    rfl
  have hcardG : Nat.card (SandpileGroup cycleFourGraph cycleFourSink) = 4 := by
    rw [natCard_sandpileGroup_eq_spanningTreeCount _ _ cycleFourGraph_connected, hst]
  have : Finite (SandpileGroup cycleFourGraph cycleFourSink) :=
    finite_sandpileGroup _ _ cycleFourGraph_connected
  have hcardD : Nat.card (PontryaginDual (SandpileGroup cycleFourGraph cycleFourSink)) = 4 := by
    rw [natCard_pontryaginDual_eq, hcardG]
  have hntG : Nontrivial (SandpileGroup cycleFourGraph cycleFourSink) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardG]; norm_num)
  have hntExt : Nontrivial (ExtendedSandpileGroup cycleFourGraph cycleFourSink) :=
    (sandpileToExtended_injective cycleFourGraph cycleFourSink).nontrivial
  have hbdry : Nat.card (Boundary cycleFourGraph cycleFourSink) = 2 := by
    let eB : Fin 2 ≃ Boundary cycleFourGraph cycleFourSink :=
      { toFun := fun | 0 => ⟨cycleFourV1, cycleFour_isBoundary_v1⟩
                     | 1 => ⟨cycleFourV3, cycleFour_isBoundary_v3⟩
        invFun := fun v ↦ if v.val.val.val = 1 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨⟨⟨x, _⟩, hx⟩, hbd⟩ ↦ Subtype.ext <| by
          have hne : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
          fin_cases x
          · exact (hne rfl).elim
          · rfl
          · exact (cycleFour_isInterior_v2 hbd).elim
          · rfl }
    rw [Nat.card_congr eB.symm, Nat.card_fin]
  have hdim : Module.finrank ℝ (HarmonicR cycleFourGraph cycleFourSink) = 2 := by
    rw [finrank_harmonicR_eq_natCard _ _ cycleFourGraph_connected, hbdry]
  exact ⟨hst, hcardG, hcardD, hntG, hntExt, hdim⟩

/-- Positive and negative witnesses on `cycleFourGraph` for `Harmonic`, `StrictlyHarmonic`, and
nontriviality of `sandpileSelfDuality`. -/
theorem cycleFour_harmonic_and_duality_witnesses :
    (∃ f : NonSink cycleFourGraph cycleFourSink → ℤ,
      f ∈ Harmonic cycleFourGraph cycleFourSink ℤ ∧
      f ∉ StrictlyHarmonic cycleFourGraph cycleFourSink ℤ) ∧
    (∃ g : NonSink cycleFourGraph cycleFourSink → ℤ,
      g ∉ Harmonic cycleFourGraph cycleFourSink ℤ) ∧
    (∃ ψ : StrictlyHarmonic cycleFourGraph cycleFourSink (AddCircle (1 : ℝ)),
      ψ ≠ 0 ∧
      sandpilePairing cycleFourGraph cycleFourSink
        (Submodule.Quotient.mk (Pi.single cycleFourV2 (1 : ℤ))) ψ ≠ 0) ∧
    (∃ η : NonSink cycleFourGraph cycleFourSink → AddCircle (1 : ℝ),
      η ∉ StrictlyHarmonic cycleFourGraph cycleFourSink (AddCircle (1 : ℝ))) := by
  have hHalf_ne : (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    have hn2 : (2 * n : ℤ) = 1 := by
      have : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by
        push_cast
        linarith [show (n : ℝ) = 1 / 2 by simpa using hn]
      exact_mod_cast this
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, (mem_harmonic_iff _ _).mpr fun v ↦ ?_, fun hstrict ↦ ?_⟩
    · have hv : v.val = cycleFourV2 := by
        rcases v with ⟨⟨⟨x, _⟩, hx⟩, hint⟩
        have hne : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
        fin_cases x
        · exact (hne rfl).elim
        · exact (hint cycleFour_isBoundary_v1).elim
        · rfl
        · exact (hint cycleFour_isBoundary_v3).elim
      rw [hv, (cycleFour_laplacian_eval (fun _ ↦ (1 : ℤ))).2.1]
      norm_num
    · have h1 := (mem_strictlyHarmonic_iff _ _).mp hstrict cycleFourV1
      rw [(cycleFour_laplacian_eval (fun _ ↦ (1 : ℤ))).1] at h1
      norm_num at h1
  · refine ⟨Pi.single cycleFourV2 (1 : ℤ), fun hH ↦ ?_⟩
    have h2 := (mem_harmonic_iff _ _).mp hH ⟨cycleFourV2, cycleFour_isInterior_v2⟩
    rw [(cycleFour_laplacian_eval (Pi.single cycleFourV2 (1 : ℤ))).2.1] at h2
    have h12 : cycleFourV1 ≠ cycleFourV2 := by decide
    have h32 : cycleFourV3 ≠ cycleFourV2 := by decide
    simp [Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h32, Pi.single_eq_same] at h2
  · let ψf : NonSink cycleFourGraph cycleFourSink → AddCircle (1 : ℝ) := fun v ↦
      if v = cycleFourV1 then ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
      else if v = cycleFourV2 then ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
      else ((3 / 4 : ℝ) : AddCircle (1 : ℝ))
    have hψ1 : ψf cycleFourV1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := rfl
    have hψ2 : ψf cycleFourV2 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      have h21 : cycleFourV2 ≠ cycleFourV1 := by decide
      simp [ψf, h21]
    have hψ3 : ψf cycleFourV3 = ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      have h31 : cycleFourV3 ≠ cycleFourV1 := by decide
      have h32 : cycleFourV3 ≠ cycleFourV2 := by decide
      simp [ψf, h31, h32]
    have hψS : ψf ∈ StrictlyHarmonic cycleFourGraph cycleFourSink (AddCircle (1 : ℝ)) :=
      (mem_strictlyHarmonic_iff _ _).mpr fun v ↦ by
        obtain ⟨h1, h2, h3⟩ := cycleFour_laplacian_eval ψf
        rcases v with ⟨⟨x, _⟩, hx⟩
        have hne : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
        fin_cases x
        · exact (hne rfl).elim
        · change reducedLaplacianHom cycleFourGraph cycleFourSink (AddCircle (1 : ℝ)) ψf
              cycleFourV1 = 0
          rw [h1, hψ1, hψ2, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
          exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨0, by norm_num⟩
        · change reducedLaplacianHom cycleFourGraph cycleFourSink (AddCircle (1 : ℝ)) ψf
              cycleFourV2 = 0
          rw [h2, hψ1, hψ2, hψ3, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, ← AddCircle.coe_add]
          exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨0, by norm_num⟩
        · change reducedLaplacianHom cycleFourGraph cycleFourSink (AddCircle (1 : ℝ)) ψf
              cycleFourV3 = 0
          rw [h3, hψ2, hψ3, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
          exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨-1, by norm_num⟩
    refine ⟨⟨ψf, hψS⟩, fun h0 ↦ hHalf_ne ?_, ?_⟩
    · have hval : ψf cycleFourV2 = 0 := congrFun (congrArg Subtype.val h0) cycleFourV2
      rwa [hψ2] at hval
    · rw [sandpilePairing_mk]
      simpa [Pi.single_apply, hψ2] using hHalf_ne
  · let η : NonSink cycleFourGraph cycleFourSink → AddCircle (1 : ℝ) := fun v ↦
      if v = cycleFourV2 then ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) else 0
    refine ⟨η, fun hS ↦ ?_⟩
    have h2 := (mem_strictlyHarmonic_iff _ _).mp hS cycleFourV2
    rw [(cycleFour_laplacian_eval η).2.1] at h2
    have h12 : cycleFourV1 ≠ cycleFourV2 := by decide
    have h32 : cycleFourV3 ≠ cycleFourV2 := by decide
    have hη1 : η cycleFourV1 = 0 := by simp [η, h12]
    have hη2 : η cycleFourV2 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by simp [η]
    have hη3 : η cycleFourV3 = 0 := by simp [η, h32]
    rw [hη1, hη2, hη3, zero_add, add_zero, ← AddCircle.coe_zsmul] at h2
    have hval : ((-2 : ℤ) • (1 / 4 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
    rw [hval, AddCircle.coe_neg, neg_eq_zero] at h2
    exact hHalf_ne h2

private lemma half_addCircle_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  have hn2 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith [show (n : ℝ) = 1 / 2 by simpa using hn]
    exact_mod_cast this
  omega

private noncomputable def intTwoTorsionChar : PontryaginDual ℤ where
  toFun k := k • ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  map_zero' := zero_zsmul _
  map_add' a b := add_zsmul _ a b

private lemma intTwoTorsionChar_ne_zero : intTwoTorsionChar ≠ 0 := fun h0 ↦
  half_addCircle_ne_zero <| by
    have h1 := DFunLike.congr_fun h0 (1 : ℤ)
    simpa [intTwoTorsionChar] using h1

private lemma two_nsmul_intTwoTorsionChar : (2 : ℕ) • intTwoTorsionChar = 0 := by
  ext
  rw [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply]
  change (2 : ℕ) • ((1 : ℤ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = 0
  rw [one_zsmul, ← AddCircle.coe_nsmul]
  have h2 : ((2 : ℕ) • (1 / 2 : ℝ)) = (1 : ℝ) := by norm_num
  rw [h2, AddCircle.coe_period]

/-- Positive and negative witnesses for `divisible_iff_pontryaginDual_torsionFree`:
`AddCircle (1 : ℚ)` is divisible with torsion-free Pontryagin dual, whereas `ℤ` is not divisible
and `PontryaginDual ℤ` has nontrivial `2`-torsion. -/
theorem pontryaginDual_divisible_torsionFree_witnesses :
    (∀ n : ℕ, 0 < n → ∀ x : AddCircle (1 : ℚ), ∃ y : AddCircle (1 : ℚ), n • y = x) ∧
    (∀ n : ℕ, 0 < n → ∀ χ : PontryaginDual (AddCircle (1 : ℚ)), n • χ = 0 → χ = 0) ∧
    ¬ (∀ n : ℕ, 0 < n → ∀ a : ℤ, ∃ b : ℤ, n • b = a) ∧
    (∃ χ : PontryaginDual ℤ, χ ≠ 0 ∧ (2 : ℕ) • χ = 0) := by
  have hdivQ : ∀ n : ℕ, 0 < n → ∀ x : AddCircle (1 : ℚ), ∃ y : AddCircle (1 : ℚ), n • y = x := by
    intro n hn x
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      refine ⟨((q / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)), ?_⟩
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      congr 1
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      exact mul_div_cancel₀ q hn'
  refine ⟨hdivQ, (divisible_iff_pontryaginDual_torsionFree (AddCircle (1 : ℚ))).mp hdivQ,
    fun hZ ↦ ?_, ⟨intTwoTorsionChar, intTwoTorsionChar_ne_zero, two_nsmul_intTwoTorsionChar⟩⟩
  obtain ⟨b, hb⟩ := hZ 2 (by omega) 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hb
  omega

/-- Positive and negative witnesses for `DirectLimitDualInvLimit` on the constant `Fin 2`
system of integers. -/
theorem directLimitDualInvLimit_witnesses :
    (∃ χ : ∀ _ : Fin 2, PontryaginDual ℤ,
      χ ≠ 0 ∧ χ ∈ DirectLimitDualInvLimit (fun _ : Fin 2 ↦ ℤ) (fun _ _ _ ↦ AddMonoidHom.id ℤ)) ∧
    (∃ χ : ∀ _ : Fin 2, PontryaginDual ℤ,
      χ ∉ DirectLimitDualInvLimit (fun _ : Fin 2 ↦ ℤ) (fun _ _ _ ↦ AddMonoidHom.id ℤ)) := by
  refine ⟨⟨fun _ ↦ intTwoTorsionChar, fun h0 ↦ intTwoTorsionChar_ne_zero (congrFun h0 0),
    (mem_directLimitDualInvLimit_iff).mpr fun _ _ _ ↦ by rw [dualMap_id, AddMonoidHom.id_apply]⟩,
    ⟨fun i ↦ if i = 0 then intTwoTorsionChar else 0, fun hmem ↦ ?_⟩⟩
  have h01 := (mem_directLimitDualInvLimit_iff).mp hmem (0 : Fin 2) (1 : Fin 2) (by decide)
  rw [dualMap_id, AddMonoidHom.id_apply] at h01
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [hne, ↓reduceIte] at h01
  exact intTwoTorsionChar_ne_zero h01.symm

end Witnesses

end Sandpile
