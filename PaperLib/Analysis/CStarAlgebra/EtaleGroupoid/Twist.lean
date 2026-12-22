/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Twists over Étale Groupoids, Associated Line Bundles, and $C_0$-Sections

This module formalizes locally trivial central $\mathbb{T}$-extensions (twists)
$\mathbb{T} \times G^{(0)} \xrightarrow{\iota} \Sigma \xrightarrow{q} G$ over topological and
étale groupoids, the associated Hermitian complex line bundle $L \to G$, and the Banach space
$C_0(\Sigma; G)$ of continuous sections vanishing at infinity:

1. **Twists (`Twist G`)**: locally trivial central `Circle`-extensions over `Quiver.Total G`,
   together with the canonical trivial twist `Twist.trivial G`.
2. **Associated Hermitian line bundle (`LineFiber E γ`)**: fiberwise quotient
   $(\mathbb{C} \times \Sigma_\gamma) / \mathbb{T}$ equipped with canonical `NormedAddCommGroup`,
   `InnerProductSpace ℂ`, `CompleteSpace`, fiberwise multiplication `fiberMul`, fiberwise
   involution `fiberStar`, and unit-fiber identification `unitFiberEquiv`.
3. **Continuous and $C_0$ sections (`IsContinuousSection`, `VanishingAtInfinitySection E`)**:
   local-trivialization continuity and the supremum-normed Banach space $C_0(\Sigma; G)$.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.Twist`, `CStarAlgebra.EtaleGroupoid.Twist.trivial`,
  `CStarAlgebra.EtaleGroupoid.Twist.Fiber`.
* `CStarAlgebra.EtaleGroupoid.LineFiber`, `CStarAlgebra.EtaleGroupoid.LineFiber.mk`,
  `CStarAlgebra.EtaleGroupoid.LineFiber.norm_mk`,
  `CStarAlgebra.EtaleGroupoid.LineFiber.inner_mk`,
  `CStarAlgebra.EtaleGroupoid.LineFiber.fiberMul`,
  `CStarAlgebra.EtaleGroupoid.LineFiber.fiberStar`,
  `CStarAlgebra.EtaleGroupoid.LineFiber.unitFiberEquiv`.
* `CStarAlgebra.EtaleGroupoid.IsContinuousSection`,
  `CStarAlgebra.EtaleGroupoid.VanishingAtInfinitySection`.

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Filter Set Topology
open scoped ComplexConjugate

namespace CStarAlgebra.EtaleGroupoid

section TwistDef

/-- A locally trivial central `Circle`-extension (twist) `𝕋 × G^{(0)} → Σ → G` over a
topological groupoid `G`. -/
structure Twist.{u, v, w} (G : Type u) [Category.{v} G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] where
  /-- Total arrow space of the twist `Σ`. -/
  carrier : Type w
  /-- Topology on `Σ`. -/
  instTop : TopologicalSpace carrier
  /-- Hausdorffness of `Σ`. -/
  instT2 : T2Space carrier
  /-- Local compactness of `Σ`. -/
  instLC : LocallyCompactSpace carrier
  /-- Bundle projection `q : Σ → Quiver.Total G`. -/
  proj : carrier → Quiver.Total G
  /-- Central embedding `ι : Circle × G → Σ` over the unit space. -/
  unitEmbed : Circle → G → carrier
  /-- Central `Circle`-action on `Σ`. -/
  smulCircle : Circle → carrier → carrier
  /-- Groupoid inversion on `Σ`. -/
  inv : carrier → carrier
  /-- Groupoid multiplication on composable pairs in `Σ`. -/
  mul : ∀ (σ₁ σ₂ : carrier), (proj σ₁).left = (proj σ₂).right → carrier
  /-- `q (ι(z, x)) = gunit x`. -/
  proj_unitEmbed : ∀ (z : Circle) (x : G), proj (unitEmbed z x) = gunit x
  /-- `ι` is injective on `Circle × G`. -/
  unitEmbed_injective : Function.Injective (fun p : Circle × G ↦ unitEmbed p.1 p.2)
  /-- Every arrow in `q⁻¹(gunit x)` lies in the image of `ι(·, x)`. -/
  exists_unitEmbed_of_proj_eq_gunit :
    ∀ {σ : carrier} {x : G}, proj σ = gunit x → ∃ z : Circle, unitEmbed z x = σ
  /-- `ι(z, x) * ι(w, x) = ι(zw, x)`. -/
  unitEmbed_mul : ∀ (z w : Circle) (x : G),
    mul (unitEmbed z x) (unitEmbed w x) (by simp [proj_unitEmbed]) = unitEmbed (z * w) x
  /-- The `Circle`-action preserves fibers of `q`. -/
  proj_smulCircle : ∀ (z : Circle) (σ : carrier), proj (smulCircle z σ) = proj σ
  /-- `1 • σ = σ`. -/
  one_smulCircle : ∀ (σ : carrier), smulCircle 1 σ = σ
  /-- `(zw) • σ = z • (w • σ)`. -/
  mul_smulCircle : ∀ (z w : Circle) (σ : carrier),
    smulCircle (z * w) σ = smulCircle z (smulCircle w σ)
  /-- `Circle` acts freely and transitively on each `q`-fiber. -/
  existsUnique_smulCircle_of_proj_eq :
    ∀ {σ₁ σ₂ : carrier}, proj σ₁ = proj σ₂ → ∃! z : Circle, smulCircle z σ₂ = σ₁
  /-- Left centrality `z • σ = ι(z, r(σ)) * σ`. -/
  smulCircle_eq_mul_left : ∀ (z : Circle) (σ : carrier),
    smulCircle z σ = mul (unitEmbed z (proj σ).right) σ (by simp [proj_unitEmbed])
  /-- Right centrality `z • σ = σ * ι(z, s(σ))`. -/
  smulCircle_eq_mul_right : ∀ (z : Circle) (σ : carrier),
    smulCircle z σ = mul σ (unitEmbed z (proj σ).left) (by simp [proj_unitEmbed])
  /-- `q` preserves multiplication. -/
  proj_mul : ∀ (σ₁ σ₂ : carrier) (h : (proj σ₁).left = (proj σ₂).right),
    proj (mul σ₁ σ₂ h) = gmul (proj σ₁) (proj σ₂) h
  /-- Associativity of multiplication in `Σ`. -/
  mul_assoc : ∀ (σ₁ σ₂ σ₃ : carrier) (h₁ : (proj σ₁).left = (proj σ₂).right)
      (h₂ : (proj σ₂).left = (proj σ₃).right),
    mul (mul σ₁ σ₂ h₁) σ₃ (by simp [proj_mul, h₂]) =
      mul σ₁ (mul σ₂ σ₃ h₂) (by simp [proj_mul, h₁])
  /-- Right unit law in `Σ`. -/
  mul_unitEmbed_one : ∀ (σ : carrier),
    mul σ (unitEmbed 1 (proj σ).left) (by simp [proj_unitEmbed]) = σ
  /-- Left unit law in `Σ`. -/
  unitEmbed_one_mul : ∀ (σ : carrier),
    mul (unitEmbed 1 (proj σ).right) σ (by simp [proj_unitEmbed]) = σ
  /-- `q` preserves inversion. -/
  proj_inv : ∀ (σ : carrier), proj (inv σ) = ginv (proj σ)
  /-- Right inverse law in `Σ`. -/
  mul_inv_cancel : ∀ (σ : carrier),
    mul σ (inv σ) (by simp [proj_inv]) = unitEmbed 1 (proj σ).right
  /-- Left inverse law in `Σ`. -/
  inv_mul_cancel : ∀ (σ : carrier),
    mul (inv σ) σ (by simp [proj_inv]) = unitEmbed 1 (proj σ).left
  /-- `Circle`-equivariance in the left multiplication factor. -/
  smulCircle_mul_left : ∀ (z : Circle) (σ₁ σ₂ : carrier) (h : (proj σ₁).left = (proj σ₂).right),
    mul (smulCircle z σ₁) σ₂ (by simp [proj_smulCircle, h]) = smulCircle z (mul σ₁ σ₂ h)
  /-- `Circle`-equivariance in the right multiplication factor. -/
  smulCircle_mul_right : ∀ (z : Circle) (σ₁ σ₂ : carrier) (h : (proj σ₁).left = (proj σ₂).right),
    mul σ₁ (smulCircle z σ₂) (by simp [proj_smulCircle, h]) = smulCircle z (mul σ₁ σ₂ h)
  /-- Inversion inverts the `Circle`-action. -/
  inv_smulCircle : ∀ (z : Circle) (σ : carrier), inv (smulCircle z σ) = smulCircle z⁻¹ (inv σ)
  /-- Continuity of `q`. -/
  continuous_proj : Continuous proj
  /-- Continuity of `ι`. -/
  continuous_unitEmbed : Continuous (fun p : Circle × G ↦ unitEmbed p.1 p.2)
  /-- Continuity of the `Circle`-action. -/
  continuous_smulCircle : Continuous (fun p : Circle × carrier ↦ smulCircle p.1 p.2)
  /-- Continuity of inversion in `Σ`. -/
  continuous_inv : Continuous inv
  /-- Continuity of multiplication in `Σ`. -/
  continuous_mul : Continuous
    (fun p : {p : carrier × carrier // (proj p.1).left = (proj p.2).right} ↦
      mul p.val.1 p.val.2 p.property)
  /-- `q` is an open map. -/
  isOpenMap_proj : IsOpenMap proj
  /-- `q` is surjective. -/
  surjective_proj : Function.Surjective proj
  /-- Local triviality over open bisections. -/
  locallyTrivial : ∀ γ : Quiver.Total G,
    ∃ (B : Set (Quiver.Total G)) (S : B → carrier),
      IsOpenBisection B ∧ γ ∈ B ∧ Continuous S ∧ ∀ δ : B, proj (S δ) = δ.val

attribute [instance] Twist.instTop Twist.instT2 Twist.instLC

namespace Twist

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- The fiber of a twist `E` over a total arrow `γ : Quiver.Total G`. -/
abbrev Fiber (E : Twist G) (γ : Quiver.Total G) : Type _ :=
  {σ : E.carrier // E.proj σ = γ}

/-- Every fiber `E.Fiber γ` is nonempty by surjectivity of `E.proj`. -/
instance instNonemptyFiber (E : Twist G) (γ : Quiver.Total G) : Nonempty (E.Fiber γ) :=
  let ⟨σ, hσ⟩ := E.surjective_proj γ
  ⟨⟨σ, hσ⟩⟩

/-- Injective scalar action law for `E.smulCircle`. -/
theorem smulCircle_left_injective (E : Twist G) (σ : E.carrier) :
    Function.Injective (fun z : Circle ↦ E.smulCircle z σ) := by
  intro z₁ z₂ h
  obtain ⟨_, _, huniq⟩ := E.existsUnique_smulCircle_of_proj_eq (E.proj_smulCircle z₂ σ)
  exact (huniq z₁ h).trans (huniq z₂ rfl).symm

/-- Cancellation law `w⁻¹ • (w • σ) = σ`. -/
@[simp] theorem inv_smulCircle_smulCircle (E : Twist G) (w : Circle) (σ : E.carrier) :
    E.smulCircle w⁻¹ (E.smulCircle w σ) = σ := by
  rw [← E.mul_smulCircle, _root_.inv_mul_cancel, E.one_smulCircle]

/-- Cancellation law `w • (w⁻¹ • σ) = σ`. -/
@[simp] theorem smulCircle_inv_smulCircle (E : Twist G) (w : Circle) (σ : E.carrier) :
    E.smulCircle w (E.smulCircle w⁻¹ σ) = σ := by
  rw [← E.mul_smulCircle, _root_.mul_inv_cancel, E.one_smulCircle]

variable (G) in
/-- The trivial twist `𝕋 × G → G` over any locally compact Hausdorff étale groupoid `G`. -/
noncomputable def trivial [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] : Twist G where
  carrier := Circle × Quiver.Total G
  instTop := inferInstance
  instT2 := inferInstance
  instLC := inferInstance
  proj p := p.2
  unitEmbed z x := (z, gunit x)
  smulCircle w p := (w * p.1, p.2)
  inv p := (p.1⁻¹, ginv p.2)
  mul p₁ p₂ h := (p₁.1 * p₂.1, gmul p₁.2 p₂.2 h)
  proj_unitEmbed _ _ := rfl
  unitEmbed_injective p₁ p₂ h :=
    Prod.ext (congrArg (Prod.fst : Circle × Quiver.Total G → Circle) h)
      (gunit_injective (congrArg (Prod.snd : Circle × Quiver.Total G → Quiver.Total G) h))
  exists_unitEmbed_of_proj_eq_gunit {p x} h := ⟨p.1, Prod.ext rfl h.symm⟩
  unitEmbed_mul z w x := Prod.ext rfl (gmul_gunit (gunit x) rfl)
  proj_smulCircle _ _ := rfl
  one_smulCircle p := Prod.ext (one_mul p.1) rfl
  mul_smulCircle z w p := Prod.ext (_root_.mul_assoc z w p.1) rfl
  existsUnique_smulCircle_of_proj_eq {p₁ p₂} h :=
    ⟨p₁.1 * p₂.1⁻¹, Prod.ext (_root_.inv_mul_cancel_right p₁.1 p₂.1) h.symm, fun z hz ↦ by
      have h1 : z * p₂.1 = p₁.1 := congrArg (Prod.fst : Circle × Quiver.Total G → Circle) hz
      exact (_root_.mul_inv_eq_iff_eq_mul.mpr h1.symm).symm⟩
  smulCircle_eq_mul_left z p := Prod.ext rfl (gunit_gmul p.2 rfl).symm
  smulCircle_eq_mul_right z p := Prod.ext (mul_comm z p.1) (gmul_gunit p.2 rfl).symm
  proj_mul _ _ _ := rfl
  mul_assoc p₁ p₂ p₃ h₁ h₂ :=
    Prod.ext (_root_.mul_assoc p₁.1 p₂.1 p₃.1) (gmul_assoc p₁.2 p₂.2 p₃.2 h₁ h₂)
  mul_unitEmbed_one p := Prod.ext (mul_one p.1) (gmul_gunit p.2 rfl)
  unitEmbed_one_mul p := Prod.ext (one_mul p.1) (gunit_gmul p.2 rfl)
  proj_inv _ := rfl
  mul_inv_cancel p := Prod.ext (_root_.mul_inv_cancel p.1) (gmul_ginv_cancel p.2)
  inv_mul_cancel p := Prod.ext (_root_.inv_mul_cancel p.1) (ginv_gmul_cancel p.2)
  smulCircle_mul_left z p₁ p₂ _ := Prod.ext (_root_.mul_assoc z p₁.1 p₂.1) rfl
  smulCircle_mul_right z p₁ p₂ _ := Prod.ext (mul_left_comm p₁.1 z p₂.1) rfl
  inv_smulCircle z p := Prod.ext (mul_inv z p.1) rfl
  continuous_proj := continuous_snd
  continuous_unitEmbed := Continuous.prodMk continuous_fst (continuous_gunit.comp continuous_snd)
  continuous_smulCircle := Continuous.prodMk
    (continuous_fst.mul (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)
  continuous_inv := Continuous.prodMk
    (Continuous.inv continuous_fst)
    (continuous_ginv.comp continuous_snd)
  continuous_mul :=
    Continuous.prodMk
      ((continuous_fst.comp (continuous_fst.comp continuous_subtypeVal)).mul
        (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)))
      (IsEtaleGroupoid.continuous_gmul.comp
        ((Continuous.prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_subtypeVal))
          (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk
          fun p ↦ p.property))
  isOpenMap_proj := isOpenMap_snd
  surjective_proj γ := ⟨(1, γ), rfl⟩
  locallyTrivial γ := by
    obtain ⟨B, hB, hγB, _⟩ := exists_isOpenBisection_mem_subset isOpen_univ (Set.mem_univ γ)
    exact ⟨B, fun δ ↦ (1, δ.val), hB, hγB, Continuous.prodMk continuous_const continuous_subtypeVal,
      fun _ ↦ rfl⟩

end Twist

end TwistDef

/-! ### Section 2: Associated Hermitian Complex Line Bundle -/

section LineBundle

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

private lemma circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private lemma circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

/-- Equivalence relation on `ℂ × E.Fiber γ` defining the associated line bundle fiber
`(ℂ × Σ_γ) / 𝕋`. -/
def lineFiberRel (E : Twist G) (γ : Quiver.Total G) (a b : ℂ × E.Fiber γ) : Prop :=
  ∃ z : Circle, a.1 = star (z : ℂ) * b.1 ∧ E.smulCircle z b.2.val = a.2.val

/-- The relation `lineFiberRel E γ` is an equivalence relation. -/
theorem lineFiberSetoid_equivalence (E : Twist G) (γ : Quiver.Total G) :
    Equivalence (lineFiberRel E γ) where
  refl a := ⟨1, by simp, E.one_smulCircle a.2.val⟩
  symm {a b} := by
    rintro ⟨z, hz1, hz2⟩
    refine ⟨z⁻¹, ?_, ?_⟩
    · rw [hz1, ← mul_assoc, Circle.coe_inv_eq_conj, ← RCLike.star_def, star_star,
        circle_mul_star_self, one_mul]
    · rw [← hz2, E.inv_smulCircle_smulCircle]
  trans {a b c} := by
    rintro ⟨z, hz1, hz2⟩ ⟨w, hw1, hw2⟩
    refine ⟨z * w, ?_, ?_⟩
    · rw [hz1, hw1, ← mul_assoc, Circle.coe_mul, star_mul, mul_comm (star (w : ℂ))]
    · rw [E.mul_smulCircle, hw2, hz2]

/-- Setoid on `ℂ × E.Fiber γ` whose quotient is the complex line bundle fiber `LineFiber E γ`. -/
def lineFiberSetoid (E : Twist G) (γ : Quiver.Total G) : Setoid (ℂ × E.Fiber γ) where
  r := lineFiberRel E γ
  iseqv := lineFiberSetoid_equivalence E γ

/-- The one-dimensional complex Hermitian fiber `L_γ = (ℂ × Σ_γ) / 𝕋` of the line bundle
associated to a twist `E`. -/
def LineFiber (E : Twist G) (γ : Quiver.Total G) : Type _ :=
  Quotient (lineFiberSetoid E γ)

namespace LineFiber

variable {E : Twist G} {γ : Quiver.Total G}

/-- Construct an element `[z, σ]` of `LineFiber E γ`. -/
def mk (z : ℂ) (σ : E.Fiber γ) : LineFiber E γ :=
  Quotient.mk (lineFiberSetoid E γ) (z, σ)

/-- Induction principle for `LineFiber E γ`. -/
@[elab_as_elim]
theorem ind {motive : LineFiber E γ → Prop}
    (h : ∀ (z : ℂ) (σ : E.Fiber γ), motive (mk z σ)) (v : LineFiber E γ) : motive v :=
  Quotient.ind (fun p ↦ h p.1 p.2) v

/-- Equivariance `[z̄ w, z • σ] = [w, σ]` in `LineFiber E γ`. -/
theorem mk_smulCircle (z : Circle) (w : ℂ) (σ : E.Fiber γ) :
    mk (star (z : ℂ) * w) ⟨E.smulCircle z σ.val, (E.proj_smulCircle z σ.val).trans σ.property⟩ =
      mk w σ :=
  Quotient.sound ⟨z, rfl, rfl⟩

/-- Every element of `LineFiber E γ` is uniquely represented with respect to any fixed lift `σ`. -/
theorem existsUnique_mk (v : LineFiber E γ) (σ : E.Fiber γ) : ∃! z : ℂ, mk z σ = v := by
  induction v using LineFiber.ind with
  | h w τ =>
    obtain ⟨u, hu, _⟩ := E.existsUnique_smulCircle_of_proj_eq (τ.property.trans σ.property.symm)
    refine ⟨(u : ℂ) * w, ?_, fun z' hz' ↦ ?_⟩
    · dsimp only
      have heq : mk ((u : ℂ) * w) σ =
          mk (star (u : ℂ) * ((u : ℂ) * w))
            ⟨E.smulCircle u σ.val, (E.proj_smulCircle u σ.val).trans σ.property⟩ :=
        (mk_smulCircle u ((u : ℂ) * w) σ).symm
      have hsc : star (u : ℂ) * ((u : ℂ) * w) = w := by
        rw [← mul_assoc, circle_star_mul_self, one_mul]
      have hσ : (⟨E.smulCircle u σ.val,
          (E.proj_smulCircle u σ.val).trans σ.property⟩ : E.Fiber γ) = τ :=
        Subtype.ext hu
      rw [heq, hsc, hσ]
    · obtain ⟨v₀, hv1, hv2⟩ := Quotient.exact hz'
      have hv2' : E.smulCircle v₀⁻¹ σ.val = τ.val := by
        rw [← hv2, E.inv_smulCircle_smulCircle]
      have hv0 : v₀⁻¹ = u := by
        obtain ⟨_, _, huniq⟩ :=
            E.existsUnique_smulCircle_of_proj_eq (τ.property.trans σ.property.symm)
        exact (huniq v₀⁻¹ hv2').trans (huniq u hu).symm
      have hv0' : v₀ = u⁻¹ := inv_eq_iff_eq_inv.mp hv0
      calc z' = star (v₀ : ℂ) * w := hv1
        _ = star (((u⁻¹ : Circle) : ℂ)) * w := by rw [hv0']
        _ = (u : ℂ) * w := by rw [Circle.coe_inv_eq_conj, ← RCLike.star_def, star_star]

/-- The unique scalar coordinate `coord σ v ∈ ℂ` such that `mk (coord σ v) σ = v`. -/
noncomputable def coord (σ : E.Fiber γ) (v : LineFiber E γ) : ℂ :=
  Classical.choose (existsUnique_mk v σ)

/-- Specification of `coord`: `mk (coord σ v) σ = v`. -/
@[simp] theorem mk_coord (σ : E.Fiber γ) (v : LineFiber E γ) : mk (coord σ v) σ = v :=
  (Classical.choose_spec (existsUnique_mk v σ)).1

/-- Uniqueness of `coord`: `coord σ (mk z σ) = z`. -/
@[simp] theorem coord_mk (σ : E.Fiber γ) (z : ℂ) : coord σ (mk z σ) = z :=
  ((Classical.choose_spec (existsUnique_mk (mk z σ) σ)).2 z rfl).symm

/-- Change-of-lift formula for `coord`: if `τ = u • σ`, then `coord τ v = ū * coord σ v`. -/
theorem coord_smulCircle (u : Circle) (σ : E.Fiber γ) (v : LineFiber E γ) :
    coord ⟨E.smulCircle u σ.val, (E.proj_smulCircle u σ.val).trans σ.property⟩ v =
      star (u : ℂ) * coord σ v := by
  let τ : E.Fiber γ := ⟨E.smulCircle u σ.val, (E.proj_smulCircle u σ.val).trans σ.property⟩
  have h1 : mk (star (u : ℂ) * coord σ v) τ = mk (coord σ v) σ := mk_smulCircle u (coord σ v) σ
  rw [mk_coord] at h1
  exact ((Classical.choose_spec (existsUnique_mk v τ)).2 _ h1).symm

/-- Canonical choice of lift in `E.Fiber γ` used to induce the Hilbert structure. -/
noncomputable def baseLift (E : Twist G) (γ : Quiver.Total G) : E.Fiber γ :=
  Classical.arbitrary (E.Fiber γ)

/-- Canonical `ℂ`-linear bijection between `LineFiber E γ` and `ℂ` via `baseLift`. -/
noncomputable def toComplexEquiv : LineFiber E γ ≃ ℂ where
  toFun v := coord (baseLift E γ) v
  invFun z := mk z (baseLift E γ)
  left_inv v := mk_coord (baseLift E γ) v
  right_inv z := coord_mk (baseLift E γ) z

noncomputable instance instAddCommGroup : AddCommGroup (LineFiber E γ) :=
  Equiv.addCommGroup toComplexEquiv

noncomputable instance instModule : Module ℂ (LineFiber E γ) where
  smul c v := mk (c * coord (baseLift E γ) v) (baseLift E γ)
  one_smul v := by
    change mk (1 * coord (baseLift E γ) v) (baseLift E γ) = v
    rw [one_mul, mk_coord]
  mul_smul c d v := by
    change mk ((c * d) * coord (baseLift E γ) v) (baseLift E γ) =
      mk (c * coord (baseLift E γ) (mk (d * coord (baseLift E γ) v) (baseLift E γ)))
        (baseLift E γ)
    rw [coord_mk, mul_assoc]
  smul_zero c := by
    change mk (c * coord (baseLift E γ) (mk 0 (baseLift E γ))) (baseLift E γ) =
      mk 0 (baseLift E γ)
    rw [coord_mk, mul_zero]
  smul_add c v w := by
    change mk (c * coord (baseLift E γ) (v + w)) (baseLift E γ) =
      mk (c * coord (baseLift E γ) v) (baseLift E γ) +
        mk (c * coord (baseLift E γ) w) (baseLift E γ)
    have hadd : coord (baseLift E γ) (v + w) =
        coord (baseLift E γ) v + coord (baseLift E γ) w := by
      simp [toComplexEquiv, Equiv.add_def]
    have hmk : mk (c * coord (baseLift E γ) v) (baseLift E γ) +
        mk (c * coord (baseLift E γ) w) (baseLift E γ) =
        mk (c * coord (baseLift E γ) v + c * coord (baseLift E γ) w) (baseLift E γ) := by
      apply toComplexEquiv.injective
      simp [toComplexEquiv, Equiv.add_def]
    rw [hadd, mul_add, hmk]
  add_smul c d v := by
    change mk ((c + d) * coord (baseLift E γ) v) (baseLift E γ) =
      mk (c * coord (baseLift E γ) v) (baseLift E γ) +
        mk (d * coord (baseLift E γ) v) (baseLift E γ)
    have hmk : mk (c * coord (baseLift E γ) v) (baseLift E γ) +
        mk (d * coord (baseLift E γ) v) (baseLift E γ) =
        mk (c * coord (baseLift E γ) v + d * coord (baseLift E γ) v) (baseLift E γ) := by
      apply toComplexEquiv.injective
      simp [toComplexEquiv, Equiv.add_def]
    rw [add_mul, hmk]
  zero_smul v := by
    change mk (0 * coord (baseLift E γ) v) (baseLift E γ) = mk 0 (baseLift E γ)
    rw [zero_mul]

noncomputable instance instNorm : Norm (LineFiber E γ) where
  norm v := ‖toComplexEquiv v‖

/-- Normed-space core data on `LineFiber E γ` transported from `ℂ` via `toComplexEquiv`. -/
theorem lineFiberNormedCore : NormedSpace.Core ℂ (LineFiber E γ) where
  norm_nonneg v := norm_nonneg (toComplexEquiv v)
  norm_eq_zero_iff v := by
    change ‖toComplexEquiv v‖ = 0 ↔ v = 0
    rw [norm_eq_zero]
    exact ⟨fun h ↦ toComplexEquiv.injective (h.trans (by simp [toComplexEquiv, Equiv.zero_def])),
      fun h ↦ h ▸ by simp [toComplexEquiv, Equiv.zero_def]⟩
  norm_smul c v := by
    change ‖toComplexEquiv (c • v)‖ = ‖c‖ * ‖toComplexEquiv v‖
    have hsmul : toComplexEquiv (c • v) = c • toComplexEquiv v := by
      change coord (baseLift E γ) (mk (c * coord (baseLift E γ) v) (baseLift E γ)) = _
      rw [coord_mk, smul_eq_mul]
      rfl
    rw [hsmul, norm_smul]
  norm_triangle v w := by
    change ‖toComplexEquiv (v + w)‖ ≤ ‖toComplexEquiv v‖ + ‖toComplexEquiv w‖
    have hadd : toComplexEquiv (v + w) = toComplexEquiv v + toComplexEquiv w := by
      simp [toComplexEquiv, Equiv.add_def]
    rw [hadd]
    exact norm_add_le _ _

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LineFiber E γ) :=
  NormedAddCommGroup.ofCore lineFiberNormedCore

noncomputable instance instNormedSpace : NormedSpace ℂ (LineFiber E γ) :=
  NormedSpace.ofCore lineFiberNormedCore

noncomputable instance instInner : Inner ℂ (LineFiber E γ) where
  inner v w := inner ℂ (toComplexEquiv v) (toComplexEquiv w)

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (LineFiber E γ) where
  norm_sq_eq_re_inner v := by
    change ‖toComplexEquiv v‖ ^ 2 = RCLike.re (inner ℂ (toComplexEquiv v) (toComplexEquiv v))
    exact norm_sq_eq_re_inner (toComplexEquiv v)
  conj_inner_symm v w := by
    change starRingEnd ℂ (inner ℂ (toComplexEquiv w) (toComplexEquiv v)) =
      inner ℂ (toComplexEquiv v) (toComplexEquiv w)
    exact inner_conj_symm (𝕜 := ℂ) (toComplexEquiv v) (toComplexEquiv w)
  add_left u v w := by
    change inner ℂ (toComplexEquiv (u + v)) (toComplexEquiv w) =
      inner ℂ (toComplexEquiv u) (toComplexEquiv w) +
        inner ℂ (toComplexEquiv v) (toComplexEquiv w)
    have hadd : toComplexEquiv (u + v) = toComplexEquiv u + toComplexEquiv v := by
      simp [toComplexEquiv, Equiv.add_def]
    rw [hadd, inner_add_left]
  smul_left v w c := by
    change inner ℂ (toComplexEquiv (c • v)) (toComplexEquiv w) =
      starRingEnd ℂ c * inner ℂ (toComplexEquiv v) (toComplexEquiv w)
    have hsmul : toComplexEquiv (c • v) = c • toComplexEquiv v := by
      change coord (baseLift E γ) (mk (c * coord (baseLift E γ) v) (baseLift E γ)) = _
      rw [coord_mk, smul_eq_mul]
      rfl
    rw [hsmul, inner_smul_left]

/-- Isometric linear equivalence `LineFiber E γ ≃ₗᵢ[ℂ] ℂ` induced by `baseLift`. -/
noncomputable def toComplexLinearIsometryEquiv : LineFiber E γ ≃ₗᵢ[ℂ] ℂ where
  toFun := toComplexEquiv
  invFun := toComplexEquiv.symm
  left_inv := toComplexEquiv.left_inv
  right_inv := toComplexEquiv.right_inv
  map_add' _ _ := by simp [toComplexEquiv, Equiv.add_def]
  map_smul' _ _ := by
    change coord (baseLift E γ) (mk (_ * coord (baseLift E γ) _) (baseLift E γ)) = _
    rw [coord_mk, RingHom.id_apply, smul_eq_mul]
    rfl
  norm_map' _ := rfl

noncomputable instance instCompleteSpace : CompleteSpace (LineFiber E γ) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hcau : CauchySeq (fun n ↦ toComplexEquiv (u n)) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : dist (toComplexEquiv (u m)) (toComplexEquiv (u n)) = dist (u m) (u n) := by
        rw [dist_eq_norm, dist_eq_norm, ← toComplexLinearIsometryEquiv.norm_map (u m - u n),
          map_sub]
        rfl
      rw [hd]
      exact hN m hm n hn
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨toComplexEquiv.symm z, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
    have hdist : (fun b ↦ dist (u b) (toComplexEquiv.symm z)) =
        fun b ↦ dist (toComplexEquiv (u b)) z := by
      ext b
      rw [dist_eq_norm, dist_eq_norm,
        ← toComplexLinearIsometryEquiv.norm_map (u b - toComplexEquiv.symm z), map_sub]
      simp [toComplexLinearIsometryEquiv]
    rwa [hdist]

/-- Formula for `mk z σ` in terms of `baseLift`. -/
private theorem coord_baseLift_mk (z : ℂ) (σ : E.Fiber γ) :
    ∃ u : Circle, E.smulCircle u (baseLift E γ).val = σ.val ∧
      coord (baseLift E γ) (mk z σ) = (u : ℂ) * z := by
  obtain ⟨u, hu, _⟩ :=
      E.existsUnique_smulCircle_of_proj_eq (σ.property.trans (baseLift E γ).property.symm)
  refine ⟨u, hu, ?_⟩
  have hσ : σ = ⟨E.smulCircle u (baseLift E γ).val,
      (E.proj_smulCircle u (baseLift E γ).val).trans (baseLift E γ).property⟩ := Subtype.ext hu.symm
  have h1 : mk ((u : ℂ) * z) (baseLift E γ) = mk z σ := by
    rw [hσ, ← mk_smulCircle u ((u : ℂ) * z) (baseLift E γ)]
    congr 1
    rw [← mul_assoc, circle_star_mul_self, one_mul]
  exact ((Classical.choose_spec (existsUnique_mk (mk z σ) (baseLift E γ))).2 _ h1).symm

/-- Norm of `[z, σ]` equals `‖z‖`, independent of the choice of lift `σ`. -/
@[simp] theorem norm_mk (z : ℂ) (σ : E.Fiber γ) : ‖mk z σ‖ = ‖z‖ := by
  obtain ⟨u, _, hc⟩ := coord_baseLift_mk z σ
  change ‖coord (baseLift E γ) (mk z σ)‖ = ‖z‖
  rw [hc, norm_mul, Circle.norm_coe, one_mul]

/-- Inner product `⟪[z₁, σ], [z₂, σ]⟫` equals `star z₁ * z₂` for any shared lift `σ`. -/
@[simp] theorem inner_mk (z₁ z₂ : ℂ) (σ : E.Fiber γ) :
    inner ℂ (mk z₁ σ) (mk z₂ σ) = star z₁ * z₂ := by
  obtain ⟨u, hu, hc1⟩ := coord_baseLift_mk z₁ σ
  obtain ⟨u', hu', hc2⟩ := coord_baseLift_mk z₂ σ
  rcases E.smulCircle_left_injective (baseLift E γ).val (hu'.trans hu.symm) with rfl
  change inner ℂ (coord (baseLift E γ) (mk z₁ σ)) (coord (baseLift E γ) (mk z₂ σ)) = _
  rw [hc1, hc2, RCLike.inner_apply, starRingEnd_apply, star_mul, mul_comm (star z₁)]
  calc (u' : ℂ) * z₂ * (star (u' : ℂ) * star z₁)
      = z₂ * ((u' : ℂ) * star (u' : ℂ)) * star z₁ := by ring
    _ = z₂ * (1 : ℂ) * star z₁ := by rw [circle_mul_star_self]
    _ = star z₁ * z₂ := by ring

/-- Zero in `LineFiber E γ` is `[0, σ]` for any lift `σ`. -/
@[simp] theorem mk_zero (σ : E.Fiber γ) : mk 0 σ = 0 := by
  rw [← norm_eq_zero, norm_mk, norm_zero]

/-- Addition on a shared lift: `mk z₁ σ + mk z₂ σ = mk (z₁ + z₂) σ`. -/
@[simp] theorem mk_add_mk (z₁ z₂ : ℂ) (σ : E.Fiber γ) :
    mk z₁ σ + mk z₂ σ = mk (z₁ + z₂) σ := by
  obtain ⟨u, hu, hc1⟩ := coord_baseLift_mk z₁ σ
  obtain ⟨u₂, hu₂, hc2⟩ := coord_baseLift_mk z₂ σ
  obtain ⟨u₃, hu₃, hc3⟩ := coord_baseLift_mk (z₁ + z₂) σ
  rcases E.smulCircle_left_injective (baseLift E γ).val (hu₂.trans hu.symm) with rfl
  rcases E.smulCircle_left_injective (baseLift E γ).val (hu₃.trans hu.symm) with rfl
  apply toComplexEquiv.injective
  have hadd : toComplexEquiv (mk z₁ σ + mk z₂ σ) =
      toComplexEquiv (mk z₁ σ) + toComplexEquiv (mk z₂ σ) := by
    simp [toComplexEquiv, Equiv.add_def]
  rw [hadd]
  change coord (baseLift E γ) (mk z₁ σ) + coord (baseLift E γ) (mk z₂ σ) =
    coord (baseLift E γ) (mk (z₁ + z₂) σ)
  rw [hc1, hc2, hc3, mul_add]

/-- Scalar multiplication on any lift: `c • mk z σ = mk (c * z) σ`. -/
@[simp] theorem smul_mk (c z : ℂ) (σ : E.Fiber γ) :
    c • mk z σ = mk (c * z) σ := by
  obtain ⟨u, hu, hc1⟩ := coord_baseLift_mk z σ
  obtain ⟨u₂, hu₂, hc2⟩ := coord_baseLift_mk (c * z) σ
  rcases E.smulCircle_left_injective (baseLift E γ).val (hu₂.trans hu.symm) with rfl
  apply toComplexEquiv.injective
  change coord (baseLift E γ) (mk (c * coord (baseLift E γ) (mk z σ)) (baseLift E γ)) =
    coord (baseLift E γ) (mk (c * z) σ)
  rw [coord_mk, hc1, hc2]
  ring

/-- Negation on any lift: `-mk z σ = mk (-z) σ`. -/
@[simp] theorem neg_mk (z : ℂ) (σ : E.Fiber γ) : -mk z σ = mk (-z) σ := by
  rw [← neg_one_smul ℂ, smul_mk, neg_one_mul]

/-- Subtraction on a shared lift: `mk z₁ σ - mk z₂ σ = mk (z₁ - z₂) σ`. -/
@[simp] theorem sub_mk (z₁ z₂ : ℂ) (σ : E.Fiber γ) :
    mk z₁ σ - mk z₂ σ = mk (z₁ - z₂) σ := by
  rw [sub_eq_add_neg, neg_mk, mk_add_mk, ← sub_eq_add_neg]

/-- Canonical isometric isomorphism `ℂ ≃ₗᵢ[ℂ] LineFiber E γ` determined by any lift `σ`. -/
noncomputable def equivOfLift (σ : E.Fiber γ) : ℂ ≃ₗᵢ[ℂ] LineFiber E γ where
  toFun z := mk z σ
  invFun v := coord σ v
  left_inv z := coord_mk σ z
  right_inv v := mk_coord σ v
  map_add' z₁ z₂ := (mk_add_mk z₁ z₂ σ).symm
  map_smul' c z := (smul_mk c z σ).symm
  norm_map' z := norm_mk z σ

/-- Unit-fiber identification `ℂ ≃ₗᵢ[ℂ] LineFiber E (gunit x)` via `ι(1, x)`. -/
noncomputable def unitFiberEquiv (E : Twist G) (x : G) : ℂ ≃ₗᵢ[ℂ] LineFiber E (gunit x) :=
  equivOfLift ⟨E.unitEmbed 1 x, E.proj_unitEmbed 1 x⟩

/-- Fiberwise multiplication `L_α × L_β → L_{αβ}` for composable arrows `α.left = β.right`. -/
def fiberMul {α β : Quiver.Total G} (h : α.left = β.right) :
    LineFiber E α → LineFiber E β → LineFiber E (gmul α β h) :=
  Quotient.lift₂
    (fun p q ↦ mk (p.1 * q.1)
      ⟨E.mul p.2.val q.2.val (by rw [p.2.property, q.2.property]; exact h),
       (E.proj_mul p.2.val q.2.val _).trans (gmul_congr p.2.property q.2.property _ h)⟩)
    (by
      rintro ⟨z₁, σ₁⟩ ⟨w₁, τ₁⟩ ⟨z₂, σ₂⟩ ⟨w₂, τ₂⟩ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
      have hmul : E.mul σ₁.val τ₁.val (by rw [σ₁.property, τ₁.property]; exact h) =
          E.smulCircle (u * v) (E.mul σ₂.val τ₂.val (by rw [σ₂.property, τ₂.property]; exact h)) :=
        calc E.mul σ₁.val τ₁.val (by rw [σ₁.property, τ₁.property]; exact h)
            = E.mul (E.smulCircle u σ₂.val) (E.smulCircle v τ₂.val)
                (by rw [E.proj_smulCircle, E.proj_smulCircle]; rw [σ₂.property, τ₂.property];
                    exact h) := by
                congr 1
                · exact hu.symm
                · exact hv.symm
          _ = E.smulCircle u (E.mul σ₂.val (E.smulCircle v τ₂.val)
                (by rw [E.proj_smulCircle]; rw [σ₂.property, τ₂.property]; exact h)) :=
                E.smulCircle_mul_left u σ₂.val (E.smulCircle v τ₂.val) _
          _ = E.smulCircle u (E.smulCircle v (E.mul σ₂.val τ₂.val
              (by rw [σ₂.property, τ₂.property]; exact h))) := by
                rw [E.smulCircle_mul_right v σ₂.val τ₂.val
                    (by rw [σ₂.property, τ₂.property]; exact h)]
          _ = E.smulCircle (u * v) (E.mul σ₂.val τ₂.val
              (by rw [σ₂.property, τ₂.property]; exact h)) :=
                (E.mul_smulCircle u v _).symm
      have hsc : star (u : ℂ) * z₂ * (star (v : ℂ) * w₂) =
          star ((u * v : Circle) : ℂ) * (z₂ * w₂) := by
        rw [Circle.coe_mul, star_mul]; ring
      rw [hsc]
      have hsub : (⟨E.mul σ₁.val τ₁.val (by rw [σ₁.property, τ₁.property]; exact h),
            (E.proj_mul σ₁.val τ₁.val _).trans
                (gmul_congr σ₁.property τ₁.property _ h)⟩ : E.Fiber (gmul α β h)) =
          ⟨E.smulCircle (u * v) (E.mul σ₂.val τ₂.val (by rw [σ₂.property, τ₂.property]; exact h)),
            (E.proj_smulCircle (u * v) _).trans
              ((E.proj_mul σ₂.val τ₂.val _).trans (gmul_congr σ₂.property τ₂.property _ h))⟩ :=
        Subtype.ext hmul
      rw [hsub]
      exact mk_smulCircle (G := G) (u * v) (z₂ * w₂)
        ⟨E.mul σ₂.val τ₂.val (by rw [σ₂.property, τ₂.property]; exact h),
         (E.proj_mul σ₂.val τ₂.val _).trans (gmul_congr σ₂.property τ₂.property _ h)⟩)

/-- Evaluation of `fiberMul` on representatives. -/
@[simp] theorem fiberMul_mk {α β : Quiver.Total G} (h : α.left = β.right)
    (z₁ z₂ : ℂ) (σ : E.Fiber α) (τ : E.Fiber β) :
    fiberMul h (mk z₁ σ) (mk z₂ τ) =
      mk (z₁ * z₂) ⟨E.mul σ.val τ.val (by rw [σ.property, τ.property]; exact h),
        (E.proj_mul σ.val τ.val _).trans (gmul_congr σ.property τ.property _ h)⟩ := rfl

/-- Norm multiplicativity `‖fiberMul h v w‖ = ‖v‖ * ‖w‖`. -/
@[simp] theorem norm_fiberMul {α β : Quiver.Total G} (h : α.left = β.right)
    (v : LineFiber E α) (w : LineFiber E β) :
    ‖fiberMul h v w‖ = ‖v‖ * ‖w‖ := by
  induction v using LineFiber.ind with
  | h z₁ σ =>
    induction w using LineFiber.ind with
    | h z₂ τ => simp

/-- Left additivity of `fiberMul`. -/
theorem fiberMul_add_left {α β : Quiver.Total G} (h : α.left = β.right)
    (v₁ v₂ : LineFiber E α) (w : LineFiber E β) :
    fiberMul h (v₁ + v₂) w = fiberMul h v₁ w + fiberMul h v₂ w := by
  obtain ⟨σ⟩ := E.instNonemptyFiber α
  obtain ⟨τ⟩ := E.instNonemptyFiber β
  rw [← mk_coord σ v₁, ← mk_coord σ v₂, ← mk_coord τ w,
    mk_add_mk, fiberMul_mk, fiberMul_mk, fiberMul_mk, mk_add_mk]
  congr 1
  ring

/-- Right additivity of `fiberMul`. -/
theorem fiberMul_add_right {α β : Quiver.Total G} (h : α.left = β.right)
    (v : LineFiber E α) (w₁ w₂ : LineFiber E β) :
    fiberMul h v (w₁ + w₂) = fiberMul h v w₁ + fiberMul h v w₂ := by
  obtain ⟨σ⟩ := E.instNonemptyFiber α
  obtain ⟨τ⟩ := E.instNonemptyFiber β
  rw [← mk_coord σ v, ← mk_coord τ w₁, ← mk_coord τ w₂,
    mk_add_mk, fiberMul_mk, fiberMul_mk, fiberMul_mk, mk_add_mk]
  congr 1
  ring

/-- Left scalar linearity of `fiberMul`. -/
@[simp] theorem fiberMul_smul_left {α β : Quiver.Total G} (h : α.left = β.right)
    (c : ℂ) (v : LineFiber E α) (w : LineFiber E β) :
    fiberMul h (c • v) w = c • fiberMul h v w := by
  induction v using LineFiber.ind with
  | h z₁ σ =>
    induction w using LineFiber.ind with
    | h z₂ τ =>
      have h1 : fiberMul h (c • mk z₁ σ) (mk z₂ τ) = fiberMul h (mk (c * z₁) σ) (mk z₂ τ) := by
        rw [smul_mk]
      have h2 : c • fiberMul h (mk z₁ σ) (mk z₂ τ) =
          mk (c * (z₁ * z₂))
            ⟨E.mul σ.val τ.val (by rw [σ.property, τ.property]; exact h),
             (E.proj_mul σ.val τ.val _).trans (gmul_congr σ.property τ.property _ h)⟩ := by
        rw [fiberMul_mk, smul_mk]
      rw [h1, h2, fiberMul_mk, mul_assoc]

/-- Right scalar linearity of `fiberMul`. -/
@[simp] theorem fiberMul_smul_right {α β : Quiver.Total G} (h : α.left = β.right)
    (c : ℂ) (v : LineFiber E α) (w : LineFiber E β) :
    fiberMul h v (c • w) = c • fiberMul h v w := by
  induction v using LineFiber.ind with
  | h z₁ σ =>
    induction w using LineFiber.ind with
    | h z₂ τ =>
      have h1 : fiberMul h (mk z₁ σ) (c • mk z₂ τ) = fiberMul h (mk z₁ σ) (mk (c * z₂) τ) := by
        rw [smul_mk]
      have h2 : c • fiberMul h (mk z₁ σ) (mk z₂ τ) =
          mk (c * (z₁ * z₂))
            ⟨E.mul σ.val τ.val (by rw [σ.property, τ.property]; exact h),
             (E.proj_mul σ.val τ.val _).trans (gmul_congr σ.property τ.property _ h)⟩ := by
        rw [fiberMul_mk, smul_mk]
      rw [h1, h2, fiberMul_mk, mul_left_comm]

/-- Left zero annihilation for `fiberMul`. -/
@[simp] theorem zero_fiberMul {α β : Quiver.Total G} (h : α.left = β.right) (w : LineFiber E β) :
    fiberMul h (0 : LineFiber E α) w = 0 := by
  rw [← zero_smul ℂ (0 : LineFiber E α), fiberMul_smul_left, zero_smul]

/-- Right zero annihilation for `fiberMul`. -/
@[simp] theorem fiberMul_zero {α β : Quiver.Total G} (h : α.left = β.right) (v : LineFiber E α) :
    fiberMul h v (0 : LineFiber E β) = 0 := by
  rw [← zero_smul ℂ (0 : LineFiber E β), fiberMul_smul_right, zero_smul]

/-- Fiberwise conjugate-linear involution `L_γ → L_{γ⁻¹}`. -/
noncomputable def fiberStar : LineFiber E γ → LineFiber E (ginv γ) :=
  Quotient.lift
    (fun p ↦ mk (star p.1) ⟨E.inv p.2.val, (E.proj_inv p.2.val).trans (congrArg ginv p.2.property)⟩)
    (by
      rintro ⟨z₁, σ₁⟩ ⟨z₂, σ₂⟩ ⟨u, rfl, hu⟩
      have hinv : E.inv σ₁.val = E.smulCircle u⁻¹ (E.inv σ₂.val) := by
        rw [← hu, E.inv_smulCircle]
      have hsc : star (star (u : ℂ) * z₂) = star ((u⁻¹ : Circle) : ℂ) * star z₂ := by
        rw [Circle.coe_inv_eq_conj, RCLike.star_def, map_mul, starRingEnd_self_apply]
      rw [hsc]
      have hsub : (⟨E.inv σ₁.val, (E.proj_inv σ₁.val).trans (congrArg ginv σ₁.property)⟩ :
            E.Fiber (ginv γ)) =
          ⟨E.smulCircle u⁻¹ (E.inv σ₂.val),
            (E.proj_smulCircle u⁻¹ _).trans
              ((E.proj_inv σ₂.val).trans (congrArg ginv σ₂.property))⟩ := Subtype.ext hinv
      rw [hsub]
      exact mk_smulCircle (G := G) u⁻¹ (star z₂)
        ⟨E.inv σ₂.val, (E.proj_inv σ₂.val).trans (congrArg ginv σ₂.property)⟩)

/-- Evaluation of `fiberStar` on representatives. -/
@[simp] theorem fiberStar_mk (z : ℂ) (σ : E.Fiber γ) :
    fiberStar (mk z σ) =
      mk (star z) ⟨E.inv σ.val, (E.proj_inv σ.val).trans (congrArg ginv σ.property)⟩ := rfl

/-- Norm preservation `‖fiberStar v‖ = ‖v‖`. -/
@[simp] theorem norm_fiberStar (v : LineFiber E γ) : ‖fiberStar v‖ = ‖v‖ := by
  induction v using LineFiber.ind with
  | h z σ =>
    rw [fiberStar_mk, norm_mk, norm_mk, RCLike.star_def, RCLike.norm_conj]

/-- Additivity of `fiberStar`. -/
@[simp] theorem fiberStar_add (v₁ v₂ : LineFiber E γ) :
    fiberStar (v₁ + v₂) = fiberStar v₁ + fiberStar v₂ := by
  obtain ⟨σ⟩ := E.instNonemptyFiber γ
  rw [← mk_coord σ v₁, ← mk_coord σ v₂, mk_add_mk, fiberStar_mk, fiberStar_mk, fiberStar_mk,
    star_add, mk_add_mk]

/-- Conjugate-linearity of `fiberStar`. -/
@[simp] theorem fiberStar_smul (c : ℂ) (v : LineFiber E γ) :
    fiberStar (c • v) = star c • fiberStar v := by
  obtain ⟨σ⟩ := E.instNonemptyFiber γ
  rw [← mk_coord σ v, smul_mk, fiberStar_mk, fiberStar_mk, smul_mk, star_mul']

/-- Zero preservation of `fiberStar`. -/
@[simp] theorem fiberStar_zero : fiberStar (0 : LineFiber E γ) = 0 := by
  rw [← zero_smul ℂ (0 : LineFiber E γ), fiberStar_smul, star_zero, zero_smul]

/-- Transport a line-bundle fiber element along an equality of base arrows. -/
def fiberCast {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) (v : LineFiber E γ₁) : LineFiber E γ₂ :=
  h ▸ v

@[simp] theorem fiberCast_rfl (v : LineFiber E γ) : fiberCast rfl v = v := rfl

/-- Transport of a representative `[z, σ]` along an equality of base arrows. -/
theorem fiberCast_mk {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) (z : ℂ) (σ : E.Fiber γ₁) :
    fiberCast h (mk z σ) = mk z ⟨σ.val, σ.property.trans h⟩ := by
  subst h; rfl

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] in
theorem gmul_ginv_gmul_right {γ η : Quiver.Total G} (hη : γ.left = η.left) :
    gmul (gmul γ (ginv η) (by simpa using hη)) η (by simp) = γ := by
  obtain ⟨x, y, f⟩ := γ; obtain ⟨x', z, g⟩ := η; dsimp only at hη; subst hη
  simp [ginv_def]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] in
theorem gmul_ginv_gmul_left {γ η : Quiver.Total G} (hη : γ.left = η.left) :
    gmul (ginv (gmul γ (ginv η) (by simpa using hη))) γ (by simp) = η := by
  obtain ⟨x, y, f⟩ := γ; obtain ⟨x', z, g⟩ := η; dsimp only at hη; subst hη
  simp [ginv_def]

/-- Inner product adjointness for `fiberMul` and `fiberStar`:
`⟪u, fiberMul h w v⟫_{L_γ} = ⟪fiberMul h' (fiberStar w) u, v⟫_{L_η}` when `γ.left = η.left`. -/
theorem inner_fiberMul_eq_inner_fiberStar {γ η : Quiver.Total G} (hη : γ.left = η.left)
    (u : LineFiber E γ) (w : LineFiber E (gmul γ (ginv η) (by simpa using hη)))
    (v : LineFiber E η) :
    inner ℂ u (fiberCast (gmul_ginv_gmul_right hη) (fiberMul (by simp) w v)) =
      inner ℂ (fiberCast (gmul_ginv_gmul_left hη) (fiberMul (by simp) (fiberStar w) u)) v := by
  induction u using LineFiber.ind with
  | h a σ =>
    induction w using LineFiber.ind with
    | h b τ =>
      induction v using LineFiber.ind with
      | h c ρ =>
        have hproj1 : E.proj (E.mul τ.val ρ.val (by rw [τ.property, ρ.property]; simp)) = γ :=
          (E.proj_mul τ.val ρ.val _).trans
            ((gmul_congr τ.property ρ.property _ (by simp)).trans (gmul_ginv_gmul_right hη))
        obtain ⟨z₁, hz₁, _⟩ := E.existsUnique_smulCircle_of_proj_eq (hproj1.trans σ.property.symm)
        have hproj2 :
            E.proj (E.mul (E.inv τ.val) σ.val
                (by rw [E.proj_inv, τ.property, σ.property]; simp)) = η :=
          (E.proj_mul (E.inv τ.val) σ.val _).trans
            ((gmul_congr ((E.proj_inv τ.val).trans (congrArg ginv τ.property)) σ.property _
                (by simp)).trans
              (gmul_ginv_gmul_left hη))
        obtain ⟨z₂, hz₂, _⟩ := E.existsUnique_smulCircle_of_proj_eq (hproj2.trans ρ.property.symm)
        have hz2_eq : z₂ = z₁⁻¹ := by
          have hstep1 : E.mul τ.val (E.smulCircle z₂ ρ.val)
              (by rw [E.proj_smulCircle, τ.property, ρ.property]; simp) = σ.val := by
            have hcomp1 : (E.proj τ.val).left = (E.proj (E.inv τ.val)).right := by
              rw [E.proj_inv]; simp
            have hcomp2 : (E.proj (E.inv τ.val)).left = (E.proj σ.val).right := by
              rw [E.proj_inv, τ.property, σ.property]; simp
            have hmul_eq : E.mul τ.val (E.smulCircle z₂ ρ.val)
                (by rw [E.proj_smulCircle, τ.property, ρ.property]; simp) =
                E.mul τ.val (E.mul (E.inv τ.val) σ.val hcomp2)
                  (by rw [E.proj_mul, gmul_right, hcomp1]) := by
              congr 1
            have hassoc := E.mul_assoc τ.val (E.inv τ.val) σ.val hcomp1 hcomp2
            have hcancel : E.mul (E.mul τ.val (E.inv τ.val) hcomp1) σ.val
                (by rw [E.proj_mul, gmul_left, hcomp2]) =
                E.mul (E.unitEmbed 1 (E.proj σ.val).right) σ.val
                  (by rw [E.proj_unitEmbed, gunit_left]) := by
              congr 1
              exact (E.mul_inv_cancel τ.val).trans
                (congrArg (E.unitEmbed 1) (by rw [τ.property, σ.property]; simp))
            rw [hmul_eq, ← hassoc, hcancel, E.unitEmbed_one_mul]
          have hstep2 : E.smulCircle (z₂ * z₁) σ.val = σ.val := by
            rw [E.mul_smulCircle, hz₁,
              ← E.smulCircle_mul_right z₂ τ.val ρ.val (by rw [τ.property, ρ.property]; simp)]
            exact hstep1
          have hmul1 : z₂ * z₁ = 1 :=
            E.smulCircle_left_injective σ.val (hstep2.trans (E.one_smulCircle σ.val).symm)
          exact eq_inv_of_mul_eq_one_left hmul1
        rw [fiberMul_mk, fiberStar_mk, fiberMul_mk,
          fiberCast_mk (gmul_ginv_gmul_right hη), fiberCast_mk (gmul_ginv_gmul_left hη)]
        have hfib1 :
            (⟨E.mul τ.val ρ.val (by rw [τ.property, ρ.property]; simp), hproj1⟩ : E.Fiber γ) =
              ⟨E.smulCircle z₁ σ.val, (E.proj_smulCircle z₁ σ.val).trans σ.property⟩ :=
          Subtype.ext hz₁.symm
        have hfib2 :
            (⟨E.mul (E.inv τ.val) σ.val
                (by rw [E.proj_inv, τ.property, σ.property]; simp), hproj2⟩ :
              E.Fiber η) =
              ⟨E.smulCircle z₂ ρ.val, (E.proj_smulCircle z₂ ρ.val).trans ρ.property⟩ :=
          Subtype.ext hz₂.symm
        rw [hfib1, hfib2]
        have hrew1 : mk (b * c) ⟨E.smulCircle z₁ σ.val,
            (E.proj_smulCircle z₁ σ.val).trans σ.property⟩ =
            mk ((z₁ : ℂ) * (b * c)) σ := by
          rw [← mk_smulCircle z₁ ((z₁ : ℂ) * (b * c)) σ]
          congr 1
          rw [← mul_assoc, RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
            inv_mul_cancel, Circle.coe_one, one_mul]
        have hrew2 : mk (star b * a) ⟨E.smulCircle z₂ ρ.val,
            (E.proj_smulCircle z₂ ρ.val).trans ρ.property⟩ =
            mk ((z₂ : ℂ) * (star b * a)) ρ := by
          rw [← mk_smulCircle z₂ ((z₂ : ℂ) * (star b * a)) ρ]
          congr 1
          rw [← mul_assoc, RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
            inv_mul_cancel, Circle.coe_one, one_mul]
        rw [hrew1, hrew2, inner_mk, inner_mk, hz2_eq, Circle.coe_inv_eq_conj]
        simp only [RCLike.star_def, map_mul, starRingEnd_self_apply]
        ring

end LineFiber

end LineBundle

/-! ### Section 3: Continuous and $C_0$ Line-Bundle Sections -/

section Sections

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- A section `f : ∀ γ, LineFiber E γ` is **continuous** if on every open bisection `B` equipped
with a continuous local lift `S : B → E.carrier`, the scalar coordinate `δ ↦ coord ⟨S δ, _⟩ (f δ)`
is continuous on `B`. -/
def IsContinuousSection (E : Twist G) (f : ∀ γ : Quiver.Total G, LineFiber E γ) : Prop :=
  ∀ (B : Set (Quiver.Total G)) (S : B → E.carrier),
    IsOpenBisection B → Continuous S → ∀ hS : ∀ δ : B, E.proj (S δ) = δ.val,
      Continuous (fun δ : B ↦ LineFiber.coord ⟨S δ, hS δ⟩ (f δ.val))

namespace IsContinuousSection

variable {E : Twist G}

/-- The zero section is continuous. -/
theorem zero : IsContinuousSection E (fun _ ↦ 0) := by
  intro B S _ _ hS
  have h0 : (fun δ : B ↦ LineFiber.coord ⟨S δ, hS δ⟩ (0 : LineFiber E δ.val)) = fun _ ↦ 0 := by
    ext δ
    rw [← LineFiber.mk_zero ⟨S δ, hS δ⟩, LineFiber.coord_mk]
  rw [h0]
  exact continuous_const

/-- The sum of two continuous sections is continuous. -/
theorem add {f g : ∀ γ : Quiver.Total G, LineFiber E γ}
    (hf : IsContinuousSection E f) (hg : IsContinuousSection E g) :
    IsContinuousSection E (fun γ ↦ f γ + g γ) := by
  intro B S hB hS hproj
  have heq : (fun δ : B ↦ LineFiber.coord ⟨S δ, hproj δ⟩ (f δ.val + g δ.val)) =
      fun δ : B ↦ LineFiber.coord ⟨S δ, hproj δ⟩ (f δ.val) +
        LineFiber.coord ⟨S δ, hproj δ⟩ (g δ.val) := by
    ext δ
    let σ : E.Fiber δ.val := ⟨S δ, hproj δ⟩
    conv_lhs => rw [← LineFiber.mk_coord σ (f δ.val), ← LineFiber.mk_coord σ (g δ.val),
      LineFiber.mk_add_mk, LineFiber.coord_mk]
  rw [heq]
  exact (hf B S hB hS hproj).add (hg B S hB hS hproj)

/-- Pointwise multiplication by a continuous scalar function preserves section continuity. -/
theorem smul_continuousMap {f : ∀ γ : Quiver.Total G, LineFiber E γ}
    (h : C(Quiver.Total G, ℂ)) (hf : IsContinuousSection E f) :
    IsContinuousSection E (fun γ ↦ h γ • f γ) := by
  intro B S hB hS hproj
  have heq : (fun δ : B ↦ LineFiber.coord ⟨S δ, hproj δ⟩ (h δ.val • f δ.val)) =
      fun δ : B ↦ h δ.val * LineFiber.coord ⟨S δ, hproj δ⟩ (f δ.val) := by
    ext δ
    let σ : E.Fiber δ.val := ⟨S δ, hproj δ⟩
    conv_lhs => rw [← LineFiber.mk_coord σ (f δ.val), LineFiber.smul_mk, LineFiber.coord_mk]
  rw [heq]
  exact (h.continuous.comp continuous_subtypeVal).mul (hf B S hB hS hproj)

/-- Constant scalar multiplication preserves section continuity. -/
theorem smul (c : ℂ) {f : ∀ γ : Quiver.Total G, LineFiber E γ}
    (hf : IsContinuousSection E f) : IsContinuousSection E (fun γ ↦ c • f γ) :=
  smul_continuousMap (ContinuousMap.const _ c) hf

/-- Negation preserves section continuity. -/
theorem neg {f : ∀ γ : Quiver.Total G, LineFiber E γ}
    (hf : IsContinuousSection E f) : IsContinuousSection E (fun γ ↦ -f γ) := by
  have heq : (fun γ ↦ -f γ) = fun γ ↦ (-1 : ℂ) • f γ := by ext γ; simp
  rw [heq]
  exact hf.smul (-1)

/-- Subtraction preserves section continuity. -/
theorem sub {f g : ∀ γ : Quiver.Total G, LineFiber E γ}
    (hf : IsContinuousSection E f) (hg : IsContinuousSection E g) :
    IsContinuousSection E (fun γ ↦ f γ - g γ) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- For any continuous section `f`, the pointwise norm `γ ↦ ‖f γ‖` is continuous on `G`. -/
theorem continuous_norm {f : ∀ γ : Quiver.Total G, LineFiber E γ}
    (hf : IsContinuousSection E f) : Continuous (fun γ ↦ ‖f γ‖) := by
  rw [continuous_iff_continuousAt]
  intro γ₀
  obtain ⟨B, S, hB, hγ₀B, hS, hproj⟩ := E.locallyTrivial γ₀
  have hcontB : Continuous (fun δ : B ↦ ‖LineFiber.coord ⟨S δ, hproj δ⟩ (f δ.val)‖) :=
    (hf B S hB hS hproj).norm
  have heq : (fun δ : B ↦ ‖f δ.val‖) = fun δ : B ↦ ‖LineFiber.coord ⟨S δ, hproj δ⟩ (f δ.val)‖ := by
    ext δ
    conv_lhs => rw [← LineFiber.mk_coord ⟨S δ, hproj δ⟩ (f δ.val), LineFiber.norm_mk]
  have hsub : ContinuousAt ((fun γ ↦ ‖f γ‖) ∘ Subtype.val) (⟨γ₀, hγ₀B⟩ : B) := by
    change ContinuousAt (fun δ : B ↦ ‖f δ.val‖) ⟨γ₀, hγ₀B⟩
    rw [heq]
    exact hcontB.continuousAt
  exact (hB.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff).mp hsub

end IsContinuousSection

/-- The Banach space `C_0(Σ; G)` of continuous line-bundle sections vanishing at infinity. -/
structure VanishingAtInfinitySection (E : Twist G) where
  /-- Underlying section `γ ↦ f(γ) ∈ L_γ`. -/
  toFun : ∀ γ : Quiver.Total G, LineFiber E γ
  /-- Continuity of the section. -/
  continuous_toFun : IsContinuousSection E toFun
  /-- Vanishing at infinity in norm. -/
  tendsto_norm_cocompact : Tendsto (fun γ ↦ ‖toFun γ‖) (cocompact (Quiver.Total G)) (𝓝 0)

namespace VanishingAtInfinitySection

variable {E : Twist G}

instance instCoeFun : CoeFun (VanishingAtInfinitySection E)
    (fun _ ↦ ∀ γ : Quiver.Total G, LineFiber E γ) :=
  ⟨VanishingAtInfinitySection.toFun⟩

@[ext] theorem ext {f g : VanishingAtInfinitySection E} (h : ∀ γ, f γ = g γ) : f = g := by
  cases f; cases g; congr 1; exact funext h

/-- The norm scalar map `γ ↦ ‖f γ‖` packaged as `ZeroAtInftyContinuousMap (Quiver.Total G) ℝ`. -/
noncomputable def normZeroAtInfty (f : VanishingAtInfinitySection E) :
    ZeroAtInftyContinuousMap (Quiver.Total G) ℝ where
  toFun γ := ‖f γ‖
  continuous_toFun := f.continuous_toFun.continuous_norm
  zero_at_infty' := f.tendsto_norm_cocompact

@[simp] theorem normZeroAtInfty_apply (f : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    f.normZeroAtInfty γ = ‖f γ‖ := rfl

noncomputable instance instZero : Zero (VanishingAtInfinitySection E) where
  zero :=
    { toFun := fun _ ↦ 0
      continuous_toFun := IsContinuousSection.zero
      tendsto_norm_cocompact := by
        have h0 : (fun γ : Quiver.Total G ↦ ‖(0 : LineFiber E γ)‖) = fun _ ↦ 0 :=
          funext fun _ ↦ norm_zero
        rw [h0]
        exact tendsto_const_nhds }

@[simp] theorem zero_apply (γ : Quiver.Total G) : (0 : VanishingAtInfinitySection E) γ = 0 := rfl

noncomputable instance instAdd : Add (VanishingAtInfinitySection E) where
  add f g :=
    { toFun := fun γ ↦ f γ + g γ
      continuous_toFun := f.continuous_toFun.add g.continuous_toFun
      tendsto_norm_cocompact :=
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun γ ↦ norm_add_le (f γ) (g γ))
          (by simpa only [add_zero] using f.tendsto_norm_cocompact.add g.tendsto_norm_cocompact) }

@[simp] theorem add_apply (f g : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    (f + g) γ = f γ + g γ := rfl

noncomputable instance instSMulComplex : SMul ℂ (VanishingAtInfinitySection E) where
  smul c f :=
    { toFun := fun γ ↦ c • f γ
      continuous_toFun := f.continuous_toFun.smul c
      tendsto_norm_cocompact := by
        have h1 : (fun γ : Quiver.Total G ↦ ‖c • f γ‖) = fun γ ↦ ‖c‖ * ‖f γ‖ :=
          funext fun γ ↦ norm_smul c (f γ)
        rw [h1]
        have hmul : Tendsto (fun γ : Quiver.Total G ↦ ‖c‖ * ‖f γ‖)
            (cocompact (Quiver.Total G)) (𝓝 (‖c‖ * 0)) :=
          tendsto_const_nhds.mul f.tendsto_norm_cocompact
        rwa [mul_zero] at hmul }

@[simp] theorem smul_apply (c : ℂ) (f : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    (c • f) γ = c • f γ := rfl

noncomputable instance instNeg : Neg (VanishingAtInfinitySection E) where
  neg f :=
    { toFun := fun γ ↦ -f γ
      continuous_toFun := f.continuous_toFun.neg
      tendsto_norm_cocompact := by
        have h1 : (fun γ : Quiver.Total G ↦ ‖-f γ‖) = fun γ ↦ ‖f γ‖ :=
          funext fun γ ↦ norm_neg (f γ)
        rw [h1]
        exact f.tendsto_norm_cocompact }

@[simp] theorem neg_apply (f : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    (-f) γ = -f γ := rfl

noncomputable instance instSub : Sub (VanishingAtInfinitySection E) where
  sub f g :=
    { toFun := fun γ ↦ f γ - g γ
      continuous_toFun := f.continuous_toFun.sub g.continuous_toFun
      tendsto_norm_cocompact :=
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun γ ↦ norm_sub_le (f γ) (g γ))
          (by simpa only [add_zero] using f.tendsto_norm_cocompact.add g.tendsto_norm_cocompact) }

@[simp] theorem sub_apply (f g : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    (f - g) γ = f γ - g γ := rfl

noncomputable instance instAddCommGroup : AddCommGroup (VanishingAtInfinitySection E) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul n a :=
    { toFun := fun γ ↦ n • a γ
      continuous_toFun := by
        have heq : (fun γ ↦ n • a γ) = fun γ ↦ (n : ℂ) • a γ := by
          ext γ; rw [Int.cast_smul_eq_zsmul]
        rw [heq]
        exact a.continuous_toFun.smul (n : ℂ)
      tendsto_norm_cocompact := by
        have heq : (fun γ ↦ ‖n • a γ‖) = fun γ ↦ ‖(n : ℂ) • a γ‖ := by
          ext γ; rw [Int.cast_smul_eq_zsmul]
        rw [heq]
        exact ((n : ℂ) • a).tendsto_norm_cocompact }
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

noncomputable instance instModule : Module ℂ (VanishingAtInfinitySection E) where
  one_smul _ := ext fun _ ↦ one_smul ℂ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul ℂ _

noncomputable instance instNorm : Norm (VanishingAtInfinitySection E) where
  norm f := ‖f.normZeroAtInfty.toBCF‖

/-- Pointwise bound `‖f γ‖ ≤ ‖f‖`. -/
theorem norm_apply_le (f : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    ‖f γ‖ ≤ ‖f‖ := by
  have h : ‖f.normZeroAtInfty.toBCF γ‖ ≤ ‖f.normZeroAtInfty.toBCF‖ :=
    f.normZeroAtInfty.toBCF.norm_coe_le_norm γ
  have hval : ‖f.normZeroAtInfty.toBCF γ‖ = ‖f γ‖ :=
    Real.norm_of_nonneg (norm_nonneg (f γ))
  rwa [hval] at h

/-- Supremum bound characterization: if `0 ≤ C` and `∀ γ, ‖f γ‖ ≤ C`, then `‖f‖ ≤ C`. -/
theorem norm_le_of_forall_apply_le {f : VanishingAtInfinitySection E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ γ, ‖f γ‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr fun γ ↦ by
    have hval : ‖f.normZeroAtInfty.toBCF γ‖ = ‖f γ‖ :=
      Real.norm_of_nonneg (norm_nonneg (f γ))
    rw [hval]
    exact h γ

/-- Normed-space core data for `VanishingAtInfinitySection E`. -/
theorem normedSpaceCore :
    NormedSpace.Core ℂ (VanishingAtInfinitySection E) where
  norm_nonneg f := norm_nonneg f.normZeroAtInfty.toBCF
  norm_eq_zero_iff f := by
    refine ⟨fun hf ↦ ext fun γ ↦ ?_, fun hf ↦ ?_⟩
    · have hle : ‖f γ‖ ≤ 0 := hf ▸ f.norm_apply_le γ
      exact norm_le_zero_iff.mp hle
    · subst hf
      exact le_antisymm (norm_le_of_forall_apply_le le_rfl fun _ ↦ by simp)
        (norm_nonneg (0 : VanishingAtInfinitySection E).normZeroAtInfty.toBCF)
  norm_smul c f := by
    refine le_antisymm ?_ ?_
    · refine norm_le_of_forall_apply_le
          (mul_nonneg (norm_nonneg c) (norm_nonneg f.normZeroAtInfty.toBCF)) fun γ ↦ ?_
      rw [smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (f.norm_apply_le γ) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, norm_zero, zero_mul]
        exact norm_nonneg (0 : VanishingAtInfinitySection E).normZeroAtInfty.toBCF
      · refine (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp ?_
        refine norm_le_of_forall_apply_le (f := f)
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) (norm_nonneg (c • f).normZeroAtInfty.toBCF))
          fun γ ↦ ?_
        have hinv : c⁻¹ • (c • f) = f := inv_smul_smul₀ hc f
        calc ‖f γ‖ = ‖(c⁻¹ • (c • f)) γ‖ := by rw [hinv]
          _ = ‖c‖⁻¹ * ‖(c • f) γ‖ := by rw [smul_apply, norm_smul, norm_inv]
          _ ≤ ‖c‖⁻¹ * ‖(c • f).normZeroAtInfty.toBCF‖ :=
              mul_le_mul_of_nonneg_left ((c • f).norm_apply_le γ) (inv_nonneg.mpr (norm_nonneg c))
  norm_triangle f g :=
    norm_le_of_forall_apply_le
      (add_nonneg (norm_nonneg f.normZeroAtInfty.toBCF) (norm_nonneg g.normZeroAtInfty.toBCF))
      fun γ ↦ (norm_add_le (f γ) (g γ)).trans (add_le_add (f.norm_apply_le γ) (g.norm_apply_le γ))

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (VanishingAtInfinitySection E) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance instNormedSpace : NormedSpace ℂ (VanishingAtInfinitySection E) :=
  NormedSpace.ofCore normedSpaceCore

end VanishingAtInfinitySection

end Sections

end CStarAlgebra.EtaleGroupoid
