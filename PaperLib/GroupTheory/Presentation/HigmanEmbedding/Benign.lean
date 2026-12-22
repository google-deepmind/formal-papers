module

public import PaperLib.GroupTheory.Pushout.Amalgamated
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.List
import TauCeti.GroupTheory.HNNExtension.Basic
import TauCeti.GroupTheory.HNNExtension.Centralizer
import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.HNNExtension.Torsion

/-!
# Benign Subgroups, Amalgamated Free Products, and Higman's Rope Trick

Group-theoretic machinery for Higman's Embedding Theorem: binary amalgamated free products
`Group.AmalgProd`, finite-presentation closure (`coprod`, `hnnExtension`, `amalgProd`), alternating
normal forms and subgroup-intersection formulas, benign subgroups (`Subgroup.IsBenign`) with their
closure operations, Higman's Rope Trick (`Subgroup.IsBenign.exists_fp_embedding_quotient`), and
`[Nontrivial]` positive/negative witnesses.

## Main declarations

* `Group.AmalgProd`, `inl`, `inr`, `lift`, `hom_ext`, `isPushoutSquare`, `inl_injective`,
  `inr_injective`, `inf_range_eq`.
* `Group.IsFinitelyPresented.coprod`, `hnnExtension`, `amalgProd`.
* `Group.AmalgProd.IsAlternatingReduced`, `eval`, `eval_not_mem_base_range`,
  `exists_base_mul_alternatingReduced`.
* `HNNExtension.of_range_inf_conj_of_range`, `inf_of_range_sup_conj_of_range`,
  `Group.AmalgProd.inf_inl_range_sup_of_le`, `inf_range_sup_of_le`, `inf_range_conj_mul_hnn`,
  `inf_range_sup_conj_hnn`, `inf_range_sup_zpowers_conj_hnn`.
* `Subgroup.IsBenign`, `isBenign_def`, `isBenign_iff`, `isBenign_iff_type0`, `IsBenign.of_fg`,
  `bot`, `top`, `inf`, `sup`, `iSup_mulAut_zpow`, `comap_of_injective`, `map_of_injective`,
  `of_mulEquiv`, `isBenign_map_mulEquiv_iff`, `IsBenign.exists_fp_embedding_quotient`.
* `Subgroup.isBenign_multiplicative_int`, `exists_nontrivial_isBenign`,
  `exists_not_isBenign_freeGroup_fin_two`.

## References

* Igor Dolinka, Robert D. Gray, *Prefix monoids of groups and right units of special inverse
  monoids*, arXiv:2304.08084 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v u₁ u₂
open scoped Monoid.Coprod

/-! ### 1. Binary Amalgamated Free Products & Finite-Presentation Closure -/

namespace Group
section AmalgProd
variable {G₁ : Type u₁} {G₂ : Type u₂} {H : Type*} [Group G₁] [Group G₂] [Group H]

/-- Binary amalgamated free product $G_1 *_H G_2$ as `(G₁ ∗ G₂) ⧸ amalgamationRel f₁ f₂`. -/
def AmalgProd (f₁ : H →* G₁) (f₂ : H →* G₂) : Type _ := (G₁ ∗ G₂) ⧸ amalgamationRel f₁ f₂

namespace AmalgProd

/-- Canonical group structure on `Group.AmalgProd f₁ f₂`. -/
instance instGroup (f₁ : H →* G₁) (f₂ : H →* G₂) : Group (AmalgProd f₁ f₂) :=
  QuotientGroup.Quotient.group (amalgamationRel f₁ f₂)

/-- Canonical inclusion of the left factor $G_1$ into `Group.AmalgProd f₁ f₂`. -/
def inl (f₁ : H →* G₁) (f₂ : H →* G₂) : G₁ →* AmalgProd f₁ f₂ :=
  (QuotientGroup.mk' (amalgamationRel f₁ f₂)).comp Monoid.Coprod.inl

/-- Definitional unfolding of `Group.AmalgProd.inl`. -/
lemma inl_def (f₁ : H →* G₁) (f₂ : H →* G₂) :
    inl f₁ f₂ = (QuotientGroup.mk' (amalgamationRel f₁ f₂)).comp Monoid.Coprod.inl := rfl

/-- Canonical inclusion of the right factor $G_2$ into `Group.AmalgProd f₁ f₂`. -/
def inr (f₁ : H →* G₁) (f₂ : H →* G₂) : G₂ →* AmalgProd f₁ f₂ :=
  (QuotientGroup.mk' (amalgamationRel f₁ f₂)).comp Monoid.Coprod.inr

/-- Definitional unfolding of `Group.AmalgProd.inr`. -/
lemma inr_def (f₁ : H →* G₁) (f₂ : H →* G₂) :
    inr f₁ f₂ = (QuotientGroup.mk' (amalgamationRel f₁ f₂)).comp Monoid.Coprod.inr := rfl

/-- Universal pushout square witness for `Group.AmalgProd f₁ f₂`. -/
theorem isPushoutSquare.{w} (f₁ : H →* G₁) (f₂ : H →* G₂) :
    IsPushoutSquare.{w} f₁ f₂ (inl f₁ f₂) (inr f₁ f₂) :=
  isPushoutSquare_quotient_amalgamationRel.{w} f₁ f₂

/-- Amalgamation identity $\mathrm{inl} \circ f_1 = \mathrm{inr} \circ f_2$. -/
theorem inl_comp (f₁ : H →* G₁) (f₂ : H →* G₂) : (inl f₁ f₂).comp f₁ = (inr f₁ f₂).comp f₂ :=
  (isPushoutSquare_quotient_amalgamationRel.{0} f₁ f₂).isCommutingSquare.w

/-- Pointwise amalgamation identity $\mathrm{inl}(f_1(h)) = \mathrm{inr}(f_2(h))$. -/
theorem inl_apply_eq_inr (f₁ : H →* G₁) (f₂ : H →* G₂) (h : H) :
    inl f₁ f₂ (f₁ h) = inr f₁ f₂ (f₂ h) := DFunLike.congr_fun (inl_comp f₁ f₂) h

/-- Universal property of `Group.AmalgProd f₁ f₂`. -/
def lift {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) : AmalgProd f₁ f₂ →* K :=
  QuotientGroup.lift (amalgamationRel f₁ f₂) (Monoid.Coprod.lift g₁ g₂)
    ((amalgamationRel_le_ker_iff f₁ f₂ g₁ g₂).mpr hcomm)

/-- Definitional unfolding of `Group.AmalgProd.lift`. -/
lemma lift_def {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) :
    lift g₁ g₂ hcomm = QuotientGroup.lift (amalgamationRel f₁ f₂) (Monoid.Coprod.lift g₁ g₂)
      ((amalgamationRel_le_ker_iff f₁ f₂ g₁ g₂).mpr hcomm) := rfl

@[simp, grind =]
theorem lift_inl {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) (x : G₁) :
    lift g₁ g₂ hcomm (inl f₁ f₂ x) = g₁ x := Monoid.Coprod.lift_apply_inl g₁ g₂ x

@[simp, grind =]
theorem lift_inr {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) (y : G₂) :
    lift g₁ g₂ hcomm (inr f₁ f₂ y) = g₂ y := Monoid.Coprod.lift_apply_inr g₁ g₂ y

/-- Extensionality for homomorphisms out of `Group.AmalgProd f₁ f₂`. -/
@[ext]
theorem hom_ext {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    {φ ψ : AmalgProd f₁ f₂ →* K} (h₁ : φ.comp (inl f₁ f₂) = ψ.comp (inl f₁ f₂))
    (h₂ : φ.comp (inr f₁ f₂) = ψ.comp (inr f₁ f₂)) : φ = ψ :=
  QuotientGroup.monoidHom_ext (N := amalgamationRel f₁ f₂) <| Monoid.Coprod.hom_ext
    (by ext x; exact DFunLike.congr_fun h₁ x) (by ext y; exact DFunLike.congr_fun h₂ y)

/-- Structural induction on `Group.AmalgProd f₁ f₂` from its factor inclusions and products. -/
@[elab_as_elim]
theorem induction_on {f₁ : H →* G₁} {f₂ : H →* G₂} {motive : AmalgProd f₁ f₂ → Prop}
    (x : AmalgProd f₁ f₂) (inl : ∀ g₁, motive (inl f₁ f₂ g₁)) (inr : ∀ g₂, motive (inr f₁ f₂ g₂))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive x :=
  QuotientGroup.induction_on x fun w ↦ by
    induction w using Monoid.Coprod.induction_on with
    | inl g₁ => exact inl g₁ | inr g₂ => exact inr g₂ | mul _ _ iha ihb => exact mul _ _ iha ihb

/-- Schreier left-factor injectivity for `Group.AmalgProd f₁ f₂`. -/
theorem inl_injective {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) : Function.Injective (inl f₁ f₂) :=
  (isPushoutSquare f₁ f₂).injective_left hf₁ hf₂

/-- Schreier right-factor injectivity for `Group.AmalgProd f₁ f₂`. -/
theorem inr_injective {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) : Function.Injective (inr f₁ f₂) :=
  (isPushoutSquare f₁ f₂).injective_right hf₁ hf₂

private def uliftFam (G₁ : Type u₁) (G₂ : Type u₂) : Bool → Type (max u₁ u₂) :=
  Bool.rec (motive := fun _ ↦ Type (max u₁ u₂)) (ULift.{u₂} G₁) (ULift.{u₁} G₂)

private instance instGroupUliftFam (b : Bool) : Group (uliftFam G₁ G₂ b) :=
  Bool.rec (motive := fun b ↦ Group (uliftFam G₁ G₂ b)) ULift.group ULift.group b

private abbrev uliftSpan (f₁ : H →* G₁) (f₂ : H →* G₂) : ∀ b : Bool, H →* uliftFam G₁ G₂ b :=
  Bool.rec (motive := fun b ↦ H →* uliftFam G₁ G₂ b)
    ((MulEquiv.ulift (α := G₁)).symm.toMonoidHom.comp f₁)
    ((MulEquiv.ulift (α := G₂)).symm.toMonoidHom.comp f₂)

private lemma uliftSpan_injective {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (b : Bool) :
    Function.Injective (uliftSpan f₁ f₂ b) := by
  cases b
  · exact (MulEquiv.ulift (α := G₁)).symm.injective.comp hf₁
  · exact (MulEquiv.ulift (α := G₂)).symm.injective.comp hf₂

/-- Factor intersection theorem for `Group.AmalgProd f₁ f₂` across arbitrary universes. -/
theorem inf_range_eq {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    (inl f₁ f₂).range ⊓ (inr f₁ f₂).range = ((inl f₁ f₂).comp f₁).range := by
  let e₁ : ULift.{u₂} G₁ ≃* G₁ := MulEquiv.ulift; let e₂ : ULift.{u₁} G₂ ≃* G₂ := MulEquiv.ulift
  have hsq : IsPushoutSquare.{max u₁ u₂} (e₁.symm.toMonoidHom.comp f₁) (e₂.symm.toMonoidHom.comp f₂)
      ((inl f₁ f₂).comp e₁.toMonoidHom) ((inr f₁ f₂).comp e₂.toMonoidHom) :=
    (isPushoutSquare_quotient_amalgamationRel.{max u₁ u₂} f₁ f₂).of_mulEquiv
      (e₀ := MulEquiv.refl H) (e₁ := e₁.symm) (e₂ := e₂.symm) (e := MulEquiv.refl _)
      rfl rfl (by ext; rfl) (by ext; rfl)
  have hinf := hsq.inf_range_eq_range_comp (e₁.symm.injective.comp hf₁) (e₂.symm.injective.comp hf₂)
  rw [show ((inl f₁ f₂).comp e₁.toMonoidHom).range = (inl f₁ f₂).range from le_antisymm
        (by rintro _ ⟨y, rfl⟩; exact ⟨y.down, rfl⟩) (by rintro _ ⟨y, rfl⟩; exact ⟨⟨y⟩, rfl⟩),
      show ((inr f₁ f₂).comp e₂.toMonoidHom).range = (inr f₁ f₂).range from le_antisymm
        (by rintro _ ⟨y, rfl⟩; exact ⟨y.down, rfl⟩) (by rintro _ ⟨y, rfl⟩; exact ⟨⟨y⟩, rfl⟩),
      show (((inl f₁ f₂).comp e₁.toMonoidHom).comp (e₁.symm.toMonoidHom.comp f₁)).range =
        ((inl f₁ f₂).comp f₁).range from by ext; simp [e₁]] at hinf
  exact hinf

end AmalgProd
end AmalgProd

namespace IsFinitelyPresented

/-- The free product `G ∗ H` of two finitely presented groups is finitely presented. -/
theorem coprod {G H : Type*} [Group G] [Group H]
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H] :
    Group.IsFinitelyPresented (G ∗ H) := inferInstance

/-- An HNN extension `HNNExtension G A B φ` of a finitely presented group `G` along an isomorphism
`φ : A ≃* B` of finitely generated subgroups is finitely presented. -/
theorem hnnExtension {G : Type*} [Group G] [Group.IsFinitelyPresented G]
    {A B : Subgroup G} (φ : A ≃* B) [hA : Group.FG A] :
    Group.IsFinitelyPresented (HNNExtension G A B φ) := by
  let π : G ∗ Multiplicative ℤ →* HNNExtension G A B φ :=
    Monoid.Coprod.lift HNNExtension.of (zpowersHom _ HNNExtension.t)
  have hπ_surj : Function.Surjective π := fun x ↦ by
    induction x using HNNExtension.induction_on with
    | of g => exact ⟨Monoid.Coprod.inl g, by simp [π]⟩
    | t => exact ⟨Monoid.Coprod.inr (Multiplicative.ofAdd 1), by simp [π, zpowersHom_apply]⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ * w₂, map_mul π w₁ w₂⟩
    | inv _ ih => obtain ⟨w, rfl⟩ := ih; exact ⟨w⁻¹, map_inv π w⟩
  obtain ⟨S, hScl, hSfin⟩ := Group.fg_iff.mp hA
  let t₀ : G ∗ Multiplicative ℤ := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  let rel : A → G ∗ Multiplicative ℤ := fun a ↦
    t₀ * Monoid.Coprod.inl (a : G) * t₀⁻¹ * (Monoid.Coprod.inl (φ a : G))⁻¹
  refine Group.IsFinitelyPresented.of_surjective π hπ_surj ⟨rel '' S, hSfin.image rel, ?_⟩
  set N := Subgroup.normalClosure (rel '' S)
  refine le_antisymm (Subgroup.normalClosure_le_normal fun _ ⟨a, _, ha⟩ ↦ by
    subst ha; change π (rel a) = 1
    simp [rel, π, t₀, zpowersHom_apply, HNNExtension.equiv_eq_conj (φ := φ) a]) ?_
  let q := QuotientGroup.mk' N
  have hrel_all : ∀ a : A, q t₀ * q (Monoid.Coprod.inl (a : G)) =
      q (Monoid.Coprod.inl (φ a : G)) * q t₀ := fun a ↦ by
    let L₁ := ((MulAut.conj (q t₀)).toMonoidHom.comp (q.comp Monoid.Coprod.inl)).comp A.subtype
    let L₂ := (q.comp Monoid.Coprod.inl).comp (B.subtype.comp φ.toMonoidHom)
    have ha : q t₀ * q (Monoid.Coprod.inl (a : G)) * (q t₀)⁻¹ = q (Monoid.Coprod.inl (φ a : G)) :=
      (show ⊤ ≤ L₁.eqLocus L₂ by
        rw [← hScl, Subgroup.closure_le]; intro s hs
        have h1 : q (rel s) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨s, hs, rfl⟩)
        exact mul_inv_eq_one.mp
          (by simpa [rel, L₁, L₂, MulAut.conj_apply, map_mul, map_inv] using h1))
        (Subgroup.mem_top a)
    rw [← ha]; group
  let ψ := HNNExtension.lift (q.comp Monoid.Coprod.inl) (q t₀) hrel_all
  have hψπ : ψ.comp π = q := Monoid.Coprod.hom_ext
    (by ext; simp [ψ, π]) (MonoidHom.ext_mint (by simp [ψ, π, t₀, zpowersHom_apply]))
  intro w hw; rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]
  change q w = 1; rw [← hψπ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]

/-- The binary amalgamated free product `Group.AmalgProd f₁ f₂` of finitely presented groups `G₁`
and `G₂` over a finitely generated group `H` is finitely presented. -/
theorem amalgProd {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂] [hH : Group.FG H]
    (f₁ : H →* G₁) (f₂ : H →* G₂) : Group.IsFinitelyPresented (AmalgProd f₁ f₂) := by
  obtain ⟨S, hScl, hSfin⟩ := Group.fg_iff.mp hH
  let rel : H → G₁ ∗ G₂ := fun h ↦ Monoid.Coprod.inl (f₁ h) * (Monoid.Coprod.inr (f₂ h))⁻¹
  refine Group.IsFinitelyPresented.quotient (amalgamationRel f₁ f₂)
    ⟨rel '' S, hSfin.image rel, le_antisymm
      (Subgroup.normalClosure_le_normal fun _ ⟨h, _, hh⟩ ↦ hh ▸ mul_inv_mem_amalgamationRel f₁ f₂ h)
      ?_⟩
  set N := Subgroup.normalClosure (rel '' S); let q := QuotientGroup.mk' N
  have hcomm : (q.comp Monoid.Coprod.inl).comp f₁ = (q.comp Monoid.Coprod.inr).comp f₂ := by
    ext h; exact (show ⊤ ≤ ((q.comp Monoid.Coprod.inl).comp f₁).eqLocus
        ((q.comp Monoid.Coprod.inr).comp f₂) by
      rw [← hScl, Subgroup.closure_le]; intro s hs
      have h1 : q (rel s) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨s, hs, rfl⟩)
      exact mul_inv_eq_one.mp (by simpa [rel, map_mul, map_inv] using h1)) (Subgroup.mem_top h)
  rw [← QuotientGroup.ker_mk' N]; change amalgamationRel f₁ f₂ ≤ q.ker
  rw [← Monoid.Coprod.hom_ext (Monoid.Coprod.lift_comp_inl (q.comp Monoid.Coprod.inl)
      (q.comp Monoid.Coprod.inr)) (Monoid.Coprod.lift_comp_inr _ _),
    amalgamationRel_le_ker_iff]
  exact hcomm

end IsFinitelyPresented
end Group

/-! ### 2. Alternating Normal Form & Subgroup-Intersection Formulas -/

namespace Group.AmalgProd
section AlternatingNormalForm
open Monoid.PushoutI
variable {G₁ : Type u₁} {G₂ : Type u₂} {H : Type*} [Group G₁] [Group G₂] [Group H]

/-- A list of elements of `G₁ ⊕ G₂` is alternating-reduced with respect to `(f₁, f₂)` if adjacent
entries lie in opposite factors and no entry lies in `f₁.range` or `f₂.range`. -/
def IsAlternatingReduced (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) : Prop :=
  l.IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) ∧ ∀ x ∈ l, Sum.elim (· ∉ f₁.range) (· ∉ f₂.range) x

/-- Definitional unfolding of `Group.AmalgProd.IsAlternatingReduced`. -/
lemma isAlternatingReduced_def (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    IsAlternatingReduced f₁ f₂ l = (l.IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) ∧
      ∀ x ∈ l, Sum.elim (· ∉ f₁.range) (· ∉ f₂.range) x) := rfl

@[simp, grind =]
lemma isAlternatingReduced_iff (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    IsAlternatingReduced f₁ f₂ l ↔ l.IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) ∧
      ∀ x ∈ l, Sum.elim (· ∉ f₁.range) (· ∉ f₂.range) x := Iff.rfl

/-- Product of a list of factor elements in `Group.AmalgProd f₁ f₂`. -/
def eval (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) : AmalgProd f₁ f₂ :=
  (l.map (Sum.elim (inl f₁ f₂) (inr f₁ f₂))).prod

/-- Definitional unfolding of `Group.AmalgProd.eval`. -/
lemma eval_def (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    eval f₁ f₂ l = (l.map (Sum.elim (inl f₁ f₂) (inr f₁ f₂))).prod := rfl

@[simp, grind =] lemma eval_nil (f₁ : H →* G₁) (f₂ : H →* G₂) : eval f₁ f₂ [] = 1 := rfl

@[simp, grind =]
lemma eval_cons (f₁ : H →* G₁) (f₂ : H →* G₂) (x : G₁ ⊕ G₂) (l : List (G₁ ⊕ G₂)) :
    eval f₁ f₂ (x :: l) = Sum.elim (inl f₁ f₂) (inr f₁ f₂) x * eval f₁ f₂ l := rfl

@[simp, grind =]
lemma eval_append (f₁ : H →* G₁) (f₂ : H →* G₂) (l₁ l₂ : List (G₁ ⊕ G₂)) :
    eval f₁ f₂ (l₁ ++ l₂) = eval f₁ f₂ l₁ * eval f₁ f₂ l₂ := by simp [eval_def]

private noncomputable def pushoutEquiv (f₁ : H →* G₁) (f₂ : H →* G₂) :
    Monoid.PushoutI (uliftSpan f₁ f₂) ≃* AmalgProd f₁ f₂ :=
  let toH : Monoid.PushoutI (uliftSpan f₁ f₂) →* AmalgProd f₁ f₂ := Monoid.PushoutI.lift
    (Bool.rec (motive := fun b ↦ uliftFam G₁ G₂ b →* AmalgProd f₁ f₂)
      ((inl f₁ f₂).comp (MulEquiv.ulift (α := G₁)).toMonoidHom)
      ((inr f₁ f₂).comp (MulEquiv.ulift (α := G₂)).toMonoidHom))
    ((inl f₁ f₂).comp f₁) (Bool.rec rfl (inl_comp f₁ f₂).symm)
  let invH : AmalgProd f₁ f₂ →* Monoid.PushoutI (uliftSpan f₁ f₂) := lift
    ((of (φ := uliftSpan f₁ f₂) false).comp (MulEquiv.ulift (α := G₁)).symm.toMonoidHom)
    ((of (φ := uliftSpan f₁ f₂) true).comp (MulEquiv.ulift (α := G₂)).symm.toMonoidHom)
    (by ext h; exact (of_apply_eq_base _ false h).trans (of_apply_eq_base _ true h).symm)
  { toFun := toH, invFun := invH, map_mul' := map_mul toH
    left_inv := DFunLike.congr_fun (hom_ext_nonempty (f := invH.comp toH) (g := MonoidHom.id _)
      fun b ↦ by cases b <;> ext x <;> rfl)
    right_inv := DFunLike.congr_fun (hom_ext (φ := toH.comp invH) (ψ := MonoidHom.id _)
      (by ext; rfl) (by ext; rfl)) }

private lemma map_ofCoprodI_word_prod {K : Type*} [Group K] {G : Bool → Type*} [∀ b, Group (G b)]
    {φ : ∀ b : Bool, H →* G b} (F : Monoid.PushoutI φ ≃* K) (w : Monoid.CoprodI.Word G) :
    F (ofCoprodI w.prod) = (w.toList.map fun p ↦ F (of p.1 p.2)).prod := by
  rw [Monoid.CoprodI.Word.prod, map_list_prod, map_list_prod, List.map_map, List.map_map]; rfl

/-- **Alternating-product normal form theorem**: when `f₁` and `f₂` are injective, the product of
any nonempty alternating-reduced list does not belong to `((inl f₁ f₂).comp f₁).range`. -/
theorem eval_not_mem_base_range {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {l : List (G₁ ⊕ G₂)} (hne : l ≠ []) (hred : IsAlternatingReduced f₁ f₂ l) :
    eval f₁ f₂ l ∉ ((inl f₁ f₂).comp f₁).range := by
  let φ := uliftSpan f₁ f₂
  let toSig : G₁ ⊕ G₂ → Σ b : Bool, uliftFam G₁ G₂ b :=
    Sum.elim (fun g₁ ↦ ⟨false, ⟨g₁⟩⟩) (fun g₂ ↦ ⟨true, ⟨g₂⟩⟩)
  let w : Monoid.CoprodI.Word (uliftFam G₁ G₂) :=
    { toList := l.map toSig
      ne_one := fun p hp h1 ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        cases x with
        | inl g =>
          exact hred.2 _ hx (by rw [show g = 1 from congrArg ULift.down h1]; exact one_mem _)
        | inr g =>
          exact hred.2 _ hx (by rw [show g = 1 from congrArg ULift.down h1]; exact one_mem _)
      chain_ne := List.isChain_map_of_isChain toSig
        (fun a b hab ↦ by cases a <;> cases b <;> simp_all [toSig]) hred.1 }
  have hw_red : Reduced φ w := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    cases x <;> rintro ⟨h, hh⟩ <;> exact hred.2 _ hx ⟨h, congrArg ULift.down hh⟩
  have hθ_eval : pushoutEquiv f₁ f₂ (ofCoprodI w.prod) = eval f₁ f₂ l := by
    rw [map_ofCoprodI_word_prod (pushoutEquiv f₁ f₂) w, eval_def]; simp only [w, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun x _ ↦ by cases x <;> rfl)
  rintro ⟨h, hh⟩
  have hbase : ofCoprodI w.prod ∈ (base φ).range := ⟨h, (pushoutEquiv f₁ f₂).injective (by
    rw [hθ_eval, ← hh, ← of_apply_eq_base φ false h]; rfl)⟩
  exact hne (List.map_eq_nil_iff.mp (congrArg Monoid.CoprodI.Word.toList
    (hw_red.eq_empty_of_mem_range (uliftSpan_injective hf₁ hf₂) hbase)))

/-- Every element of `Group.AmalgProd f₁ f₂` (with `f₁`, `f₂` injective) decomposes as a base
element `inl (f₁ h)` multiplied by the product of an alternating-reduced list. -/
theorem exists_base_mul_alternatingReduced {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (x : AmalgProd f₁ f₂) :
    ∃ (h : H) (l : List (G₁ ⊕ G₂)),
      IsAlternatingReduced f₁ f₂ l ∧ inl f₁ f₂ (f₁ h) * eval f₁ f₂ l = x := by
  classical
  let φ := uliftSpan f₁ f₂
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ (uliftSpan_injective hf₁ hf₂)
  let w : NormalWord d := (NormalWord.equiv (d := d)) ((pushoutEquiv f₁ f₂).symm x)
  have hw_prod : pushoutEquiv f₁ f₂ w.prod = x := by
    have hp : w.prod = (pushoutEquiv f₁ f₂).symm x := (NormalWord.equiv (d := d)).symm_apply_apply _
    rw [hp, MulEquiv.apply_symm_apply]
  let fromSig : (Σ b : Bool, uliftFam G₁ G₂ b) → G₁ ⊕ G₂ := fun ⟨b, y⟩ ↦
    match b, y with | false, y => Sum.inl y.down | true, y => Sum.inr y.down
  refine ⟨w.head, w.toList.map fromSig, ⟨List.isChain_map_of_isChain fromSig
      (fun ⟨b₁, _⟩ ⟨b₂, _⟩ hb ↦ by cases b₁ <;> cases b₂ <;> simp_all [fromSig]) w.chain_ne, ?_⟩,
    ?_⟩
  · intro u hu; obtain ⟨⟨b, y⟩, hmem, rfl⟩ := List.mem_map.mp hu
    have hyr : y ∉ (φ b).range := fun hrange ↦ w.ne_one ⟨b, y⟩ hmem <| congrArg Subtype.val <|
      (Prod.mk.inj ((d.compl b).injective (a₁ := (⟨y, hrange⟩, ⟨1, d.one_mem b⟩))
        (a₂ := (⟨1, one_mem _⟩, ⟨y, w.normalized b y hmem⟩)) (by simp))).1
    cases b <;> rintro ⟨h, hh⟩ <;> exact hyr ⟨h, ULift.ext hh⟩
  · rw [← hw_prod, NormalWord.prod, map_mul,
      map_ofCoprodI_word_prod (pushoutEquiv f₁ f₂) w.toWord, eval_def, List.map_map]
    refine congrArg₂ (· * ·) (by rw [← of_apply_eq_base φ false w.head]; rfl)
      (congrArg List.prod (List.map_congr_left fun ⟨b, _⟩ _ ↦ by cases b <;> rfl))

end AlternatingNormalForm
end Group.AmalgProd

section SubgroupFormulas

private lemma exists_isComplement_adapted {G : Type*} [Group G] (A D : Subgroup G) :
    ∃ (T : Set G) (hT : Subgroup.IsComplement (A : Set G) T),
      1 ∈ T ∧ ∀ x ∈ D, ((hT.equiv x).2 : G) ∈ D := by
  classical
  obtain ⟨T₀, hT₀, h1⟩ := A.exists_isComplement_right 1
  let hC : T₀ → G := fun t ↦ if h : t.val ≠ 1 ∧ ∃ a ∈ A, a * t.val ∈ D then h.2.choose else 1
  have hhA : ∀ t : T₀, hC t ∈ A := fun t ↦ by
    dsimp only [hC]; split_ifs with h
    · exact h.2.choose_spec.1
    · exact A.one_mem
  let rep : T₀ → G := fun t ↦ hC t * t.val
  have hT : Subgroup.IsComplement (A : Set G) (Set.range rep) := ⟨by
    rintro ⟨⟨a₁, ha₁⟩, ⟨_, t₁, rfl⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨_, t₂, rfl⟩⟩ heq
    have hinj := hT₀.injective (a₁ := (⟨a₁ * hC t₁, A.mul_mem ha₁ (hhA t₁)⟩, t₁))
      (a₂ := (⟨a₂ * hC t₂, A.mul_mem ha₂ (hhA t₂)⟩, t₂)) (by simpa [rep, mul_assoc] using heq)
    have ht : t₁ = t₂ := congrArg Prod.snd hinj; subst ht
    exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg (fun p ↦ (p.1 : G)) hinj))) rfl,
    fun g ↦ let p :=
        hT₀.equiv g; ⟨⟨⟨p.1.val * (hC p.2)⁻¹, A.mul_mem p.1.property (A.inv_mem (hhA p.2))⟩,
      ⟨rep p.2, p.2, rfl⟩⟩, by
      change p.1.val * (hC p.2)⁻¹ * (hC p.2 * p.2.val) = g
      simpa [mul_assoc] using hT₀.equiv_fst_mul_equiv_snd g⟩⟩
  refine ⟨Set.range rep, hT, ⟨⟨1, h1⟩, by simp [rep, hC]⟩, fun x hxD ↦ ?_⟩
  obtain ⟨t, ht⟩ := (hT.equiv x).2.property; rw [← ht]
  by_cases ht1 : t.val = 1
  · simp [rep, hC, ht1]
  · have hex : ∃ a ∈ A, a * t.val ∈ D :=
      ⟨(hT.equiv x).1.val * hC t, A.mul_mem (hT.equiv x).1.property (hhA t),
      by rwa [mul_assoc, show (hT.equiv x).1.val * (hC t * t.val) = x by
        simpa [rep, ← ht] using hT.equiv_fst_mul_equiv_snd x]⟩
    simpa [rep, hC, (⟨ht1, hex⟩ : t.val ≠ 1 ∧ _)] using hex.choose_spec.2

section PushoutJoin
open Monoid.PushoutI Monoid.CoprodI

private lemma pushoutI_inf_of_false_sup_of_le {H : Type*} {G : Bool → Type*}
    [Group H] [∀ b, Group (G b)] {φ : ∀ b : Bool, H →* G b} (hφ : ∀ b, Function.Injective (φ b))
    {H₀ : Subgroup H} {D : ∀ b : Bool, Subgroup (G b)}
    (hHD : ∀ b, H₀.map (φ b) ≤ D b) (hDinf : ∀ b, D b ⊓ (φ b).range ≤ H₀.map (φ b)) :
    (Monoid.PushoutI.of (φ := φ) false).range ⊓
      ((D false).map (Monoid.PushoutI.of false) ⊔ (D true).map (Monoid.PushoutI.of true)) =
      (D false).map (Monoid.PushoutI.of false) := by
  classical
  choose T hT h1T hTad using fun b : Bool ↦ exists_isComplement_adapted (φ b).range (D b)
  let d : NormalWord.Transversal φ := { injective := hφ, set := T, one_mem := h1T, compl := hT }
  let := Classical.decEq Bool; let := fun b ↦ Classical.decEq (G b)
  let W : Set (NormalWord d) := {w | w.head ∈ H₀ ∧ ∀ b g, ⟨b, g⟩ ∈ w.toList → g ∈ D b}
  have hact : ∀ (b : Bool) (a : G b), a ∈ D b →
      ∀ w ∈ W, (Monoid.PushoutI.of (φ := φ) b a : Monoid.PushoutI φ) • w ∈ W := by
    intro b a ha w ⟨hwH, hwL⟩
    rw [NormalWord.of_smul_eq_smul, NormalWord.summand_smul_def']; set p := NormalWord.equivPair b w
    have hp_head : p.head ∈ D b := by
      rw [show p.head = φ b w.head * (Word.equivPair b w.toWord).head from by
        change (Word.equivPair b (Monoid.CoprodI.of (φ b w.head) • w.toWord)).head = _
        rw [Word.equivPair_smul_same]]
      refine (D b).mul_mem (hHD b ⟨w.head, hwH, rfl⟩) ?_
      rw [Word.equivPair_head]; split_ifs with hc
      · rcases hc with ⟨hnil, hfst⟩
        exact hfst ▸ hwL (w.toList.head hnil).1 (w.toList.head hnil).2 (List.head_mem hnil)
      · exact (D b).one_mem
    have hap := (D b).mul_mem ha hp_head; have hsnd := hTad b (a * p.head) hap
    have hfst : ((d.compl b).equiv (a * p.head)).1.val ∈ H₀.map (φ b) :=
      hDinf b ⟨(eq_mul_inv_of_mul_eq ((d.compl b).equiv_fst_mul_equiv_snd _)) ▸
        (D b).mul_mem hap ((D b).inv_mem hsnd), ((d.compl b).equiv _).1.property⟩
    refine ⟨?_, fun j g hg ↦ ?_⟩
    · obtain ⟨h', hh', hh'eq⟩ := hfst
      change (MonoidHom.ofInjective (d.injective b)).symm _ ∈ H₀
      rwa [show (MonoidHom.ofInjective (d.injective b)).symm ((d.compl b).equiv (a * p.head)).1 = h'
        from d.injective b <| (congrArg Subtype.val
          ((MonoidHom.ofInjective (d.injective b)).apply_symm_apply _)).trans hh'eq.symm]
    · change ⟨j, g⟩ ∈ (NormalWord.rcons b { p with head := a * p.head }).toList at hg
      simp only [NormalWord.rcons, Word.equivPair_symm, Word.mem_rcons_iff] at hg
      rcases hg with htail | ⟨_, rfl, rfl⟩
      · have hmem : ⟨j, g⟩ ∈
            (Word.equivPair b (Monoid.CoprodI.of (φ b w.head) • w.toWord)).tail.toList := htail
        rw [Word.of_smul_def, ← Word.equivPair_symm, Equiv.apply_symm_apply] at hmem
        exact hwL j g (Word.mem_of_mem_equivPair_tail _ hmem)
      · exact hsnd
  let Stab : Subgroup (Monoid.PushoutI φ) :=
    { carrier := {x | ∀ w, w ∈ W ↔ x • w ∈ W}, one_mem' := fun _ ↦ by simp
      mul_mem' := fun {x y} hx hy w ↦ by rw [mul_smul, ← hx (y • w), ← hy w]
      inv_mem' := fun {x} hx w ↦ by simpa [smul_inv_smul] using (hx (x⁻¹ • w)).symm }
  have hD_le : ∀ b : Bool, (D b).map (Monoid.PushoutI.of b) ≤ Stab := fun b ↦ by
    rintro _ ⟨a, ha, rfl⟩ w
    exact ⟨hact b a ha w, fun hw ↦ by
      simpa [← mul_smul, ← map_mul] using hact b a⁻¹ ((D b).inv_mem ha) _ hw⟩
  refine le_antisymm ?_ (le_inf (Subgroup.map_le_range _ _) le_sup_left)
  rintro x ⟨⟨g₁, rfl⟩, hx⟩
  have hwW : (Monoid.PushoutI.of (φ := φ) false g₁ : Monoid.PushoutI φ) •
      (NormalWord.empty (d := d)) ∈ W :=
    ((sup_le (hD_le false) (hD_le true) hx) NormalWord.empty).mp
      ⟨H₀.one_mem, fun _ _ h ↦ by cases h⟩
  rw [NormalWord.of_smul_eq_smul, NormalWord.summand_smul_def'] at hwW
  have hp1 : (Word.equivPair false (NormalWord.empty (d := d)).toWord).head = 1 := by
    simp [Word.equivPair_head]
  have h1 : ((d.compl false).equiv g₁).1.val ∈ D false :=
    (congrArg Subtype.val ((MonoidHom.ofInjective (d.injective false)).apply_symm_apply _)) ▸
      hHD false ⟨_, by simpa [hp1, NormalWord.equivPair, NormalWord.rcons] using hwW.1, rfl⟩
  have h2 : ((d.compl false).equiv g₁).2.val ∈ D false := by
    by_cases hne : ((d.compl false).equiv g₁).2.val = 1
    · exact hne ▸ (D false).one_mem
    · refine hwW.2 false _ ?_; change ⟨false, _⟩ ∈ (NormalWord.rcons false _).toList
      simpa [NormalWord.rcons, Word.equivPair_symm, Word.mem_rcons_iff, NormalWord.equivPair, hp1]
        using Or.inr hne
  exact ⟨g₁, (d.compl false).equiv_fst_mul_equiv_snd g₁ ▸ (D false).mul_mem h1 h2, rfl⟩

/-- Left-factor intersection theorem for joins in `Group.AmalgProd f₁ f₂`: if `f₁` and `f₂` are
injective and `D₁ ≤ G₁`, `D₂ ≤ G₂` satisfy `H₀.map fᵢ ≤ Dᵢ` and `Dᵢ ⊓ fᵢ.range ≤ H₀.map fᵢ`, then
`inl.range ⊓ (D₁.map inl ⊔ D₂.map inr) = D₁.map inl`. -/
theorem Group.AmalgProd.inf_inl_range_sup_of_le {G₁ : Type u₁} {G₂ : Type u₂} {H : Type*}
    [Group G₁] [Group G₂] [Group H] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {H₀ : Subgroup H} {D₁ : Subgroup G₁} {D₂ : Subgroup G₂}
    (hH₁ : H₀.map f₁ ≤ D₁) (hD₁ : D₁ ⊓ f₁.range ≤ H₀.map f₁)
    (hH₂ : H₀.map f₂ ≤ D₂) (hD₂ : D₂ ⊓ f₂.range ≤ H₀.map f₂) :
    (inl f₁ f₂).range ⊓ (D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂)) = D₁.map (inl f₁ f₂) := by
  let φ := uliftSpan f₁ f₂
  let D : ∀ b : Bool, Subgroup (uliftFam G₁ G₂ b) := Bool.rec
    (motive := fun b ↦ Subgroup (uliftFam G₁ G₂ b))
    (D₁.map (MulEquiv.ulift (α := G₁)).symm.toMonoidHom)
    (D₂.map (MulEquiv.ulift (α := G₂)).symm.toMonoidHom)
  have hpush := congrArg (Subgroup.map (pushoutEquiv f₁ f₂).toMonoidHom) <|
    pushoutI_inf_of_false_sup_of_le (D := D) (uliftSpan_injective hf₁ hf₂)
      (Bool.rec (by rintro _ ⟨h, hh, rfl⟩; exact ⟨f₁ h, hH₁ ⟨h, hh, rfl⟩, rfl⟩)
        (by rintro _ ⟨h, hh, rfl⟩; exact ⟨f₂ h, hH₂ ⟨h, hh, rfl⟩, rfl⟩))
      (Bool.rec
        (by rintro _ ⟨⟨a, ha, rfl⟩, ⟨h, hh⟩⟩
            obtain ⟨h', hh', he⟩ := hD₁ ⟨ha, h, congrArg ULift.down hh⟩
            exact ⟨h', hh', ULift.ext he⟩)
        (by rintro _ ⟨⟨a, ha, rfl⟩, ⟨h, hh⟩⟩
            obtain ⟨h', hh', he⟩ := hD₂ ⟨ha, h, congrArg ULift.down hh⟩
            exact ⟨h', hh', ULift.ext he⟩))
  rw [Subgroup.map_inf_eq _ _ (pushoutEquiv f₁ f₂).toMonoidHom (pushoutEquiv f₁ f₂).injective,
    Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map, MonoidHom.map_range,
    show ((pushoutEquiv f₁ f₂).toMonoidHom.comp (Monoid.PushoutI.of (φ := φ) false)).range =
        (inl f₁ f₂).range from le_antisymm
      (by rintro _ ⟨y, rfl⟩; exact ⟨y.down, rfl⟩) (by rintro _ ⟨y, rfl⟩; exact ⟨⟨y⟩, rfl⟩),
    show (D false).map ((pushoutEquiv f₁ f₂).toMonoidHom.comp (Monoid.PushoutI.of false)) =
        D₁.map (inl f₁ f₂) from by
      ext x; exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a⟩, ⟨a, ha, rfl⟩, h⟩⟩,
    show (D true).map ((pushoutEquiv f₁ f₂).toMonoidHom.comp (Monoid.PushoutI.of true)) =
        D₂.map (inr f₁ f₂) from by
      ext x; exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a⟩, ⟨a, ha, rfl⟩, h⟩⟩]
    at hpush
  exact hpush

/-- General base-intersection lemma for joins in `Group.AmalgProd f₁ f₂`. -/
theorem Group.AmalgProd.inf_range_sup_of_le {G₁ : Type u₁} {G₂ : Type u₂} {H : Type*}
    [Group G₁] [Group G₂] [Group H] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {H₀ : Subgroup H} {D₁ : Subgroup G₁} {D₂ : Subgroup G₂}
    (hH₁ : H₀.map f₁ ≤ D₁) (hD₁ : D₁ ⊓ f₁.range ≤ H₀.map f₁)
    (hH₂ : H₀.map f₂ ≤ D₂) (hD₂ : D₂ ⊓ f₂.range ≤ H₀.map f₂) :
    ((inl f₁ f₂).comp f₁).range ⊓ (D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂)) =
      H₀.map ((inl f₁ f₂).comp f₁) := by
  have hle : ((inl f₁ f₂).comp f₁).range ≤ (inl f₁ f₂).range := by
    rintro _ ⟨h, rfl⟩; exact ⟨f₁ h, rfl⟩
  calc ((inl f₁ f₂).comp f₁).range ⊓ (D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂))
      = ((inl f₁ f₂).comp f₁).range ⊓
          ((inl f₁ f₂).range ⊓ (D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂))) := by
          rw [← inf_assoc, inf_eq_left.mpr hle]
    _ = (f₁.range ⊓ D₁).map (inl f₁ f₂) := by
          rw [inf_inl_range_sup_of_le hf₁ hf₂ hH₁ hD₁ hH₂ hD₂, ← MonoidHom.map_range,
            Subgroup.map_inf_eq _ _ _ (inl_injective hf₁ hf₂)]
    _ = H₀.map ((inl f₁ f₂).comp f₁) := by
          rw [inf_comm, le_antisymm hD₁ (le_inf hH₁ (Subgroup.map_le_range _ _)), Subgroup.map_map]

end PushoutJoin

section HNNFormulas
open HNNExtension

private lemma injective_amalgProd_hnn_self {G K : Type*} [Group G] [Group K]
    (L : Subgroup K) {ι : G →* K} (hι : Function.Injective ι) :
    let N : Subgroup G := L.comap ι
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := of.comp ι
    let t : HNNExtension K L L (MulEquiv.refl L) := HNNExtension.t (φ := MulEquiv.refl L)
    let j₂ : G →* HNNExtension K L L (MulEquiv.refl L) := (MulAut.conj t⁻¹).toMonoidHom.comp j₁
    have hcomm : j₁.comp N.subtype = j₂.comp N.subtype := by
      ext ⟨g, hg⟩
      simpa [j₁, j₂, MulAut.conj_apply] using equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι g, hg⟩
    Function.Injective (Group.AmalgProd.lift j₁ j₂ hcomm) := by
  intro N j₁ t j₂ hcomm
  let Φ := Group.AmalgProd.lift j₁ j₂ hcomm
  have hj₁ : Function.Injective j₁ := (of_injective (φ := MulEquiv.refl L)).comp hι
  have hstep : ∀ (k : ℕ) (ls : List (G ⊕ G)) (g : G), ls.length < k →
      Group.AmalgProd.IsAlternatingReduced N.subtype N.subtype (Sum.inr g :: ls) →
      ∃ w' : NormalWord.ReducedWord K L L, w'.head = 1 ∧ w'.toList ≠ [] ∧
        w'.prod (MulEquiv.refl L) =
          Φ (Group.AmalgProd.eval N.subtype N.subtype (Sum.inr g :: ls)) := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro ls g hlen hr
      have hgL : ι g ∉ L := fun hL ↦ hr.2 (Sum.inr g) (by simp) ⟨⟨g, hL⟩, rfl⟩
      match ls with
      | [] =>
        refine ⟨{ head := 1, toList := [(-1, ι g), (1, 1)],
                  chain := List.isChain_cons_cons.mpr ⟨fun h ↦ (hgL h).elim,
                    List.isChain_singleton _⟩ },
          rfl, by simp, by simp [NormalWord.ReducedWord.prod, Φ, j₁, j₂, t, mul_assoc]⟩
      | Sum.inr _ :: _ => exact False.elim ((List.isChain_cons_cons.mp hr.1).1 (by simp))
      | Sum.inl g' :: [] =>
        refine ⟨{ head := 1, toList := [(-1, ι g), (1, ι g')],
                  chain := List.isChain_cons_cons.mpr ⟨fun h ↦ (hgL h).elim,
                    List.isChain_singleton _⟩ },
          rfl, by simp, by simp [NormalWord.ReducedWord.prod, Φ, j₁, j₂, t, mul_assoc]⟩
      | Sum.inl _ :: Sum.inl _ :: _ =>
        exact False.elim ((List.isChain_cons_cons.mp (List.isChain_cons.mp hr.1).2).1 (by simp))
      | Sum.inl g' :: Sum.inr g'' :: rest =>
        have hg'L : ι g' ∉ L := fun hL ↦ hr.2 (Sum.inl g') (by simp) ⟨⟨g', hL⟩, rfl⟩
        obtain ⟨w', hw'h, -, hw'p⟩ := ih rest g'' (by simp at hlen; omega)
          ⟨(List.isChain_cons.mp (List.isChain_cons.mp hr.1).2).2,
            fun u hu ↦ hr.2 u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))⟩
        refine ⟨{ head := 1, toList := (-1, ι g) :: (1, ι g') :: w'.toList,
                  chain := List.isChain_cons_cons.mpr ⟨fun h ↦ (hgL h).elim,
                    List.isChain_cons.mpr ⟨fun _ _ h ↦ (hg'L h).elim, w'.chain⟩⟩ },
          rfl, by simp, ?_⟩
        simp only [NormalWord.ReducedWord.prod, hw'h, map_one, one_mul] at hw'p
        simp only [NormalWord.ReducedWord.prod, map_one, one_mul, List.map_cons, List.prod_cons,
          Units.val_neg, Units.val_one, zpow_neg, zpow_one, Group.AmalgProd.eval_cons,
          Sum.elim_inr, Sum.elim_inl, map_mul, Φ, Group.AmalgProd.lift_inr,
          Group.AmalgProd.lift_inl]
        rw [hw'p]; simp [Group.AmalgProd.eval_cons, Φ, j₁, j₂, t, mul_assoc]
  rw [injective_iff_map_eq_one]; intro w hw
  obtain ⟨n, l, hred, rfl⟩ :=
    Group.AmalgProd.exists_base_mul_alternatingReduced N.subtype_injective N.subtype_injective w
  rcases hl : l with _ | ⟨x, rest⟩
  · have hn1 : (n : G) = 1 := hj₁ (by simpa [Φ, hl] using hw); simp [hn1]
  · exfalso; have hred1 := hl ▸ hred
    have heval : Φ (Group.AmalgProd.eval N.subtype N.subtype (x :: rest)) = (j₁ n)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [Φ, hl, map_mul] using hw)
    cases x with
    | inr g =>
      obtain ⟨w', -, hw'ne, hw'p⟩ := hstep (rest.length + 1) rest g (Nat.lt_succ_self _) hred1
      exact hw'ne (ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl L) w'
        ⟨(ι n)⁻¹, by rw [hw'p, heval, map_inv]; rfl⟩)
    | inl g =>
      rcases rest with _ | ⟨y, rest'⟩
      · have h1 : j₁ (n.val * g) = 1 := by simpa [Φ, hl, map_mul] using hw
        exact hred1.2 (Sum.inl g) (by simp) ⟨⟨g,
          (eq_inv_of_mul_eq_one_right (hj₁ (h1.trans
              (map_one j₁).symm))) ▸ N.inv_mem n.property⟩, rfl⟩
      · cases y with
        | inl _ => exact (List.isChain_cons_cons.mp hred1.1).1 (by simp)
        | inr g' =>
          obtain ⟨w', hw'h, hw'ne, hw'p⟩ := hstep (rest'.length + 1) rest' g' (Nat.lt_succ_self _)
            ⟨(List.isChain_cons.mp hred1.1).2, fun u hu ↦ hred1.2 u (List.mem_cons_of_mem _ hu)⟩
          let w'' : NormalWord.ReducedWord K L L :=
            { head := ι g, toList := w'.toList, chain := w'.chain }
          refine hw'ne (ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl L) w''
            ⟨(ι n)⁻¹, ?_⟩)
          simp only [NormalWord.ReducedWord.prod, hw'h, map_one, one_mul] at hw'p
          have hmul : w''.prod (MulEquiv.refl L) = (j₁ n)⁻¹ := by
            rw [← heval]; simp only [w'', NormalWord.ReducedWord.prod, Group.AmalgProd.eval_cons,
              Sum.elim_inl, map_mul, Φ, Group.AmalgProd.lift_inl]; rw [hw'p]
            simp [Group.AmalgProd.eval_cons, Φ, j₁]
          rw [hmul, map_inv]; rfl

/-- In `HNNExtension K L L (MulEquiv.refl L)`, `(of.comp ι).range` intersects its `t⁻¹`-conjugate
in `(L.comap ι).map (of.comp ι)`. -/
theorem HNNExtension.of_range_inf_conj_of_range {G K : Type*} [Group G] [Group K]
    (L : Subgroup K) (ι : G →* K) :
    ((of (φ := MulEquiv.refl L)).comp ι).range ⊓
      (((of (φ := MulEquiv.refl L)).comp ι).range.map
        (MulAut.conj (t (φ := MulEquiv.refl L))⁻¹).toMonoidHom) =
      (L.comap ι).map ((of (φ := MulEquiv.refl L)).comp ι) := by
  let φ := MulEquiv.refl L; let j : G →* HNNExtension K L L φ := (of (φ := φ)).comp ι
  refine le_antisymm ?_ (by rintro _ ⟨g, hgL, rfl⟩; exact ⟨⟨g, rfl⟩, j g, ⟨g, rfl⟩, by
    simpa [j, φ, MulAut.conj_apply] using (equiv_symm_eq_conj (φ := φ) ⟨ι g, hgL⟩).symm⟩)
  rintro x ⟨⟨g', hg'⟩, _, ⟨g, rfl⟩, rfl⟩
  have hgL : ι g ∈ L := inv_t_mul_of_mul_t_mem_range_iff.mp ⟨ι g', by simpa [j] using hg'⟩
  exact ⟨g, hgL, by simpa [j, φ, MulAut.conj_apply] using equiv_symm_eq_conj (φ := φ) ⟨ι g, hgL⟩⟩

/-- In `HNNExtension K L L (MulEquiv.refl L)` with `ι` injective and `L.comap ι ≤ H₀`, the join of
the `t⁻¹`-conjugate of `(of.comp ι).range` with `H₀.map (of.comp ι)` intersects
`(of.comp ι).range` precisely in `H₀.map (of.comp ι)`. -/
theorem HNNExtension.inf_of_range_sup_conj_of_range {G K : Type*} [Group G] [Group K]
    (L : Subgroup K) {ι : G →* K} (hι : Function.Injective ι) {H₀ : Subgroup G}
    (hLH : L.comap ι ≤ H₀) :
    ((of (φ := MulEquiv.refl L)).comp ι).range ⊓
      (((of (φ := MulEquiv.refl L)).comp ι).range.map
        (MulAut.conj (t (φ := MulEquiv.refl L))⁻¹).toMonoidHom ⊔
        H₀.map ((of (φ := MulEquiv.refl L)).comp ι)) =
      H₀.map ((of (φ := MulEquiv.refl L)).comp ι) := by
  let N := L.comap ι; let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := of.comp ι
  let t : HNNExtension K L L (MulEquiv.refl L) := HNNExtension.t (φ := MulEquiv.refl L)
  let j₂ : G →* HNNExtension K L L (MulEquiv.refl L) := (MulAut.conj t⁻¹).toMonoidHom.comp j₁
  have hcomm : j₁.comp N.subtype = j₂.comp N.subtype := by
    ext ⟨g, hg⟩
    simpa [j₁, j₂, MulAut.conj_apply] using equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι g, hg⟩
  let Φ := Group.AmalgProd.lift j₁ j₂ hcomm
  have hmap := congrArg (Subgroup.map Φ) <|
    Group.AmalgProd.inf_inl_range_sup_of_le N.subtype_injective N.subtype_injective
      (H₀ := ⊤) (D₁ := H₀) (D₂ := ⊤) (by rintro _ ⟨n, -, rfl⟩; exact hLH n.property)
      (by rintro _ ⟨-, n, rfl⟩; exact ⟨n, trivial, rfl⟩)
      (fun _ _ ↦ trivial) (by rintro _ ⟨-, n, rfl⟩; exact ⟨n, trivial, rfl⟩)
  rw [Subgroup.map_inf_eq _ _ Φ (injective_amalgProd_hnn_self L hι), Subgroup.map_sup,
    Subgroup.map_map, Subgroup.map_map, MonoidHom.map_range,
    show Φ.comp (Group.AmalgProd.inl N.subtype N.subtype) = j₁ from by ext; simp [Φ],
    show Φ.comp (Group.AmalgProd.inr N.subtype N.subtype) = j₂ from by ext; simp [Φ],
    Subgroup.map_top, MonoidHom.range_comp (MulAut.conj t⁻¹).toMonoidHom j₁] at hmap
  simpa only [sup_comm] using hmap

/-- **Intersection formula** in the amalgamated free product of two HNN extensions over `G`. -/
theorem Group.AmalgProd.inf_range_conj_mul_hnn {G M₁ M₂ : Type*} [Group G] [Group M₁] [Group M₂]
    (L₁ : Subgroup M₁) (L₂ : Subgroup M₂) {ι₁ : G →* M₁} {ι₂ : G →* M₂}
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂) :
    let j₁ : G →* HNNExtension M₁ L₁ L₁ (MulEquiv.refl L₁) := of.comp ι₁
    let j₂ : G →* HNNExtension M₂ L₂ L₂ (MulEquiv.refl L₂) := of.comp ι₂
    let ιG : G →* AmalgProd j₁ j₂ := (inl j₁ j₂).comp j₁
    let τ₁ : AmalgProd j₁ j₂ := inl j₁ j₂ t
    let τ₂ : AmalgProd j₁ j₂ := inr j₁ j₂ t
    ιG.range ⊓ (ιG.range.map (MulAut.conj (τ₁ * τ₂)⁻¹).toMonoidHom) =
      (L₁.comap ι₁ ⊓ L₂.comap ι₂).map ιG := by
  intro j₁ j₂ ιG τ₁ τ₂
  have hj₁ : Function.Injective j₁ := (of_injective (φ := MulEquiv.refl L₁)).comp hι₁
  have hj₂ : Function.Injective j₂ := (of_injective (φ := MulEquiv.refl L₂)).comp hι₂
  refine le_antisymm ?_ ?_
  · rintro x ⟨⟨g', hg'⟩, _, ⟨g, rfl⟩, rfl⟩
    let y : AmalgProd j₁ j₂ := τ₁⁻¹ * ιG g * τ₁
    have hy_eq₂ : y = τ₂ * ιG g' * τ₂⁻¹ := by
      have hc : τ₂⁻¹ * y * τ₂ = ιG g' := by simpa [y, MulAut.conj_apply, mul_assoc] using hg'.symm
      rw [← hc]; group
    obtain ⟨g₀, hg₀⟩ : y ∈ ιG.range := (inf_range_eq hj₁ hj₂) ▸
      ⟨⟨t⁻¹ * j₁ g * t, by simp [y, τ₁, ιG]⟩,
       ⟨t * j₂ g' * t⁻¹, by rw [hy_eq₂]; simp [τ₂, ιG, inl_apply_eq_inr]⟩⟩
    have ht₁_eq : (t (φ := MulEquiv.refl L₁))⁻¹ * j₁ g * t = j₁ g₀ :=
      inl_injective hj₁ hj₂ (by simpa [y, τ₁, ιG] using hg₀.symm)
    have hgL₁ : ι₁ g ∈ L₁ := inv_t_mul_of_mul_t_mem_range_iff.mp ⟨ι₁ g₀, ht₁_eq.symm⟩
    have hy_eq : y = ιG g := by
      rw [← hg₀, ← hj₁ ((equiv_symm_eq_conj (φ := MulEquiv.refl L₁) ⟨ι₁ g, hgL₁⟩).trans ht₁_eq)]
    have ht₂_eq : (t (φ := MulEquiv.refl L₂)) * j₂ g' * t⁻¹ = j₂ g :=
      inr_injective hj₁ hj₂ (by simpa [τ₂, ιG, inl_apply_eq_inr] using hy_eq₂.symm.trans hy_eq)
    have hg'L₂ : ι₂ g' ∈ L₂ := t_mul_of_mul_inv_t_mem_range_iff.mp ⟨ι₂ g, ht₂_eq.symm⟩
    exact ⟨g', ⟨hj₂ ((equiv_eq_conj (φ := MulEquiv.refl L₂) ⟨ι₂ g', hg'L₂⟩).trans ht₂_eq) ▸ hgL₁,
      hg'L₂⟩, hg'⟩
  · rintro _ ⟨g, ⟨hg₁, hg₂⟩, rfl⟩; refine ⟨⟨g, rfl⟩, ιG g, ⟨g, rfl⟩, ?_⟩
    have h₁ : τ₁⁻¹ * ιG g * τ₁ = ιG g := by
      simpa [τ₁, ιG, j₁] using congrArg (inl j₁ j₂)
        (equiv_symm_eq_conj (φ := MulEquiv.refl L₁) ⟨ι₁ g, hg₁⟩).symm
    have h₂ : τ₂⁻¹ * ιG g * τ₂ = ιG g := by
      simpa [τ₂, ιG, j₂, inl_apply_eq_inr] using congrArg (inr j₁ j₂)
        (equiv_symm_eq_conj (φ := MulEquiv.refl L₂) ⟨ι₂ g, hg₂⟩).symm
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, inv_inv]
    calc τ₂⁻¹ * τ₁⁻¹ * ιG g * (τ₁ * τ₂) = τ₂⁻¹ * (τ₁⁻¹ * ιG g * τ₁) * τ₂ := by group
      _ = ιG g := by rw [h₁, h₂]

/-- **Join formula** in the amalgamated free product of two HNN extensions over `G`. -/
theorem Group.AmalgProd.inf_range_sup_conj_hnn {G M₁ M₂ : Type*} [Group G] [Group M₁] [Group M₂]
    (L₁ : Subgroup M₁) (L₂ : Subgroup M₂) {ι₁ : G →* M₁} {ι₂ : G →* M₂}
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂) :
    let j₁ : G →* HNNExtension M₁ L₁ L₁ (MulEquiv.refl L₁) := of.comp ι₁
    let j₂ : G →* HNNExtension M₂ L₂ L₂ (MulEquiv.refl L₂) := of.comp ι₂
    let ιG : G →* AmalgProd j₁ j₂ := (inl j₁ j₂).comp j₁
    let τ₁ : AmalgProd j₁ j₂ := inl j₁ j₂ t
    let τ₂ : AmalgProd j₁ j₂ := inr j₁ j₂ t
    ιG.range ⊓ (ιG.range.map (MulAut.conj τ₁⁻¹).toMonoidHom ⊔
        ιG.range.map (MulAut.conj τ₂⁻¹).toMonoidHom) = (L₁.comap ι₁ ⊔ L₂.comap ι₂).map ιG := by
  intro j₁ j₂ ιG τ₁ τ₂
  have hj₁ : Function.Injective j₁ := (of_injective (φ := MulEquiv.refl L₁)).comp hι₁
  have hj₂ : Function.Injective j₂ := (of_injective (φ := MulEquiv.refl L₂)).comp hι₂
  let H₀ : Subgroup G := L₁.comap ι₁ ⊔ L₂.comap ι₂
  let D₁ := j₁.range.map (MulAut.conj (t (φ := MulEquiv.refl L₁))⁻¹).toMonoidHom ⊔ H₀.map j₁
  let D₂ := j₂.range.map (MulAut.conj (t (φ := MulEquiv.refl L₂))⁻¹).toMonoidHom ⊔ H₀.map j₂
  refine le_antisymm ((inf_le_inf_left _ (sup_le ?_ ?_)).trans (inf_range_sup_of_le hj₁ hj₂
    le_sup_right (inf_comm (a := D₁) (b := j₁.range) ▸
      (inf_of_range_sup_conj_of_range L₁ hι₁ le_sup_left).le)
    le_sup_right (inf_comm (a := D₂) (b := j₂.range) ▸
      (inf_of_range_sup_conj_of_range L₂ hι₂ le_sup_right).le)).le) ?_
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact Subgroup.mem_sup_left ⟨t⁻¹ * j₁ g * t, Subgroup.mem_sup_left ⟨j₁ g, ⟨g, rfl⟩, rfl⟩,
      by simp [τ₁, ιG]⟩
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact Subgroup.mem_sup_right ⟨t⁻¹ * j₂ g * t, Subgroup.mem_sup_left ⟨j₂ g, ⟨g, rfl⟩, rfl⟩,
      by simp [τ₂, ιG, inl_apply_eq_inr]⟩
  · rw [Subgroup.map_sup]; refine sup_le ?_ ?_
    · rintro _ ⟨g, hg₁, rfl⟩; refine ⟨⟨g, rfl⟩, Subgroup.mem_sup_left ⟨ιG g, ⟨g, rfl⟩, ?_⟩⟩
      simpa [τ₁, ιG, j₁, MulAut.conj_apply] using congrArg (inl j₁ j₂)
        (equiv_symm_eq_conj (φ := MulEquiv.refl L₁) ⟨ι₁ g, hg₁⟩).symm
    · rintro _ ⟨g, hg₂, rfl⟩; refine ⟨⟨g, rfl⟩, Subgroup.mem_sup_right ⟨ιG g, ⟨g, rfl⟩, ?_⟩⟩
      simpa [τ₂, ιG, j₂, MulAut.conj_apply, inl_apply_eq_inr] using congrArg (inr j₁ j₂)
        (equiv_symm_eq_conj (φ := MulEquiv.refl L₂) ⟨ι₂ g, hg₂⟩).symm

/-- **Automorphism-orbit formula** in the amalgamated free product of `G ⋊[zpowersHom _ θ] ℤ` and
`HNNExtension M L L (MulEquiv.refl L)` over `G`. -/
theorem Group.AmalgProd.inf_range_sup_zpowers_conj_hnn {G M : Type*} [Group G] [Group M]
    (L : Subgroup M) {ι : G →* M} (hι : Function.Injective ι) (θ : MulAut G) :
    let φ : Multiplicative ℤ →* MulAut G := zpowersHom (MulAut G) θ
    let f₁ : G →* G ⋊[φ] Multiplicative ℤ := SemidirectProduct.inl
    let f₂ : G →* HNNExtension M L L (MulEquiv.refl L) := of.comp ι
    let ιG : G →* AmalgProd f₁ f₂ := (inl f₁ f₂).comp f₁
    let s : AmalgProd f₁ f₂ := inl f₁ f₂ (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    let τ : AmalgProd f₁ f₂ := inr f₁ f₂ t
    ιG.range ⊓ (ιG.range.map (MulAut.conj τ⁻¹).toMonoidHom ⊔ Subgroup.zpowers s) =
      (⨆ k : ℤ, (L.comap ι).map (θ ^ k).toMonoidHom).map ιG := by
  intro φ f₁ f₂ ιG s τ
  have hf₂ : Function.Injective f₂ := (of_injective (φ := MulEquiv.refl L)).comp hι
  let H₀ : Subgroup G := ⨆ k : ℤ, (L.comap ι).map (θ ^ k).toMonoidHom
  have hH₀_inv : ∀ (m : Multiplicative ℤ) (h : G), h ∈ H₀ → φ m h ∈ H₀ := fun m h hh ↦ by
    have hm : φ m = θ ^ Multiplicative.toAdd m := by
      change zpowersHom (MulAut G) θ (Multiplicative.ofAdd (Multiplicative.toAdd m)) = _; simp
    rw [hm]; refine (iSup_le fun k ↦ ?_ : H₀ ≤ H₀.comap (θ ^ Multiplicative.toAdd m).toMonoidHom) hh
    rintro _ ⟨g, hg, rfl⟩; change (θ ^ Multiplicative.toAdd m) ((θ ^ k) g) ∈ H₀
    rw [← MulAut.mul_apply, ← zpow_add]
    exact Subgroup.mem_iSup_of_mem (Multiplicative.toAdd m + k) ⟨g, hg, rfl⟩
  let D₁ : Subgroup (G ⋊[φ] Multiplicative ℤ) :=
    { carrier := {x | x.left ∈ H₀}, one_mem' := H₀.one_mem
      mul_mem' := fun {x y} hx hy ↦ H₀.mul_mem hx (hH₀_inv x.right y.left hy)
      inv_mem' := fun {x} hx ↦ hH₀_inv x.right⁻¹ x.left⁻¹ (H₀.inv_mem hx) }
  let D₂ := f₂.range.map (MulAut.conj (t (φ := MulEquiv.refl L))⁻¹).toMonoidHom ⊔ H₀.map f₂
  have hLH₀ : L.comap ι ≤ H₀ := fun g hg ↦ Subgroup.mem_iSup_of_mem (0 : ℤ)
    (⟨g, hg, by simp⟩ : g ∈ (L.comap ι).map (θ ^ (0 : ℤ)).toMonoidHom)
  refine le_antisymm ((inf_le_inf_left _ (sup_le ?_ ?_)).trans
    (inf_range_sup_of_le SemidirectProduct.inl_injective hf₂ (D₁ := D₁)
      (by rintro _ ⟨h, hh, rfl⟩; exact hh) (by rintro _ ⟨hx, g, rfl⟩; exact ⟨g, hx, rfl⟩)
      le_sup_right (inf_comm (a := D₂) (b := f₂.range) ▸
        (inf_of_range_sup_conj_of_range L hι hLH₀).le)).le) ?_
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact Subgroup.mem_sup_right ⟨t⁻¹ * f₂ g * t, Subgroup.mem_sup_left ⟨f₂ g, ⟨g, rfl⟩, rfl⟩,
      by simp [τ, ιG, f₁, inl_apply_eq_inr]⟩
  · rw [Subgroup.zpowers_le]
    exact Subgroup.mem_sup_left ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), H₀.one_mem, rfl⟩
  · refine le_inf (Subgroup.map_le_range _ _) ?_; rw [Subgroup.map_iSup]; refine iSup_le fun k ↦ ?_
    rintro _ ⟨_, ⟨g, hgL, rfl⟩, rfl⟩
    have hg_conj : ιG g ∈ ιG.range.map (MulAut.conj τ⁻¹).toMonoidHom := ⟨ιG g, ⟨g, rfl⟩, by
      simpa [τ, ιG, f₂, MulAut.conj_apply, inl_apply_eq_inr] using congrArg (inr f₁ f₂)
        (equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι g, hgL⟩).symm⟩
    have hsk : s ^ k * ιG g * (s ^ k)⁻¹ = ιG ((θ ^ k) g) := by
      have hinr : (SemidirectProduct.inr (N := G) (G := Multiplicative ℤ) (φ := φ)
          (Multiplicative.ofAdd 1)) ^ k = SemidirectProduct.inr (Multiplicative.ofAdd k) := by
        rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      have haut : (SemidirectProduct.inr (Multiplicative.ofAdd k) : G ⋊[φ] Multiplicative ℤ) *
          f₁ g * (SemidirectProduct.inr (Multiplicative.ofAdd k))⁻¹ = f₁ ((θ ^ k) g) := by
        simpa [f₁, φ, map_inv] using
          (SemidirectProduct.inl_aut (φ := φ) (Multiplicative.ofAdd k) g).symm
      simpa [s, ιG, ← hinr, map_mul, map_inv, map_zpow] using congrArg (inl f₁ f₂) haut
    change ιG ((θ ^ k) g) ∈ _; rw [← hsk]
    exact mul_mem (mul_mem (Subgroup.mem_sup_right ⟨k, rfl⟩) (Subgroup.mem_sup_left hg_conj))
      (inv_mem (Subgroup.mem_sup_right ⟨k, rfl⟩))

end HNNFormulas
end SubgroupFormulas

/-! ### 3. Benign Subgroups (`Subgroup.IsBenign`) & Closure Properties -/

namespace Subgroup

section BenignDef

/-- A subgroup `H` of a group `G : Type u` is **benign** if `G` embeds into a finitely presented
group `K : Type u` containing a finitely generated subgroup `L` such that `ι(G) ∩ L = ι(H)`. -/
def IsBenign {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K)
    (ι : G →* K) (L : Subgroup K), Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι

/-- Definitional unfolding of `Subgroup.IsBenign`. -/
lemma isBenign_def {G : Type u} [Group G] (H : Subgroup G) :
    H.IsBenign = (∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (ι : G →* K) (L : Subgroup K),
      Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι) := rfl

/-- Characterization of `Subgroup.IsBenign`. -/
@[simp, grind =]
lemma isBenign_iff {G : Type u} [Group G] (H : Subgroup G) :
    H.IsBenign ↔ ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (ι : G →* K) (L : Subgroup K),
      Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι := Iff.rfl

private lemma map_range_inf_eq {G K K' : Type*} [Group G] [Group K] [Group K']
    {ι : G →* K} {H : Subgroup G} {L : Subgroup K} (e : K ≃* K') (hEq : ι.range ⊓ L = H.map ι) :
    (e.toMonoidHom.comp ι).range ⊓ L.map e.toMonoidHom = H.map (e.toMonoidHom.comp ι) := by
  rw [← MonoidHom.map_range, ← Subgroup.map_inf_eq ι.range L e.toMonoidHom e.injective, hEq,
    Subgroup.map_map]

/-- Universe-lowering characterization of `Subgroup.IsBenign`. -/
theorem isBenign_iff_type0 {G : Type u} [Group G] {H : Subgroup G} :
    H.IsBenign ↔ ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (ι : G →* K) (L : Subgroup K), Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι := by
  constructor
  · rintro ⟨K, _, _, ι, L, hι, hL, hEq⟩
    obtain ⟨n, s, hsfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := K)
    have : Finite s := hsfin.to_subtype
    exact ⟨PresentedGroup s, inferInstance, inferInstance, e.toMonoidHom.comp ι,
      L.map e.toMonoidHom, e.injective.comp hι, inferInstance, map_range_inf_eq e hEq⟩
  · rintro ⟨K, _, _, ι, L, hι, hL, hEq⟩
    let e : K ≃* ULift.{u} K := MulEquiv.ulift.symm
    have : Group.IsFinitelyPresented (ULift.{u} K) := Group.IsFinitelyPresented.equiv e
    exact ⟨ULift.{u} K, inferInstance, inferInstance, e.toMonoidHom.comp ι,
      L.map e.toMonoidHom, e.injective.comp hι, inferInstance, map_range_inf_eq e hEq⟩

private lemma comap_eq_of_range_inf_eq_map {G K : Type*} [Group G] [Group K]
    {ι : G →* K} (hι : Function.Injective ι) {H : Subgroup G} {L : Subgroup K}
    (hEq : ι.range ⊓ L = H.map ι) : L.comap ι = H := by
  ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ (hEq.ge ⟨g, hg, rfl⟩).2⟩
  obtain ⟨g', hg', hgg'⟩ : ι g ∈ H.map ι := hEq ▸ ⟨⟨g, rfl⟩, hg⟩; exact hι hgg' ▸ hg'

private lemma fg_sup {G : Type*} [Group G] {H K : Subgroup G}
    (hH : Group.FG H) (hK : Group.FG K) : Group.FG ↥(H ⊔ K) := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp hH; obtain ⟨T, hT⟩ := Subgroup.isMulFG_iff.mp hK
  exact Subgroup.isMulFG_iff.mpr ⟨S ∪ T, by rw [Finset.coe_union, Subgroup.closure_union, hS, hT]⟩

end BenignDef

section BenignClosure

/-- Every finitely generated subgroup of a finitely presented group is benign. -/
theorem IsBenign.of_fg {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {H : Subgroup G} [Group.FG H] : H.IsBenign :=
  ⟨G, inferInstance, inferInstance, MonoidHom.id G, H, Function.injective_id, ‹_›, by
    rw [MonoidHom.range_eq_top.mpr Function.surjective_id, top_inf_eq, Subgroup.map_id]⟩

/-- The trivial subgroup of a finitely presented group is benign. -/
theorem IsBenign.bot {G : Type u} [Group G] [Group.IsFinitelyPresented G] :
    (⊥ : Subgroup G).IsBenign := IsBenign.of_fg

/-- The full subgroup `⊤` of a finitely presented group is benign. -/
theorem IsBenign.top {G : Type u} [Group G] [Group.IsFinitelyPresented G] :
    (⊤ : Subgroup G).IsBenign := IsBenign.of_fg

private lemma isBenign_hnn_amalg_aux {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {H₁ H₂ H₃ : Subgroup G} (h₁ : H₁.IsBenign) (h₂ : H₂.IsBenign)
    (hpick : ∀ {M₁ M₂ : Type u} [Group M₁] [Group M₂] (L₁ : Subgroup M₁) (L₂ : Subgroup M₂)
      {ι₁ : G →* M₁} {ι₂ : G →* M₂}, Function.Injective ι₁ → Function.Injective ι₂ →
      L₁.comap ι₁ = H₁ → L₂.comap ι₂ = H₂ →
      let j₁ : G →* HNNExtension M₁ L₁ L₁ (MulEquiv.refl L₁) := HNNExtension.of.comp ι₁
      let j₂ : G →* HNNExtension M₂ L₂ L₂ (MulEquiv.refl L₂) := HNNExtension.of.comp ι₂
      let ιG : G →* Group.AmalgProd j₁ j₂ := (Group.AmalgProd.inl j₁ j₂).comp j₁
      ∃ L : Subgroup (Group.AmalgProd j₁ j₂), Group.FG L ∧ ιG.range ⊓ L = H₃.map ιG) :
    H₃.IsBenign := by
  obtain ⟨M₁, _, _, ι₁, L₁, hι₁, hL₁, hEq₁⟩ := h₁; obtain ⟨M₂, _, _, ι₂, L₂, hι₂, hL₂, hEq₂⟩ := h₂
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₁)
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₂)
  let j₁ : G →* HNNExtension M₁ L₁ L₁ (MulEquiv.refl L₁) := HNNExtension.of.comp ι₁
  let j₂ : G →* HNNExtension M₂ L₂ L₂ (MulEquiv.refl L₂) := HNNExtension.of.comp ι₂
  have hj₁ := (HNNExtension.of_injective (φ := MulEquiv.refl L₁)).comp hι₁
  have hj₂ := (HNNExtension.of_injective (φ := MulEquiv.refl L₂)).comp hι₂
  have := Group.IsFinitelyPresented.amalgProd j₁ j₂
  obtain ⟨L, hLfg, hLeq⟩ := hpick L₁ L₂ hι₁ hι₂ (comap_eq_of_range_inf_eq_map hι₁ hEq₁)
    (comap_eq_of_range_inf_eq_map hι₂ hEq₂)
  exact ⟨Group.AmalgProd j₁ j₂, inferInstance, inferInstance, (Group.AmalgProd.inl j₁ j₂).comp j₁,
    L, (Group.AmalgProd.inl_injective hj₁ hj₂).comp hj₁, hLfg, hLeq⟩

/-- The intersection of two benign subgroups of a finitely presented group is benign. -/
theorem IsBenign.inf {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsBenign) (h₂ : H₂.IsBenign) : (H₁ ⊓ H₂).IsBenign :=
  isBenign_hnn_amalg_aux h₁ h₂ <| by
    intro _ _ _ _ L₁ L₂ ι₁ ι₂ hι₁ hι₂ hC₁ hC₂ j₁ j₂ ιG
    exact ⟨ιG.range.map (MulAut.conj (Group.AmalgProd.inl j₁ j₂ HNNExtension.t *
        Group.AmalgProd.inr j₁ j₂ HNNExtension.t)⁻¹).toMonoidHom, inferInstance,
      by simpa [hC₁, hC₂] using Group.AmalgProd.inf_range_conj_mul_hnn L₁ L₂ hι₁ hι₂⟩

/-- The join of two benign subgroups of a finitely presented group is benign. -/
theorem IsBenign.sup {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsBenign) (h₂ : H₂.IsBenign) : (H₁ ⊔ H₂).IsBenign :=
  isBenign_hnn_amalg_aux h₁ h₂ <| by
    intro _ _ _ _ L₁ L₂ ι₁ ι₂ hι₁ hι₂ hC₁ hC₂ j₁ j₂ ιG
    exact ⟨ιG.range.map (MulAut.conj (Group.AmalgProd.inl j₁ j₂ HNNExtension.t)⁻¹).toMonoidHom ⊔
      ιG.range.map (MulAut.conj (Group.AmalgProd.inr j₁ j₂ HNNExtension.t)⁻¹).toMonoidHom,
      fg_sup inferInstance inferInstance,
      by simpa [hC₁, hC₂] using Group.AmalgProd.inf_range_sup_conj_hnn L₁ L₂ hι₁ hι₂⟩

/-- The join of all `ℤ`-power images of a benign subgroup under an automorphism `θ` is benign. -/
theorem IsBenign.iSup_mulAut_zpow {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {H : Subgroup G} (hH : H.IsBenign) (θ : MulAut G) :
    (⨆ k : ℤ, H.map (θ ^ k).toMonoidHom).IsBenign := by
  obtain ⟨M, _, _, ι, L, hι, hL, hEq⟩ := hH
  have hC := comap_eq_of_range_inf_eq_map hι hEq
  let φ : Multiplicative ℤ →* MulAut G := zpowersHom (MulAut G) θ
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L)
  let f₁ : G →* G ⋊[φ] Multiplicative ℤ := SemidirectProduct.inl
  let f₂ : G →* HNNExtension M L L (MulEquiv.refl L) := HNNExtension.of.comp ι
  have hf₂ := (HNNExtension.of_injective (φ := MulEquiv.refl L)).comp hι
  have := Group.IsFinitelyPresented.amalgProd f₁ f₂
  let ιG : G →* Group.AmalgProd f₁ f₂ := (Group.AmalgProd.inl f₁ f₂).comp f₁
  let s := Group.AmalgProd.inl f₁ f₂ (SemidirectProduct.inr (Multiplicative.ofAdd 1))
  let τ := Group.AmalgProd.inr f₁ f₂ HNNExtension.t
  have hzfg : Group.FG (Subgroup.zpowers s) := inferInstance
  refine ⟨Group.AmalgProd f₁ f₂, inferInstance, inferInstance, ιG,
    ιG.range.map (MulAut.conj τ⁻¹).toMonoidHom ⊔ Subgroup.zpowers s,
    (Group.AmalgProd.inl_injective SemidirectProduct.inl_injective hf₂).comp
      SemidirectProduct.inl_injective, fg_sup inferInstance hzfg, ?_⟩
  simpa [hC] using Group.AmalgProd.inf_range_sup_zpowers_conj_hnn L hι θ

/-- Preimages of benign subgroups under injective homomorphisms are benign. -/
theorem IsBenign.comap_of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    {f : G →* G'} (hf : Function.Injective f) {H' : Subgroup G'} (hH' : H'.IsBenign) :
    (H'.comap f).IsBenign := by
  rw [isBenign_iff_type0] at hH' ⊢; obtain ⟨K, _, _, ι, L, hι, hL, hEq⟩ := hH'
  refine ⟨K, inferInstance, inferInstance, ι.comp f, L, hι.comp hf, hL, ?_⟩
  ext x
  refine ⟨fun ⟨⟨g, hg⟩, hxL⟩ ↦ ?_, fun ⟨g, hg, hx⟩ ↦ ⟨⟨g, hx⟩, hx ▸ (hEq.ge ⟨f g, hg, rfl⟩).2⟩⟩
  obtain ⟨y, hyH', hy⟩ : ι (f g) ∈ H'.map ι := hEq ▸ ⟨⟨f g, rfl⟩, hg ▸ hxL⟩
  exact ⟨g, show f g ∈ H' by rw [← hι hy]; exact hyH', hg⟩

/-- Images of benign subgroups of a finitely generated group under an injective homomorphism into
a finitely presented group are benign. -/
theorem IsBenign.map_of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    [Group.FG G] [Group.IsFinitelyPresented G']
    {f : G →* G'} (hf : Function.Injective f) {H : Subgroup G} (hH : H.IsBenign) :
    (H.map f).IsBenign := by
  rw [isBenign_iff_type0] at hH; obtain ⟨K, _, _, ι, L, hι, hL, hEq⟩ := hH
  let P := Group.AmalgProd f ι; have := Group.IsFinitelyPresented.amalgProd f ι
  let in₁ : G' →* P := Group.AmalgProd.inl f ι; let in₂ : K →* P := Group.AmalgProd.inr f ι
  have hin₁ := Group.AmalgProd.inl_injective hf hι; have hin₂ := Group.AmalgProd.inr_injective hf hι
  obtain ⟨n, s, hsfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := P)
  have : Finite s := hsfin.to_subtype
  have hPeq : in₁.range ⊓ L.map in₂ = (H.map f).map in₁ := by
    rw [show in₁.range ⊓ L.map in₂ = (in₁.range ⊓ in₂.range) ⊓ L.map in₂ by
        rw [inf_assoc, inf_eq_right.mpr (Subgroup.map_le_range in₂ L)],
      Group.AmalgProd.inf_range_eq hf hι, Group.AmalgProd.inl_comp, ← MonoidHom.map_range,
      ← Subgroup.map_inf_eq ι.range L in₂ hin₂, hEq, Subgroup.map_map,
      ← Group.AmalgProd.inl_comp, ← Subgroup.map_map]
  exact isBenign_iff_type0.mpr ⟨PresentedGroup s, inferInstance, inferInstance,
    e.toMonoidHom.comp in₁, (L.map in₂).map e.toMonoidHom, e.injective.comp hin₁, inferInstance,
    map_range_inf_eq e hPeq⟩

/-- Benignness transfers across group isomorphisms. -/
theorem IsBenign.of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} (hH : H.IsBenign) : (H.map e.toMonoidHom).IsBenign := by
  rw [show H.map e.toMonoidHom = H.comap e.symm.toMonoidHom from by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx,
      fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩]
  exact hH.comap_of_injective e.symm.injective

/-- A subgroup `H` maps to a benign subgroup under `e : G ≃* G'` iff `H` is benign. -/
theorem isBenign_map_mulEquiv_iff {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) : (H.map e.toMonoidHom).IsBenign ↔ H.IsBenign :=
  ⟨fun h ↦ (Subgroup.comap_map_eq_self_of_injective e.injective (f := e.toMonoidHom) (H := H)) ▸
      h.comap_of_injective e.injective,
    fun h ↦ h.of_mulEquiv e⟩

end BenignClosure

/-! ### 4. Higman's Rope Trick -/

section RopeTrick
open HNNExtension

private def conjMulSubgroup {A B : Type*} [Group A] [Group B] (s : B) (f₁ f₂ : A →* B)
    (hcomm : ∀ a b, f₁ a * f₂ b = f₂ b * f₁ a) : Subgroup A where
  carrier := {a : A | s * f₁ a * s⁻¹ = f₁ a * f₂ a}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
    calc s * (f₁ a * f₁ b) * s⁻¹ = (s * f₁ a * s⁻¹) * (s * f₁ b * s⁻¹) := by group
      _ = f₁ a * (f₂ a * f₁ b) * f₂ b := by rw [ha, hb]; group
      _ = f₁ a * (f₁ b * f₂ a) * f₂ b := by rw [hcomm]
      _ = f₁ a * f₁ b * (f₂ a * f₂ b) := by group
  inv_mem' := fun {a} ha ↦ by
    simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢
    have hinv := congrArg Inv.inv ha
    rw [show (s * f₁ a * s⁻¹)⁻¹ = s * (f₁ a)⁻¹ * s⁻¹ by group, mul_inv_rev] at hinv
    exact hinv.trans (by simpa [map_inv] using (hcomm a⁻¹ a⁻¹).symm)

private lemma ropeTrick_fp {G K₁ : Type u} [Group G] [Group K₁]
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented K₁] {N : Subgroup G} [N.Normal]
    {j₁ j₂ : G →* K₁} (hcomm : j₁.comp N.subtype = j₂.comp N.subtype)
    (hΦ_inj : Function.Injective (Group.AmalgProd.lift j₁ j₂ hcomm)) :
    ∃ (E : Type u) (_ : Group E) (_ : Group.IsFinitelyPresented E)
      (j : G ⧸ N →* E), Function.Injective j := by
  let Φ := Group.AmalgProd.lift j₁ j₂ hcomm; let M : Subgroup K₁ := Φ.range
  let eAM : Group.AmalgProd N.subtype N.subtype ≃* M := MonoidHom.ofInjective hΦ_inj
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hcommQ : q.comp N.subtype = (1 : G →* G ⧸ N).comp N.subtype := by
    ext ⟨n, hn⟩; exact (QuotientGroup.eq_one_iff n).mpr hn
  let ψ : M →* G ⧸ N := (Group.AmalgProd.lift q 1 hcommQ).comp eAM.symm.toMonoidHom
  have hΦ₁ : ∀ g, Φ (Group.AmalgProd.inl N.subtype N.subtype g) = j₁ g :=
    Group.AmalgProd.lift_inl j₁ j₂ hcomm
  have hΦ₂ : ∀ g, Φ (Group.AmalgProd.inr N.subtype N.subtype g) = j₂ g :=
    Group.AmalgProd.lift_inr j₁ j₂ hcomm
  have hψ₁ : ∀ g, ψ ⟨j₁ g, _, hΦ₁ g⟩ = q g := fun g ↦ by
    have he := eAM.injective <| Subtype.ext <|
      (congrArg Subtype.val (eAM.apply_symm_apply ⟨j₁ g, _, hΦ₁ g⟩)).trans (hΦ₁ g).symm
    simp [ψ, he]
  have hψ₂ : ∀ g, ψ ⟨j₂ g, _, hΦ₂ g⟩ = 1 := fun g ↦ by
    have he := eAM.injective <| Subtype.ext <|
      (congrArg Subtype.val (eAM.apply_symm_apply ⟨j₂ g, _, hΦ₂ g⟩)).trans (hΦ₂ g).symm
    simp [ψ, he]
  let A₀ : Subgroup (K₁ × (G ⧸ N)) := M.map (MonoidHom.inl K₁ (G ⧸ N))
  let B₀ : Subgroup (K₁ × (G ⧸ N)) := (MonoidHom.prod M.subtype ψ).range
  have heMA : Function.Injective ((MonoidHom.inl K₁ (G ⧸ N)).comp M.subtype) :=
    (Prod.mk_left_injective 1).comp M.subtype_injective
  have heMB : Function.Injective (MonoidHom.prod M.subtype ψ) := fun _ _ h ↦
    M.subtype_injective (congrArg Prod.fst h)
  let eA₀ : M ≃* A₀ := (MonoidHom.ofInjective heMA).trans
    (MulEquiv.subgroupCongr (by ext ⟨k, x⟩; simp [A₀]))
  let φ₀ : A₀ ≃* B₀ := eA₀.symm.trans (MonoidHom.ofInjective heMB)
  have hφ₀_apply : ∀ m : M, (φ₀ ⟨(m.val, 1), ⟨m.val, m.property, rfl⟩⟩ : K₁ × (G ⧸ N)) =
      (m.val, ψ m) := by
    intro m; have h1 : eA₀.symm ⟨(m.val, 1), ⟨m.val, m.property, rfl⟩⟩ = m :=
      eA₀.injective (Subtype.ext (congrArg Subtype.val (eA₀.apply_symm_apply _)))
    change ((MonoidHom.ofInjective heMB) (eA₀.symm _) : K₁ × (G ⧸ N)) = _; rw [h1]; rfl
  let E := HNNExtension (K₁ × (G ⧸ N)) A₀ B₀ φ₀; let s : E := t (φ := φ₀)
  let P₀ := (K₁ × G) ∗ Multiplicative ℤ; let inl' : K₁ × G →* P₀ := Monoid.Coprod.inl
  let s₀ : P₀ := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  let π : P₀ →* E :=
    Monoid.Coprod.lift (of.comp (MonoidHom.prodMap (MonoidHom.id K₁) q)) (zpowersHom E s)
  have hπ_s₀ : π s₀ = s := (Monoid.Coprod.lift_apply_inr _ _ _).trans (by simp)
  have hπ_surj : Function.Surjective π := fun x ↦ by
    induction x using induction_on with
    | of p =>
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N p.2
      exact ⟨inl' (p.1, g), by change of (p.1, q g) = _; rw [show q g = p.2 from hg]⟩
    | t => exact ⟨s₀, hπ_s₀⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ * w₂, map_mul π w₁ w₂⟩
    | inv _ ih => obtain ⟨w, rfl⟩ := ih; exact ⟨w⁻¹, map_inv π w⟩
  obtain ⟨SG, hSGcl, hSGfin⟩ := Group.fg_iff.mp (Group.IsFinitelyPresented.fg G)
  let r₁ : G → P₀ := fun g ↦ s₀ * inl' (j₁ g, 1) * s₀⁻¹ * (inl' (j₁ g, g))⁻¹
  let r₂ : G → P₀ := fun g ↦ s₀ * inl' (j₂ g, 1) * s₀⁻¹ * (inl' (j₂ g, 1))⁻¹
  have hE_fp : Group.IsFinitelyPresented E := by
    refine Group.IsFinitelyPresented.of_surjective π hπ_surj
      ⟨r₁ '' SG ∪ r₂ '' SG, (hSGfin.image r₁).union (hSGfin.image r₂), ?_⟩
    set W := Subgroup.normalClosure (r₁ '' SG ∪ r₂ '' SG)
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
    · have hπ_inl : ∀ k g', π (inl' (k, g')) = of (k, q g') := fun _ _ ↦ rfl
      rintro _ (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩)
      · change π (r₁ g) = 1
        have hc := equiv_eq_conj (φ := φ₀) ⟨(j₁ g, 1), ⟨j₁ g, ⟨_, hΦ₁ g⟩, rfl⟩⟩
        rw [hφ₀_apply ⟨j₁ g, _, hΦ₁ g⟩, hψ₁ g] at hc
        simp only [r₁, map_mul, map_inv, hπ_s₀, hπ_inl, map_one]
        rw [show s * of (j₁ g, 1) * s⁻¹ = of (j₁ g, q g) from hc.symm, mul_inv_cancel]
      · change π (r₂ g) = 1
        have hc := equiv_eq_conj (φ := φ₀) ⟨(j₂ g, 1), ⟨j₂ g, ⟨_, hΦ₂ g⟩, rfl⟩⟩
        rw [hφ₀_apply ⟨j₂ g, _, hΦ₂ g⟩, hψ₂ g] at hc
        simp only [r₂, map_mul, map_inv, hπ_s₀, hπ_inl, map_one]
        rw [show s * of (j₂ g, 1) * s⁻¹ = of (j₂ g, 1) from hc.symm, mul_inv_cancel]
    · let p := QuotientGroup.mk' W; let sQ : P₀ ⧸ W := p s₀
      let ι₁ : K₁ →* P₀ ⧸ W := p.comp (inl'.comp (MonoidHom.inl K₁ G))
      let ι₂ : G →* P₀ ⧸ W := p.comp (inl'.comp (MonoidHom.inr K₁ G))
      have hcomm12 : ∀ (k : K₁) (g : G), ι₁ k * ι₂ g = ι₂ g * ι₁ k := fun k g ↦ by
        simp only [ι₁, ι₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
          ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      have hrel1 : ∀ g : G, sQ * ι₁ (j₁ g) * sQ⁻¹ = ι₁ (j₁ g) * ι₂ g := fun g ↦
        (show ⊤ ≤ conjMulSubgroup sQ (ι₁.comp j₁) ι₂ (fun a b ↦ hcomm12 (j₁ a) b) by
          rw [← hSGcl, Subgroup.closure_le]; intro g hg
          have h1 : p (r₁ g) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨g, hg, rfl⟩))
          have hp_eq : p (inl' (j₁ g, g)) = ι₁ (j₁ g) * ι₂ g := by
            simp only [ι₁, ι₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
              ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
          exact mul_inv_eq_one.mp (by simpa [r₁, sQ, hp_eq, ι₁, map_mul, map_inv] using h1))
          (Subgroup.mem_top g)
      have hrel2 : ∀ g : G, sQ * ι₁ (j₂ g) * sQ⁻¹ = ι₁ (j₂ g) := fun g ↦ by
        have hle : ⊤ ≤ conjMulSubgroup sQ (ι₁.comp j₂) 1 (fun _ _ ↦ by simp) := by
          rw [← hSGcl, Subgroup.closure_le]; intro g hg
          have h1 : p (r₂ g) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ⟨g, hg, rfl⟩))
          exact show sQ * ι₁ (j₂ g) * sQ⁻¹ = ι₁ (j₂ g) * 1 by
            simpa [r₂, sQ, ι₁, map_mul, map_inv, mul_inv_eq_one] using h1
        simpa [conjMulSubgroup] using hle (Subgroup.mem_top g)
      have hN_ker : N ≤ ι₂.ker := fun n hn ↦ by
        rw [MonoidHom.mem_ker]; have h1 := hrel1 n
        rw [show j₁ n = j₂ n from DFunLike.congr_fun hcomm ⟨n, hn⟩, hrel2 n] at h1
        exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
      let ι₂' : G ⧸ N →* P₀ ⧸ W := QuotientGroup.lift N ι₂ hN_ker
      have hcomm12' : ∀ (k : K₁) (x : G ⧸ N), ι₁ k * ι₂' x = ι₂' x * ι₁ k := fun k x ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x; exact hcomm12 k g
      let f : K₁ × (G ⧸ N) →* P₀ ⧸ W :=
        { toFun := fun z ↦ ι₁ z.1 * ι₂' z.2, map_one' := by simp
          map_mul' := fun z₁ z₂ ↦ by
            simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
            calc ι₁ z₁.1 * ι₁ z₂.1 * (ι₂' z₁.2 * ι₂' z₂.2)
                = ι₁ z₁.1 * (ι₁ z₂.1 * ι₂' z₁.2) * ι₂' z₂.2 := by group
              _ = ι₁ z₁.1 * (ι₂' z₁.2 * ι₁ z₂.1) * ι₂' z₂.2 := by rw [hcomm12']
              _ = ι₁ z₁.1 * ι₂' z₁.2 * (ι₁ z₂.1 * ι₂' z₂.2) := by group }
      have hM_rel : ∀ m : M, sQ * ι₁ m.val * sQ⁻¹ = ι₁ m.val * ι₂' (ψ m) := by
        let M' := conjMulSubgroup sQ (ι₁.comp M.subtype) (ι₂'.comp ψ)
          (fun a b ↦ hcomm12' a.val (ψ b))
        have hM'_top : ∀ a : Group.AmalgProd N.subtype N.subtype, eAM a ∈ M' := fun a ↦ by
          induction a using Group.AmalgProd.induction_on with
          | inl g =>
            rw [show eAM (Group.AmalgProd.inl _ _ g) = ⟨j₁ g, _, hΦ₁ g⟩ from Subtype.ext (hΦ₁ g)]
            change sQ * ι₁ (j₁ g) * sQ⁻¹ = ι₁ (j₁ g) * ι₂' (ψ ⟨j₁ g, _⟩); rw [hψ₁ g]; exact hrel1 g
          | inr g =>
            rw [show eAM (Group.AmalgProd.inr _ _ g) = ⟨j₂ g, _, hΦ₂ g⟩ from Subtype.ext (hΦ₂ g)]
            change sQ * ι₁ (j₂ g) * sQ⁻¹ = ι₁ (j₂ g) * ι₂' (ψ ⟨j₂ g, _⟩)
            rw [hψ₂ g, map_one, mul_one]; exact hrel2 g
          | mul _ _ iha ihb => rw [map_mul]; exact M'.mul_mem iha ihb
        exact fun m ↦ by simpa [M', conjMulSubgroup] using hM'_top (eAM.symm m)
      have hHNN_rel : ∀ a : A₀, sQ * f a.val = f (φ₀ a).val * sQ := by
        rintro ⟨_, m, hm, rfl⟩
        change sQ * f (m, 1) = f (φ₀ ⟨(m, 1), ⟨m, hm, rfl⟩⟩).val * sQ
        rw [hφ₀_apply ⟨m, hm⟩]; have h1 := hM_rel ⟨m, hm⟩
        simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one]
        calc sQ * ι₁ m = sQ * ι₁ m * sQ⁻¹ * sQ := by group
          _ = ι₁ m * ι₂' (ψ ⟨m, hm⟩) * sQ := by rw [h1]
      let σ : E →* P₀ ⧸ W := lift f sQ hHNN_rel
      have hσπ : σ.comp π = p := Monoid.Coprod.hom_ext
        (by ext ⟨k, g⟩; change ι₁ k * ι₂ g = p (inl' (k, g))
            simp only [ι₁, ι₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
              ← map_mul, Prod.mk_mul_mk, mul_one, one_mul])
        (MonoidHom.ext_mint (by change σ (π s₀) = p s₀; rw [hπ_s₀]; exact lift_t f sQ hHNN_rel))
      intro w hw; rw [← QuotientGroup.ker_mk' W, MonoidHom.mem_ker]
      change p w = 1; rw [← hσπ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]
  exact ⟨E, inferInstance, hE_fp, of.comp (MonoidHom.inr K₁ (G ⧸ N)),
    (of_injective (φ := φ₀)).comp (Prod.mk_right_injective 1)⟩

/-- **Higman's Rope Trick**: if `N` is a benign normal subgroup of a finitely presented group `G`,
then the quotient `G ⧸ N` embeds into a finitely presented group `E`. -/
theorem IsBenign.exists_fp_embedding_quotient {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] {N : Subgroup G} [N.Normal] (hN : N.IsBenign) :
    ∃ (E : Type u) (_ : Group E) (_ : Group.IsFinitelyPresented E)
      (j : G ⧸ N →* E), Function.Injective j := by
  obtain ⟨K, _, _, ι, L, hι, hL, hEq⟩ := hN
  have hLN : L.comap ι = N := comap_eq_of_range_inf_eq_map hι hEq
  let K₁ := HNNExtension K L L (MulEquiv.refl L)
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L)
  let j₁ : G →* K₁ := of.comp ι; let t : K₁ := HNNExtension.t (φ := MulEquiv.refl L)
  let j₂ : G →* K₁ := (MulAut.conj t⁻¹).toMonoidHom.comp j₁
  have hcomm : j₁.comp N.subtype = j₂.comp N.subtype := by
    ext ⟨n, hn⟩; simpa [j₁, j₂, t, MulAut.conj_apply] using
      equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι n, hLN.ge hn⟩
  exact ropeTrick_fp hcomm (by subst hLN; exact injective_amalgProd_hnn_self L hι)

end RopeTrick

/-! ### 5. `[Nontrivial]` Positive & Negative Witnesses -/

section Witnesses

/-- Every subgroup of `Multiplicative ℤ` is benign. -/
theorem isBenign_multiplicative_int (H : Subgroup (Multiplicative ℤ)) : H.IsBenign := by
  have : IsCyclic (Multiplicative ℤ) := ⟨⟨Multiplicative.ofAdd 1, fun x ↦ ⟨Multiplicative.toAdd x,
    by change (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x
       rw [← ofAdd_zsmul]; simp⟩⟩⟩
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic H).exists_generator
  have : Group.FG H := Group.fg_iff.mpr ⟨{g}, eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨n, rfl⟩ := hg x; exact Subgroup.zpow_mem _ (Subgroup.subset_closure rfl) n,
    Set.finite_singleton g⟩
  exact IsBenign.of_fg

/-- Positive `[Nontrivial]` witness: `Multiplicative ℤ` is nontrivial and `2ℤ` is a proper
nontrivial benign subgroup. -/
theorem exists_nontrivial_isBenign :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G),
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ H.IsBenign := by
  let H : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
  refine ⟨Multiplicative ℤ, inferInstance,
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩, H, ?_, ?_,
    isBenign_multiplicative_int H⟩
  · intro h; exact (by decide : (2 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd
      (show Multiplicative.ofAdd (2 : ℤ) ∈ (⊥ : Subgroup _) from h ▸ Subgroup.mem_zpowers _))
  · intro h; obtain ⟨k, hk⟩ : Multiplicative.ofAdd (1 : ℤ) ∈ H := h ▸ Subgroup.mem_top _
    have hk' : k * 2 = 1 := by simpa using congrArg Multiplicative.toAdd hk
    omega

private def shiftAction : Multiplicative ℤ →* MulAut (ℤ → Multiplicative (ZMod 2)) where
  toFun m :=
    { toFun := fun f k ↦ f (k - Multiplicative.toAdd m)
      invFun := fun f k ↦ f (k + Multiplicative.toAdd m)
      left_inv := fun f ↦ by ext k; simp
      right_inv := fun f ↦ by ext k; simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext f k; simp
  map_mul' m₁ m₂ := by ext f k; simp [sub_sub]

/-- Negative `[Nontrivial]` witness: `FreeGroup (Fin 2)` has only countably many benign subgroups
but uncountably many subgroups overall, hence admits a non-benign subgroup. -/
theorem exists_not_isBenign_freeGroup_fin_two :
    ∃ H : Subgroup (FreeGroup (Fin 2)), ¬ H.IsBenign := by
  classical
  have : ∀ n : ℕ, Countable (FreeGroup (Fin n)) := fun n ↦
    Function.Surjective.countable (Quot.mk_surjective (r := FreeGroup.Red.Step (α := Fin n)))
  have : ∀ (n : ℕ) (R : List (FreeGroup (Fin n))), Countable (PresentedGroup {w | w ∈ R}) :=
    fun n R ↦ Function.Surjective.countable (PresentedGroup.mk_surjective {w | w ∈ R})
  let Index := Σ (n : ℕ) (R : List (FreeGroup (Fin n))),
    (PresentedGroup {w | w ∈ R} × PresentedGroup {w | w ∈ R}) × List (PresentedGroup {w | w ∈ R})
  have : Countable Index := inferInstance
  let decode : Index → Subgroup (FreeGroup (Fin 2)) := fun ⟨_, R, p, S⟩ ↦
    (Subgroup.closure {y : PresentedGroup {w | w ∈ R} | y ∈ S}).comap
      (FreeGroup.lift fun i ↦ if i = 0 then p.1 else p.2)
  have hbenign_mem : ∀ H : Subgroup (FreeGroup (Fin 2)), H.IsBenign → H ∈ Set.range decode := by
    intro H hH; obtain ⟨K, _, _, ι, L, hι, hL, hEq⟩ := hH
    obtain ⟨n, s, hsfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := K)
    let R := hsfin.toFinset.toList
    let eR : K ≃* PresentedGroup {w | w ∈ R} := e.trans (QuotientGroup.quotientMulEquivOfEq
      (by congr 1; ext w; simp [R, hsfin.mem_toFinset]))
    let ι' := eR.toMonoidHom.comp ι
    obtain ⟨S, hScl⟩ := Subgroup.isMulFG_iff.mp (inferInstance : Group.FG (L.map eR.toMonoidHom))
    refine ⟨⟨n, R, (ι' (FreeGroup.of 0), ι' (FreeGroup.of 1)), S.toList⟩, ?_⟩
    have hlift : FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then ι' (FreeGroup.of 0) else
        ι' (FreeGroup.of 1)) = ι' := by ext i; fin_cases i <;> simp
    change (Subgroup.closure _).comap _ = H
    rw [hlift, show {y : PresentedGroup {w | w ∈ R} | y ∈ S.toList} = (S : Set _) by ext; simp,
      hScl]
    exact comap_eq_of_range_inf_eq_map (eR.injective.comp hι) (map_range_inf_eq eR hEq)
  let a : FreeGroup (Fin 2) := FreeGroup.of 0; let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let x : ℕ → FreeGroup (Fin 2) := fun n ↦ b ^ (n : ℤ) * a * b ^ (-(n : ℤ))
  let B := ℤ → Multiplicative (ZMod 2); let W := B ⋊[shiftAction] Multiplicative ℤ
  let δ₀ : B := fun k ↦ if k = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1
  let Φ : FreeGroup (Fin 2) →* W := FreeGroup.lift fun i ↦
    if i = 0 then SemidirectProduct.inl δ₀ else SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hΦx : ∀ n : ℕ,
      Φ (x n) = SemidirectProduct.inl (shiftAction (Multiplicative.ofAdd (n : ℤ)) δ₀) := fun n ↦ by
    have hpow : (SemidirectProduct.inr (N := B) (G := Multiplicative ℤ) (φ := shiftAction)
        (Multiplicative.ofAdd 1)) ^ (n : ℤ) =
        SemidirectProduct.inr (Multiplicative.ofAdd (n : ℤ)) := by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [show x n = b ^ (n : ℤ) * a * (b ^ (n : ℤ))⁻¹ by simp [x, zpow_neg],
      map_mul, map_mul, map_inv, map_zpow, show Φ a = SemidirectProduct.inl δ₀ by simp [Φ, a],
      show Φ b = SemidirectProduct.inr (Multiplicative.ofAdd 1) by simp [Φ, b], hpow, ← map_inv]
    exact (SemidirectProduct.inl_aut (φ := shiftAction) (Multiplicative.ofAdd (n : ℤ)) δ₀).symm
  let encode : Set ℕ → Subgroup (FreeGroup (Fin 2)) := fun T ↦ Subgroup.closure (x '' T)
  have hencode_inj : Function.Injective encode := fun T₁ T₂ hT ↦ by
    ext n
    have hmem_iff : ∀ T : Set ℕ, x n ∈ encode T ↔ n ∈ T := fun T ↦ by
      refine ⟨fun hx ↦ ?_, fun hn ↦ Subgroup.subset_closure ⟨n, hn, rfl⟩⟩
      by_contra hnT
      let Kn : Subgroup W :=
        { carrier := {w : W | w.right = 1 ∧ w.left (n : ℤ) = 1}, one_mem' := ⟨rfl, rfl⟩
          mul_mem' := fun {w₁ w₂} h₁ h₂ ↦ ⟨by rw [SemidirectProduct.mul_right, h₁.1, h₂.1, mul_one],
            by rw [SemidirectProduct.mul_left, h₁.1, map_one, MulAut.one_apply, Pi.mul_apply,
              h₁.2, h₂.2, mul_one]⟩
          inv_mem' := fun {w} hw ↦ ⟨by rw [SemidirectProduct.inv_right, hw.1, inv_one],
            by rw [SemidirectProduct.inv_left, hw.1, inv_one, map_one, MulAut.one_apply,
              Pi.inv_apply, hw.2, inv_one]⟩ }
      have hle : encode T ≤ Kn.comap Φ := by
        rw [Subgroup.closure_le]; rintro _ ⟨m, hmT, rfl⟩
        change Φ (x m) ∈ Kn; rw [hΦx m]; refine ⟨rfl, ?_⟩
        change δ₀ ((n : ℤ) - (m : ℤ)) = 1
        simp [δ₀, show (n : ℤ) - (m : ℤ) ≠ 0 from fun h0 ↦
          hnT ((Int.ofNat.inj (sub_eq_zero.mp h0)) ▸ hmT)]
      have hxn : Φ (x n) ∈ Kn := hle hx; rw [hΦx n] at hxn
      have hxn2 : (shiftAction (Multiplicative.ofAdd (n : ℤ)) δ₀) (n : ℤ) = 1 := hxn.2
      simp [shiftAction, δ₀] at hxn2
    rw [← hmem_iff T₁, hT, hmem_iff T₂]
  by_contra hall; push Not at hall
  have : Countable (Subgroup (FreeGroup (Fin 2))) :=
    Function.Surjective.countable (f := decode) (fun H ↦ hbenign_mem H (hall H))
  have : Countable (Set ℕ) := hencode_inj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ); exact Function.cantor_surjective f hf

end Witnesses
end Subgroup
end
