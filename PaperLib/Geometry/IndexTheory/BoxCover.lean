/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.Orientation.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod

/-!
# Open Box Covers and Homological Algebra Helpers

This module provides linear-algebraic and homological-algebraic helpers (including the five lemma
up to nonzero scalars and long exact sequences for biproduct short exact sequences), together with
axis-aligned open boxes in `ℝ^N`, explicit logistic diffeomorphisms `ℝ^N ≃ₘ B`, and strong
Mayer–Vietoris induction on finite unions of open boxes.

## Main declarations

* `TauCeti.abFiniteDim_of_exact`, `TauCeti.exact_dualMap`,
  `TauCeti.bijective_of_five_lemma_units`, `TauCeti.prodDualPairing`: linear-algebra helpers for
  Mayer–Vietoris and five-lemma inductions.
* `TauCeti.exact_biprod_homology_seq`, `TauCeti.injective_biprod_homology_zero`: long exact
  sequence on cohomology for a short exact sequence `0 → X → A ⊞ B → Z → 0`.
* `TauCeti.OpenBox`, `TauCeti.OpenBox.diffeomorphEuclidean`: axis-aligned open boxes in `ℝ^N` and
  explicit diffeomorphisms from `ℝ^N`.
* `TauCeti.listBoxUnion`, `TauCeti.listBoxUnion_induction`: finite unions of open boxes with strong
  Mayer–Vietoris induction.
-/

public section

noncomputable section

open CategoryTheory Limits Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Exact sequence helpers and the five lemma with units -/

section LinearAlgebra

variable {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
  [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
  [AddCommGroup A₃] [Module ℝ A₃] [AddCommGroup A₄] [Module ℝ A₄]
  [AddCommGroup A₅] [Module ℝ A₅]
  [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂]
  [AddCommGroup B₃] [Module ℝ B₃] [AddCommGroup B₄] [Module ℝ B₄]
  [AddCommGroup B₅] [Module ℝ B₅]

/-- If `A₁ → A₂ → A₃` is an exact sequence of real vector spaces and `A₁, A₃` are
finite-dimensional, then `A₂` is finite-dimensional. -/
theorem abFiniteDim_of_exact {f : A₁ →ₗ[ℝ] A₂} {g : A₂ →ₗ[ℝ] A₃}
    (hex : Function.Exact f g) [FiniteDimensional ℝ A₁] [FiniteDimensional ℝ A₃] :
    FiniteDimensional ℝ A₂ := by
  have hker : FiniteDimensional ℝ (LinearMap.ker g) := by
    rw [LinearMap.exact_iff.mp hex]
    exact inferInstance
  have hquot : FiniteDimensional ℝ (A₂ ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- Taking the algebraic dual over `ℝ` preserves exactness of linear maps. -/
theorem exact_dualMap {f : A₁ →ₗ[ℝ] A₂} {g : A₂ →ₗ[ℝ] A₃}
    (hex : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  intro ψ
  constructor
  · intro hψ
    have hle : LinearMap.ker g ≤ LinearMap.ker ψ := by
      rw [LinearMap.exact_iff.mp hex]
      rintro _ ⟨a, rfl⟩
      exact DFunLike.congr_fun hψ a
    let ψq : A₂ ⧸ LinearMap.ker g →ₗ[ℝ] ℝ := Submodule.liftQ (LinearMap.ker g) ψ hle
    let ψr : LinearMap.range g →ₗ[ℝ] ℝ := ψq.comp g.quotKerEquivRange.symm.toLinearMap
    obtain ⟨φ, hφ⟩ := ψr.exists_extend
    refine ⟨φ, LinearMap.ext fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun hφ ⟨g x, ⟨x, rfl⟩⟩
    have hq : g.quotKerEquivRange.symm ⟨g x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x := by
      apply g.quotKerEquivRange.injective
      simp
      rfl
    simpa only [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.subtype_apply, ψr, ψq,
      LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply] using hx
  · rintro ⟨φ, rfl⟩
    ext a
    simp [LinearMap.dualMap_apply, hex.apply_apply_eq_zero]

/-- The dual of a surjective linear map over `ℝ` is injective. -/
theorem dualMap_injective_of_surjective {f : A₁ →ₗ[ℝ] A₂} (hf : Function.Surjective f) :
    Function.Injective f.dualMap := by
  intro φ₁ φ₂ hφ
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact DFunLike.congr_fun hφ x

/-- **Five lemma with nonzero scalar commutativity.** In a diagram of two exact 5-term sequences of
real vector spaces whose four squares commute up to units of `ℝ`, if the four outer vertical maps
are bijective then the middle vertical map is bijective. -/
theorem bijective_of_five_lemma_units
    {f₁ : A₁ →ₗ[ℝ] A₂} {f₂ : A₂ →ₗ[ℝ] A₃}
    {f₃ : A₃ →ₗ[ℝ] A₄} {f₄ : A₄ →ₗ[ℝ] A₅}
    {g₁ : B₁ →ₗ[ℝ] B₂} {g₂ : B₂ →ₗ[ℝ] B₃}
    {g₃ : B₃ →ₗ[ℝ] B₄} {g₄ : B₄ →ₗ[ℝ] B₅}
    {α₁ : A₁ →ₗ[ℝ] B₁} {α₂ : A₂ →ₗ[ℝ] B₂} {α₃ : A₃ →ₗ[ℝ] B₃}
    {α₄ : A₄ →ₗ[ℝ] B₄} {α₅ : A₅ →ₗ[ℝ] B₅}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃)
    (hf₃₄ : Function.Exact f₃ f₄)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃)
    (hg₃₄ : Function.Exact g₃ g₄)
    (c₁ c₂ c₃ c₄ : ℝˣ)
    (hsq₁ : ∀ x, g₁ (α₁ x) = (c₁ : ℝ) • α₂ (f₁ x))
    (hsq₂ : ∀ x, g₂ (α₂ x) = (c₂ : ℝ) • α₃ (f₂ x))
    (hsq₃ : ∀ x, g₃ (α₃ x) = (c₃ : ℝ) • α₄ (f₃ x))
    (hsq₄ : ∀ x, g₄ (α₄ x) = (c₄ : ℝ) • α₅ (f₄ x))
    (h₁ : Function.Surjective α₁) (h₂ : Function.Bijective α₂)
    (h₄ : Function.Bijective α₄) (h₅ : Function.Injective α₅) :
    Function.Bijective α₃ := by
  constructor
  · refine (injective_iff_map_eq_zero α₃).mpr fun x₃ hx₃ ↦ ?_
    have h4 : α₄ (f₃ x₃) = 0 := by
      have h0 : (c₃ : ℝ) • α₄ (f₃ x₃) = 0 := by rw [← hsq₃, hx₃, map_zero]
      exact (smul_eq_zero.mp h0).resolve_left c₃.ne_zero
    have hf3 : f₃ x₃ = 0 := h₄.1 (h4.trans (map_zero α₄).symm)
    obtain ⟨x₂, rfl⟩ := (hf₂₃ x₃).mp hf3
    have hg2 : g₂ (α₂ x₂) = 0 := by rw [hsq₂, hx₃, smul_zero]
    obtain ⟨y₁, hy₁⟩ := (hg₁₂ (α₂ x₂)).mp hg2
    obtain ⟨x₁, rfl⟩ := h₁ y₁
    have hx2 : x₂ = (c₁ : ℝ) • f₁ x₁ := h₂.1 <| by
      rw [← hy₁, hsq₁, map_smul]
    rw [hx2, map_smul, hf₁₂.apply_apply_eq_zero, smul_zero]
  · intro y₃
    obtain ⟨x₄, hx₄⟩ := h₄.2 (g₃ y₃)
    have h5 : α₅ (f₄ x₄) = 0 := by
      have h0 : (c₄ : ℝ) • α₅ (f₄ x₄) = 0 := by
        rw [← hsq₄, hx₄, hg₃₄.apply_apply_eq_zero]
      exact (smul_eq_zero.mp h0).resolve_left c₄.ne_zero
    have hf4 : f₄ x₄ = 0 := h₅ (h5.trans (map_zero α₅).symm)
    obtain ⟨x₃, rfl⟩ := (hf₃₄ x₄).mp hf4
    have hg3 : g₃ (y₃ - (c₃⁻¹ : ℝ) • α₃ x₃) = 0 := by
      rw [map_sub, map_smul, hsq₃, ← hx₄, smul_smul,
        inv_mul_cancel₀ c₃.ne_zero, one_smul, sub_self]
    obtain ⟨y₂, hy₂⟩ := (hg₂₃ _).mp hg3
    obtain ⟨x₂, rfl⟩ := h₂.2 y₂
    refine ⟨(c₃⁻¹ : ℝ) • x₃ + (c₂ : ℝ) • f₂ x₂, ?_⟩
    rw [map_add, map_smul, map_smul, ← hsq₂, hy₂, add_sub_cancel]

/-- Combine two bilinear pairings on `A × A'` and `B × B'` into a pairing on
`(A × B) × (A' × B')`. -/
def prodDualPairing (P₁ : A₁ →ₗ[ℝ] B₁ →ₗ[ℝ] ℝ)
    (P₂ : A₂ →ₗ[ℝ] B₂ →ₗ[ℝ] ℝ) :
    (A₁ × A₂) →ₗ[ℝ] (B₁ × B₂) →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ B₁ B₂).dualMap.comp (P₁.comp (LinearMap.fst ℝ A₁ A₂)) +
    (LinearMap.snd ℝ B₁ B₂).dualMap.comp (P₂.comp (LinearMap.snd ℝ A₁ A₂))

@[simp]
theorem prodDualPairing_apply (P₁ : A₁ →ₗ[ℝ] B₁ →ₗ[ℝ] ℝ)
    (P₂ : A₂ →ₗ[ℝ] B₂ →ₗ[ℝ] ℝ) (a : A₁ × A₂) (b : B₁ × B₂) :
    prodDualPairing P₁ P₂ a b = P₁ a.1 b.1 + P₂ a.2 b.2 := by
  simp [prodDualPairing]

/-- The combined pairing of two bijective pairings is bijective. -/
theorem bijective_prodDualPairing {P₁ : A₁ →ₗ[ℝ] B₁ →ₗ[ℝ] ℝ}
    {P₂ : A₂ →ₗ[ℝ] B₂ →ₗ[ℝ] ℝ}
    (h₁ : Function.Bijective P₁) (h₂ : Function.Bijective P₂) :
    Function.Bijective (prodDualPairing P₁ P₂) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ⟨a₁, a₂⟩ h ↦ Prod.ext ?_ ?_
    · change a₁ = 0
      refine h₁.1 ?_
      rw [map_zero]
      exact LinearMap.ext fun b₁ ↦ by
        have hb := DFunLike.congr_fun h (b₁, 0)
        simpa only [prodDualPairing_apply, map_zero, add_zero, LinearMap.zero_apply] using hb
    · change a₂ = 0
      refine h₂.1 ?_
      rw [map_zero]
      exact LinearMap.ext fun b₂ ↦ by
        have hb := DFunLike.congr_fun h (0, b₂)
        simpa only [prodDualPairing_apply, map_zero, zero_add, LinearMap.zero_apply] using hb
  · intro φ
    obtain ⟨a₁, ha₁⟩ := h₁.2 (φ.comp (LinearMap.inl ℝ B₁ B₂))
    obtain ⟨a₂, ha₂⟩ := h₂.2 (φ.comp (LinearMap.inr ℝ B₁ B₂))
    refine ⟨(a₁, a₂), LinearMap.ext fun ⟨b₁, b₂⟩ ↦ ?_⟩
    rw [prodDualPairing_apply, ha₁, ha₂]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add]

end LinearAlgebra

/-! ### Generic homology exactness for short exact sequences with a biproduct middle term -/

section BiprodLongExact

universe u

variable {X A B Z : CochainComplex (ModuleCat.{u} ℝ) ℕ}
  {f₁ : X ⟶ A} {f₂ : X ⟶ B} {g₁ : A ⟶ Z} {g₂ : B ⟶ Z}
  {w : biprod.lift f₁ f₂ ≫ biprod.desc g₁ g₂ = 0}

private theorem moduleCat_exact_of_iso_middle {M₁ M₂ M₂' M₃ : ModuleCat.{u} ℝ}
    {u : M₁ ⟶ M₂} {v : M₂ ⟶ M₃} {uv : u ≫ v = 0}
    (e : M₂ ≅ M₂') (hex : (ShortComplex.mk u v uv).Exact)
    {u' : M₁ →ₗ[ℝ] M₂'} {v' : M₂' →ₗ[ℝ] M₃}
    (hu : (u ≫ e.hom).hom = u') (hv : (e.inv ≫ v).hom = v') :
    Function.Exact u' v' := by
  have hcomp : (u ≫ e.hom) ≫ (e.inv ≫ v) = 0 := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, uv]
  have hex' : (ShortComplex.mk (u ≫ e.hom) (e.inv ≫ v) hcomp).Exact :=
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk (S₁ := ShortComplex.mk u v uv)
        (S₂ := ShortComplex.mk (u ≫ e.hom) (e.inv ≫ v) hcomp)
        (Iso.refl M₁) e (Iso.refl M₃) (by simp) (by simp)) hex
  rw [← hu, ← hv]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hex'

private theorem inl_comp_biprodIsoProd_inv (M N : ModuleCat.{u} ℝ) :
    ModuleCat.ofHom (LinearMap.inl ℝ M N) ≫ (ModuleCat.biprodIsoProd M N).inv = biprod.inl := by
  apply biprod.hom_ext
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst, biprod.inl_fst]
    ext x
    rfl
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd, biprod.inl_snd]
    ext x
    rfl

private theorem inr_comp_biprodIsoProd_inv (M N : ModuleCat.{u} ℝ) :
    ModuleCat.ofHom (LinearMap.inr ℝ M N) ≫ (ModuleCat.biprodIsoProd M N).inv = biprod.inr := by
  apply biprod.hom_ext
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst, biprod.inr_fst]
    ext x
    rfl
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd, biprod.inr_snd]
    ext x
    rfl

private theorem homology_biprod_iso_comp {k : ℕ} :
    let e : (A ⊞ B).homology k ≅ ModuleCat.of ℝ (A.homology k × B.homology k) :=
      HomologicalComplex.homologyBiprodIso A B k ≪≫ ModuleCat.biprodIsoProd _ _
    (HomologicalComplex.homologyMap (biprod.lift f₁ f₂) k ≫ e.hom).hom =
        (HomologicalComplex.homologyMap f₁ k).hom.prod
          (HomologicalComplex.homologyMap f₂ k).hom ∧
      (e.inv ≫ HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k).hom =
        (HomologicalComplex.homologyMap g₁ k).hom.coprod
          (HomologicalComplex.homologyMap g₂ k).hom := by
  intro e
  constructor
  · have hmor : HomologicalComplex.homologyMap (biprod.lift f₁ f₂) k ≫ e.hom =
        ModuleCat.ofHom ((HomologicalComplex.homologyMap f₁ k).hom.prod
          (HomologicalComplex.homologyMap f₂ k).hom) := by
      refine (cancel_mono (ModuleCat.biprodIsoProd (A.homology k) (B.homology k)).inv).mp ?_
      simp only [e, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom]
      apply biprod.hom_ext
      · rw [biprod.lift_fst, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst]
        ext x
        rfl
      · rw [biprod.lift_snd, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd]
        ext x
        rfl
    rw [hmor, ModuleCat.hom_ofHom]
  · have hdesc : (HomologicalComplex.homologyBiprodIso A B k).inv ≫
        HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k =
        biprod.desc (HomologicalComplex.homologyMap g₁ k)
          (HomologicalComplex.homologyMap g₂ k) :=
      (Iso.inv_comp_eq _).mpr
        (HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap k).symm
    have hmor : e.inv ≫ HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k =
        ModuleCat.ofHom ((HomologicalComplex.homologyMap g₁ k).hom.coprod
          (HomologicalComplex.homologyMap g₂ k).hom) := by
      have hl : ModuleCat.ofHom (LinearMap.inl ℝ (A.homology k) (B.homology k)) ≫
          (e.inv ≫ HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k) =
          HomologicalComplex.homologyMap g₁ k := by
        simp only [e, Iso.trans_inv, Category.assoc]
        rw [hdesc, ← Category.assoc, inl_comp_biprodIsoProd_inv, biprod.inl_desc]
      have hr : ModuleCat.ofHom (LinearMap.inr ℝ (A.homology k) (B.homology k)) ≫
          (e.inv ≫ HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k) =
          HomologicalComplex.homologyMap g₂ k := by
        simp only [e, Iso.trans_inv, Category.assoc]
        rw [hdesc, ← Category.assoc, inr_comp_biprodIsoProd_inv, biprod.inr_desc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨a, b⟩
      have hsplit : (a, b) = LinearMap.inl ℝ _ _ a + LinearMap.inr ℝ _ _ b := by
        simp [LinearMap.inl_apply, LinearMap.inr_apply]
      rw [hsplit, map_add, map_add, ModuleCat.hom_ofHom, LinearMap.coprod_apply,
        LinearMap.coprod_apply]
      simp only [LinearMap.inl_apply, LinearMap.inr_apply, map_zero, add_zero, zero_add,
        ModuleCat.hom_comp, LinearMap.comp_apply]
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hl) a
      have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) b
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply] at h1 h2
      rw [h1, h2]
    rw [hmor, ModuleCat.hom_ofHom]

/-- Long exact sequence on cohomology for a short exact sequence `0 → X → A ⊞ B → Z → 0`
of `ℕ`-indexed cochain complexes of real vector spaces. -/
theorem exact_biprod_homology_seq
    (hS : (ShortComplex.mk (biprod.lift f₁ f₂) (biprod.desc g₁ g₂) w).ShortExact)
    (k : ℕ) :
    Function.Exact
      ((hS.δ k (k + 1) rfl).hom)
      ((HomologicalComplex.homologyMap f₁ (k + 1)).hom.prod
        (HomologicalComplex.homologyMap f₂ (k + 1)).hom) ∧
    Function.Exact
      ((HomologicalComplex.homologyMap f₁ k).hom.prod
        (HomologicalComplex.homologyMap f₂ k).hom)
      ((HomologicalComplex.homologyMap g₁ k).hom.coprod
        (HomologicalComplex.homologyMap g₂ k).hom) ∧
    Function.Exact
      ((HomologicalComplex.homologyMap g₁ k).hom.coprod
        (HomologicalComplex.homologyMap g₂ k).hom)
      ((hS.δ k (k + 1) rfl).hom) := by
  let e (j : ℕ) : (A ⊞ B).homology j ≅ ModuleCat.of ℝ (A.homology j × B.homology j) :=
    HomologicalComplex.homologyBiprodIso A B j ≪≫ ModuleCat.biprodIsoProd _ _
  refine ⟨?_, ?_, ?_⟩
  · have hex := hS.homology_exact₁ k (k + 1) rfl
    have heq :=
      (homology_biprod_iso_comp (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂)
        (k := k + 1)).1
    have hcomp : (hS.δ k (k + 1) rfl) ≫
        (HomologicalComplex.homologyMap (biprod.lift f₁ f₂) (k + 1) ≫
          (e (k + 1)).hom) = 0 := by
      rw [← Category.assoc, ShortComplex.ShortExact.δ_comp hS k (k + 1) rfl, zero_comp]
    have hex' : (ShortComplex.mk (hS.δ k (k + 1) rfl)
        (HomologicalComplex.homologyMap (biprod.lift f₁ f₂) (k + 1) ≫ (e (k + 1)).hom)
        hcomp).Exact :=
      ShortComplex.exact_of_iso
        (ShortComplex.isoMk
          (S₁ := ShortComplex.mk (hS.δ k (k + 1) rfl)
            (HomologicalComplex.homologyMap (biprod.lift f₁ f₂) (k + 1))
            (ShortComplex.ShortExact.δ_comp hS k (k + 1) rfl))
          (S₂ := ShortComplex.mk (hS.δ k (k + 1) rfl)
            (HomologicalComplex.homologyMap (biprod.lift f₁ f₂) (k + 1) ≫ (e (k + 1)).hom)
            hcomp)
          (Iso.refl _) (Iso.refl _) (e (k + 1)) (by simp) (by simp)) hex
    rw [← heq]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hex'
  · exact moduleCat_exact_of_iso_middle (e k) (hS.homology_exact₂ k)
      (homology_biprod_iso_comp
        (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂) (k := k)).1
      (homology_biprod_iso_comp
        (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂) (k := k)).2
  · have hex := hS.homology_exact₃ k (k + 1) rfl
    have heq := (homology_biprod_iso_comp
      (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂) (k := k)).2
    have hcomp : ((e k).inv ≫ HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k) ≫
        hS.δ k (k + 1) rfl = 0 := by
      rw [Category.assoc, ShortComplex.ShortExact.comp_δ hS k (k + 1) rfl, comp_zero]
    have hex' : (ShortComplex.mk
        ((e k).inv ≫ HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k)
        (hS.δ k (k + 1) rfl) hcomp).Exact :=
      ShortComplex.exact_of_iso
        (ShortComplex.isoMk
          (S₁ := ShortComplex.mk (HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k)
            (hS.δ k (k + 1) rfl) (ShortComplex.ShortExact.comp_δ hS k (k + 1) rfl))
          (S₂ := ShortComplex.mk
            ((e k).inv ≫ HomologicalComplex.homologyMap (biprod.desc g₁ g₂) k)
            (hS.δ k (k + 1) rfl) hcomp)
          (e k) (Iso.refl _) (Iso.refl _) (by simp) (by simp)) hex
    rw [← heq]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hex'

/-- In degree `0` of a short exact sequence `0 → X → A ⊞ B → Z → 0` of `ℕ`-indexed
cochain complexes, the induced map `H⁰(X) → H⁰(A) × H⁰(B)` is injective. -/
theorem injective_biprod_homology_zero
    (hS : (ShortComplex.mk (biprod.lift f₁ f₂) (biprod.desc g₁ g₂) w).ShortExact) :
    Function.Injective
      ((HomologicalComplex.homologyMap f₁ 0).hom.prod
        (HomologicalComplex.homologyMap f₂ 0).hom) := by
  let e : (A ⊞ B).homology 0 ≅ ModuleCat.of ℝ (A.homology 0 × B.homology 0) :=
    HomologicalComplex.homologyBiprodIso A B 0 ≪≫ ModuleCat.biprodIsoProd _ _
  have heq := (homology_biprod_iso_comp
    (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂) (k := 0)).1
  rw [← heq]
  have hS0 := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hS 0
  have : Mono ((biprod.lift f₁ f₂).f 0) := hS0.mono_f
  have hinj_f : Function.Injective ((biprod.lift f₁ f₂).f 0).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hinj_H :
      Function.Injective (HomologicalComplex.homologyMap (biprod.lift f₁ f₂) 0).hom := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
    obtain ⟨z, rfl⟩ := X.moduleCat_homologyπ_surjective 0 c
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hc
    have hcz : HomologicalComplex.cyclesMap (biprod.lift f₁ f₂) 0 z = 0 :=
      (A ⊞ B).moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ hc
    have hz0 : z = 0 := X.moduleCat_iCycles_injective 0 <| hinj_f <| by
      rw [← HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hcz,
        map_zero, map_zero, map_zero]
    rw [hz0, map_zero]
  have hinj_e : Function.Injective e.hom.hom :=
    (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  exact hinj_e.comp hinj_H

end BiprodLongExact

/-! ### Axis-aligned open boxes in `ℝ^N` and explicit diffeomorphisms to `ℝ^N` -/

section OpenBox

/-- An axis-aligned nonempty open box `∏ i, (lower i, upper i)` in
`EuclideanSpace ℝ (Fin N)`. -/
structure OpenBox (N : ℕ) where
  /-- Coordinatewise lower endpoints of the open box. -/
  lower : Fin N → ℝ
  /-- Coordinatewise upper endpoints of the open box. -/
  upper : Fin N → ℝ
  /-- Each lower endpoint is strictly below the corresponding upper endpoint. -/
  lt : ∀ i, lower i < upper i

namespace OpenBox

variable {N : ℕ}

/-- The underlying open subset of `EuclideanSpace ℝ (Fin N)`. -/
def toOpens (B : OpenBox N) : Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨{x | ∀ i, B.lower i < x i ∧ x i < B.upper i}, by
    have heq : {x : EuclideanSpace ℝ (Fin N) | ∀ i, B.lower i < x i ∧ x i < B.upper i} =
        ⋂ i : Fin N, {x | B.lower i < x i} ∩ {x | x i < B.upper i} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
        (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)⟩

/-- Membership characterization for the open set `B.toOpens` of an axis-aligned open box. -/
theorem mem_toOpens (B : OpenBox N) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ B.toOpens ↔ ∀ i, B.lower i < x i ∧ x i < B.upper i :=
  Iff.rfl

/-- The intersection of two open boxes is either empty or an open box. -/
theorem inf_eq_bot_or_exists (B₁ B₂ : OpenBox N) :
    B₁.toOpens ⊓ B₂.toOpens = ⊥ ∨
      ∃ B₃ : OpenBox N, B₁.toOpens ⊓ B₂.toOpens = B₃.toOpens := by
  by_cases hne : ∃ x : EuclideanSpace ℝ (Fin N), x ∈ B₁.toOpens ⊓ B₂.toOpens
  · right
    obtain ⟨x₀, hx₁, hx₂⟩ := hne
    have hx₁' := (B₁.mem_toOpens x₀).mp hx₁
    have hx₂' := (B₂.mem_toOpens x₀).mp hx₂
    let B₃ : OpenBox N :=
      ⟨fun i ↦ max (B₁.lower i) (B₂.lower i), fun i ↦ min (B₁.upper i) (B₂.upper i),
        fun i ↦ lt_trans (max_lt (hx₁' i).1 (hx₂' i).1) (lt_min (hx₁' i).2 (hx₂' i).2)⟩
    refine ⟨B₃, ?_⟩
    ext x
    change (x ∈ B₁.toOpens ∧ x ∈ B₂.toOpens) ↔ x ∈ B₃.toOpens
    simp only [mem_toOpens, B₃, max_lt_iff, lt_min_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      exact ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩
    · intro h
      exact ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩
  · left
    ext x
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hx ↦ hne ⟨x, hx⟩

/-- One-dimensional logistic bijection `ℝ → (a, b)`. -/
private def logistic1D (a b t : ℝ) : ℝ :=
  a + (b - a) / (1 + Real.exp (-t))

/-- Inverse of `logistic1D` on `(a, b)`. -/
private def logit1D (a b x : ℝ) : ℝ :=
  Real.log ((x - a) / (b - x))

private theorem logistic1D_mem {a b : ℝ} (hab : a < b) (t : ℝ) :
    a < logistic1D a b t ∧ logistic1D a b t < b := by
  have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hden : 1 < 1 + Real.exp (-t) := by linarith
  have hden0 : 0 < 1 + Real.exp (-t) := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨by rw [logistic1D]; linarith [div_pos hba hden0], ?_⟩
  rw [logistic1D]
  have hlt : (b - a) / (1 + Real.exp (-t)) < b - a := (div_lt_iff₀ hden0).mpr (by nlinarith)
  linarith

private theorem logit1D_logistic1D {a b : ℝ} (hab : a < b) (t : ℝ) :
    logit1D a b (logistic1D a b t) = t := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hden : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  rw [logit1D, logistic1D]
  have hnum : a + (b - a) / (1 + Real.exp (-t)) - a = (b - a) / (1 + Real.exp (-t)) := by ring
  have hden_eq : b - (a + (b - a) / (1 + Real.exp (-t))) =
      (b - a) * Real.exp (-t) / (1 + Real.exp (-t)) := by
    field_simp [hden]
    ring
  have hfrac : (a + (b - a) / (1 + Real.exp (-t)) - a) /
      (b - (a + (b - a) / (1 + Real.exp (-t)))) = Real.exp t := by
    rw [hnum, hden_eq, div_div_div_cancel_right₀ hden, div_mul_eq_div_div, div_self hba,
      one_div, Real.exp_neg, inv_inv]
  rw [hfrac, Real.log_exp]

private theorem logistic1D_logit1D {a b x : ℝ} (ha : a < x) (hb : x < b) :
    logistic1D a b (logit1D a b x) = x := by
  have hxa : 0 < x - a := sub_pos.mpr ha
  have hbx : 0 < b - x := sub_pos.mpr hb
  have hpos : 0 < (x - a) / (b - x) := div_pos hxa hbx
  rw [logistic1D, logit1D, Real.exp_neg, Real.exp_log hpos]
  field_simp [hxa.ne', hbx.ne', (sub_pos.mpr (lt_trans ha hb)).ne']
  ring

private theorem contDiff_logistic1D (a b : ℝ) : ContDiff ℝ ∞ (logistic1D a b) := by
  change ContDiff ℝ ∞ fun t ↦ a + (b - a) / (1 + Real.exp (-t))
  exact contDiff_const.add (contDiff_const.div
    (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg))
    fun t ↦ by linarith [Real.exp_pos (-t)])

private theorem contDiffAt_logit1D {a b x : ℝ} (ha : a < x) (hb : x < b) :
    ContDiffAt ℝ ∞ (logit1D a b) x := by
  change ContDiffAt ℝ ∞ (fun y ↦ Real.log ((y - a) / (b - y))) x
  have hxa : 0 < x - a := sub_pos.mpr ha
  have hbx : 0 < b - x := sub_pos.mpr hb
  have hdiv : ContDiffAt ℝ ∞ (fun y ↦ (y - a) / (b - y)) x :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_const.sub contDiffAt_id) hbx.ne'
  exact hdiv.log (div_pos hxa hbx).ne'

/-- Explicit smooth diffeomorphism from `EuclideanSpace ℝ (Fin N)` onto an axis-aligned open box
`B.toOpens`, acting coordinatewise by the logistic function. -/
def diffeomorphEuclidean (B : OpenBox N) :
    EuclideanSpace ℝ (Fin N) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin N))⟯ B.toOpens := by
  let fwdRaw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm
      (fun i ↦ logistic1D (B.lower i) (B.upper i) (y i))
  let invRaw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm
      (fun i ↦ logit1D (B.lower i) (B.upper i) (x i))
  have hfwd_mem : ∀ y, fwdRaw y ∈ B.toOpens := fun y ↦ (B.mem_toOpens _).mpr fun i ↦ by
    simpa [fwdRaw] using logistic1D_mem (B.lt i) (y i)
  have hproj (i : Fin N) : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff
  have hfwd_smooth : ContDiff ℝ ∞ fwdRaw :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp <|
      contDiff_pi.mpr fun i ↦ (contDiff_logistic1D _ _).comp (hproj i)
  have hinv_smooth : ContDiffOn ℝ ∞ invRaw B.toOpens := fun x hx ↦ by
    have hx' := (B.mem_toOpens x).mp hx
    have hpi : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦
        fun i ↦ logit1D (B.lower i) (B.upper i) (y i)) x :=
      contDiffAt_pi.mpr fun i ↦ by
        have hcomp : ContDiffAt ℝ ∞
            (logit1D (B.lower i) (B.upper i) ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ y i) x :=
          (contDiffAt_logit1D (hx' i).1 (hx' i).2).comp x (hproj i).contDiffAt
        exact hcomp
    exact ((EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.contDiffAt.comp x hpi).contDiffWithinAt
  refine {
    toFun := fun y ↦ ⟨fwdRaw y, hfwd_mem y⟩
    invFun := fun x ↦ invRaw x.val
    left_inv := fun y ↦ by
      ext i
      simpa [fwdRaw, invRaw] using logit1D_logistic1D (B.lt i) (y i)
    right_inv := fun x ↦ by
      have hx' := (B.mem_toOpens x.val).mp x.property
      apply Subtype.ext
      ext i
      simpa [fwdRaw, invRaw] using logistic1D_logit1D (hx' i).1 (hx' i).2
    contMDiff_toFun :=
      (ContMDiff.subtypeVal_comp_iff B.toOpens (fun y ↦ ⟨fwdRaw y, hfwd_mem y⟩)).mp
        hfwd_smooth.contMDiff
    contMDiff_invFun := by
      intro x
      exact (hinv_smooth x.val x.property).contMDiffWithinAt.comp_of_eq
        (contMDiff_subtypeVal.contMDiffAt.contMDiffWithinAt (s := Set.univ))
        (fun y _ ↦ y.property) rfl
  }

end OpenBox

/-! ### Finite unions of open boxes and Mayer–Vietoris induction -/

/-- The open subset of `EuclideanSpace ℝ (Fin N)` given by the union of a list of open boxes. -/
def listBoxUnion {N : ℕ} (L : List (OpenBox N)) : Opens (EuclideanSpace ℝ (Fin N)) :=
  L.foldr (fun B U ↦ B.toOpens ⊔ U) ⊥

@[simp]
theorem listBoxUnion_nil (N : ℕ) : listBoxUnion ([] : List (OpenBox N)) = ⊥ := by
  rw [listBoxUnion]; rfl

@[simp]
theorem listBoxUnion_cons {N : ℕ} (B : OpenBox N) (L : List (OpenBox N)) :
    listBoxUnion (B :: L) = B.toOpens ⊔ listBoxUnion L := by
  rw [listBoxUnion, listBoxUnion]; rfl

/-- Intersecting a single open box with a union of `L` open boxes yields a union of at most
`L.length` open boxes. -/
theorem exists_listBoxUnion_inf {N : ℕ} (B : OpenBox N) (L : List (OpenBox N)) :
    ∃ L' : List (OpenBox N), L'.length ≤ L.length ∧
      B.toOpens ⊓ listBoxUnion L = listBoxUnion L' := by
  induction L with
  | nil =>
    exact ⟨[], le_rfl, by simp⟩
  | cons B' L ih =>
    obtain ⟨L', hlen, hEq⟩ := ih
    rcases B.inf_eq_bot_or_exists B' with hbot | ⟨B'', hbox⟩
    · refine ⟨L', le_trans hlen (Nat.le_succ _), ?_⟩
      rw [listBoxUnion_cons, inf_sup_left, hbot, bot_sup_eq, hEq]
    · refine ⟨B'' :: L', Nat.succ_le_succ hlen, ?_⟩
      rw [listBoxUnion_cons, inf_sup_left, hbox, hEq, listBoxUnion_cons]

/-- **Mayer–Vietoris induction for finite unions of open boxes.** Any property of open subsets
of `ℝ^N` holding for `⊥`, for every single open box, and passing from `U, V, U ⊓ V` to
`U ⊔ V`, holds for every finite union of open boxes. -/
theorem listBoxUnion_induction {N : ℕ}
    (P : Opens (EuclideanSpace ℝ (Fin N)) → Prop)
    (hbot : P ⊥)
    (hbox : ∀ B : OpenBox N, P B.toOpens)
    (hsup : ∀ U V : Opens (EuclideanSpace ℝ (Fin N)),
      P U → P V → P (U ⊓ V) → P (U ⊔ V)) :
    ∀ L : List (OpenBox N), P (listBoxUnion L) := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => exact hbot
    | cons B L' =>
      rw [listBoxUnion_cons]
      have hlen : L'.length < n := by simp [← hn]
      have hV : P (listBoxUnion L') := ih L'.length hlen L' rfl
      obtain ⟨L'', hle, hinf⟩ := exists_listBoxUnion_inf B L'
      have hUV : P (B.toOpens ⊓ listBoxUnion L') := by
        rw [hinf]
        exact ih L''.length (lt_of_le_of_lt hle hlen) L'' rfl
      exact hsup B.toOpens (listBoxUnion L') (hbox B) hV hUV

end OpenBox

/-! ### Empty manifolds, σ-compactness of open subsets, and Euclidean orientation -/

section BasicCases

/-- Standard orientation on `EuclideanSpace ℝ (Fin N)` induced by `EuclideanSpace.basisFun`. -/
def euclideanOrientation (N : ℕ) :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N)) (Fin N) :=
  Manifold.Orientation.model
    (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.orientation
    (by simp)

/-- Every open subset of `EuclideanSpace ℝ (Fin N)` is σ-compact. -/
scoped instance instSigmaCompactSpaceOpensEuclidean {N : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N))) : SigmaCompactSpace U :=
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  inferInstance

/-- On an empty manifold, every de Rham cohomology group is trivial. -/
theorem subsingleton_deRhamCohomology_of_isEmpty
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [IsEmpty M] (k : ℕ) :
    Subsingleton (deRhamCohomology I M k) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  have hφ : φ = 0 := Subtype.ext (Subtype.ext (funext fun x ↦ IsEmpty.elim ‹IsEmpty M› x))
  rw [hφ, map_zero]

/-- On an empty manifold, every compactly supported de Rham cohomology group is trivial. -/
theorem subsingleton_compactlySupportedDeRhamCohomology_of_isEmpty
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [IsEmpty M] (k : ℕ) :
    Subsingleton (compactlySupportedDeRhamCohomology I M k) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I k c
  have hφ : φ = 0 := Subtype.ext (Subtype.ext (funext fun x ↦ IsEmpty.elim ‹IsEmpty M› x))
  rw [hφ, map_zero]

end BasicCases

end TauCeti
