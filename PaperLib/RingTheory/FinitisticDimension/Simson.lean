module

public import PaperLib.RingTheory.FinitisticDimension.CardinalDimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.Flat.Basic

import PaperLib.Algebra.Algebra.Colimit.Exact
import PaperLib.RingTheory.FinitisticDimension.FlatDimension
import PaperLib.RingTheory.Flat.Lazard
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Eklof's Filtration Lemma and Simson's Flat Projective Dimension Theorem

This module establishes Eklof's filtration lemma for `Ext^{n+1}` and projective dimension along
continuous well-ordered submodule filtrations, and deduces Simson's 1974 theorem bounding the
projective dimension of arbitrary flat modules over cardinal-bounded commutative rings in Lean with
standard axioms:

1. **Eklof's Filtration Lemma**: for any associative unital ring `R` (`[Small.{v} R]`) and any
   continuous well-ordered submodule filtration `(F α)_{α ≤ κ}` of an `R`-module `M`,
   `ModuleCat.subsingleton_ext_succ_of_smooth_filtration` proves that `Ext^{n+1}(M, N)` vanishes
   whenever `Ext^{n+1}(F (α + 1) ⧸ F α, N)` vanishes for every `α < κ`, and
   `ModuleCat.hasProjectiveDimensionLE_of_smooth_filtration` deduces `pd_R M ≤ n` whenever every
   successive quotient has `pd_R (F (α + 1) ⧸ F α) ≤ n`.
2. **Simson's Theorem (1974)**: `ModuleCat.hasProjectiveDimensionLE_succ_of_flat_of_card_le_aleph`
   proves that over any commutative ring `R : Type u` with `#R ≤ ℵ_m` (`m : ℕ`), *every* flat
   `R`-module `F : Type v` (in any universe `v`, with no cardinality restriction on `F`) satisfies
   `pd_R F ≤ m + 1`.

## Main declarations

* `ModuleCat.subsingleton_ext_succ_of_smooth_filtration`: Eklof's `Ext^{n+1}` vanishing theorem for
  continuous ordinal submodule filtrations.
* `ModuleCat.hasProjectiveDimensionLE_of_smooth_filtration`: Eklof's projective-dimension bound for
  continuous ordinal submodule filtrations.
* `ModuleCat.hasProjectiveDimensionLE_succ_of_flat_of_card_le_aleph`: Simson's theorem (1974)
  bounding the projective dimension of arbitrary flat modules over commutative rings of cardinality
  at most `ℵ_m`.
-/

@[expose] public section

open CategoryTheory Limits Abelian Cardinal
open scoped Ordinal

/-! ### 1. Eklof's Filtration Lemma -/

section Eklof

universe u v w

private lemma exists_lift_of_subsingleton_ext_one {R : Type u} [Ring R] [Small.{v} R]
    {W : ModuleCat.{v} R} {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    [Subsingleton (Ext W S.X₁ 1)] (d : W ⟶ S.X₃) :
    ∃ l : W ⟶ S.X₂, l ≫ S.g = d := by
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ W hS (Ext.mk₀ d) (zero_add 1)
    (Subsingleton.eq_zero _)
  obtain ⟨l, rfl⟩ := (Ext.mk₀_bijective W S.X₂).2 x₂
  exact ⟨l, (Ext.mk₀_bijective W S.X₃).1 ((Ext.mk₀_comp_mk₀ l S.g).symm.trans hx₂)⟩

private lemma subsingleton_ext_one_of_forall_lift {R : Type u} [Ring R] [Small.{v} R]
    {W : ModuleCat.{v} R} {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    [CategoryTheory.Injective S.X₂]
    (hlift : ∀ d : W ⟶ S.X₃, ∃ l : W ⟶ S.X₂, l ≫ S.g = d) :
    Subsingleton (Ext W S.X₁ 1) := by
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ W hS e (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨d, rfl⟩ := (Ext.mk₀_bijective W S.X₃).2 x₃
  obtain ⟨l, rfl⟩ := hlift d
  rw [← Ext.mk₀_comp_mk₀ l S.g, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

private noncomputable def glueDirSubmoduleMap {R : Type u} [Ring R]
    {M E : Type v} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    {F : Ordinal.{w} → Submodule R M} (hmono : Monotone F)
    {α : Ordinal.{w}} (hlim : Order.IsSuccLimit α) (hFlim : F α = ⨆ β < α, F β)
    (f : ∀ β < α, F β →ₗ[R] E)
    (hcomp : ∀ ⦃β₁ β₂ : Ordinal.{w}⦄ (h₁ : β₁ < α) (h₂ : β₂ < α) (hle : β₁ ≤ β₂) (x : F β₁),
      f β₂ h₂ ⟨x.val, hmono hle x.property⟩ = f β₁ h₁ x) :
    F α →ₗ[R] E := by
  have hex (x : F α) : ∃ β < α, x.val ∈ F β := by
    have hx : x.val ∈ ⨆ β : {β : Ordinal.{w} // β < α}, F β.val := by
      simpa [iSup_subtype] using hFlim ▸ x.property
    have : Nonempty {β : Ordinal.{w} // β < α} := ⟨⟨0, hlim.pos⟩⟩
    obtain ⟨⟨β, hβ⟩, hxβ⟩ := (Submodule.mem_iSup_of_directed _ fun a b ↦
      ⟨max a b, hmono (Subtype.coe_le_coe.mpr (le_max_left a b)),
        hmono (Subtype.coe_le_coe.mpr (le_max_right a b))⟩).mp hx
    exact ⟨β, hβ, hxβ⟩
  have hval_eq (x : F α) (β : Ordinal.{w}) (hβ : β < α) (hxβ : x.val ∈ F β) :
      f (hex x).choose (hex x).choose_spec.1 ⟨x.val, (hex x).choose_spec.2⟩ =
        f β hβ ⟨x.val, hxβ⟩ := by
    set β₀ := (hex x).choose
    have hβ₀ : β₀ < α := (hex x).choose_spec.1
    rcases le_total β₀ β with hle | hle
    · exact (hcomp hβ₀ hβ hle ⟨x.val, (hex x).choose_spec.2⟩).symm
    · exact hcomp hβ hβ₀ hle ⟨x.val, hxβ⟩
  refine
    { toFun := fun x ↦ f (hex x).choose (hex x).choose_spec.1 ⟨x.val, (hex x).choose_spec.2⟩
      map_add' := fun x y ↦ ?_
      map_smul' := fun r x ↦ ?_ }
  · obtain ⟨β₁, hβ₁, hx₁⟩ := hex x
    obtain ⟨β₂, hβ₂, hy₂⟩ := hex y
    let β := max β₁ β₂
    have hβ : β < α := max_lt hβ₁ hβ₂
    have hxβ : x.val ∈ F β := hmono (le_max_left _ _) hx₁
    have hyβ : y.val ∈ F β := hmono (le_max_right _ _) hy₂
    rw [hval_eq x β hβ hxβ, hval_eq y β hβ hyβ, hval_eq (x + y) β hβ ((F β).add_mem hxβ hyβ),
      ← map_add]
    rfl
  · obtain ⟨β, hβ, hxβ⟩ := hex x
    rw [hval_eq x β hβ hxβ, hval_eq (r • x) β hβ ((F β).smul_mem r hxβ), ← map_smul]
    rfl

private lemma glueDirSubmoduleMap_apply {R : Type u} [Ring R]
    {M E : Type v} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    {F : Ordinal.{w} → Submodule R M} (hmono : Monotone F)
    {α : Ordinal.{w}} (hlim : Order.IsSuccLimit α) (hFlim : F α = ⨆ β < α, F β)
    (f : ∀ β < α, F β →ₗ[R] E)
    (hcomp : ∀ ⦃β₁ β₂ : Ordinal.{w}⦄ (h₁ : β₁ < α) (h₂ : β₂ < α) (hle : β₁ ≤ β₂) (x : F β₁),
      f β₂ h₂ ⟨x.val, hmono hle x.property⟩ = f β₁ h₁ x)
    {β : Ordinal.{w}} (hβ : β < α) (x : F β) :
    glueDirSubmoduleMap hmono hlim hFlim f hcomp ⟨x.val, hmono hβ.le x.property⟩ = f β hβ x := by
  dsimp only [glueDirSubmoduleMap, LinearMap.coe_mk, AddHom.coe_mk]
  set y : F α := ⟨x.val, hmono hβ.le x.property⟩
  rcases le_total _ β with hle | hle
  · exact (hcomp _ hβ hle _).symm
  · exact hcomp hβ _ hle x

/-- **Eklof's Filtration Lemma (`Ext` form)**: over any ring `R` (`[Small.{v} R]`), if an `R`-module
`M` admits a monotone ordinal-indexed submodule filtration `(F α)_{α ≤ κ}` with `F 0 = ⊥`,
`F α = ⨆ β < α, F β` at limit ordinals `α ≤ κ`, and `F κ = ⊤`, such that
`Ext^{n+1}(F (α + 1) ⧸ F α, N)` is subsingleton for every `α < κ`, then `Ext^{n+1}(M, N)` is
subsingleton. -/
theorem ModuleCat.subsingleton_ext_succ_of_smooth_filtration {R : Type u} [Ring R] [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] {κ : Ordinal.{w}}
    (F : Ordinal.{w} → Submodule R M) (hmono : Monotone F) (hzero : F 0 = ⊥)
    (hlim : ∀ ⦃α : Ordinal.{w}⦄, α ≤ κ → Order.IsSuccLimit α → F α = ⨆ β < α, F β)
    (htop : F κ = ⊤) (N : ModuleCat.{v} R) (n : ℕ)
    (hsucc : ∀ α < κ,
      Subsingleton (Ext (ModuleCat.of R (F (α + 1) ⧸ (F α).comap (F (α + 1)).subtype)) N (n + 1))) :
    Subsingleton (Ext (ModuleCat.of R M) N (n + 1)) := by
  classical
  induction n generalizing N with
  | zero =>
    let ⟨ip⟩ := EnoughInjectives.presentation N
    have : CategoryTheory.Injective ip.J := ip.injective
    have : Mono ip.f := ip.mono
    let S : ShortComplex (ModuleCat.{v} R) := ShortComplex.mk ip.f (cokernel.π ip.f)
      (cokernel.condition ip.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ip.f }
    have : CategoryTheory.Injective S.X₂ := ip.injective
    have hEinj : Module.Injective R S.X₂ := Module.injective_module_of_injective_object R S.X₂
    refine subsingleton_ext_one_of_forall_lift hS fun g ↦ ?_
    let extendStep (β : Ordinal.{w}) (hβ : β < κ) (fβ : F β →ₗ[R] S.X₂)
        (hfβ : S.g.hom.comp fβ = g.hom.comp (F β).subtype) :
        { f1 : F (β + 1) →ₗ[R] S.X₂ //
          S.g.hom.comp f1 = g.hom.comp (F (β + 1)).subtype ∧
          f1.comp (Submodule.inclusion (hmono (Order.succ_eq_add_one β ▸ Order.le_succ β))) =
            fβ } := by
      let incl : F β →ₗ[R] F (β + 1) :=
        Submodule.inclusion (hmono (Order.succ_eq_add_one β ▸ Order.le_succ β))
      have hincl : Function.Injective incl := Submodule.inclusion_injective _
      let h0 : F (β + 1) →ₗ[R] S.X₂ := (hEinj.out incl hincl fβ).choose
      have hh0 : ∀ x : F β, h0 (incl x) = fβ x := (hEinj.out incl hincl fβ).choose_spec
      let K : Submodule R (F (β + 1)) := (F β).comap (F (β + 1)).subtype
      let diff : F (β + 1) →ₗ[R] S.X₃ := g.hom.comp (F (β + 1)).subtype - S.g.hom.comp h0
      have hker : K ≤ LinearMap.ker diff := fun x hx ↦ LinearMap.mem_ker.mpr <| by
        have hxβ : x.val ∈ F β := hx
        have h1 : S.g.hom (h0 x) = S.g.hom (fβ ⟨x.val, hxβ⟩) :=
          congrArg S.g.hom ((congrArg h0 (rfl : x = incl ⟨x.val, hxβ⟩)).trans (hh0 ⟨x.val, hxβ⟩))
        have h2 : S.g.hom (fβ ⟨x.val, hxβ⟩) = g.hom x.val := LinearMap.congr_fun hfβ ⟨x.val, hxβ⟩
        simp [diff, h1, h2]
      let dbar : (F (β + 1) ⧸ K) →ₗ[R] S.X₃ := K.liftQ diff hker
      have : Subsingleton (Ext (ModuleCat.of R (F (β + 1) ⧸ K)) S.X₁ 1) := hsucc β hβ
      let l : (F (β + 1) ⧸ K) →ₗ[R] S.X₂ :=
        (exists_lift_of_subsingleton_ext_one hS (ModuleCat.ofHom dbar)).choose.hom
      have hl : S.g.hom.comp l = dbar := ModuleCat.hom_ext_iff.mp
        (exists_lift_of_subsingleton_ext_one hS (ModuleCat.ofHom dbar)).choose_spec
      refine ⟨h0 + l.comp K.mkQ, LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
      · simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
        have hlx : S.g.hom (l (K.mkQ x)) = diff x := LinearMap.congr_fun hl (K.mkQ x)
        rw [hlx]; simp [diff]
      · change h0 (incl x) + l (K.mkQ (incl x)) = fβ x
        have hkx : K.mkQ (incl x) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr x.property
        rw [hh0 x, hkx, map_zero, add_zero]
    let fMap (α : Ordinal.{w}) : F α →ₗ[R] S.X₂ :=
      Ordinal.limitRecOn α 0
        (fun β fβ ↦ if hβ : β < κ then
          if hfβ : S.g.hom.comp fβ = g.hom.comp (F β).subtype then (extendStep β hβ fβ hfβ).val
          else 0 else 0)
        (fun α hlimα ih ↦ if hα : α ≤ κ then
          if hcomp : ∀ ⦃β₁ β₂ : Ordinal.{w}⦄ (h₁ : β₁ < α) (h₂ : β₂ < α) (hle : β₁ ≤ β₂)
              (x : F β₁), ih β₂ h₂ ⟨x.val, hmono hle x.property⟩ = ih β₁ h₁ x then
            glueDirSubmoduleMap hmono hlimα (hlim hα hlimα) ih hcomp
          else 0 else 0)
    have hfMap (α : Ordinal.{w}) : α ≤ κ → S.g.hom.comp (fMap α) = g.hom.comp (F α).subtype ∧
        ∀ β (hβα : β ≤ α), (fMap α).comp (Submodule.inclusion (hmono hβα)) = fMap β := by
      induction α using Ordinal.limitRecOn with
      | zero =>
        intro _
        have hf0 : fMap 0 = 0 := by dsimp only [fMap]; rw [Ordinal.limitRecOn_zero]
        refine ⟨LinearMap.ext fun x ↦ ?_, fun β hβ0 ↦ ?_⟩
        · have hx0 : x.val = 0 := (Submodule.mem_bot R).mp (hzero ▸ x.property)
          simp [hf0, hx0]
        · obtain rfl := nonpos_iff_eq_zero.mp hβ0
          ext x; simp [hf0]
      | add_one β ih =>
        intro hβ1
        have hβ : β < κ := (Order.succ_eq_add_one β ▸ Order.lt_succ β).trans_le hβ1
        obtain ⟨hgβ, hcompβ⟩ := ih hβ.le
        have hfβ1 : fMap (β + 1) = (extendStep β hβ (fMap β) hgβ).val := by
          dsimp only [fMap]; rw [Ordinal.limitRecOn_add_one]
          change (if h : β < κ then
            if hf : S.g.hom.comp (fMap β) = g.hom.comp (F β).subtype then
              (extendStep β h (fMap β) hf).val else 0 else 0) = _
          simp only [hβ, hgβ, dite_true]; rfl
        refine ⟨hfβ1 ▸ (extendStep β hβ (fMap β) hgβ).property.1, fun γ hγ ↦ ?_⟩
        rcases eq_or_lt_of_le hγ with rfl | hγlt
        · ext x; rfl
        · have hγle : γ ≤ β := Order.le_of_lt_succ (Order.succ_eq_add_one β ▸ hγlt)
          ext x
          have h1 := LinearMap.congr_fun (extendStep β hβ (fMap β) hgβ).property.2
            ⟨x.val, hmono hγle x.property⟩
          have h2 := LinearMap.congr_fun (hcompβ γ hγle) x
          rw [LinearMap.comp_apply, hfβ1]
          exact h1.trans h2
      | limit α hlimα ih =>
        intro hα
        have hcomp : ∀ ⦃β₁ β₂ : Ordinal.{w}⦄ (_h₁ : β₁ < α) (_h₂ : β₂ < α) (hle : β₁ ≤ β₂)
            (x : F β₁), fMap β₂ ⟨x.val, hmono hle x.property⟩ = fMap β₁ x := fun β₁ β₂ _ h₂ hle x ↦
          LinearMap.congr_fun ((ih β₂ h₂ (h₂.le.trans hα)).2 β₁ hle) x
        have hfα : fMap α = glueDirSubmoduleMap hmono hlimα (hlim hα hlimα)
            (fun β _ ↦ fMap β) hcomp := by
          dsimp only [fMap]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlimα]
          change (if h : α ≤ κ then
            if hc : ∀ ⦃β₁ β₂ : Ordinal.{w}⦄ (_h₁ : β₁ < α) (_h₂ : β₂ < α) (hle : β₁ ≤ β₂)
                (x : F β₁), fMap β₂ ⟨x.val, hmono hle x.property⟩ = fMap β₁ x then
              glueDirSubmoduleMap hmono hlimα (hlim h hlimα) (fun β _ ↦ fMap β) hc
            else 0 else 0) = _
          rw [dite_eq_left hα, dite_eq_left hcomp]
        have hcompat_lt (β : Ordinal.{w}) (hβα : β < α) :
            (fMap α).comp (Submodule.inclusion (hmono hβα.le)) = fMap β :=
          LinearMap.ext fun x ↦ by
            rw [hfα, LinearMap.comp_apply]
            exact glueDirSubmoduleMap_apply hmono hlimα (hlim hα hlimα) _ hcomp hβα x
        refine ⟨LinearMap.ext fun x ↦ ?_, fun β hβα ↦ ?_⟩
        · have hx : x.val ∈ ⨆ β : {β : Ordinal.{w} // β < α}, F β.val := by
            simpa [iSup_subtype] using (hlim hα hlimα) ▸ x.property
          have : Nonempty {β : Ordinal.{w} // β < α} := ⟨⟨0, hlimα.pos⟩⟩
          obtain ⟨⟨β, hβα⟩, hxβ⟩ := (Submodule.mem_iSup_of_directed _ fun a b ↦
            ⟨max a b, hmono (Subtype.coe_le_coe.mpr (le_max_left a b)),
              hmono (Subtype.coe_le_coe.mpr (le_max_right a b))⟩).mp hx
          have hx_eq : x = Submodule.inclusion (hmono hβα.le) ⟨x.val, hxβ⟩ := rfl
          rw [hx_eq, LinearMap.comp_apply,
            show fMap α (Submodule.inclusion (hmono hβα.le) ⟨x.val, hxβ⟩) = fMap β ⟨x.val, hxβ⟩ from
              LinearMap.congr_fun (hcompat_lt β hβα) ⟨x.val, hxβ⟩]
          exact LinearMap.congr_fun (ih β hβα (hβα.le.trans hα)).1 ⟨x.val, hxβ⟩
        · rcases eq_or_lt_of_le hβα with rfl | hlt
          · ext x; rfl
          · exact hcompat_lt β hlt
    let topEquiv : M ≃ₗ[R] F κ := (LinearEquiv.ofTop (F κ) htop).symm
    refine ⟨ModuleCat.ofHom ((fMap κ).comp topEquiv.toLinearMap), ModuleCat.hom_ext <|
      LinearMap.ext fun m ↦ ?_⟩
    have hm := LinearMap.congr_fun (hfMap κ le_rfl).1 (topEquiv m)
    simpa [topEquiv] using hm
  | succ n ih =>
    let ⟨ip⟩ := EnoughInjectives.presentation N
    have : CategoryTheory.Injective ip.J := ip.injective
    have : Mono ip.f := ip.mono
    let S : ShortComplex (ModuleCat.{v} R) := ShortComplex.mk ip.f (cokernel.π ip.f)
      (cokernel.condition ip.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ip.f }
    have : CategoryTheory.Injective S.X₂ := ip.injective
    have hZ : Subsingleton (Ext (ModuleCat.of R M) S.X₃ (n + 1)) := by
      refine ih S.X₃ fun α hα ↦ subsingleton_of_forall_eq 0 fun z ↦ ?_
      have : Subsingleton
          (Ext (ModuleCat.of R (F (α + 1) ⧸ (F α).comap (F (α + 1)).subtype)) S.X₁ (n + 2)) :=
        hsucc α hα
      obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS z (rfl : (n + 1) + 1 = n + 2)
        (Subsingleton.eq_zero _)
      rw [w.eq_zero_of_injective, Ext.zero_comp]
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _)
      (rfl : (n + 1) + 1 = n + 2)
    rw [Subsingleton.elim z 0, Ext.zero_comp]

/-- **Eklof's Filtration Lemma (projective dimension form)**: over any ring `R` (`[Small.{v} R]`),
if an `R`-module `M` admits a monotone ordinal-indexed submodule filtration `(F α)_{α ≤ κ}` with
`F 0 = ⊥`, `F α = ⨆ β < α, F β` at limit ordinals `α ≤ κ`, and `F κ = ⊤`, such that every
successive quotient `F (α + 1) ⧸ F α` (`α < κ`) has `HasProjectiveDimensionLE ... n`, then `M`
satisfies `HasProjectiveDimensionLE (ModuleCat.of R M) n`. -/
theorem ModuleCat.hasProjectiveDimensionLE_of_smooth_filtration {R : Type u} [Ring R] [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] {κ : Ordinal.{w}}
    (F : Ordinal.{w} → Submodule R M) (hmono : Monotone F) (hzero : F 0 = ⊥)
    (hlim : ∀ ⦃α : Ordinal.{w}⦄, α ≤ κ → Order.IsSuccLimit α → F α = ⨆ β < α, F β)
    (htop : F κ = ⊤) (n : ℕ)
    (hsucc : ∀ α < κ,
      HasProjectiveDimensionLE
        (ModuleCat.of R (F (α + 1) ⧸ (F α).comap (F (α + 1)).subtype)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  refine hasProjectiveDimensionLT_of_enoughInjectives (ModuleCat.of R M) (n + 1) fun N ↦
    ModuleCat.subsingleton_ext_succ_of_smooth_filtration F hmono hzero hlim htop N n fun α hα ↦ ?_
  have := hsucc α hα
  exact subsingleton_of_forall_eq 0 fun e ↦ e.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl

end Eklof

/-! ### 2. Simson's Theorem on Flat Modules over Cardinal-Bounded Rings -/

section Simson

universe u v w

private lemma card_fin_arrow_le_aleph {X : Type w} {m : ℕ}
    (hX : #X ≤ ℵ_ (m : Ordinal.{w})) (k : ℕ) :
    #(Fin k → X) ≤ ℵ_ (m : Ordinal.{w}) := by
  have hinf : ℵ₀ ≤ ℵ_ (m : Ordinal.{w}) := Cardinal.aleph0_le_aleph _
  rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast]
  exact (Cardinal.power_le_power_right hX).trans (Cardinal.power_nat_le hinf)

private lemma card_arrow_finiteFreePresentation_le_aleph {R M : Type w} [CommRing R]
    [AddCommGroup M] [Module R M] {m : ℕ}
    (hR : #R ≤ ℵ_ (m : Ordinal.{w})) (hM : #M ≤ ℵ_ (m : Ordinal.{w})) :
    #(Arrow (Module.FiniteFreePresentation R M)) ≤ ℵ_ (m : Ordinal.{w}) := by
  have hinf : ℵ₀ ≤ ℵ_ (m : Ordinal.{w}) := Cardinal.aleph0_le_aleph _
  let raw := Σ p : ℕ × ℕ, (Fin p.2 → M) × (Fin p.1 → Fin p.2 → R)
  let enc : Arrow (Module.FiniteFreePresentation R M) → raw := fun a ↦
    ⟨⟨a.left.rank, a.right.rank⟩,
      fun j ↦ a.right.hom (Finsupp.single j 1),
      fun i j ↦ a.hom.linearMap (Finsupp.single i 1) j⟩
  have henc : Function.Injective enc := by
    intro a b h
    rcases a with ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ⟨l, hl⟩⟩
    rcases b with ⟨⟨n₁', h₁'⟩, ⟨n₂', h₂'⟩, ⟨l', hl'⟩⟩
    have hrank : (n₁, n₂) = (n₁', n₂') := congrArg Sigma.fst h
    rcases Prod.mk.inj hrank with ⟨rfl, rfl⟩
    have hpair := eq_of_heq (Sigma.ext_iff.mp h).2
    have hv : (fun j : Fin n₂ ↦ h₂ (Finsupp.single j 1)) =
        fun j : Fin n₂ ↦ h₂' (Finsupp.single j 1) := congrArg Prod.fst hpair
    have hA : (fun (i : Fin n₁) (j : Fin n₂) ↦ l (Finsupp.single i 1) j) =
        fun (i : Fin n₁) (j : Fin n₂) ↦ l' (Finsupp.single i 1) j := congrArg Prod.snd hpair
    have hh₂ : h₂ = h₂' := by
      apply Finsupp.lhom_ext'; intro j; apply LinearMap.ext_ring
      exact congrFun hv j
    have hll : l = l' := by
      apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext_ring
      ext j; exact congrFun (congrFun hA i) j
    subst hh₂ hll
    have hh₁ : h₁ = h₁' := hl.symm.trans hl'
    subst hh₁
    rfl
  refine (Cardinal.mk_le_of_injective henc).trans ?_
  rw [Cardinal.mk_sigma]
  have hterm (p : ℕ × ℕ) :
      #((Fin p.2 → M) × (Fin p.1 → Fin p.2 → R)) ≤ ℵ_ (m : Ordinal.{w}) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (card_fin_arrow_le_aleph hM p.2)
      (card_fin_arrow_le_aleph (card_fin_arrow_le_aleph hR p.2) p.1)).trans
      (by rw [Cardinal.mul_eq_self hinf])
  have hidx : Cardinal.lift.{w, 0} #(ℕ × ℕ) ≤ ℵ_ (m : Ordinal.{w}) :=
    (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans (by simp)
  refine (Cardinal.sum_le_lift_mk_mul_iSup _).trans ?_
  refine (mul_le_mul' hidx (ciSup_le' fun p ↦ by simpa using hterm p)).trans ?_
  rw [Cardinal.mul_eq_self hinf]

private lemma card_diagramWithUniqueTerminal_le_aleph {J : Type w} [SmallCategory J] {m : ℕ}
    (hObj : #J ≤ ℵ_ (m : Ordinal.{w})) (hArr : #(Arrow J) ≤ ℵ_ (m : Ordinal.{w})) :
    #(IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal J Cardinal.aleph0.{w}) ≤
      ℵ_ (m : Ordinal.{w}) := by
  have hinf : ℵ₀ ≤ ℵ_ (m : Ordinal.{w}) := Cardinal.aleph0_le_aleph _
  let DType := IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal J
    Cardinal.aleph0.{w}
  let enc : DType → {s : Set (Arrow J) // s.Finite} × {t : Set J // t.Finite} := fun D ↦
    ⟨⟨D.W.toSet, (hasCardinalLT_aleph0_iff _).mp D.hW⟩,
      ⟨{j : J | D.P j}, (hasCardinalLT_aleph0_iff _).mp D.hP⟩⟩
  have henc : Function.Injective enc := fun D₁ D₂ h ↦ by
    have h1 : D₁.W.toSet = D₂.W.toSet := congrArg (Subtype.val ∘ Prod.fst) h
    have h2 : {j : J | D₁.P j} = {j : J | D₂.P j} := congrArg (Subtype.val ∘ Prod.snd) h
    refine IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal.ext
      (J := J) (κ := Cardinal.aleph0.{w}) ?_ (funext fun j ↦ propext (Set.ext_iff.mp h2 j))
    ext i j f
    simpa [MorphismProperty.arrow_mk_mem_toSet_iff] using Set.ext_iff.mp h1 (Arrow.mk f)
  have hfinSet {X : Type w} (hX : #X ≤ ℵ_ (m : Ordinal.{w})) :
      #{s : Set X // s.Finite} ≤ ℵ_ (m : Ordinal.{w}) := by
    classical
    have eqv : {s : Set X // s.Finite} ≃ Finset X :=
      { toFun := fun s ↦ s.property.toFinset
        invFun := fun s ↦ ⟨(s : Set X), s.finite_toSet⟩
        left_inv := fun s ↦ Subtype.ext (Set.Finite.coe_toFinset s.property)
        right_inv := fun s ↦ Finset.coe_inj.mp (Set.Finite.coe_toFinset s.finite_toSet) }
    rw [Cardinal.mk_congr eqv]
    by_cases hXinf : Infinite X
    · rwa [Cardinal.mk_finset_of_infinite]
    · rw [not_infinite_iff_finite] at hXinf
      exact (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le.trans hinf
  refine (Cardinal.mk_le_of_injective henc).trans ?_
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' (hfinSet hArr) (hfinSet hObj)).trans (by rw [Cardinal.mul_eq_self hinf])

private lemma hasProjectiveDimensionLE_succ_of_flat_of_both_card_le_aleph
    {R F : Type w} [CommRing R] [AddCommGroup F] [Module R F] [Module.Flat R F] (m : ℕ)
    (hR : #R ≤ ℵ_ (m : Ordinal.{w})) (hF : #F ≤ ℵ_ (m : Ordinal.{w})) :
    HasProjectiveDimensionLE (ModuleCat.of R F) (m + 1) := by
  classical
  have hinf : ℵ₀ ≤ ℵ_ (m : Ordinal.{w}) := Cardinal.aleph0_le_aleph _
  let J := Module.FiniteFreePresentation R F
  have hArrJ : #(Arrow J) ≤ ℵ_ (m : Ordinal.{w}) :=
    card_arrow_finiteFreePresentation_le_aleph hR hF
  have hObjJ : #J ≤ ℵ_ (m : Ordinal.{w}) :=
    (Cardinal.mk_le_of_injective (f := fun P : J ↦ Arrow.mk (𝟙 P)) fun P₁ P₂ h ↦
      congrArg Arrow.left h).trans hArrJ
  let T := Cardinal.aleph0.{w}.ord.ToType
  have hT_cnt : Countable T := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Cardinal.card_ord]
  have hT_card : #T ≤ ℵ_ (m : Ordinal.{w}) := Cardinal.mk_le_aleph0.trans hinf
  have hNoMax : NoMaxOrder T := Cardinal.noMaxOrder le_rfl
  have hJT : ∀ x : J × T, ∃ (y : J × T) (_ : x ⟶ y), IsEmpty (y ⟶ x) := fun ⟨j, t⟩ ↦
    ⟨⟨j, Order.succ t⟩, (𝟙 j, homOfLE (Order.le_succ t)),
      ⟨fun ⟨_, f⟩ ↦ not_isMax t (Order.max_of_succ_le (leOfHom f))⟩⟩
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsFiltered T := by
    rw [← isCardinalFiltered_aleph0_iff.{w}]
    infer_instance
  have _ : IsCardinalFiltered (J × T) Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff.{w} (J × T)).mpr inferInstance
  let α := IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal (J × T)
    Cardinal.aleph0.{w}
  have _ : IsCardinalFiltered α Cardinal.aleph0.{w} :=
    IsCardinalFiltered.exists_cardinal_directed.isCardinalFiltered (J × T) Cardinal.aleph0.{w} hJT
  have _ : IsFiltered α := (isCardinalFiltered_aleph0_iff.{w} α).mp inferInstance
  have _ : IsDirectedOrder α := ⟨(IsFiltered.isDirectedOrder α).directed⟩
  have _ : Nonempty α := IsFiltered.nonempty
  have _ : (IsCardinalFiltered.exists_cardinal_directed.functor (J × T)
      Cardinal.aleph0.{w}).Final :=
    IsCardinalFiltered.exists_cardinal_directed.final_functor (J × T) Cardinal.aleph0.{w} hJT
  let G : α ⥤ J := IsCardinalFiltered.exists_cardinal_directed.functor (J × T)
    Cardinal.aleph0.{w} ⋙ CategoryTheory.Prod.fst J T
  have _ : G.Final := Functor.final_comp _ _
  have hObjJT : #(J × T) ≤ ℵ_ (m : Ordinal.{w}) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hObjJ hT_card).trans (by rw [Cardinal.mul_eq_self hinf])
  have hArrJT : #(Arrow (J × T)) ≤ ℵ_ (m : Ordinal.{w}) := by
    let toPair : Arrow (J × T) → Arrow J × {p : T × T // p.1 ≤ p.2} := fun a ↦
      ⟨Arrow.mk a.hom.1, ⟨(a.left.2, a.right.2), leOfHom a.hom.2⟩⟩
    have hinj : Function.Injective toPair := by
      rintro ⟨⟨j₁, t₁⟩, ⟨j₂, t₂⟩, ⟨f₁, f₂⟩⟩ ⟨⟨j₁', t₁'⟩, ⟨j₂', t₂'⟩, ⟨f₁', f₂'⟩⟩ h
      have h1 : Arrow.mk f₁ = Arrow.mk f₁' := congrArg Prod.fst h
      have h2 : (t₁, t₂) = (t₁', t₂') := congrArg (Subtype.val ∘ Prod.snd) h
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      have hj1 : j₁ = j₁' := congrArg Arrow.left h1
      have hj2 : j₂ = j₂' := congrArg Arrow.right h1
      subst hj1 hj2
      have hf1 : f₁ = f₁' := by
        cases h1; rfl
      subst hf1
      have hf2 : f₂ = f₂' := Subsingleton.elim _ _
      subst hf2
      rfl
    have hPairT : #{p : T × T // p.1 ≤ p.2} ≤ ℵ_ (m : Ordinal.{w}) :=
      (Cardinal.mk_subtype_le _).trans (by
        rw [Cardinal.mk_prod, Cardinal.lift_id]
        exact (mul_le_mul' hT_card hT_card).trans (by rw [Cardinal.mul_eq_self hinf]))
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hArrJ hPairT).trans (by rw [Cardinal.mul_eq_self hinf])
  have hα_card : #α ≤ ℵ_ (m : Ordinal.{w}) :=
    card_diagramWithUniqueTerminal_le_aleph hObjJT hArrJT
  let _ : DirectedSystem (fun a : α ↦ Fin (G.obj a).rank →₀ R)
      (Module.FiniteFreePresentation.pullbackTransition G · · ·) :=
    Module.FiniteFreePresentation.instDirectedSystemPullback G
  have _ : HasProjectiveDimensionLE
      (ModuleCat.of R (Module.DirectLimit (fun a : α ↦ Fin (G.obj a).rank →₀ R)
        (Module.FiniteFreePresentation.pullbackTransition G))) (m + 1) :=
    ModuleCat.hasProjectiveDimensionLE_succ_of_directed_projective m hα_card _ _
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of R (Module.DirectLimit (fun a : α ↦ Fin (G.obj a).rank →₀ R)
      (Module.FiniteFreePresentation.pullbackTransition G)))
    (N := ModuleCat.of R F)
    (Module.FiniteFreePresentation.directLimitLinearEquiv G) (m + 1)

private lemma flat_quotient_of_pure_criterion {R G : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [Module.Flat R G] (Q : Submodule R G)
    (hpure : ∀ (n : ℕ) (c : Fin n → R) (q : Q),
      (∃ x : Fin n → G, (q : G) = ∑ i, c i • x i) →
      ∃ y : Fin n → Q, (q : G) = ∑ i, c i • (y i : G)) :
    Module.Flat R (G ⧸ Q) := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {xbar} hrel ↦ ?_
  choose x hx using fun i ↦ Submodule.Quotient.mk_surjective Q (xbar i)
  have hmem : ∑ i, f i • x i ∈ Q := by
    rw [← Submodule.Quotient.mk_eq_zero Q]
    change Q.mkQ (∑ i, f i • x i) = 0
    simp only [map_sum, map_smul]
    simpa [Submodule.mkQ_apply, hx] using hrel
  obtain ⟨y, hy⟩ := hpure l f ⟨∑ i, f i • x i, hmem⟩ ⟨x, rfl⟩
  let x' : Fin l → G := fun i ↦ x i - (y i : G)
  have hx'_sum : ∑ i, f i • x' i = 0 := by
    simp only [x', smul_sub, Finset.sum_sub_distrib, ← hy, sub_self]
  obtain ⟨k, b, z, hxz, hfb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx'_sum
  refine ⟨k, b, fun t ↦ Q.mkQ (z t), fun i ↦ ?_, hfb⟩
  have hmk : Q.mkQ (x' i) = xbar i := by
    change Submodule.Quotient.mk (x i - (y i : G)) = xbar i
    rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero Q).mpr
        (y i).property, sub_zero, hx i]
  rw [← hmk, hxz i, map_sum]
  simp only [map_smul]

private lemma card_span_le_aleph {R G : Type w} [Semiring R] [AddCommMonoid G] [Module R G]
    {m : ℕ} (hR : #R ≤ ℵ_ (m : Ordinal.{w})) {T : Set G} (hT : #↥T ≤ ℵ_ (m : Ordinal.{w})) :
    #↥(Submodule.span R T) ≤ ℵ_ (m : Ordinal.{w}) := by
  have hinf : ℵ₀ ≤ ℵ_ (m : Ordinal.{w}) := Cardinal.aleph0_le_aleph _
  let raw := Σ n : ℕ, (Fin n → R) × (Fin n → T)
  let eval : raw → Submodule.span R T := fun ⟨n, c, t⟩ ↦
    ⟨∑ i : Fin n, c i • (t i).val,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (t i).property)⟩
  have hsurj : Function.Surjective eval := by
    rintro ⟨g, hg⟩
    suffices g ∈ Set.range (Subtype.val ∘ eval) by
      rcases this with ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
    let S : Submodule R G :=
      { carrier := Set.range (Subtype.val ∘ eval)
        zero_mem' := ⟨⟨0, Fin.elim0, Fin.elim0⟩, by simp [eval]⟩
        add_mem' := by
          rintro _ _ ⟨⟨n₁, c₁, t₁⟩, rfl⟩ ⟨⟨n₂, c₂, t₂⟩, rfl⟩
          refine ⟨⟨n₁ + n₂, Fin.addCases c₁ c₂, Fin.addCases t₁ t₂⟩, ?_⟩
          simp [eval, Fin.sum_univ_add]
        smul_mem' := by
          rintro r _ ⟨⟨n, c, t⟩, rfl⟩
          refine ⟨⟨n, fun i ↦ r * c i, t⟩, ?_⟩
          simp [eval, Finset.smul_sum, mul_smul] }
    have hle : Submodule.span R T ≤ S := Submodule.span_le.mpr fun t ht ↦
      ⟨⟨1, fun _ ↦ 1, fun _ ↦ ⟨t, ht⟩⟩, by simp [eval]⟩
    exact hle hg
  refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
  rw [Cardinal.mk_sigma]
  have hterm (n : ℕ) : #((Fin n → R) × (Fin n → T)) ≤ ℵ_ (m : Ordinal.{w}) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (card_fin_arrow_le_aleph hR n) (card_fin_arrow_le_aleph hT n)).trans
      (by rw [Cardinal.mul_eq_self hinf])
  have hnat : Cardinal.lift.{w, 0} #ℕ ≤ ℵ_ (m : Ordinal.{w}) := by simp [hinf]
  refine (Cardinal.sum_le_lift_mk_mul_iSup _).trans ?_
  exact (mul_le_mul' hnat (ciSup_le' fun n ↦ by simpa using hterm n)).trans
    (by rw [Cardinal.mul_eq_self hinf])

private lemma exists_pure_submodule_card_le_aleph {R G : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [Module.Flat R G] {m : ℕ} (hR : #R ≤ ℵ_ (m : Ordinal.{w})) (g₀ : G) :
    ∃ Q : Submodule R G, g₀ ∈ Q ∧ #↥Q ≤ ℵ_ (m : Ordinal.{w}) ∧ Module.Flat R (G ⧸ Q) := by
  classical
  have hinf : ℵ₀ ≤ ℵ_ (m : Ordinal.{w}) := Cardinal.aleph0_le_aleph _
  let stepSet (U : Submodule R G) : Set G :=
    let Idx := { p : Σ n : ℕ, (Fin n → R) × U //
      ∃ x : Fin p.1 → G, (p.2.2 : G) = ∑ i, p.2.1 i • x i }
    (U : Set G) ∪ ⋃ (p : Idx) (i : Fin p.val.1), {p.property.choose i}
  let seq : ℕ → Submodule R G :=
    Nat.rec (Submodule.span R ({g₀} : Set G)) fun _ U ↦ Submodule.span R (stepSet U)
  have hmono : Monotone seq := monotone_nat_of_le_succ fun k x hx ↦
    Submodule.subset_span (Set.mem_union_left _ hx)
  have hcard (k : ℕ) : #↥(seq k) ≤ ℵ_ (m : Ordinal.{w}) := by
    induction k with
    | zero =>
      exact card_span_le_aleph hR
        (by simp [Cardinal.one_le_aleph0.trans hinf])
    | succ k ih =>
      refine card_span_le_aleph hR ?_
      refine (Cardinal.mk_union_le _ _).trans ((add_le_add ih ?_).trans
        (by rw [Cardinal.add_eq_self hinf]))
      let Idx := { p : Σ n : ℕ, (Fin n → R) × ↥(seq k) //
        ∃ x : Fin p.1 → G, (p.2.2 : G) = ∑ i, p.2.1 i • x i }
      have hIdx : #Idx ≤ ℵ_ (m : Ordinal.{w}) := by
        refine (Cardinal.mk_subtype_le _).trans ?_
        rw [Cardinal.mk_sigma]
        have hterm (n : ℕ) : #((Fin n → R) × ↥(seq k)) ≤ ℵ_ (m : Ordinal.{w}) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          exact (mul_le_mul' (card_fin_arrow_le_aleph hR n) ih).trans
            (by rw [Cardinal.mul_eq_self hinf])
        have hnat : Cardinal.lift.{w, 0} #ℕ ≤ ℵ_ (m : Ordinal.{w}) := by simp [hinf]
        exact (Cardinal.sum_le_lift_mk_mul_iSup _).trans
          ((mul_le_mul' hnat (ciSup_le' fun n ↦ by simpa using hterm n)).trans
            (by rw [Cardinal.mul_eq_self hinf]))
      let pairIdx := Σ p : Idx, Fin p.val.1
      have hpair : #pairIdx ≤ ℵ_ (m : Ordinal.{w}) := by
        have hinj : Function.Injective (fun q : pairIdx ↦ (q.1, (q.2 : ℕ))) := by
          rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ h
          rcases Prod.mk.inj h with ⟨rfl, hi⟩
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
        refine (Cardinal.mk_le_of_injective hinj).trans ?_
        rw [Cardinal.mk_prod, Cardinal.lift_uzero]
        have hnat : Cardinal.lift.{w, 0} #ℕ ≤ ℵ_ (m : Ordinal.{w}) := by simp [hinf]
        exact (mul_le_mul' hIdx hnat).trans (by rw [Cardinal.mul_eq_self hinf])
      have hsub : (⋃ (p : Idx) (i : Fin p.val.1), ({p.property.choose i} : Set G)) ⊆
          Set.range (fun q : pairIdx ↦ q.1.property.choose q.2) := by
        intro z hz
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz
        rcases hz with ⟨p, i, rfl⟩
        exact ⟨⟨p, i⟩, rfl⟩
      exact (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans hpair)
  let Q : Submodule R G := ⨆ k : ℕ, seq k
  have hg₀ : g₀ ∈ Q := Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (Set.mem_singleton g₀))
  have hQ_card : #↥Q ≤ ℵ_ (m : Ordinal.{w}) := by
    have hcov : SetLike.coe Q = ⋃ k : ℕ, SetLike.coe (seq k) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_iUnion]
      exact Submodule.mem_iSup_of_directed seq hmono.directed_le
    change #↥(SetLike.coe Q) ≤ ℵ_ (m : Ordinal.{w})
    rw [hcov]
    have hu := Cardinal.mk_iUnion_le_lift (fun k : ℕ ↦ SetLike.coe (seq k))
    rw [Cardinal.lift_uzero] at hu
    have hnat : Cardinal.lift.{w, 0} #ℕ ≤ ℵ_ (m : Ordinal.{w}) := by simp [hinf]
    exact hu.trans ((mul_le_mul' hnat (ciSup_le' fun k ↦ by simpa using hcard k)).trans
      (by rw [Cardinal.mul_eq_self hinf]))
  refine ⟨Q, hg₀, hQ_card, flat_quotient_of_pure_criterion Q fun n c q hsol ↦ ?_⟩
  obtain ⟨k, hqk⟩ := (Submodule.mem_iSup_of_directed seq hmono.directed_le).mp q.property
  let p : { p : Σ n : ℕ, (Fin n → R) × ↥(seq k) //
      ∃ x : Fin p.1 → G, (p.2.2 : G) = ∑ i, p.2.1 i • x i } :=
    ⟨⟨n, c, (⟨q.val, hqk⟩ : ↥(seq k))⟩, hsol⟩
  have hmem_step (i : Fin n) : p.property.choose i ∈ Q := by
    refine Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span (Set.mem_union_right _ ?_))
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨i, Set.mem_singleton _⟩⟩
  exact ⟨fun i ↦ ⟨p.property.choose i, hmem_step i⟩, p.property.choose_spec⟩

private lemma flat_quotient_iSup_of_directed {R F : Type w} [CommRing R] [AddCommGroup F]
    [Module R F] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : ι → Submodule R F) (hmono : Monotone P)
    (hflat : ∀ i : ι, Module.Flat R (F ⧸ P i)) :
    Module.Flat R (F ⧸ ⨆ i : ι, P i) := by
  classical
  let G : ι → Type w := fun _ ↦ F
  let f : ∀ i j : ι, i ≤ j → G i →ₗ[R] G j := fun _ _ _ ↦ LinearMap.id
  have _ : DirectedSystem G (f · · ·) :=
    { map_self := fun _ _ ↦ rfl
      map_map := fun _ _ _ _ _ _ ↦ rfl }
  have hN : ∀ i j (hij : i ≤ j), P i ≤ (P j).comap (f i j hij) := fun i j hij ↦ by
    simpa [f] using hmono hij
  let i₀ : ι := Classical.arbitrary ι
  let toLim : F →ₗ[R] Module.DirectLimit G f := Module.DirectLimit.of R ι G f i₀
  let fromLim : Module.DirectLimit G f →ₗ[R] F :=
    Module.DirectLimit.lift R ι G f (fun _ ↦ LinearMap.id) fun _ _ _ _ ↦ rfl
  have hof_eq (i : ι) (x : F) : Module.DirectLimit.of R ι G f i x = toLim x := by
    obtain ⟨k, hik, hi₀k⟩ := exists_ge_ge i i₀
    calc
      Module.DirectLimit.of R ι G f i x =
          Module.DirectLimit.of R ι G f k (f i k hik x) :=
        (Module.DirectLimit.of_f (R := R) (G := G) (f := f) (hij := hik) (x := x)).symm
      _ = Module.DirectLimit.of R ι G f k (f i₀ k hi₀k x) := rfl
      _ = toLim x :=
        Module.DirectLimit.of_f (R := R) (G := G) (f := f) (hij := hi₀k) (x := x)
  let eqvLim : F ≃ₗ[R] Module.DirectLimit G f :=
    LinearEquiv.ofLinearMap toLim fromLim
      (Module.DirectLimit.hom_ext fun i ↦ LinearMap.ext fun x ↦ by
        simp [fromLim, toLim, hof_eq i x])
      (LinearMap.ext fun x ↦ by simp [toLim, fromLim])
  have hmap_eq : (⨆ i, (P i).map (Module.DirectLimit.of R ι G f i)) =
      (⨆ i, P i).map eqvLim.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun i ↦ ?_
    ext z; simp only [Submodule.mem_map]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, (hof_eq i x).symm.trans hxz⟩,
      fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, (hof_eq i x).trans hxz⟩⟩
  let eqv1 : (F ⧸ ⨆ i, P i) ≃ₗ[R]
      (Module.DirectLimit G f ⧸ ⨆ i, (P i).map (Module.DirectLimit.of R ι G f i)) :=
    (Submodule.Quotient.equiv (⨆ i, P i) ((⨆ i, P i).map eqvLim.toLinearMap) eqvLim rfl).trans
      (Submodule.quotEquivOfEq _ _ hmap_eq.symm)
  let _ : DirectedSystem (fun i ↦ G i ⧸ P i)
      (fun i j hij ↦ Submodule.mapQ (P i) (P j) (f i j hij) (hN i j hij)) :=
    { map_self := fun _ x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl
      map_map := fun _ _ _ _ _ x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl }
  have _ : ∀ i : ι, Module.Flat R (G i ⧸ P i) := hflat
  exact Module.Flat.of_directLimit_linearEquiv
    (fun i j hij ↦ Submodule.mapQ (P i) (P j) (f i j hij) (hN i j hij))
    (eqv1.trans (PaperLib.Module.DirectLimit.quotientLinearEquiv hN)).symm

private lemma hasProjectiveDimensionLE_succ_of_flat_same_univ {R F : Type w} [CommRing R]
    [AddCommGroup F] [Module R F] [Module.Flat R F] (m : ℕ)
    (hR : #R ≤ ℵ_ (m : Ordinal.{w})) :
    HasProjectiveDimensionLE (ModuleCat.of R F) (m + 1) := by
  classical
  let κ : Ordinal.{w} := (#F).ord
  have ⟨enumF, henumF⟩ : ∃ enumF : κ.ToType → F, Function.Surjective enumF := by
    have hcard : #κ.ToType = #F := by rw [Cardinal.mk_toType, Cardinal.card_ord]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    exact ⟨e, e.surjective⟩
  let stepSub (β : Ordinal.{w}) (hβ : β < κ) (P : Submodule R F)
      (hP : Module.Flat R (F ⧸ P)) :
      { P' : Submodule R F //
        P ≤ P' ∧ enumF (Ordinal.ToType.mk ⟨β, hβ⟩) ∈ P' ∧
        #(P' ⧸ P.comap P'.subtype) ≤ ℵ_ (m : Ordinal.{w}) ∧
        Module.Flat R (P' ⧸ P.comap P'.subtype) ∧
        Module.Flat R (F ⧸ P') } := by
    have _ : Module.Flat R (F ⧸ P) := hP
    let xβ : F := enumF (Ordinal.ToType.mk ⟨β, hβ⟩)
    have hQex := exists_pure_submodule_card_le_aleph hR (P.mkQ xβ)
    let Q : Submodule R (F ⧸ P) := hQex.choose
    have hxQ : P.mkQ xβ ∈ Q := hQex.choose_spec.1
    have hQcard : #↥Q ≤ ℵ_ (m : Ordinal.{w}) := hQex.choose_spec.2.1
    have hQflat : Module.Flat R ((F ⧸ P) ⧸ Q) := hQex.choose_spec.2.2
    let P' : Submodule R F := Q.comap P.mkQ
    have hPP' : P ≤ P' := fun x hx ↦ by
      change P.mkQ x ∈ Q
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx]
      exact Q.zero_mem
    have hxP' : xβ ∈ P' := hxQ
    have hmapQ : P'.map P.mkQ = Q := Submodule.map_comap_eq_of_surjective P.mkQ_surjective Q
    let eqvQuot : ((F ⧸ P) ⧸ Q) ≃ₗ[R] (F ⧸ P') :=
      (Submodule.quotEquivOfEq Q (P'.map P.mkQ) hmapQ.symm).trans
        (Submodule.quotientQuotientEquivQuotient P P' hPP')
    have hflatP' : Module.Flat R (F ⧸ P') := by
      have _ := hQflat
      exact Module.Flat.of_linearEquiv eqvQuot.symm
    let πQ : P' →ₗ[R] Q := (P.mkQ.comp P'.subtype).codRestrict Q fun z ↦ z.property
    have hπQ_surj : Function.Surjective πQ := fun q ↦ by
      obtain ⟨z, hz⟩ := P.mkQ_surjective q.val
      refine ⟨⟨z, show P.mkQ z ∈ Q from hz ▸ q.property⟩, Subtype.ext hz⟩
    have hπQ_ker : LinearMap.ker πQ = P.comap P'.subtype := by
      ext z
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change P.mkQ z.val = 0 ↔ z.val ∈ P
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let eqvSub : (P' ⧸ P.comap P'.subtype) ≃ₗ[R] Q :=
      (Submodule.quotEquivOfEq _ _ hπQ_ker.symm).trans (πQ.quotKerEquivOfSurjective hπQ_surj)
    have hcardSub : #(P' ⧸ P.comap P'.subtype) ≤ ℵ_ (m : Ordinal.{w}) :=
      (Cardinal.mk_congr eqvSub.toEquiv).trans_le hQcard
    have hflatQ : Module.Flat R Q := by
      have _ := hQflat
      exact Module.HasFlatDimensionLE.of_exact_left (n := 0) Q.injective_subtype Q.mkQ_surjective
        (LinearMap.exact_subtype_mkQ Q) (Module.hasFlatDimensionLE_zero_of_flat (R := R))
        (Module.hasFlatDimensionLE_of_le (Nat.zero_le 1)
          (Module.hasFlatDimensionLE_zero_of_flat (R := R) (M := (F ⧸ P) ⧸ Q)))
    have hflatSub : Module.Flat R (P' ⧸ P.comap P'.subtype) := by
      have _ := hflatQ
      exact Module.Flat.of_linearEquiv eqvSub
    exact ⟨P', hPP', hxP', hcardSub, hflatSub, hflatP'⟩
  let P (α : Ordinal.{w}) : Submodule R F :=
    Ordinal.limitRecOn α ⊥
      (fun β Pβ ↦ if hβ : β < κ then
        if hflat : Module.Flat R (F ⧸ Pβ) then (stepSub β hβ Pβ hflat).val else Pβ else Pβ)
      (fun α _ ih ↦ ⨆ (β : Ordinal.{w}) (hβ : β < α), ih β hβ)
  have hmono : Monotone P := fun α β hab ↦ by
    induction β using Ordinal.limitRecOn generalizing α with
    | zero => rw [nonpos_iff_eq_zero.mp hab]
    | add_one β ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · refine (ih α (Order.le_of_lt_succ (Order.succ_eq_add_one β ▸ hlt))).trans ?_
        dsimp only [P]; rw [Ordinal.limitRecOn_add_one]
        split_ifs with h1 h2
        · exact (stepSub β h1 (P β) h2).property.1
        · exact le_rfl
        · exact le_rfl
    | limit β hlim _ =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · dsimp only [P]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
        exact le_iSup₂_of_le α hlt le_rfl
  have hP0 : P 0 = ⊥ := by dsimp only [P]; rw [Ordinal.limitRecOn_zero]
  have hPlim : ∀ ⦃α : Ordinal.{w}⦄, α ≤ κ → Order.IsSuccLimit α → P α = ⨆ β < α, P β :=
    fun α _ hlim ↦ by dsimp only [P]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
  have hPflat (α : Ordinal.{w}) : α ≤ κ → Module.Flat R (F ⧸ P α) := by
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _; rw [hP0]
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)
    | add_one β ih =>
      intro hβ1
      have hβ : β < κ := (Order.succ_eq_add_one β ▸ Order.lt_succ β).trans_le hβ1
      have hfβ := ih hβ.le
      have hPβ1 : P (β + 1) = (stepSub β hβ (P β) hfβ).val := by
        dsimp only [P]; rw [Ordinal.limitRecOn_add_one]
        change (if h : β < κ then
          if hf : Module.Flat R (F ⧸ P β) then (stepSub β h (P β) hf).val else P β else P β) = _
        simp only [hβ, hfβ, dite_true]; rfl
      exact hPβ1 ▸ (stepSub β hβ (P β) hfβ).property.2.2.2.2
    | limit α hlim ih =>
      intro hα
      rw [hPlim hα hlim]
      have : Nonempty {β : Ordinal.{w} // β < α} := ⟨⟨0, hlim.pos⟩⟩
      have heq : (⨆ β < α, P β) = ⨆ x : {β : Ordinal.{w} // β < α}, P x.val := by
          simp [iSup_subtype]
      rw [heq]
      exact flat_quotient_iSup_of_directed (fun x : {β : Ordinal.{w} // β < α} ↦ P x.val)
        (fun a b hab ↦ hmono hab) fun x ↦ ih x.val x.property (x.property.le.trans hα)
  have hPtop : P κ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨x, rfl⟩ := henumF z
    have hβ : (Ordinal.ToType.toOrd x).val < κ := (Ordinal.ToType.toOrd x).property
    have hβ1 : (Ordinal.ToType.toOrd x).val + 1 ≤ κ :=
      Order.succ_eq_add_one (Ordinal.ToType.toOrd x).val ▸ Order.succ_le_of_lt hβ
    have hfβ := hPflat _ hβ.le
    have hPβ1 : P ((Ordinal.ToType.toOrd x).val + 1) =
        (stepSub (Ordinal.ToType.toOrd x).val hβ (P (Ordinal.ToType.toOrd x).val) hfβ).val := by
      dsimp only [P]; rw [Ordinal.limitRecOn_add_one]
      change (if h : (Ordinal.ToType.toOrd x).val < κ then
        if hf : Module.Flat R (F ⧸ P (Ordinal.ToType.toOrd x).val) then
          (stepSub _ h _ hf).val else _ else _) = _
      simp only [hβ, hfβ, dite_true]; rfl
    have hmem : enumF x ∈ P ((Ordinal.ToType.toOrd x).val + 1) := by
      have hx_eq : enumF x = enumF (Ordinal.ToType.mk (Ordinal.ToType.toOrd x)) := by
        rw [OrderIso.apply_symm_apply]
      rw [hx_eq, hPβ1]
      exact (stepSub _ hβ _ hfβ).property.2.1
    exact hmono hβ1 hmem
  refine ModuleCat.hasProjectiveDimensionLE_of_smooth_filtration P hmono hP0 hPlim hPtop (m + 1)
    fun α hα ↦ ?_
  have hfα := hPflat α hα.le
  have hPα1 : P (α + 1) = (stepSub α hα (P α) hfα).val := by
    dsimp only [P]; rw [Ordinal.limitRecOn_add_one]
    change (if h : α < κ then
      if hf : Module.Flat R (F ⧸ P α) then (stepSub α h (P α) hf).val else P α else P α) = _
    simp only [hα, hfα, dite_true]; rfl
  let Sα := (stepSub α hα (P α) hfα).val
  let Qα := Sα ⧸ (P α).comap Sα.subtype
  have _ : Module.Flat R Qα := (stepSub α hα (P α) hfα).property.2.2.2.1
  have hpdQ : HasProjectiveDimensionLE (ModuleCat.of R Qα) (m + 1) :=
    hasProjectiveDimensionLE_succ_of_flat_of_both_card_le_aleph m hR
      (stepSub α hα (P α) hfα).property.2.2.1
  have eqSub : (Sα : Submodule R F) = P (α + 1) := hPα1.symm
  let eqvStep : Qα ≃ₗ[R] (P (α + 1) ⧸ (P α).comap (P (α + 1)).subtype) :=
    Submodule.Quotient.equiv ((P α).comap Sα.subtype) ((P α).comap (P (α + 1)).subtype)
      (LinearEquiv.ofEq Sα (P (α + 1)) eqSub)
      (by ext ⟨x, hx⟩; simp)
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of R Qα)
    (N := ModuleCat.of R (P (α + 1) ⧸ (P α).comap (P (α + 1)).subtype))
    eqvStep (m + 1)

private lemma small_of_card_le_aleph {R : Type u} {m : ℕ} (hR : #R ≤ ℵ_ (m : Ordinal.{u})) :
    Small.{v} R := by
  let T₀ : Type 0 := (ω_ (m : Ordinal.{0})).ToType
  have hcard : Cardinal.lift.{0, u} #R ≤ Cardinal.lift.{u, 0} #T₀ := by
    rw [Cardinal.lift_uzero, Cardinal.mk_toType, Ordinal.card_omega, Cardinal.lift_aleph,
      Ordinal.lift_natCast]
    exact hR
  obtain ⟨f⟩ := Cardinal.lift_mk_le.mp hcard
  have hinj : Function.Injective (fun r : R ↦ ULift.up.{v, 0} (f r)) :=
    fun _ _ h ↦ f.injective (ULift.up.inj h)
  exact small_of_injective hinj

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- **Simson's Theorem (1974)**: over any commutative ring `R : Type u` of cardinality at most `ℵ_m`
(`m : ℕ`), *every* flat `R`-module `F : Type v` (in any universe `v`, with no cardinality
restriction on `F`) has projective dimension at most `m + 1`. -/
theorem ModuleCat.hasProjectiveDimensionLE_succ_of_flat_of_card_le_aleph
    {R : Type u} [CommRing R] {F : Type v} [AddCommGroup F] [Module R F] [Module.Flat R F]
    (m : ℕ) (hR : #R ≤ ℵ_ (m : Ordinal.{u})) :
    HasProjectiveDimensionLE (ModuleCat.of R F) (m + 1) := by
  have _ : Small.{v} R := small_of_card_le_aleph hR
  let R' : Type (max u v) := ULift.{v, u} R
  let F' : Type (max u v) := ULift.{u, v} F
  have hR' : #R' ≤ ℵ_ (m : Ordinal.{max u v}) := by
    rw [Cardinal.mk_uLift, ← Ordinal.lift_natCast.{v, u} m, ← Cardinal.lift_aleph]
    exact Cardinal.lift_le.mpr hR
  have _ : Module.Flat R F' := Module.Flat.ulift_right_iff.mpr ‹_›
  have _ : Module.Flat R' F' := Module.Flat.ulift_left_iff.mpr ‹_›
  have _ : HasProjectiveDimensionLE (ModuleCat.of R' F') (m + 1) :=
    hasProjectiveDimensionLE_succ_of_flat_same_univ m hR'
  let eRing : R' ≃+* R := ULift.ringEquiv
  let eMod : (ModuleCat.of R' F') ≃ₛₗ[RingHomClass.toRingHom eRing] (ModuleCat.of R F) :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv.{max u v, v} eRing eMod (m + 1)

end Simson
