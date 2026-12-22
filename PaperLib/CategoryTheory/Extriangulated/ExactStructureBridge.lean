module

public import PaperLib.CategoryTheory.Extriangulated.Defs
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

/-!
# Quillen Exact and Abelian Categories as Extriangulated Categories

Bridge from Quillen exact structures (`TauCeti.ExactStructure C`) and abelian categories
(`ofAbelian C`) to Nakaoka–Palu extriangulated categories `CategoryTheory.ExtriangulatedStructure`
from `PaperLib.CategoryTheory.Extriangulated.Defs`.

## Main declarations

- `CategoryTheory.ExtriangulatedStructure.exactStructureExt`: the Yoneda extension bifunctor
  `Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{max u v}` associated to `E : TauCeti.ExactStructure C`, with
  `@[simp]` evaluation lemmas `exactStructureExt_pushforward` and `exactStructureExt_pullback`.
- `CategoryTheory.ExtriangulatedStructure.ofExactStructure`: constructs an
  `ExtriangulatedStructure.{max u v} C` from any `E : TauCeti.ExactStructure C`, with full `@[simp]`
  and equivalence API (`ofExactStructure_E_obj_obj`, `ofExactStructure_pushforward_apply`,
  `ofExactStructure_pullback_apply`, `ofExactStructure_realizes_iff`,
  `ofExactStructure_realizes_mk`, `ofExactStructure_isConflation_iff`,
  `ofExactStructure_isConflation_shortComplex_iff`, `ofExactStructure_isInflation_iff`,
  `ofExactStructure_isDeflation_iff`, `ofExactStructure_isLinear`).
- `CategoryTheory.ExtriangulatedStructure.ofAbelian`: the canonical extriangulated structure on an
  abelian category `C` via `TauCeti.ExactStructure.abelian C`, with full API (`ofAbelian_def`,
  `ofAbelian_E_obj_obj`, `ofAbelian_pushforward_apply`, `ofAbelian_pullback_apply`,
  `ofAbelian_realizes_iff`, `ofAbelian_isConflation_iff`,
  `ofAbelian_isConflation_shortComplex_iff`, `ofAbelian_isInflation_iff`,
  `ofAbelian_isDeflation_iff`, `ofAbelian_isLinear`).
- `CategoryTheory.ExtriangulatedStructure.nontrivial_ext_ofAbelian_intMod`,
  `CategoryTheory.ExtriangulatedStructure.exists_realizes_ne_zero_ofAbelian_intMod`,
  `CategoryTheory.ExtriangulatedStructure.exists_realizes_zero_ofAbelian_intMod`:
  non-degenerate non-split and split witnesses on `ModuleCat.{0} ℤ`.

## References

* Jing He, Chenbei Xie, Panyue Zhou, *Homotopy cartesian squares in extriangulated categories*,
  arXiv:2206.11429 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory.ExtriangulatedStructure

open CategoryTheory.Limits

universe v u

section ExactBridge

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The Yoneda extension bifunctor `Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{max u v}` of a Quillen exact
structure `E : TauCeti.ExactStructure C`, sending `(Z^op, A)` to `E.Ext1 Z A` with Baer sum,
covariant cobase change (`pushout`), and contravariant base change (`pullback`). -/
@[expose] noncomputable def exactStructureExt (E : TauCeti.ExactStructure C) :
    Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{max u v} where
  obj Z :=
    { obj := fun A ↦ AddCommGrpCat.of (E.Ext1 Z.unop A)
      map := fun {A A'} a ↦
        AddCommGrpCat.ofHom
          { toFun := fun ξ ↦ ξ.pushout a
            map_zero' := TauCeti.ExactStructure.Ext1.zero_pushout a
            map_add' := fun ξ₁ ξ₂ ↦ TauCeti.ExactStructure.Ext1.add_pushout ξ₁ ξ₂ a }
      map_id := fun _ ↦ by
        ext ξ
        exact TauCeti.ExactStructure.Ext1.pushout_id ξ
      map_comp := fun a b ↦ by
        ext ξ
        exact (TauCeti.ExactStructure.Ext1.pushout_pushout ξ a b).symm }
  map {Z Z'} c :=
    { app := fun A ↦
        AddCommGrpCat.ofHom
          { toFun := fun ξ ↦ ξ.pullback c.unop
            map_zero' := TauCeti.ExactStructure.Ext1.zero_pullback c.unop
            map_add' := fun ξ₁ ξ₂ ↦ TauCeti.ExactStructure.Ext1.add_pullback ξ₁ ξ₂ c.unop }
      naturality := fun {A A'} a ↦ by
        ext ξ
        exact TauCeti.ExactStructure.Ext1.pushout_pullback ξ a c.unop }
  map_id _ := by
    ext A ξ
    exact TauCeti.ExactStructure.Ext1.pullback_id ξ
  map_comp c₁ c₂ := by
    ext A ξ
    exact (TauCeti.ExactStructure.Ext1.pullback_pullback ξ c₁.unop c₂.unop).symm

lemma exactStructureExt_obj_obj (E : TauCeti.ExactStructure C) (Z A : C) :
    ((exactStructureExt E).obj (Opposite.op Z)).obj A = AddCommGrpCat.of (E.Ext1 Z A) := rfl

@[simp]
lemma exactStructureExt_pushforward (E : TauCeti.ExactStructure C) {Z A A' : C}
    (a : A ⟶ A') (ξ : E.Ext1 Z A) :
    extPushforward (exactStructureExt E) a ξ = ξ.pushout a := rfl

@[simp]
lemma exactStructureExt_pullback (E : TauCeti.ExactStructure C) {Z' Z A : C}
    (c : Z' ⟶ Z) (ξ : E.Ext1 Z A) :
    extPullback (exactStructureExt E) c ξ = ξ.pullback c := rfl

private theorem exactRealization_mk (E : TauCeti.ExactStructure C) {C₀ A : C}
    (e : E.Extension C₀ A) :
    (let e' := Classical.choose
        (TauCeti.ExactStructure.Ext1.mk_surjective (TauCeti.ExactStructure.Ext1.mk e));
      ThreeTermSeqClass.mk ⟨e'.obj, e'.f, e'.g⟩) =
      ThreeTermSeqClass.mk ⟨e.obj, e.f, e.g⟩ := by
  have he : TauCeti.ExactStructure.Ext1.mk
      (Classical.choose (TauCeti.ExactStructure.Ext1.mk_surjective
        (TauCeti.ExactStructure.Ext1.mk e))) = TauCeti.ExactStructure.Ext1.mk e :=
    Classical.choose_spec (TauCeti.ExactStructure.Ext1.mk_surjective
      (TauCeti.ExactStructure.Ext1.mk e))
  rw [TauCeti.ExactStructure.Ext1.mk_eq_mk_iff, TauCeti.ExactStructure.Extension.rel_iff] at he
  exact (ThreeTermSeqClass.mk_eq_mk_iff _ _).mpr he

private theorem exactRealization_eq_mk_iff (E : TauCeti.ExactStructure C) {C₀ A : C}
    (δ : E.Ext1 C₀ A) (T : ThreeTermSeq C A C₀) :
    (let e := Classical.choose (TauCeti.ExactStructure.Ext1.mk_surjective δ);
      ThreeTermSeqClass.mk ⟨e.obj, e.f, e.g⟩) = ThreeTermSeqClass.mk T ↔
      ∃ (h : T.hom₁ ≫ T.hom₂ = 0)
        (hc : E.Conflation (ShortComplex.mk T.hom₁ T.hom₂ h)),
        TauCeti.ExactStructure.Ext1.mk ⟨T.mid, T.hom₁, T.hom₂, h, hc⟩ = δ := by
  constructor
  · intro hT
    obtain ⟨e, rfl⟩ := TauCeti.ExactStructure.Ext1.mk_surjective δ
    rw [exactRealization_mk, ThreeTermSeqClass.mk_eq_mk_iff] at hT
    obtain ⟨b, hb₁, hb₂⟩ := hT
    have hcomp : T.hom₁ ≫ T.hom₂ = 0 := by
      calc T.hom₁ ≫ T.hom₂ = (e.f ≫ b.hom) ≫ T.hom₂ := by rw [hb₁]
        _ = e.f ≫ b.hom ≫ T.hom₂ := Category.assoc _ _ _
        _ = e.f ≫ e.g := by rw [hb₂]
        _ = 0 := e.zero
    let iso : ShortComplex.mk e.f e.g e.zero ≅ ShortComplex.mk T.hom₁ T.hom₂ hcomp :=
      ShortComplex.isoMk (Iso.refl _) b (Iso.refl _) (by simpa using hb₁.symm)
        (by simpa using hb₂)
    have hc : E.Conflation (ShortComplex.mk T.hom₁ T.hom₂ hcomp) :=
      E.conflation_of_iso iso e.conflation
    refine ⟨hcomp, hc, (TauCeti.ExactStructure.Ext1.mk_eq_mk_iff _ _).mpr ?_⟩
    exact ((TauCeti.ExactStructure.Extension.rel_iff _ _).mpr ⟨b, hb₁, hb₂⟩).symm
  · rintro ⟨h, hc, rfl⟩
    exact exactRealization_mk E ⟨T.mid, T.hom₁, T.hom₂, h, hc⟩

private theorem ext1_biprod_eq_biprodExt (E : TauCeti.ExactStructure C) {C₁ A₁ C₂ A₂ : C}
    (ξ₁ : E.Ext1 C₁ A₁) (ξ₂ : E.Ext1 C₂ A₂) :
    ξ₁.biprod ξ₂ = CategoryTheory.biprodExt (exactStructureExt E) ξ₁ ξ₂ := by
  have hdef : CategoryTheory.biprodExt (exactStructureExt E) ξ₁ ξ₂ =
      (ξ₁.pullback biprod.fst).pushout biprod.inl +
        (ξ₂.pullback biprod.snd).pushout biprod.inr := rfl
  rw [hdef]
  calc ξ₁.biprod ξ₂
      = (ξ₁.biprod ξ₂).pushout (𝟙 (A₁ ⊞ A₂)) :=
          (TauCeti.ExactStructure.Ext1.pushout_id _).symm
    _ = (ξ₁.biprod ξ₂).pushout (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          rw [biprod.total]
    _ = ((ξ₁.biprod ξ₂).pushout biprod.fst).pushout biprod.inl +
          ((ξ₁.biprod ξ₂).pushout biprod.snd).pushout biprod.inr := by
          rw [TauCeti.ExactStructure.Ext1.pushout_add,
            TauCeti.ExactStructure.Ext1.pushout_pushout,
            TauCeti.ExactStructure.Ext1.pushout_pushout]
    _ = (ξ₁.pullback biprod.fst).pushout biprod.inl +
          (ξ₂.pullback biprod.snd).pushout biprod.inr := by
          rw [TauCeti.ExactStructure.Ext1.biprod_pushout_fst,
            TauCeti.ExactStructure.Ext1.biprod_pushout_snd]

/-- Every Quillen exact structure `E` on an additive category `C` induces a Nakaoka–Palu
extriangulated structure `ofExactStructure E` with extension bifunctor `exactStructureExt E`
(`E.Ext1 Z A`) and conflations given by `E`-conflations. -/
@[expose] noncomputable def ofExactStructure (E : TauCeti.ExactStructure C) :
    ExtriangulatedStructure.{max u v} C where
  E := exactStructureExt E
  additive_E :=
    { map_add := by
        intro X Y f g
        ext A ξ
        exact TauCeti.ExactStructure.Ext1.pullback_add ξ f.unop g.unop }
  additive_obj := fun _ ↦
    { map_add := by
        intro A B f g
        ext ξ
        exact TauCeti.ExactStructure.Ext1.pushout_add ξ f g }
  realization := fun {C₀ A} ξ ↦
    let e := Classical.choose (TauCeti.ExactStructure.Ext1.mk_surjective ξ)
    ThreeTermSeqClass.mk ⟨e.obj, e.f, e.g⟩
  isAdditiveRealization :=
    { isRealization := by
        intro C₀ A C' A' δ δ' a c hac T T' hT hT'
        obtain ⟨h₁, hc₁, rfl⟩ := (exactRealization_eq_mk_iff E δ T).mp hT
        obtain ⟨h₂, hc₂, rfl⟩ := (exactRealization_eq_mk_iff E δ' T').mp hT'
        let e₁ : E.Extension C₀ A := ⟨T.mid, T.hom₁, T.hom₂, h₁, hc₁⟩
        let e₂ : E.Extension C' A' := ⟨T'.mid, T'.hom₁, T'.hom₂, h₂, hc₂⟩
        change (TauCeti.ExactStructure.Ext1.mk e₁).pushout a =
          (TauCeti.ExactStructure.Ext1.mk e₂).pullback c at hac
        rw [TauCeti.ExactStructure.Ext1.pushout_mk, TauCeti.ExactStructure.Ext1.pullback_mk,
          TauCeti.ExactStructure.Ext1.mk_eq_mk_iff,
          TauCeti.ExactStructure.Extension.rel_def] at hac
        obtain ⟨φ, hφ₁, hφ₂⟩ := hac
        refine ⟨e₁.pushoutInl a ≫ φ ≫ e₂.pullbackFst c, ?_, ?_⟩
        · calc T.hom₁ ≫ e₁.pushoutInl a ≫ φ ≫ e₂.pullbackFst c
              = (e₁.f ≫ e₁.pushoutInl a) ≫ φ ≫ e₂.pullbackFst c := by
                  simp only [Category.assoc, e₁]
            _ = a ≫ (e₁.pushout a).f ≫ φ ≫ e₂.pullbackFst c := by
                  rw [TauCeti.ExactStructure.Extension.f_pushoutInl, Category.assoc]
            _ = a ≫ (e₂.pullback c).f ≫ e₂.pullbackFst c := by
                  rw [reassoc_of% hφ₁]
            _ = a ≫ T'.hom₁ := by
                  rw [TauCeti.ExactStructure.Extension.pullback_f_pullbackFst]
        · calc (e₁.pushoutInl a ≫ φ ≫ e₂.pullbackFst c) ≫ T'.hom₂
              = e₁.pushoutInl a ≫ φ ≫ (e₂.pullbackFst c ≫ e₂.g) := by
                  simp only [Category.assoc, e₂]
            _ = e₁.pushoutInl a ≫ (φ ≫ (e₂.pullback c).g) ≫ c := by
                  rw [TauCeti.ExactStructure.Extension.pullbackFst_g, Category.assoc]
            _ = e₁.pushoutInl a ≫ (e₁.pushout a).g ≫ c := by rw [hφ₂]
            _ = T.hom₂ ≫ c := by
                  rw [TauCeti.ExactStructure.Extension.pushoutInl_pushout_g_assoc]
      map_zero := fun C₀ A ↦ by
        have h0 : (0 : ((exactStructureExt E).obj (Opposite.op C₀)).obj A) =
            (0 : E.Ext1 C₀ A) := rfl
        rw [h0, TauCeti.ExactStructure.Ext1.zero_def, exactRealization_mk]
        rfl
      map_biprod := fun δ₁ δ₂ ↦ by
        obtain ⟨e₁, rfl⟩ := TauCeti.ExactStructure.Ext1.mk_surjective (δ₁ : E.Ext1 _ _)
        obtain ⟨e₂, rfl⟩ := TauCeti.ExactStructure.Ext1.mk_surjective (δ₂ : E.Ext1 _ _)
        rw [← ext1_biprod_eq_biprodExt, TauCeti.ExactStructure.Ext1.biprod_mk,
          exactRealization_mk, exactRealization_mk, exactRealization_mk,
          ThreeTermSeqClass.biprod_mk]
        rfl }
  et3 {C₀ A C' A' δ δ' T T'} hT hT' {a b} hab := by
    obtain ⟨h₁, hc₁, rfl⟩ := (exactRealization_eq_mk_iff E δ T).mp hT
    obtain ⟨h₂, hc₂, rfl⟩ := (exactRealization_eq_mk_iff E δ' T').mp hT'
    let e₁ : E.Extension C₀ A := ⟨T.mid, T.hom₁, T.hom₂, h₁, hc₁⟩
    let e₂ : E.Extension C' A' := ⟨T'.mid, T'.hom₁, T'.hom₂, h₂, hc₂⟩
    let u : (e₁.pushout a).obj ⟶ T'.mid := (e₁.isPushout a).desc b e₂.f hab
    have hu₁ : (e₁.pushout a).f ≫ u = e₂.f := (e₁.isPushout a).inr_desc b e₂.f hab
    have hu₂ : e₁.pushoutInl a ≫ u = b := (e₁.isPushout a).inl_desc b e₂.f hab
    have huk : (e₁.pushout a).f ≫ u ≫ e₂.g = 0 := by rw [reassoc_of% hu₁, e₂.zero]
    let c : C₀ ⟶ C' := (e₁.pushout a).isKernelCokernelPair.desc (u ≫ e₂.g) huk
    have hc_eq : (e₁.pushout a).g ≫ c = u ≫ e₂.g :=
      (e₁.pushout a).isKernelCokernelPair.g_desc (u ≫ e₂.g) huk
    refine ⟨c, ?_, ?_⟩
    · have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := e₁.pushout a) (e' := e₂) (a := 𝟙 A') (c := c) u (by simpa using hu₁) hc_eq.symm
      rw [TauCeti.ExactStructure.Ext1.pushout_id,
        ← TauCeti.ExactStructure.Ext1.pushout_mk] at hmk
      change (TauCeti.ExactStructure.Ext1.mk e₁).pushout a =
        (TauCeti.ExactStructure.Ext1.mk e₂).pullback c
      exact hmk
    · calc T.hom₂ ≫ c
          = e₁.pushoutInl a ≫ (e₁.pushout a).g ≫ c := by
              rw [TauCeti.ExactStructure.Extension.pushoutInl_pushout_g_assoc]
        _ = e₁.pushoutInl a ≫ u ≫ e₂.g := by rw [hc_eq]
        _ = b ≫ T'.hom₂ := by rw [← Category.assoc, hu₂]
  et3Op {C₀ A C' A' δ δ' T T'} hT hT' {b c} hbc := by
    obtain ⟨h₁, hc₁, rfl⟩ := (exactRealization_eq_mk_iff E δ T).mp hT
    obtain ⟨h₂, hc₂, rfl⟩ := (exactRealization_eq_mk_iff E δ' T').mp hT'
    let e₁ : E.Extension C₀ A := ⟨T.mid, T.hom₁, T.hom₂, h₁, hc₁⟩
    let e₂ : E.Extension C' A' := ⟨T'.mid, T'.hom₁, T'.hom₂, h₂, hc₂⟩
    let u : T.mid ⟶ (e₂.pullback c).obj := (e₂.isPullback c).lift b e₁.g hbc
    have hu₁ : u ≫ e₂.pullbackFst c = b := (e₂.isPullback c).lift_fst b e₁.g hbc
    have hu₂ : u ≫ (e₂.pullback c).g = e₁.g := (e₂.isPullback c).lift_snd b e₁.g hbc
    have huk : (e₁.f ≫ u) ≫ (e₂.pullback c).g = 0 := by rw [Category.assoc, hu₂, e₁.zero]
    let a : A ⟶ A' := (e₂.pullback c).isKernelCokernelPair.lift (e₁.f ≫ u) huk
    have ha_eq : a ≫ (e₂.pullback c).f = e₁.f ≫ u :=
      (e₂.pullback c).isKernelCokernelPair.lift_f (e₁.f ≫ u) huk
    refine ⟨a, ?_, ?_⟩
    · have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := e₁) (e' := e₂.pullback c) (a := a) (c := 𝟙 C₀) u ha_eq.symm
        (by simpa using hu₂)
      rw [TauCeti.ExactStructure.Ext1.pullback_id,
        ← TauCeti.ExactStructure.Ext1.pullback_mk] at hmk
      change (TauCeti.ExactStructure.Ext1.mk e₁).pushout a =
        (TauCeti.ExactStructure.Ext1.mk e₂).pullback c
      exact hmk
    · calc T.hom₁ ≫ b = (e₁.f ≫ u) ≫ e₂.pullbackFst c := by rw [← hu₁, Category.assoc]
        _ = a ≫ (e₂.pullback c).f ≫ e₂.pullbackFst c := by rw [← ha_eq, Category.assoc]
        _ = a ≫ T'.hom₁ := by rw [TauCeti.ExactStructure.Extension.pullback_f_pullbackFst]
  et4 {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    obtain ⟨hf, hc₁, rfl⟩ := (exactRealization_eq_mk_iff E δ ⟨B, f, f'⟩).mp h₁
    obtain ⟨hg, hc₂, rfl⟩ := (exactRealization_eq_mk_iff E δ' ⟨C₀, g, g'⟩).mp h₂
    let e₁ : E.Extension D A := ⟨B, f, f', hf, hc₁⟩
    let e₂ : E.Extension F B := ⟨C₀, g, g', hg, hc₂⟩
    obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, hjc, hcβ⟩ := E.exists_conflation_comp hc₁ hc₂
    let eComp : E.Extension Q A := ⟨C₀, f ≫ g, c, hc, hQ₁⟩
    let eQuot : E.Extension F D := ⟨Q, α, β, hβ, hQ₂⟩
    refine ⟨Q, c, α, β, TauCeti.ExactStructure.Ext1.mk eComp,
      exactRealization_mk E eComp, hjc.symm, hcβ, ?_, ?_, ?_⟩
    · have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := e₂) (e' := eQuot) (a := f') (c := 𝟙 F) c hjc (by simpa [e₂, eQuot] using hcβ)
      rw [TauCeti.ExactStructure.Ext1.pullback_id] at hmk
      exact (exactRealization_eq_mk_iff E
        (extPushforward (exactStructureExt E) f' (TauCeti.ExactStructure.Ext1.mk e₂))
        ⟨Q, α, β⟩).mpr ⟨hβ, hQ₂, hmk.symm⟩
    · have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := e₁) (e' := eComp) (a := 𝟙 A) (c := α) g (by simp [e₁, eComp]) hjc
      rw [TauCeti.ExactStructure.Ext1.pushout_id] at hmk
      change (TauCeti.ExactStructure.Ext1.mk eComp).pullback α = TauCeti.ExactStructure.Ext1.mk e₁
      exact hmk.symm
    · change (TauCeti.ExactStructure.Ext1.mk eComp).pushout f =
        (TauCeti.ExactStructure.Ext1.mk e₂).pullback β
      exact TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := eComp) (e' := e₂) (a := f) (c := β) (𝟙 C₀)
        (by simp [eComp, e₂]) (by simp [eComp, e₂, hcβ])
  et4Op {A B C₀ D F f f' g g' δ δ'} h₁ h₂ := by
    obtain ⟨hf, hc₁, rfl⟩ := (exactRealization_eq_mk_iff E δ ⟨B, f, f'⟩).mp h₁
    obtain ⟨hg, hc₂, rfl⟩ := (exactRealization_eq_mk_iff E δ' ⟨C₀, g, g'⟩).mp h₂
    let e₁ : E.Extension A D := ⟨B, f, f', hf, hc₁⟩
    let e₂ : E.Extension B F := ⟨C₀, g, g', hg, hc₂⟩
    obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, hcq, hβc⟩ := E.exists_conflation_comp' hc₁ hc₂
    let eComp : E.Extension A Q := ⟨C₀, c, g' ≫ f', hc, hQ₁⟩
    let eSub : E.Extension D F := ⟨Q, β, α, hβ, hQ₂⟩
    refine ⟨Q, c, β, α, TauCeti.ExactStructure.Ext1.mk eComp,
      exactRealization_mk E eComp, hcq.symm, hβc, ?_, ?_, ?_⟩
    · have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := eSub) (e' := e₂) (a := 𝟙 F) (c := f) c
        (by simpa [eSub, e₂] using hβc) hcq
      rw [TauCeti.ExactStructure.Ext1.pushout_id] at hmk
      exact (exactRealization_eq_mk_iff E
        (extPullback (exactStructureExt E) f (TauCeti.ExactStructure.Ext1.mk e₂))
        ⟨Q, β, α⟩).mpr ⟨hβ, hQ₂, hmk⟩
    · have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := eComp) (e' := e₁) (a := α) (c := 𝟙 A) g' hcq (by simp [eComp, e₁])
      rw [TauCeti.ExactStructure.Ext1.pullback_id] at hmk
      change (TauCeti.ExactStructure.Ext1.mk eComp).pushout α = TauCeti.ExactStructure.Ext1.mk e₁
      exact hmk
    · have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (e := e₂) (e' := eComp) (a := β) (c := f') (𝟙 C₀)
        (by simp [e₂, eComp, hβc]) (by simp [e₂, eComp])
      change (TauCeti.ExactStructure.Ext1.mk eComp).pullback f' =
        (TauCeti.ExactStructure.Ext1.mk e₂).pushout β
      exact hmk.symm

lemma ofExactStructure_E_obj_obj (E : TauCeti.ExactStructure C) (Z A : C) :
    ((ofExactStructure E).E.obj (Opposite.op Z)).obj A = AddCommGrpCat.of (E.Ext1 Z A) := rfl

@[simp, grind =]
lemma ofExactStructure_pushforward_apply (E : TauCeti.ExactStructure C) {Z A A' : C}
    (a : A ⟶ A') (ξ : E.Ext1 Z A) :
    (ofExactStructure E).pushforward a ξ = ξ.pushout a := rfl

@[simp, grind =]
lemma ofExactStructure_pullback_apply (E : TauCeti.ExactStructure C) {Z' Z A : C}
    (c : Z' ⟶ Z) (ξ : E.Ext1 Z A) :
    (ofExactStructure E).pullback c ξ = ξ.pullback c := rfl

/-- A sequence `x, y` realizes `δ` in `ofExactStructure E` iff `x ≫ y = 0`, `x, y` form an
`E`-conflation, and its Yoneda class equals `δ`. -/
@[simp, grind =]
theorem ofExactStructure_realizes_iff (E : TauCeti.ExactStructure C) {D A B : C}
    (δ : E.Ext1 D A) (x : A ⟶ B) (y : B ⟶ D) :
    (ofExactStructure E).Realizes δ ⟨B, x, y⟩ ↔
      ∃ (h : x ≫ y = 0) (hc : E.Conflation (ShortComplex.mk x y h)),
        TauCeti.ExactStructure.Ext1.mk ⟨B, x, y, h, hc⟩ = δ :=
  exactRealization_eq_mk_iff E δ ⟨B, x, y⟩

/-- Every `E`-extension `e` realizes its own Yoneda class in `ofExactStructure E`. -/
theorem ofExactStructure_realizes_mk (E : TauCeti.ExactStructure C) {D A : C}
    (e : E.Extension D A) :
    (ofExactStructure E).Realizes (TauCeti.ExactStructure.Ext1.mk e) ⟨e.obj, e.f, e.g⟩ :=
  exactRealization_mk E e

/-- Conflations of `ofExactStructure E` coincide with `E`-conflations. -/
@[simp, grind =]
theorem ofExactStructure_isConflation_iff (E : TauCeti.ExactStructure C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) :
    (ofExactStructure E).IsConflation x y ↔
      ∃ h : x ≫ y = 0, E.Conflation (ShortComplex.mk x y h) := by
  simp only [isConflation_iff]
  constructor
  · rintro ⟨δ, hδ⟩
    obtain ⟨h, hc, _⟩ := (ofExactStructure_realizes_iff E δ x y).mp hδ
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨TauCeti.ExactStructure.Ext1.mk ⟨B, x, y, h, hc⟩,
      (ofExactStructure_realizes_iff E _ x y).mpr ⟨h, hc, rfl⟩⟩

/-- A short complex `K` forms an `(ofExactStructure E)`-conflation iff `K` is an `E`-conflation. -/
theorem ofExactStructure_isConflation_shortComplex_iff (E : TauCeti.ExactStructure C)
    (K : ShortComplex C) :
    (ofExactStructure E).IsConflation K.f K.g ↔ E.Conflation K := by
  rw [ofExactStructure_isConflation_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨K.zero, hc⟩⟩

/-- Inflations of `ofExactStructure E` coincide with `E`-inflations. -/
@[simp, grind =]
theorem ofExactStructure_isInflation_iff (E : TauCeti.ExactStructure C) {A B : C} (i : A ⟶ B) :
    (ofExactStructure E).IsInflation i ↔ E.IsInflation i := by
  simp only [isInflation_iff, ofExactStructure_isConflation_iff]
  exact (TauCeti.ConflationClass.isInflation_iff E.toConflationClass i).symm

/-- Deflations of `ofExactStructure E` coincide with `E`-deflations. -/
@[simp, grind =]
theorem ofExactStructure_isDeflation_iff (E : TauCeti.ExactStructure C) {B D : C} (p : B ⟶ D) :
    (ofExactStructure E).IsDeflation p ↔ E.IsDeflation p := by
  simp only [isDeflation_iff, ofExactStructure_isConflation_iff]
  exact (TauCeti.ConflationClass.isDeflation_iff E.toConflationClass p).symm

/-- If `C` is `R`-linear, then `ofExactStructure E` is an `R`-linear extriangulated structure. -/
theorem ofExactStructure_isLinear (R : Type*) [CommRing R] [Linear R C]
    (E : TauCeti.ExactStructure C) : IsLinear R (ofExactStructure E) :=
  fun r _ _ ξ ↦
    (TauCeti.ExactStructure.Ext1.smul_eq_pullback r ξ).symm.trans
      (TauCeti.ExactStructure.Ext1.smul_eq_pushout r ξ)

end ExactBridge

section AbelianBridge

/-- The canonical extriangulated structure `ofAbelian C` on an abelian category `C`, induced by
`TauCeti.ExactStructure.abelian C`. -/
@[expose] noncomputable def ofAbelian (C : Type u) [Category.{v} C] [Abelian C] :
    ExtriangulatedStructure.{max u v} C :=
  ofExactStructure (TauCeti.ExactStructure.abelian C)

section API

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma ofAbelian_def :
    ofAbelian C = ofExactStructure (TauCeti.ExactStructure.abelian C) := rfl

lemma ofAbelian_E_obj_obj (Z A : C) :
    ((ofAbelian C).E.obj (Opposite.op Z)).obj A =
      AddCommGrpCat.of ((TauCeti.ExactStructure.abelian C).Ext1 Z A) := rfl

@[simp, grind =]
lemma ofAbelian_pushforward_apply {Z A A' : C} (a : A ⟶ A')
    (ξ : (TauCeti.ExactStructure.abelian C).Ext1 Z A) :
    (ofAbelian C).pushforward a ξ = ξ.pushout a := rfl

@[simp, grind =]
lemma ofAbelian_pullback_apply {Z' Z A : C} (c : Z' ⟶ Z)
    (ξ : (TauCeti.ExactStructure.abelian C).Ext1 Z A) :
    (ofAbelian C).pullback c ξ = ξ.pullback c := rfl

/-- A sequence `x, y` realizes `δ` in `ofAbelian C` iff `x ≫ y = 0`, the complex `x, y` is short
exact, and its Yoneda class equals `δ`. -/
@[simp, grind =]
theorem ofAbelian_realizes_iff {D A B : C}
    (δ : (TauCeti.ExactStructure.abelian C).Ext1 D A) (x : A ⟶ B) (y : B ⟶ D) :
    (ofAbelian C).Realizes δ ⟨B, x, y⟩ ↔
      ∃ (h : x ≫ y = 0) (hs : (ShortComplex.mk x y h).ShortExact),
        TauCeti.ExactStructure.Ext1.mk ⟨B, x, y, h,
          (TauCeti.ExactStructure.abelian_conflation _).mpr hs⟩ = δ := by
  refine (ofExactStructure_realizes_iff (TauCeti.ExactStructure.abelian C) δ x y).trans ?_
  exact ⟨fun ⟨h, hc, heq⟩ ↦ ⟨h, (TauCeti.ExactStructure.abelian_conflation _).mp hc, heq⟩,
    fun ⟨h, hs, heq⟩ ↦ ⟨h, (TauCeti.ExactStructure.abelian_conflation _).mpr hs, heq⟩⟩

/-- Conflations of `ofAbelian C` coincide with short exact sequences. -/
@[simp, grind =]
theorem ofAbelian_isConflation_iff {A B D : C} (x : A ⟶ B) (y : B ⟶ D) :
    (ofAbelian C).IsConflation x y ↔
      ∃ h : x ≫ y = 0, (ShortComplex.mk x y h).ShortExact := by
  rw [ofAbelian_def, ofExactStructure_isConflation_iff]
  simp only [TauCeti.ExactStructure.abelian_conflation]

/-- A short complex `K` is an `(ofAbelian C)`-conflation if and only if `K.ShortExact`. -/
theorem ofAbelian_isConflation_shortComplex_iff (K : ShortComplex C) :
    (ofAbelian C).IsConflation K.f K.g ↔ K.ShortExact := by
  rw [ofAbelian_def, ofExactStructure_isConflation_shortComplex_iff,
    TauCeti.ExactStructure.abelian_conflation]

/-- Inflations of `ofAbelian C` coincide with monomorphisms. -/
@[simp, grind =]
theorem ofAbelian_isInflation_iff {A B : C} (i : A ⟶ B) :
    (ofAbelian C).IsInflation i ↔ Mono i := by
  rw [ofAbelian_def, ofExactStructure_isInflation_iff,
    TauCeti.ExactStructure.abelian_isInflation_iff]

/-- Deflations of `ofAbelian C` coincide with epimorphisms. -/
@[simp, grind =]
theorem ofAbelian_isDeflation_iff {B D : C} (p : B ⟶ D) :
    (ofAbelian C).IsDeflation p ↔ Epi p := by
  rw [ofAbelian_def, ofExactStructure_isDeflation_iff,
    TauCeti.ExactStructure.abelian_isDeflation_iff]

/-- If an abelian category `C` is `R`-linear, then `ofAbelian C` is `R`-linear. -/
theorem ofAbelian_isLinear (R : Type*) [CommRing R] [Linear R C] :
    IsLinear R (ofAbelian C) :=
  ofExactStructure_isLinear R (TauCeti.ExactStructure.abelian C)

end API

end AbelianBridge

section Witnesses

private noncomputable def mulTwoIntHom : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)

private noncomputable def modTwoIntProj : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

private lemma mulTwoIntHom_comp_modTwoIntProj : mulTwoIntHom ≫ modTwoIntProj = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
  change ((2 * n : ℤ) : ZMod 2) = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [Int.cast_mul, Int.cast_ofNat, h2, zero_mul]

private lemma mono_mulTwoIntHom : Mono mulTwoIntHom := by
  refine ⟨fun {X} u v h ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  have hx := congrArg (fun φ : X ⟶ ModuleCat.of ℤ ℤ ↦ φ x) h
  change (2 : ℤ) * u x = (2 : ℤ) * v x at hx
  exact Int.eq_of_mul_eq_mul_left (by decide) hx

private lemma epi_modTwoIntProj : Epi modTwoIntProj := by
  refine ⟨fun {X} u v h ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)⟩
  obtain ⟨n, rfl⟩ := @ZMod.intCast_surjective 2 z
  simpa [modTwoIntProj] using congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ X ↦ φ n) h

private lemma not_isSplitMono_mulTwoIntHom : ¬ IsSplitMono mulTwoIntHom := by
  rintro ⟨⟨r, hr⟩⟩
  have h1 := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ φ (1 : ℤ)) hr
  change r ((2 : ℤ) • (1 : ℤ)) = (1 : ℤ) at h1
  rw [map_zsmul] at h1
  change 2 * r 1 = 1 at h1
  lia

private noncomputable def mulTwoIsCokernel :
    IsColimit (CokernelCofork.ofπ modTwoIntProj mulTwoIntHom_comp_modTwoIntProj) := by
  have := epi_modTwoIntProj
  refine CokernelCofork.IsColimit.ofπ' modTwoIntProj mulTwoIntHom_comp_modTwoIntProj fun k hk ↦ ?_
  have hk2 : k.hom.toAddMonoidHom 2 = 0 := by
    have h1 := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ _ ↦ φ (1 : ℤ)) hk
    change k ((2 : ℤ) • (1 : ℤ)) = 0 at h1
    change k (2 : ℤ) = 0
    rwa [show (2 : ℤ) = (2 : ℤ) • (1 : ℤ) from rfl]
  let f : ZMod 2 →+ _ := ZMod.lift 2 ⟨k.hom.toAddMonoidHom, hk2⟩
  refine ⟨ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        exact (f.map_zsmul r x).trans (int_smul_eq_zsmul _ r (f x)).symm }, ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
  change f (n : ZMod 2) = k n
  exact ZMod.lift_coe (n := 2) ⟨k.hom.toAddMonoidHom, hk2⟩ n

private lemma mulTwoShortExact :
    (ShortComplex.mk mulTwoIntHom modTwoIntProj mulTwoIntHom_comp_modTwoIntProj).ShortExact := by
  have := mono_mulTwoIntHom
  have := epi_modTwoIntProj
  let S := ShortComplex.mk mulTwoIntHom modTwoIntProj mulTwoIntHom_comp_modTwoIntProj
  exact ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel mulTwoIsCokernel)
    inferInstance inferInstance

/-- In `ModuleCat.{0} ℤ`, `((ofAbelian (ModuleCat.{0} ℤ)).E.obj (op (ZMod 2))).obj ℤ` is
nontrivial. -/
theorem nontrivial_ext_ofAbelian_intMod :
    Nontrivial (((ofAbelian (ModuleCat.{0} ℤ)).E.obj
      (Opposite.op (ModuleCat.of ℤ (ZMod 2)))).obj (ModuleCat.of ℤ ℤ)) := by
  let δ : ((ofAbelian (ModuleCat.{0} ℤ)).E.obj
      (Opposite.op (ModuleCat.of ℤ (ZMod 2)))).obj (ModuleCat.of ℤ ℤ) :=
    TauCeti.ExactStructure.Ext1.mk ⟨ModuleCat.of ℤ ℤ, mulTwoIntHom, modTwoIntProj,
      mulTwoIntHom_comp_modTwoIntProj,
      (TauCeti.ExactStructure.abelian_conflation _).mpr mulTwoShortExact⟩
  have hne : δ ≠ 0 := by
    intro hz
    exact not_isSplitMono_mulTwoIntHom
      ((TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono _).mp hz)
  exact ⟨⟨δ, 0, hne⟩⟩

/-- Positive non-split witness on `ModuleCat.{0} ℤ`: the multiplication-by-`2` sequence
`ℤ → ℤ → ℤ/2ℤ` realizes a nonzero extension class `δ ≠ 0` with nontrivial terms. -/
theorem exists_realizes_ne_zero_ofAbelian_intMod :
    ∃ (A B D : ModuleCat.{0} ℤ) (x : A ⟶ B) (y : B ⟶ D)
      (δ : ((ofAbelian (ModuleCat.{0} ℤ)).E.obj (Opposite.op D)).obj A),
      (ofAbelian (ModuleCat.{0} ℤ)).Realizes δ ⟨B, x, y⟩ ∧
        δ ≠ 0 ∧ Nontrivial A ∧ Nontrivial B ∧ Nontrivial D := by
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let D : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  let δ : ((ofAbelian (ModuleCat.{0} ℤ)).E.obj (Opposite.op D)).obj A :=
    TauCeti.ExactStructure.Ext1.mk ⟨A, mulTwoIntHom, modTwoIntProj,
      mulTwoIntHom_comp_modTwoIntProj,
      (TauCeti.ExactStructure.abelian_conflation _).mpr mulTwoShortExact⟩
  have hreal : (ofAbelian (ModuleCat.{0} ℤ)).Realizes δ ⟨A, mulTwoIntHom, modTwoIntProj⟩ :=
    (ofAbelian_realizes_iff δ mulTwoIntHom modTwoIntProj).mpr
      ⟨mulTwoIntHom_comp_modTwoIntProj, mulTwoShortExact, rfl⟩
  have hne : δ ≠ 0 := fun hz ↦
    not_isSplitMono_mulTwoIntHom
      ((TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono _).mp hz)
  exact ⟨A, A, D, mulTwoIntHom, modTwoIntProj, δ, hreal, hne,
    inferInstance, inferInstance, inferInstance⟩

/-- Positive split witness on `ModuleCat.{0} ℤ`: `ℤ → ℤ ⊞ ℤ → ℤ` realizes `0` with nontrivial
objects. -/
theorem exists_realizes_zero_ofAbelian_intMod :
    ∃ (A B D : ModuleCat.{0} ℤ) (x : A ⟶ B) (y : B ⟶ D),
      (ofAbelian (ModuleCat.{0} ℤ)).Realizes
        (0 : ((ofAbelian (ModuleCat.{0} ℤ)).E.obj (Opposite.op D)).obj A) ⟨B, x, y⟩ ∧
        Nontrivial A ∧ Nontrivial B ∧ Nontrivial D := by
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let B : ModuleCat.{0} ℤ := A ⊞ A
  let inl : A ⟶ B := biprod.inl
  let fst : B ⟶ A := biprod.fst
  have hB : Nontrivial B := by
    refine ⟨⟨inl (1 : ℤ), 0, fun h ↦ ?_⟩⟩
    have h1 := congrArg fst h
    have h2 : (inl ≫ fst) (1 : ℤ) = 0 := by simpa using h1
    rw [biprod.inl_fst] at h2
    exact one_ne_zero h2
  exact ⟨A, B, A, inl, biprod.snd, (ofAbelian (ModuleCat.{0} ℤ)).split_realizes A A,
    inferInstance, hB, inferInstance⟩

end Witnesses

end CategoryTheory.ExtriangulatedStructure
