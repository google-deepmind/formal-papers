module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Accessibility and Presentability of Indexed Product Categories

We establish universe-polymorphic colimits in indexed product categories `∀ i : ι, C i`, show
that every evaluation projection `Pi.eval C i` preserves existing componentwise colimits, and prove
that when `ι` has cardinality strictly smaller than a regular cardinal `κ`:

1. An object `X : ∀ i, C i` is `κ`-presentable if and only if each coordinate `X i` is
   `κ`-presentable (assuming `HasCardinalFilteredColimits.{w} (C i) κ` for every `i`).
2. The indexed product `∀ i, C i` of `κ`-accessible categories is `κ`-accessible, and the indexed
   product of locally `κ`-presentable categories is locally `κ`-presentable.
3. Binary products `C₁ × C₂` of `κ`-accessible (resp. locally `κ`-presentable) categories are
   `κ`-accessible (resp. locally `κ`-presentable), with `(X₁, X₂)` being `κ`-presentable iff both
   `X₁` and `X₂` are `κ`-presentable.

## Main declarations

- `CategoryTheory.Pi.coconeOfEval`, `CategoryTheory.Pi.isColimitCoconeOfEval`,
  `CategoryTheory.Pi.hasColimitsOfShape`, `CategoryTheory.Pi.preservesColimitsOfShape_eval`:
  universe-polymorphic colimits in `∀ i, C i` and preservation by `Pi.eval C i`.
- `CategoryTheory.Pi.hasCardinalFilteredColimits`: existence of `κ`-filtered colimits in
  `∀ i, C i` when each `C i` has `κ`-filtered colimits.
- `CategoryTheory.Pi.locallySmall_of_hasCardinalLT`: local `w`-smallness of `∀ i, C i` when
  `HasCardinalLT ι κ` and each `C i` is locally `w`-small.
- `CategoryTheory.Pi.isCardinalPresentable_of_forall`,
  `CategoryTheory.Pi.isCardinalPresentable_apply`,
  `CategoryTheory.Pi.isCardinalPresentable_iff`: exact coordinatewise characterization of
  `κ`-presentable objects in `∀ i, C i` for `HasCardinalLT ι κ`.
- `CategoryTheory.Pi.isCardinalAccessibleCategory`,
  `CategoryTheory.Pi.isCardinalLocallyPresentable`: `κ`-accessibility and local `κ`-presentability
  of `∀ i, C i` for `HasCardinalLT ι κ`.
- `CategoryTheory.Prod.isCardinalPresentable_iff`,
  `CategoryTheory.Prod.isCardinalAccessibleCategory`,
  `CategoryTheory.Prod.isCardinalLocallyPresentable`: binary product specializations.
- `CategoryTheory.Pi.isFinitelyPresentable_fin_bool`,
  `CategoryTheory.Pi.not_isFinitelyPresentable_nat_punit`: concrete examples showing that a finite
  product of finite types is finitely presentable, together with a sharpness counterexample for
  `HasCardinalLT ι κ` showing that in `ℕ → Type 0` the constant singleton `fun _ ↦ PUnit` is not
  finitely presentable.

## References

* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Limits Opposite

universe w w' v v₁ v₂ u u₁ u₂ u'

namespace Pi

section Colimits

variable {ι : Type u'} {C : ι → Type u} [∀ i, Category.{v} (C i)]
variable {J : Type w} [Category.{w'} J]

/-- Componentwise projection of a cocone in `∀ i, C i` along `Pi.eval C i`. -/
@[expose, simps]
def coconeCompEval {F : J ⥤ ∀ i, C i} (c : Cocone F) (i : ι) :
    Cocone (F ⋙ Pi.eval C i) where
  pt := c.pt i
  ι :=
    { app := fun j ↦ c.ι.app j i
      naturality := fun _ _ f ↦ congrFun (c.ι.naturality f) i }

/-- Assemble a family of cocones over `F ⋙ Pi.eval C i` into a cocone over `F : J ⥤ ∀ i, C i`. -/
@[expose, simps]
def coconeOfEval {F : J ⥤ ∀ i, C i} (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) : Cocone F where
  pt i := (c i).pt
  ι :=
    { app := fun j i ↦ (c i).ι.app j
      naturality := fun _ _ f ↦ by
        funext i
        exact (c i).ι.naturality f }

/-- A family of colimit cocones over `F ⋙ Pi.eval C i` assembles into a colimit cocone over `F`. -/
@[expose]
def isColimitCoconeOfEval {F : J ⥤ ∀ i, C i} {c : ∀ i, Cocone (F ⋙ Pi.eval C i)}
    (hc : ∀ i, IsColimit (c i)) : IsColimit (coconeOfEval c) where
  desc s i := (hc i).desc (coconeCompEval s i)
  fac s j := by
    funext i
    exact (hc i).fac (coconeCompEval s i) j
  uniq s m hm := by
    funext i
    exact (hc i).uniq (coconeCompEval s i) (m i) fun j ↦ congrFun (hm j) i

/-- A cocone over `F : J ⥤ ∀ i, C i` is a colimit cocone if all its coordinate projections are
colimit cocones. -/
@[expose]
def isColimitOfEval {F : J ⥤ ∀ i, C i} (c : Cocone F)
    (hc : ∀ i, IsColimit ((Pi.eval C i).mapCocone c)) : IsColimit c :=
  IsColimit.ofIsoColimit (isColimitCoconeOfEval hc)
    (Cocone.ext (Iso.refl _) fun _ ↦ by
      funext i
      exact Category.comp_id _)

/-- If each `F ⋙ Pi.eval C i` has a colimit, then `F : J ⥤ ∀ i, C i` has a colimit. -/
theorem hasColimit_of_eval {F : J ⥤ ∀ i, C i} [∀ i, HasColimit (F ⋙ Pi.eval C i)] :
    HasColimit F :=
  HasColimit.mk
    { cocone := coconeOfEval fun i ↦ colimit.cocone (F ⋙ Pi.eval C i)
      isColimit := isColimitCoconeOfEval fun i ↦ colimit.isColimit (F ⋙ Pi.eval C i) }

/-- If every `C i` has colimits of shape `J`, then `∀ i, C i` has colimits of shape `J`. -/
theorem hasColimitsOfShape [∀ i, HasColimitsOfShape J (C i)] :
    HasColimitsOfShape J (∀ i, C i) where
  has_colimit _ := hasColimit_of_eval

/-- If every `C i` has colimits of size `(w', w)`, then `∀ i, C i` has colimits of size
`(w', w)`. -/
theorem hasColimitsOfSize [∀ i, HasColimitsOfSize.{w', w} (C i)] :
    HasColimitsOfSize.{w', w} (∀ i, C i) where
  has_colimits_of_shape _ _ := hasColimitsOfShape

/-- Whenever `F ⋙ Pi.eval C i` has a colimit for every `i`, the evaluation functor `Pi.eval C i`
preserves the colimit of `F`. -/
theorem preservesColimit_eval {F : J ⥤ ∀ i, C i}
    [∀ k, HasColimit (F ⋙ Pi.eval C k)] (i : ι) :
    PreservesColimit F (Pi.eval C i) :=
  preservesColimit_of_preserves_colimit_cocone
    (isColimitCoconeOfEval fun k ↦ colimit.isColimit (F ⋙ Pi.eval C k))
    (IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ Pi.eval C i))
      (Cocone.ext (Iso.refl _) fun _ ↦ by
        change (colimit.cocone (F ⋙ Pi.eval C i)).ι.app _ ≫ 𝟙 _ =
          (colimit.cocone (F ⋙ Pi.eval C i)).ι.app _
        exact Category.comp_id _))

/-- Whenever every `C k` has colimits of shape `J`, the evaluation functor `Pi.eval C i` preserves
colimits of shape `J`. -/
theorem preservesColimitsOfShape_eval [∀ k, HasColimitsOfShape J (C k)] (i : ι) :
    PreservesColimitsOfShape J (Pi.eval C i) where
  preservesColimit := preservesColimit_eval i

/-- A cocone over `F : J ⥤ ∀ i, C i` is a colimit cocone if and only if each evaluation
`(Pi.eval C i).mapCocone c` is a colimit cocone (assuming each `F ⋙ Pi.eval C i` has a colimit).
-/
lemma isColimit_iff_eval {F : J ⥤ ∀ i, C i} [∀ k, HasColimit (F ⋙ Pi.eval C k)] (c : Cocone F) :
    Nonempty (IsColimit c) ↔ ∀ i, Nonempty (IsColimit ((Pi.eval C i).mapCocone c)) :=
  ⟨fun ⟨hc⟩ i ↦ by
    have _ := preservesColimit_eval (F := F) i
    exact ⟨isColimitOfPreserves (Pi.eval C i) hc⟩,
    fun h ↦ ⟨isColimitOfEval c fun i ↦ (h i).some⟩⟩

/-- If every `C i` has `κ`-filtered colimits, then `∀ i, C i` has `κ`-filtered colimits. -/
theorem hasCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, HasCardinalFilteredColimits.{w} (C i) κ] :
    HasCardinalFilteredColimits.{w} (∀ i, C i) κ where
  hasColimitsOfShape' J _ _ := by
    have (i : ι) : HasColimitsOfShape J (C i) :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C i) (κ := κ) J
    exact hasColimitsOfShape

/-- If every `C i` has `κ`-filtered colimits, each evaluation functor `Pi.eval C i` is
`κ`-accessible. -/
theorem isCardinalAccessible_eval (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ k, HasCardinalFilteredColimits.{w} (C k) κ] (i : ι) :
    (Pi.eval C i).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have (k : ι) : HasColimitsOfShape J (C k) :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C k) (κ := κ) J
    exact preservesColimitsOfShape_eval i

end Colimits

section Accessibility

variable {ι : Type u'} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- If `ι` has cardinality `< κ` and each `C i` is locally `w`-small, then `∀ i, C i` is locally
`w`-small. -/
lemma locallySmall_of_hasCardinalLT {κ : Cardinal.{w}} (hι : HasCardinalLT ι κ)
    [∀ i, LocallySmall.{w} (C i)] : LocallySmall.{w} (∀ i, C i) where
  hom_small X Y := by
    have : Small.{w} ι := hι.small
    change Small.{w} (∀ i, X i ⟶ Y i)
    infer_instance

/-- Helper: replace coordinate `i₀` of `X : ∀ k, C k` by `Y : C i₀`, keeping other coordinates
unchanged. -/
private noncomputable def updateObj [DecidableEq ι] (X : ∀ k, C k) (i₀ : ι) (Y : C i₀) :
    ∀ k, C k :=
  fun k ↦ if h : k = i₀ then h ▸ Y else X k

omit [∀ i, Category.{v} (C i)] in
private lemma updateObj_self [DecidableEq ι] (X : ∀ k, C k) (i₀ : ι) (Y : C i₀) :
    updateObj X i₀ Y i₀ = Y :=
  dite_eq_left rfl

omit [∀ i, Category.{v} (C i)] in
private lemma updateObj_ne [DecidableEq ι] (X : ∀ k, C k) {i₀ k : ι} (hk : k ≠ i₀) (Y : C i₀) :
    updateObj X i₀ Y k = X k :=
  dite_eq_right hk

/-- Helper: map a morphism `f : Y₁ ⟶ Y₂` in `C i₀` to a morphism between `updateObj` families. -/
private noncomputable def updateHom [DecidableEq ι] (X : ∀ k, C k) (i₀ : ι)
    {Y₁ Y₂ : C i₀} (f : Y₁ ⟶ Y₂) : updateObj X i₀ Y₁ ⟶ updateObj X i₀ Y₂ :=
  fun k ↦ if hk : k = i₀ then by
      subst hk
      exact eqToHom (updateObj_self X k Y₁) ≫ f ≫ eqToHom (updateObj_self X k Y₂).symm
    else
      eqToHom (updateObj_ne X hk Y₁) ≫ 𝟙 (X k) ≫ eqToHom (updateObj_ne X hk Y₂).symm

private lemma updateHom_self [DecidableEq ι] (X : ∀ k, C k) (i₀ : ι)
    {Y₁ Y₂ : C i₀} (f : Y₁ ⟶ Y₂) :
    updateHom X i₀ f i₀ =
      eqToHom (updateObj_self X i₀ Y₁) ≫ f ≫ eqToHom (updateObj_self X i₀ Y₂).symm :=
  dite_eq_left rfl

private lemma updateHom_ne [DecidableEq ι] (X : ∀ k, C k) {i₀ k : ι} (hk : k ≠ i₀)
    {Y₁ Y₂ : C i₀} (f : Y₁ ⟶ Y₂) :
    updateHom X i₀ f k =
      eqToHom (updateObj_ne X hk Y₁) ≫ 𝟙 (X k) ≫ eqToHom (updateObj_ne X hk Y₂).symm :=
  dite_eq_right hk

private lemma updateHom_id [DecidableEq ι] (X : ∀ k, C k) (i₀ : ι) (Y : C i₀) :
    updateHom X i₀ (𝟙 Y) = 𝟙 (updateObj X i₀ Y) := by
  funext k
  by_cases hk : k = i₀
  · subst hk
    rw [updateHom_self]
    simp
  · rw [updateHom_ne X hk]
    simp

private lemma updateHom_comp [DecidableEq ι] (X : ∀ k, C k) (i₀ : ι)
    {Y₁ Y₂ Y₃ : C i₀} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    updateHom X i₀ (f ≫ g) = updateHom X i₀ f ≫ updateHom X i₀ g := by
  funext k
  change updateHom X i₀ (f ≫ g) k = updateHom X i₀ f k ≫ updateHom X i₀ g k
  by_cases hk : k = i₀
  · subst hk
    simp only [updateHom_self, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · simp only [updateHom_ne X hk, Category.id_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl]

/-- Functor `C i₀ ⥤ ∀ k, C k` replacing coordinate `i₀` of `X` while keeping other coordinates
fixed at `X k`. -/
private noncomputable def updateFunctor [DecidableEq ι] (X : ∀ k, C k) (i₀ : ι) :
    C i₀ ⥤ ∀ k, C k where
  obj Y := updateObj X i₀ Y
  map f := updateHom X i₀ f
  map_id Y := updateHom_id X i₀ Y
  map_comp f g := updateHom_comp X i₀ f g

/-- When `HasCardinalLT ι κ`, any family `X : ∀ i, C i` of `κ`-presentable objects is
`κ`-presentable in `∀ i, C i`, provided every `C i` has `κ`-filtered colimits. -/
lemma isCardinalPresentable_of_forall {κ : Cardinal.{w}} (hι : HasCardinalLT ι κ)
    [Fact κ.IsRegular] [∀ i, HasCardinalFilteredColimits.{w} (C i) κ]
    (X : ∀ i, C i) [∀ i, IsCardinalPresentable (X i) κ] :
    IsCardinalPresentable X κ := by
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have (i : ι) : HasColimitsOfShape J (C i) :=
    HasCardinalFilteredColimits.hasColimitsOfShape (C := C i) (κ := κ) J
  have (i : ι) : PreservesColimitsOfShape J (Pi.eval C i) :=
    preservesColimitsOfShape_eval i
  have hc_eval (i : ι) : IsColimit ((Pi.eval C i).mapCocone c) :=
    isColimitOfPreserves (Pi.eval C i) hc
  have hJ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · have hex (i : ι) : ∃ (k : J) (p : X i ⟶ (F.obj k) i), p ≫ c.ι.app k i = g i :=
      IsCardinalPresentable.exists_hom_of_isColimit κ (hc_eval i) (g i)
    let k (i : ι) : J := (hex i).choose
    let p (i : ι) : X i ⟶ (F.obj (k i)) i := (hex i).choose_spec.choose
    have hp (i : ι) : p i ≫ c.ι.app (k i) i = g i := (hex i).choose_spec.choose_spec
    let m : J := IsCardinalFiltered.max k hι
    let u (i : ι) : k i ⟶ m := IsCardinalFiltered.toMax k hι i
    refine ⟨m, fun i ↦ p i ≫ F.map (u i) i, ?_⟩
    funext i
    have hnat : F.map (u i) i ≫ c.ι.app m i = c.ι.app (k i) i := congrFun (c.w (u i)) i
    change (p i ≫ F.map (u i) i) ≫ c.ι.app m i = g i
    rw [Category.assoc, hnat, hp i]
  · have heq (i : ι) : ∃ (k : J) (a : j ⟶ k), f₁ i ≫ F.map a i = f₂ i ≫ F.map a i :=
      IsCardinalPresentable.exists_eq_of_isColimit' κ (hc_eval i) (f₁ i) (f₂ i) (congrFun hf i)
    let k (i : ι) : J := (heq i).choose
    let a (i : ι) : j ⟶ k i := (heq i).choose_spec.choose
    have ha (i : ι) : f₁ i ≫ F.map (a i) i = f₂ i ≫ F.map (a i) i :=
      (heq i).choose_spec.choose_spec
    obtain ⟨m, b, c₀, hbc⟩ := IsCardinalFiltered.wideSpan (κ := κ) a hι
    refine ⟨m, c₀, ?_⟩
    funext i
    have hcomp : F.map c₀ i = F.map (a i) i ≫ F.map (b i) i := by
      rw [← hbc i, F.map_comp]
      rfl
    change f₁ i ≫ F.map c₀ i = f₂ i ≫ F.map c₀ i
    rw [hcomp, ← Category.assoc, ha i, Category.assoc]

/-- Given a family of objects `X : ∀ i, C i` which is `κ`-presentable in `∀ i, C i`, every
coordinate `X i` is `κ`-presentable in `C i`, provided every `C k` has `κ`-filtered colimits. -/
lemma isCardinalPresentable_apply {κ : Cardinal.{w}} (X : ∀ i, C i) [Fact κ.IsRegular]
    [∀ k, HasCardinalFilteredColimits.{w} (C k) κ]
    [IsCardinalPresentable X κ] (i₀ : ι) :
    IsCardinalPresentable (X i₀) κ := by
  classical
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have (k : ι) : HasColimitsOfShape J (C k) :=
    HasCardinalFilteredColimits.hasColimitsOfShape (C := C k) (κ := κ) J
  have hJ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let U : C i₀ ⥤ ∀ k, C k := updateFunctor X i₀
  let cG : Cocone (F ⋙ U) := U.mapCocone c
  have hcG : IsColimit cG := by
    refine isColimitOfEval cG fun k ↦ ?_
    by_cases h : k = i₀
    · subst h
      let hiso : (F ⋙ U) ⋙ Pi.eval C k ≅ F :=
        NatIso.ofComponents (fun j ↦ eqToIso (updateObj_self X k (F.obj j)))
          (fun u ↦ by
            change updateHom X k (F.map u) k ≫ eqToHom (updateObj_self X k _) =
              eqToHom (updateObj_self X k _) ≫ F.map u
            rw [updateHom_self]
            simp)
      have hc' : IsColimit ((Cocone.precompose hiso.hom).obj c) :=
        (IsColimit.precomposeHomEquiv hiso c).symm hc
      refine IsColimit.ofIsoColimit hc'
        (Cocone.ext (eqToIso (updateObj_self X k c.pt)).symm fun j ↦ ?_)
      change (eqToHom (updateObj_self X k (F.obj j)) ≫ c.ι.app j) ≫
          eqToHom (updateObj_self X k c.pt).symm = updateHom X k (c.ι.app j) k
      rw [updateHom_self, Category.assoc]
    · let hiso : (F ⋙ U) ⋙ Pi.eval C k ≅ (Functor.const J).obj (X k) :=
        NatIso.ofComponents (fun j ↦ eqToIso (updateObj_ne X h (F.obj j)))
          (fun u ↦ by
            change updateHom X i₀ (F.map u) k ≫ eqToHom (updateObj_ne X h _) =
              eqToHom (updateObj_ne X h _) ≫ 𝟙 (X k)
            rw [updateHom_ne X h]
            simp)
      let cConst : Cocone ((Functor.const J).obj (X k)) :=
        { pt := X k
          ι := { app := fun _ ↦ 𝟙 (X k), naturality := fun _ _ _ ↦ by simp } }
      have : IsIso (cConst.ι.app hJ.nonempty.some) := inferInstanceAs (IsIso (𝟙 (X k)))
      have hc_const : IsColimit cConst :=
        Functor.IsEventuallyConstantFrom.isColimitOfIsIso (i₀ := hJ.nonempty.some)
          (fun _ _ ↦ by dsimp [cConst]; infer_instance) _
      have hc' : IsColimit ((Cocone.precompose hiso.hom).obj cConst) :=
        (IsColimit.precomposeHomEquiv hiso cConst).symm hc_const
      refine IsColimit.ofIsoColimit hc'
        (Cocone.ext (eqToIso (updateObj_ne X h c.pt)).symm fun j ↦ ?_)
      change (eqToHom (updateObj_ne X h (F.obj j)) ≫ 𝟙 (X k)) ≫
          eqToHom (updateObj_ne X h c.pt).symm = updateHom X i₀ (c.ι.app j) k
      rw [updateHom_ne X h, Category.assoc]
  have hUX : X = updateObj X i₀ (X i₀) := by
    funext k
    by_cases h : k = i₀
    · subst h; exact (updateObj_self X k (X k)).symm
    · exact (updateObj_ne X h (X i₀)).symm
  let eX : X ≅ U.obj (X i₀) := eqToIso hUX
  have heX_i₀ : eX.hom i₀ = eqToHom (updateObj_self X i₀ (X i₀)).symm := by
    change (eqToHom hUX) i₀ = eqToHom (updateObj_self X i₀ (X i₀)).symm
    have hpi : ∀ {A B : ∀ k, C k} (h : A = B), (eqToHom h) i₀ = eqToHom (congrFun h i₀) := by
      rintro A _ rfl; rfl
    exact hpi hUX
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, p, hp⟩ :=
      IsCardinalPresentable.exists_hom_of_isColimit κ hcG (eX.hom ≫ U.map g)
    let p₀ : X i₀ ⟶ F.obj j := p i₀ ≫ eqToHom (updateObj_self X i₀ (F.obj j))
    refine ⟨j, p₀, ?_⟩
    have hpi : p i₀ ≫ updateHom X i₀ (c.ι.app j) i₀ = eX.hom i₀ ≫ updateHom X i₀ g i₀ :=
      congrFun hp i₀
    rw [heX_i₀, updateHom_self, updateHom_self] at hpi
    have hpi' : (p i₀ ≫ eqToHom (updateObj_self X i₀ (F.obj j)) ≫ c.ι.app j ≫
          eqToHom (updateObj_self X i₀ c.pt).symm) ≫ eqToHom (updateObj_self X i₀ c.pt) =
        (eqToHom (updateObj_self X i₀ (X i₀)).symm ≫ eqToHom (updateObj_self X i₀ (X i₀)) ≫ g ≫
          eqToHom (updateObj_self X i₀ c.pt).symm) ≫ eqToHom (updateObj_self X i₀ c.pt) :=
      congrArg (fun m ↦ m ≫ eqToHom (updateObj_self X i₀ c.pt)) hpi
    simpa [p₀, Category.assoc] using hpi'
  · have hfG : (eX.hom ≫ U.map f₁) ≫ cG.ι.app j = (eX.hom ≫ U.map f₂) ≫ cG.ι.app j := by
      rw [Category.assoc, Category.assoc]
      change eX.hom ≫ U.map f₁ ≫ U.map (c.ι.app j) = eX.hom ≫ U.map f₂ ≫ U.map (c.ι.app j)
      rw [← U.map_comp, ← U.map_comp, hf]
    obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcG
      (eX.hom ≫ U.map f₁) (eX.hom ≫ U.map f₂) hfG
    refine ⟨j', a, ?_⟩
    have hai : (eX.hom i₀ ≫ updateHom X i₀ f₁ i₀) ≫ updateHom X i₀ (F.map a) i₀ =
        (eX.hom i₀ ≫ updateHom X i₀ f₂ i₀) ≫ updateHom X i₀ (F.map a) i₀ :=
      congrFun ha i₀
    rw [heX_i₀, updateHom_self, updateHom_self, updateHom_self] at hai
    have hai' : ((eqToHom (updateObj_self X i₀ (X i₀)).symm ≫
          eqToHom (updateObj_self X i₀ (X i₀)) ≫ f₁ ≫
          eqToHom (updateObj_self X i₀ (F.obj j)).symm) ≫
          eqToHom (updateObj_self X i₀ (F.obj j)) ≫ F.map a ≫
          eqToHom (updateObj_self X i₀ (F.obj j')).symm) ≫
          eqToHom (updateObj_self X i₀ (F.obj j')) =
        ((eqToHom (updateObj_self X i₀ (X i₀)).symm ≫
          eqToHom (updateObj_self X i₀ (X i₀)) ≫ f₂ ≫
          eqToHom (updateObj_self X i₀ (F.obj j)).symm) ≫
          eqToHom (updateObj_self X i₀ (F.obj j)) ≫ F.map a ≫
          eqToHom (updateObj_self X i₀ (F.obj j')).symm) ≫
          eqToHom (updateObj_self X i₀ (F.obj j')) :=
      congrArg (fun m ↦ m ≫ eqToHom (updateObj_self X i₀ (F.obj j'))) hai
    simpa [Category.assoc] using hai'

/-- Coordinatewise characterization of `κ`-presentable objects in an indexed product category
`∀ i, C i` with `HasCardinalLT ι κ` and `κ`-filtered colimits in each factor. -/
theorem isCardinalPresentable_iff {κ : Cardinal.{w}} (hι : HasCardinalLT ι κ) [Fact κ.IsRegular]
    [∀ i, HasCardinalFilteredColimits.{w} (C i) κ] (X : ∀ i, C i) :
    IsCardinalPresentable X κ ↔ ∀ i, IsCardinalPresentable (X i) κ :=
  ⟨fun _ i ↦ isCardinalPresentable_apply X i, fun _ ↦ isCardinalPresentable_of_forall hι X⟩

/-- Projection `Pi.eval J i : (∀ k, J k) ⥤ J i` is final whenever every `J k` is filtered. -/
private instance instFinalEval {J : ι → Type u} [∀ k, Category.{v} (J k)]
    [∀ k, IsFiltered (J k)] (i : ι) : (Pi.eval J i).Final := by
  classical
  have : IsFiltered (∀ k, J k) := by
    let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
    have (k : ι) : IsCardinalFiltered (J k) Cardinal.aleph0.{v} :=
      (isCardinalFiltered_aleph0_iff (J k)).2 inferInstance
    exact (isCardinalFiltered_aleph0_iff (∀ k, J k)).1 inferInstance
  rw [Functor.final_iff_of_isFiltered]
  refine ⟨fun d ↦ ⟨fun k ↦ if h : k = i then h ▸ d else IsFiltered.nonempty.some,
      ⟨eqToHom (by simp)⟩⟩, fun {d j} g₁ g₂ ↦ ?_⟩
  let m : J i := IsFiltered.coeq g₁ g₂
  let h : j i ⟶ m := IsFiltered.coeqHom g₁ g₂
  have hj : j = updateObj j i (j i) := by
    funext k
    by_cases hk : k = i
    · subst hk; exact (updateObj_self j k (j k)).symm
    · exact (updateObj_ne j hk (j i)).symm
  let t : j ⟶ updateObj j i m := eqToHom hj ≫ updateHom j i h
  refine ⟨updateObj j i m, t, ?_⟩
  have hpi : ∀ {A B : ∀ k, J k} (hab : A = B), (eqToHom hab) i = eqToHom (congrFun hab i) := by
    rintro A _ rfl; rfl
  have ht : (Pi.eval J i).map t = h ≫ eqToHom (updateObj_self j i m).symm := by
    change (eqToHom hj) i ≫ updateHom j i h i = h ≫ eqToHom (updateObj_self j i m).symm
    rw [hpi hj, updateHom_self]
    simp
  change g₁ ≫ (Pi.eval J i).map t = g₂ ≫ (Pi.eval J i).map t
  rw [ht]
  have hcond : g₁ ≫ h = g₂ ≫ h := IsFiltered.coeq_condition g₁ g₂
  calc
    g₁ ≫ h ≫ eqToHom (updateObj_self j i m).symm
      = (g₁ ≫ h) ≫ eqToHom (updateObj_self j i m).symm := (Category.assoc g₁ h _).symm
    _ = (g₂ ≫ h) ≫ eqToHom (updateObj_self j i m).symm := by rw [hcond]
    _ = g₂ ≫ h ≫ eqToHom (updateObj_self j i m).symm := Category.assoc g₂ h _

/-- If `ι` has cardinality `< κ` and each `C i` is `κ`-accessible, then the indexed product
category `∀ i, C i` is `κ`-accessible. -/
theorem isCardinalAccessibleCategory {κ : Cardinal.{w}} (hι : HasCardinalLT ι κ) [Fact κ.IsRegular]
    [∀ i, IsCardinalAccessibleCategory.{w} (C i) κ] :
    IsCardinalAccessibleCategory.{w} (∀ i, C i) κ := by
  have hloc : LocallySmall.{w} (∀ i, C i) := locallySmall_of_hasCardinalLT hι
  have hsmall_ι : Small.{w} ι := hι.small
  have hgen (i : ι) := HasCardinalFilteredGenerator.exists_small_generator (C i) κ
  let P_i (i : ι) : ObjectProperty (C i) := (hgen i).choose
  have hP_small (i : ι) : ObjectProperty.Small.{w} (P_i i) := (hgen i).choose_spec.choose
  have hP_gen (i : ι) : (P_i i).IsCardinalFilteredGenerator κ := (hgen i).choose_spec.choose_spec
  let P : ObjectProperty (∀ i, C i) := fun X ↦ ∀ i, P_i i (X i)
  have hP_sub_small : ObjectProperty.Small.{w} P := by
    change Small.{w} (Subtype P)
    let e : Subtype P ≃ ∀ i, Subtype (P_i i) :=
      { toFun := fun X i ↦ ⟨X.val i, X.property i⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact small_of_injective e.injective
  have hP_ess : ObjectProperty.EssentiallySmall.{w} P := inferInstance
  have hP_filt : P.IsCardinalFilteredGenerator κ := by
    refine ObjectProperty.IsCardinalFilteredGenerator.mk'.{max u' w, max u' w} ?_ ?_
    · intro X hX
      change IsCardinalPresentable X κ
      rw [isCardinalPresentable_iff hι]
      intro i
      exact (hP_gen i).le_isCardinalPresentable _ (hX i)
    · intro X
      have hex (i : ι) := (hP_gen i).exists_colimitsOfShape (X i)
      let J (i : ι) : Type w := (hex i).choose
      let _instCat (i : ι) : SmallCategory (J i) := (hex i).choose_spec.choose
      let _instFilt (i : ι) : IsCardinalFiltered (J i) κ :=
        (hex i).choose_spec.choose_spec.choose
      let p (i : ι) : (P_i i).ColimitOfShape (J i) (X i) :=
        (hex i).choose_spec.choose_spec.choose_spec.some
      have _instFiltOrd (i : ι) : IsFiltered (J i) := isFiltered_of_isCardinalFiltered (J i) κ
      have hJ_small : Small.{w} (∀ i, J i) := inferInstance
      have hJ_loc : LocallySmall.{w} (∀ i, J i) := locallySmall_of_hasCardinalLT hι
      have hJ_ess : EssentiallySmall.{w} (∀ i, J i) :=
        essentiallySmall_of_small_of_locallySmall (∀ i, J i)
      have hJ_filt : IsCardinalFiltered (∀ i, J i) κ := inferInstance
      let diag : (∀ i, J i) ⥤ ∀ i, C i :=
        { obj := fun j i ↦ (p i).diag.obj (j i)
          map := fun f i ↦ (p i).diag.map (f i)
          map_id := fun j ↦ by funext i; exact (p i).diag.map_id (j i)
          map_comp := fun f g ↦ by funext i; exact (p i).diag.map_comp (f i) (g i) }
      let c : Cocone diag :=
        { pt := X
          ι :=
            { app := fun j i ↦ (p i).ι.app (j i)
              naturality := fun j₁ j₂ f ↦ by
                funext i
                simp [diag] } }
      have hc : IsColimit c := by
        refine isColimitOfEval c fun i ↦ ?_
        let hnat : diag ⋙ Pi.eval C i ≅ Pi.eval J i ⋙ (p i).diag :=
          NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
            change (p i).diag.map _ ≫ 𝟙 _ = 𝟙 _ ≫ (p i).diag.map _
            simp)
        have hfin : (Pi.eval J i).Final := instFinalEval i
        have hcolim_wh : IsColimit ((p i).cocone.whisker (Pi.eval J i)) :=
          (Functor.Final.isColimitWhiskerEquiv (Pi.eval J i) (p i).cocone).symm (p i).isColimit
        have hpre : IsColimit ((Cocone.precompose hnat.hom).obj
            ((p i).cocone.whisker (Pi.eval J i))) :=
          (IsColimit.precomposeHomEquiv hnat _).symm hcolim_wh
        refine IsColimit.ofIsoColimit hpre (Cocone.ext (Iso.refl _) fun j ↦ ?_)
        change (𝟙 ((p i).diag.obj (j i)) ≫ (p i).ι.app (j i)) ≫ 𝟙 (X i) = (p i).ι.app (j i)
        simp
      refine ⟨∀ i, J i, inferInstance, hJ_ess, hJ_filt, ⟨⟨⟨diag, c.ι, hc⟩, fun j i ↦ ?_⟩⟩⟩
      exact (p i).prop_diag_obj (j i)
  have _ := hasCardinalFilteredColimits (C := C) κ
  exact
    { exists_generator := ⟨P, hP_ess, hP_filt⟩ }

/-- If `ι` has cardinality `< κ` and each `C i` is locally `κ`-presentable, then the indexed
product category `∀ i, C i` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable {κ : Cardinal.{w}} (hι : HasCardinalLT ι κ) [Fact κ.IsRegular]
    [∀ i, IsCardinalLocallyPresentable.{w} (C i) κ] :
    IsCardinalLocallyPresentable.{w} (∀ i, C i) κ := by
  have _ := isCardinalAccessibleCategory (C := C) hι
  let _ := hasColimitsOfSize.{w, w} (C := C)
  exact {}

end Accessibility

end Pi

namespace Prod

section Colimits

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
variable {J : Type w} [Category.{w'} J]

/-- Componentwise projection of a cocone in `C₁ × C₂` to `C₁`. -/
@[expose, simps!]
def coconeFst {F : J ⥤ C₁ × C₂} (c : Cocone F) : Cocone (F ⋙ Prod.fst C₁ C₂) :=
  (Prod.fst C₁ C₂).mapCocone c

/-- Componentwise projection of a cocone in `C₁ × C₂` to `C₂`. -/
@[expose, simps!]
def coconeSnd {F : J ⥤ C₁ × C₂} (c : Cocone F) : Cocone (F ⋙ Prod.snd C₁ C₂) :=
  (Prod.snd C₁ C₂).mapCocone c

/-- Assemble a pair of cocones in `C₁` and `C₂` into a cocone in `C₁ × C₂`. -/
@[expose, simps]
def coconeOfPair {F : J ⥤ C₁ × C₂}
    (c₁ : Cocone (F ⋙ Prod.fst C₁ C₂)) (c₂ : Cocone (F ⋙ Prod.snd C₁ C₂)) : Cocone F where
  pt := (c₁.pt, c₂.pt)
  ι :=
    { app := fun j ↦ (c₁.ι.app j, c₂.ι.app j)
      naturality := fun _ _ f ↦ by
        ext
        · exact c₁.ι.naturality f
        · exact c₂.ι.naturality f }

/-- A pair of colimit cocones in `C₁` and `C₂` assembles into a colimit cocone in `C₁ × C₂`. -/
@[expose]
def isColimitCoconeOfPair {F : J ⥤ C₁ × C₂}
    {c₁ : Cocone (F ⋙ Prod.fst C₁ C₂)} {c₂ : Cocone (F ⋙ Prod.snd C₁ C₂)}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) : IsColimit (coconeOfPair c₁ c₂) where
  desc s := (hc₁.desc (coconeFst s), hc₂.desc (coconeSnd s))
  fac s j := by
    ext
    · exact hc₁.fac (coconeFst s) j
    · exact hc₂.fac (coconeSnd s) j
  uniq s m hm := by
    ext
    · exact hc₁.uniq (coconeFst s) m.1 fun j ↦ congrArg _root_.Prod.fst (hm j)
    · exact hc₂.uniq (coconeSnd s) m.2 fun j ↦ congrArg _root_.Prod.snd (hm j)

/-- A cocone in `C₁ × C₂` is a colimit cocone if both projections are colimit cocones. -/
@[expose]
def isColimitOfPair {F : J ⥤ C₁ × C₂} (c : Cocone F)
    (hc₁ : IsColimit ((Prod.fst C₁ C₂).mapCocone c))
    (hc₂ : IsColimit ((Prod.snd C₁ C₂).mapCocone c)) : IsColimit c :=
  IsColimit.ofIsoColimit (isColimitCoconeOfPair hc₁ hc₂)
    (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _)

/-- If `F ⋙ Prod.fst C₁ C₂` and `F ⋙ Prod.snd C₁ C₂` both have colimits, so does `F`. -/
theorem hasColimit_of_pair {F : J ⥤ C₁ × C₂}
    [HasColimit (F ⋙ Prod.fst C₁ C₂)] [HasColimit (F ⋙ Prod.snd C₁ C₂)] : HasColimit F :=
  HasColimit.mk
    { cocone := coconeOfPair (colimit.cocone _) (colimit.cocone _)
      isColimit := isColimitCoconeOfPair (colimit.isColimit _) (colimit.isColimit _) }

/-- If `C₁` and `C₂` have colimits of shape `J`, then `C₁ × C₂` has colimits of shape `J`. -/
theorem hasColimitsOfShape [HasColimitsOfShape J C₁] [HasColimitsOfShape J C₂] :
    HasColimitsOfShape J (C₁ × C₂) where
  has_colimit _ := hasColimit_of_pair

/-- If `C₁` and `C₂` have colimits of size `(w', w)`, then `C₁ × C₂` has colimits of size
`(w', w)`. -/
theorem hasColimitsOfSize [HasColimitsOfSize.{w', w} C₁] [HasColimitsOfSize.{w', w} C₂] :
    HasColimitsOfSize.{w', w} (C₁ × C₂) where
  has_colimits_of_shape _ _ := hasColimitsOfShape

/-- Whenever `C₁` and `C₂` have colimits of shape `J`, `Prod.fst C₁ C₂` preserves them. -/
theorem preservesColimitsOfShape_fst [HasColimitsOfShape J C₁] [HasColimitsOfShape J C₂] :
    PreservesColimitsOfShape J (Prod.fst C₁ C₂) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitCoconeOfPair (colimit.isColimit (F ⋙ Prod.fst C₁ C₂))
        (colimit.isColimit (F ⋙ Prod.snd C₁ C₂)))
      (IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ Prod.fst C₁ C₂))
        (Cocone.ext (Iso.refl _) fun _ ↦ by
          change (colimit.cocone (F ⋙ Prod.fst C₁ C₂)).ι.app _ ≫ 𝟙 _ =
            (colimit.cocone (F ⋙ Prod.fst C₁ C₂)).ι.app _
          exact Category.comp_id _))

/-- Whenever `C₁` and `C₂` have colimits of shape `J`, `Prod.snd C₁ C₂` preserves them. -/
theorem preservesColimitsOfShape_snd [HasColimitsOfShape J C₁] [HasColimitsOfShape J C₂] :
    PreservesColimitsOfShape J (Prod.snd C₁ C₂) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitCoconeOfPair (colimit.isColimit (F ⋙ Prod.fst C₁ C₂))
        (colimit.isColimit (F ⋙ Prod.snd C₁ C₂)))
      (IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ Prod.snd C₁ C₂))
        (Cocone.ext (Iso.refl _) fun _ ↦ by
          change (colimit.cocone (F ⋙ Prod.snd C₁ C₂)).ι.app _ ≫ 𝟙 _ =
            (colimit.cocone (F ⋙ Prod.snd C₁ C₂)).ι.app _
          exact Category.comp_id _))

/-- If `C₁` and `C₂` have `κ`-filtered colimits, then `C₁ × C₂` has `κ`-filtered colimits. -/
theorem hasCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C₁ κ] [HasCardinalFilteredColimits.{w} C₂ κ] :
    HasCardinalFilteredColimits.{w} (C₁ × C₂) κ where
  hasColimitsOfShape' J _ _ := by
    have : HasColimitsOfShape J C₁ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₁) (κ := κ) J
    have : HasColimitsOfShape J C₂ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₂) (κ := κ) J
    exact hasColimitsOfShape

/-- If `C₁` and `C₂` have `κ`-filtered colimits, `Prod.fst C₁ C₂` is `κ`-accessible. -/
theorem isCardinalAccessible_fst (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C₁ κ] [HasCardinalFilteredColimits.{w} C₂ κ] :
    (Prod.fst C₁ C₂).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J C₁ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₁) (κ := κ) J
    have : HasColimitsOfShape J C₂ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₂) (κ := κ) J
    exact preservesColimitsOfShape_fst

/-- If `C₁` and `C₂` have `κ`-filtered colimits, `Prod.snd C₁ C₂` is `κ`-accessible. -/
theorem isCardinalAccessible_snd (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C₁ κ] [HasCardinalFilteredColimits.{w} C₂ κ] :
    (Prod.snd C₁ C₂).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J C₁ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₁) (κ := κ) J
    have : HasColimitsOfShape J C₂ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₂) (κ := κ) J
    exact preservesColimitsOfShape_snd

end Colimits

section Accessibility

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]

/-- In a binary product category `C₁ × C₂` whose factors admit `κ`-filtered colimits, an object
`X = (X₁, X₂)` is `κ`-presentable if and only if both `X₁` and `X₂` are `κ`-presentable. -/
theorem isCardinalPresentable_iff {κ : Cardinal.{w}} (X : C₁ × C₂) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C₁ κ] [HasCardinalFilteredColimits.{w} C₂ κ] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.1 κ ∧ IsCardinalPresentable X.2 κ := by
  constructor
  · intro hX
    constructor
    · refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
      have : HasColimitsOfShape J C₁ :=
        HasCardinalFilteredColimits.hasColimitsOfShape (C := C₁) (κ := κ) J
      have : HasColimitsOfShape J C₂ :=
        HasCardinalFilteredColimits.hasColimitsOfShape (C := C₂) (κ := κ) J
      have hJ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
      let G : J ⥤ C₁ × C₂ := Functor.prod' F ((Functor.const J).obj X.2)
      let cG : Cocone G :=
        { pt := (c.pt, X.2)
          ι :=
            { app := fun j ↦ (c.ι.app j, 𝟙 X.2)
              naturality := fun _ _ u ↦ by ext <;> simp [G] } }
      have hcG : IsColimit cG := by
        refine isColimitOfPair cG
          (IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) fun _ ↦ by simp [cG])) ?_
        have : IsIso (((Prod.snd C₁ C₂).mapCocone cG).ι.app hJ.nonempty.some) :=
          inferInstanceAs (IsIso (𝟙 X.2))
        have (j₁ j₂ : J) (f : j₁ ⟶ j₂) : IsIso ((G ⋙ Prod.snd C₁ C₂).map f) :=
          inferInstanceAs (IsIso (𝟙 X.2))
        exact Functor.IsEventuallyConstantFrom.isColimitOfIsIso (i₀ := hJ.nonempty.some)
          (fun _ _ ↦ inferInstance) _
      refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
      · obtain ⟨j, p, hp⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcG (g, 𝟙 X.2)
        exact ⟨j, p.1, congrArg _root_.Prod.fst hp⟩
      · obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcG
          (f₁, 𝟙 X.2) (f₂, 𝟙 X.2) (Prod.ext hf rfl)
        exact ⟨j', a, congrArg _root_.Prod.fst ha⟩
    · refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
      have : HasColimitsOfShape J C₁ :=
        HasCardinalFilteredColimits.hasColimitsOfShape (C := C₁) (κ := κ) J
      have : HasColimitsOfShape J C₂ :=
        HasCardinalFilteredColimits.hasColimitsOfShape (C := C₂) (κ := κ) J
      have hJ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
      let G : J ⥤ C₁ × C₂ := Functor.prod' ((Functor.const J).obj X.1) F
      let cG : Cocone G :=
        { pt := (X.1, c.pt)
          ι :=
            { app := fun j ↦ (𝟙 X.1, c.ι.app j)
              naturality := fun _ _ u ↦ by
                change (𝟙 X.1 ≫ 𝟙 X.1, F.map u ≫ c.ι.app _) =
                  (𝟙 X.1 ≫ 𝟙 X.1, c.ι.app _ ≫ 𝟙 c.pt)
                simp } }
      have hcG : IsColimit cG := by
        refine isColimitOfPair cG ?_
          (IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) fun _ ↦ by simp [cG]))
        have : IsIso (((Prod.fst C₁ C₂).mapCocone cG).ι.app hJ.nonempty.some) :=
          inferInstanceAs (IsIso (𝟙 X.1))
        have (j₁ j₂ : J) (f : j₁ ⟶ j₂) : IsIso ((G ⋙ Prod.fst C₁ C₂).map f) :=
          inferInstanceAs (IsIso (𝟙 X.1))
        exact Functor.IsEventuallyConstantFrom.isColimitOfIsIso (i₀ := hJ.nonempty.some)
          (fun _ _ ↦ inferInstance) _
      refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
      · obtain ⟨j, p, hp⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcG (𝟙 X.1, g)
        exact ⟨j, p.2, congrArg _root_.Prod.snd hp⟩
      · obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcG
          (𝟙 X.1, f₁) (𝟙 X.1, f₂) (Prod.ext rfl hf)
        exact ⟨j', a, congrArg _root_.Prod.snd ha⟩
  · rintro ⟨h₁, h₂⟩
    refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
    have : HasColimitsOfShape J C₁ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₁) (κ := κ) J
    have : HasColimitsOfShape J C₂ :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C := C₂) (κ := κ) J
    have _ := preservesColimitsOfShape_fst (C₁ := C₁) (C₂ := C₂) (J := J)
    have _ := preservesColimitsOfShape_snd (C₁ := C₁) (C₂ := C₂) (J := J)
    have hc₁ : IsColimit ((Prod.fst C₁ C₂).mapCocone c) := isColimitOfPreserves (Prod.fst C₁ C₂) hc
    have hc₂ : IsColimit ((Prod.snd C₁ C₂).mapCocone c) := isColimitOfPreserves (Prod.snd C₁ C₂) hc
    have hJ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
    · obtain ⟨j₁, p₁, hp₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc₁ g.1
      obtain ⟨j₂, p₂, hp₂⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc₂ g.2
      let m := IsFiltered.max j₁ j₂
      let u₁ : j₁ ⟶ m := IsFiltered.leftToMax j₁ j₂
      let u₂ : j₂ ⟶ m := IsFiltered.rightToMax j₁ j₂
      refine ⟨m, (p₁ ≫ (F.map u₁).1, p₂ ≫ (F.map u₂).2), ?_⟩
      ext
      · change (p₁ ≫ (F.map u₁).1) ≫ (c.ι.app m).1 = g.1
        have hw₁ : (F.map u₁).1 ≫ (c.ι.app m).1 = (c.ι.app j₁).1 :=
          congrArg _root_.Prod.fst (c.w u₁)
        rw [Category.assoc, hw₁]
        exact hp₁
      · change (p₂ ≫ (F.map u₂).2) ≫ (c.ι.app m).2 = g.2
        have hw₂ : (F.map u₂).2 ≫ (c.ι.app m).2 = (c.ι.app j₂).2 :=
          congrArg _root_.Prod.snd (c.w u₂)
        rw [Category.assoc, hw₂]
        exact hp₂
    · obtain ⟨k₁, a₁, ha₁⟩ :=
        IsCardinalPresentable.exists_eq_of_isColimit' κ hc₁ f₁.1 f₂.1
          (congrArg _root_.Prod.fst hf)
      obtain ⟨k₂, a₂, ha₂⟩ :=
        IsCardinalPresentable.exists_eq_of_isColimit' κ hc₂ f₁.2 f₂.2
          (congrArg _root_.Prod.snd hf)
      let m := IsFiltered.max k₁ k₂
      let b₁ : k₁ ⟶ m := IsFiltered.leftToMax k₁ k₂
      let b₂ : k₂ ⟶ m := IsFiltered.rightToMax k₁ k₂
      let n := IsFiltered.coeq (a₁ ≫ b₁) (a₂ ≫ b₂)
      let h : m ⟶ n := IsFiltered.coeqHom (a₁ ≫ b₁) (a₂ ≫ b₂)
      let e : j ⟶ n := (a₁ ≫ b₁) ≫ h
      have he₂ : e = (a₂ ≫ b₂) ≫ h := IsFiltered.coeq_condition (a₁ ≫ b₁) (a₂ ≫ b₂)
      refine ⟨n, e, ?_⟩
      ext
      · change f₁.1 ≫ (F.map ((a₁ ≫ b₁) ≫ h)).1 = f₂.1 ≫ (F.map ((a₁ ≫ b₁) ≫ h)).1
        simp only [F.map_comp, prod_comp, ← Category.assoc]
        have ha₁' : f₁.1 ≫ (F.map a₁).1 = f₂.1 ≫ (F.map a₁).1 := ha₁
        rw [ha₁']
      · rw [he₂]
        change f₁.2 ≫ (F.map ((a₂ ≫ b₂) ≫ h)).2 = f₂.2 ≫ (F.map ((a₂ ≫ b₂) ≫ h)).2
        simp only [F.map_comp, prod_comp, ← Category.assoc]
        have ha₂' : f₁.2 ≫ (F.map a₂).2 = f₂.2 ≫ (F.map a₂).2 := ha₂
        rw [ha₂']

/-- The binary product `C₁ × C₂` of two `κ`-accessible categories is `κ`-accessible. -/
theorem isCardinalAccessibleCategory (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} C₁ κ] [IsCardinalAccessibleCategory.{w} C₂ κ] :
    IsCardinalAccessibleCategory.{w} (C₁ × C₂) κ := by
  have hloc : LocallySmall.{w} (C₁ × C₂) :=
    { hom_small := fun X Y ↦ inferInstanceAs (Small.{w} ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))) }
  obtain ⟨P₁, hP₁_small, hP₁_gen⟩ := HasCardinalFilteredGenerator.exists_small_generator C₁ κ
  obtain ⟨P₂, hP₂_small, hP₂_gen⟩ := HasCardinalFilteredGenerator.exists_small_generator C₂ κ
  let P : ObjectProperty (C₁ × C₂) := fun X ↦ P₁ X.1 ∧ P₂ X.2
  have hP_sub_small : ObjectProperty.Small.{w} P := by
    change Small.{w} (Subtype P)
    let e : Subtype P ≃ Subtype P₁ × Subtype P₂ :=
      { toFun := fun X ↦ (⟨X.val.1, X.property.1⟩, ⟨X.val.2, X.property.2⟩)
        invFun := fun p ↦ ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact small_of_injective e.injective
  have hP_ess : ObjectProperty.EssentiallySmall.{w} P := inferInstance
  have hP_filt : P.IsCardinalFilteredGenerator κ := by
    refine ObjectProperty.IsCardinalFilteredGenerator.mk'.{w, w} ?_ ?_
    · rintro ⟨X₁, X₂⟩ ⟨h₁, h₂⟩
      change IsCardinalPresentable (X₁, X₂) κ
      rw [isCardinalPresentable_iff]
      exact ⟨hP₁_gen.le_isCardinalPresentable _ h₁, hP₂_gen.le_isCardinalPresentable _ h₂⟩
    · rintro ⟨X₁, X₂⟩
      obtain ⟨J₁, _, _, ⟨p₁⟩⟩ := hP₁_gen.exists_colimitsOfShape X₁
      obtain ⟨J₂, _, _, ⟨p₂⟩⟩ := hP₂_gen.exists_colimitsOfShape X₂
      have hJ₁_ord : IsFiltered J₁ := isFiltered_of_isCardinalFiltered J₁ κ
      have hJ₂_ord : IsFiltered J₂ := isFiltered_of_isCardinalFiltered J₂ κ
      have hfin₁ : (Prod.fst J₁ J₂).Final := by
        rw [Functor.final_iff_of_isFiltered]
        refine ⟨fun d ↦ ⟨(d, IsFiltered.nonempty.some), ⟨𝟙 d⟩⟩, fun {d j} g₁ g₂ ↦
          ⟨(IsFiltered.coeq g₁ g₂, j.2), (IsFiltered.coeqHom g₁ g₂, 𝟙 j.2),
            IsFiltered.coeq_condition g₁ g₂⟩⟩
      have hfin₂ : (Prod.snd J₁ J₂).Final := by
        rw [Functor.final_iff_of_isFiltered]
        refine ⟨fun d ↦ ⟨(IsFiltered.nonempty.some, d), ⟨𝟙 d⟩⟩, fun {d j} g₁ g₂ ↦
          ⟨(j.1, IsFiltered.coeq g₁ g₂), (𝟙 j.1, IsFiltered.coeqHom g₁ g₂),
            IsFiltered.coeq_condition g₁ g₂⟩⟩
      let diag : J₁ × J₂ ⥤ C₁ × C₂ := Functor.prod p₁.diag p₂.diag
      let c : Cocone diag :=
        { pt := (X₁, X₂)
          ι :=
            { app := fun j ↦ (p₁.ι.app j.1, p₂.ι.app j.2)
              naturality := fun _ _ f ↦ by
                ext
                · simp [diag]
                · simp [diag] } }
      have hc : IsColimit c := by
        refine isColimitOfPair c ?_ ?_
        · have hwh := (Functor.Final.isColimitWhiskerEquiv (Prod.fst J₁ J₂) p₁.cocone).symm
            p₁.isColimit
          exact IsColimit.ofIsoColimit hwh (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _)
        · have hwh := (Functor.Final.isColimitWhiskerEquiv (Prod.snd J₁ J₂) p₂.cocone).symm
            p₂.isColimit
          exact IsColimit.ofIsoColimit hwh (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _)
      exact ⟨J₁ × J₂, inferInstance, inferInstance, inferInstance,
        ⟨⟨⟨diag, c.ι, hc⟩, fun j ↦ ⟨p₁.prop_diag_obj j.1, p₂.prop_diag_obj j.2⟩⟩⟩⟩
  have _ := hasCardinalFilteredColimits (C₁ := C₁) (C₂ := C₂) κ
  exact { exists_generator := ⟨P, hP_ess, hP_filt⟩ }

/-- The binary product `C₁ × C₂` of two locally `κ`-presentable categories is locally
`κ`-presentable. -/
theorem isCardinalLocallyPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} C₁ κ] [IsCardinalLocallyPresentable.{w} C₂ κ] :
    IsCardinalLocallyPresentable.{w} (C₁ × C₂) κ :=
  have _ := isCardinalAccessibleCategory (C₁ := C₁) (C₂ := C₂) κ
  let _ := hasColimitsOfSize.{w, w} (C₁ := C₁) (C₂ := C₂)
  {}

end Accessibility

end Prod

section Examples

/-- In the finite product `Fin 2 → Type 0`, the constant family `fun _ ↦ Bool` is finitely
presentable. -/
theorem Pi.isFinitelyPresentable_fin_bool :
    IsFinitelyPresentable.{0} (fun _ : Fin 2 ↦ Bool) := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  change IsCardinalPresentable (fun _ : Fin 2 ↦ Bool) Cardinal.aleph0.{0}
  rw [Pi.isCardinalPresentable_iff (hasCardinalLT_aleph0_iff (Fin 2) |>.2 inferInstance)]
  intro _
  exact (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
    ((hasCardinalLT_aleph0_iff Bool).2 inferInstance)

/-- Sharpness counterexample for `HasCardinalLT ι κ` at `κ = ℵ₀`: in the countably infinite
product `ℕ → Type 0`, the constant singleton family `fun _ ↦ PUnit` has finitely presentable
coordinates yet is not finitely presentable in `ℕ → Type 0`. -/
theorem Pi.not_isFinitelyPresentable_nat_punit :
    ¬ IsFinitelyPresentable.{0} (fun _ : ℕ ↦ PUnit.{1}) := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  change ¬ IsCardinalPresentable (fun _ : ℕ ↦ PUnit.{1}) Cardinal.aleph0.{0}
  intro hpres
  let F : ℕ ⥤ (ℕ → Type 0) :=
    { obj := fun n k ↦ ULift.{0} (PLift (k ≤ n))
      map := fun {n₁ n₂} h k ↦ TypeCat.ofHom fun x ↦ ⟨⟨x.down.down.trans (leOfHom h)⟩⟩ }
  let c : Cocone F :=
    { pt := fun _ ↦ PUnit.{1}
      ι :=
        { app := fun _ _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit
          naturality := fun _ _ _ ↦ rfl } }
  have hc : IsColimit c := by
    refine Pi.isColimitOfEval c fun k ↦ ?_
    refine Types.FilteredColimit.isColimitOf' _ _ (fun _ ↦ ?_) (fun n x₁ x₂ _ ↦ ?_)
    · exact ⟨k, ⟨⟨le_rfl⟩⟩, rfl⟩
    · refine ⟨n, 𝟙 n, ?_⟩
      cases x₁ with
      | up p₁ =>
        cases x₂ with
        | up p₂ =>
          cases p₁; cases p₂; rfl
  have hfilt : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  obtain ⟨n, f, _⟩ :=
    IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{0} hc (𝟙 (fun _ : ℕ ↦ PUnit.{1}))
  have hle : n + 1 ≤ n := (f (n + 1) PUnit.unit).down.down
  omega

end Examples

end CategoryTheory
