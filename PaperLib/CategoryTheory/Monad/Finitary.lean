module

public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Monad.Limits

import Mathlib.Data.Finset.Prod

/-!
# Finitary Endofunctors and Monads on `Type u`

Characterization of finitary endofunctors on `Type u` (functors preserving filtered colimits)
via finite supports and finite-index factorizations (Adámek–Milius–Moss, Proposition C.5.2),
together with quotient stability, creation and preservation of filtered colimits in
Eilenberg–Moore categories `T.Algebra`, and concrete positive and negative witnesses.

## Main declarations

- `CategoryTheory.Functor.HasFiniteSupport`, `CategoryTheory.Functor.hasFiniteSupport_def`:
  every element of `F.obj X` factors through the inclusion of a finite subset `s : Finset X`.
- `CategoryTheory.Functor.hasFiniteSupport_iff_exists_fin_mem_range`:
  equivalence between finite support and factorization through `ULift.{u} (Fin n) ⟶ X`.
- `CategoryTheory.Functor.preservesFilteredColimitsOfSize_of_hasFiniteSupport`,
  `CategoryTheory.Functor.hasFiniteSupport_of_preservesFilteredColimits`,
  `CategoryTheory.Functor.preservesFilteredColimits_iff_hasFiniteSupport`,
  `CategoryTheory.Functor.preservesFilteredColimitsOfSize_of_preservesFilteredColimits`:
  characterization of filtered-colimit preservation on `Type u` and universe upgrade to arbitrary
  filtered diagram sizes.
- `CategoryTheory.Functor.hasFiniteSupport_of_surjective_app`,
  `CategoryTheory.Functor.preservesFilteredColimitsOfSize_of_surjective_app`,
  `CategoryTheory.Monad.preservesFilteredColimits_of_surjective_app`:
  stability of finitariness under componentwise-surjective natural transformations and monad
  morphisms.
- `CategoryTheory.Limits.Types.FilteredColimit.isColimit_ι_surjective_of_map_surjective`:
  in a filtered colimit in `Type u` with surjective transition maps, every cocone leg is
  surjective.
- `CategoryTheory.Monad.createsColimitsOfShapeForgetOfPreservesFilteredColimits`,
  `CategoryTheory.Monad.hasColimitsOfShape_algebra_of_preservesFilteredColimits`,
  `CategoryTheory.Monad.preservesColimitsOfShape_forget_of_preservesFilteredColimits`,
  `CategoryTheory.Monad.Algebra.isColimit_exists_rep`,
  `CategoryTheory.Monad.Algebra.isColimit_eq_iff`,
  `CategoryTheory.Monad.Algebra.isColimit_ι_surjective_of_map_surjective`:
  creation, existence, preservation, and concrete `Type u` description of filtered colimits in
  Eilenberg–Moore categories of finitary monads on `Type u`.
- `CategoryTheory.Functor.hasFiniteSupport_id`,
  `CategoryTheory.Monad.hasFiniteSupport_writerTypeMonad`,
  `CategoryTheory.Monad.preservesFilteredColimits_writerTypeMonad`,
  `CategoryTheory.Monad.not_hasFiniteSupport_setTypeMonad`,
  `CategoryTheory.Monad.not_preservesFilteredColimits_setTypeMonad`:
  nontrivial positive and negative witnesses (`𝟭`, `writerTypeMonad`, and `setTypeMonad`).

## References

* David I. Spivak, *Kleisli Database Instances*, arXiv:1209.1011 (2012) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

namespace CategoryTheory

universe u w w'

section FilteredColimitSurjectivity

open Limits

/-- In a filtered colimit cocone in `Type u`, if every transition map of the diagram is
surjective, then every cocone leg `c.ι.app i` is surjective. -/
theorem Limits.Types.FilteredColimit.isColimit_ι_surjective_of_map_surjective
    {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D} (hc : IsColimit c)
    (hsurj : ∀ {i j : J} (u : i ⟶ j), Function.Surjective (D.map u)) (i : J) :
    Function.Surjective (c.ι.app i) := by
  intro x
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
  let k : J := IsFiltered.max i j
  let u : i ⟶ k := IsFiltered.leftToMax i j
  let v : j ⟶ k := IsFiltered.rightToMax i j
  obtain ⟨z, hz⟩ := hsurj u (D.map v y)
  refine ⟨z, ?_⟩
  calc
    c.ι.app i z = c.ι.app k (D.map u z) := (ConcreteCategory.congr_hom (c.w u) z).symm
    _ = c.ι.app k (D.map v y) := by rw [hz]
    _ = c.ι.app j y := ConcreteCategory.congr_hom (c.w v) y

end FilteredColimitSurjectivity

namespace Functor

open Limits

section FiniteSupport

/-- An endofunctor `F : Type u ⥤ Type u` has finite support if every element `θ : F.obj X` lies in
the image of `F.map (↾Subtype.val)` for some finite subset `s : Finset X`. -/
def HasFiniteSupport (F : Type u ⥤ Type u) : Prop :=
  ∀ (X : Type u) (θ : F.obj X),
    ∃ s : Finset X, θ ∈ Set.range (F.map (↾(Subtype.val : ↥(s : Set X) → X)))

/-- Definitional unfolding lemma for `Functor.HasFiniteSupport`. -/
theorem hasFiniteSupport_def (F : Type u ⥤ Type u) :
    F.HasFiniteSupport ↔
      ∀ (X : Type u) (θ : F.obj X),
        ∃ s : Finset X, θ ∈ Set.range (F.map (↾(Subtype.val : ↥(s : Set X) → X))) :=
  Iff.rfl

/-- An endofunctor `F : Type u ⥤ Type u` has finite support if and only if every element of
`F.obj X` factors through a morphism from `ULift.{u} (Fin n)` for some `n : ℕ`. -/
theorem hasFiniteSupport_iff_exists_fin_mem_range (F : Type u ⥤ Type u) :
    F.HasFiniteSupport ↔
      ∀ (X : Type u) (θ : F.obj X),
        ∃ (n : ℕ) (f : ULift.{u} (Fin n) ⟶ X), θ ∈ Set.range (F.map f) := by
  constructor
  · intro hF X θ
    obtain ⟨s, θ₀, hθ⟩ := hF X θ
    let e : ULift.{u} (Fin s.card) ≃ ↥(s : Set X) :=
      Equiv.ulift.trans s.equivFin.symm
    let f : ULift.{u} (Fin s.card) ⟶ X := ↾fun k ↦ (e k).val
    let g : ↥(s : Set X) ⟶ ULift.{u} (Fin s.card) := ↾fun x ↦ e.symm x
    have hcomp : g ≫ f = ↾(Subtype.val : ↥(s : Set X) → X) := by
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    refine ⟨s.card, f, F.map g θ₀, ?_⟩
    calc
      F.map f (F.map g θ₀)
          = F.map (g ≫ f) θ₀ := (ConcreteCategory.congr_hom (F.map_comp g f) θ₀).symm
      _ = F.map (↾(Subtype.val : ↥(s : Set X) → X)) θ₀ := by rw [hcomp]
      _ = θ := hθ
  · intro h X θ
    classical
    obtain ⟨n, f, θ₀, hθ⟩ := h X θ
    let s : Finset X := Finset.univ.image fun k : Fin n ↦ f (ULift.up k)
    let g : ULift.{u} (Fin n) ⟶ ↥(s : Set X) :=
      ↾fun k ↦ ⟨f k, Finset.mem_image.mpr ⟨k.down, Finset.mem_univ _, rfl⟩⟩
    let ι : ↥(s : Set X) ⟶ X := ↾(Subtype.val : ↥(s : Set X) → X)
    have hcomp : g ≫ ι = f := by
      ext k
      rfl
    refine ⟨s, F.map g θ₀, ?_⟩
    calc
      F.map ι (F.map g θ₀)
          = F.map (g ≫ ι) θ₀ := (ConcreteCategory.congr_hom (F.map_comp g ι) θ₀).symm
      _ = F.map f θ₀ := by rw [hcomp]
      _ = θ := hθ

private lemma exists_lift_finset_of_isColimit {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D} (hc : IsColimit c) (s : Finset c.pt) :
    ∃ (j : J) (g : ↥(s : Set c.pt) ⟶ D.obj j),
      g ≫ c.ι.app j = ↾(Subtype.val : ↥(s : Set c.pt) → c.pt) := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    exact ⟨j, ↾fun x ↦ False.elim (Finset.notMem_empty x.val x.property), by
      ext x; exact False.elim (Finset.notMem_empty x.val x.property)⟩
  | insert a t ha ih =>
    obtain ⟨j₁, g₁, hg₁⟩ := ih
    obtain ⟨j₂, y, hy⟩ := Types.jointly_surjective_of_isColimit hc a
    let k : J := IsFiltered.max j₁ j₂
    let u₁ : j₁ ⟶ k := IsFiltered.leftToMax j₁ j₂
    let u₂ : j₂ ⟶ k := IsFiltered.rightToMax j₁ j₂
    refine ⟨k, ↾fun x ↦ if hx : x.val = a then D.map u₂ y
        else D.map u₁ (g₁ ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩), ?_⟩
    ext x
    change c.ι.app k (if hx : x.val = a then D.map u₂ y
      else D.map u₁ (g₁ ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩)) = x.val
    by_cases hx : x.val = a
    · rw [dite_eq_left hx]
      calc
        c.ι.app k (D.map u₂ y) = c.ι.app j₂ y := ConcreteCategory.congr_hom (c.w u₂) y
        _ = x.val := hy.trans hx.symm
    · rw [dite_eq_right hx]
      calc
        c.ι.app k (D.map u₁ (g₁ ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩))
            = c.ι.app j₁ (g₁ ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩) :=
              ConcreteCategory.congr_hom (c.w u₁) _
        _ = x.val := ConcreteCategory.congr_hom hg₁ ⟨x.val,
          (Finset.mem_insert.mp x.property).resolve_left hx⟩

private lemma exists_eq_of_finset_pairs {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D} (hc : IsColimit c) {k : J}
    (P : Finset (D.obj k × D.obj k))
    (hP : ∀ p ∈ P, c.ι.app k p.1 = c.ι.app k p.2) :
    ∃ (m : J) (w : k ⟶ m), ∀ p ∈ P, D.map w p.1 = D.map w p.2 := by
  classical
  induction P using Finset.induction with
  | empty => exact ⟨k, 𝟙 k, by simp⟩
  | insert p Q _ ih =>
    obtain ⟨m₁, w₁, hw₁⟩ := ih (fun q hq ↦ hP q (Finset.mem_insert_of_mem hq))
    obtain ⟨m₂, w₂, hw₂⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc p.1 p.2).mp
      (hP p (Finset.mem_insert_self p Q))
    obtain ⟨m, v₁, v₂, hcomm⟩ := IsFiltered.span w₁ w₂
    refine ⟨m, w₁ ≫ v₁, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqQ
    · rw [hcomm]
      calc
        D.map (w₂ ≫ v₂) q.1 = D.map v₂ (D.map w₂ q.1) :=
          ConcreteCategory.congr_hom (D.map_comp w₂ v₂) q.1
        _ = D.map v₂ (D.map w₂ q.2) := by rw [hw₂]
        _ = D.map (w₂ ≫ v₂) q.2 :=
          (ConcreteCategory.congr_hom (D.map_comp w₂ v₂) q.2).symm
    · calc
        D.map (w₁ ≫ v₁) q.1 = D.map v₁ (D.map w₁ q.1) :=
          ConcreteCategory.congr_hom (D.map_comp w₁ v₁) q.1
        _ = D.map v₁ (D.map w₁ q.2) := by rw [hw₁ q hqQ]
        _ = D.map (w₁ ≫ v₁) q.2 :=
          (ConcreteCategory.congr_hom (D.map_comp w₁ v₁) q.2).symm

/-- Every endofunctor `F : Type u ⥤ Type u` with finite support preserves filtered colimits of
arbitrary size `{w', w}`. -/
theorem preservesFilteredColimitsOfSize_of_hasFiniteSupport
    (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) :
    PreservesFilteredColimitsOfSize.{w', w} F where
  preserves_filtered_colimits J _ _ :=
    ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨by
      classical
      refine Types.FilteredColimit.isColimitOf' (D ⋙ F) (F.mapCocone c)
        (fun θ ↦ ?_) (fun i x y hxy ↦ ?_)
      · obtain ⟨s, θ₀, hθ⟩ := hF c.pt θ
        obtain ⟨j, g, hg⟩ := exists_lift_finset_of_isColimit hc s
        refine ⟨j, F.map g θ₀, ?_⟩
        change θ = F.map (c.ι.app j) (F.map g θ₀)
        calc
          θ = F.map (↾(Subtype.val : ↥(s : Set c.pt) → c.pt)) θ₀ := hθ.symm
          _ = F.map (g ≫ c.ι.app j) θ₀ := by rw [← hg]
          _ = F.map (c.ι.app j) (F.map g θ₀) := ConcreteCategory.congr_hom (F.map_comp _ _) θ₀
      · change F.map (c.ι.app i) x = F.map (c.ι.app i) y at hxy
        obtain ⟨s₁, x₁, hx₁⟩ := hF (D.obj i) x
        obtain ⟨s₂, y₂, hy₂⟩ := hF (D.obj i) y
        let s : Finset (D.obj i) := s₁ ∪ s₂
        let ιs : ↥(s : Set (D.obj i)) ⟶ D.obj i :=
          ↾(Subtype.val : ↥(s : Set (D.obj i)) → D.obj i)
        let inc₁ : ↥(s₁ : Set (D.obj i)) ⟶ ↥(s : Set (D.obj i)) :=
          ↾fun a ↦ ⟨a.val, Finset.mem_union_left s₂ a.property⟩
        let inc₂ : ↥(s₂ : Set (D.obj i)) ⟶ ↥(s : Set (D.obj i)) :=
          ↾fun a ↦ ⟨a.val, Finset.mem_union_right s₁ a.property⟩
        let x₀ : F.obj ↥(s : Set (D.obj i)) := F.map inc₁ x₁
        let y₀ : F.obj ↥(s : Set (D.obj i)) := F.map inc₂ y₂
        have hx₀ : F.map ιs x₀ = x := by
          calc
            F.map ιs (F.map inc₁ x₁)
                = F.map (inc₁ ≫ ιs) x₁ :=
                  (ConcreteCategory.congr_hom (F.map_comp inc₁ ιs) x₁).symm
            _ = F.map (↾(Subtype.val : ↥(s₁ : Set (D.obj i)) → D.obj i)) x₁ := rfl
            _ = x := hx₁
        have hy₀ : F.map ιs y₀ = y := by
          calc
            F.map ιs (F.map inc₂ y₂)
                = F.map (inc₂ ≫ ιs) y₂ :=
                  (ConcreteCategory.congr_hom (F.map_comp inc₂ ιs) y₂).symm
            _ = F.map (↾(Subtype.val : ↥(s₂ : Set (D.obj i)) → D.obj i)) y₂ := rfl
            _ = y := hy₂
        by_cases hs : s.Nonempty
        · let P : Finset (D.obj i × D.obj i) :=
            (s ×ˢ s).filter fun p ↦ c.ι.app i p.1 = c.ι.app i p.2
          obtain ⟨m, w, hw⟩ := exists_eq_of_finset_pairs hc P
            (fun p hp ↦ (Finset.mem_filter.mp hp).2)
          let t : Finset (D.obj m) := s.image (D.map w)
          let ιt : ↥(t : Set (D.obj m)) ⟶ D.obj m :=
            ↾(Subtype.val : ↥(t : Set (D.obj m)) → D.obj m)
          have ht : t.Nonempty := hs.image (D.map w)
          have hinj : Function.Injective
              (fun a : ↥(t : Set (D.obj m)) ↦ c.ι.app m a.val) := by
            rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
            obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp ha₁
            obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp ha₂
            apply Subtype.ext
            apply hw (b₁, b₂)
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩, ?_⟩
            calc
              c.ι.app i b₁ = c.ι.app m (D.map w b₁) :=
                (ConcreteCategory.congr_hom (c.w w) b₁).symm
              _ = c.ι.app m (D.map w b₂) := heq
              _ = c.ι.app i b₂ := ConcreteCategory.congr_hom (c.w w) b₂
          have : Nonempty ↥(t : Set (D.obj m)) := ⟨⟨ht.choose, ht.choose_spec⟩⟩
          let r : c.pt ⟶ ↥(t : Set (D.obj m)) :=
            ↾Function.invFun (fun a : ↥(t : Set (D.obj m)) ↦ c.ι.app m a.val)
          have hr : ∀ a : ↥(t : Set (D.obj m)), r (c.ι.app m a.val) = a :=
            Function.leftInverse_invFun hinj
          let q : ↥(s : Set (D.obj i)) ⟶ ↥(t : Set (D.obj m)) :=
            ↾fun a ↦ ⟨D.map w a.val, Finset.mem_image_of_mem _ a.property⟩
          have hret : ιs ≫ c.ι.app i ≫ r ≫ ιt = ιs ≫ D.map w := by
            ext a
            change (r (c.ι.app i a.val)).val = D.map w a.val
            have h1 : c.ι.app i a.val = c.ι.app m (q a).val :=
              (ConcreteCategory.congr_hom (c.w w) a.val).symm
            rw [h1, hr (q a)]
            rfl
          refine ⟨m, w, ?_⟩
          change F.map (D.map w) x = F.map (D.map w) y
          rw [← hx₀, ← hy₀]
          calc
            F.map (D.map w) (F.map ιs x₀)
                = F.map (ιs ≫ D.map w) x₀ :=
                  (ConcreteCategory.congr_hom (F.map_comp _ _) x₀).symm
            _ = F.map (ιs ≫ c.ι.app i ≫ r ≫ ιt) x₀ := by rw [← hret]
            _ = F.map (r ≫ ιt) (F.map (c.ι.app i) (F.map ιs x₀)) := by simp
            _ = F.map (r ≫ ιt) (F.map (c.ι.app i) (F.map ιs y₀)) := by rw [hx₀, hy₀, hxy]
            _ = F.map (ιs ≫ c.ι.app i ≫ r ≫ ιt) y₀ := by simp
            _ = F.map (ιs ≫ D.map w) y₀ := by rw [hret]
            _ = F.map (D.map w) (F.map ιs y₀) :=
                  ConcreteCategory.congr_hom (F.map_comp _ _) y₀
        · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          by_cases hne : ∃ j : J, Nonempty (D.obj j)
          · obtain ⟨j, ⟨d⟩⟩ := hne
            let m : J := IsFiltered.max i j
            let w : i ⟶ m := IsFiltered.leftToMax i j
            let v : j ⟶ m := IsFiltered.rightToMax i j
            let r : c.pt ⟶ D.obj m := ↾fun _ ↦ D.map v d
            have hret : ιs ≫ c.ι.app i ≫ r = ιs ≫ D.map w := by
              ext a
              exact False.elim (Finset.notMem_empty a.val (hs_empty ▸ a.property))
            refine ⟨m, w, ?_⟩
            change F.map (D.map w) x = F.map (D.map w) y
            rw [← hx₀, ← hy₀]
            calc
              F.map (D.map w) (F.map ιs x₀)
                  = F.map (ιs ≫ D.map w) x₀ :=
                    (ConcreteCategory.congr_hom (F.map_comp _ _) x₀).symm
              _ = F.map (ιs ≫ c.ι.app i ≫ r) x₀ := by rw [← hret]
              _ = F.map r (F.map (c.ι.app i) (F.map ιs x₀)) := by simp
              _ = F.map r (F.map (c.ι.app i) (F.map ιs y₀)) := by rw [hx₀, hy₀, hxy]
              _ = F.map (ιs ≫ c.ι.app i ≫ r) y₀ := by simp
              _ = F.map (ιs ≫ D.map w) y₀ := by rw [hret]
              _ = F.map (D.map w) (F.map ιs y₀) :=
                    ConcreteCategory.congr_hom (F.map_comp _ _) y₀
          · have hempty_c : IsEmpty c.pt := ⟨fun a ↦ by
              obtain ⟨j, z, _⟩ := Types.jointly_surjective_of_isColimit hc a
              exact hne ⟨j, ⟨z⟩⟩⟩
            have hempty_i : IsEmpty (D.obj i) := ⟨fun z ↦ hne ⟨i, ⟨z⟩⟩⟩
            let r : c.pt ⟶ D.obj i := ↾fun a ↦ (hempty_c.false a).elim
            have hret : c.ι.app i ≫ r = 𝟙 (D.obj i) := by
              ext z
              exact (hempty_i.false z).elim
            refine ⟨i, 𝟙 i, ?_⟩
            change F.map (D.map (𝟙 i)) x = F.map (D.map (𝟙 i)) y
            rw [D.map_id, F.map_id]
            calc
              x = F.map (𝟙 (D.obj i)) x := by simp
              _ = F.map (c.ι.app i ≫ r) x := by rw [← hret]
              _ = F.map r (F.map (c.ι.app i) x) := ConcreteCategory.congr_hom (F.map_comp _ _) x
              _ = F.map r (F.map (c.ι.app i) y) := by rw [hxy]
              _ = F.map (c.ι.app i ≫ r) y :=
                (ConcreteCategory.congr_hom (F.map_comp _ _) y).symm
              _ = F.map (𝟙 (D.obj i)) y := by rw [hret]
              _ = y := by simp⟩⟩⟩

private def finsetDiagram (X : Type u) : Finset X ⥤ Type u where
  obj s := ↥(s : Set X)
  map h := ↾fun a ↦ ⟨a.val, leOfHom h a.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def finsetCocone (X : Type u) : Cocone (finsetDiagram X) where
  pt := X
  ι :=
    { app s := ↾(Subtype.val : ↥(s : Set X) → X)
      naturality _ _ _ := rfl }

private noncomputable def isColimitFinsetCocone (X : Type u) : IsColimit (finsetCocone X) := by
  refine Types.FilteredColimit.isColimitOf' (finsetDiagram X) (finsetCocone X)
    (fun (x : X) ↦ ⟨({x} : Finset X), ⟨x, Finset.mem_singleton_self x⟩, rfl⟩)
    (fun s a b hab ↦ ⟨s, 𝟙 s, ?_⟩)
  exact Subtype.ext hab

/-- Every endofunctor `F : Type u ⥤ Type u` preserving small filtered colimits has finite
support. -/
theorem hasFiniteSupport_of_preservesFilteredColimits
    (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    F.HasFiniteSupport := by
  intro X θ
  have hc : IsColimit (F.mapCocone (finsetCocone X)) :=
    isColimitOfPreserves F (isColimitFinsetCocone X)
  obtain ⟨s, θ₀, hθ⟩ := Types.jointly_surjective_of_isColimit hc
    (θ : (F.mapCocone (finsetCocone X)).pt)
  exact ⟨s, θ₀, hθ⟩

/-- **Characterization of Finitary Endofunctors on `Type u`** (Adámek–Milius–Moss,
Proposition C.5.2): an endofunctor `F : Type u ⥤ Type u` preserves small filtered colimits if and
only if it has finite support. -/
theorem preservesFilteredColimits_iff_hasFiniteSupport (F : Type u ⥤ Type u) :
    PreservesFilteredColimits F ↔ F.HasFiniteSupport :=
  ⟨fun _ ↦ hasFiniteSupport_of_preservesFilteredColimits F,
   preservesFilteredColimitsOfSize_of_hasFiniteSupport F⟩

/-- Any endofunctor `F : Type u ⥤ Type u` preserving small filtered colimits automatically
preserves filtered colimits of every universe size `{w', w}`. -/
theorem preservesFilteredColimitsOfSize_of_preservesFilteredColimits
    (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    PreservesFilteredColimitsOfSize.{w', w} F :=
  preservesFilteredColimitsOfSize_of_hasFiniteSupport F
    (hasFiniteSupport_of_preservesFilteredColimits F)

/-- Finite support is inherited along any componentwise-surjective natural transformation. -/
theorem hasFiniteSupport_of_surjective_app {F G : Type u ⥤ Type u}
    (π : F ⟶ G) (hπ : ∀ X, Function.Surjective (π.app X))
    (hF : F.HasFiniteSupport) :
    G.HasFiniteSupport := by
  intro X θ
  obtain ⟨ξ, rfl⟩ := hπ X θ
  obtain ⟨s, ξ₀, hξ⟩ := hF X ξ
  let ι : ↥(s : Set X) ⟶ X := ↾(Subtype.val : ↥(s : Set X) → X)
  refine ⟨s, π.app ↥(s : Set X) ξ₀, ?_⟩
  calc
    G.map ι (π.app ↥(s : Set X) ξ₀)
        = π.app X (F.map ι ξ₀) := (ConcreteCategory.congr_hom (π.naturality ι) ξ₀).symm
    _ = π.app X ξ := by rw [hξ]

/-- Preservation of filtered colimits of arbitrary size `{w', w}` is inherited along any
componentwise-surjective natural transformation between endofunctors on `Type u`. -/
theorem preservesFilteredColimitsOfSize_of_surjective_app {F G : Type u ⥤ Type u}
    (π : F ⟶ G) (hπ : ∀ X, Function.Surjective (π.app X))
    [PreservesFilteredColimits F] :
    PreservesFilteredColimitsOfSize.{w', w} G :=
  preservesFilteredColimitsOfSize_of_hasFiniteSupport G
    (hasFiniteSupport_of_surjective_app π hπ (hasFiniteSupport_of_preservesFilteredColimits F))

/-- The identity endofunctor on `Type u` has finite support. -/
theorem hasFiniteSupport_id : (𝟭 (Type u)).HasFiniteSupport :=
  fun _ x ↦ ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, rfl⟩

end FiniteSupport

end Functor

namespace Monad

open Limits

section QuotientAndAlgebras

/-- A quotient of a finitary monad on `Type u` along a componentwise-surjective monad morphism is
again finitary. -/
theorem preservesFilteredColimits_of_surjective_app {S T : Monad (Type u)}
    (π : S ⟶ T) (hπ : ∀ X, Function.Surjective (π.app X))
    [PreservesFilteredColimits (S : Type u ⥤ Type u)] :
    PreservesFilteredColimits (T : Type u ⥤ Type u) :=
  Functor.preservesFilteredColimitsOfSize_of_surjective_app π.toNatTrans hπ

/-- For a finitary monad `T` on `Type u`, the forgetful functor `T.forget : T.Algebra ⥤ Type u`
creates filtered colimits of arbitrary shape `J`. -/
@[instance_reducible]
noncomputable def createsColimitsOfShapeForgetOfPreservesFilteredColimits
    (T : Monad (Type u)) [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    (J : Type w) [Category.{w'} J] [IsFiltered J] :
    CreatesColimitsOfShape J T.forget := by
  have : PreservesFilteredColimitsOfSize.{w', w} (T : Type u ⥤ Type u) :=
    Functor.preservesFilteredColimitsOfSize_of_preservesFilteredColimits (T : Type u ⥤ Type u)
  infer_instance

/-- For a finitary monad `T` on `Type u` and any small filtered category `J`, the Eilenberg–Moore
category `T.Algebra` has all colimits of shape `J`. -/
theorem hasColimitsOfShape_algebra_of_preservesFilteredColimits
    (T : Monad (Type u)) [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    HasColimitsOfShape J T.Algebra := by
  have : CreatesColimitsOfShape J T.forget :=
    createsColimitsOfShapeForgetOfPreservesFilteredColimits T J
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape T.forget

/-- For a finitary monad `T` on `Type u` and any filtered category `J` for which `Type u` has
colimits of shape `J`, the forgetful functor `T.forget` preserves colimits of shape `J`. -/
theorem preservesColimitsOfShape_forget_of_preservesFilteredColimits
    (T : Monad (Type u)) [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    (J : Type w) [Category.{w'} J] [IsFiltered J] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J T.forget := by
  have : CreatesColimitsOfShape J T.forget :=
    createsColimitsOfShapeForgetOfPreservesFilteredColimits T J
  infer_instance

private noncomputable def isColimitMapCoconeForget
    {T : Monad (Type u)} [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ T.Algebra} {c : Cocone D} (hc : IsColimit c)
    [HasColimit (D ⋙ T.forget)] :
    IsColimit (T.forget.mapCocone c) := by
  have : CreatesColimitsOfShape J T.forget :=
    createsColimitsOfShapeForgetOfPreservesFilteredColimits T J
  exact isColimitOfPreserves T.forget hc

/-- In a filtered colimit cocone `c` in `T.Algebra` for a finitary monad `T` on `Type u` whose
underlying diagram has a colimit in `Type u`, every element of the colimit carrier `c.pt.A` lifts
along some cocone leg `(c.ι.app j).f`. -/
theorem Algebra.isColimit_exists_rep
    {T : Monad (Type u)} [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ T.Algebra} {c : Cocone D} (hc : IsColimit c)
    [HasColimit (D ⋙ T.forget)] (a : c.pt.A) :
    ∃ (j : J) (x : (D.obj j).A), (c.ι.app j).f x = a :=
  Types.jointly_surjective_of_isColimit (isColimitMapCoconeForget hc) a

/-- In a filtered colimit cocone `c` in `T.Algebra` for a finitary monad `T` on `Type u` whose
underlying diagram has a colimit in `Type u`, two elements of `(D.obj i).A` and `(D.obj j).A` have
equal images in `c.pt.A` if and only if they become equal at some stage `k` to the right. -/
theorem Algebra.isColimit_eq_iff
    {T : Monad (Type u)} [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ T.Algebra} {c : Cocone D} (hc : IsColimit c)
    [HasColimit (D ⋙ T.forget)]
    {i j : J} (x : (D.obj i).A) (y : (D.obj j).A) :
    (c.ι.app i).f x = (c.ι.app j).f y ↔
      ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), (D.map u).f x = (D.map v).f y :=
  Types.FilteredColimit.isColimit_eq_iff (D ⋙ T.forget) (isColimitMapCoconeForget hc)

/-- In a filtered colimit cocone `c` in `T.Algebra` for a finitary monad `T` on `Type u` whose
underlying diagram has a colimit in `Type u`, if every transition homomorphism `(D.map u).f` is
surjective, then every cocone leg `(c.ι.app i).f` is surjective. -/
theorem Algebra.isColimit_ι_surjective_of_map_surjective
    {T : Monad (Type u)} [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ T.Algebra} {c : Cocone D} (hc : IsColimit c)
    [HasColimit (D ⋙ T.forget)]
    (hsurj : ∀ {i j : J} (u : i ⟶ j), Function.Surjective (D.map u).f) (i : J) :
    Function.Surjective (c.ι.app i).f :=
  Types.FilteredColimit.isColimit_ι_surjective_of_map_surjective
    (isColimitMapCoconeForget hc) hsurj i

end QuotientAndAlgebras

section Witnesses

/-- Positive witness: for every monoid `W : Type u`, the writer monad `X ↦ W × X` has finite
support (hence is finitary). -/
theorem hasFiniteSupport_writerTypeMonad (W : Type u) [Monoid W] :
    (writerTypeMonad W : Type u ⥤ Type u).HasFiniteSupport :=
  fun _ ⟨w, x⟩ ↦ ⟨{x}, (w, ⟨x, Finset.mem_singleton_self x⟩), rfl⟩

/-- Positive witness: for every monoid `W : Type u`, the writer monad `X ↦ W × X` preserves
filtered colimits. -/
theorem preservesFilteredColimits_writerTypeMonad (W : Type u) [Monoid W] :
    PreservesFilteredColimits (writerTypeMonad W : Type u ⥤ Type u) :=
  (Functor.preservesFilteredColimits_iff_hasFiniteSupport _).mpr
    (hasFiniteSupport_writerTypeMonad W)

/-- Negative witness: the covariant powerset monad `setTypeMonad` on `Type u` does not have finite
support, as witnessed by `Set.univ : Set (ULift.{u} ℕ)`. -/
theorem not_hasFiniteSupport_setTypeMonad :
    ¬ (setTypeMonad.{u} : Type u ⥤ Type u).HasFiniteSupport := by
  intro hF
  obtain ⟨s, A, hA⟩ := hF (ULift.{u} ℕ) Set.univ
  have hmem : ∀ n : ℕ, ULift.up n ∈ s := by
    intro n
    let ι : ↥(s : Set (ULift.{u} ℕ)) ⟶ ULift.{u} ℕ :=
      ↾(Subtype.val : ↥(s : Set (ULift.{u} ℕ)) → ULift.{u} ℕ)
    have hA' : ι '' A = Set.univ := (setTypeMonad_map_apply ι A).symm.trans hA
    have hn : ULift.up n ∈ ι '' A := by
      rw [hA']
      trivial
    obtain ⟨a, _, ha⟩ := hn
    exact ha ▸ a.property
  let t : Finset ℕ := s.image ULift.down
  have hsub : Finset.range (t.card + 1) ⊆ t := fun n _ ↦
    Finset.mem_image.mpr ⟨ULift.up n, hmem n, rfl⟩
  have hcard : t.card + 1 ≤ t.card := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  exact Nat.not_succ_le_self t.card hcard

/-- Negative witness: the covariant powerset monad `setTypeMonad` on `Type u` does not preserve
filtered colimits. -/
theorem not_preservesFilteredColimits_setTypeMonad :
    ¬ PreservesFilteredColimits (setTypeMonad.{u} : Type u ⥤ Type u) :=
  fun h ↦ not_hasFiniteSupport_setTypeMonad
    ((Functor.preservesFilteredColimits_iff_hasFiniteSupport _).mp h)

end Witnesses

end Monad

end CategoryTheory
