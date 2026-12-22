module

public import PaperLib.CategoryTheory.Monoidal.LinearThreeGroup
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Additive Matrix Envelope Lifting of Linear Monoidal Autoequivalences

This module lifts additive equivalences, strong monoidal functors, `k`-linear monoidal
autoequivalences, linear pseudonatural isomorphisms, and invertible modifications from a
`k`-linear monoidal category `C` to its additive matrix envelope `Mat_ C`.

## Main declarations

* `CategoryTheory.MonoidalCategory.comp_isoOfEquiv_hom_apply`,
  `CategoryTheory.MonoidalCategory.isoOfEquiv_inv_comp_apply`,
  `CategoryTheory.MonoidalCategory.associator_inv_comp_apply`,
  `CategoryTheory.MonoidalCategory.isoOfEquiv_inv_whiskerRight_comp_apply`: entry formulas for
  composing with monomial isomorphisms and inverse associators in `Mat_ C`.
* `CategoryTheory.MonoidalCategory.additive_inverse_of_additive`: the inverse functor of an
  equivalence with additive forward functor is additive.
* `CategoryTheory.MonoidalCategory.mapMatEquivalence`: lifting an additive equivalence `C ≌ D` to
  `Mat_ C ≌ Mat_ D`.
* `CategoryTheory.MonoidalCategory.mapMatMonoidal`: strong monoidal structure on `F.mapMat_` for
  any additive strong monoidal functor `F : C ⥤ D`.
* `CategoryTheory.MonoidalCategory.LinearMonoidalAutoequiv.mapMat`: lifting a `k`-linear monoidal
  autoequivalence of `C` to `Mat_ C`.
* `CategoryTheory.MonoidalCategory.LinearPseudonaturalIso.mapMat`,
  `LinearPseudonaturalIso.mapMatComp`, `LinearPseudonaturalIso.mapMatUnit`: lifting linear
  pseudonatural isomorphisms to `Mat_ C`.
* `CategoryTheory.MonoidalCategory.InvertibleModification.mapMat`: lifting invertible
  modifications to `Mat_ C`.

## References

* Noah Lanier, *Anomalous Actions of Groups on Tensor Categories*, arXiv:2505.01826 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe w u u' v

namespace CategoryTheory.MonoidalCategory

/-! ### 1. Monomial Matrix Helpers and `Mat_` Functoriality -/

section MatHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Off-diagonal entries of a monomial isomorphism `Mat_.isoOfEquiv e φ` vanish. -/
theorem isoOfEquiv_hom_apply_of_ne {M N : Mat_ C} (e : M.ι ≃ N.ι)
    (φ : ∀ i, M.X i ≅ N.X (e i)) (i : M.ι) (j : N.ι) (h : e i ≠ j) :
    (Mat_.isoOfEquiv e φ).hom i j = 0 := by
  have h1 := Mat_.isoOfEquiv_hom_apply e φ i j
  simpa [h] using h1

/-- Off-diagonal entries of the inverse of a monomial isomorphism `Mat_.isoOfEquiv e φ` vanish. -/
theorem isoOfEquiv_inv_apply_of_ne {M N : Mat_ C} (e : M.ι ≃ N.ι)
    (φ : ∀ i, M.X i ≅ N.X (e i)) (j : N.ι) (i : M.ι) (h : e i ≠ j) :
    (Mat_.isoOfEquiv e φ).inv j i = 0 := by
  have h1 := Mat_.isoOfEquiv_inv_apply e φ j i
  simpa [h] using h1

/-- Postcomposing `f : P ⟶ M` with a monomial isomorphism `Mat_.isoOfEquiv e φ : M ≅ N` at column
`e i` multiplies `f k i` on the right by `(φ i).hom`. -/
theorem comp_isoOfEquiv_hom_apply {P M N : Mat_ C} (f : P ⟶ M) (e : M.ι ≃ N.ι)
    (φ : ∀ i, M.X i ≅ N.X (e i)) (k : P.ι) (i : M.ι) :
    (f ≫ (Mat_.isoOfEquiv e φ).hom) k (e i) = f k i ≫ (φ i).hom := by
  refine (Mat_.comp_apply f (Mat_.isoOfEquiv e φ).hom k (e i)).trans ?_
  refine (Fintype.sum_eq_single i fun j hj ↦ ?_).trans ?_
  · have hne : e j ≠ e i := fun h ↦ hj (e.injective h)
    simp [isoOfEquiv_hom_apply_of_ne e φ j (e i) hne]
  · simp [Mat_.isoOfEquiv_hom_apply_self]

/-- Precomposing with the inverse of a monomial isomorphism at row `e i` multiplies by
`(φ i).inv`. -/
theorem isoOfEquiv_inv_comp_apply {M N P : Mat_ C} (e : M.ι ≃ N.ι)
    (φ : ∀ i, M.X i ≅ N.X (e i)) (g : M ⟶ P) (i : M.ι) (k : P.ι) :
    ((Mat_.isoOfEquiv e φ).inv ≫ g) (e i) k = (φ i).inv ≫ g i k := by
  refine (Mat_.comp_apply (Mat_.isoOfEquiv e φ).inv g (e i) k).trans ?_
  refine (Fintype.sum_eq_single i fun j hj ↦ ?_).trans ?_
  · have hne : e j ≠ e i := fun h ↦ hj (e.injective h)
    simp [isoOfEquiv_inv_apply_of_ne e φ (e i) j hne]
  · simp [Mat_.isoOfEquiv_inv_apply_self]

section Monoidal

variable [MonoidalCategory C]

/-- Precomposing with `(α_ M N P).inv` moves row `(i, (j, k))` to `((i, j), k)`. -/
theorem associator_inv_comp_apply (M N P : Mat_ C) {Q : Mat_ C} (g : (M ⊗ N) ⊗ P ⟶ Q)
    (p : (M ⊗ N ⊗ P).ι) (q : Q.ι) :
    ((α_ M N P).inv ≫ g) p q =
      (α_ (M.X p.1) (N.X p.2.1) (P.X p.2.2)).inv ≫ g ((p.1, p.2.1), p.2.2) q := by
  have heq := Mat_.associator_eq M N P
  rw [show (α_ M N P).inv = (Mat_.isoOfEquiv (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
      (Equiv.prodAssoc M.ι N.ι P.ι) fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2)).inv from
    congrArg Iso.inv heq]
  exact isoOfEquiv_inv_comp_apply (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
    (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2))
    g ((p.1, p.2.1), p.2.2) q

variable [MonoidalPreadditive C]

/-- Precomposing with `((Mat_.isoOfEquiv e φ).inv ▷ N)` moves row `(e i, j)` to `(i, j)`. -/
theorem isoOfEquiv_inv_whiskerRight_comp_apply {M₁ M₂ : Mat_ C} (e : M₁.ι ≃ M₂.ι)
    (φ : ∀ i, M₁.X i ≅ M₂.X (e i)) (N : Mat_ C) {Q : Mat_ C} (g : M₁ ⊗ N ⟶ Q)
    (i : M₁.ι) (j : N.ι) (q : Q.ι) :
    (((Mat_.isoOfEquiv e φ).inv ▷ N) ≫ g) (e i, j) q =
      ((φ i).inv ▷ N.X j) ≫ g (i, j) q := by
  refine (Mat_.comp_apply ((Mat_.isoOfEquiv e φ).inv ▷ N) g (e i, j) q).trans ?_
  refine (Fintype.sum_eq_single (i, j) fun ⟨i', j'⟩ hne ↦ ?_).trans ?_
  · by_cases hi : e i' = e i
    · have hii' : i' = i := e.injective hi
      subst hii'
      have hj : j ≠ j' := fun h ↦ hne (by subst h; rfl)
      simp [Mat_.whiskerRight_apply, Mat_.id_apply_of_ne _ _ _ hj]
    · simp [Mat_.whiskerRight_apply, isoOfEquiv_inv_apply_of_ne e φ (e i) i' hi]
  · simp [Mat_.whiskerRight_apply, Mat_.isoOfEquiv_inv_apply_self, Mat_.id_apply_self, tensorHom_id]

end Monoidal

end MatHelpers

section MatFunctoriality

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]

/-- Diagonal entry of `𝟙 (F.mapMat_.obj M)` typed with `M.ι`. -/
private theorem mapMat_id_apply_self (F : C ⥤ D) [F.Additive] (M : Mat_ C) (i : M.ι) :
    (𝟙 (F.mapMat_.obj M) : F.mapMat_.obj M ⟶ F.mapMat_.obj M) i i = 𝟙 (F.obj (M.X i)) :=
  Mat_.id_apply_self (F.mapMat_.obj M) i

/-- Off-diagonal entry of `𝟙 (F.mapMat_.obj M)` typed with `M.ι`. -/
private theorem mapMat_id_apply_of_ne (F : C ⥤ D) [F.Additive] (M : Mat_ C) (i j : M.ι)
    (h : i ≠ j) :
    (𝟙 (F.mapMat_.obj M) : F.mapMat_.obj M ⟶ F.mapMat_.obj M) i j = 0 :=
  Mat_.id_apply_of_ne (F.mapMat_.obj M) i j h

/-- The inverse of an equivalence whose forward functor is additive is itself additive. -/
theorem additive_inverse_of_additive (e : C ≌ D) [e.functor.Additive] : e.inverse.Additive where
  map_add {X Y} f g := by
    apply e.functor.map_injective
    have h := fun h' : X ⟶ Y ↦ e.counitIso.hom.naturality h'
    have h1 := h (f + g)
    have h2 := h f
    have h3 := h g
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h2 h3
    rw [← cancel_mono (e.counitIso.hom.app Y), h1, Functor.map_add, Preadditive.add_comp, h2, h3,
      Preadditive.comp_add]

/-- Lift an equivalence `e : C ≌ D` with additive forward functor to an equivalence
`Mat_ C ≌ Mat_ D`. -/
def mapMatEquivalence (e : C ≌ D) [e.functor.Additive] : Mat_ C ≌ Mat_ D where
  functor := e.functor.mapMat_
  inverse := @Functor.mapMat_ _ _ _ _ _ _ e.inverse (additive_inverse_of_additive e)
  unitIso :=
    NatIso.ofComponents
      (fun M ↦ Mat_.isoOfEquiv (M := (𝟭 (Mat_ C)).obj M)
        (N := (e.functor.mapMat_ ⋙
          @Functor.mapMat_ _ _ _ _ _ _ e.inverse (additive_inverse_of_additive e)).obj M)
        (Equiv.refl M.ι) fun i ↦ e.unitIso.app (M.X i))
      (fun {M N} f ↦ by
        apply Mat_.hom_ext
        intro (i : M.ι) (j : N.ι)
        let invF := @Functor.mapMat_ _ _ _ _ _ _ e.inverse (additive_inverse_of_additive e)
        have hL := comp_isoOfEquiv_hom_apply (P := (𝟭 (Mat_ C)).obj M) (M := (𝟭 (Mat_ C)).obj N)
          (N := (e.functor.mapMat_ ⋙ invF).obj N) ((𝟭 (Mat_ C)).map f) (Equiv.refl N.ι)
          (fun k ↦ e.unitIso.app (N.X k)) i j
        have hR := Mat_.isoOfEquiv_hom_comp_apply (M := (𝟭 (Mat_ C)).obj M)
          (N := (e.functor.mapMat_ ⋙ invF).obj M) (P := (e.functor.mapMat_ ⋙ invF).obj N)
          (Equiv.refl M.ι) (fun k ↦ e.unitIso.app (M.X k))
          ((e.functor.mapMat_ ⋙ invF).map f) i j
        exact hL.trans ((e.unitIso.hom.naturality (f i j)).trans hR.symm))
  counitIso :=
    NatIso.ofComponents
      (fun M ↦ Mat_.isoOfEquiv
        (M := (@Functor.mapMat_ _ _ _ _ _ _ e.inverse (additive_inverse_of_additive e) ⋙
          e.functor.mapMat_).obj M)
        (N := (𝟭 (Mat_ D)).obj M)
        (Equiv.refl M.ι) fun i ↦ e.counitIso.app (M.X i))
      (fun {M N} f ↦ by
        apply Mat_.hom_ext
        intro (i : M.ι) (j : N.ι)
        let invF := @Functor.mapMat_ _ _ _ _ _ _ e.inverse (additive_inverse_of_additive e)
        have hL := comp_isoOfEquiv_hom_apply (P := (invF ⋙ e.functor.mapMat_).obj M)
          (M := (invF ⋙ e.functor.mapMat_).obj N) (N := (𝟭 (Mat_ D)).obj N)
          ((invF ⋙ e.functor.mapMat_).map f) (Equiv.refl N.ι)
          (fun k ↦ e.counitIso.app (N.X k)) i j
        have hR := Mat_.isoOfEquiv_hom_comp_apply (M := (invF ⋙ e.functor.mapMat_).obj M)
          (N := (𝟭 (Mat_ D)).obj M) (P := (𝟭 (Mat_ D)).obj N)
          (Equiv.refl M.ι) (fun k ↦ e.counitIso.app (M.X k)) ((𝟭 (Mat_ D)).map f) i j
        exact hL.trans ((e.counitIso.hom.naturality (f i j)).trans hR.symm))
  functor_unitIso_comp M := by
    apply Mat_.hom_ext
    intro (i : M.ι) (j : M.ι)
    let invF := @Functor.mapMat_ _ _ _ _ _ _ e.inverse (additive_inverse_of_additive e)
    have hL := comp_isoOfEquiv_hom_apply (P := e.functor.mapMat_.obj M)
      (M := e.functor.mapMat_.obj (invF.obj (e.functor.mapMat_.obj M)))
      (N := e.functor.mapMat_.obj M)
      (e.functor.mapMat_.map (Mat_.isoOfEquiv (M := M) (N := invF.obj (e.functor.mapMat_.obj M))
        (Equiv.refl M.ι) fun k ↦ e.unitIso.app (M.X k)).hom)
      (Equiv.refl M.ι) (fun k ↦ e.counitIso.app (e.functor.obj (M.X k))) i j
    refine hL.trans ?_
    change e.functor.map ((Mat_.isoOfEquiv (M := M) (N := invF.obj (e.functor.mapMat_.obj M))
        (Equiv.refl M.ι) (fun k ↦ e.unitIso.app (M.X k))).hom i j) ≫
      e.counitIso.hom.app (e.functor.obj (M.X j)) = (𝟙 (e.functor.mapMat_.obj M)) i j
    by_cases h : i = j
    · subst h
      have hs : (Mat_.isoOfEquiv (M := M) (N := invF.obj (e.functor.mapMat_.obj M))
          (Equiv.refl M.ι) (fun k ↦ e.unitIso.app (M.X k))).hom i i = e.unitIso.hom.app (M.X i) :=
        Mat_.isoOfEquiv_hom_apply_self (M := M) (N := invF.obj (e.functor.mapMat_.obj M))
          (Equiv.refl M.ι) (fun k ↦ e.unitIso.app (M.X k)) i
      exact (congrArg (fun u ↦ e.functor.map u ≫ _) hs).trans <|
        (e.functor_unitIso_comp (M.X i)).trans (mapMat_id_apply_self e.functor M i).symm
    · have h0 := isoOfEquiv_hom_apply_of_ne (M := M) (N := invF.obj (e.functor.mapMat_.obj M))
        (Equiv.refl M.ι) (fun k ↦ e.unitIso.app (M.X k)) i j h
      have hz : e.functor.map (0 : M.X i ⟶ e.inverse.obj (e.functor.obj (M.X j))) ≫
          e.counitIso.hom.app (e.functor.obj (M.X j)) = 0 := by
        rw [e.functor.map_zero, Limits.zero_comp]
      exact (congrArg (fun u ↦ e.functor.map u ≫ _) h0).trans <|
        hz.trans (mapMat_id_apply_of_ne e.functor M i j h).symm

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalCategory D] [MonoidalPreadditive D]

/-- Diagonal unit isomorphism `𝟙_ (Mat_ D) ≅ F.mapMat_.obj (𝟙_ (Mat_ C))` induced by `εIso F`. -/
def mapMatεIso (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    𝟙_ (Mat_ D) ≅ F.mapMat_.obj (𝟙_ (Mat_ C)) :=
  Mat_.isoOfEquiv (M := 𝟙_ (Mat_ D)) (N := F.mapMat_.obj (𝟙_ (Mat_ C)))
    (Equiv.refl PUnit) fun _ ↦ Functor.Monoidal.εIso F

/-- Diagonal tensorator isomorphism `F.mapMat_.obj M ⊗ F.mapMat_.obj N ≅ F.mapMat_.obj (M ⊗ N)`
induced by `μIso F`. -/
def mapMatμIso (F : C ⥤ D) [F.Additive] [F.Monoidal] (M N : Mat_ C) :
    F.mapMat_.obj M ⊗ F.mapMat_.obj N ≅ F.mapMat_.obj (M ⊗ N) :=
  Mat_.isoOfEquiv (M := F.mapMat_.obj M ⊗ F.mapMat_.obj N) (N := F.mapMat_.obj (M ⊗ N))
    (Equiv.refl (M.ι × N.ι)) fun p ↦ Functor.Monoidal.μIso F (M.X p.1) (N.X p.2)

/-- Strong monoidal structure on `F.mapMat_ : Mat_ C ⥤ Mat_ D` induced by an additive strong
monoidal functor `F : C ⥤ D`. Defined as an explicit `def` rather than a global instance to avoid
orphan instances on Mathlib's `Functor.mapMat_`. -/
@[instance_reducible]
def mapMatMonoidal (F : C ⥤ D) [F.Additive] [F.Monoidal] : F.mapMat_.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mapMatεIso F
      μIso := mapMatμIso F
      μIso_hom_natural_left := fun {M₁ M₂} f N ↦ by
        apply Mat_.hom_ext
        intro (p : M₁.ι × N.ι) (q : M₂.ι × N.ι)
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        have hL := comp_isoOfEquiv_hom_apply
          (P := F.mapMat_.obj M₁ ⊗ F.mapMat_.obj N) (M := F.mapMat_.obj M₂ ⊗ F.mapMat_.obj N)
          (N := F.mapMat_.obj (M₂ ⊗ N)) (F.mapMat_.map f ▷ F.mapMat_.obj N)
          (Equiv.refl (M₂.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso F (M₂.X r.1) (N.X r.2)) (p1, p2) (q1, q2)
        have hR := Mat_.isoOfEquiv_hom_comp_apply
          (M := F.mapMat_.obj M₁ ⊗ F.mapMat_.obj N) (N := F.mapMat_.obj (M₁ ⊗ N))
          (P := F.mapMat_.obj (M₂ ⊗ N)) (Equiv.refl (M₁.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso F (M₁.X r.1) (N.X r.2))
          (F.mapMat_.map (f ▷ N)) (p1, p2) (q1, q2)
        refine hL.trans (Eq.trans ?_ hR.symm)
        change (F.map (f p1 q1) ⊗ₘ (𝟙 (F.mapMat_.obj N)) p2 q2) ≫
            Functor.LaxMonoidal.μ F (M₂.X q1) (N.X q2) =
          Functor.LaxMonoidal.μ F (M₁.X p1) (N.X p2) ≫
            F.map (f p1 q1 ⊗ₘ (𝟙 N) p2 q2)
        by_cases h : p2 = q2
        · subst h
          have h1 := mapMat_id_apply_self F N p2
          have h2 := Mat_.id_apply_self N p2
          exact (congrArg (fun u ↦ (F.map (f p1 q1) ⊗ₘ u) ≫
              Functor.LaxMonoidal.μ F (M₂.X q1) (N.X p2)) h1).trans <|
            ((congrArg (· ≫ Functor.LaxMonoidal.μ F (M₂.X q1) (N.X p2)) (tensorHom_id _ _)).trans
              (Functor.LaxMonoidal.μ_natural_left F (f p1 q1) (N.X p2))).trans <|
            (congrArg (Functor.LaxMonoidal.μ F (M₁.X p1) (N.X p2) ≫ F.map ·)
              (tensorHom_id _ _).symm).trans
            (congrArg (fun u ↦ Functor.LaxMonoidal.μ F (M₁.X p1) (N.X p2) ≫
              F.map (f p1 q1 ⊗ₘ u)) h2.symm)
        · have h1 := mapMat_id_apply_of_ne F N p2 q2 h
          have h2 := Mat_.id_apply_of_ne N p2 q2 h
          have hz : (F.map (f p1 q1) ⊗ₘ (0 : F.obj (N.X p2) ⟶ F.obj (N.X q2))) ≫
              Functor.LaxMonoidal.μ F (M₂.X q1) (N.X q2) =
              Functor.LaxMonoidal.μ F (M₁.X p1) (N.X p2) ≫
                F.map (f p1 q1 ⊗ₘ (0 : N.X p2 ⟶ N.X q2)) := by
            rw [MonoidalPreadditive.tensor_zero, MonoidalPreadditive.tensor_zero, F.map_zero,
              Limits.zero_comp, Limits.comp_zero]
          exact (congrArg (fun u ↦ (F.map (f p1 q1) ⊗ₘ u) ≫
              Functor.LaxMonoidal.μ F (M₂.X q1) (N.X q2)) h1).trans <|
            hz.trans
            (congrArg (fun u ↦ Functor.LaxMonoidal.μ F (M₁.X p1) (N.X p2) ≫
              F.map (f p1 q1 ⊗ₘ u)) h2.symm)
      μIso_hom_natural_right := fun {N₁ N₂} M g ↦ by
        apply Mat_.hom_ext
        intro (p : M.ι × N₁.ι) (q : M.ι × N₂.ι)
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        have hL := comp_isoOfEquiv_hom_apply
          (P := F.mapMat_.obj M ⊗ F.mapMat_.obj N₁) (M := F.mapMat_.obj M ⊗ F.mapMat_.obj N₂)
          (N := F.mapMat_.obj (M ⊗ N₂)) (F.mapMat_.obj M ◁ F.mapMat_.map g)
          (Equiv.refl (M.ι × N₂.ι))
          (fun r ↦ Functor.Monoidal.μIso F (M.X r.1) (N₂.X r.2)) (p1, p2) (q1, q2)
        have hR := Mat_.isoOfEquiv_hom_comp_apply
          (M := F.mapMat_.obj M ⊗ F.mapMat_.obj N₁) (N := F.mapMat_.obj (M ⊗ N₁))
          (P := F.mapMat_.obj (M ⊗ N₂)) (Equiv.refl (M.ι × N₁.ι))
          (fun r ↦ Functor.Monoidal.μIso F (M.X r.1) (N₁.X r.2))
          (F.mapMat_.map (M ◁ g)) (p1, p2) (q1, q2)
        refine hL.trans (Eq.trans ?_ hR.symm)
        change ((𝟙 (F.mapMat_.obj M)) p1 q1 ⊗ₘ F.map (g p2 q2)) ≫
            Functor.LaxMonoidal.μ F (M.X q1) (N₂.X q2) =
          Functor.LaxMonoidal.μ F (M.X p1) (N₁.X p2) ≫
            F.map ((𝟙 M) p1 q1 ⊗ₘ g p2 q2)
        by_cases h : p1 = q1
        · subst h
          have h1 := mapMat_id_apply_self F M p1
          have h2 := Mat_.id_apply_self M p1
          exact (congrArg (fun u ↦ (u ⊗ₘ F.map (g p2 q2)) ≫
              Functor.LaxMonoidal.μ F (M.X p1) (N₂.X q2)) h1).trans <|
            ((congrArg (· ≫ Functor.LaxMonoidal.μ F (M.X p1) (N₂.X q2)) (id_tensorHom _ _)).trans
              (Functor.LaxMonoidal.μ_natural_right F (M.X p1) (g p2 q2))).trans <|
            (congrArg (Functor.LaxMonoidal.μ F (M.X p1) (N₁.X p2) ≫ F.map ·)
              (id_tensorHom _ _).symm).trans
            (congrArg (fun u ↦ Functor.LaxMonoidal.μ F (M.X p1) (N₁.X p2) ≫
              F.map (u ⊗ₘ g p2 q2)) h2.symm)
        · have h1 := mapMat_id_apply_of_ne F M p1 q1 h
          have h2 := Mat_.id_apply_of_ne M p1 q1 h
          have hz : ((0 : F.obj (M.X p1) ⟶ F.obj (M.X q1)) ⊗ₘ F.map (g p2 q2)) ≫
              Functor.LaxMonoidal.μ F (M.X q1) (N₂.X q2) =
              Functor.LaxMonoidal.μ F (M.X p1) (N₁.X p2) ≫
                F.map ((0 : M.X p1 ⟶ M.X q1) ⊗ₘ g p2 q2) := by
            rw [MonoidalPreadditive.zero_tensor, MonoidalPreadditive.zero_tensor, F.map_zero,
              Limits.zero_comp, Limits.comp_zero]
          exact (congrArg (fun u ↦ (u ⊗ₘ F.map (g p2 q2)) ≫
              Functor.LaxMonoidal.μ F (M.X q1) (N₂.X q2)) h1).trans <|
            hz.trans
            (congrArg (fun u ↦ Functor.LaxMonoidal.μ F (M.X p1) (N₁.X p2) ≫
              F.map (u ⊗ₘ g p2 q2)) h2.symm)
      associativity := fun M N P ↦ by
        apply Mat_.hom_ext
        intro (p : (M.ι × N.ι) × P.ι) (q : M.ι × N.ι × P.ι)
        have hL1 := Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
          (M₁ := F.mapMat_.obj M ⊗ F.mapMat_.obj N) (M₂ := F.mapMat_.obj (M ⊗ N))
          (Equiv.refl (M.ι × N.ι)) (fun r ↦ Functor.Monoidal.μIso F (M.X r.1) (N.X r.2))
          (F.mapMat_.obj P) ((mapMatμIso F (M ⊗ N) P).hom ≫ F.mapMat_.map (α_ M N P).hom) p q
        have hL2 := Mat_.isoOfEquiv_hom_comp_apply
          (M := F.mapMat_.obj (M ⊗ N) ⊗ F.mapMat_.obj P) (N := F.mapMat_.obj ((M ⊗ N) ⊗ P))
          (Equiv.refl ((M.ι × N.ι) × P.ι))
          (fun r ↦ Functor.Monoidal.μIso F ((M ⊗ N).X r.1) (P.X r.2))
          (F.mapMat_.map (α_ M N P).hom) p q
        have hR1 := Mat_.associator_hom_comp_apply (F.mapMat_.obj M) (F.mapMat_.obj N)
          (F.mapMat_.obj P)
          (F.mapMat_.obj M ◁ (mapMatμIso F N P).hom ≫ (mapMatμIso F M (N ⊗ P)).hom) p q
        have hR2 := Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply (F.mapMat_.obj M)
          (N₁ := F.mapMat_.obj N ⊗ F.mapMat_.obj P) (N₂ := F.mapMat_.obj (N ⊗ P))
          (Equiv.refl (N.ι × P.ι)) (fun r ↦ Functor.Monoidal.μIso F (N.X r.1) (P.X r.2))
          (mapMatμIso F M (N ⊗ P)).hom (p.1.1, p.1.2, p.2) q
        refine (hL1.trans (congrArg _ hL2)).trans (Eq.trans ?_ (hR1.trans (congrArg _ hR2)).symm)
        change (Functor.LaxMonoidal.μ F (M.X p.1.1) (N.X p.1.2) ▷ F.obj (P.X p.2)) ≫
            Functor.LaxMonoidal.μ F (M.X p.1.1 ⊗ N.X p.1.2) (P.X p.2) ≫
            F.map ((α_ M N P).hom p q) =
          (α_ (F.obj (M.X p.1.1)) (F.obj (N.X p.1.2)) (F.obj (P.X p.2))).hom ≫
            (F.obj (M.X p.1.1) ◁ Functor.LaxMonoidal.μ F (N.X p.1.2) (P.X p.2)) ≫
            (mapMatμIso F M (N ⊗ P)).hom (p.1.1, p.1.2, p.2) q
        by_cases h : (p.1.1, p.1.2, p.2) = q
        · subst h
          have hα : (α_ M N P).hom p (p.1.1, p.1.2, p.2) =
              (α_ (M.X p.1.1) (N.X p.1.2) (P.X p.2)).hom :=
            (congrArg (fun e ↦ e.hom p (p.1.1, p.1.2, p.2)) (Mat_.associator_eq M N P)).trans
              (Mat_.isoOfEquiv_hom_apply_self (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
                (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2)) p)
          have hμ : (mapMatμIso F M (N ⊗ P)).hom (p.1.1, p.1.2, p.2) (p.1.1, p.1.2, p.2) =
              Functor.LaxMonoidal.μ F (M.X p.1.1) (N.X p.1.2 ⊗ P.X p.2) :=
            Mat_.isoOfEquiv_hom_apply_self (M := F.mapMat_.obj M ⊗ F.mapMat_.obj (N ⊗ P))
              (N := F.mapMat_.obj (M ⊗ N ⊗ P)) (Equiv.refl (M.ι × N.ι × P.ι))
              (fun r ↦ Functor.Monoidal.μIso F (M.X r.1) ((N ⊗ P).X r.2)) (p.1.1, p.1.2, p.2)
          exact (congrArg _ (congrArg _ (congrArg F.map hα))).trans <|
            (Functor.LaxMonoidal.associativity F (M.X p.1.1) (N.X p.1.2) (P.X p.2)).trans
              (congrArg _ (congrArg _ hμ.symm))
        · have hα : (α_ M N P).hom p q = 0 :=
            (congrArg (fun e ↦ e.hom p q) (Mat_.associator_eq M N P)).trans
              (isoOfEquiv_hom_apply_of_ne (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
                (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2)) p q h)
          have hμ : (mapMatμIso F M (N ⊗ P)).hom (p.1.1, p.1.2, p.2) q = 0 :=
            isoOfEquiv_hom_apply_of_ne (M := F.mapMat_.obj M ⊗ F.mapMat_.obj (N ⊗ P))
              (N := F.mapMat_.obj (M ⊗ N ⊗ P)) (Equiv.refl (M.ι × N.ι × P.ι))
              (fun r ↦ Functor.Monoidal.μIso F (M.X r.1) ((N ⊗ P).X r.2)) (p.1.1, p.1.2, p.2) q h
          exact (congrArg _ (congrArg _ (congrArg F.map hα))).trans <|
            (by rw [F.map_zero, Limits.comp_zero, Limits.comp_zero,
              Limits.comp_zero, Limits.comp_zero] :
              (Functor.LaxMonoidal.μ F (M.X p.1.1) (N.X p.1.2) ▷ F.obj (P.X p.2)) ≫
                Functor.LaxMonoidal.μ F (M.X p.1.1 ⊗ N.X p.1.2) (P.X p.2) ≫ F.map 0 =
              (α_ (F.obj (M.X p.1.1)) (F.obj (N.X p.1.2)) (F.obj (P.X p.2))).hom ≫
                (F.obj (M.X p.1.1) ◁ Functor.LaxMonoidal.μ F (N.X p.1.2) (P.X p.2)) ≫ 0).trans
              (congrArg _ (congrArg _ hμ.symm))
      left_unitality := fun M ↦ by
        refine (Category.comp_id _).symm.trans ?_
        apply Mat_.hom_ext
        intro (p : PUnit × M.ι) (q : M.ι)
        rcases p with ⟨⟨⟩, p2⟩
        have hL := Mat_.leftUnitor_hom_comp_apply (F.mapMat_.obj M) (𝟙 (F.mapMat_.obj M))
          (PUnit.unit, p2) q
        have hR1 := Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
          (M₁ := 𝟙_ (Mat_ D)) (M₂ := F.mapMat_.obj (𝟙_ (Mat_ C)))
          (Equiv.refl PUnit) (fun _ ↦ Functor.Monoidal.εIso F)
          (F.mapMat_.obj M) ((mapMatμIso F (𝟙_ (Mat_ C)) M).hom ≫ F.mapMat_.map (λ_ M).hom)
          (PUnit.unit, p2) q
        have hR2 := Mat_.isoOfEquiv_hom_comp_apply
          (M := F.mapMat_.obj (𝟙_ (Mat_ C)) ⊗ F.mapMat_.obj M)
          (N := F.mapMat_.obj (𝟙_ (Mat_ C) ⊗ M))
          (Equiv.refl (PUnit × M.ι))
          (fun r ↦ Functor.Monoidal.μIso F ((𝟙_ (Mat_ C)).X r.1) (M.X r.2))
          (F.mapMat_.map (λ_ M).hom) (PUnit.unit, p2) q
        refine hL.trans (Eq.trans ?_ (hR1.trans (congrArg _ hR2)).symm)
        change (λ_ (F.obj (M.X p2))).hom ≫ (𝟙 (F.mapMat_.obj M)) p2 q =
          (Functor.LaxMonoidal.ε F ▷ F.obj (M.X p2)) ≫
            Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p2) ≫ F.map ((λ_ M).hom (PUnit.unit, p2) q)
        by_cases h : p2 = q
        · subst h
          have hl : (λ_ M).hom (PUnit.unit, p2) p2 = (λ_ (M.X p2)).hom :=
            (congrArg (fun e ↦ e.hom (PUnit.unit, p2) p2) (Mat_.leftUnitor_eq M)).trans
              (Mat_.isoOfEquiv_hom_apply_self (M := 𝟙_ (Mat_ C) ⊗ M) (N := M)
                (Equiv.punitProd M.ι) (fun r ↦ λ_ (M.X r.2)) (PUnit.unit, p2))
          exact (congrArg ((λ_ (F.obj (M.X p2))).hom ≫ ·) (mapMat_id_apply_self F M p2)).trans <|
            (Category.comp_id _).trans <|
            (Functor.LaxMonoidal.left_unitality F (M.X p2)).trans
              (congrArg _ (congrArg _ (congrArg F.map hl.symm)))
        · have hl : (λ_ M).hom (PUnit.unit, p2) q = 0 :=
            (congrArg (fun e ↦ e.hom (PUnit.unit, p2) q) (Mat_.leftUnitor_eq M)).trans
              (isoOfEquiv_hom_apply_of_ne (M := 𝟙_ (Mat_ C) ⊗ M) (N := M)
                (Equiv.punitProd M.ι) (fun r ↦ λ_ (M.X r.2)) (PUnit.unit, p2) q h)
          have hz : (λ_ (F.obj (M.X p2))).hom ≫ (0 : F.obj (M.X p2) ⟶ F.obj (M.X q)) =
              (Functor.LaxMonoidal.ε F ▷ F.obj (M.X p2)) ≫
                Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p2) ≫
                F.map (0 : 𝟙_ C ⊗ M.X p2 ⟶ M.X q) := by
            rw [F.map_zero, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
          exact (congrArg ((λ_ (F.obj (M.X p2))).hom ≫ ·)
              (mapMat_id_apply_of_ne F M p2 q h)).trans <|
            hz.trans (congrArg _ (congrArg _ (congrArg F.map hl.symm)))
      right_unitality := fun M ↦ by
        refine (Category.comp_id _).symm.trans ?_
        apply Mat_.hom_ext
        intro (p : M.ι × PUnit) (q : M.ι)
        rcases p with ⟨p1, ⟨⟩⟩
        have hL := Mat_.rightUnitor_hom_comp_apply (F.mapMat_.obj M) (𝟙 (F.mapMat_.obj M))
          (p1, PUnit.unit) q
        have hR1 := Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply (F.mapMat_.obj M)
          (N₁ := 𝟙_ (Mat_ D)) (N₂ := F.mapMat_.obj (𝟙_ (Mat_ C)))
          (Equiv.refl PUnit) (fun _ ↦ Functor.Monoidal.εIso F)
          ((mapMatμIso F M (𝟙_ (Mat_ C))).hom ≫ F.mapMat_.map (ρ_ M).hom) (p1, PUnit.unit) q
        have hR2 := Mat_.isoOfEquiv_hom_comp_apply
          (M := F.mapMat_.obj M ⊗ F.mapMat_.obj (𝟙_ (Mat_ C)))
          (N := F.mapMat_.obj (M ⊗ 𝟙_ (Mat_ C)))
          (Equiv.refl (M.ι × PUnit))
          (fun r ↦ Functor.Monoidal.μIso F (M.X r.1) ((𝟙_ (Mat_ C)).X r.2))
          (F.mapMat_.map (ρ_ M).hom) (p1, PUnit.unit) q
        refine hL.trans (Eq.trans ?_ (hR1.trans (congrArg _ hR2)).symm)
        change (ρ_ (F.obj (M.X p1))).hom ≫ (𝟙 (F.mapMat_.obj M)) p1 q =
          (F.obj (M.X p1) ◁ Functor.LaxMonoidal.ε F) ≫
            Functor.LaxMonoidal.μ F (M.X p1) (𝟙_ C) ≫ F.map ((ρ_ M).hom (p1, PUnit.unit) q)
        by_cases h : p1 = q
        · subst h
          have hr : (ρ_ M).hom (p1, PUnit.unit) p1 = (ρ_ (M.X p1)).hom :=
            (congrArg (fun e ↦ e.hom (p1, PUnit.unit) p1) (Mat_.rightUnitor_eq M)).trans
              (Mat_.isoOfEquiv_hom_apply_self (M := M ⊗ 𝟙_ (Mat_ C)) (N := M)
                (Equiv.prodPUnit M.ι) (fun r ↦ ρ_ (M.X r.1)) (p1, PUnit.unit))
          exact (congrArg ((ρ_ (F.obj (M.X p1))).hom ≫ ·) (mapMat_id_apply_self F M p1)).trans <|
            (Category.comp_id _).trans <|
            (Functor.LaxMonoidal.right_unitality F (M.X p1)).trans
              (congrArg _ (congrArg _ (congrArg F.map hr.symm)))
        · have hr : (ρ_ M).hom (p1, PUnit.unit) q = 0 :=
            (congrArg (fun e ↦ e.hom (p1, PUnit.unit) q) (Mat_.rightUnitor_eq M)).trans
              (isoOfEquiv_hom_apply_of_ne (M := M ⊗ 𝟙_ (Mat_ C)) (N := M)
                (Equiv.prodPUnit M.ι) (fun r ↦ ρ_ (M.X r.1)) (p1, PUnit.unit) q h)
          have hz : (ρ_ (F.obj (M.X p1))).hom ≫ (0 : F.obj (M.X p1) ⟶ F.obj (M.X q)) =
              (F.obj (M.X p1) ◁ Functor.LaxMonoidal.ε F) ≫
                Functor.LaxMonoidal.μ F (M.X p1) (𝟙_ C) ≫
                F.map (0 : M.X p1 ⊗ 𝟙_ C ⟶ M.X q) := by
            rw [F.map_zero, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
          exact (congrArg ((ρ_ (F.obj (M.X p1))).hom ≫ ·)
              (mapMat_id_apply_of_ne F M p1 q h)).trans <|
            hz.trans (congrArg _ (congrArg _ (congrArg F.map hr.symm))) }

end MatFunctoriality

/-! ### 2. Lifting Linear Monoidal Autoequivalences, Pseudonatural Isos, and Modifications -/

section MatLinearThreeGroup

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- Lift a `k`-linear monoidal autoequivalence `F` of `C` to `Mat_ C`. -/
def LinearMonoidalAutoequiv.mapMat (F : LinearMonoidalAutoequiv k C) :
    LinearMonoidalAutoequiv k (Mat_ C) :=
  { equiv := @mapMatEquivalence _ _ _ _ _ _ F.equiv F.additive
    additive :=
      { map_add := fun {M N} f g ↦ by
          apply Mat_.hom_ext; intro i j; exact F.additive.map_add }
    linear :=
      { map_smul := fun {M N} f r ↦ by
          apply Mat_.hom_ext; intro i j; exact F.linear.map_smul (f i j) r }
    monoidal := @mapMatMonoidal _ _ _ _ _ _ _ _ _ _ F.equiv.functor F.additive F.monoidal }

@[simp]
theorem LinearMonoidalAutoequiv.mapMat_ε (F : LinearMonoidalAutoequiv k C) :
    Functor.LaxMonoidal.ε F.mapMat.equiv.functor = (mapMatεIso F.equiv.functor).hom :=
  rfl

@[simp]
theorem LinearMonoidalAutoequiv.mapMat_η (F : LinearMonoidalAutoequiv k C) :
    Functor.OplaxMonoidal.η F.mapMat.equiv.functor = (mapMatεIso F.equiv.functor).inv :=
  rfl

@[simp]
theorem LinearMonoidalAutoequiv.mapMat_μ (F : LinearMonoidalAutoequiv k C) (M N : Mat_ C) :
    Functor.LaxMonoidal.μ F.mapMat.equiv.functor M N = (mapMatμIso F.equiv.functor M N).hom :=
  rfl

@[simp]
theorem LinearMonoidalAutoequiv.mapMat_δ (F : LinearMonoidalAutoequiv k C) (M N : Mat_ C) :
    Functor.OplaxMonoidal.δ F.mapMat.equiv.functor M N = (mapMatμIso F.equiv.functor M N).inv :=
  rfl

/-- Monomial isomorphism `(F.mapMat_.obj M ⊗ [U]) ≅ ([U] ⊗ G.mapMat_.obj M)`, swapping index
`(i, ())` to `((), i)` with component `φ i : F.obj (M.X i) ⊗ U ≅ U ⊗ G.obj (M.X i)`. -/
def matSwapIso (F G : C ⥤ C) [F.Additive] [G.Additive] (M : Mat_ C) (U : C)
    (φ : ∀ i : M.ι, F.obj (M.X i) ⊗ U ≅ U ⊗ G.obj (M.X i)) :
    F.mapMat_.obj M ⊗ (Mat_.embedding C).obj U ≅
      (Mat_.embedding C).obj U ⊗ G.mapMat_.obj M :=
  Mat_.isoOfEquiv
    (M := F.mapMat_.obj M ⊗ (Mat_.embedding C).obj U)
    (N := (Mat_.embedding C).obj U ⊗ G.mapMat_.obj M)
    (Equiv.prodComm M.ι PUnit) fun p ↦ φ p.1

/-- Shared constructor lifting `σ : LinearPseudonaturalIso F G` to `FM ⇒ GM` on `Mat_ C` whenever
`FM` and `GM` agree with `F.mapMat_` and `G.mapMat_` on objects, morphisms, `μ`, `ε`, and `η`. -/
def LinearPseudonaturalIso.mapMatOf {F G : LinearMonoidalAutoequiv k C}
    {FM GM : LinearMonoidalAutoequiv k (Mat_ C)}
    (σ : LinearPseudonaturalIso F G)
    (hF_obj : ∀ M : Mat_ C, FM.equiv.functor.obj M = F.equiv.functor.mapMat_.obj M)
    (hG_obj : ∀ M : Mat_ C, GM.equiv.functor.obj M = G.equiv.functor.mapMat_.obj M)
    (hF_map : ∀ {M N : Mat_ C} (f : M ⟶ N),
      FM.equiv.functor.map f =
        eqToHom (hF_obj M) ≫ F.equiv.functor.mapMat_.map f ≫ eqToHom (hF_obj N).symm)
    (hG_map : ∀ {M N : Mat_ C} (f : M ⟶ N),
      GM.equiv.functor.map f =
        eqToHom (hG_obj M) ≫ G.equiv.functor.mapMat_.map f ≫ eqToHom (hG_obj N).symm)
    (hF_μ : ∀ M N : Mat_ C,
      Functor.LaxMonoidal.μ FM.equiv.functor M N =
        (eqToHom (hF_obj M) ⊗ₘ eqToHom (hF_obj N)) ≫
        (mapMatμIso F.equiv.functor M N).hom ≫ eqToHom (hF_obj (M ⊗ N)).symm)
    (hG_μ : ∀ M N : Mat_ C,
      Functor.LaxMonoidal.μ GM.equiv.functor M N =
        (eqToHom (hG_obj M) ⊗ₘ eqToHom (hG_obj N)) ≫
        (mapMatμIso G.equiv.functor M N).hom ≫ eqToHom (hG_obj (M ⊗ N)).symm)
    (hF_ε : Functor.LaxMonoidal.ε FM.equiv.functor =
      (mapMatεIso F.equiv.functor).hom ≫ eqToHom (hF_obj (𝟙_ (Mat_ C))).symm)
    (hG_η : Functor.OplaxMonoidal.η GM.equiv.functor =
      eqToHom (hG_obj (𝟙_ (Mat_ C))) ≫ (mapMatεIso G.equiv.functor).inv) :
    LinearPseudonaturalIso FM GM where
  obj := (Mat_.embedding C).obj σ.obj
  invObj := (Mat_.embedding C).obj σ.invObj
  leftInv :=
    Mat_.embeddingTensorIso σ.invObj σ.obj ≪≫
      (Mat_.embedding C).mapIso σ.leftInv ≪≫
      (Mat_.embeddingUnitIso (C := C)).symm
  rightInv :=
    Mat_.embeddingTensorIso σ.obj σ.invObj ≪≫
      (Mat_.embedding C).mapIso σ.rightInv ≪≫
      (Mat_.embeddingUnitIso (C := C)).symm
  iso :=
    NatIso.ofComponents
      (fun M ↦
        (eqToIso (hF_obj M) ⊗ᵢ Iso.refl _) ≪≫
        matSwapIso F.equiv.functor G.equiv.functor M σ.obj (fun i ↦ σ.iso.app (M.X i)) ≪≫
        (Iso.refl _ ⊗ᵢ (eqToIso (hG_obj M)).symm))
      (fun {M N} f ↦ by
        have hcore :
            (F.equiv.functor.mapMat_.map f ▷ (Mat_.embedding C).obj σ.obj) ≫
              (matSwapIso F.equiv.functor G.equiv.functor N σ.obj
                (fun i ↦ σ.iso.app (N.X i))).hom =
            (matSwapIso F.equiv.functor G.equiv.functor M σ.obj
                (fun i ↦ σ.iso.app (M.X i))).hom ≫
              ((Mat_.embedding C).obj σ.obj ◁ G.equiv.functor.mapMat_.map f) := by
          apply Mat_.hom_ext
          intro (p : M.ι × PUnit) (q : PUnit × N.ι)
          rcases p with ⟨i, ⟨⟩⟩; rcases q with ⟨⟨⟩, j⟩
          have hL := comp_isoOfEquiv_hom_apply
            (P := F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj)
            (M := F.equiv.functor.mapMat_.obj N ⊗ (Mat_.embedding C).obj σ.obj)
            (N := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj N)
            (F.equiv.functor.mapMat_.map f ▷ (Mat_.embedding C).obj σ.obj)
            (Equiv.prodComm N.ι PUnit) (fun r ↦ σ.iso.app (N.X r.1)) (i, PUnit.unit) (j, PUnit.unit)
          have hR := Mat_.isoOfEquiv_hom_comp_apply
            (M := F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj)
            (N := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj M)
            (P := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj N)
            (Equiv.prodComm M.ι PUnit) (fun r ↦ σ.iso.app (M.X r.1))
            ((Mat_.embedding C).obj σ.obj ◁ G.equiv.functor.mapMat_.map f)
            (i, PUnit.unit) (PUnit.unit, j)
          refine hL.trans (Eq.trans ?_ hR.symm)
          have hidU : (𝟙 ((Mat_.embedding C).obj σ.obj)) PUnit.unit PUnit.unit = 𝟙 σ.obj :=
            Mat_.id_apply_self ((Mat_.embedding C).obj σ.obj) PUnit.unit
          have hnat : (F.equiv.functor.map (f i j) ▷ σ.obj) ≫ σ.iso.hom.app (N.X j) =
              σ.iso.hom.app (M.X i) ≫ (σ.obj ◁ G.equiv.functor.map (f i j)) := by
            have h := σ.iso.hom.naturality (f i j)
            dsimp only [Functor.comp_obj, Functor.comp_map, curriedTensor_obj_obj,
              curriedTensor_obj_map, Functor.flip_obj_obj, Functor.flip_obj_map] at h
            exact h
          exact (congrArg (· ≫ σ.iso.hom.app (N.X j))
            ((congrArg (F.equiv.functor.map (f i j) ⊗ₘ ·) hidU).trans (tensorHom_id _ _))).trans <|
            hnat.trans <|
            (congrArg (σ.iso.hom.app (M.X i) ≫ ·)
              ((id_tensorHom _ _).symm.trans
                (congrArg (· ⊗ₘ G.equiv.functor.map (f i j)) hidU.symm)))
        dsimp only [Functor.comp_obj, Functor.comp_map, curriedTensor_obj_obj,
          curriedTensor_obj_map, Functor.flip_obj_obj, Functor.flip_obj_map, Iso.trans_hom,
          tensorIso_hom, eqToIso.hom, eqToIso.inv, Iso.symm_hom, Iso.refl_hom]
        change (FM.equiv.functor.map f ▷ (Mat_.embedding C).obj σ.obj) ≫ _ = _
        rw [hF_map f, hG_map f]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, tensorHom_id,
          id_tensorHom, Category.assoc]
        have hl : (eqToHom (hF_obj N).symm ▷ (Mat_.embedding C).obj σ.obj) ≫
            (eqToHom (hF_obj N) ▷ (Mat_.embedding C).obj σ.obj) = 𝟙 _ := by
          rw [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
        have hr : ((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj M).symm) ≫
            ((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj M)) = 𝟙 _ := by
          rw [← MonoidalCategory.whiskerLeft_comp, eqToHom_trans, eqToHom_refl,
            MonoidalCategory.whiskerLeft_id]
        rw [reassoc_of% hl, reassoc_of% hr]
        congr 1
        rw [← Category.assoc, hcore, Category.assoc])
  tensor_compat M N := by
    have hcore :
        ((mapMatμIso F.equiv.functor M N).hom ▷ (Mat_.embedding C).obj σ.obj) ≫
          (matSwapIso F.equiv.functor G.equiv.functor (M ⊗ N) σ.obj
            (fun i ↦ σ.iso.app ((M ⊗ N).X i))).hom =
        (α_ (F.equiv.functor.mapMat_.obj M) (F.equiv.functor.mapMat_.obj N)
            ((Mat_.embedding C).obj σ.obj)).hom ≫
          (F.equiv.functor.mapMat_.obj M ◁
            (matSwapIso F.equiv.functor G.equiv.functor N σ.obj
              (fun i ↦ σ.iso.app (N.X i))).hom) ≫
          (α_ (F.equiv.functor.mapMat_.obj M) ((Mat_.embedding C).obj σ.obj)
            (G.equiv.functor.mapMat_.obj N)).inv ≫
          ((matSwapIso F.equiv.functor G.equiv.functor M σ.obj
              (fun i ↦ σ.iso.app (M.X i))).hom ▷ G.equiv.functor.mapMat_.obj N) ≫
          (α_ ((Mat_.embedding C).obj σ.obj) (G.equiv.functor.mapMat_.obj M)
            (G.equiv.functor.mapMat_.obj N)).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom) := by
      apply Mat_.hom_ext
      intro (p : (M.ι × N.ι) × PUnit) (q : PUnit × (M.ι × N.ι))
      rcases p with ⟨⟨i, j⟩, ⟨⟩⟩; rcases q with ⟨⟨⟩, ⟨k, l⟩⟩
      let swMN := matSwapIso F.equiv.functor G.equiv.functor (M ⊗ N) σ.obj
        (fun r ↦ σ.iso.app ((M ⊗ N).X r))
      let swM := matSwapIso F.equiv.functor G.equiv.functor M σ.obj (fun r ↦ σ.iso.app (M.X r))
      let swN := matSwapIso F.equiv.functor G.equiv.functor N σ.obj (fun r ↦ σ.iso.app (N.X r))
      have hL1 := Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
        (M₁ := F.equiv.functor.mapMat_.obj M ⊗ F.equiv.functor.mapMat_.obj N)
        (M₂ := F.equiv.functor.mapMat_.obj (M ⊗ N))
        (Equiv.refl (M.ι × N.ι))
        (fun r ↦ Functor.Monoidal.μIso F.equiv.functor (M.X r.1) (N.X r.2))
        ((Mat_.embedding C).obj σ.obj) swMN.hom ((i, j), PUnit.unit) (PUnit.unit, (k, l))
      have hR1 := Mat_.associator_hom_comp_apply (F.equiv.functor.mapMat_.obj M)
        (F.equiv.functor.mapMat_.obj N) ((Mat_.embedding C).obj σ.obj)
        ((F.equiv.functor.mapMat_.obj M ◁ swN.hom) ≫
          (α_ (F.equiv.functor.mapMat_.obj M) ((Mat_.embedding C).obj σ.obj)
            (G.equiv.functor.mapMat_.obj N)).inv ≫
          (swM.hom ▷ G.equiv.functor.mapMat_.obj N) ≫
          (α_ ((Mat_.embedding C).obj σ.obj) (G.equiv.functor.mapMat_.obj M)
            (G.equiv.functor.mapMat_.obj N)).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom))
        ((i, j), PUnit.unit) (PUnit.unit, (k, l))
      have hR2 := Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply (F.equiv.functor.mapMat_.obj M)
        (N₁ := F.equiv.functor.mapMat_.obj N ⊗ (Mat_.embedding C).obj σ.obj)
        (N₂ := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj N)
        (Equiv.prodComm N.ι PUnit) (fun r ↦ σ.iso.app (N.X r.1))
        ((α_ (F.equiv.functor.mapMat_.obj M) ((Mat_.embedding C).obj σ.obj)
            (G.equiv.functor.mapMat_.obj N)).inv ≫
          (swM.hom ▷ G.equiv.functor.mapMat_.obj N) ≫
          (α_ ((Mat_.embedding C).obj σ.obj) (G.equiv.functor.mapMat_.obj M)
            (G.equiv.functor.mapMat_.obj N)).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom))
        (i, (j, PUnit.unit)) (PUnit.unit, (k, l))
      have hR3 := associator_inv_comp_apply (F.equiv.functor.mapMat_.obj M)
        ((Mat_.embedding C).obj σ.obj) (G.equiv.functor.mapMat_.obj N)
        ((swM.hom ▷ G.equiv.functor.mapMat_.obj N) ≫
          (α_ ((Mat_.embedding C).obj σ.obj) (G.equiv.functor.mapMat_.obj M)
            (G.equiv.functor.mapMat_.obj N)).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom))
        (i, (PUnit.unit, j)) (PUnit.unit, (k, l))
      have hR4 := Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
        (M₁ := F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj)
        (M₂ := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj M)
        (Equiv.prodComm M.ι PUnit) (fun r ↦ σ.iso.app (M.X r.1))
        (G.equiv.functor.mapMat_.obj N)
        ((α_ ((Mat_.embedding C).obj σ.obj) (G.equiv.functor.mapMat_.obj M)
          (G.equiv.functor.mapMat_.obj N)).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom))
        ((i, PUnit.unit), j) (PUnit.unit, (k, l))
      have hR5 := Mat_.associator_hom_comp_apply ((Mat_.embedding C).obj σ.obj)
        (G.equiv.functor.mapMat_.obj M) (G.equiv.functor.mapMat_.obj N)
        ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom)
        ((PUnit.unit, i), j) (PUnit.unit, (k, l))
      refine hL1.trans (Eq.trans ?_
        (hR1.trans (congrArg _ (hR2.trans (congrArg _ (hR3.trans (congrArg _
          (hR4.trans (congrArg _ hR5)))))))).symm)
      have hidU : (𝟙 ((Mat_.embedding C).obj σ.obj)) PUnit.unit PUnit.unit = 𝟙 σ.obj :=
        Mat_.id_apply_self ((Mat_.embedding C).obj σ.obj) PUnit.unit
      by_cases h : (i, j) = (k, l)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        have hLs : swMN.hom ((i, j), PUnit.unit) (PUnit.unit, (i, j)) =
            σ.iso.hom.app (M.X i ⊗ N.X j) :=
          Mat_.isoOfEquiv_hom_apply_self
            (M := F.equiv.functor.mapMat_.obj (M ⊗ N) ⊗ (Mat_.embedding C).obj σ.obj)
            (N := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj (M ⊗ N))
            (Equiv.prodComm (M.ι × N.ι) PUnit) (fun r ↦ σ.iso.app ((M ⊗ N).X r.1))
            ((i, j), PUnit.unit)
        have hμ := Mat_.isoOfEquiv_hom_apply_self
          (M := G.equiv.functor.mapMat_.obj M ⊗ G.equiv.functor.mapMat_.obj N)
          (N := G.equiv.functor.mapMat_.obj (M ⊗ N))
          (Equiv.refl (M.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso G.equiv.functor (M.X r.1) (N.X r.2)) (i, j)
        have hRs : ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom)
            (PUnit.unit, (i, j)) (PUnit.unit, (i, j)) =
            σ.obj ◁ Functor.LaxMonoidal.μ G.equiv.functor (M.X i) (N.X j) :=
          (congrArg (· ⊗ₘ (mapMatμIso G.equiv.functor M N).hom (i, j) (i, j)) hidU).trans
            ((id_tensorHom (X := σ.obj) _).trans (congrArg (σ.obj ◁ ·) hμ))
        exact (congrArg _ hLs).trans <|
          (σ.tensor_compat (M.X i) (N.X j)).trans <|
          (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ hRs.symm)))))
      · have hne : ((PUnit.unit, (i, j)) : PUnit × (M.ι × N.ι)) ≠ (PUnit.unit, (k, l)) :=
          fun heq ↦ h (by cases heq; rfl)
        have hLs : swMN.hom ((i, j), PUnit.unit) (PUnit.unit, (k, l)) = 0 :=
          isoOfEquiv_hom_apply_of_ne
            (M := F.equiv.functor.mapMat_.obj (M ⊗ N) ⊗ (Mat_.embedding C).obj σ.obj)
            (N := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj (M ⊗ N))
            (Equiv.prodComm (M.ι × N.ι) PUnit) (fun r ↦ σ.iso.app ((M ⊗ N).X r.1))
            ((i, j), PUnit.unit) (PUnit.unit, (k, l)) hne
        have hRs := isoOfEquiv_hom_apply_of_ne
          (M := G.equiv.functor.mapMat_.obj M ⊗ G.equiv.functor.mapMat_.obj N)
          (N := G.equiv.functor.mapMat_.obj (M ⊗ N)) (Equiv.refl (M.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso G.equiv.functor (M.X r.1) (N.X r.2)) (i, j) (k, l) h
        have hRw : ((Mat_.embedding C).obj σ.obj ◁ (mapMatμIso G.equiv.functor M N).hom)
            (PUnit.unit, (i, j)) (PUnit.unit, (k, l)) = 0 :=
          (congrArg (· ⊗ₘ (mapMatμIso G.equiv.functor M N).hom (i, j) (k, l)) hidU).trans
            ((congrArg (𝟙 σ.obj ⊗ₘ ·) hRs).trans (MonoidalPreadditive.tensor_zero _))
        exact (congrArg _ hLs).trans <|
          (by simp : (Functor.LaxMonoidal.μ F.equiv.functor (M.X i) (N.X j) ▷ σ.obj) ≫
              (0 : F.equiv.functor.obj (M.X i ⊗ N.X j) ⊗ σ.obj ⟶
                σ.obj ⊗ G.equiv.functor.obj (M.X k ⊗ N.X l)) =
            (α_ (F.equiv.functor.obj (M.X i)) (F.equiv.functor.obj (N.X j)) σ.obj).hom ≫
              (F.equiv.functor.obj (M.X i) ◁ σ.iso.hom.app (N.X j)) ≫
              (α_ (F.equiv.functor.obj (M.X i)) σ.obj (G.equiv.functor.obj (N.X j))).inv ≫
              (σ.iso.hom.app (M.X i) ▷ G.equiv.functor.obj (N.X j)) ≫
              (α_ σ.obj (G.equiv.functor.obj (M.X i))
                (G.equiv.functor.obj (N.X j))).hom ≫ 0).trans <|
          (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ hRw.symm)))))
    dsimp only [NatIso.ofComponents_hom_app, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
      eqToIso.inv, Iso.symm_hom, Iso.refl_hom]
    rw [hF_μ M N, hG_μ M N]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, tensorHom_id, id_tensorHom,
      Category.assoc]
    have hFc : ∀ X : Mat_ C, eqToHom (hF_obj X).symm ≫ eqToHom (hF_obj X) = 𝟙 _ :=
      fun _ ↦ by rw [eqToHom_trans, eqToHom_refl]
    have hGc : ∀ X : Mat_ C, eqToHom (hG_obj X).symm ≫ eqToHom (hG_obj X) = 𝟙 _ :=
      fun _ ↦ by rw [eqToHom_trans, eqToHom_refl]
    have hLcancel : (eqToHom (hF_obj (M ⊗ N)).symm ▷ (Mat_.embedding C).obj σ.obj) ≫
        (eqToHom (hF_obj (M ⊗ N)) ▷ (Mat_.embedding C).obj σ.obj) = 𝟙 _ := by
      rw [← comp_whiskerRight, hFc, id_whiskerRight]
    rw [reassoc_of% hLcancel]
    have hR1 :
        (α_ (FM.equiv.functor.obj M) (FM.equiv.functor.obj N) ((Mat_.embedding C).obj σ.obj)).hom ≫
          (FM.equiv.functor.obj M ◁ (eqToHom (hF_obj N) ▷ (Mat_.embedding C).obj σ.obj)) =
        ((eqToHom (hF_obj M) ⊗ₘ eqToHom (hF_obj N)) ▷ (Mat_.embedding C).obj σ.obj) ≫
          (α_ (F.equiv.functor.mapMat_.obj M) (F.equiv.functor.mapMat_.obj N)
            ((Mat_.embedding C).obj σ.obj)).hom ≫
          (eqToHom (hF_obj M).symm ▷
            (F.equiv.functor.mapMat_.obj N ⊗ (Mat_.embedding C).obj σ.obj)) := by
      have ha := associator_naturality (eqToHom (hF_obj M)) (eqToHom (hF_obj N))
        (𝟙 ((Mat_.embedding C).obj σ.obj))
      rw [tensorHom_id] at ha
      rw [← Category.assoc, ha, Category.assoc]
      have hmid : (eqToHom (hF_obj M) ⊗ₘ eqToHom (hF_obj N) ⊗ₘ 𝟙 ((Mat_.embedding C).obj σ.obj)) ≫
          (eqToHom (hF_obj M).symm ▷
            (F.equiv.functor.mapMat_.obj N ⊗ (Mat_.embedding C).obj σ.obj)) =
          FM.equiv.functor.obj M ◁ (eqToHom (hF_obj N) ▷ (Mat_.embedding C).obj σ.obj) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_refl,
          Category.comp_id, id_tensorHom, tensorHom_id]
      rw [hmid]
    have hR2 :
        (eqToHom (hF_obj M).symm ▷ (F.equiv.functor.mapMat_.obj N ⊗ (Mat_.embedding C).obj σ.obj)) ≫
          (FM.equiv.functor.obj M ◁
            (matSwapIso F.equiv.functor G.equiv.functor N σ.obj
              (fun i ↦ σ.iso.app (N.X i))).hom) =
        (F.equiv.functor.mapMat_.obj M ◁
          (matSwapIso F.equiv.functor G.equiv.functor N σ.obj
            (fun i ↦ σ.iso.app (N.X i))).hom) ≫
          (eqToHom (hF_obj M).symm ▷
            ((Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj N)) := by
      rw [whisker_exchange]
    have hR3 :
        (eqToHom (hF_obj M).symm ▷
            ((Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj N)) ≫
          (FM.equiv.functor.obj M ◁ ((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj N).symm)) ≫
          (α_ (FM.equiv.functor.obj M) ((Mat_.embedding C).obj σ.obj)
            (GM.equiv.functor.obj N)).inv ≫
          ((eqToHom (hF_obj M) ▷ (Mat_.embedding C).obj σ.obj) ▷ GM.equiv.functor.obj N) =
        (α_ (F.equiv.functor.mapMat_.obj M) ((Mat_.embedding C).obj σ.obj)
            (G.equiv.functor.mapMat_.obj N)).inv ≫
          ((F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj) ◁
            eqToHom (hG_obj N).symm) := by
      have ha := associator_inv_naturality (eqToHom (hF_obj M).symm)
        (𝟙 ((Mat_.embedding C).obj σ.obj)) (eqToHom (hG_obj N).symm)
      have hmid :
          (eqToHom (hF_obj M).symm ▷
              ((Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj N)) ≫
            (FM.equiv.functor.obj M ◁ ((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj N).symm)) =
          eqToHom (hF_obj M).symm ⊗ₘ
            (𝟙 ((Mat_.embedding C).obj σ.obj) ⊗ₘ eqToHom (hG_obj N).symm) := by
        rw [tensorHom_def, id_tensorHom]
      rw [← Category.assoc, hmid, reassoc_of% ha, ← tensorHom_id, tensorHom_comp_tensorHom,
        tensorHom_id, ← comp_whiskerRight, hFc M, id_whiskerRight, Category.comp_id, id_tensorHom]
    have hR4 :
        ((F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj) ◁ eqToHom (hG_obj N).symm) ≫
          ((matSwapIso F.equiv.functor G.equiv.functor M σ.obj
            (fun i ↦ σ.iso.app (M.X i))).hom ▷ GM.equiv.functor.obj N) ≫
          (((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj M).symm) ▷ GM.equiv.functor.obj N) ≫
          (α_ ((Mat_.embedding C).obj σ.obj) (GM.equiv.functor.obj M)
            (GM.equiv.functor.obj N)).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (eqToHom (hG_obj M) ⊗ₘ eqToHom (hG_obj N))) =
        ((matSwapIso F.equiv.functor G.equiv.functor M σ.obj
            (fun i ↦ σ.iso.app (M.X i))).hom ▷ G.equiv.functor.mapMat_.obj N) ≫
          (α_ ((Mat_.embedding C).obj σ.obj) (G.equiv.functor.mapMat_.obj M)
            (G.equiv.functor.mapMat_.obj N)).hom := by
      have hex : ((F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj) ◁
            eqToHom (hG_obj N).symm) ≫
          ((matSwapIso F.equiv.functor G.equiv.functor M σ.obj
            (fun i ↦ σ.iso.app (M.X i))).hom ▷ GM.equiv.functor.obj N) =
          ((matSwapIso F.equiv.functor G.equiv.functor M σ.obj
            (fun i ↦ σ.iso.app (M.X i))).hom ▷ G.equiv.functor.mapMat_.obj N) ≫
          (((Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj M) ◁
            eqToHom (hG_obj N).symm) := whisker_exchange _ _
      rw [reassoc_of% hex]
      congr 1
      have ha := associator_naturality (𝟙 ((Mat_.embedding C).obj σ.obj))
        (eqToHom (hG_obj M).symm) (eqToHom (hG_obj N).symm)
      have hmid :
          (((Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj M) ◁
              eqToHom (hG_obj N).symm) ≫
            (((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj M).symm) ▷ GM.equiv.functor.obj N) =
          (𝟙 ((Mat_.embedding C).obj σ.obj) ⊗ₘ eqToHom (hG_obj M).symm) ⊗ₘ
            eqToHom (hG_obj N).symm := by
        rw [tensorHom_def', id_tensorHom]
      rw [← Category.assoc, hmid, reassoc_of% ha, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, tensorHom_comp_tensorHom, hGc M, hGc N, id_tensorHom_id, id_tensorHom_id,
        Category.comp_id]
    rw [reassoc_of% hR1, reassoc_of% hR2, reassoc_of% hR3, reassoc_of% hR4]
    congr 1
    rw [reassoc_of% hcore]
  unit_compat := by
    have hcore :
        ((mapMatεIso F.equiv.functor).hom ▷ (Mat_.embedding C).obj σ.obj) ≫
          (matSwapIso F.equiv.functor G.equiv.functor (𝟙_ (Mat_ C)) σ.obj
            (fun i ↦ σ.iso.app ((𝟙_ (Mat_ C)).X i))).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatεIso G.equiv.functor).inv) =
        (λ_ ((Mat_.embedding C).obj σ.obj)).hom ≫ (ρ_ ((Mat_.embedding C).obj σ.obj)).inv := by
      apply Mat_.hom_ext
      intro (p : PUnit × PUnit) (q : PUnit × PUnit)
      rcases p with ⟨⟨⟩, ⟨⟩⟩; rcases q with ⟨⟨⟩, ⟨⟩⟩
      have hL1 := Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
        (M₁ := 𝟙_ (Mat_ C)) (M₂ := F.equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)))
        (Equiv.refl PUnit) (fun _ ↦ Functor.Monoidal.εIso F.equiv.functor)
        ((Mat_.embedding C).obj σ.obj)
        ((matSwapIso F.equiv.functor G.equiv.functor (𝟙_ (Mat_ C)) σ.obj
            (fun i ↦ σ.iso.app ((𝟙_ (Mat_ C)).X i))).hom ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatεIso G.equiv.functor).inv))
        (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)
      have hL2 := Mat_.isoOfEquiv_hom_comp_apply
        (M := F.equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)) ⊗ (Mat_.embedding C).obj σ.obj)
        (N := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)))
        (Equiv.prodComm PUnit PUnit) (fun i ↦ σ.iso.app ((𝟙_ (Mat_ C)).X i.1))
        ((Mat_.embedding C).obj σ.obj ◁ (mapMatεIso G.equiv.functor).inv)
        (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)
      have hR := Mat_.leftUnitor_hom_comp_apply ((Mat_.embedding C).obj σ.obj)
        (ρ_ ((Mat_.embedding C).obj σ.obj)).inv (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)
      refine (hL1.trans (congrArg _ hL2)).trans (Eq.trans ?_ hR.symm)
      have hidU : (𝟙 ((Mat_.embedding C).obj σ.obj)) PUnit.unit PUnit.unit = 𝟙 σ.obj :=
        Mat_.id_apply_self ((Mat_.embedding C).obj σ.obj) PUnit.unit
      have hε : ((Mat_.embedding C).obj σ.obj ◁ (mapMatεIso G.equiv.functor).inv)
          (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
          σ.obj ◁ Functor.OplaxMonoidal.η G.equiv.functor := by
        have hinv := Mat_.isoOfEquiv_inv_apply_self
          (M := 𝟙_ (Mat_ C)) (N := G.equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)))
          (Equiv.refl PUnit) (fun _ ↦ Functor.Monoidal.εIso G.equiv.functor) PUnit.unit
        exact (congrArg (· ⊗ₘ (mapMatεIso G.equiv.functor).inv PUnit.unit PUnit.unit) hidU).trans
          ((id_tensorHom (X := σ.obj) _).trans (congrArg (σ.obj ◁ ·) hinv))
      have hρ : (ρ_ ((Mat_.embedding C).obj σ.obj)).inv PUnit.unit (PUnit.unit, PUnit.unit) =
          (ρ_ σ.obj).inv :=
        (congrArg (fun e ↦ e.inv PUnit.unit (PUnit.unit, PUnit.unit))
          (Mat_.rightUnitor_eq ((Mat_.embedding C).obj σ.obj))).trans
          (Mat_.isoOfEquiv_inv_apply_self (M := (Mat_.embedding C).obj σ.obj ⊗ 𝟙_ (Mat_ C))
            (N := (Mat_.embedding C).obj σ.obj) (Equiv.prodPUnit PUnit)
            (fun _ ↦ ρ_ σ.obj) (PUnit.unit, PUnit.unit))
      change (Functor.LaxMonoidal.ε F.equiv.functor ▷ σ.obj) ≫ σ.iso.hom.app (𝟙_ C) ≫
          ((Mat_.embedding C).obj σ.obj ◁ (mapMatεIso G.equiv.functor).inv)
            (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
        (λ_ σ.obj).hom ≫
          (ρ_ ((Mat_.embedding C).obj σ.obj)).inv PUnit.unit (PUnit.unit, PUnit.unit)
      rw [hε, hρ]
      exact σ.unit_compat
    dsimp only [NatIso.ofComponents_hom_app, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
      eqToIso.inv, Iso.symm_hom, Iso.refl_hom]
    rw [hF_ε, hG_η]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, tensorHom_id, id_tensorHom,
      Category.assoc]
    have hFc : (eqToHom (hF_obj (𝟙_ (Mat_ C))).symm ▷ (Mat_.embedding C).obj σ.obj) ≫
        (eqToHom (hF_obj (𝟙_ (Mat_ C))) ▷ (Mat_.embedding C).obj σ.obj) = 𝟙 _ := by
      rw [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
    have hGc : ((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj (𝟙_ (Mat_ C))).symm) ≫
        ((Mat_.embedding C).obj σ.obj ◁ eqToHom (hG_obj (𝟙_ (Mat_ C)))) = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, eqToHom_trans, eqToHom_refl,
        MonoidalCategory.whiskerLeft_id]
    rw [reassoc_of% hFc, reassoc_of% hGc]
    exact hcore

/-- Lift a `LinearPseudonaturalIso F G` on `C` to `F.mapMat ⇒ G.mapMat` on `Mat_ C`. -/
def LinearPseudonaturalIso.mapMat {F G : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso F G) :
    LinearPseudonaturalIso F.mapMat G.mapMat :=
  σ.mapMatOf (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun f ↦ by change _ = 𝟙 _ ≫ F.equiv.functor.mapMat_.map f ≫ 𝟙 _; simp; rfl)
    (fun f ↦ by change _ = 𝟙 _ ≫ G.equiv.functor.mapMat_.map f ≫ 𝟙 _; simp; rfl)
    (fun M N ↦ by
      rw [LinearMonoidalAutoequiv.mapMat_μ]
      change (mapMatμIso F.equiv.functor M N).hom =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (mapMatμIso F.equiv.functor M N).hom ≫ 𝟙 _
      simp)
    (fun M N ↦ by
      rw [LinearMonoidalAutoequiv.mapMat_μ]
      change (mapMatμIso G.equiv.functor M N).hom =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (mapMatμIso G.equiv.functor M N).hom ≫ 𝟙 _
      simp)
    (by
      rw [LinearMonoidalAutoequiv.mapMat_ε]
      change (mapMatεIso F.equiv.functor).hom = (mapMatεIso F.equiv.functor).hom ≫ 𝟙 _
      simp)
    (by
      rw [LinearMonoidalAutoequiv.mapMat_η]
      change (mapMatεIso G.equiv.functor).inv = 𝟙 _ ≫ (mapMatεIso G.equiv.functor).inv
      simp)

/-- Lift a `LinearPseudonaturalIso (F.comp G) H` on `C` to `F.mapMat.comp G.mapMat ⇒ H.mapMat` on
`Mat_ C`. -/
def LinearPseudonaturalIso.mapMatComp {F G H : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso (F.comp G) H) :
    LinearPseudonaturalIso (F.mapMat.comp G.mapMat) H.mapMat :=
  σ.mapMatOf (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun f ↦ by
      change (F.equiv.functor.mapMat_.map (G.equiv.functor.mapMat_.map f)) =
        𝟙 _ ≫ (F.comp G).equiv.functor.mapMat_.map f ≫ 𝟙 _
      simp; rfl)
    (fun f ↦ by change _ = 𝟙 _ ≫ H.equiv.functor.mapMat_.map f ≫ 𝟙 _; simp; rfl)
    (fun M N ↦ by
      rw [LinearMonoidalAutoequiv.comp_μ, LinearMonoidalAutoequiv.mapMat_μ,
        LinearMonoidalAutoequiv.mapMat_μ]
      change (mapMatμIso F.equiv.functor (G.equiv.functor.mapMat_.obj M)
            (G.equiv.functor.mapMat_.obj N)).hom ≫
          F.equiv.functor.mapMat_.map (mapMatμIso G.equiv.functor M N).hom =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (mapMatμIso (F.comp G).equiv.functor M N).hom ≫ 𝟙 _
      simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
      apply Mat_.hom_ext
      intro (p : M.ι × N.ι) (q : M.ι × N.ι)
      have hL := Mat_.isoOfEquiv_hom_comp_apply
        (M := F.equiv.functor.mapMat_.obj (G.equiv.functor.mapMat_.obj M) ⊗
          F.equiv.functor.mapMat_.obj (G.equiv.functor.mapMat_.obj N))
        (N := F.equiv.functor.mapMat_.obj (G.equiv.functor.mapMat_.obj M ⊗
          G.equiv.functor.mapMat_.obj N))
        (Equiv.refl (M.ι × N.ι))
        (fun r ↦ Functor.Monoidal.μIso F.equiv.functor (G.equiv.functor.obj (M.X r.1))
          (G.equiv.functor.obj (N.X r.2)))
        (F.equiv.functor.mapMat_.map (mapMatμIso G.equiv.functor M N).hom) p q
      refine hL.trans ?_
      change Functor.LaxMonoidal.μ F.equiv.functor _ _ ≫
          F.equiv.functor.map ((mapMatμIso G.equiv.functor M N).hom p q) =
        (mapMatμIso (F.comp G).equiv.functor M N).hom p q
      by_cases h : p = q
      · subst h
        have hG := Mat_.isoOfEquiv_hom_apply_self
          (M := G.equiv.functor.mapMat_.obj M ⊗ G.equiv.functor.mapMat_.obj N)
          (N := G.equiv.functor.mapMat_.obj (M ⊗ N))
          (Equiv.refl (M.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso G.equiv.functor (M.X r.1) (N.X r.2)) p
        have hR := Mat_.isoOfEquiv_hom_apply_self
          (M := (F.comp G).equiv.functor.mapMat_.obj M ⊗ (F.comp G).equiv.functor.mapMat_.obj N)
          (N := (F.comp G).equiv.functor.mapMat_.obj (M ⊗ N))
          (Equiv.refl (M.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso (F.comp G).equiv.functor (M.X r.1) (N.X r.2)) p
        exact (congrArg (Functor.LaxMonoidal.μ F.equiv.functor _ _ ≫ F.equiv.functor.map ·)
          hG).trans ((LinearMonoidalAutoequiv.comp_μ F G (M.X p.1) (N.X p.2)).symm.trans hR.symm)
      · have hG := isoOfEquiv_hom_apply_of_ne
          (M := G.equiv.functor.mapMat_.obj M ⊗ G.equiv.functor.mapMat_.obj N)
          (N := G.equiv.functor.mapMat_.obj (M ⊗ N)) (Equiv.refl (M.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso G.equiv.functor (M.X r.1) (N.X r.2)) p q h
        have hR := isoOfEquiv_hom_apply_of_ne
          (M := (F.comp G).equiv.functor.mapMat_.obj M ⊗ (F.comp G).equiv.functor.mapMat_.obj N)
          (N := (F.comp G).equiv.functor.mapMat_.obj (M ⊗ N)) (Equiv.refl (M.ι × N.ι))
          (fun r ↦ Functor.Monoidal.μIso (F.comp G).equiv.functor (M.X r.1) (N.X r.2)) p q h
        have hzero : Functor.LaxMonoidal.μ F.equiv.functor (G.equiv.functor.obj (M.X p.1))
              (G.equiv.functor.obj (N.X p.2)) ≫
              F.equiv.functor.map
                (0 : G.equiv.functor.obj (M.X p.1) ⊗ G.equiv.functor.obj (N.X p.2) ⟶
                  G.equiv.functor.obj (M.X q.1 ⊗ N.X q.2)) = 0 := by
          rw [F.equiv.functor.map_zero, Limits.comp_zero]
        exact (congrArg (Functor.LaxMonoidal.μ F.equiv.functor _ _ ≫ F.equiv.functor.map ·)
          hG).trans (hzero.trans hR.symm))
    (fun M N ↦ by
      rw [LinearMonoidalAutoequiv.mapMat_μ]
      change (mapMatμIso H.equiv.functor M N).hom =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (mapMatμIso H.equiv.functor M N).hom ≫ 𝟙 _
      simp)
    (by
      rw [LinearMonoidalAutoequiv.comp_ε, LinearMonoidalAutoequiv.mapMat_ε,
        LinearMonoidalAutoequiv.mapMat_ε]
      change (mapMatεIso F.equiv.functor).hom ≫
          F.equiv.functor.mapMat_.map (mapMatεIso G.equiv.functor).hom =
        (mapMatεIso (F.comp G).equiv.functor).hom ≫ 𝟙 _
      rw [Category.comp_id]
      apply Mat_.hom_ext
      intro (u : PUnit) (v : PUnit)
      rcases u with ⟨⟩; rcases v with ⟨⟩
      have hL := Mat_.isoOfEquiv_hom_comp_apply
        (M := 𝟙_ (Mat_ C)) (N := F.equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)))
        (Equiv.refl PUnit) (fun _ ↦ Functor.Monoidal.εIso F.equiv.functor)
        (F.equiv.functor.mapMat_.map (mapMatεIso G.equiv.functor).hom) PUnit.unit PUnit.unit
      refine hL.trans ?_
      have hG := Mat_.isoOfEquiv_hom_apply_self
        (M := 𝟙_ (Mat_ C)) (N := G.equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)))
        (Equiv.refl PUnit) (fun _ ↦ Functor.Monoidal.εIso G.equiv.functor) PUnit.unit
      have hR := Mat_.isoOfEquiv_hom_apply_self
        (M := 𝟙_ (Mat_ C)) (N := (F.comp G).equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)))
        (Equiv.refl PUnit) (fun _ ↦ Functor.Monoidal.εIso (F.comp G).equiv.functor) PUnit.unit
      change Functor.LaxMonoidal.ε F.equiv.functor ≫
          F.equiv.functor.map ((mapMatεIso G.equiv.functor).hom PUnit.unit PUnit.unit) =
        (mapMatεIso (F.comp G).equiv.functor).hom PUnit.unit PUnit.unit
      exact (congrArg (Functor.LaxMonoidal.ε F.equiv.functor ≫ F.equiv.functor.map ·) hG).trans
        ((LinearMonoidalAutoequiv.comp_ε F G).symm.trans hR.symm))
    (by
      rw [LinearMonoidalAutoequiv.mapMat_η]
      change (mapMatεIso H.equiv.functor).inv = 𝟙 _ ≫ (mapMatεIso H.equiv.functor).inv
      simp)

/-- Lift a `LinearPseudonaturalIso F (.id k C)` on `C` to `F.mapMat ⇒ .id k (Mat_ C)` on
`Mat_ C`. -/
def LinearPseudonaturalIso.mapMatUnit {F : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso F (LinearMonoidalAutoequiv.id k C)) :
    LinearPseudonaturalIso F.mapMat (LinearMonoidalAutoequiv.id k (Mat_ C)) :=
  σ.mapMatOf (fun _ ↦ rfl) (fun M ↦ by cases M; rfl)
    (fun f ↦ by change _ = 𝟙 _ ≫ F.equiv.functor.mapMat_.map f ≫ 𝟙 _; simp; rfl)
    (fun {M N} f ↦ by
      cases M; cases N
      change f = 𝟙 _ ≫ f ≫ 𝟙 _
      simp)
    (fun M N ↦ by
      rw [LinearMonoidalAutoequiv.mapMat_μ]
      change (mapMatμIso F.equiv.functor M N).hom =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (mapMatμIso F.equiv.functor M N).hom ≫ 𝟙 _
      simp)
    (fun M N ↦ by
      cases M; cases N
      change 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫
        (mapMatμIso (LinearMonoidalAutoequiv.id k C).equiv.functor _ _).hom ≫ 𝟙 _
      rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
      apply Mat_.hom_ext
      intro p q
      by_cases h : p = q
      · subst h
        have hR := Mat_.isoOfEquiv_hom_apply_self
          (M := (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj _ ⊗
            (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj _)
          (N := (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj (_ ⊗ _))
          (Equiv.refl _)
          (fun r ↦ Functor.Monoidal.μIso (LinearMonoidalAutoequiv.id k C).equiv.functor _ _) p
        exact (Mat_.id_apply_self _ p).trans hR.symm
      · have hR := isoOfEquiv_hom_apply_of_ne
          (M := (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj _ ⊗
            (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj _)
          (N := (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj (_ ⊗ _)) (Equiv.refl _)
          (fun r ↦ Functor.Monoidal.μIso (LinearMonoidalAutoequiv.id k C).equiv.functor _ _) p q h
        exact (Mat_.id_apply_of_ne _ p q h).trans hR.symm)
    (by
      rw [LinearMonoidalAutoequiv.mapMat_ε]
      change (mapMatεIso F.equiv.functor).hom = (mapMatεIso F.equiv.functor).hom ≫ 𝟙 _
      simp)
    (by
      rw [LinearMonoidalAutoequiv.id_η]
      apply Mat_.hom_ext
      intro (u : PUnit) (v : PUnit)
      rcases u with ⟨⟩; rcases v with ⟨⟩
      have heq :
          (eqToHom (show (LinearMonoidalAutoequiv.id k (Mat_ C)).equiv.functor.obj (𝟙_ (Mat_ C)) =
              (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)) from rfl) ≫
            (mapMatεIso (LinearMonoidalAutoequiv.id k C).equiv.functor).inv) =
          (mapMatεIso (LinearMonoidalAutoequiv.id k C).equiv.functor).inv :=
        Category.id_comp _
      have hR := Mat_.isoOfEquiv_inv_apply_self
        (M := 𝟙_ (Mat_ C))
        (N := (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj (𝟙_ (Mat_ C)))
        (Equiv.refl PUnit)
        (fun _ ↦ Functor.Monoidal.εIso (LinearMonoidalAutoequiv.id k C).equiv.functor) PUnit.unit
      exact (Mat_.id_apply_self (𝟙_ (Mat_ C)) PUnit.unit).trans
        (hR.symm.trans (congrArg (fun f ↦ f PUnit.unit PUnit.unit) heq.symm)))

/-- Lift an invertible modification `Γ : σ ⇛ τ` on `C` to `σ.mapMat ⇛ τ.mapMat` on `Mat_ C`. -/
def InvertibleModification.mapMat {F G : LinearMonoidalAutoequiv k C}
    {σ τ : LinearPseudonaturalIso F G} (Γ : InvertibleModification σ τ) :
    InvertibleModification σ.mapMat τ.mapMat where
  hom := (Mat_.embedding C).mapIso Γ.hom
  comm M := by
    change (((𝟙 _ ⊗ₘ 𝟙 _) ≫
        (matSwapIso F.equiv.functor G.equiv.functor M σ.obj (fun i ↦ σ.iso.app (M.X i))).hom ≫
        (𝟙 _ ⊗ₘ 𝟙 _)) ≫ ((Mat_.embedding C).map Γ.hom.hom ▷ G.equiv.functor.mapMat_.obj M)) =
      (F.equiv.functor.mapMat_.obj M ◁ (Mat_.embedding C).map Γ.hom.hom) ≫
        ((𝟙 _ ⊗ₘ 𝟙 _) ≫
        (matSwapIso F.equiv.functor G.equiv.functor M τ.obj (fun i ↦ τ.iso.app (M.X i))).hom ≫
        (𝟙 _ ⊗ₘ 𝟙 _))
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
    apply Mat_.hom_ext
    intro (p : M.ι × PUnit) (q : PUnit × M.ι)
    rcases p with ⟨i, ⟨⟩⟩; rcases q with ⟨⟨⟩, j⟩
    have hL := Mat_.isoOfEquiv_hom_comp_apply
      (M := F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj)
      (N := (Mat_.embedding C).obj σ.obj ⊗ G.equiv.functor.mapMat_.obj M)
      (Equiv.prodComm M.ι PUnit) (fun r ↦ σ.iso.app (M.X r.1))
      ((Mat_.embedding C).map Γ.hom.hom ▷ G.equiv.functor.mapMat_.obj M)
      (i, PUnit.unit) (PUnit.unit, j)
    have hR := comp_isoOfEquiv_hom_apply
      (P := F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj σ.obj)
      (M := F.equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj τ.obj)
      (N := (Mat_.embedding C).obj τ.obj ⊗ G.equiv.functor.mapMat_.obj M)
      (F.equiv.functor.mapMat_.obj M ◁ (Mat_.embedding C).map Γ.hom.hom)
      (Equiv.prodComm M.ι PUnit) (fun r ↦ τ.iso.app (M.X r.1)) (i, PUnit.unit) (j, PUnit.unit)
    refine hL.trans (Eq.trans ?_ hR.symm)
    change σ.iso.hom.app (M.X i) ≫ (Γ.hom.hom ⊗ₘ (𝟙 (G.equiv.functor.mapMat_.obj M)) i j) =
      ((𝟙 (F.equiv.functor.mapMat_.obj M)) i j ⊗ₘ Γ.hom.hom) ≫ τ.iso.hom.app (M.X j)
    by_cases h : i = j
    · subst h
      have hG := mapMat_id_apply_self G.equiv.functor M i
      have hF := mapMat_id_apply_self F.equiv.functor M i
      exact (congrArg (fun u ↦ σ.iso.hom.app (M.X i) ≫ (Γ.hom.hom ⊗ₘ u)) hG).trans <|
        ((congrArg (σ.iso.hom.app (M.X i) ≫ ·) (tensorHom_id _ _)).trans (Γ.comm (M.X i))).trans <|
        (congrArg (· ≫ τ.iso.hom.app (M.X i)) (id_tensorHom _ _).symm).trans
        (congrArg (fun u ↦ (u ⊗ₘ Γ.hom.hom) ≫ τ.iso.hom.app (M.X i)) hF.symm)
    · have hG := mapMat_id_apply_of_ne G.equiv.functor M i j h
      have hF := mapMat_id_apply_of_ne F.equiv.functor M i j h
      have hz : σ.iso.hom.app (M.X i) ≫
            (Γ.hom.hom ⊗ₘ (0 : G.equiv.functor.obj (M.X i) ⟶ G.equiv.functor.obj (M.X j))) =
          ((0 : F.equiv.functor.obj (M.X i) ⟶ F.equiv.functor.obj (M.X j)) ⊗ₘ Γ.hom.hom) ≫
            τ.iso.hom.app (M.X j) := by
        rw [MonoidalPreadditive.tensor_zero, MonoidalPreadditive.zero_tensor,
          Limits.comp_zero, Limits.zero_comp]
      exact (congrArg (fun u ↦ σ.iso.hom.app (M.X i) ≫ (Γ.hom.hom ⊗ₘ u)) hG).trans <|
        hz.trans (congrArg (fun u ↦ (u ⊗ₘ Γ.hom.hom) ≫ τ.iso.hom.app (M.X j)) hF.symm)

end MatLinearThreeGroup

end CategoryTheory.MonoidalCategory
