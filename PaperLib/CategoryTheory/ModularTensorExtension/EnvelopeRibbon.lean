module

public import PaperLib.AlgebraicGeometry.Motives.NegligibleIdeal
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Quotient.Pivotal
public import TauCeti.CategoryTheory.Quotient.Rigid
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Rigid
public import TauCeti.CategoryTheory.Quotient.Braided
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Balanced
import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Pivotal, Braided, and Spherical Structures on Monoidal Envelopes

Lifts braided, pivotal, spherical, and monoidal-linear structures through the three monoidal
envelope constructions used in semisimplification:

1. `TauCeti.MonoidalQuotient I`: re-exports `NegligibleIdeal`'s `PivotalCategory`,
   `SphericalCategory`, and `(TauCeti.toMonoidalQuotient I).IsPivotal` instances and proves
   `toMonoidalQuotient_map_twist`.
2. `CategoryTheory.Mat_ C`: `MonoidalLinear R`, `BraidedCategory`, `PivotalCategory`,
   `SphericalCategory`, `(Mat_.embedding C).Braided`, and `(Mat_.embedding C).IsPivotal`.
3. `CategoryTheory.Idempotents.Karoubi C`: `MonoidalLinear R`, `BraidedCategory`,
   `PivotalCategory`, `SphericalCategory`, `(toKaroubi C).Braided`, `(toKaroubi C).IsPivotal`,
   together with explicit formulas for traces and balanced twists of formal direct factors.

## Main declarations

- `TauCeti.MonoidalQuotient.toMonoidalQuotient_map_twist` (with `instPivotalCategory`,
  `instSphericalCategory`, `instIsPivotalToMonoidalQuotient`, `rightTrace_toMonoidalQuotient_map`
  imported from `PaperLib.AlgebraicGeometry.Motives.NegligibleIdeal`).
- `CategoryTheory.Mat_.instMonoidalLinear`, `CategoryTheory.Mat_.instBraidedCategory`,
  `CategoryTheory.Mat_.instPivotalCategory`, `CategoryTheory.Mat_.instSphericalCategory`,
  `CategoryTheory.Mat_.instEmbeddingBraided`, `CategoryTheory.Mat_.instEmbeddingIsPivotal`.
- `CategoryTheory.Idempotents.Karoubi.instMonoidalLinear`,
  `CategoryTheory.Idempotents.Karoubi.instBraidedCategory`,
  `CategoryTheory.Idempotents.Karoubi.instPivotalCategory`,
  `CategoryTheory.Idempotents.Karoubi.instSphericalCategory`,
  `CategoryTheory.Idempotents.Karoubi.instToKaroubiBraided`,
  `CategoryTheory.Idempotents.Karoubi.instToKaroubiIsPivotal`,
  `CategoryTheory.Idempotents.Karoubi.rightTrace_f`,
  `CategoryTheory.Idempotents.Karoubi.balancedOfBraidedPivotal_twist_hom_app_f`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal TauCeti
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

universe v u

/-! ### 1. Monoidal Quotient: Pivotal and Spherical Lifts -/

namespace TauCeti.MonoidalQuotient

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {I : MonoidalIdeal C}

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

/-- Induced balanced twists commute with `toMonoidalQuotient I`. -/
theorem toMonoidalQuotient_map_twist [BraidedCategory C] (X : C) :
    (toMonoidalQuotient I).map ((balancedOfBraidedPivotal C).twist.hom.app X) =
      (balancedOfBraidedPivotal (MonoidalQuotient I)).twist.hom.app
        ((toMonoidalQuotient I).obj X) :=
  ((toMonoidalQuotient I).map_balancedOfBraidedPivotal_twist_iff X).mpr
    ((toMonoidalQuotient I).map_pivotalIsoApp_hom_comp_mapRightDualIso_hom X)

end Pivotal

end TauCeti.MonoidalQuotient

/-! ### 2. Matrix Category `Mat_ C`: Monoidal-Linear, Braided, Pivotal, and Spherical Lifts -/

namespace CategoryTheory.Mat_

section MonomialHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C]

private lemma comp_isoOfEquiv_hom_apply {M N P : Mat_ C} (e : M.ι ≃ N.ι)
    (φ : ∀ i, M.X i ≅ N.X (e i)) (f : P ⟶ M) (k : P.ι) (j : N.ι) :
    (f ≫ (isoOfEquiv e φ).hom) k j =
      f k (e.symm j) ≫ (φ (e.symm j)).hom ≫ eqToHom (congrArg N.X (e.apply_symm_apply j)) := by
  rw [comp_apply, Finset.sum_eq_single (e.symm j)]
  · simp [isoOfEquiv_hom_apply]
  · intro i _ hi
    have hne : e i ≠ j := fun h ↦ hi (e.symm_apply_eq.mpr h.symm).symm
    simp [isoOfEquiv_hom_apply, hne]
  · simp

private lemma isoOfEquiv_inv_comp_apply {M N P : Mat_ C} (e : M.ι ≃ N.ι)
    (φ : ∀ i, M.X i ≅ N.X (e i)) (g : M ⟶ P) (j : N.ι) (k : P.ι) :
    ((isoOfEquiv e φ).inv ≫ g) j k =
      eqToHom (congrArg N.X (e.apply_symm_apply j).symm) ≫ (φ (e.symm j)).inv ≫
        g (e.symm j) k := by
  rw [comp_apply, Finset.sum_eq_single (e.symm j)]
  · simp [isoOfEquiv_inv_apply, Category.assoc]
  · intro i _ hi
    have hne : e i ≠ j := fun h ↦ hi (e.symm_apply_eq.mpr h.symm).symm
    simp [isoOfEquiv_inv_apply, hne]
  · simp

end MonomialHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

private lemma tensor_evaluation_explicit {D : Type*} [Category D] [MonoidalCategory D]
    {X X' Y Y' : D} [ExactPairing X X'] [ExactPairing Y Y'] :
    ε_ (X ⊗ Y) (Y' ⊗ X') =
      (α_ Y' X' (X ⊗ Y)).hom ≫
        Y' ◁ ((α_ X' X Y).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom) ≫ ε_ Y Y' := by
  rw [ExactPairing.tensor_evaluation]; monoidal

omit [MonoidalPreadditive C] in
private lemma associator_inv_comp_apply (M N P : Mat_ C) {Q : Mat_ C} (g : (M ⊗ N) ⊗ P ⟶ Q)
    (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((α_ M N P).inv ≫ g) p k =
      (α_ (M.X p.1) (N.X p.2.1) (P.X p.2.2)).inv ≫ g ((p.1, p.2.1), p.2.2) k := by
  rcases p with ⟨a, b, c⟩
  rw [associator_eq]
  have h := isoOfEquiv_inv_comp_apply (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
    (Equiv.prodAssoc M.ι N.ι P.ι) (fun q ↦ α_ (M.X q.1.1) (N.X q.1.2) (P.X q.2)) g (a, b, c) k
  change ((isoOfEquiv (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P) (Equiv.prodAssoc M.ι N.ι P.ι)
      fun q ↦ α_ (M.X q.1.1) (N.X q.1.2) (P.X q.2)).inv ≫ g) (a, b, c) k =
    eqToHom (rfl : M.X a ⊗ N.X b ⊗ P.X c = M.X a ⊗ N.X b ⊗ P.X c) ≫
      (α_ (M.X a) (N.X b) (P.X c)).inv ≫ g ((a, b), c) k at h
  rw [eqToHom_refl, Category.id_comp] at h
  exact h

/-- `Mat_ C` is monoidal `R`-linear whenever `C` is. -/
instance instMonoidalLinear (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    MonoidalLinear R (Mat_ C) where
  whiskerLeft_smul M N₁ N₂ a f := by
    ext p q
    simp [whiskerLeft_apply, smul_apply]
  smul_whiskerRight a M₁ M₂ f N := by
    ext p q
    simp [whiskerRight_apply, smul_apply]

section Braided

variable [BraidedCategory C]

omit [MonoidalPreadditive C] in
private lemma prodComm_hom_comp_apply (M N : Mat_ C) {Q : Mat_ C} (g : N ⊗ M ⟶ Q)
    (p : (M ⊗ N).ι) (k : Q.ι) :
    ((isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
        (fun q ↦ β_ (M.X q.1) (N.X q.2))).hom ≫ g) p k =
      (β_ (M.X p.1) (N.X p.2)).hom ≫ g (p.2, p.1) k :=
  isoOfEquiv_hom_comp_apply (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι) _ g p k

omit [MonoidalPreadditive C] in
private lemma comp_prodComm_inv_apply (M N : Mat_ C) {Q : Mat_ C} (f : Q ⟶ N ⊗ M)
    (k : Q.ι) (p : (M ⊗ N).ι) :
    (f ≫ (isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
        (fun q ↦ β_ (M.X q.1) (N.X q.2))).inv) k p =
      f k (p.2, p.1) ≫ (β_ (M.X p.1) (N.X p.2)).inv :=
  comp_isoOfEquiv_inv_apply (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι) _ f k p

private lemma prodComm_hom_whiskerRight_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : (N ⊗ M) ⊗ P ⟶ Q) (p : ((M ⊗ N) ⊗ P).ι) (k : Q.ι) :
    ((isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
        (fun q ↦ β_ (M.X q.1) (N.X q.2))).hom ▷ P ≫ g) p k =
      ((β_ (M.X p.1.1) (N.X p.1.2)).hom ▷ P.X p.2) ≫ g ((p.1.2, p.1.1), p.2) k :=
  isoOfEquiv_hom_whiskerRight_comp_apply (M₁ := M ⊗ N) (M₂ := N ⊗ M)
    (Equiv.prodComm M.ι N.ι) _ P g p k

private lemma whiskerLeft_prodComm_hom_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : M ⊗ P ⊗ N ⟶ Q) (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((M ◁ (isoOfEquiv (M := N ⊗ P) (N := P ⊗ N) (Equiv.prodComm N.ι P.ι)
        (fun q ↦ β_ (N.X q.1) (P.X q.2))).hom) ≫ g) p k =
      (M.X p.1 ◁ (β_ (N.X p.2.1) (P.X p.2.2)).hom) ≫ g (p.1, p.2.2, p.2.1) k :=
  whiskerLeft_isoOfEquiv_hom_comp_apply M (N₁ := N ⊗ P) (N₂ := P ⊗ N)
    (Equiv.prodComm N.ι P.ι) _ g p k

/-- The braiding on `Mat_ C` swaps the product index and applies the entrywise braiding of `C`. -/
noncomputable instance instBraidedCategory : BraidedCategory (Mat_ C) where
  braiding M N :=
    isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
      fun p ↦ β_ (M.X p.1) (N.X p.2)
  braiding_naturality_right M N₁ N₂ f := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [prodComm_hom_comp_apply, comp_prodComm_inv_apply, whiskerLeft_apply,
      whiskerRight_apply]
    by_cases hik : i = k
    · subst hik
      simp only [id_apply_self, id_tensorHom, tensorHom_id, ← braiding_naturality_right_assoc,
        Iso.hom_inv_id, Category.comp_id]
    · simp [hik]
  braiding_naturality_left f N := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [prodComm_hom_comp_apply, comp_prodComm_inv_apply, whiskerLeft_apply,
      whiskerRight_apply]
    by_cases hjl : j = l
    · subst hjl
      simp only [id_apply_self, id_tensorHom, tensorHom_id, ← braiding_naturality_left_assoc,
        Iso.hom_inv_id, Category.comp_id]
    · simp [hjl]
  hexagon_forward M N P := by
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext p q
    simp only [Category.assoc, associator_hom_comp_apply, prodComm_hom_comp_apply,
      prodComm_hom_whiskerRight_comp_apply, whiskerLeft_prodComm_hom_comp_apply]
    by_cases h : (p.1.2, p.2, p.1.1) = q
    · subst h
      simp
    · simp [h]
  hexagon_reverse M N P := by
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext p q
    simp only [Category.assoc, associator_inv_comp_apply, prodComm_hom_comp_apply,
      prodComm_hom_whiskerRight_comp_apply, whiskerLeft_prodComm_hom_comp_apply]
    by_cases h : ((p.2.2, p.1), p.2.1) = q
    · subst h
      simp
    · simp [h]

private lemma braiding_eq (M N : Mat_ C) :
    β_ M N = isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
      fun p ↦ β_ (M.X p.1) (N.X p.2) :=
  rfl

theorem braiding_hom_comp_apply (M N : Mat_ C) {Q : Mat_ C} (g : N ⊗ M ⟶ Q)
    (p : (M ⊗ N).ι) (k : Q.ι) :
    ((β_ M N).hom ≫ g) p k = (β_ (M.X p.1) (N.X p.2)).hom ≫ g (p.2, p.1) k :=
  prodComm_hom_comp_apply M N g p k

/-- `Mat_.embedding C` is a braided functor. -/
noncomputable instance instEmbeddingBraided : (embedding C).Braided where
  braided X Y := by
    ext ⟨a, b⟩ u
    obtain rfl := Subsingleton.elim a default
    obtain rfl := Subsingleton.elim b default
    obtain rfl := Subsingleton.elim u default
    simp only [braiding_hom_comp_apply, embedding_μ]
    simp only [comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply, embedding_map_apply]
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
    simp

end Braided

section Pivotal

variable [RigidCategory C]

omit [RigidCategory C] in
private lemma id_rightDual_apply_self (M : Mat_ C) [∀ i, HasRightDual (M.X i)] (i : M.ι) :
    (𝟙 Mᘁ : Mᘁ ⟶ Mᘁ) i i = 𝟙 (M.X i)ᘁ :=
  id_apply_self Mᘁ i

omit [RigidCategory C] in
private lemma id_rightDual_apply_of_ne (M : Mat_ C) [∀ i, HasRightDual (M.X i)] {i j : M.ι}
    (h : i ≠ j) : (𝟙 Mᘁ : Mᘁ ⟶ Mᘁ) i j = 0 :=
  id_apply_of_ne Mᘁ i j h

private lemma rightDualTensorIso_hom_whiskerRight_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : (Nᘁ ⊗ Mᘁ) ⊗ P ⟶ Q) (p : ((M ⊗ N)ᘁ ⊗ P).ι) (k : Q.ι) :
    ((isoOfEquiv (M := (M ⊗ N)ᘁ) (N := Nᘁ ⊗ Mᘁ) (Equiv.prodComm M.ι N.ι)
        (fun q ↦ rightDualTensorIso (M.X q.1) (N.X q.2))).hom ▷ P ≫ g) p k =
      ((rightDualTensorIso (M.X p.1.1) (N.X p.1.2)).hom ▷ P.X p.2) ≫
        g ((p.1.2, p.1.1), p.2) k :=
  isoOfEquiv_hom_whiskerRight_comp_apply (M₁ := (M ⊗ N)ᘁ) (M₂ := Nᘁ ⊗ Mᘁ)
    (Equiv.prodComm M.ι N.ι) _ P g p k

private lemma rightDualTensorIso_hom_eq (M N : Mat_ C) :
    (rightDualTensorIso M N).hom =
      (isoOfEquiv (M := (M ⊗ N)ᘁ) (N := Nᘁ ⊗ Mᘁ) (Equiv.prodComm M.ι N.ι)
        fun p ↦ rightDualTensorIso (M.X p.1) (N.X p.2)).hom := by
  refine ExactPairing.rightHom_ext (X := M ⊗ N) ?_
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ u
  rw [rightDualTensorIso_hom_whiskerRight_comp_apply, evaluation_rightDual_apply,
    tensor_evaluation_explicit, associator_hom_comp_apply, comp_apply]
  dsimp only
  have hsum :
      (∑ x : (Nᘁ ⊗ N).ι,
        (Nᘁ ◁ ((α_ Mᘁ M N).inv ≫ ε_ M Mᘁ ▷ N ≫ (λ_ N).hom)) (j, i, k, l) x ≫
          (ε_ N Nᘁ) x u) =
      (Nᘁ ◁ ((α_ Mᘁ M N).inv ≫ ε_ M Mᘁ ▷ N ≫ (λ_ N).hom)) (j, i, k, l) (j, l) ≫
        (ε_ N Nᘁ) (j, l) u := by
    refine Fintype.sum_eq_single (j, l) fun ⟨a, b⟩ hne ↦ ?_
    rw [whiskerLeft_apply, evaluation_rightDual_apply]
    dsimp only
    by_cases ha : j = a
    · subst ha
      by_cases hbl : b = l
      · subst hbl; exact (hne rfl).elim
      · by_cases hjb : j = b
        · subst hjb
          rw [id_rightDual_apply_self N j, associator_inv_comp_apply, comp_apply]
          have hinner :
              (∑ c : (𝟙_ (Mat_ C) ⊗ N).ι,
                (ε_ M Mᘁ ▷ N) ((i, k), l) c ≫ ((λ_ N).hom) c j) = 0 := by
            rw [Finset.sum_eq_zero]
            rintro ⟨v, w⟩ _
            rw [whiskerRight_apply]
            by_cases hlw : l = w
            · subst hlw
              have hlj : l ≠ j := fun h ↦ hbl h.symm
              have hlam : ((λ_ N).hom) (v, l) j = 0 := by
                have h := leftUnitor_hom_comp_apply N (𝟙 N) (v, l) j
                rw [Category.comp_id, id_apply_of_ne N l j hlj, Limits.comp_zero] at h
                exact h
              rw [hlam, Limits.comp_zero]
            · rw [id_apply_of_ne N l w hlw]
              simp
          rw [hinner, Limits.comp_zero]
          dsimp only [rightDual_X]
          rw [id_tensorHom, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
        · rw [id_rightDual_apply_of_ne N hjb]
          simp
    · rw [id_rightDual_apply_of_ne N ha]
      simp
  rw [hsum, whiskerLeft_apply, evaluation_rightDual_apply]
  dsimp only
  by_cases hjl : j = l
  · subst hjl
    by_cases hik : i = k
    · subst hik
      rw [id_rightDual_apply_self (M ⊗ N) (i, j), id_rightDual_apply_self N j,
        associator_inv_comp_apply, comp_apply]
      have hinner :
          (∑ c : (𝟙_ (Mat_ C) ⊗ N).ι,
            (ε_ M Mᘁ ▷ N) ((i, i), j) c ≫ ((λ_ N).hom) c j) =
          ε_ (M.X i) (M.X i)ᘁ ▷ N.X j ≫ (λ_ (N.X j)).hom := by
        have hsingle :
            (∑ c : (𝟙_ (Mat_ C) ⊗ N).ι,
              (ε_ M Mᘁ ▷ N) ((i, i), j) c ≫ ((λ_ N).hom) c j) =
            (ε_ M Mᘁ ▷ N) ((i, i), j) (default, j) ≫ ((λ_ N).hom) (default, j) j := by
          refine Fintype.sum_eq_single (default, j) fun ⟨v, w⟩ hne ↦ ?_
          rw [whiskerRight_apply]
          by_cases hjw : j = w
          · subst hjw
            exact (hne (by rw [Subsingleton.elim v default])).elim
          · rw [id_apply_of_ne N j w hjw]
            simp
        rw [hsingle, whiskerRight_apply, evaluation_rightDual_apply, id_rightDual_apply_self M i,
          id_apply_self N j]
        have hlam : ((λ_ N).hom) (default, j) j = (λ_ (N.X j)).hom := by
          have h := leftUnitor_hom_comp_apply N (𝟙 N) (default, j) j
          rw [Category.comp_id, id_apply_self N j, Category.comp_id] at h
          exact h
        rw [hlam]
        dsimp only [rightDual_X]
        rw [id_whiskerRight, Category.id_comp, tensorHom_id]
      rw [hinner]
      dsimp only [rightDual_X, tensorObj_X]
      rw [id_whiskerRight, Category.id_comp, id_tensorHom, id_whiskerRight, Category.id_comp]
      have heq := rightDualTensorIso_hom_whiskerRight_evaluation (M.X i) (N.X j)
      rw [tensor_evaluation_explicit] at heq
      simpa [Category.assoc] using heq.symm
    · have hne : ((i, j) : (M ⊗ N).ι) ≠ (k, j) := fun hp ↦ hik (Prod.mk.inj hp).1
      rw [id_rightDual_apply_of_ne (M ⊗ N) hne, id_rightDual_apply_self N j,
        associator_inv_comp_apply, comp_apply]
      have hinner :
          (∑ c : (𝟙_ (Mat_ C) ⊗ N).ι,
            (ε_ M Mᘁ ▷ N) ((i, k), j) c ≫ ((λ_ N).hom) c j) = 0 := by
        rw [Finset.sum_eq_zero]
        rintro ⟨v, w⟩ _
        rw [whiskerRight_apply, evaluation_rightDual_apply, id_rightDual_apply_of_ne M hik]
        simp
      rw [hinner, Limits.comp_zero]
      dsimp only [rightDual_X, tensorObj_X]
      rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, id_tensorHom,
        MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero,
        Limits.comp_zero]
  · have hne : ((i, j) : (M ⊗ N).ι) ≠ (k, l) := fun hp ↦ hjl (Prod.mk.inj hp).2
    rw [id_rightDual_apply_of_ne (M ⊗ N) hne, id_rightDual_apply_of_ne N hjl]
    simp

private lemma rightDualTensorIso_inv_eq (M N : Mat_ C) :
    (rightDualTensorIso M N).inv =
      (isoOfEquiv (M := (M ⊗ N)ᘁ) (N := Nᘁ ⊗ Mᘁ) (Equiv.prodComm M.ι N.ι)
        fun p ↦ rightDualTensorIso (M.X p.1) (N.X p.2)).inv := by
  apply Iso.inv_ext
  rw [rightDualTensorIso_hom_eq, Iso.hom_inv_id]

private lemma rightDualIso_unit_hom_whiskerRight_comp_apply (P : Mat_ C) {Q : Mat_ C}
    (g : 𝟙_ (Mat_ C) ⊗ P ⟶ Q) (p : ((𝟙_ (Mat_ C))ᘁ ⊗ P).ι) (k : Q.ι) :
    ((isoOfEquiv (M := (𝟙_ (Mat_ C))ᘁ) (N := 𝟙_ (Mat_ C)) (Equiv.refl PUnit)
        (fun _ ↦ rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
          exactPairingUnit)).hom ▷ P ≫ g) p k =
      ((rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
          exactPairingUnit).hom ▷ P.X p.2) ≫
        g (p.1, p.2) k :=
  isoOfEquiv_hom_whiskerRight_comp_apply (M₁ := (𝟙_ (Mat_ C))ᘁ) (M₂ := 𝟙_ (Mat_ C))
    (Equiv.refl PUnit) _ P g p k

private lemma rightDualIso_unit_hom_eq :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit).hom =
      (isoOfEquiv (M := (𝟙_ (Mat_ C))ᘁ) (N := 𝟙_ (Mat_ C)) (Equiv.refl PUnit) fun _ ↦
        rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  refine ExactPairing.rightHom_ext (X := 𝟙_ (Mat_ C)) ?_
  rw [rightDualIso_hom_whiskerRight_evaluation]
  ext ⟨a, b⟩ u
  dsimp only [rightDual_ι] at a
  obtain rfl := Subsingleton.elim a default
  obtain rfl := Subsingleton.elim b default
  obtain rfl := Subsingleton.elim u default
  have hev :
      (@ExactPairing.evaluation (Mat_ C) _ _ (𝟙_ (Mat_ C)) (𝟙_ (Mat_ C)) exactPairingUnit)
        (default, default) default =
      @ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit := by
    rw [TauCeti.ExactPairing.unit_evaluation, TauCeti.ExactPairing.unit_evaluation]
    have h :=
      rightUnitor_hom_comp_apply (𝟙_ (Mat_ C)) (𝟙 (𝟙_ (Mat_ C))) (default, default) default
    rw [Category.comp_id, id_apply_self, Category.comp_id] at h
    exact h
  have hL : (@ExactPairing.evaluation (Mat_ C) _ _ (𝟙_ (Mat_ C))
      ((RightRigidCategory.rightDual (𝟙_ (Mat_ C))).rightDual)
      (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact)
      ((default : PUnit), (default : PUnit)) default =
      @ExactPairing.evaluation C _ _ (𝟙_ C)
        ((RightRigidCategory.rightDual (𝟙_ C)).rightDual)
        (RightRigidCategory.rightDual (𝟙_ C)).exact := by
    rw [evaluation_rightDual_apply, id_rightDual_apply_self (𝟙_ (Mat_ C)) (default : PUnit)]
    simp
  have hR := rightDualIso_unit_hom_whiskerRight_comp_apply (𝟙_ (Mat_ C))
    (@ExactPairing.evaluation (Mat_ C) _ _ (𝟙_ (Mat_ C)) (𝟙_ (Mat_ C)) exactPairingUnit)
    ((default : PUnit), (default : PUnit)) default
  rw [hev] at hR
  exact hL.trans ((rightDualIso_hom_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).symm.trans hR.symm)

private lemma rightDualIso_unit_inv_eq :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit).inv =
      (isoOfEquiv (M := (𝟙_ (Mat_ C))ᘁ) (N := 𝟙_ (Mat_ C)) (Equiv.refl PUnit) fun _ ↦
        rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv := by
  apply Iso.inv_ext
  rw [rightDualIso_unit_hom_eq, Iso.hom_inv_id]

private lemma mapRightDualIso_embedding_hom_apply (X : C) (a : ((embedding C).obj Xᘁ).ι)
    (b : (((embedding C).obj X)ᘁ).ι) :
    ((embedding C).mapRightDualIso X).hom a b = 𝟙 Xᘁ := by
  rcases a with ⟨⟩
  rcases b with ⟨⟩
  refine @ExactPairing.rightHom_ext C _ _ X Xᘁ Xᘁ _ _ _ ?_
  have h := congrArg (fun φ : (embedding C).obj Xᘁ ⊗ (embedding C).obj X ⟶ 𝟙_ (Mat_ C) ↦
    φ (default, default) default)
    ((embedding C).mapRightDualIso_hom_whiskerRight_evaluation X)
  simp only [embedding_μ, embedding_η, comp_apply, tensorObj_ι, Fintype.sum_prod_type,
    Fintype.sum_unique, embeddingTensorIso_hom_apply, embeddingUnitIso_inv_apply,
    embedding_map_apply, whiskerRight_apply] at h
  let φ : Xᘁ ⟶ Xᘁ :=
    ((embedding C).mapRightDualIso X).hom (default : PUnit) (default : PUnit)
  have h1 :
      (∑ x : PUnit,
        (((embedding C).mapRightDualIso X).hom default x ⊗ₘ
          (𝟙 ((embedding C).obj X) : (embedding C).obj X ⟶ (embedding C).obj X)
            default default) ≫
          (ε_ ((embedding C).obj X) ((embedding C).obj X)ᘁ) (x, default) default) =
      (φ ⊗ₘ (𝟙 ((embedding C).obj X) : (embedding C).obj X ⟶ (embedding C).obj X)
          default default) ≫
        (ε_ ((embedding C).obj X) ((embedding C).obj X)ᘁ) (PUnit.unit, PUnit.unit) default :=
    Fintype.sum_unique _
  have hid0 : (𝟙 ((embedding C).obj X) : (embedding C).obj X ⟶ (embedding C).obj X)
      (default : PUnit) (default : PUnit) = 𝟙 X :=
    id_apply_self ((embedding C).obj X) (default : PUnit)
  have hev : (ε_ ((embedding C).obj X) ((embedding C).obj X)ᘁ) (PUnit.unit, PUnit.unit) default =
      ε_ X Xᘁ :=
    congrFun (congrFun (evaluation_rightDual_embedding_obj X) (PUnit.unit, PUnit.unit)) default
  have h' :
      (φ ⊗ₘ 𝟙 X) ≫ ε_ X Xᘁ = 𝟙 (Xᘁ ⊗ X) ≫ ε_ X Xᘁ ≫ 𝟙 (𝟙_ C) :=
    (congrArg₂ CategoryStruct.comp (congrArg (φ ⊗ₘ ·) hid0.symm) hev.symm).trans
      (h1.symm.trans h)
  rw [tensorHom_id, Category.id_comp, Category.comp_id] at h'
  rw [id_whiskerRight, Category.id_comp]
  exact h'

private lemma rightDualIso_unit_hom_apply :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit).hom
        (default : PUnit) (default : PUnit) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  have h := congrArg (fun f : (𝟙_ (Mat_ C))ᘁ ⟶ 𝟙_ (Mat_ C) ↦
    f (default : PUnit) (default : PUnit)) (rightDualIso_unit_hom_eq (C := C))
  exact h.trans (isoOfEquiv_hom_apply_self (M := (𝟙_ (Mat_ C))ᘁ) (N := 𝟙_ (Mat_ C))
    (Equiv.refl PUnit) _ (default : PUnit))

private lemma rightDualIso_unit_inv_apply :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit).inv
        (default : PUnit) (default : PUnit) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv := by
  have h := congrArg (fun f : 𝟙_ (Mat_ C) ⟶ (𝟙_ (Mat_ C))ᘁ ↦
    f (default : PUnit) (default : PUnit)) (rightDualIso_unit_inv_eq (C := C))
  exact h.trans (isoOfEquiv_inv_apply_self (M := (𝟙_ (Mat_ C))ᘁ) (N := 𝟙_ (Mat_ C))
    (Equiv.refl PUnit) _ (default : PUnit))

private lemma rightDualTensorIso_hom_apply_self (M N : Mat_ C) (i : M.ι) (j : N.ι) :
    (rightDualTensorIso M N).hom (i, j) (j, i) = (rightDualTensorIso (M.X i) (N.X j)).hom := by
  have h := congrArg
    (fun f : (M ⊗ N)ᘁ ⟶ (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C) ↦ f (i, j) (j, i))
    (rightDualTensorIso_hom_eq M N)
  exact h.trans (isoOfEquiv_hom_apply_self
    (M := (M ⊗ N)ᘁ) (N := (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C))
    (Equiv.prodComm M.ι N.ι) _ (i, j))

private lemma rightDualTensorIso_hom_apply_of_ne (M N : Mat_ C)
    {i : M.ι} {j : N.ι} {a : N.ι} {b : M.ι} (hne : (j, i) ≠ (a, b)) :
    (rightDualTensorIso M N).hom (i, j) (a, b) = 0 := by
  have h := congrArg
    (fun f : (M ⊗ N)ᘁ ⟶ (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C) ↦ f (i, j) (a, b))
    (rightDualTensorIso_hom_eq M N)
  exact h.trans ((isoOfEquiv_hom_apply
    (M := (M ⊗ N)ᘁ) (N := (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C))
    (Equiv.prodComm M.ι N.ι) _ (i, j) (a, b)).trans (dite_eq_right hne))

private lemma rightDualTensorIso_inv_apply_self (M N : Mat_ C) (i : M.ι) (j : N.ι) :
    (rightDualTensorIso M N).inv (j, i) (i, j) = (rightDualTensorIso (M.X i) (N.X j)).inv := by
  have h := congrArg
    (fun f : (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C) ⟶ (M ⊗ N)ᘁ ↦ f (j, i) (i, j))
    (rightDualTensorIso_inv_eq M N)
  exact h.trans (isoOfEquiv_inv_apply_self
    (M := (M ⊗ N)ᘁ) (N := (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C))
    (Equiv.prodComm M.ι N.ι) _ (i, j))

private lemma rightDualTensorIso_inv_apply_of_ne (M N : Mat_ C)
    {a : N.ι} {b : M.ι} {i : M.ι} {j : N.ι} (hne : (j, i) ≠ (a, b)) :
    (rightDualTensorIso M N).inv (a, b) (i, j) = 0 := by
  have h := congrArg
    (fun f : (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C) ⟶ (M ⊗ N)ᘁ ↦ f (a, b) (i, j))
    (rightDualTensorIso_inv_eq M N)
  exact h.trans ((isoOfEquiv_inv_apply
    (M := (M ⊗ N)ᘁ) (N := (Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C))
    (Equiv.prodComm M.ι N.ι) _ (a, b) (i, j)).trans (dite_eq_right hne))

variable [PivotalCategory C]

/-- Diagonal component pivotal isomorphism on `Mat_ C`. -/
noncomputable def matPivotalIso (M : Mat_ C) : M ≅ (Mᘁ : Mat_ C)ᘁ :=
  isoOfEquiv (M := M) (N := (Mᘁ : Mat_ C)ᘁ) (Equiv.refl M.ι) fun i ↦ pivotalIsoApp (M.X i)

private lemma matPivotalIso_hom_apply_self (M : Mat_ C) (i : M.ι) :
    (matPivotalIso M).hom i i = (pivotalIsoApp (M.X i)).hom :=
  isoOfEquiv_hom_apply_self (M := M) (N := (Mᘁ : Mat_ C)ᘁ) (Equiv.refl M.ι)
    (fun j ↦ pivotalIsoApp (M.X j)) i

private lemma matPivotalIso_hom_apply_of_ne (M : Mat_ C) {i j : M.ι} (h : i ≠ j) :
    (matPivotalIso M).hom i j = 0 :=
  (isoOfEquiv_hom_apply (M := M) (N := (Mᘁ : Mat_ C)ᘁ) (Equiv.refl M.ι)
    (fun k ↦ pivotalIsoApp (M.X k)) i j).trans (dite_eq_right h)

private lemma matPivotalIso_inv_apply_self (M : Mat_ C) (i : M.ι) :
    (matPivotalIso M).inv i i = (pivotalIsoApp (M.X i)).inv :=
  isoOfEquiv_inv_apply_self (M := M) (N := (Mᘁ : Mat_ C)ᘁ) (Equiv.refl M.ι)
    (fun j ↦ pivotalIsoApp (M.X j)) i

private lemma matPivotalIso_inv_apply_of_ne (M : Mat_ C) {i j : M.ι} (h : i ≠ j) :
    (matPivotalIso M).inv i j = 0 :=
  (isoOfEquiv_inv_apply (M := M) (N := (Mᘁ : Mat_ C)ᘁ) (Equiv.refl M.ι)
    (fun k ↦ pivotalIsoApp (M.X k)) i j).trans (dite_eq_right (Ne.symm h))

private lemma pivotal_hom_comp_apply (M : Mat_ C) {Q : Mat_ C} (g : (Mᘁ : Mat_ C)ᘁ ⟶ Q)
    (i : M.ι) (k : Q.ι) :
    ((matPivotalIso M).hom ≫ g) i k = (pivotalIsoApp (M.X i)).hom ≫ g i k :=
  isoOfEquiv_hom_comp_apply (M := M) (N := (Mᘁ : Mat_ C)ᘁ) (Equiv.refl M.ι) _ g i k

private lemma comp_pivotal_hom_apply (N : Mat_ C) {P : Mat_ C} (f : P ⟶ N)
    (k : P.ι) (j : N.ι) :
    (f ≫ (matPivotalIso N).hom) k j = f k j ≫ (pivotalIsoApp (N.X j)).hom := by
  unfold matPivotalIso
  have h := comp_isoOfEquiv_hom_apply (M := N) (N := (Nᘁ : Mat_ C)ᘁ) (Equiv.refl N.ι)
    (fun i ↦ pivotalIsoApp (N.X i)) f k j
  simpa [eqToHom_refl] using h

private lemma pivotal_hom_whiskerRight_comp_apply (M P : Mat_ C) {Q : Mat_ C}
    (g : (Mᘁ : Mat_ C)ᘁ ⊗ P ⟶ Q) (p : (M ⊗ P).ι) (k : Q.ι) :
    ((matPivotalIso M).hom ▷ P ≫ g) p k =
      ((pivotalIsoApp (M.X p.1)).hom ▷ P.X p.2) ≫ g p k :=
  isoOfEquiv_hom_whiskerRight_comp_apply (M₁ := M) (M₂ := (Mᘁ : Mat_ C)ᘁ)
    (Equiv.refl M.ι) _ P g p k

/-- Natural pivotal isomorphism on `Mat_ C`. -/
noncomputable def matPivotalNatIso : 𝟭 (Mat_ C) ≅ doubleRightDualFunctor (Mat_ C) :=
  NatIso.ofComponents (fun M ↦ matPivotalIso M) fun {M N} f ↦ by
    rw [Functor.id_map, doubleRightDualFunctor_map]
    change (f ≫ (matPivotalIso N).hom : M ⟶ (Nᘁ : Mat_ C)ᘁ) =
      (matPivotalIso M).hom ≫
        ((fᘁ : Nᘁ ⟶ Mᘁ)ᘁ : (Mᘁ : Mat_ C)ᘁ ⟶ (Nᘁ : Mat_ C)ᘁ)
    ext i j
    rw [comp_pivotal_hom_apply, pivotal_hom_comp_apply, rightAdjointMate_apply,
      rightAdjointMate_apply]
    exact pivotalIsoApp_hom_naturality (f i j)

/-- The pivotal structure on `Mat_ C` acts diagonally by the pivotal isomorphism of `C`. -/
noncomputable instance instPivotalCategory : PivotalCategory (Mat_ C) where
  pivotalIso := matPivotalNatIso
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
          doubleRightDualFunctor_ε_eq_rightAdjointMate]
        change (matPivotalIso (𝟙_ (Mat_ C))).hom =
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact
              exactPairingUnit).inv ≫
            (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact
              exactPairingUnit).homᘁ
        ext a b
        dsimp only [rightDual_ι] at b
        obtain rfl := Subsingleton.elim a default
        obtain rfl := Subsingleton.elim b default
        rw [matPivotalIso_hom_apply_self, comp_apply]
        refine Eq.trans ?_ (Fintype.sum_eq_single (default : PUnit) fun x hx ↦
          (hx (Subsingleton.elim x default)).elim).symm
        rw [rightDualIso_unit_inv_apply, rightAdjointMate_apply, rightDualIso_unit_hom_apply]
        exact (pivotalIsoApp_unit_hom (C := C)).trans
          (doubleRightDualFunctor_ε_eq_rightAdjointMate (C := C))
      tensor M N := by
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp, doubleRightDualFunctor_μ]
        change (matPivotalIso (M ⊗ N)).hom =
          ((matPivotalIso M).hom ⊗ₘ (matPivotalIso N).hom) ≫
            (rightDualTensorIso (Nᘁ : Mat_ C) (Mᘁ : Mat_ C)).inv ≫
              (rightDualTensorIso M N).homᘁ
        ext ⟨i, j⟩ ⟨k, l⟩
        rw [comp_apply]
        refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
        refine Eq.trans ?_ (Fintype.sum_eq_single i fun a ha ↦ ?_).symm
        · refine Eq.trans ?_ (Fintype.sum_eq_single j fun b hb ↦ ?_).symm
          · rw [tensorHom_apply, matPivotalIso_hom_apply_self, matPivotalIso_hom_apply_self,
              comp_apply]
            have hsum :
                (∑ x : ((Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C)).ι,
                  (rightDualTensorIso (Nᘁ : Mat_ C) (Mᘁ : Mat_ C)).inv (i, j) x ≫
                    ((rightDualTensorIso M N).homᘁ) x (k, l)) =
                (rightDualTensorIso (Nᘁ : Mat_ C) (Mᘁ : Mat_ C)).inv (i, j) (j, i) ≫
                  ((rightDualTensorIso M N).homᘁ) (j, i) (k, l) := by
              refine Fintype.sum_eq_single (j, i) fun ⟨a, b⟩ hne ↦ ?_
              have hne' : ((b, a) : (((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗
                  ((Nᘁ : Mat_ C)ᘁ : Mat_ C)).ι) ≠ (i, j) := by
                intro h
                exact hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
              rw [rightDualTensorIso_inv_apply_of_ne (Nᘁ : Mat_ C) (Mᘁ : Mat_ C) hne',
                Limits.zero_comp]
            refine Eq.trans ?_ (congrArg
              (((pivotalIsoApp (M.X i)).hom ⊗ₘ (pivotalIsoApp (N.X j)).hom) ≫ ·) hsum).symm
            rw [rightDualTensorIso_inv_apply_self (Nᘁ : Mat_ C) (Mᘁ : Mat_ C) j i,
              rightAdjointMate_apply]
            by_cases hik : i = k
            · subst hik
              by_cases hjl : j = l
              · subst hjl
                rw [matPivotalIso_hom_apply_self, rightDualTensorIso_hom_apply_self M N i j]
                exact (pivotalIsoApp_tensor_hom (M.X i) (N.X j)).trans
                  (by rw [doubleRightDualFunctor_μ]; rfl)
              · have hne1 : ((i, j) : (M ⊗ N).ι) ≠ (i, l) := fun h ↦ hjl (Prod.mk.inj h).2
                have hne2 : ((l, i) : ((Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C)).ι) ≠ (j, i) :=
                  fun h ↦ hjl (Prod.mk.inj h).1.symm
                rw [matPivotalIso_hom_apply_of_ne (M ⊗ N) hne1,
                  rightDualTensorIso_hom_apply_of_ne M N hne2, rightAdjointMate_zero,
                  Limits.comp_zero, Limits.comp_zero]
            · have hne1 : ((i, j) : (M ⊗ N).ι) ≠ (k, l) := fun h ↦ hik (Prod.mk.inj h).1
              have hne2 : ((l, k) : ((Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C)).ι) ≠ (j, i) :=
                fun h ↦ hik (Prod.mk.inj h).2.symm
              rw [matPivotalIso_hom_apply_of_ne (M ⊗ N) hne1,
                rightDualTensorIso_hom_apply_of_ne M N hne2, rightAdjointMate_zero,
                Limits.comp_zero, Limits.comp_zero]
          · rw [tensorHom_apply, matPivotalIso_hom_apply_of_ne N (Ne.symm hb)]
            simp
        · rw [Finset.sum_eq_zero]
          intro b _
          rw [tensorHom_apply, matPivotalIso_hom_apply_of_ne M (Ne.symm ha)]
          simp }

lemma pivotalIsoApp_hom_eq (M : Mat_ C) :
    (pivotalIsoApp M).hom = (matPivotalIso M).hom := by
  rw [← pivotalIso_hom_app]; rfl

lemma pivotalIsoApp_inv_eq (M : Mat_ C) :
    (pivotalIsoApp M).inv = (matPivotalIso M).inv := by
  rw [← pivotalIso_inv_app]; rfl

/-- The right trace in `Mat_ C` is the sum of the right traces of the diagonal entries. -/
theorem rightTrace_apply {M : Mat_ C} (f : M ⟶ M) (u v : (𝟙_ (Mat_ C)).ι) :
    (rightTrace f) u v = ∑ i : M.ι, rightTrace (f i i) := by
  rw [rightTrace_eq_pivotalIsoApp, pivotalIsoApp_hom_eq, comp_apply]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (Fintype.sum_eq_single i fun j hj ↦ ?_).trans ?_
  · rw [coevaluation_rightDual_apply, id_rightDual_apply_of_ne M (Ne.symm hj)]
    simp
  · rw [coevaluation_rightDual_apply, id_rightDual_apply_self M i, whiskerLeft_id,
      Category.comp_id, rightTrace_eq_pivotalIsoApp]
    congr 1
    rw [comp_apply]
    refine (Fintype.sum_eq_single (i, i) fun ⟨a, b⟩ hne ↦ ?_).trans ?_
    · rw [whiskerRight_apply]
      by_cases hb : i = b
      · subst hb
        have hai : a ≠ i := fun h ↦ hne (by subst h; rfl)
        rw [pivotal_hom_whiskerRight_comp_apply, evaluation_rightDual_apply,
          id_rightDual_apply_of_ne Mᘁ hai]
        simp
      · rw [id_rightDual_apply_of_ne M hb]
        simp
    · simp only [whiskerRight_apply, id_rightDual_apply_self M i,
        pivotal_hom_whiskerRight_comp_apply, evaluation_rightDual_apply,
        id_rightDual_apply_self Mᘁ i, rightDual_X, tensorHom_id, id_whiskerRight,
        Category.id_comp]

/-- The left trace in `Mat_ C` is the sum of the left traces of the diagonal entries. -/
theorem leftTrace_apply {M : Mat_ C} (f : M ⟶ M) (u v : (𝟙_ (Mat_ C)).ι) :
    (leftTrace f) u v = ∑ i : M.ι, leftTrace (f i i) := by
  rw [leftTrace_eq_pivotalIsoApp, pivotalIsoApp_inv_eq, comp_apply]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (Fintype.sum_eq_single i fun j hj ↦ ?_).trans ?_
  · rw [coevaluation_rightDual_apply, id_rightDual_apply_of_ne Mᘁ (Ne.symm hj)]
    simp
  · rw [coevaluation_rightDual_apply, id_rightDual_apply_self Mᘁ i, whiskerLeft_id,
      Category.comp_id, leftTrace_eq_pivotalIsoApp]
    congr 1
    rw [comp_apply]
    refine (Fintype.sum_eq_single (i, i) fun ⟨a, b⟩ hne ↦ ?_).trans ?_
    · rw [whiskerLeft_apply]
      by_cases ha : i = a
      · subst ha
        have hbi : i ≠ b := fun h ↦ hne (by subst h; rfl)
        rw [matPivotalIso_inv_apply_of_ne M hbi]
        simp
      · rw [id_rightDual_apply_of_ne M ha]
        simp
    · simp only [whiskerLeft_apply, id_rightDual_apply_self M i,
        matPivotalIso_inv_apply_self M i, rightDual_X, id_tensorHom]
      congr 1
      rw [comp_apply]
      refine (Fintype.sum_eq_single (i, i) fun ⟨c, d⟩ hne ↦ ?_).trans ?_
      · rw [whiskerLeft_apply, evaluation_rightDual_apply]
        by_cases hc : i = c
        · subst hc
          have hdi : i ≠ d := fun h ↦ hne (by subst h; rfl)
          rw [id_rightDual_apply_of_ne M hdi]
          simp
        · rw [id_rightDual_apply_of_ne M hc]
          simp
      · simp only [whiskerLeft_apply, id_rightDual_apply_self M i,
          evaluation_rightDual_apply, rightDual_X, id_tensorHom, id_whiskerRight,
          Category.id_comp]

/-- `Mat_ C` is spherical whenever `C` is. -/
instance instSphericalCategory [SphericalCategory C] : SphericalCategory (Mat_ C) where
  leftTrace_eq_rightTrace {M} f := by
    ext u v
    rw [leftTrace_apply, rightTrace_apply]
    exact Finset.sum_congr rfl fun i _ ↦ SphericalCategory.leftTrace_eq_rightTrace (f i i)

/-- `Mat_.embedding C` is a pivotal functor. -/
instance instEmbeddingIsPivotal : (embedding C).IsPivotal :=
  Functor.IsPivotal.mk' fun X ↦ by
    ext a b
    dsimp only [rightDual_ι] at b
    obtain rfl := Subsingleton.elim a default
    obtain rfl := Subsingleton.elim b default
    let Y : C := Xᘁ
    let Z : C := Yᘁ
    let EX : Mat_ C := (embedding C).obj X
    let EX1 : Mat_ C := EXᘁ
    let EX2 : Mat_ C := EX1ᘁ
    let EY1 : Mat_ C := ((embedding C).obj Y)ᘁ
    let u : PUnit := default
    have hL :
        (((embedding C).map (pivotalIsoApp X).hom ≫
          ((embedding C).mapRightDualIso Y).hom) u u : X ⟶ Z) = (pivotalIsoApp X).hom := by
      refine (comp_apply _ _ _ _).trans ?_
      refine (Fintype.sum_eq_single u fun x hx ↦
        (hx (Subsingleton.elim x u)).elim).trans ?_
      exact (congrArg₂ CategoryStruct.comp
        (embedding_map_apply (pivotalIsoApp X).hom u u)
        (mapRightDualIso_embedding_hom_apply Y u u)).trans (Category.comp_id _)
    have hR :
        (((pivotalIsoApp EX).hom ≫
          (((embedding C).mapRightDualIso X).hom)ᘁ) u u : X ⟶ Z) = (pivotalIsoApp X).hom := by
      refine (comp_apply _ _ _ _).trans ?_
      refine (Fintype.sum_eq_single u fun x hx ↦
        (hx (Subsingleton.elim x u)).elim).trans ?_
      have h1 : ((pivotalIsoApp EX).hom u u : X ⟶ Z) = (pivotalIsoApp X).hom := by
        rw [pivotalIsoApp_hom_eq]
        exact matPivotalIso_hom_apply_self EX u
      have h2 :
          (((((embedding C).mapRightDualIso X).hom)ᘁ : EX2 ⟶ EY1) u u : Z ⟶ Z) = 𝟙 Z := by
        refine (rightAdjointMate_apply ((embedding C).mapRightDualIso X).hom u u).trans ?_
        have hm : ((embedding C).mapRightDualIso X).hom u u = 𝟙 Y :=
          mapRightDualIso_embedding_hom_apply X u u
        exact (congrArg (fun g : Y ⟶ Y ↦ (gᘁ : Z ⟶ Z)) hm).trans rightAdjointMate_id
      exact (congrArg₂ CategoryStruct.comp h1 h2).trans (Category.comp_id _)
    exact hL.trans hR.symm

/-- Induced balanced twists commute with `Mat_.embedding C`. -/
theorem embedding_map_twist [BraidedCategory C] (X : C) :
    (embedding C).map ((balancedOfBraidedPivotal C).twist.hom.app X) =
      (balancedOfBraidedPivotal (Mat_ C)).twist.hom.app ((embedding C).obj X) :=
  ((embedding C).map_balancedOfBraidedPivotal_twist_iff X).mpr
    ((embedding C).map_pivotalIsoApp_hom_comp_mapRightDualIso_hom X)

end Pivotal

end CategoryTheory.Mat_

/-! ### 3. Idempotent Completion `Karoubi C`: Monoidal-Linear, Braided, Pivotal, and Spherical -/

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `Karoubi C` is monoidal `R`-linear whenever `C` is. -/
instance instMonoidalLinear (R : Type*) [Semiring R] [Preadditive C] [MonoidalPreadditive C]
    [Linear R C] [MonoidalLinear R C] : MonoidalLinear R (Karoubi C) where
  whiskerLeft_smul P Q₁ Q₂ a f := by
    ext
    simp only [whiskerLeft_f, smul_f, tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]
  smul_whiskerRight a P₁ P₂ f Q := by
    ext
    simp only [whiskerRight_f, smul_f, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp]

section Braided

variable [BraidedCategory C]

/-- The braiding on `Karoubi C` is the braiding of `C` cut down by the idempotents. -/
instance instBraidedCategory : BraidedCategory (Karoubi C) where
  braiding P Q :=
    { hom :=
        { f := (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom
          comm := by
            simp only [tensorObj_p, Category.assoc, ← braiding_naturality,
              tensorHom_comp_tensorHom_assoc, P.idem, Q.idem] }
      inv :=
        { f := (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv
          comm := by
            simp only [tensorObj_p, Category.assoc, ← braiding_inv_naturality,
              tensorHom_comp_tensorHom_assoc, P.idem, Q.idem] }
      hom_inv_id := by
        ext
        simp only [comp_f, Category.assoc, ← braiding_naturality_assoc,
          tensorHom_comp_tensorHom, P.idem, Q.idem, Iso.hom_inv_id, Category.comp_id]
        rfl
      inv_hom_id := by
        ext
        simp only [comp_f, Category.assoc, ← braiding_inv_naturality_assoc,
          tensorHom_comp_tensorHom, P.idem, Q.idem, Iso.inv_hom_id, Category.comp_id]
        rfl }
  braiding_naturality_right P Q₁ Q₂ f := by
    ext
    simp only [comp_f, whiskerLeft_f, whiskerRight_f, Category.assoc, ← braiding_naturality,
      tensorHom_comp_tensorHom_assoc, P.idem, Karoubi.p_comp, Karoubi.comp_p]
  braiding_naturality_left f Q := by
    ext
    simp only [comp_f, whiskerLeft_f, whiskerRight_f, Category.assoc, ← braiding_naturality,
      tensorHom_comp_tensorHom_assoc, Q.idem, Karoubi.p_comp, Karoubi.comp_p]
  hexagon_forward P Q R := by
    ext
    dsimp
    simp only [Category.assoc, associator_naturality_assoc, braiding_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Karoubi.idem]
    rw [braiding_naturality (P.p) (Q.p), ← whiskerRight_comp_tensorHom_assoc,
      associator_naturality_assoc]
    simp only [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Karoubi.idem]
    rw [braiding_naturality (P.p) (R.p), ← whiskerLeft_comp_tensorHom,
      BraidedCategory.hexagon_forward_assoc]
  hexagon_reverse P Q R := by
    ext
    dsimp
    simp only [Category.assoc, associator_inv_naturality_assoc, braiding_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Karoubi.idem]
    rw [braiding_naturality (Q.p) (R.p), ← whiskerLeft_comp_tensorHom_assoc,
      associator_inv_naturality_assoc]
    simp only [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Karoubi.idem]
    rw [braiding_naturality (P.p) (R.p), ← whiskerRight_comp_tensorHom,
      BraidedCategory.hexagon_reverse_assoc]

@[simp]
theorem braiding_hom_f (P Q : Karoubi C) :
    (β_ P Q).hom.f = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom := rfl

@[simp]
theorem braiding_inv_f (P Q : Karoubi C) :
    (β_ P Q).inv.f = (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv := rfl

/-- `toKaroubi C` is a braided functor. -/
instance instToKaroubiBraided : (toKaroubi C).Braided where
  braided X Y := by
    ext
    simp

end Braided

section Pivotal

variable [RigidCategory C]

private lemma tensor_evaluation_f (P Q : Karoubi C) :
    (ε_ (P ⊗ Q) (Qᘁ ⊗ Pᘁ)).f =
      (Q.pᘁ ⊗ₘ P.pᘁ) ▷ (P.X ⊗ Q.X) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) := by
  rw [Mat_.tensor_evaluation_explicit]
  simp only [comp_f, associator_hom_f, associator_inv_f, whiskerLeft_f, whiskerRight_f,
    leftUnitor_hom_f, exactPairing_evaluation_f, rightDual_X, rightDual_p, tensorObj_X,
    tensorObj_p, Category.assoc]
  have hinner :
      (α_ P.Xᘁ P.X Q.X).inv ≫ ((P.pᘁ ⊗ₘ P.p) ⊗ₘ Q.p) ≫
        ((P.Xᘁ ◁ P.p ≫ ε_ P.X P.Xᘁ) ⊗ₘ Q.p) ≫ (λ_ Q.X).hom ≫ Q.p =
      (P.pᘁ ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ (α_ P.Xᘁ P.X Q.X).inv ≫ ε_ P.X P.Xᘁ ▷ Q.X ≫
        (λ_ Q.X).hom := by
    rw [tensorHom_comp_tensorHom_assoc, Q.idem]
    have hP :
        (P.pᘁ ⊗ₘ P.p) ≫ P.Xᘁ ◁ P.p ≫ ε_ P.X P.Xᘁ =
          (P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ := by
      rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, P.idem, Category.assoc]
    rw [hP]
    have hfac : ((P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ) ⊗ₘ Q.p =
        ((P.pᘁ ⊗ₘ P.p) ⊗ₘ Q.p) ≫ ε_ P.X P.Xᘁ ▷ Q.X := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hfac, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Q.idem,
      ← associator_inv_naturality_assoc]
  rw [hinner]
  have hL : Q.pᘁ ⊗ₘ ((P.pᘁ ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ (α_ P.Xᘁ P.X Q.X).inv ≫
        ε_ P.X P.Xᘁ ▷ Q.X ≫ (λ_ Q.X).hom) =
      (Q.pᘁ ⊗ₘ (P.pᘁ ⊗ₘ (P.p ⊗ₘ Q.p))) ≫
        Q.Xᘁ ◁ ((α_ P.Xᘁ P.X Q.X).inv ≫ ε_ P.X P.Xᘁ ▷ Q.X ≫ (λ_ Q.X).hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [hL]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    ← comp_rightAdjointMate, P.idem, Q.idem]
  rw [← associator_naturality_assoc]
  have hQ : Q.Xᘁ ◁ Q.p ≫ ε_ Q.X Q.Xᘁ = Q.pᘁ ▷ Q.X ≫ ε_ Q.X Q.Xᘁ :=
    (rightAdjointMate_comp_evaluation Q.p).symm
  rw [hQ, whisker_exchange_assoc]
  have hpull :
      (((Q.pᘁ ⊗ₘ P.pᘁ) ⊗ₘ (P.p ⊗ₘ Q.p)) ≫
          (α_ Q.Xᘁ P.Xᘁ (P.X ⊗ Q.X)).hom) ≫
        Q.pᘁ ▷ (P.Xᘁ ⊗ (P.X ⊗ Q.X)) =
      ((Q.pᘁ ⊗ₘ P.pᘁ) ⊗ₘ (P.p ⊗ₘ Q.p)) ≫
        (α_ Q.Xᘁ P.Xᘁ (P.X ⊗ Q.X)).hom := by
    rw [Category.assoc, ← associator_naturality_left, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
      Q.idem, Category.comp_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, hpull, Category.assoc,
    ← Mat_.tensor_evaluation_explicit, tensorHom_def, Category.assoc]
  have hmate : (Q.Xᘁ ⊗ P.Xᘁ) ◁ (P.p ⊗ₘ Q.p) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) =
      (Q.pᘁ ⊗ₘ P.pᘁ) ▷ (P.X ⊗ Q.X) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) := by
    have hev : ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) =
        (rightDualTensorIso P.X Q.X).inv ▷ (P.X ⊗ Q.X) ≫
          ε_ (P.X ⊗ Q.X) (P.X ⊗ Q.X)ᘁ := by
      rw [← rightDualTensorIso_hom_whiskerRight_evaluation, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    calc
      (Q.Xᘁ ⊗ P.Xᘁ) ◁ (P.p ⊗ₘ Q.p) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ)
          = (Q.Xᘁ ⊗ P.Xᘁ) ◁ (P.p ⊗ₘ Q.p) ≫
              (rightDualTensorIso P.X Q.X).inv ▷ (P.X ⊗ Q.X) ≫
              ε_ (P.X ⊗ Q.X) (P.X ⊗ Q.X)ᘁ := by rw [hev]
      _ = (rightDualTensorIso P.X Q.X).inv ▷ (P.X ⊗ Q.X) ≫
            ((P.p ⊗ₘ Q.p)ᘁ ▷ (P.X ⊗ Q.X)) ≫ ε_ (P.X ⊗ Q.X) (P.X ⊗ Q.X)ᘁ := by
        rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation (P.p ⊗ₘ Q.p)]
      _ = ((rightDualTensorIso P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p)ᘁ ≫
            (rightDualTensorIso P.X Q.X).hom) ▷ (P.X ⊗ Q.X) ≫
            ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) := by
        rw [← rightDualTensorIso_hom_whiskerRight_evaluation, ← comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc, Category.assoc]
      _ = (Q.pᘁ ⊗ₘ P.pᘁ) ▷ (P.X ⊗ Q.X) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) := by
        rw [rightDualTensorIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [hmate, ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
    ← comp_rightAdjointMate, P.idem, Q.idem]

private lemma rightDualTensorIso_hom_f (P Q : Karoubi C) :
    (rightDualTensorIso P Q).hom.f =
      (P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom := by
  let g : (P ⊗ Q)ᘁ ⟶ Qᘁ ⊗ Pᘁ :=
    { f := (P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom
      comm := by
        simp only [rightDual_p, tensorObj_p, Category.assoc,
          ← rightDualTensorIso_hom_naturality]
        rw [← comp_rightAdjointMate_assoc, tensorHom_comp_tensorHom, P.idem, Q.idem,
          ← comp_rightAdjointMate_assoc, tensorHom_comp_tensorHom, P.idem, Q.idem] }
  suffices h : (rightDualTensorIso P Q).hom = g by rw [h]
  refine ExactPairing.rightHom_ext (X := P ⊗ Q) ?_
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  ext
  simp only [comp_f, whiskerRight_f, tensor_evaluation_f, exactPairing_evaluation_f,
    rightDual_X, tensorObj_X, tensorObj_p, g]
  have hR : ((P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom) ⊗ₘ (P.p ⊗ₘ Q.p) =
      ((P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom) ▷ (P.X ⊗ Q.X) ≫
        (Q.Xᘁ ⊗ P.Xᘁ) ◁ (P.p ⊗ₘ Q.p) := tensorHom_def _ _
  rw [hR, Category.assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc ((P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom),
    Category.assoc, ← rightDualTensorIso_hom_naturality,
    ← comp_rightAdjointMate_assoc, tensorHom_comp_tensorHom, P.idem, Q.idem,
    comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    rightDualTensorIso_hom_whiskerRight_evaluation,
    ← rightAdjointMate_comp_evaluation (P.p ⊗ₘ Q.p), ← comp_whiskerRight_assoc,
    ← comp_rightAdjointMate, tensorHom_comp_tensorHom, P.idem, Q.idem]

private lemma rightDualTensorIso_inv_f (P Q : Karoubi C) :
    (rightDualTensorIso P Q).inv.f =
      (Q.pᘁ ⊗ₘ P.pᘁ) ≫ (rightDualTensorIso P.X Q.X).inv := by
  let g : Qᘁ ⊗ Pᘁ ⟶ (P ⊗ Q)ᘁ :=
    { f := (Q.pᘁ ⊗ₘ P.pᘁ) ≫ (rightDualTensorIso P.X Q.X).inv
      comm := by
        simp only [rightDual_p, tensorObj_p, Category.assoc]
        have hnat := rightDualTensorIso_hom_naturality P.p Q.p
        have hinv : (rightDualTensorIso P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p)ᘁ =
            (Q.pᘁ ⊗ₘ P.pᘁ) ≫ (rightDualTensorIso P.X Q.X).inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        rw [hinv, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
        simp only [← comp_rightAdjointMate, P.idem, Q.idem] }
  suffices h : (rightDualTensorIso P Q).inv = g by rw [h]
  apply Iso.inv_ext
  ext
  simp only [comp_f, rightDualTensorIso_hom_f, g]
  rw [Category.assoc, ← rightDualTensorIso_hom_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id, ← comp_rightAdjointMate, tensorHom_comp_tensorHom, P.idem, Q.idem]
  rfl

private lemma rightDualIso_unit_hom_f :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact
        exactPairingUnit).hom.f =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  let g : (𝟙_ (Karoubi C))ᘁ ⟶ 𝟙_ (Karoubi C) :=
    { f := (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom
      comm := by
        simp [rightDual_p, tensorUnit_p] }
  suffices h : (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact
      exactPairingUnit).hom = g by rw [h]
  refine ExactPairing.rightHom_ext (X := 𝟙_ (Karoubi C)) ?_
  rw [rightDualIso_hom_whiskerRight_evaluation]
  ext
  simp only [comp_f, whiskerRight_f, exactPairing_evaluation_f, tensorUnit_X, tensorUnit_p,
    rightDual_X, g]
  have hev :
      (@ExactPairing.evaluation (Karoubi C) _ _ (𝟙_ (Karoubi C)) (𝟙_ (Karoubi C))
        exactPairingUnit).f =
      @ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit := by
    simp only [TauCeti.ExactPairing.unit_evaluation, rightUnitor_hom_f, tensorUnit_X, tensorUnit_p,
      Category.comp_id]
  rw [hev, tensorHom_id, whiskerLeft_id, Category.id_comp]
  exact (rightDualIso_hom_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).symm

private lemma rightDualIso_unit_inv_f :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact
        exactPairingUnit).inv.f =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv := by
  have h := congrArg Hom.f
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact
      exactPairingUnit).inv_hom_id
  simp only [comp_f, rightDualIso_unit_hom_f] at h
  exact (Iso.comp_hom_eq_id _).1 h

private lemma mapRightDualIso_toKaroubi_hom_f (X : C) :
    ((toKaroubi C).mapRightDualIso X).hom.f = 𝟙 Xᘁ := by
  refine @ExactPairing.rightHom_ext C _ _ X Xᘁ Xᘁ _ _ _ ?_
  have h := congrArg Hom.f ((toKaroubi C).mapRightDualIso_hom_whiskerRight_evaluation X)
  simpa [Functor.mapExactPairing_evaluation] using h

variable [PivotalCategory C]

/-- Component pivotal isomorphism on `Karoubi C`. -/
noncomputable def karoubiPivotalIso (P : Karoubi C) :
    P ≅ (Pᘁ : Karoubi C)ᘁ where
  hom :=
    { f := (P.p ≫ (pivotalIsoApp P.X).hom : P.X ⟶ (P.Xᘁ : C)ᘁ)
      comm := by
        change P.p ≫ (P.p ≫ (pivotalIsoApp P.X).hom) ≫ P.pᘁᘁ =
          P.p ≫ (pivotalIsoApp P.X).hom
        rw [Category.assoc, ← pivotalIsoApp_hom_naturality, ← Category.assoc, P.idem,
          ← Category.assoc, P.idem] }
  inv :=
    { f := ((pivotalIsoApp P.X).inv ≫ P.p : (P.Xᘁ : C)ᘁ ⟶ P.X)
      comm := by
        change P.pᘁᘁ ≫ ((pivotalIsoApp P.X).inv ≫ P.p) ≫ P.p =
          (pivotalIsoApp P.X).inv ≫ P.p
        rw [Category.assoc, P.idem, pivotalIsoApp_inv_naturality_assoc, P.idem] }
  hom_inv_id := by
    ext
    change (P.p ≫ (pivotalIsoApp P.X).hom) ≫ (pivotalIsoApp P.X).inv ≫ P.p = P.p
    simp
  inv_hom_id := by
    ext
    change ((pivotalIsoApp P.X).inv ≫ P.p) ≫ P.p ≫ (pivotalIsoApp P.X).hom = P.pᘁᘁ
    rw [Category.assoc, ← Category.assoc P.p, P.idem, ← pivotalIsoApp_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]

private lemma karoubiPivotalIso_hom_f (P : Karoubi C) :
    (karoubiPivotalIso P).hom.f = P.p ≫ (pivotalIsoApp P.X).hom := rfl

private lemma karoubiPivotalIso_inv_f (P : Karoubi C) :
    (karoubiPivotalIso P).inv.f = (pivotalIsoApp P.X).inv ≫ P.p := rfl

/-- Natural pivotal isomorphism on `Karoubi C`. -/
noncomputable def karoubiPivotalNatIso : 𝟭 (Karoubi C) ≅ doubleRightDualFunctor (Karoubi C) :=
  NatIso.ofComponents (fun P ↦ karoubiPivotalIso P) fun {P Q} f ↦ by
    rw [Functor.id_map, doubleRightDualFunctor_map]
    ext
    change (f ≫ (karoubiPivotalIso Q).hom).f =
      ((karoubiPivotalIso P).hom ≫
        ((fᘁ : Qᘁ ⟶ Pᘁ)ᘁ : (Pᘁ : Karoubi C)ᘁ ⟶ (Qᘁ : Karoubi C)ᘁ)).f
    simp only [comp_f, karoubiPivotalIso_hom_f, rightAdjointMate_f, Category.assoc,
      ← pivotalIsoApp_hom_naturality, Karoubi.p_comp_assoc, Karoubi.comp_p_assoc]

/-- The pivotal structure on `Karoubi C` is that of `C` cut down by the idempotent. -/
noncomputable instance instPivotalCategory : PivotalCategory (Karoubi C) where
  pivotalIso := karoubiPivotalNatIso
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
          doubleRightDualFunctor_ε_eq_rightAdjointMate]
        ext
        change ((karoubiPivotalIso (𝟙_ (Karoubi C))).hom).f =
          ((rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact
              exactPairingUnit).inv ≫
            (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact
              exactPairingUnit).homᘁ).f
        simp only [karoubiPivotalIso_hom_f, tensorUnit_X, tensorUnit_p, comp_f,
          rightAdjointMate_f, Category.id_comp, rightDualIso_unit_inv_f, rightDualIso_unit_hom_f]
        exact (pivotalIsoApp_unit_hom (C := C)).trans
          (doubleRightDualFunctor_ε_eq_rightAdjointMate (C := C))
      tensor P Q := by
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp, doubleRightDualFunctor_μ]
        ext
        change ((karoubiPivotalIso (P ⊗ Q)).hom).f =
          (((karoubiPivotalIso P).hom ⊗ₘ (karoubiPivotalIso Q).hom) ≫
            (rightDualTensorIso Qᘁ Pᘁ).inv ≫ (rightDualTensorIso P Q).homᘁ).f
        simp only [karoubiPivotalIso_hom_f, tensorObj_X, tensorObj_p, comp_f, tensorHom_f,
          rightAdjointMate_f]
        rw [rightDualTensorIso_inv_f, rightDualTensorIso_hom_f, pivotalIsoApp_tensor_hom,
          doubleRightDualFunctor_μ, Category.assoc]
        simp only [rightDual_X, rightDual_p]
        change (P.p ⊗ₘ Q.p) ≫ ((pivotalIsoApp P.X).hom ⊗ₘ (pivotalIsoApp Q.X).hom) ≫
            (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫ ((rightDualTensorIso P.X Q.X).hom)ᘁ =
          ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
            (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
              ((P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom)ᘁ
        have hinv2 : (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv =
            (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫ (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ := by
          rw [Iso.comp_inv_eq, Category.assoc, rightDualTensorIso_hom_naturality,
            Iso.inv_hom_id_assoc]
        have hLHS :
            (P.p ⊗ₘ Q.p) ≫ ((pivotalIsoApp P.X).hom ⊗ₘ (pivotalIsoApp Q.X).hom) ≫
              (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫ ((rightDualTensorIso P.X Q.X).hom)ᘁ =
            ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫ ((rightDualTensorIso P.X Q.X).hom)ᘁ := by
          rw [← tensorHom_comp_tensorHom_assoc]
        rw [hLHS]
        have hRHS :
            (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ ≫ ((rightDualTensorIso P.X Q.X).hom)ᘁ =
              ((rightDualTensorIso P.X Q.X).hom)ᘁ ≫ (P.p ⊗ₘ Q.p)ᘁᘁ := by
          rw [← comp_rightAdjointMate, ← comp_rightAdjointMate,
            rightDualTensorIso_hom_naturality]
        have hRHS2 :
            ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) =
            ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) := by
          rw [tensorHom_comp_tensorHom, Category.assoc, ← pivotalIsoApp_hom_naturality,
            ← Category.assoc, P.idem, Category.assoc, ← pivotalIsoApp_hom_naturality,
            ← Category.assoc, Q.idem]
        symm
        calc ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
                ((P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom)ᘁ
            = (((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
                (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ)) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
                  ((rightDualTensorIso P.X Q.X).hom)ᘁ ≫ (P.p ⊗ₘ Q.p)ᘁᘁ := by
              rw [comp_rightAdjointMate]; simp only [Category.assoc]
          _ = ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
                (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
                  ((Q.pᘁ ⊗ₘ P.pᘁ)ᘁ ≫ ((rightDualTensorIso P.X Q.X).hom)ᘁ) := by
              rw [hRHS2, hRHS]
          _ = (((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
                (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ)) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
                  ((rightDualTensorIso P.X Q.X).hom)ᘁ := by
              simp only [← Category.assoc, ← hinv2]
          _ = ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
                (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
                  ((rightDualTensorIso P.X Q.X).hom)ᘁ := by
              rw [hRHS2] }

@[simp]
theorem pivotalIsoApp_hom_f (P : Karoubi C) :
    (pivotalIsoApp P).hom.f = P.p ≫ (pivotalIsoApp P.X).hom := by
  rw [← pivotalIso_hom_app]; rfl

@[simp]
theorem pivotalIsoApp_inv_f (P : Karoubi C) :
    (pivotalIsoApp P).inv.f = (pivotalIsoApp P.X).inv ≫ P.p := by
  rw [← pivotalIso_inv_app]; rfl

/-- The right trace in `Karoubi C` is the right trace of the underlying endomorphism in `C`. -/
theorem rightTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (rightTrace f).f = rightTrace f.f := by
  rw [rightTrace_eq_pivotalIsoApp, rightTrace_eq_pivotalIsoApp]
  simp only [comp_f, exactPairing_coevaluation_f, whiskerRight_f, pivotalIsoApp_hom_f,
    exactPairing_evaluation_f, rightDual_X, rightDual_p, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, ← comp_rightAdjointMate, P.idem,
    tensorHom_def (f.f ≫ P.p ≫ (pivotalIsoApp P.X).hom) (P.pᘁ : P.Xᘁ ⟶ P.Xᘁ),
    Category.assoc, ← whiskerLeft_comp_assoc, ← comp_rightAdjointMate, P.idem,
    ← rightAdjointMate_comp_evaluation (P.pᘁ : P.Xᘁ ⟶ P.Xᘁ), ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  simp only [Category.assoc, ← pivotalIsoApp_hom_naturality, Karoubi.comp_p_assoc,
    comp_whiskerRight_assoc]
  rw [← comp_whiskerRight_assoc, Karoubi.p_comp]

/-- The left trace in `Karoubi C` is the left trace of the underlying endomorphism in `C`. -/
theorem leftTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (leftTrace f).f = leftTrace f.f := by
  rw [leftTrace_eq_pivotalIsoApp, leftTrace_eq_pivotalIsoApp]
  simp only [comp_f, exactPairing_coevaluation_f, whiskerLeft_f, pivotalIsoApp_inv_f,
    exactPairing_evaluation_f, rightDual_X, rightDual_p, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, ← comp_rightAdjointMate, P.idem, Category.assoc,
    Karoubi.p_comp, tensorHom_def (P.pᘁ : P.Xᘁ ⟶ P.Xᘁ) ((pivotalIsoApp P.X).inv ≫ f.f),
    Category.assoc, ← comp_whiskerRight_assoc, ← comp_rightAdjointMate, P.idem,
    ← coevaluation_comp_rightAdjointMate_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc]
  simp only [Category.assoc, pivotalIsoApp_inv_naturality_assoc, Karoubi.p_comp, Karoubi.comp_p,
    whiskerLeft_comp_assoc]

/-- `Karoubi C` is spherical whenever `C` is. -/
instance instSphericalCategory [SphericalCategory C] : SphericalCategory (Karoubi C) where
  leftTrace_eq_rightTrace {P} f := by
    ext
    rw [leftTrace_f, rightTrace_f]
    exact SphericalCategory.leftTrace_eq_rightTrace f.f

/-- `toKaroubi C` is a pivotal functor. -/
instance instToKaroubiIsPivotal : (toKaroubi C).IsPivotal :=
  Functor.IsPivotal.mk' fun X ↦ by
    ext
    simp [mapRightDualIso_toKaroubi_hom_f]

section Balanced

variable [BraidedCategory C]

omit [PivotalCategory C] in
private lemma drinfeldIso_hom_f (P : Karoubi C) :
    (drinfeldIso P).hom.f = P.p ≫ (drinfeldIso P.X).hom := by
  let d : P ⟶ (Pᘁ)ᘁ :=
    { f := P.p ≫ (drinfeldIso P.X).hom
      comm := by
        simp only [rightDual_p, Category.assoc, ← drinfeldIso_hom_naturality]
        rw [← Category.assoc, P.idem, ← Category.assoc, P.idem] }
  suffices h : (drinfeldIso P).hom = d by rw [h]
  refine ExactPairing.rightHom_ext (X := Pᘁ) ?_
  rw [drinfeldIso_hom_comp_evaluation]
  ext
  simp only [comp_f, whiskerRight_f, exactPairing_evaluation_f, braiding_hom_f,
    rightDual_X, rightDual_p, Category.assoc, d]
  have hRHS :
      ((P.p ≫ (drinfeldIso P.X).hom) ⊗ₘ (P.pᘁ : P.Xᘁ ⟶ P.Xᘁ)) ≫
        ((P.Xᘁ : C)ᘁ : C) ◁ (P.pᘁ : P.Xᘁ ⟶ P.Xᘁ) ≫ ε_ P.Xᘁ P.Xᘁᘁ =
      P.p ▷ P.Xᘁ ≫ (β_ P.X P.Xᘁ).hom ≫ ε_ P.X P.Xᘁ := by
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, ← comp_rightAdjointMate,
      P.idem, ← rightAdjointMate_comp_evaluation (P.pᘁ : P.Xᘁ ⟶ P.Xᘁ),
      ← comp_whiskerRight_assoc, Category.assoc, ← drinfeldIso_hom_naturality,
      ← Category.assoc, P.idem, comp_whiskerRight_assoc, drinfeldIso_hom_comp_evaluation]
  have hLHS :
      (P.p ⊗ₘ (P.pᘁ : P.Xᘁ ⟶ P.Xᘁ)) ≫ (β_ P.X P.Xᘁ).hom ≫
        P.Xᘁ ◁ P.p ≫ ε_ P.X P.Xᘁ =
      P.p ▷ P.Xᘁ ≫ (β_ P.X P.Xᘁ).hom ≫ ε_ P.X P.Xᘁ := by
    rw [tensorHom_def, Category.assoc, braiding_naturality_right_assoc,
      ← rightAdjointMate_comp_evaluation P.p, ← comp_whiskerRight_assoc,
      ← comp_rightAdjointMate, P.idem, rightAdjointMate_comp_evaluation,
      ← braiding_naturality_left_assoc, ← comp_whiskerRight_assoc, P.idem]
  rw [hRHS, hLHS]

omit [PivotalCategory C] in
private lemma drinfeldIso_inv_f (P : Karoubi C) :
    (drinfeldIso P).inv.f = (drinfeldIso P.X).inv ≫ P.p := by
  let d' : (Pᘁ)ᘁ ⟶ P :=
    { f := (drinfeldIso P.X).inv ≫ P.p
      comm := by
        have hinv : P.pᘁᘁ ≫ (drinfeldIso P.X).inv = (drinfeldIso P.X).inv ≫ P.p := by
          rw [Iso.comp_inv_eq, Category.assoc, drinfeldIso_hom_naturality, Iso.inv_hom_id_assoc]
        simp only [rightDual_p, Category.assoc, P.idem, reassoc_of% hinv] }
  suffices h : (drinfeldIso P).inv = d' by rw [h]
  apply Iso.inv_ext
  ext
  simp only [comp_f, drinfeldIso_hom_f, d', Category.assoc, Iso.hom_inv_id_assoc, P.idem]
  rfl

/-- The induced balanced twist of a formal direct factor `(X, p)` in `Karoubi C` is `p ≫ θ_X`. -/
theorem balancedOfBraidedPivotal_twist_hom_app_f (P : Karoubi C) :
    ((balancedOfBraidedPivotal (Karoubi C)).twist.hom.app P).f =
      P.p ≫ (balancedOfBraidedPivotal C).twist.hom.app P.X := by
  rw [balancedOfBraidedPivotal_twist_hom_app, balancedOfBraidedPivotal_twist_hom_app]
  simp only [comp_f, pivotalIsoApp_hom_f, drinfeldIso_inv_f, Category.assoc]
  have hnat := (balancedOfBraidedPivotal C).twist.hom.naturality P.p
  simp only [Functor.id_obj, Functor.id_map, balancedOfBraidedPivotal_twist_hom_app] at hnat
  rw [← Category.assoc ((pivotalIsoApp P.X).hom), ← hnat, ← Category.assoc, P.idem]

end Balanced

end Pivotal

end CategoryTheory.Idempotents.Karoubi
