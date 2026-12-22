module

public import PaperLib.RingTheory.DerivedMorita.UpperTriangularProjective.Projective

import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Projective Grothendieck Group Isomorphisms for $T_2(K)$ and $K \times K$

Over any field $K$, Krull--Schmidt uniqueness in $\mathrm{proj}\text{-}T_2(K)$ and
$\mathrm{proj}\text{-}(K \times K)$ identifies both split projective Grothendieck groups with
$\mathbb{Z} \times \mathbb{Z}$ (`TauCeti.splitK0FiniteProjectiveUpperTriangularEquiv`,
`TauCeti.splitK0FiniteProjectiveProdFieldEquiv`), hence with one another in both the split and exact
Grothendieck group frameworks (`TauCeti.splitK0FiniteProjectiveUpperTriangularEquivProdField`,
`TauCeti.exactK0FiniteProjectiveUpperTriangularEquivProdField`). Combined with the rational central
idempotent contrast `TauCeti.exists_nontrivial_center_idempotent_prod_rat`, this furnishes the
$K_0$-theoretic and central-connectedness components of the canonical derived Morita separating
example.

## Main declarations

* `TauCeti.additiveClosure_finiteProjectiveRegularObj`: every finitely generated projective
  $A$-module lies in the additive closure of `TauCeti.finiteProjectiveRegularObj A`.
* `TauCeti.upperTriangularSplitK0Invariant`, `TauCeti.splitK0FiniteProjectiveUpperTriangularEquiv`:
  $K_0(\mathrm{proj}\text{-}T_2(K)) \simeq_+ \mathbb{Z} \times \mathbb{Z}$.
* `TauCeti.prodFieldProjOne`, `TauCeti.prodFieldProjTwo`, `TauCeti.prodFieldSplitK0Invariant`,
  `TauCeti.splitK0FiniteProjectiveProdFieldEquiv`:
  $K_0(\mathrm{proj}\text{-}(K \times K)) \simeq_+ \mathbb{Z} \times \mathbb{Z}$.
* `TauCeti.splitK0FiniteProjectiveUpperTriangularEquivProdField`,
  `TauCeti.exactK0FiniteProjectiveUpperTriangularEquivProdField`,
  `TauCeti.exists_nontrivial_center_idempotent_prod_rat`: combined split/exact projective
  Grothendieck group isomorphisms and rational central-idempotent witness.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe w v u

namespace TauCeti

/-! ### 1. Projective Grothendieck Group Isomorphisms (`SplitK0` and `ExactK0`) -/

section GrothendieckGroups

section AbstractRankTwoK0
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private noncomputable def biproductBiprodIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {P₁ P₂ : C} (n : ℕ) :
    (⨁ fun _ : Fin n ↦ P₁ ⊞ P₂) ≅ (⨁ fun _ : Fin n ↦ P₁) ⊞ (⨁ fun _ : Fin n ↦ P₂) where
  hom := biprod.lift
    (biproduct.lift fun j ↦ biproduct.π (fun _ : Fin n ↦ P₁ ⊞ P₂) j ≫ biprod.fst)
    (biproduct.lift fun j ↦ biproduct.π (fun _ : Fin n ↦ P₁ ⊞ P₂) j ≫ biprod.snd)
  inv := biproduct.lift fun j ↦
    (biprod.fst ≫ biproduct.π (fun _ : Fin n ↦ P₁) j ≫ biprod.inl) +
      (biprod.snd ≫ biproduct.π (fun _ : Fin n ↦ P₂) j ≫ biprod.inr)
  hom_inv_id := by
    apply biproduct.hom_ext; intro j
    simp only [Category.assoc, biproduct.lift_π, Preadditive.comp_add, Category.id_comp,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, biproduct.lift_π_assoc]
    rw [← Preadditive.comp_add, biprod.total, Category.comp_id]
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biproduct.hom_ext <;> intro j <;> simp [Preadditive.add_comp]

private lemma exists_of_eq_nsmul_add_nsmul
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C]
    [IsIdempotentComplete C] [EssentiallySmall.{w} C]
    (K : Type*) [Field K] [CategoryTheory.Linear K C] [∀ X : C, Module.Finite K (X ⟶ X)]
    (P₁ P₂ : C) [IsLocalRing (End P₁)] [IsLocalRing (End P₂)]
    (hGen : ∀ X : C, additiveClosure (P₁ ⊞ P₂) X) (X : C) :
    ∃ a b : ℕ, (SplitK0.of.{w} X : SplitK0.{w} C) =
      a • SplitK0.of.{w} P₁ + b • SplitK0.of.{w} P₂ := by
  classical
  have : IsKrullSchmidt C := isKrullSchmidt_of_module_finite K
  obtain ⟨m, Q, hQ, ⟨eQ⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  obtain ⟨n, ⟨r⟩⟩ := additiveClosure_iff.mp (hGen X)
  have hri2 : (r.r ≫ r.i) ≫ (r.r ≫ r.i) = r.r ≫ r.i := by
    rw [Category.assoc, ← Category.assoc r.i, r.retract, Category.id_comp]
  have hidem : (𝟙 (⨁ fun _ : Fin n ↦ P₁ ⊞ P₂) - r.r ≫ r.i) ≫
      (𝟙 (⨁ fun _ : Fin n ↦ P₁ ⊞ P₂) - r.r ≫ r.i) =
      𝟙 (⨁ fun _ : Fin n ↦ P₁ ⊞ P₂) - r.r ≫ r.i := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub,
      Category.id_comp, Category.id_comp, Category.comp_id, hri2, sub_self, sub_zero]
  obtain ⟨W, iW, pW, hiW, hpW⟩ := IsIdempotentComplete.idempotents_split
    (⨁ fun _ : Fin n ↦ P₁ ⊞ P₂) (𝟙 _ - r.r ≫ r.i) hidem
  obtain ⟨k, R, hR, ⟨eR⟩⟩ := IsKrullSchmidt.exists_iso_biproduct W
  have eXW : X ⊞ W ≅ ⨁ fun _ : Fin n ↦ P₁ ⊞ P₂ :=
    { hom := biprod.desc r.i iW, inv := biprod.lift r.r pW
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext
        · simp [r.retract]
        · have : r.i ≫ pW = 0 := by
            rw [← Category.comp_id (r.i ≫ pW), ← hiW, ← Category.assoc, Category.assoc r.i,
              hpW, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, r.retract,
              Category.id_comp, sub_self, zero_comp]
          simp [this]
        · have : iW ≫ r.r = 0 := by
            rw [← Category.id_comp (iW ≫ r.r), ← hiW, Category.assoc, ← Category.assoc pW,
              hpW, Preadditive.sub_comp, Category.id_comp, Category.assoc, r.retract,
              Category.comp_id, sub_self, comp_zero]
          simp [this]
        · simp [hiW]
      inv_hom_id := by rw [biprod.lift_desc, hpW, add_sub_cancel] }
  let fQR : Fin m ⊕ Fin k → C := Sum.elim Q R
  let fGen : Fin n ⊕ Fin n → C := Sum.elim (fun _ ↦ P₁) (fun _ : Fin n ↦ P₂)
  let _ : HasBiproduct fQR := hasBiproduct_sum_elim Q R
  let _ : HasBiproduct fGen := hasBiproduct_sum_elim (fun _ : Fin n ↦ P₁) (fun _ : Fin n ↦ P₂)
  let eTot : ⨁ fQR ≅ ⨁ fGen :=
    biproductSumIso Q R ≪≫ biprod.mapIso eQ.symm eR.symm ≪≫ eXW ≪≫ biproductBiprodIso n ≪≫
      (biproductSumIso (fun _ : Fin n ↦ P₁) (fun _ : Fin n ↦ P₂)).symm
  obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing fQR fGen
    (fun x ↦ match x with | .inl i => hQ i | .inr j => hR j)
    (fun y ↦ match y with
      | .inl _ => (inferInstance : IsLocalRing (End P₁))
      | .inr _ => (inferInstance : IsLocalRing (End P₂))) eTot
  have hQi (i : Fin m) : (SplitK0.of.{w} (Q i) : SplitK0.{w} C) = SplitK0.of.{w} P₁ ∨
      (SplitK0.of.{w} (Q i) : SplitK0.{w} C) = SplitK0.of.{w} P₂ := by
    obtain ⟨e_i⟩ := hσ (.inl i)
    cases h : σ (.inl i) with
    | inl _ => left; exact SplitK0.of_congr (e_i ≪≫ eqToIso (by simp [fGen, h]))
    | inr _ => right; exact SplitK0.of_congr (e_i ≪≫ eqToIso (by simp [fGen, h]))
  let s₁ := Finset.univ.filter fun i : Fin m ↦
    (SplitK0.of.{w} (Q i) : SplitK0.{w} C) = SplitK0.of.{w} P₁
  let s₂ := Finset.univ.filter fun i : Fin m ↦
    (SplitK0.of.{w} (Q i) : SplitK0.{w} C) ≠ SplitK0.of.{w} P₁
  refine ⟨s₁.card, s₂.card, ?_⟩
  rw [SplitK0.of_congr eQ, SplitK0.of_biproduct,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m ↦ (SplitK0.of.{w} (Q i) : SplitK0.{w} C) = SplitK0.of.{w} P₁)]
  congr 1
  · rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2), Finset.sum_const]
  · rw [Finset.sum_congr rfl (fun i hi ↦ (hQi i).resolve_left (Finset.mem_filter.mp hi).2),
      Finset.sum_const]

private noncomputable def splitK0EquivIntProd
    {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [EssentiallySmall.{w} C] {P₁ P₂ : C}
    (inv : SplitK0.AdditiveInvariant C (ℤ × ℤ))
    (h1 : inv.obj P₁ = (1, 0)) (h2 : inv.obj P₂ = (0, 1))
    (hgen : ∀ X : C, ∃ a b : ℕ, (SplitK0.of.{w} X : SplitK0.{w} C) =
      a • SplitK0.of.{w} P₁ + b • SplitK0.of.{w} P₂) :
    SplitK0.{w} C ≃+ ℤ × ℤ :=
  let g : ℤ × ℤ →+ SplitK0.{w} C :=
    { toFun := fun p ↦ p.1 • SplitK0.of.{w} P₁ + p.2 • SplitK0.of.{w} P₂
      map_zero' := by simp
      map_add' := fun p q ↦ by dsimp; rw [add_zsmul, add_zsmul]; abel }
  AddMonoidHom.toAddEquiv (SplitK0.lift.{w} inv) g
    (SplitK0.hom_ext fun X ↦ by
      obtain ⟨a, b, hX⟩ := hgen X
      have hg1 : g (1, 0) = SplitK0.of.{w} P₁ := by simp [g]
      have hg2 : g (0, 1) = SplitK0.of.{w} P₂ := by simp [g]
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hX, map_add, map_nsmul,
        SplitK0.lift_of, h1, h2, hg1, hg2])
    (AddMonoidHom.ext fun p ↦ by
      change SplitK0.lift.{w} inv (p.1 • SplitK0.of.{w} P₁ + p.2 • SplitK0.of.{w} P₂) = p
      rw [map_add, map_zsmul, map_zsmul, SplitK0.lift_of, SplitK0.lift_of, h1, h2]
      ext <;> simp)

end AbstractRankTwoK0

section FiniteProjectiveHomHelpers

private lemma finite_hom_finiteProjectiveModules (K : Type u) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Module.Finite K A] (P Q : (finiteProjectiveModules A).FullSubcategory) :
    Module.Finite K (P ⟶ Q) := by
  let _ : IsScalarTower K A P.obj := ModuleCat.isScalarTower_of_algebra_moduleCat P.obj
  let _ : IsScalarTower K A Q.obj := ModuleCat.isScalarTower_of_algebra_moduleCat Q.obj
  have : Module.Finite K P.obj := Module.Finite.trans A P.obj
  have : Module.Finite K Q.obj := Module.Finite.trans A Q.obj
  let incl : (P ⟶ Q) →ₗ[K] (P.obj →ₗ[K] Q.obj) :=
    { toFun := fun f ↦ f.hom.hom.restrictScalars K, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective incl fun _ _ h ↦
    ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ LinearMap.congr_fun h x

private lemma finrank_hom_biprod_right (K : Type u) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Module.Finite K A] (P Q₁ Q₂ : (finiteProjectiveModules A).FullSubcategory) :
    Module.finrank K (P ⟶ Q₁ ⊞ Q₂) =
      Module.finrank K (P ⟶ Q₁) + Module.finrank K (P ⟶ Q₂) := by
  let eqv : (P ⟶ Q₁ ⊞ Q₂) ≃ₗ[K] (P ⟶ Q₁) × (P ⟶ Q₂) :=
    { toFun := fun f ↦ (f ≫ biprod.fst, f ≫ biprod.snd)
      invFun := fun g ↦ biprod.lift g.1 g.2
      left_inv := fun f ↦ biprod.hom_ext _ _ (biprod.lift_fst _ _) (biprod.lift_snd _ _)
      right_inv := fun g ↦ Prod.ext (biprod.lift_fst _ _) (biprod.lift_snd _ _)
      map_add' := fun _ _ ↦ Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
        (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun k f ↦ Prod.ext (Linear.smul_comp _ _ _ k f _)
        (Linear.smul_comp _ _ _ k f _) }
  have := finite_hom_finiteProjectiveModules K A P Q₁
  have := finite_hom_finiteProjectiveModules K A P Q₂
  exact eqv.finrank_eq.trans (Module.finrank_prod (R := K))

/-- Every finitely generated projective $A$-module lies in the additive closure of the regular
module `TauCeti.finiteProjectiveRegularObj A`. -/
theorem additiveClosure_finiteProjectiveRegularObj {A : Type u} [Ring A]
    (X : (finiteProjectiveModules A).FullSubcategory) :
    additiveClosure (finiteProjectiveRegularObj A) X := by
  obtain ⟨n, f, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective A X.obj
  let F : Fin n → (finiteProjectiveModules A).FullSubcategory :=
    fun _ ↦ finiteProjectiveRegularObj A
  let rMod : Retract X.obj (ModuleCat.of A (Fin n → A)) :=
    ⟨ModuleCat.ofHom s, ModuleCat.ofHom f, ModuleCat.hom_ext hs⟩
  let eBip : (finiteProjectiveModules A).ι.obj (⨁ F) ≅ ModuleCat.of A (Fin n → A) :=
    (finiteProjectiveModules A).ι.mapBiproduct F ≪≫
      ModuleCat.biproductIsoPi (fun _ : Fin n ↦ ModuleCat.of A A)
  refine additiveClosure_iff.mpr ⟨n, ⟨⟨(finiteProjectiveModules A).ι.preimage (rMod.i ≫ eBip.inv),
    (finiteProjectiveModules A).ι.preimage (eBip.hom ≫ rMod.r),
    (finiteProjectiveModules A).ι.map_injective ?_⟩⟩⟩
  rw [CategoryTheory.Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
    Category.assoc, Iso.inv_hom_id_assoc, rMod.retract]; rfl

end FiniteProjectiveHomHelpers

section UpperTriangularK0
variable (K : Type u) [Field K]

/-- Additive invariant $\mathrm{proj}\text{-}T_2(K) \to \mathbb{Z} \times \mathbb{Z}$ sending
$[P_1] \mapsto (1, 0)$ and $[P_2] \mapsto (0, 1)$. -/
noncomputable def upperTriangularSplitK0Invariant :
    SplitK0.AdditiveInvariant (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
      (ℤ × ℤ) where
  obj P := ((Module.finrank K (upperTriangularProjOne K ⟶ P) : ℤ) -
      (Module.finrank K (upperTriangularProjTwo K ⟶ P) : ℤ),
    (Module.finrank K (upperTriangularProjTwo K ⟶ P) : ℤ))
  map_iso {_ _} e := by
    rw [(Linear.homCongr K (Iso.refl _) e).finrank_eq,
      (Linear.homCongr K (Iso.refl _) e).finrank_eq]
  map_biprod X Y := by
    rw [finrank_hom_biprod_right K (UpperTriangularTwo K) (upperTriangularProjOne K) X Y,
      finrank_hom_biprod_right K (UpperTriangularTwo K) (upperTriangularProjTwo K) X Y]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

theorem upperTriangularSplitK0Invariant_def
    (P : (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory) :
    (upperTriangularSplitK0Invariant K).obj P =
      ((Module.finrank K (upperTriangularProjOne K ⟶ P) : ℤ) -
        (Module.finrank K (upperTriangularProjTwo K ⟶ P) : ℤ),
      (Module.finrank K (upperTriangularProjTwo K ⟶ P) : ℤ)) := by rfl

@[simp, grind =]
theorem upperTriangularSplitK0Invariant_projOne :
    (upperTriangularSplitK0Invariant K).obj (upperTriangularProjOne K) = (1, 0) := by
  have h11 : Module.finrank K (upperTriangularProjOne K ⟶ upperTriangularProjOne K) = 1 :=
    (End.linearEquiv.symm.trans
      (upperTriangularProjOneEndAlgEquiv K).toLinearEquiv).finrank_eq.trans (Module.finrank_self K)
  have h21 : Module.finrank K (upperTriangularProjTwo K ⟶ upperTriangularProjOne K) = 0 :=
    Module.finrank_zero_of_subsingleton
  simp [upperTriangularSplitK0Invariant_def, h11, h21]

@[simp, grind =]
theorem upperTriangularSplitK0Invariant_projTwo :
    (upperTriangularSplitK0Invariant K).obj (upperTriangularProjTwo K) = (0, 1) := by
  have h12 : Module.finrank K (upperTriangularProjOne K ⟶ upperTriangularProjTwo K) = 1 :=
    (upperTriangularHomOneTwoLinearEquiv K).finrank_eq.trans (Module.finrank_self K)
  have h22 : Module.finrank K (upperTriangularProjTwo K ⟶ upperTriangularProjTwo K) = 1 :=
    (End.linearEquiv.symm.trans
      (upperTriangularProjTwoEndAlgEquiv K).toLinearEquiv).finrank_eq.trans (Module.finrank_self K)
  simp [upperTriangularSplitK0Invariant_def, h12, h22]

/-- Projective Grothendieck group isomorphism
$K_0(\mathrm{proj}\text{-}T_2(K)) \simeq_+ \mathbb{Z} \times \mathbb{Z}$ sending $[P_1] \mapsto
(1, 0)$ and $[P_2] \mapsto (0, 1)$. -/
noncomputable def splitK0FiniteProjectiveUpperTriangularEquiv :
    SplitK0.{u} (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory ≃+ ℤ × ℤ :=
  have : ∀ X : (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory,
      Module.Finite K (X ⟶ X) := fun X ↦
    finite_hom_finiteProjectiveModules K (UpperTriangularTwo K) X X
  splitK0EquivIntProd.{u} (upperTriangularSplitK0Invariant K)
    (upperTriangularSplitK0Invariant_projOne K)
    (upperTriangularSplitK0Invariant_projTwo K)
    (exists_of_eq_nsmul_add_nsmul.{u} K (upperTriangularProjOne K) (upperTriangularProjTwo K)
      fun X ↦ additiveClosure_mono
        ((additiveClosure _).prop_of_iso (upperTriangularRegularIsoBiprod K).symm
          (additiveClosure_self _)) _
        (additiveClosure_finiteProjectiveRegularObj X))

theorem splitK0FiniteProjectiveUpperTriangularEquiv_def
    (x : SplitK0.{u} (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory) :
    splitK0FiniteProjectiveUpperTriangularEquiv K x =
      SplitK0.lift.{u} (upperTriangularSplitK0Invariant K) x := by rfl

@[simp, grind =]
theorem splitK0FiniteProjectiveUpperTriangularEquiv_projOne :
    splitK0FiniteProjectiveUpperTriangularEquiv K (SplitK0.of.{u} (upperTriangularProjOne K)) =
      (1, 0) := by
  rw [splitK0FiniteProjectiveUpperTriangularEquiv_def, SplitK0.lift_of,
    upperTriangularSplitK0Invariant_projOne]

@[simp, grind =]
theorem splitK0FiniteProjectiveUpperTriangularEquiv_projTwo :
    splitK0FiniteProjectiveUpperTriangularEquiv K (SplitK0.of.{u} (upperTriangularProjTwo K)) =
      (0, 1) := by
  rw [splitK0FiniteProjectiveUpperTriangularEquiv_def, SplitK0.lift_of,
    upperTriangularSplitK0Invariant_projTwo]

@[simp, grind =]
theorem splitK0FiniteProjectiveUpperTriangularEquiv_symm_apply (p : ℤ × ℤ) :
    (splitK0FiniteProjectiveUpperTriangularEquiv K).symm p =
      p.1 • SplitK0.of.{u} (upperTriangularProjOne K) +
        p.2 • SplitK0.of.{u} (upperTriangularProjTwo K) := by
  apply (splitK0FiniteProjectiveUpperTriangularEquiv K).injective
  rw [AddEquiv.apply_symm_apply, map_add, map_zsmul, map_zsmul,
    splitK0FiniteProjectiveUpperTriangularEquiv_projOne,
    splitK0FiniteProjectiveUpperTriangularEquiv_projTwo]
  ext <;> simp

end UpperTriangularK0

section ProdFieldK0
variable (K : Type u) [Field K]

/-- First coordinate projective factor $Q_1 = (K \times K)(1, 0)$ in
$\mathrm{proj}\text{-}(K \times K)$. -/
@[expose] def prodFieldProjOne : (finiteProjectiveModules (K × K)).FullSubcategory :=
  ⟨ModuleCat.of (K × K) ↥(rightIdemSubmodule ((1, 0) : K × K)),
    finiteProjective_rightIdemSubmodule (e₂ := ((0, 1) : K × K))
      (Prod.ext (mul_one 1) (mul_zero 0)) (Prod.ext (mul_zero 0) (mul_one 1))
      (Prod.ext (mul_zero 1) (zero_mul 1)) (Prod.ext (zero_mul 1) (mul_zero 1))
      (Prod.ext (add_zero 1) (zero_add 1))⟩

theorem prodFieldProjOne_def :
    (prodFieldProjOne K).obj =
      ModuleCat.of (K × K) ↥(rightIdemSubmodule ((1, 0) : K × K)) := rfl

/-- Second coordinate projective factor $Q_2 = (K \times K)(0, 1)$ in
$\mathrm{proj}\text{-}(K \times K)$. -/
@[expose] def prodFieldProjTwo : (finiteProjectiveModules (K × K)).FullSubcategory :=
  ⟨ModuleCat.of (K × K) ↥(rightIdemSubmodule ((0, 1) : K × K)),
    finiteProjective_rightIdemSubmodule (e₂ := ((1, 0) : K × K))
      (Prod.ext (mul_zero 0) (mul_one 1)) (Prod.ext (mul_one 1) (mul_zero 0))
      (Prod.ext (zero_mul 1) (mul_zero 1)) (Prod.ext (mul_zero 1) (zero_mul 1))
      (Prod.ext (zero_add 1) (add_zero 1))⟩

theorem prodFieldProjTwo_def :
    (prodFieldProjTwo K).obj =
      ModuleCat.of (K × K) ↥(rightIdemSubmodule ((0, 1) : K × K)) := rfl

private noncomputable def prodFieldRegularIsoBiprod :
    finiteProjectiveRegularObj (K × K) ≅ prodFieldProjOne K ⊞ prodFieldProjTwo K :=
  rightIdemRegularIsoBiprod (e₁ := ((1, 0) : K × K)) (e₂ := ((0, 1) : K × K))
    (Prod.ext (mul_one 1) (mul_zero 0)) (Prod.ext (mul_zero 0) (mul_one 1))
    (Prod.ext (mul_zero 1) (zero_mul 1)) (Prod.ext (zero_mul 1) (mul_zero 1))
    (Prod.ext (add_zero 1) (zero_add 1)) _ _

private def prodFieldProjOneEndAlgEquiv : End (prodFieldProjOne K) ≃ₐ[K] K :=
  rightIdemEndAlgEquiv K (Prod.ext (mul_one 1) (mul_zero 0))
    (LinearMap.fst K K K) rfl (fun x ↦ Prod.ext (by simp) (by simp)) _

private def prodFieldProjTwoEndAlgEquiv : End (prodFieldProjTwo K) ≃ₐ[K] K :=
  rightIdemEndAlgEquiv K (Prod.ext (mul_zero 0) (mul_one 1))
    (LinearMap.snd K K K) rfl (fun x ↦ Prod.ext (by simp) (by simp)) _

private instance : IsLocalRing (End (prodFieldProjOne K)) :=
  (prodFieldProjOneEndAlgEquiv K).symm.toRingEquiv.isLocalRing

private instance : IsLocalRing (End (prodFieldProjTwo K)) :=
  (prodFieldProjTwoEndAlgEquiv K).symm.toRingEquiv.isLocalRing

private lemma hom_prodFieldOne_two_eq_zero (f : prodFieldProjOne K ⟶ prodFieldProjTwo K) :
    f = 0 :=
  rightIdem_hom_eq_zero (Prod.ext (mul_one 1) (mul_zero 0))
    (fun x ↦ Prod.ext (by simp) (by simp)) f

private lemma hom_prodFieldTwo_one_eq_zero (f : prodFieldProjTwo K ⟶ prodFieldProjOne K) :
    f = 0 :=
  rightIdem_hom_eq_zero (Prod.ext (mul_zero 0) (mul_one 1))
    (fun x ↦ Prod.ext (by simp) (by simp)) f

/-- Additive invariant $\mathrm{proj}\text{-}(K \times K) \to \mathbb{Z} \times \mathbb{Z}$ sending
$[Q_1] \mapsto (1, 0)$ and $[Q_2] \mapsto (0, 1)$. -/
noncomputable def prodFieldSplitK0Invariant :
    SplitK0.AdditiveInvariant (finiteProjectiveModules (K × K)).FullSubcategory (ℤ × ℤ) where
  obj Q := ((Module.finrank K (prodFieldProjOne K ⟶ Q) : ℤ),
    (Module.finrank K (prodFieldProjTwo K ⟶ Q) : ℤ))
  map_iso {_ _} e := by
    rw [(Linear.homCongr K (Iso.refl _) e).finrank_eq,
      (Linear.homCongr K (Iso.refl _) e).finrank_eq]
  map_biprod X Y := by
    rw [finrank_hom_biprod_right K (K × K) (prodFieldProjOne K) X Y,
      finrank_hom_biprod_right K (K × K) (prodFieldProjTwo K) X Y]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

theorem prodFieldSplitK0Invariant_def (Q : (finiteProjectiveModules (K × K)).FullSubcategory) :
    (prodFieldSplitK0Invariant K).obj Q =
      ((Module.finrank K (prodFieldProjOne K ⟶ Q) : ℤ),
        (Module.finrank K (prodFieldProjTwo K ⟶ Q) : ℤ)) := by rfl

@[simp, grind =]
theorem prodFieldSplitK0Invariant_projOne :
    (prodFieldSplitK0Invariant K).obj (prodFieldProjOne K) = (1, 0) := by
  have h11 : Module.finrank K (prodFieldProjOne K ⟶ prodFieldProjOne K) = 1 :=
    (End.linearEquiv.symm.trans (prodFieldProjOneEndAlgEquiv K).toLinearEquiv).finrank_eq.trans
      (Module.finrank_self K)
  have : Subsingleton (prodFieldProjTwo K ⟶ prodFieldProjOne K) :=
    ⟨fun f g ↦ (hom_prodFieldTwo_one_eq_zero K f).trans (hom_prodFieldTwo_one_eq_zero K g).symm⟩
  have h21 : Module.finrank K (prodFieldProjTwo K ⟶ prodFieldProjOne K) = 0 :=
    Module.finrank_zero_of_subsingleton
  simp [prodFieldSplitK0Invariant_def, h11, h21]

@[simp, grind =]
theorem prodFieldSplitK0Invariant_projTwo :
    (prodFieldSplitK0Invariant K).obj (prodFieldProjTwo K) = (0, 1) := by
  have : Subsingleton (prodFieldProjOne K ⟶ prodFieldProjTwo K) :=
    ⟨fun f g ↦ (hom_prodFieldOne_two_eq_zero K f).trans (hom_prodFieldOne_two_eq_zero K g).symm⟩
  have h12 : Module.finrank K (prodFieldProjOne K ⟶ prodFieldProjTwo K) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h22 : Module.finrank K (prodFieldProjTwo K ⟶ prodFieldProjTwo K) = 1 :=
    (End.linearEquiv.symm.trans (prodFieldProjTwoEndAlgEquiv K).toLinearEquiv).finrank_eq.trans
      (Module.finrank_self K)
  simp [prodFieldSplitK0Invariant_def, h12, h22]

/-- Projective Grothendieck group isomorphism
$K_0(\mathrm{proj}\text{-}(K \times K)) \simeq_+ \mathbb{Z} \times \mathbb{Z}$. -/
noncomputable def splitK0FiniteProjectiveProdFieldEquiv :
    SplitK0.{u} (finiteProjectiveModules (K × K)).FullSubcategory ≃+ ℤ × ℤ :=
  have : ∀ X : (finiteProjectiveModules (K × K)).FullSubcategory,
      Module.Finite K (X ⟶ X) := fun X ↦
    finite_hom_finiteProjectiveModules K (K × K) X X
  splitK0EquivIntProd.{u} (prodFieldSplitK0Invariant K)
    (prodFieldSplitK0Invariant_projOne K)
    (prodFieldSplitK0Invariant_projTwo K)
    (exists_of_eq_nsmul_add_nsmul.{u} K (prodFieldProjOne K) (prodFieldProjTwo K) fun X ↦
      additiveClosure_mono
        ((additiveClosure _).prop_of_iso (prodFieldRegularIsoBiprod K).symm
          (additiveClosure_self _)) _
        (additiveClosure_finiteProjectiveRegularObj X))

theorem splitK0FiniteProjectiveProdFieldEquiv_def
    (x : SplitK0.{u} (finiteProjectiveModules (K × K)).FullSubcategory) :
    splitK0FiniteProjectiveProdFieldEquiv K x =
      SplitK0.lift.{u} (prodFieldSplitK0Invariant K) x := by rfl

@[simp, grind =]
theorem splitK0FiniteProjectiveProdFieldEquiv_projOne :
    splitK0FiniteProjectiveProdFieldEquiv K (SplitK0.of.{u} (prodFieldProjOne K)) = (1, 0) := by
  rw [splitK0FiniteProjectiveProdFieldEquiv_def, SplitK0.lift_of, prodFieldSplitK0Invariant_projOne]

@[simp, grind =]
theorem splitK0FiniteProjectiveProdFieldEquiv_projTwo :
    splitK0FiniteProjectiveProdFieldEquiv K (SplitK0.of.{u} (prodFieldProjTwo K)) = (0, 1) := by
  rw [splitK0FiniteProjectiveProdFieldEquiv_def, SplitK0.lift_of, prodFieldSplitK0Invariant_projTwo]

@[simp, grind =]
theorem splitK0FiniteProjectiveProdFieldEquiv_symm_apply (p : ℤ × ℤ) :
    (splitK0FiniteProjectiveProdFieldEquiv K).symm p =
      p.1 • SplitK0.of.{u} (prodFieldProjOne K) + p.2 • SplitK0.of.{u} (prodFieldProjTwo K) := by
  apply (splitK0FiniteProjectiveProdFieldEquiv K).injective
  rw [AddEquiv.apply_symm_apply, map_add, map_zsmul, map_zsmul,
    splitK0FiniteProjectiveProdFieldEquiv_projOne,
    splitK0FiniteProjectiveProdFieldEquiv_projTwo]
  ext <;> simp

/-- Combined split projective Grothendieck group isomorphism
$K_0(\mathrm{proj}\text{-}T_2(K)) \simeq_+ K_0(\mathrm{proj}\text{-}(K \times K))$. -/
noncomputable def splitK0FiniteProjectiveUpperTriangularEquivProdField :
    SplitK0.{u} (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory ≃+
      SplitK0.{u} (finiteProjectiveModules (K × K)).FullSubcategory :=
  (splitK0FiniteProjectiveUpperTriangularEquiv K).trans
    (splitK0FiniteProjectiveProdFieldEquiv K).symm

theorem splitK0FiniteProjectiveUpperTriangularEquivProdField_def :
    splitK0FiniteProjectiveUpperTriangularEquivProdField K =
      (splitK0FiniteProjectiveUpperTriangularEquiv K).trans
        (splitK0FiniteProjectiveProdFieldEquiv K).symm := by rfl

/-- Combined exact projective Grothendieck group isomorphism
$K_0^{\mathrm{ex}}(\mathrm{proj}\text{-}T_2(K)) \simeq_+
K_0^{\mathrm{ex}}(\mathrm{proj}\text{-}(K \times K))$. -/
noncomputable def exactK0FiniteProjectiveUpperTriangularEquivProdField :
    ExactK0.{u} (finiteProjectiveModulesExactStructure (UpperTriangularTwo K)) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure (K × K)) :=
  (ExactK0.fromSplitEquiv fun {S} hS ↦ by
      rwa [finiteProjectiveModulesExactStructure_eq_split,
        ExactStructure.split_conflation] at hS).symm.trans <|
    (splitK0FiniteProjectiveUpperTriangularEquivProdField K).trans <|
      ExactK0.fromSplitEquiv fun {S} hS ↦ by
        rwa [finiteProjectiveModulesExactStructure_eq_split,
          ExactStructure.split_conflation] at hS

theorem exactK0FiniteProjectiveUpperTriangularEquivProdField_def :
    exactK0FiniteProjectiveUpperTriangularEquivProdField K =
      ((ExactK0.fromSplitEquiv fun {S} hS ↦ by
          rwa [finiteProjectiveModulesExactStructure_eq_split,
            ExactStructure.split_conflation] at hS).symm.trans <|
        (splitK0FiniteProjectiveUpperTriangularEquivProdField K).trans <|
          ExactK0.fromSplitEquiv fun {S} hS ↦ by
            rwa [finiteProjectiveModulesExactStructure_eq_split,
              ExactStructure.split_conflation] at hS) := by rfl

end ProdFieldK0

end GrothendieckGroups

/-! ### 2. Concrete Rational Witness -/

section RationalWitnesses

/-- Concrete rational witness contrasting central connectedness of $T_2(\mathbb{Q})$ with the
nontrivial central idempotent $(1, 0) \in Z(\mathbb{Q} \times \mathbb{Q})$. -/
theorem exists_nontrivial_center_idempotent_prod_rat :
    (∀ c : Subring.center (UpperTriangularTwo ℚ), IsIdempotentElem c ↔ c = 0 ∨ c = 1) ∧
    (∃ e : Subring.center (ℚ × ℚ), IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) :=
  ⟨fun _ ↦ isIdempotentElem_center_upperTriangularTwo_iff,
   ⟨prodFstCenterElem ℚ ℚ,
     isIdempotentElem_prodFstCenterElem ℚ ℚ,
     prodFstCenterElem_ne_zero ℚ ℚ, prodFstCenterElem_ne_one ℚ ℚ⟩⟩

end RationalWitnesses

end TauCeti
