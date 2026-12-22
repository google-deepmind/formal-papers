module

public import PaperLib.Algebra.HopfAlgebra.ModuleCategory
public import PaperLib.Algebra.HopfAlgebra.TwistedHopfAlgebra
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Twisted Monoidal Equivalence of Finite Bialgebra Modules

Over a commutative ring $R$ and an $R$-bialgebra $H$, this module establishes automatic additivity
for full and faithful functors out of `Bialgebra.FDModCat R H`, proves three-fold tensor-action
pentagon and unitor identities on `FDModCat R H`, and constructs the $R$-linear strong monoidal
equivalence `Bialgebra.FDModCat R H ≌ Bialgebra.FDModCat R (TwistDeform J)` induced by any
normalized Drinfeld twist `J : HopfAlgebra.TwistCocycle R H` (together with its composition
`J.twistedBialgEquiv σ` along any bialgebra isomorphism `σ : B ≃ₐc[R] TwistDeform J`).

## Main declarations

- `Bialgebra.FDModCat.map_zero_of_full`, `Bialgebra.FDModCat.instAdditiveOfFullFaithful`,
  `Bialgebra.FDModCat.homLinearEquiv`, `Bialgebra.FDModCat.comapAlgHomCompIso`.
- `HopfAlgebra.tensorRLinearEquiv_tensorHom`, `HopfAlgebra.tensorTripleAction`,
  `HopfAlgebra.tripleRightEquiv`, `HopfAlgebra.tripleRightEquiv_pentagon_lhs`,
  `HopfAlgebra.tripleRightEquiv_pentagon_rhs`, `HopfAlgebra.leftUnitor_hom_eq_lid`,
  `HopfAlgebra.rightUnitor_hom_eq_rid`.
- `HopfAlgebra.TwistCocycle.coreMonoidalFdModCatFunctor`,
  `HopfAlgebra.TwistCocycle.monoidalFdModCatFunctor`, `HopfAlgebra.TwistCocycle.fdModCatEquiv`,
  `HopfAlgebra.TwistCocycle.twistedBialgEquiv`,
  `HopfAlgebra.TwistCocycle.character_fdModCatEquiv_obj`,
  `HopfAlgebra.TwistCocycle.character_twistedBialgEquiv_obj`,
  `HopfAlgebra.TwistCocycle.kleinFour_fdModCatEquiv_nontrivial`.

## Formalization notes

None.

## References

* Zhihua Wang, Gongxiang Liu, Libin Li, *Invariants from the Sweedler power maps on integrals*,
  arXiv:2201.10710 (2022) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct Coalgebra BigOperators

universe u v u' v'

/-! ### 1. Automatic Additivity and Scalar-Restriction Composition on `Bialgebra.FDModCat` -/

namespace Bialgebra.FDModCat

section AdditiveAndRestriction

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Algebra R H]

/-- Every full functor out of `Bialgebra.FDModCat R H` into a preadditive category preserves zero
morphisms because zero morphisms factor through the singleton object `zeroObj R H`. -/
theorem map_zero_of_full {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : FDModCat R H ⥤ D) [F.Full] (X Y : FDModCat R H) : F.map (0 : X ⟶ Y) = 0 := by
  let Z := zeroObj R H
  obtain ⟨g, hg⟩ := F.map_surjective (0 : F.obj Z ⟶ F.obj Z)
  have hid0 : F.map (𝟙 Z) = 0 := (hom_ext' fun _ ↦ Subsingleton.elim _ _ : g = 𝟙 Z) ▸ hg
  have h0 : (0 : X ⟶ Y) = (0 : X ⟶ Z) ≫ 𝟙 Z ≫ (0 : Z ⟶ Y) := hom_ext' fun _ ↦ rfl
  rw [h0, F.map_comp, F.map_comp, hid0, Limits.zero_comp, Limits.comp_zero]

/-- Every full and faithful functor out of `Bialgebra.FDModCat R H` into a preadditive category is
additive, reconstructed from the binary biproduct equations on `piConst 2 X`. -/
instance instAdditiveOfFullFaithful {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : FDModCat R H ⥤ D) [F.Full] [F.Faithful] : F.Additive where
  map_add {X Y f g} := by
    let fam : Fin 2 → FDModCat R H := fun _ ↦ X
    let P₂ := piObj fam; let ι₀ := piSingle fam 0; let ι₁ := piSingle fam 1
    let π₀ := piProj fam 0; let π₁ := piProj fam 1
    have hsum : π₀ ≫ ι₀ + π₁ ≫ ι₁ = 𝟙 P₂ := by
      simpa [P₂, ι₀, ι₁, π₀, π₁, Fin.sum_univ_two] using sum_piProj_comp_piSingle fam
    have h00 : F.map ι₀ ≫ F.map π₀ = 𝟙 (F.obj X) := by
      rw [← F.map_comp, piSingle_comp_piProj_same, F.map_id]
    have h01 : F.map ι₀ ≫ F.map π₁ = 0 := by
      rw [← F.map_comp, piSingle_comp_piProj_of_ne fam (by decide), map_zero_of_full F]
    have h10 : F.map ι₁ ≫ F.map π₀ = 0 := by
      rw [← F.map_comp, piSingle_comp_piProj_of_ne fam (by decide), map_zero_of_full F]
    have h11 : F.map ι₁ ≫ F.map π₁ = 𝟙 (F.obj X) := by
      rw [← F.map_comp, piSingle_comp_piProj_same, F.map_id]
    obtain ⟨e₀, he₀⟩ := F.map_surjective (F.map π₀ ≫ F.map ι₀ + F.map π₁ ≫ F.map ι₁)
    have hι₀ : ι₀ ≫ e₀ = ι₀ := F.map_injective <| by
      rw [F.map_comp, he₀, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        h00, h01, Category.id_comp, Limits.zero_comp, add_zero]
    have hι₁ : ι₁ ≫ e₀ = ι₁ := F.map_injective <| by
      rw [F.map_comp, he₀, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        h10, h11, Limits.zero_comp, Category.id_comp, zero_add]
    have he₀_id : e₀ = 𝟙 P₂ := by
      calc e₀ = (π₀ ≫ ι₀ + π₁ ≫ ι₁) ≫ e₀ := by rw [hsum, Category.id_comp]
        _ = π₀ ≫ (ι₀ ≫ e₀) + π₁ ≫ (ι₁ ≫ e₀) := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc]
        _ = 𝟙 P₂ := by rw [hι₀, hι₁, hsum]
    have heD : F.map π₀ ≫ F.map ι₀ + F.map π₁ ≫ F.map ι₁ = 𝟙 (F.obj P₂) :=
      he₀.symm.trans (by rw [he₀_id, F.map_id])
    let δ : X ⟶ P₂ := ι₀ + ι₁; let σ : P₂ ⟶ Y := π₀ ≫ f + π₁ ≫ g
    have hδ₀ : F.map δ ≫ F.map π₀ = 𝟙 (F.obj X) := by
      rw [← F.map_comp]; dsimp only [δ]
      rw [Preadditive.add_comp, piSingle_comp_piProj_same,
        piSingle_comp_piProj_of_ne fam (by decide), add_zero, F.map_id]
    have hδ₁ : F.map δ ≫ F.map π₁ = 𝟙 (F.obj X) := by
      rw [← F.map_comp]; dsimp only [δ]
      rw [Preadditive.add_comp, piSingle_comp_piProj_of_ne fam (by decide),
        piSingle_comp_piProj_same, zero_add, F.map_id]
    have hσ₀ : ι₀ ≫ σ = f := by
      dsimp only [σ]; rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        piSingle_comp_piProj_same, piSingle_comp_piProj_of_ne fam (by decide),
        Category.id_comp, Limits.zero_comp, add_zero]
    have hσ₁ : ι₁ ≫ σ = g := by
      dsimp only [σ]; rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        piSingle_comp_piProj_of_ne fam (by decide), piSingle_comp_piProj_same,
        Limits.zero_comp, Category.id_comp, zero_add]
    have hδσ : δ ≫ σ = f + g := by dsimp only [δ]; rw [Preadditive.add_comp, hσ₀, hσ₁]
    calc F.map (f + g) = F.map δ ≫ (F.map π₀ ≫ F.map ι₀ + F.map π₁ ≫ F.map ι₁) ≫ F.map σ := by
          rw [heD, Category.id_comp, ← F.map_comp, hδσ]
      _ = (F.map δ ≫ F.map π₀) ≫ (F.map ι₀ ≫ F.map σ) +
            (F.map δ ≫ F.map π₁) ≫ (F.map ι₁ ≫ F.map σ) := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      _ = F.map f + F.map g := by
          rw [hδ₀, hδ₁, Category.id_comp, Category.id_comp, ← F.map_comp, ← F.map_comp, hσ₀, hσ₁]

/-- `R`-linear isomorphism of hom-spaces `(X ⟶ Y) ≃ₗ[R] (E.functor.obj X ⟶ E.functor.obj Y)`
induced by an `R`-linear categorical equivalence `E : FDModCat R H ≌ FDModCat R H'`. -/
@[expose] noncomputable def homLinearEquiv {H' : Type v'} [Ring H'] [Algebra R H']
    (E : FDModCat R H ≌ FDModCat R H') [E.functor.Linear R] (X Y : FDModCat R H) :
    (X ⟶ Y) ≃ₗ[R] (E.functor.obj X ⟶ E.functor.obj Y) :=
  LinearEquiv.ofBijective (E.functor.mapLinearMap R)
    ⟨E.functor.map_injective, E.functor.map_surjective⟩

@[simp, grind =] theorem homLinearEquiv_apply {H' : Type v'} [Ring H'] [Algebra R H']
    (E : FDModCat R H ≌ FDModCat R H') [E.functor.Linear R] {X Y : FDModCat R H} (f : X ⟶ Y) :
    homLinearEquiv E X Y f = E.functor.map f := rfl

/-- Canonical natural isomorphism `(comapAlgHom g ⋙ comapAlgHom f) ≅ comapAlgHom (g.comp f)` for
composable `R`-algebra homomorphisms `f : H'' →ₐ[R] H'` and `g : H' →ₐ[R] H`. -/
@[expose] def comapAlgHomCompIso {H' H'' : Type v} [Ring H'] [Algebra R H']
    [Ring H''] [Algebra R H''] (f : H'' →ₐ[R] H') (g : H' →ₐ[R] H) :
    comapAlgHom g ⋙ comapAlgHom f ≅ comapAlgHom (g.comp f) :=
  NatIso.ofComponents (fun _ ↦ isoOfLinearEquiv
      ⟨⟨⟨fun x ↦ ⟨x.val.val⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
       fun y ↦ ⟨⟨y.val⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩) (fun _ ↦ hom_ext' fun _ ↦ rfl)

theorem val_comapAlgHomCompIso_hom_app {H' H'' : Type v} [Ring H'] [Algebra R H']
    [Ring H''] [Algebra R H''] (f : H'' →ₐ[R] H') (g : H' →ₐ[R] H) (V : FDModCat R H)
    (x : ↑((comapAlgHom g ⋙ comapAlgHom f).obj V)) :
    (((comapAlgHomCompIso f g).hom.app V).hom x).val = x.val.val := rfl

theorem val_comapAlgHomCompIso_inv_app {H' H'' : Type v} [Ring H'] [Algebra R H']
    [Ring H''] [Algebra R H''] (f : H'' →ₐ[R] H') (g : H' →ₐ[R] H) (V : FDModCat R H)
    (y : ↑((comapAlgHom (g.comp f)).obj V)) :
    ((((comapAlgHomCompIso f g).inv.app V).hom y).val).val = y.val := rfl

end AdditiveAndRestriction

end Bialgebra.FDModCat

/-! ### 2. Three-Factor Tensor Pair Action and Unitor/Pentagon Identities -/

namespace HopfAlgebra

open Bialgebra

section TripleTensorAction

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]

private lemma linearMap_eq_of_tmul {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {f g : M ⊗[R] N →ₗ[R] P} (h : ∀ m n, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n)) (z : M ⊗[R] N) :
    f z = g z :=
  congrArg (fun φ : M ⊗[R] N →ₗ[R] P ↦ φ z) (TensorProduct.ext' h)

/-- `tensorRLinearEquiv` intertwines `f ⊗ₘ g` with `TensorProduct.map`. -/
theorem tensorRLinearEquiv_tensorHom {V₁ W₁ V₂ W₂ : FDModCat R H}
    (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂) (z : ↑(V₁ ⊗ V₂)) :
    FDModCat.tensorRLinearEquiv W₁ W₂ ((f ⊗ₘ g).hom z) =
      TensorProduct.map (f.hom.restrictScalars R) (g.hom.restrictScalars R)
        (FDModCat.tensorRLinearEquiv V₁ V₂ z) := by
  let lhs : ↑V₁ ⊗[R] ↑V₂ →ₗ[R] ↑W₁ ⊗[R] ↑W₂ :=
    (FDModCat.tensorRLinearEquiv W₁ W₂).toLinearMap ∘ₗ
      ((f ⊗ₘ g).hom.restrictScalars R) ∘ₗ (FDModCat.tensorRLinearEquiv V₁ V₂).symm.toLinearMap
  simpa [lhs] using linearMap_eq_of_tmul (f := lhs)
    (g := TensorProduct.map (f.hom.restrictScalars R) (g.hom.restrictScalars R))
    (fun _ _ ↦ by simp [lhs]) (FDModCat.tensorRLinearEquiv V₁ V₂ z)

private lemma tensorRLinearEquiv_whiskerRight {V₁ V₂ : FDModCat R H} (f : V₁ ⟶ V₂)
    (W : FDModCat R H) (z : ↑(V₁ ⊗ W)) :
    FDModCat.tensorRLinearEquiv V₂ W ((f ▷ W).hom z) =
      TensorProduct.map (f.hom.restrictScalars R) LinearMap.id
        (FDModCat.tensorRLinearEquiv V₁ W z) := by
  simpa [← MonoidalCategory.tensorHom_id] using tensorRLinearEquiv_tensorHom f (𝟙 W) z

private lemma tensorRLinearEquiv_whiskerLeft (V : FDModCat R H) {W₁ W₂ : FDModCat R H}
    (g : W₁ ⟶ W₂) (z : ↑(V ⊗ W₁)) :
    FDModCat.tensorRLinearEquiv V W₂ ((V ◁ g).hom z) =
      TensorProduct.map LinearMap.id (g.hom.restrictScalars R)
        (FDModCat.tensorRLinearEquiv V W₁ z) := by
  simpa [← MonoidalCategory.id_tensorHom] using tensorRLinearEquiv_tensorHom (𝟙 V) g z

/-- Diagonal `R`-algebra action of `H ⊗[R] (H ⊗[R] H)` on `U ⊗[R] (V ⊗[R] W)`. -/
@[expose] noncomputable def tensorTripleAction (U V W : FDModCat R H) :
    H ⊗[R] (H ⊗[R] H) →ₐ[R] Module.End R (U ⊗[R] (V ⊗[R] W)) :=
  (Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul R R U)
      (TauCeti.BialgebraModule.tensorPairAction R V W))

/-- Action of a pure three-fold tensor on `u ⊗ₜ (v ⊗ₜ w)`. -/
@[simp] theorem tensorTripleAction_tmul (U V W : FDModCat R H) (a b c : H)
    (u : U) (v : V) (w : W) :
    tensorTripleAction U V W (a ⊗ₜ[R] (b ⊗ₜ[R] c)) (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
      (a • u) ⊗ₜ[R] ((b • v) ⊗ₜ[R] (c • w)) := by
  simp [tensorTripleAction, Module.endTensorEndAlgHom]

/-- Canonical `R`-linear equivalence `↑(U ⊗ (V ⊗ W)) ≃ₗ[R] U ⊗[R] (V ⊗[R] W)`. -/
@[expose] noncomputable def tripleRightEquiv (U V W : FDModCat R H) :
    ↑(U ⊗ (V ⊗ W)) ≃ₗ[R] U ⊗[R] (V ⊗[R] W) :=
  (FDModCat.tensorRLinearEquiv U (V ⊗ W)).trans
    (TensorProduct.congr (LinearEquiv.refl R U) (FDModCat.tensorRLinearEquiv V W))

private lemma tripleRightEquiv_associator_hom (U V W : FDModCat R H) (z : ↑((U ⊗ V) ⊗ W)) :
    tripleRightEquiv U V W ((α_ U V W).hom.hom z) =
      TensorProduct.assoc R U V W
        ((TensorProduct.congr (FDModCat.tensorRLinearEquiv U V) (LinearEquiv.refl R W))
          (FDModCat.tensorRLinearEquiv (U ⊗ V) W z)) := by
  let eL : ↑((U ⊗ V) ⊗ W) ≃ₗ[R] (↑U ⊗[R] ↑V) ⊗[R] ↑W :=
    (FDModCat.tensorRLinearEquiv (U ⊗ V) W).trans
      (TensorProduct.congr (FDModCat.tensorRLinearEquiv U V) (LinearEquiv.refl R W))
  let lhs : (↑U ⊗[R] ↑V) ⊗[R] ↑W →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) :=
    (tripleRightEquiv U V W).toLinearMap ∘ₗ ((α_ U V W).hom.hom.restrictScalars R) ∘ₗ
      eL.symm.toLinearMap
  have h : lhs = (TensorProduct.assoc R U V W).toLinearMap :=
    TensorProduct.ext_threefold fun u v w ↦ by simp [lhs, eL, tripleRightEquiv]
  have hz := congrArg (fun φ : (↑U ⊗[R] ↑V) ⊗[R] ↑W →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) ↦ φ (eL z)) h
  change (tripleRightEquiv U V W) ((α_ U V W).hom.hom (eL.symm (eL z))) =
      TensorProduct.assoc R U V W (eL z) at hz
  rwa [LinearEquiv.symm_apply_apply] at hz

private lemma assoc_tensorPairAction_left (U V W : FDModCat R H) (t : H ⊗[R] H)
    (x : U ⊗[R] V) (w : W) :
    TensorProduct.assoc R U V W (TauCeti.BialgebraModule.tensorPairAction R U V t x ⊗ₜ[R] w) =
      tensorTripleAction U V W (Algebra.TensorProduct.assoc R R R H H H (t ⊗ₜ[R] (1 : H)))
        (TensorProduct.assoc R U V W (x ⊗ₜ[R] w)) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul,
      map_add, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, ← map_add, ← map_add,
        ← TensorProduct.add_tmul]
    | tmul u v => simp

private lemma assoc_tensorPairAction_outer_left (U V W : FDModCat R H) (s : H ⊗[R] H)
    (y : ↑(U ⊗ V) ⊗[R] W) :
    TensorProduct.assoc R U V W
        ((TensorProduct.congr (FDModCat.tensorRLinearEquiv U V) (LinearEquiv.refl R W))
          (TauCeti.BialgebraModule.tensorPairAction R (U ⊗ V : FDModCat R H) W s y)) =
      tensorTripleAction U V W
        (Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H s))
        (TensorProduct.assoc R U V W
          ((TensorProduct.congr (FDModCat.tensorRLinearEquiv U V) (LinearEquiv.refl R W)) y)) := by
  induction s using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂, map_add, map_add, map_add,
      LinearMap.add_apply]
  | tmul a c =>
    let eL : ↑(U ⊗ V) ⊗[R] ↑W ≃ₗ[R] (↑U ⊗[R] ↑V) ⊗[R] ↑W :=
      TensorProduct.congr (FDModCat.tensorRLinearEquiv U V) (LinearEquiv.refl R W)
    let lhs : (↑U ⊗[R] ↑V) ⊗[R] ↑W →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) :=
      (TensorProduct.assoc R U V W).toLinearMap ∘ₗ eL.toLinearMap ∘ₗ
        TauCeti.BialgebraModule.tensorPairAction R (U ⊗ V : FDModCat R H) W (a ⊗ₜ[R] c) ∘ₗ
        eL.symm.toLinearMap
    let rhs : (↑U ⊗[R] ↑V) ⊗[R] ↑W →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) :=
      tensorTripleAction U V W (Algebra.TensorProduct.assoc R R R H H H
        ((Coalgebra.comul (R := R)).rTensor H (a ⊗ₜ[R] c))) ∘ₗ
        (TensorProduct.assoc R U V W).toLinearMap
    have h : lhs = rhs := TensorProduct.ext_threefold fun u v w ↦ by
      simp only [lhs, rhs, eL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.congr_symm,
        TensorProduct.congr_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
        FDModCat.tensorRLinearEquiv_symm_tmul, TauCeti.BialgebraModule.tensorPairAction_tmul,
        FDModCat.tensorRLinearEquiv_smul, FDModCat.tensorRLinearEquiv_tmul,
        TauCeti.BialgebraModule.tensorAction_apply, LinearMap.rTensor_tmul,
          TensorProduct.assoc_tmul]
      refine TensorProduct.inductionOn (Coalgebra.comul (R := R) a) (fun p q ↦ by simp)
        fun _ _ hp hq ↦ by
          rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul, map_add, hp, hq,
            TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply]
    have hy := congrArg (fun φ : (↑U ⊗[R] ↑V) ⊗[R] ↑W →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) ↦ φ (eL y)) h
    change TensorProduct.assoc R U V W
        (eL (TauCeti.BialgebraModule.tensorPairAction R (U ⊗ V : FDModCat R H) W (a ⊗ₜ[R] c)
          (eL.symm (eL y)))) =
      tensorTripleAction U V W (Algebra.TensorProduct.assoc R R R H H H
        ((Coalgebra.comul (R := R)).rTensor H (a ⊗ₜ[R] c))) (TensorProduct.assoc R U V W (eL y))
      at hy
    rwa [LinearEquiv.symm_apply_apply] at hy

private lemma tensorPairAction_inner_right (U V W : FDModCat R H) (t : H ⊗[R] H)
    (u : U) (y : V ⊗[R] W) :
    u ⊗ₜ[R] TauCeti.BialgebraModule.tensorPairAction R V W t y =
      tensorTripleAction U V W ((1 : H) ⊗ₜ[R] t) (u ⊗ₜ[R] y) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add, h₁, h₂, TensorProduct.tmul_add,
      map_add, LinearMap.add_apply]
  | tmul b c =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      rw [map_add, TensorProduct.tmul_add, hx, hy, ← map_add, ← TensorProduct.tmul_add]
    | tmul v w => simp

private lemma tensorPairAction_outer_right (U V W : FDModCat R H) (s : H ⊗[R] H)
    (z : U ⊗[R] ↑(V ⊗ W)) :
    (TensorProduct.congr (LinearEquiv.refl R U) (FDModCat.tensorRLinearEquiv V W))
        (TauCeti.BialgebraModule.tensorPairAction R U (V ⊗ W : FDModCat R H) s z) =
      tensorTripleAction U V W ((Coalgebra.comul (R := R)).lTensor H s)
        ((TensorProduct.congr (LinearEquiv.refl R U) (FDModCat.tensorRLinearEquiv V W)) z) := by
  induction s using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, map_add, LinearMap.add_apply]
  | tmul a b =>
    let eR : ↑U ⊗[R] ↑(V ⊗ W) ≃ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) :=
      TensorProduct.congr (LinearEquiv.refl R U) (FDModCat.tensorRLinearEquiv V W)
    let lhs : ↑U ⊗[R] (↑V ⊗[R] ↑W) →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) :=
      eR.toLinearMap ∘ₗ
        TauCeti.BialgebraModule.tensorPairAction R U (V ⊗ W : FDModCat R H) (a ⊗ₜ[R] b) ∘ₗ
        eR.symm.toLinearMap
    let rhs : ↑U ⊗[R] (↑V ⊗[R] ↑W) →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) :=
      tensorTripleAction U V W ((Coalgebra.comul (R := R)).lTensor H (a ⊗ₜ[R] b))
    have h : lhs = rhs := TensorProduct.ext_threefold' fun u v w ↦ by
      simp only [lhs, rhs, eR, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.congr_symm,
        TensorProduct.congr_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
        FDModCat.tensorRLinearEquiv_symm_tmul, TauCeti.BialgebraModule.tensorPairAction_tmul,
        FDModCat.tensorRLinearEquiv_smul, FDModCat.tensorRLinearEquiv_tmul,
        TauCeti.BialgebraModule.tensorAction_apply, LinearMap.lTensor_tmul]
      refine TensorProduct.inductionOn (Coalgebra.comul (R := R) b) (fun p q ↦ by simp)
        fun _ _ hp hq ↦ by
          rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hp, hq,
            TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    have hz := congrArg (fun φ : ↑U ⊗[R] (↑V ⊗[R] ↑W) →ₗ[R] ↑U ⊗[R] (↑V ⊗[R] ↑W) ↦ φ (eR z)) h
    change eR (TauCeti.BialgebraModule.tensorPairAction R U (V ⊗ W : FDModCat R H) (a ⊗ₜ[R] b)
        (eR.symm (eR z))) =
      tensorTripleAction U V W ((Coalgebra.comul (R := R)).lTensor H (a ⊗ₜ[R] b)) (eR z) at hz
    rwa [LinearEquiv.symm_apply_apply] at hz

/-- Left-associated pentagon evaluation of `tensorPairAction` under `tripleRightEquiv`. -/
theorem tripleRightEquiv_pentagon_lhs (U V W : FDModCat R H) (t : H ⊗[R] H)
    (u : U) (v : V) (w : W) :
    tripleRightEquiv U V W ((α_ U V W).hom.hom ((FDModCat.tensorRLinearEquiv (U ⊗ V) W).symm
        (TauCeti.BialgebraModule.tensorPairAction R (U ⊗ V : FDModCat R H) W t
          ((FDModCat.tensorRLinearEquiv U V).symm
            (TauCeti.BialgebraModule.tensorPairAction R U V t (u ⊗ₜ[R] v)) ⊗ₜ[R] w)))) =
      tensorTripleAction U V W (Algebra.TensorProduct.assoc R R R H H H
        ((Coalgebra.comul (R := R)).rTensor H t * (t ⊗ₜ[R] (1 : H))))
        (u ⊗ₜ[R] (v ⊗ₜ[R] w)) := by
  rw [tripleRightEquiv_associator_hom, LinearEquiv.apply_symm_apply,
    assoc_tensorPairAction_outer_left, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply,
    LinearEquiv.refl_apply, assoc_tensorPairAction_left]
  change (tensorTripleAction U V W (Algebra.TensorProduct.assoc R R R H H H
      ((Coalgebra.comul (R := R)).rTensor H t)) *
    tensorTripleAction U V W (Algebra.TensorProduct.assoc R R R H H H (t ⊗ₜ[R] (1 : H))))
      (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = _
  rw [← map_mul, ← map_mul (Algebra.TensorProduct.assoc R R R H H H)]

/-- Right-associated pentagon evaluation of `tensorPairAction` under `tripleRightEquiv`. -/
theorem tripleRightEquiv_pentagon_rhs (U V W : FDModCat R H) (t : H ⊗[R] H)
    (u : U) (v : V) (w : W) :
    tripleRightEquiv U V W ((FDModCat.tensorRLinearEquiv U (V ⊗ W)).symm
        (TauCeti.BialgebraModule.tensorPairAction R U (V ⊗ W : FDModCat R H) t
          (u ⊗ₜ[R] (FDModCat.tensorRLinearEquiv V W).symm
            (TauCeti.BialgebraModule.tensorPairAction R V W t (v ⊗ₜ[R] w))))) =
      tensorTripleAction U V W ((Coalgebra.comul (R := R)).lTensor H t * ((1 : H) ⊗ₜ[R] t))
        (u ⊗ₜ[R] (v ⊗ₜ[R] w)) := by
  dsimp only [tripleRightEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, tensorPairAction_outer_right, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply, tensorPairAction_inner_right]
  change (tensorTripleAction U V W ((Coalgebra.comul (R := R)).lTensor H t) *
      tensorTripleAction U V W ((1 : H) ⊗ₜ[R] t)) (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = _
  rw [← map_mul]

/-- Underlying map of `(λ_ X).hom` via `TensorProduct.lid` and `unitRLinearEquiv`. -/
theorem leftUnitor_hom_eq_lid (X : FDModCat R H) (z : ↑(𝟙_ (FDModCat R H) ⊗ X)) :
    (λ_ X).hom.hom z = TensorProduct.lid R X
      (TensorProduct.map FDModCat.unitRLinearEquiv.toLinearMap LinearMap.id
        (FDModCat.tensorRLinearEquiv (𝟙_ (FDModCat R H)) X z)) := by
  let lhs : ↑(𝟙_ (FDModCat R H)) ⊗[R] ↑X →ₗ[R] ↑X :=
    ((λ_ X).hom.hom.restrictScalars R) ∘ₗ
      (FDModCat.tensorRLinearEquiv (𝟙_ (FDModCat R H)) X).symm.toLinearMap
  let rhs : ↑(𝟙_ (FDModCat R H)) ⊗[R] ↑X →ₗ[R] ↑X :=
    (TensorProduct.lid R X).toLinearMap ∘ₗ
      TensorProduct.map FDModCat.unitRLinearEquiv.toLinearMap LinearMap.id
  simpa [lhs, rhs] using linearMap_eq_of_tmul (f := lhs) (g := rhs) (fun _ _ ↦ by simp [lhs, rhs])
    (FDModCat.tensorRLinearEquiv (𝟙_ (FDModCat R H)) X z)

/-- Underlying map of `(ρ_ X).hom` via `TensorProduct.rid` and `unitRLinearEquiv`. -/
theorem rightUnitor_hom_eq_rid (X : FDModCat R H) (z : ↑(X ⊗ 𝟙_ (FDModCat R H))) :
    (ρ_ X).hom.hom z = TensorProduct.rid R X
      (TensorProduct.map LinearMap.id FDModCat.unitRLinearEquiv.toLinearMap
        (FDModCat.tensorRLinearEquiv X (𝟙_ (FDModCat R H)) z)) := by
  let lhs : ↑X ⊗[R] ↑(𝟙_ (FDModCat R H)) →ₗ[R] ↑X :=
    ((ρ_ X).hom.hom.restrictScalars R) ∘ₗ
      (FDModCat.tensorRLinearEquiv X (𝟙_ (FDModCat R H))).symm.toLinearMap
  let rhs : ↑X ⊗[R] ↑(𝟙_ (FDModCat R H)) →ₗ[R] ↑X :=
    (TensorProduct.rid R X).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id FDModCat.unitRLinearEquiv.toLinearMap
  simpa [lhs, rhs] using linearMap_eq_of_tmul (f := lhs) (g := rhs) (fun _ _ ↦ by simp [lhs, rhs])
    (FDModCat.tensorRLinearEquiv X (𝟙_ (FDModCat R H)) z)

/-- Left-unitor contraction of `tensorPairAction` on `𝟙_ ⊗ X`. -/
theorem lid_unitRLinearEquiv_tensorPairAction (X : FDModCat R H) (t : H ⊗[R] H)
    (r : ↑(𝟙_ (FDModCat R H))) (x : X) :
    TensorProduct.lid R X (TensorProduct.map FDModCat.unitRLinearEquiv.toLinearMap LinearMap.id
        (TauCeti.BialgebraModule.tensorPairAction R (𝟙_ (FDModCat R H)) X t (r ⊗ₜ[R] x))) =
      FDModCat.unitRLinearEquiv r • ((TensorProduct.lid R H).toLinearMap
        (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id t) • x) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂, map_add, map_add, add_smul,
      smul_add]
  | tmul a b =>
    simp only [TauCeti.BialgebraModule.tensorPairAction_tmul, TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, FDModCat.unitRLinearEquiv_smul, LinearMap.id_apply,
      TensorProduct.lid_tmul]
    rw [mul_comm (Coalgebra.counit (R := R) a), mul_smul, smul_assoc]

/-- Right-unitor contraction of `tensorPairAction` on `X ⊗ 𝟙_`. -/
theorem rid_unitRLinearEquiv_tensorPairAction (X : FDModCat R H) (t : H ⊗[R] H)
    (x : X) (r : ↑(𝟙_ (FDModCat R H))) :
    TensorProduct.rid R X (TensorProduct.map LinearMap.id FDModCat.unitRLinearEquiv.toLinearMap
        (TauCeti.BialgebraModule.tensorPairAction R X (𝟙_ (FDModCat R H)) t (x ⊗ₜ[R] r))) =
      FDModCat.unitRLinearEquiv r • ((TensorProduct.rid R H).toLinearMap
        (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) t) • x) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂, map_add, map_add, add_smul,
      smul_add]
  | tmul a b =>
    simp only [TauCeti.BialgebraModule.tensorPairAction_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap, FDModCat.unitRLinearEquiv_smul,
      TensorProduct.rid_tmul]
    rw [mul_comm (Coalgebra.counit (R := R) b), mul_smul, smul_assoc]

end TripleTensorAction

/-! ### 3. Twisted Monoidal Equivalence Induced by a Drinfeld Twist -/

namespace TwistCocycle

section TwistedMonoidalEquiv

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]

private noncomputable def twistUnitLinearEquivOf {B : Type v} [Ring B] [Bialgebra R B]
    (eB : B ≃ₐ[R] H)
    (hcounit : ∀ b : B, Coalgebra.counit (R := R) (eB b) = Coalgebra.counit (R := R) b) :
    ↑(𝟙_ (FDModCat R B)) ≃ₗ[B] ↑((FDModCat.comapAlgHom eB.toAlgHom).obj (𝟙_ (FDModCat R H))) :=
  let cU := FDModCat.comapObjRLinearEquiv eB.toAlgHom (𝟙_ (FDModCat R H))
  let eR := FDModCat.unitRLinearEquiv.trans (FDModCat.unitRLinearEquiv.symm.trans cU.symm)
  { __ := eR
    map_smul' := fun x r ↦ cU.injective <| FDModCat.unitRLinearEquiv.injective <| by
      have heR : ∀ y, FDModCat.unitRLinearEquiv (cU (eR y)) = FDModCat.unitRLinearEquiv y :=
        fun y ↦ by dsimp only [eR, LinearEquiv.trans_apply]; rw [LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
      change FDModCat.unitRLinearEquiv (cU (eR (x • r))) =
        FDModCat.unitRLinearEquiv (cU (x • eR r))
      rw [FDModCat.comapObjRLinearEquiv_smul, heR, FDModCat.unitRLinearEquiv_smul,
        FDModCat.unitRLinearEquiv_smul, heR]
      exact congrArg (· * FDModCat.unitRLinearEquiv r) (hcounit x).symm }

private lemma unitRLinearEquiv_val_twistUnitLinearEquivOf {B : Type v} [Ring B] [Bialgebra R B]
    (eB : B ≃ₐ[R] H)
    (hcounit : ∀ b : B, Coalgebra.counit (R := R) (eB b) = Coalgebra.counit (R := R) b)
    (r : ↑(𝟙_ (FDModCat R B))) :
    FDModCat.unitRLinearEquiv (FDModCat.comapObjRLinearEquiv eB.toAlgHom (𝟙_ (FDModCat R H))
        (twistUnitLinearEquivOf eB hcounit r)) = FDModCat.unitRLinearEquiv r :=
  LinearEquiv.apply_symm_apply FDModCat.unitRLinearEquiv (FDModCat.unitRLinearEquiv r)

private noncomputable def unitPairActionEquiv (U : (H ⊗[R] H)ˣ) (V W : FDModCat R H) :
    (V ⊗[R] W) ≃ₗ[R] (V ⊗[R] W) :=
  LinearEquiv.ofLinearMap
    (TauCeti.BialgebraModule.tensorPairAction R V W U.val)
    (TauCeti.BialgebraModule.tensorPairAction R V W U.inv)
    (LinearMap.ext fun z ↦ by
      change (TauCeti.BialgebraModule.tensorPairAction R V W U.val *
        TauCeti.BialgebraModule.tensorPairAction R V W U.inv) z = z
      rw [← map_mul, U.val_inv, map_one]; rfl)
    (LinearMap.ext fun z ↦ by
      change (TauCeti.BialgebraModule.tensorPairAction R V W U.inv *
        TauCeti.BialgebraModule.tensorPairAction R V W U.val) z = z
      rw [← map_mul, U.inv_val, map_one]; rfl)

private noncomputable def twistTensorLinearEquivOf {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (eB : B ≃ₐ[R] H)
    (hcomul : ∀ b : B,
      TensorProduct.map eB.toLinearMap eB.toLinearMap (Coalgebra.comul (R := R) b) =
        J.val.inv * Coalgebra.comul (R := R) (eB b) * J.val.val)
    (V W : FDModCat R H) :
    ↑(((FDModCat.comapAlgHom eB.toAlgHom).obj V ⊗
        (FDModCat.comapAlgHom eB.toAlgHom).obj W : FDModCat R B)) ≃ₗ[B]
      ↑((FDModCat.comapAlgHom eB.toAlgHom).obj (V ⊗ W)) :=
  let fA := eB.toAlgHom; let cV := FDModCat.comapObjRLinearEquiv fA V
  let cW := FDModCat.comapObjRLinearEquiv fA W
  let cVW := FDModCat.comapObjRLinearEquiv fA (V ⊗ W : FDModCat R H)
  let eT' := FDModCat.tensorRLinearEquiv ((FDModCat.comapAlgHom fA).obj V)
    ((FDModCat.comapAlgHom fA).obj W)
  let cgr := TensorProduct.congr cV cW; let eJ := unitPairActionEquiv J.val V W
  let eT := FDModCat.tensorRLinearEquiv V W
  let eR := eT'.trans (cgr.trans (eJ.trans (eT.symm.trans cVW.symm)))
  have heR : ∀ z, eT (cVW (eR z)) =
      TauCeti.BialgebraModule.tensorPairAction R V W J.val.val (cgr (eT' z)) := fun _ ↦ by
    dsimp only [eR, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl
  have hcgr_act : ∀ (t : B ⊗[R] B)
      (u : ↑((FDModCat.comapAlgHom fA).obj V) ⊗[R] ↑((FDModCat.comapAlgHom fA).obj W)),
      cgr (TauCeti.BialgebraModule.tensorPairAction R _ _ t u) =
        TauCeti.BialgebraModule.tensorPairAction R V W
          (TensorProduct.map eB.toLinearMap eB.toLinearMap t) (cgr u) :=
    fun t u ↦ TensorProduct.inductionOn t
      (fun p q ↦ linearMap_eq_of_tmul
        (f := cgr.toLinearMap ∘ₗ TauCeti.BialgebraModule.tensorPairAction R _ _ (p ⊗ₜ[R] q))
        (g := TauCeti.BialgebraModule.tensorPairAction R V W
            (TensorProduct.map eB.toLinearMap eB.toLinearMap (p ⊗ₜ[R] q)) ∘ₗ cgr.toLinearMap)
        (fun _ _ ↦ by simp [cgr]; rfl) u)
      fun _ _ h₁ h₂ ↦ by
        rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, map_add, LinearMap.add_apply]
  { __ := eR
    map_smul' := fun x z ↦ cVW.injective <| eT.injective <| by
      change eT (cVW (eR (x • z))) = eT (cVW (x • eR z))
      rw [FDModCat.comapObjRLinearEquiv_smul, heR, FDModCat.tensorRLinearEquiv_smul,
        TauCeti.BialgebraModule.tensorAction_apply, hcgr_act, hcomul,
        FDModCat.tensorRLinearEquiv_smul, TauCeti.BialgebraModule.tensorAction_apply, heR]
      change (TauCeti.BialgebraModule.tensorPairAction R V W J.val.val *
          TauCeti.BialgebraModule.tensorPairAction R V W
            (J.val.inv * Coalgebra.comul (R := R) (eB x) * J.val.val)) (cgr (eT' z)) =
        (TauCeti.BialgebraModule.tensorPairAction R V W (Coalgebra.comul (R := R) (eB x)) *
          TauCeti.BialgebraModule.tensorPairAction R V W J.val.val) (cgr (eT' z))
      rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, J.val.val_inv, one_mul] }

private lemma twistTensorLinearEquivOf_tmul_val {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (eB : B ≃ₐ[R] H)
    (hcomul : ∀ b : B,
      TensorProduct.map eB.toLinearMap eB.toLinearMap (Coalgebra.comul (R := R) b) =
        J.val.inv * Coalgebra.comul (R := R) (eB b) * J.val.val)
    (V W : FDModCat R H)
    (x : ↑((FDModCat.comapAlgHom eB.toAlgHom).obj V))
    (y : ↑((FDModCat.comapAlgHom eB.toAlgHom).obj W)) :
    FDModCat.comapObjRLinearEquiv eB.toAlgHom (V ⊗ W)
        (twistTensorLinearEquivOf J eB hcomul V W (FDModCat.tmul x y)) =
      (FDModCat.tensorRLinearEquiv V W).symm (TauCeti.BialgebraModule.tensorPairAction R V W
        J.val.val (FDModCat.comapObjRLinearEquiv eB.toAlgHom V x ⊗ₜ[R]
          FDModCat.comapObjRLinearEquiv eB.toAlgHom W y)) := by
  change FDModCat.comapObjRLinearEquiv eB.toAlgHom (V ⊗ W)
      ((FDModCat.comapObjRLinearEquiv eB.toAlgHom (V ⊗ W)).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change (FDModCat.tensorRLinearEquiv V W).symm (TauCeti.BialgebraModule.tensorPairAction R V W
      J.val.val (TensorProduct.congr (FDModCat.comapObjRLinearEquiv eB.toAlgHom V)
        (FDModCat.comapObjRLinearEquiv eB.toAlgHom W) (FDModCat.tensorRLinearEquiv
          ((FDModCat.comapAlgHom eB.toAlgHom).obj V) ((FDModCat.comapAlgHom eB.toAlgHom).obj W)
          (FDModCat.tmul x y)))) = _
  rw [FDModCat.tensorRLinearEquiv_tmul, TensorProduct.congr_tmul]

private noncomputable def coreMonoidalOfTwistAlgEquiv {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (eB : B ≃ₐ[R] H)
    (hcounit : ∀ b : B, Coalgebra.counit (R := R) (eB b) = Coalgebra.counit (R := R) b)
    (hcomul : ∀ b : B,
      TensorProduct.map eB.toLinearMap eB.toLinearMap (Coalgebra.comul (R := R) b) =
        J.val.inv * Coalgebra.comul (R := R) (eB b) * J.val.val) :
    (FDModCat.comapAlgHom eB.toAlgHom).CoreMonoidal where
  εIso := FDModCat.isoOfLinearEquiv (twistUnitLinearEquivOf eB hcounit)
  μIso V W := FDModCat.isoOfLinearEquiv (twistTensorLinearEquivOf J eB hcomul V W)
  μIso_hom_natural_left {V₁ V₂} f W := FDModCat.hom_tensor_ext fun x y ↦
    (FDModCat.comapObjRLinearEquiv eB.toAlgHom (V₂ ⊗ W)).injective <|
      (FDModCat.tensorRLinearEquiv V₂ W).injective <| by
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerRight_tmul,
          FDModCat.isoOfLinearEquiv_hom, FDModCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
        change FDModCat.tensorRLinearEquiv V₂ W (FDModCat.comapObjRLinearEquiv eB.toAlgHom (V₂ ⊗ W)
            (twistTensorLinearEquivOf J eB hcomul V₂ W
              (FDModCat.tmul (((FDModCat.comapAlgHom eB.toAlgHom).map f).hom x) y))) =
          FDModCat.tensorRLinearEquiv V₂ W ((f ▷ W).hom (FDModCat.comapObjRLinearEquiv eB.toAlgHom
            (V₁ ⊗ W) (twistTensorLinearEquivOf J eB hcomul V₁ W (FDModCat.tmul x y))))
        rw [twistTensorLinearEquivOf_tmul_val, LinearEquiv.apply_symm_apply,
          twistTensorLinearEquivOf_tmul_val, tensorRLinearEquiv_whiskerRight,
          LinearEquiv.apply_symm_apply]
        exact (TauCeti.BialgebraModule.tensorPairAction_natural R f.hom (LinearMap.id : W →ₗ[H] W)
          J.val.val (FDModCat.comapObjRLinearEquiv eB.toAlgHom V₁ x ⊗ₜ[R]
            FDModCat.comapObjRLinearEquiv eB.toAlgHom W y)).symm
  μIso_hom_natural_right {W₁ W₂} V g := FDModCat.hom_tensor_ext fun x y ↦
    (FDModCat.comapObjRLinearEquiv eB.toAlgHom (V ⊗ W₂)).injective <|
      (FDModCat.tensorRLinearEquiv V W₂).injective <| by
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerLeft_tmul,
          FDModCat.isoOfLinearEquiv_hom, FDModCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
        change FDModCat.tensorRLinearEquiv V W₂ (FDModCat.comapObjRLinearEquiv eB.toAlgHom (V ⊗ W₂)
            (twistTensorLinearEquivOf J eB hcomul V W₂
              (FDModCat.tmul x (((FDModCat.comapAlgHom eB.toAlgHom).map g).hom y)))) =
          FDModCat.tensorRLinearEquiv V W₂ ((V ◁ g).hom (FDModCat.comapObjRLinearEquiv eB.toAlgHom
            (V ⊗ W₁) (twistTensorLinearEquivOf J eB hcomul V W₁ (FDModCat.tmul x y))))
        rw [twistTensorLinearEquivOf_tmul_val, LinearEquiv.apply_symm_apply,
          twistTensorLinearEquivOf_tmul_val, tensorRLinearEquiv_whiskerLeft,
          LinearEquiv.apply_symm_apply]
        exact (TauCeti.BialgebraModule.tensorPairAction_natural R (LinearMap.id : V →ₗ[H] V) g.hom
          J.val.val (FDModCat.comapObjRLinearEquiv eB.toAlgHom V x ⊗ₜ[R]
            FDModCat.comapObjRLinearEquiv eB.toAlgHom W₁ y)).symm
  associativity U V W := FDModCat.hom_tensor_ext₂ fun u v w ↦
    (FDModCat.comapObjRLinearEquiv eB.toAlgHom (U ⊗ (V ⊗ W))).injective <|
      (tripleRightEquiv U V W).injective <| by
        simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerRight_tmul,
          FDModCat.associator_hom_tmul, FDModCat.whiskerLeft_tmul,
          FDModCat.isoOfLinearEquiv_hom, FDModCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
        let zUV := twistTensorLinearEquivOf J eB hcomul U V (FDModCat.tmul u v)
        let zVW := twistTensorLinearEquivOf J eB hcomul V W (FDModCat.tmul v w)
        have hLHS : tripleRightEquiv U V W ((α_ U V W).hom.hom
            (FDModCat.comapObjRLinearEquiv eB.toAlgHom ((U ⊗ V) ⊗ W)
              (twistTensorLinearEquivOf J eB hcomul (U ⊗ V) W (FDModCat.tmul zUV w)))) =
            tensorTripleAction U V W (Algebra.TensorProduct.assoc R R R H H H
              ((Coalgebra.comul (R := R)).rTensor H J.val.val * (J.val.val ⊗ₜ[R] (1 : H))))
              (FDModCat.comapObjRLinearEquiv eB.toAlgHom U u ⊗ₜ[R]
                (FDModCat.comapObjRLinearEquiv eB.toAlgHom V v ⊗ₜ[R]
                  FDModCat.comapObjRLinearEquiv eB.toAlgHom W w)) := by
          rw [twistTensorLinearEquivOf_tmul_val, twistTensorLinearEquivOf_tmul_val,
            tripleRightEquiv_pentagon_lhs]
        have hRHS : tripleRightEquiv U V W (FDModCat.comapObjRLinearEquiv eB.toAlgHom
            (U ⊗ (V ⊗ W)) (twistTensorLinearEquivOf J eB hcomul U (V ⊗ W) (FDModCat.tmul u zVW))) =
            tensorTripleAction U V W ((Coalgebra.comul (R := R)).lTensor H J.val.val *
              ((1 : H) ⊗ₜ[R] J.val.val))
              (FDModCat.comapObjRLinearEquiv eB.toAlgHom U u ⊗ₜ[R]
                (FDModCat.comapObjRLinearEquiv eB.toAlgHom V v ⊗ₜ[R]
                  FDModCat.comapObjRLinearEquiv eB.toAlgHom W w)) := by
          rw [twistTensorLinearEquivOf_tmul_val, twistTensorLinearEquivOf_tmul_val,
            tripleRightEquiv_pentagon_rhs]
        exact hLHS.trans ((congrArg (fun t ↦ tensorTripleAction U V W t _) J.cocycle).trans
          hRHS.symm)
  left_unitality X := FDModCat.hom_tensor_ext fun r x ↦
    (FDModCat.comapObjRLinearEquiv eB.toAlgHom X).injective <| by
      simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerRight_tmul,
        FDModCat.leftUnitor_hom_tmul, FDModCat.isoOfLinearEquiv_hom, FDModCat.hom_ofHom,
        LinearEquiv.coe_toLinearMap]
      change FDModCat.unitRLinearEquiv r • FDModCat.comapObjRLinearEquiv eB.toAlgHom X x =
        (λ_ X).hom.hom (FDModCat.comapObjRLinearEquiv eB.toAlgHom (𝟙_ (FDModCat R H) ⊗ X)
          (twistTensorLinearEquivOf J eB hcomul (𝟙_ (FDModCat R H)) X
            (FDModCat.tmul (twistUnitLinearEquivOf eB hcounit r) x)))
      rw [leftUnitor_hom_eq_lid, twistTensorLinearEquivOf_tmul_val, LinearEquiv.apply_symm_apply,
        lid_unitRLinearEquiv_tensorPairAction, unitRLinearEquiv_val_twistUnitLinearEquivOf,
        J.counit_left, one_smul]
  right_unitality X := FDModCat.hom_tensor_ext fun x r ↦
    (FDModCat.comapObjRLinearEquiv eB.toAlgHom X).injective <| by
      simp only [FDModCat.hom_comp, LinearMap.comp_apply, FDModCat.whiskerLeft_tmul,
        FDModCat.rightUnitor_hom_tmul, FDModCat.isoOfLinearEquiv_hom, FDModCat.hom_ofHom,
        LinearEquiv.coe_toLinearMap]
      change FDModCat.unitRLinearEquiv r • FDModCat.comapObjRLinearEquiv eB.toAlgHom X x =
        (ρ_ X).hom.hom (FDModCat.comapObjRLinearEquiv eB.toAlgHom (X ⊗ 𝟙_ (FDModCat R H))
          (twistTensorLinearEquivOf J eB hcomul X (𝟙_ (FDModCat R H))
            (FDModCat.tmul x (twistUnitLinearEquivOf eB hcounit r))))
      rw [rightUnitor_hom_eq_rid, twistTensorLinearEquivOf_tmul_val, LinearEquiv.apply_symm_apply,
        rid_unitRLinearEquiv_tensorPairAction, unitRLinearEquiv_val_twistUnitLinearEquivOf,
        J.counit_right, one_smul]

private lemma drinfeldTwistDeform_counit (J : TwistCocycle R H) (x : TwistDeform J) :
    Coalgebra.counit (R := R) (TwistDeform.algEquiv J x) = Coalgebra.counit (R := R) x :=
  (TwistDeform.counit_eq (x := x)).symm

private lemma drinfeldTwistDeform_comul (J : TwistCocycle R H) (x : TwistDeform J) :
    TensorProduct.map (TwistDeform.algEquiv J).toLinearMap
        (TwistDeform.algEquiv J).toLinearMap (Coalgebra.comul (R := R) x) =
      J.val.inv * Coalgebra.comul (R := R) (TwistDeform.algEquiv J x) * J.val.val := by
  have hcomp : (TwistDeform.algEquiv J).toLinearMap ∘ₗ
      (TwistDeform.algEquiv J).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [← TwistDeform.ofHopf_toHopf x, TwistDeform.comul_ofHopf,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, TensorProduct.map_id,
    LinearMap.id_apply]; rfl

/-- `CoreMonoidal` structure on scalar restriction along `TwistDeform.algEquiv J`, with
tensorator given on `V ⊗[R] W` by left action of `J.val.val`. -/
noncomputable def coreMonoidalFdModCatFunctor (J : TwistCocycle R H) :
    (FDModCat.comapAlgHom (TwistDeform.algEquiv J).toAlgHom).CoreMonoidal :=
  coreMonoidalOfTwistAlgEquiv J (TwistDeform.algEquiv J)
    (drinfeldTwistDeform_counit J) (drinfeldTwistDeform_comul J)

/-- Strong monoidal structure on scalar restriction along `TwistDeform.algEquiv J`. -/
@[instance_reducible] noncomputable def monoidalFdModCatFunctor (J : TwistCocycle R H) :
    (FDModCat.comapAlgHom (TwistDeform.algEquiv J).toAlgHom).Monoidal :=
  (coreMonoidalFdModCatFunctor J).toMonoidal

/-- `R`-linear monoidal equivalence `FDModCat R H ≌ FDModCat R (TwistDeform J)` induced by
a normalized Drinfeld twist `J : TwistCocycle R H`. -/
@[expose] def fdModCatEquiv (J : TwistCocycle R H) :
    FDModCat R H ≌ FDModCat R (TwistDeform J) :=
  FDModCat.comapAlgEquiv (TwistDeform.algEquiv J)

@[simp] theorem fdModCatEquiv_functor (J : TwistCocycle R H) :
    J.fdModCatEquiv.functor = FDModCat.comapAlgHom (TwistDeform.algEquiv J).toAlgHom := rfl

@[simp] theorem fdModCatEquiv_inverse (J : TwistCocycle R H) :
    J.fdModCatEquiv.inverse =
      FDModCat.comapAlgHom (TwistDeform.algEquiv J).symm.toAlgHom := rfl

/-- `R`-linearity of `(TwistCocycle.fdModCatEquiv J).functor`. -/
instance instLinearFdModCatEquivFunctor (J : TwistCocycle R H) :
    J.fdModCatEquiv.functor.Linear R :=
  inferInstanceAs ((FDModCat.comapAlgHom (TwistDeform.algEquiv J).toAlgHom).Linear R)

/-- Strong monoidal functor instance on `(TwistCocycle.fdModCatEquiv J).functor`. -/
noncomputable instance instMonoidalFdModCatEquivFunctor (J : TwistCocycle R H) :
    J.fdModCatEquiv.functor.Monoidal := monoidalFdModCatFunctor J

/-- Strong monoidal functor instance on `(TwistCocycle.fdModCatEquiv J).inverse`. -/
noncomputable instance instMonoidalFdModCatEquivInverse (J : TwistCocycle R H) :
    J.fdModCatEquiv.inverse.Monoidal := J.fdModCatEquiv.inverseMonoidal

/-- `TwistCocycle.fdModCatEquiv J` is a monoidal equivalence of categories. -/
instance instIsMonoidalFdModCatEquiv (J : TwistCocycle R H) :
    J.fdModCatEquiv.IsMonoidal := inferInstance

/-- Characters of objects under `TwistCocycle.fdModCatEquiv J` pull back along
`TwistDeform.algEquiv J`. -/
@[grind =] theorem character_fdModCatEquiv_obj (J : TwistCocycle R H)
    (V : FDModCat R H) (x : TwistDeform J) :
    FDModCat.character (J.fdModCatEquiv.functor.obj V) x =
      FDModCat.character V (TwistDeform.algEquiv J x) :=
  FDModCat.character_comapAlgHom (TwistDeform.algEquiv J).toAlgHom V x

/-- Combined `R`-linear monoidal equivalence `FDModCat R H ≌ FDModCat R B` induced by a normalized
Drinfeld twist `J : TwistCocycle R H` and a bialgebra isomorphism
`σ : B ≃ₐc[R] TwistDeform J`. -/
@[expose] def twistedBialgEquiv {B : Type v} [Ring B] [Bialgebra R B] (J : TwistCocycle R H)
    (σ : B ≃ₐc[R] TwistDeform J) : FDModCat R H ≌ FDModCat R B :=
  FDModCat.comapAlgEquiv (σ.toAlgEquiv.trans (TwistDeform.algEquiv J))

@[simp] theorem twistedBialgEquiv_functor {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) :
    (J.twistedBialgEquiv σ).functor =
      FDModCat.comapAlgHom (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom := rfl

@[simp] theorem twistedBialgEquiv_inverse {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) :
    (J.twistedBialgEquiv σ).inverse =
      FDModCat.comapAlgHom (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).symm.toAlgHom :=
  rfl

/-- `R`-linearity of `(J.twistedBialgEquiv σ).functor`. -/
instance instLinearTwistedBialgEquivFunctor {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) :
    (J.twistedBialgEquiv σ).functor.Linear R :=
  inferInstanceAs ((FDModCat.comapAlgHom
    (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom).Linear R)

private lemma twistedBialgEquiv_counit {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) (b : B) :
    Coalgebra.counit (R := R) ((σ.toAlgEquiv.trans (TwistDeform.algEquiv J)) b) =
      Coalgebra.counit (R := R) b := by
  change Coalgebra.counit (R := R) (TwistDeform.algEquiv J (σ b)) = _
  rw [drinfeldTwistDeform_counit, CoalgHomClass.counit_comp_apply]

private lemma twistedBialgEquiv_comul {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) (b : B) :
    TensorProduct.map (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toLinearMap
        (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toLinearMap
        (Coalgebra.comul (R := R) b) =
      J.val.inv * Coalgebra.comul (R := R)
        ((σ.toAlgEquiv.trans (TwistDeform.algEquiv J)) b) * J.val.val := by
  have hcomp : (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toLinearMap =
      (TwistDeform.algEquiv J).toLinearMap ∘ₗ σ.toAlgEquiv.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [hcomp, TensorProduct.map_comp, LinearMap.comp_apply,
    show TensorProduct.map σ.toAlgEquiv.toLinearMap σ.toAlgEquiv.toLinearMap
        (Coalgebra.comul (R := R) b) = Coalgebra.comul (R := R) (σ b) from
      CoalgHomClass.map_comp_comul_apply σ b]
  exact drinfeldTwistDeform_comul J (σ b)

/-- `CoreMonoidal` structure on `(J.twistedBialgEquiv σ).functor`. -/
noncomputable def coreMonoidalTwistedBialgFunctor {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) :
    (J.twistedBialgEquiv σ).functor.CoreMonoidal :=
  coreMonoidalOfTwistAlgEquiv J (σ.toAlgEquiv.trans (TwistDeform.algEquiv J))
    (twistedBialgEquiv_counit J σ) (twistedBialgEquiv_comul J σ)

/-- Strong monoidal functor instance on `(J.twistedBialgEquiv σ).functor`. -/
noncomputable instance instMonoidalTwistedBialgEquivFunctor
    {B : Type v} [Ring B] [Bialgebra R B] (J : TwistCocycle R H)
    (σ : B ≃ₐc[R] TwistDeform J) : (J.twistedBialgEquiv σ).functor.Monoidal :=
  (coreMonoidalTwistedBialgFunctor J σ).toMonoidal

/-- Strong monoidal functor instance on `(J.twistedBialgEquiv σ).inverse`. -/
noncomputable instance instMonoidalTwistedBialgEquivInverse
    {B : Type v} [Ring B] [Bialgebra R B] (J : TwistCocycle R H)
    (σ : B ≃ₐc[R] TwistDeform J) : (J.twistedBialgEquiv σ).inverse.Monoidal :=
  (J.twistedBialgEquiv σ).inverseMonoidal

/-- `J.twistedBialgEquiv σ` is a monoidal equivalence of categories. -/
instance instIsMonoidalTwistedBialgEquiv {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) :
    (J.twistedBialgEquiv σ).IsMonoidal := inferInstance

theorem unitRLinearEquiv_ε_twistedBialgEquiv {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) (r : ↑(𝟙_ (FDModCat R B))) :
    FDModCat.unitRLinearEquiv (FDModCat.comapObjRLinearEquiv
        (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom (𝟙_ (FDModCat R H))
        ((Functor.LaxMonoidal.ε (J.twistedBialgEquiv σ).functor).hom r)) =
      FDModCat.unitRLinearEquiv r := by
  change FDModCat.unitRLinearEquiv (FDModCat.comapObjRLinearEquiv
      (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom (𝟙_ (FDModCat R H))
      (twistUnitLinearEquivOf (σ.toAlgEquiv.trans (TwistDeform.algEquiv J))
        (twistedBialgEquiv_counit J σ) r)) = _
  exact unitRLinearEquiv_val_twistUnitLinearEquivOf _ (twistedBialgEquiv_counit J σ) r

theorem comapObjRLinearEquiv_μ_twistedBialgEquiv_tmul {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) (V W : FDModCat R H)
    (x : ↑((J.twistedBialgEquiv σ).functor.obj V))
    (y : ↑((J.twistedBialgEquiv σ).functor.obj W)) :
    FDModCat.comapObjRLinearEquiv (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom
        (V ⊗ W) ((Functor.LaxMonoidal.μ (J.twistedBialgEquiv σ).functor V W).hom
          (FDModCat.tmul x y)) =
      (FDModCat.tensorRLinearEquiv V W).symm (TauCeti.BialgebraModule.tensorPairAction R V W
        J.val.val (FDModCat.comapObjRLinearEquiv
          (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom V x ⊗ₜ[R]
          FDModCat.comapObjRLinearEquiv
          (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom W y)) := by
  change FDModCat.comapObjRLinearEquiv
      (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom (V ⊗ W)
      (twistTensorLinearEquivOf J (σ.toAlgEquiv.trans (TwistDeform.algEquiv J))
        (twistedBialgEquiv_comul J σ) V W (FDModCat.tmul x y)) = _
  exact twistTensorLinearEquivOf_tmul_val J _ (twistedBialgEquiv_comul J σ) V W x y

/-- Character transport along `TwistCocycle.twistedBialgEquiv`. -/
@[grind =] theorem character_twistedBialgEquiv_obj {B : Type v} [Ring B] [Bialgebra R B]
    (J : TwistCocycle R H) (σ : B ≃ₐc[R] TwistDeform J) (V : FDModCat R H) (b : B) :
    FDModCat.character ((J.twistedBialgEquiv σ).functor.obj V) b =
      FDModCat.character V (TwistDeform.algEquiv J (σ b)) :=
  FDModCat.character_comapAlgHom
    (σ.toAlgEquiv.trans (TwistDeform.algEquiv J)).toAlgHom V b

/-- Concrete non-triviality and character-transport witness on `kleinFourDrinfeldTwist` over
`MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))`. -/
theorem kleinFour_fdModCatEquiv_nontrivial :
    kleinFourDrinfeldTwist ≠
      TwistCocycle.trivial ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))) ∧
    ∀ (V : FDModCat ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))))
      (x : TwistDeform kleinFourDrinfeldTwist),
      FDModCat.character (kleinFourDrinfeldTwist.fdModCatEquiv.functor.obj V) x =
        FDModCat.character V (TwistDeform.algEquiv kleinFourDrinfeldTwist x) :=
  ⟨kleinFourDrinfeldTwist_ne_trivial, character_fdModCatEquiv_obj kleinFourDrinfeldTwist⟩

end TwistedMonoidalEquiv

end TwistCocycle

end HopfAlgebra


