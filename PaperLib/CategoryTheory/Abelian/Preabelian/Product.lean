module

public import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness
public import TauCeti.CategoryTheory.Products.Preadditive

/-!
# Product Categories of Preabelian Categories

This module establishes componentwise characterizations of monomorphisms, epimorphisms,
isomorphisms, kernels, cokernels, images, coimages, normal morphisms, and strict morphisms in the
binary Cartesian product `C × D` of categories, proves that `C × D` is preabelian if and only if
both `C` and `D` are preabelian, and proves exact componentwise inheritance for all nine classes in
Rump's hierarchy of preabelian categories (left, right, and two-sided semi-abelian, integral, and
quasi-abelian categories).

## Main definitions

All public declarations live in `namespace PaperLib.CategoryTheory.Preabelian`:

- `Prod.kernelIsLimit`, `Prod.cokernelIsColimit`, `instIsPreabelianProd`: componentwise
  limit/colimit forks and the `IsPreabelian (C × D)` instance.
- `Prod.kernelIso`, `Prod.cokernelIso`, `Prod.imageIso`, `Prod.coimageIso`: canonical product
  isomorphisms for kernels, cokernels, images, and coimages.
- `instIsLeftSemiAbelianProd` through `instIsQuasiAbelianProd`: product instances for all nine Rump
  classes.

## Main results

All public declarations live in `namespace PaperLib.CategoryTheory.Preabelian`:

- `Prod.mono_iff`, `Prod.epi_iff`, `Prod.isIso_iff`, `isPreabelian_prod_iff`,
  `Prod.coimageImageComparison_eq`: componentwise morphism and preabelian characterizations.
- `Prod.nonempty_normalMono_iff`, `Prod.nonempty_normalEpi_iff`, `Prod.isStrictMorphism_iff`:
  componentwise normal and strict morphism equivalences.
- `isLeftSemiAbelian_prod_iff`, `isRightSemiAbelian_prod_iff`, `isSemiAbelian_prod_iff`,
  `isLeftIntegral_prod_iff`, `isRightIntegral_prod_iff`, `isIntegral_prod_iff`,
  `isLeftQuasiAbelian_prod_iff`, `isRightQuasiAbelian_prod_iff`, `isQuasiAbelian_prod_iff`:
  exact componentwise inheritance equivalences for all nine Rump classes.

## References

* W. Rump, *Almost abelian categories*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **42** (2001), 163–225.
* J.-P. Schneiders, *Quasi-abelian categories and sheaves*, Mémoires de la Société Mathématique de
  France **76** (1999), doi:10.24033/msmf.389.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics and its Applications 50, Cambridge University Press,
  doi:10.1017/cbo9780511525858, ISBN 0-521-44178-1.
* Yaroslav Kopylov, Max Zinchenko, *Some remarks about integral categories*, arXiv:2606.21248
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

namespace CategoryTheory.Preabelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive

universe v₁ v₂ u₁ u₂

section MonoEpiIso

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A morphism in `C × D` is a monomorphism if and only if both of its components are
monomorphisms. -/
theorem Prod.mono_iff {X Y : C × D} (f : X ⟶ Y) : Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  constructor
  · intro _
    refine ⟨⟨fun {Z} g₁ g₂ h ↦ ?_⟩, ⟨fun {Z} g₁ g₂ h ↦ ?_⟩⟩
    · let u₁ : (Z, X.2) ⟶ X := (g₁, 𝟙 X.2)
      let u₂ : (Z, X.2) ⟶ X := (g₂, 𝟙 X.2)
      exact congrArg _root_.Prod.fst ((cancel_mono f).mp (show u₁ ≫ f = u₂ ≫ f from
        Prod.hom_ext h rfl))
    · let u₁ : (X.1, Z) ⟶ X := (𝟙 X.1, g₁)
      let u₂ : (X.1, Z) ⟶ X := (𝟙 X.1, g₂)
      exact congrArg _root_.Prod.snd ((cancel_mono f).mp (show u₁ ≫ f = u₂ ≫ f from
        Prod.hom_ext rfl h))
  · rintro ⟨_, _⟩
    exact ⟨fun _ _ h ↦ Prod.hom_ext
      ((cancel_mono f.1).mp (congrArg _root_.Prod.fst h))
      ((cancel_mono f.2).mp (congrArg _root_.Prod.snd h))⟩

/-- A morphism in `C × D` is an epimorphism if and only if both of its components are
epimorphisms. -/
theorem Prod.epi_iff {X Y : C × D} (f : X ⟶ Y) : Epi f ↔ Epi f.1 ∧ Epi f.2 := by
  constructor
  · intro _
    refine ⟨⟨fun {Z} g₁ g₂ h ↦ ?_⟩, ⟨fun {Z} g₁ g₂ h ↦ ?_⟩⟩
    · let u₁ : Y ⟶ (Z, Y.2) := (g₁, 𝟙 Y.2)
      let u₂ : Y ⟶ (Z, Y.2) := (g₂, 𝟙 Y.2)
      exact congrArg _root_.Prod.fst ((cancel_epi f).mp (show f ≫ u₁ = f ≫ u₂ from
        Prod.hom_ext h rfl))
    · let u₁ : Y ⟶ (Y.1, Z) := (𝟙 Y.1, g₁)
      let u₂ : Y ⟶ (Y.1, Z) := (𝟙 Y.1, g₂)
      exact congrArg _root_.Prod.snd ((cancel_epi f).mp (show f ≫ u₁ = f ≫ u₂ from
        Prod.hom_ext rfl h))
  · rintro ⟨_, _⟩
    exact ⟨fun _ _ h ↦ Prod.hom_ext
      ((cancel_epi f.1).mp (congrArg _root_.Prod.fst h))
      ((cancel_epi f.2).mp (congrArg _root_.Prod.snd h))⟩

/-- A morphism in `C × D` is an isomorphism if and only if both of its components are
isomorphisms. -/
theorem Prod.isIso_iff {X Y : C × D} (f : X ⟶ Y) : IsIso f ↔ IsIso f.1 ∧ IsIso f.2 := by
  refine ⟨fun _ ↦ ⟨⟨(inv f).1, congrArg _root_.Prod.fst (IsIso.hom_inv_id f),
      congrArg _root_.Prod.fst (IsIso.inv_hom_id f)⟩,
    ⟨(inv f).2, congrArg _root_.Prod.snd (IsIso.hom_inv_id f),
      congrArg _root_.Prod.snd (IsIso.inv_hom_id f)⟩⟩,
    fun ⟨_, _⟩ ↦ ⟨(inv f.1, inv f.2),
      Prod.hom_ext (IsIso.hom_inv_id f.1) (IsIso.hom_inv_id f.2),
      Prod.hom_ext (IsIso.inv_hom_id f.1) (IsIso.inv_hom_id f.2)⟩⟩

end MonoEpiIso

section PreabelianProd

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable [Preadditive C] [Preadditive D]

private lemma prod_zero_fst {X Y : C × D} : ((0 : X ⟶ Y)).1 = 0 :=
  (_root_.CategoryTheory.Prod.fst C D).map_zero X Y

private lemma prod_zero_snd {X Y : C × D} : ((0 : X ⟶ Y)).2 = 0 :=
  (_root_.CategoryTheory.Prod.snd C D).map_zero X Y

/-- Componentwise kernel fork in `C × D` is a limit cone. -/
@[expose]
def Prod.kernelIsLimit {X Y : C × D} (f : X ⟶ Y) [HasKernel f.1] [HasKernel f.2] :
    IsLimit (KernelFork.ofι (f := f)
      (((kernel.ι f.1, kernel.ι f.2) : (kernel f.1, kernel f.2) ⟶ X))
      (Prod.hom_ext (by simp) (by simp))) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} k hk ↦
      (kernel.lift f.1 k.1 (by simpa [prod_zero_fst] using congrArg _root_.Prod.fst hk),
        kernel.lift f.2 k.2 (by simpa [prod_zero_snd] using congrArg _root_.Prod.snd hk)))
    (fun _ _ ↦ Prod.hom_ext (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _))
    (fun _ _ _ hm ↦ Prod.hom_ext
      ((cancel_mono (kernel.ι f.1)).mp (by simpa using congrArg _root_.Prod.fst hm))
      ((cancel_mono (kernel.ι f.2)).mp (by simpa using congrArg _root_.Prod.snd hm)))

/-- Componentwise cokernel cofork in `C × D` is a colimit cocone. -/
@[expose]
def Prod.cokernelIsColimit {X Y : C × D} (f : X ⟶ Y) [HasCokernel f.1] [HasCokernel f.2] :
    IsColimit (CokernelCofork.ofπ (f := f)
      (((cokernel.π f.1, cokernel.π f.2) : Y ⟶ (cokernel f.1, cokernel f.2)))
      (Prod.hom_ext (by simp) (by simp))) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} k hk ↦
      (cokernel.desc f.1 k.1 (by simpa [prod_zero_fst] using congrArg _root_.Prod.fst hk),
        cokernel.desc f.2 k.2 (by simpa [prod_zero_snd] using congrArg _root_.Prod.snd hk)))
    (fun _ _ ↦ Prod.hom_ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _))
    (fun _ _ _ hm ↦ Prod.hom_ext
      ((cancel_epi (cokernel.π f.1)).mp (by simpa using congrArg _root_.Prod.fst hm))
      ((cancel_epi (cokernel.π f.2)).mp (by simpa using congrArg _root_.Prod.snd hm)))

/-- The Cartesian product of two preabelian categories is preabelian. -/
instance instIsPreabelianProd [IsPreabelian C] [IsPreabelian D] : IsPreabelian (C × D) := by
  have : HasKernels (C × D) := ⟨fun f ↦ ⟨⟨_, Prod.kernelIsLimit f⟩⟩⟩
  have : HasCokernels (C × D) := ⟨fun f ↦ ⟨⟨_, Prod.cokernelIsColimit f⟩⟩⟩
  exact IsPreabelian.of_hasBinaryBiproducts

omit [Preadditive C] [Preadditive D] in
private lemma isZero_fst_of_isZero {Z : C × D} (hZ : IsZero Z) : IsZero Z.1 :=
  ⟨fun X ↦ ⟨⟨⟨(hZ.to_ (X, Z.2)).1⟩, fun f ↦
      congrArg _root_.Prod.fst
        (hZ.eq_of_src ((f, 𝟙 Z.2) : Z ⟶ (X, Z.2)) (hZ.to_ (X, Z.2)))⟩⟩,
    fun X ↦ ⟨⟨⟨(hZ.from_ (X, Z.2)).1⟩, fun f ↦
      congrArg _root_.Prod.fst
        (hZ.eq_of_tgt ((f, 𝟙 Z.2) : (X, Z.2) ⟶ Z) (hZ.from_ (X, Z.2)))⟩⟩⟩

omit [Preadditive C] [Preadditive D] in
private lemma isZero_snd_of_isZero {Z : C × D} (hZ : IsZero Z) : IsZero Z.2 :=
  ⟨fun Y ↦ ⟨⟨⟨(hZ.to_ (Z.1, Y)).2⟩, fun g ↦
      congrArg _root_.Prod.snd
        (hZ.eq_of_src ((𝟙 Z.1, g) : Z ⟶ (Z.1, Y)) (hZ.to_ (Z.1, Y)))⟩⟩,
    fun Y ↦ ⟨⟨⟨(hZ.from_ (Z.1, Y)).2⟩, fun g ↦
      congrArg _root_.Prod.snd
        (hZ.eq_of_tgt ((𝟙 Z.1, g) : (Z.1, Y) ⟶ Z) (hZ.from_ (Z.1, Y)))⟩⟩⟩

private lemma hasBinaryBiproducts_fst_of_prod [HasBinaryBiproducts (C × D)]
    (d₀ : D) (hd₀ : IsZero d₀) : HasBinaryBiproducts C := by
  have : ∀ X Y : C, HasLimit (pair X Y) := fun X Y ↦ by
    let P : C × D := biprod (X, d₀) (Y, d₀)
    let fan : BinaryFan X Y :=
      BinaryFan.mk (P := P.1) (biprod.fst : P ⟶ (X, d₀)).1 (biprod.snd : P ⟶ (Y, d₀)).1
    let liftMap : ∀ {T : C}, (T ⟶ X) → (T ⟶ Y) → ((T, d₀) ⟶ P) := fun {T} f g ↦
      biprod.lift ((f, hd₀.to_ d₀) : (T, d₀) ⟶ (X, d₀)) ((g, hd₀.to_ d₀) : (T, d₀) ⟶ (Y, d₀))
    exact HasLimit.mk ⟨fan, BinaryFan.IsLimit.mk fan
      (fun {T} f g ↦ (liftMap f g).1)
      (fun {T} f g ↦ by
        have h : liftMap f g ≫ biprod.fst = ((f, hd₀.to_ d₀) : (T, d₀) ⟶ (X, d₀)) :=
          biprod.lift_fst _ _
        simpa [fan] using congrArg (_root_.CategoryTheory.Prod.fst C D).map h)
      (fun {T} f g ↦ by
        have h : liftMap f g ≫ biprod.snd = ((g, hd₀.to_ d₀) : (T, d₀) ⟶ (Y, d₀)) :=
          biprod.lift_snd _ _
        simpa [fan] using congrArg (_root_.CategoryTheory.Prod.fst C D).map h)
      (fun {T} f g m hm₁ hm₂ ↦ by
        let u : (T, d₀) ⟶ P := (m, hd₀.to_ P.2)
        have hu : u = liftMap f g := by
          apply biprod.hom_ext
          · rw [biprod.lift_fst]
            exact Prod.hom_ext (by simpa [fan] using hm₁) (hd₀.eq_of_src _ _)
          · rw [biprod.lift_snd]
            exact Prod.hom_ext (by simpa [fan] using hm₂) (hd₀.eq_of_src _ _)
        exact congrArg _root_.Prod.fst hu)⟩
  have : HasBinaryProducts C := hasBinaryProducts_of_hasLimit_pair C
  exact HasBinaryBiproducts.of_hasBinaryProducts

private lemma hasBinaryBiproducts_snd_of_prod [HasBinaryBiproducts (C × D)]
    (c₀ : C) (hc₀ : IsZero c₀) : HasBinaryBiproducts D := by
  have : ∀ X Y : D, HasLimit (pair X Y) := fun X Y ↦ by
    let P : C × D := biprod (c₀, X) (c₀, Y)
    let fan : BinaryFan X Y :=
      BinaryFan.mk (P := P.2) (biprod.fst : P ⟶ (c₀, X)).2 (biprod.snd : P ⟶ (c₀, Y)).2
    let liftMap : ∀ {T : D}, (T ⟶ X) → (T ⟶ Y) → ((c₀, T) ⟶ P) := fun {T} f g ↦
      biprod.lift ((hc₀.to_ c₀, f) : (c₀, T) ⟶ (c₀, X)) ((hc₀.to_ c₀, g) : (c₀, T) ⟶ (c₀, Y))
    exact HasLimit.mk ⟨fan, BinaryFan.IsLimit.mk fan
      (fun {T} f g ↦ (liftMap f g).2)
      (fun {T} f g ↦ by
        have h : liftMap f g ≫ biprod.fst = ((hc₀.to_ c₀, f) : (c₀, T) ⟶ (c₀, X)) :=
          biprod.lift_fst _ _
        simpa [fan] using congrArg (_root_.CategoryTheory.Prod.snd C D).map h)
      (fun {T} f g ↦ by
        have h : liftMap f g ≫ biprod.snd = ((hc₀.to_ c₀, g) : (c₀, T) ⟶ (c₀, Y)) :=
          biprod.lift_snd _ _
        simpa [fan] using congrArg (_root_.CategoryTheory.Prod.snd C D).map h)
      (fun {T} f g m hm₁ hm₂ ↦ by
        let u : (c₀, T) ⟶ P := (hc₀.to_ P.1, m)
        have hu : u = liftMap f g := by
          apply biprod.hom_ext
          · rw [biprod.lift_fst]
            exact Prod.hom_ext (hc₀.eq_of_src _ _) (by simpa [fan] using hm₁)
          · rw [biprod.lift_snd]
            exact Prod.hom_ext (hc₀.eq_of_src _ _) (by simpa [fan] using hm₂)
        exact congrArg _root_.Prod.snd hu)⟩
  have : HasBinaryProducts D := hasBinaryProducts_of_hasLimit_pair D
  exact HasBinaryBiproducts.of_hasBinaryProducts

private lemma hasKernels_fst_of_prod [HasKernels (C × D)]
    (d₀ : D) (hd₀ : IsZero d₀) : HasKernels C where
  has_limit {X Y} f := by
    let f' : (X, d₀) ⟶ (Y, d₀) := (f, 0)
    have hw : (kernel.ι f').1 ≫ f = 0 :=
      (congrArg _root_.Prod.fst (kernel.condition f')).trans prod_zero_fst
    have hk' : ∀ {W : C} (k : W ⟶ X), k ≫ f = 0 →
        ((k, 0) : (W, d₀) ⟶ (X, d₀)) ≫ f' = 0 := fun k hk ↦
      Prod.hom_ext (by rw [prod_zero_fst]; exact hk) (hd₀.eq_of_src _ _)
    refine HasLimit.mk ⟨KernelFork.ofι (kernel.ι f').1 hw,
      KernelFork.IsLimit.ofι _ _
        (fun {W} k hk ↦ (kernel.lift f' ((k, 0) : (W, d₀) ⟶ (X, d₀)) (hk' k hk)).1)
        (fun {W} k hk ↦
          congrArg _root_.Prod.fst (kernel.lift_ι f' ((k, 0) : (W, d₀) ⟶ (X, d₀)) (hk' k hk)))
        (fun {W} k hk m hm ↦ by
          have hm' : ((m, hd₀.to_ (kernel f').2) : (W, d₀) ⟶ kernel f') ≫ kernel.ι f' =
              ((k, 0) : (W, d₀) ⟶ (X, d₀)) :=
            Prod.hom_ext hm (hd₀.eq_of_src _ _)
          have hu := (cancel_mono (kernel.ι f')).mp
            (hm'.trans (kernel.lift_ι f' ((k, 0) : (W, d₀) ⟶ (X, d₀)) (hk' k hk)).symm)
          exact congrArg _root_.Prod.fst hu)⟩

private lemma hasKernels_snd_of_prod [HasKernels (C × D)]
    (c₀ : C) (hc₀ : IsZero c₀) : HasKernels D where
  has_limit {X Y} f := by
    let f' : (c₀, X) ⟶ (c₀, Y) := (0, f)
    have hw : (kernel.ι f').2 ≫ f = 0 :=
      (congrArg _root_.Prod.snd (kernel.condition f')).trans prod_zero_snd
    have hk' : ∀ {W : D} (k : W ⟶ X), k ≫ f = 0 →
        ((0, k) : (c₀, W) ⟶ (c₀, X)) ≫ f' = 0 := fun k hk ↦
      Prod.hom_ext (hc₀.eq_of_src _ _) (by rw [prod_zero_snd]; exact hk)
    refine HasLimit.mk ⟨KernelFork.ofι (kernel.ι f').2 hw,
      KernelFork.IsLimit.ofι _ _
        (fun {W} k hk ↦ (kernel.lift f' ((0, k) : (c₀, W) ⟶ (c₀, X)) (hk' k hk)).2)
        (fun {W} k hk ↦
          congrArg _root_.Prod.snd (kernel.lift_ι f' ((0, k) : (c₀, W) ⟶ (c₀, X)) (hk' k hk)))
        (fun {W} k hk m hm ↦ by
          have hm' : ((hc₀.to_ (kernel f').1, m) : (c₀, W) ⟶ kernel f') ≫ kernel.ι f' =
              ((0, k) : (c₀, W) ⟶ (c₀, X)) :=
            Prod.hom_ext (hc₀.eq_of_src _ _) hm
          have hu := (cancel_mono (kernel.ι f')).mp
            (hm'.trans (kernel.lift_ι f' ((0, k) : (c₀, W) ⟶ (c₀, X)) (hk' k hk)).symm)
          exact congrArg _root_.Prod.snd hu)⟩

private lemma hasCokernels_fst_of_prod [HasCokernels (C × D)]
    (d₀ : D) (hd₀ : IsZero d₀) : HasCokernels C where
  has_colimit {X Y} f := by
    let f' : (X, d₀) ⟶ (Y, d₀) := (f, 0)
    have hw : f ≫ (cokernel.π f').1 = 0 :=
      (congrArg _root_.Prod.fst (cokernel.condition f')).trans prod_zero_fst
    have hk' : ∀ {W : C} (k : Y ⟶ W), f ≫ k = 0 →
        f' ≫ ((k, 0) : (Y, d₀) ⟶ (W, d₀)) = 0 := fun k hk ↦
      Prod.hom_ext (by rw [prod_zero_fst]; exact hk) (hd₀.eq_of_tgt _ _)
    refine HasColimit.mk ⟨CokernelCofork.ofπ (cokernel.π f').1 hw,
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} k hk ↦ (cokernel.desc f' ((k, 0) : (Y, d₀) ⟶ (W, d₀)) (hk' k hk)).1)
        (fun {W} k hk ↦
          congrArg _root_.Prod.fst (cokernel.π_desc f' ((k, 0) : (Y, d₀) ⟶ (W, d₀)) (hk' k hk)))
        (fun {W} k hk m hm ↦ by
          have hm' : cokernel.π f' ≫ ((m, hd₀.from_ (cokernel f').2) : cokernel f' ⟶ (W, d₀)) =
              ((k, 0) : (Y, d₀) ⟶ (W, d₀)) :=
            Prod.hom_ext hm (hd₀.eq_of_tgt _ _)
          have hu := (cancel_epi (cokernel.π f')).mp
            (hm'.trans (cokernel.π_desc f' ((k, 0) : (Y, d₀) ⟶ (W, d₀)) (hk' k hk)).symm)
          exact congrArg _root_.Prod.fst hu)⟩

private lemma hasCokernels_snd_of_prod [HasCokernels (C × D)]
    (c₀ : C) (hc₀ : IsZero c₀) : HasCokernels D where
  has_colimit {X Y} f := by
    let f' : (c₀, X) ⟶ (c₀, Y) := (0, f)
    have hw : f ≫ (cokernel.π f').2 = 0 :=
      (congrArg _root_.Prod.snd (cokernel.condition f')).trans prod_zero_snd
    have hk' : ∀ {W : D} (k : Y ⟶ W), f ≫ k = 0 →
        f' ≫ ((0, k) : (c₀, Y) ⟶ (c₀, W)) = 0 := fun k hk ↦
      Prod.hom_ext (hc₀.eq_of_tgt _ _) (by rw [prod_zero_snd]; exact hk)
    refine HasColimit.mk ⟨CokernelCofork.ofπ (cokernel.π f').2 hw,
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} k hk ↦ (cokernel.desc f' ((0, k) : (c₀, Y) ⟶ (c₀, W)) (hk' k hk)).2)
        (fun {W} k hk ↦
          congrArg _root_.Prod.snd (cokernel.π_desc f' ((0, k) : (c₀, Y) ⟶ (c₀, W)) (hk' k hk)))
        (fun {W} k hk m hm ↦ by
          have hm' : cokernel.π f' ≫ ((hc₀.from_ (cokernel f').1, m) : cokernel f' ⟶ (c₀, W)) =
              ((0, k) : (c₀, Y) ⟶ (c₀, W)) :=
            Prod.hom_ext (hc₀.eq_of_tgt _ _) hm
          have hu := (cancel_epi (cokernel.π f')).mp
            (hm'.trans (cokernel.π_desc f' ((0, k) : (c₀, Y) ⟶ (c₀, W)) (hk' k hk)).symm)
          exact congrArg _root_.Prod.snd hu)⟩

/-- A product of two preadditive categories is preabelian if and only if both factors are
preabelian. -/
theorem isPreabelian_prod_iff : IsPreabelian (C × D) ↔ IsPreabelian C ∧ IsPreabelian D := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C × D)
  have hZ1 : IsZero Z.1 := isZero_fst_of_isZero hZ
  have hZ2 : IsZero Z.2 := isZero_snd_of_isZero hZ
  have : HasZeroObject C := ⟨⟨Z.1, hZ1⟩⟩
  have : HasZeroObject D := ⟨⟨Z.2, hZ2⟩⟩
  have : HasBinaryBiproducts C := hasBinaryBiproducts_fst_of_prod Z.2 hZ2
  have : HasBinaryBiproducts D := hasBinaryBiproducts_snd_of_prod Z.1 hZ1
  have : HasKernels C := hasKernels_fst_of_prod Z.2 hZ2
  have : HasKernels D := hasKernels_snd_of_prod Z.1 hZ1
  have : HasCokernels C := hasCokernels_fst_of_prod Z.2 hZ2
  have : HasCokernels D := hasCokernels_snd_of_prod Z.1 hZ1
  exact ⟨IsPreabelian.of_hasBinaryBiproducts, IsPreabelian.of_hasBinaryBiproducts⟩

end PreabelianProd

section CanonicalIsos

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable [Preadditive C] [Preadditive D] [IsPreabelian C] [IsPreabelian D]

/-- Canonical isomorphism `kernel f ≅ (kernel f.1, kernel f.2)` in `C × D`. -/
@[expose]
def Prod.kernelIso {X Y : C × D} (f : X ⟶ Y) : kernel f ≅ (kernel f.1, kernel f.2) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (Prod.kernelIsLimit f)

/-- Compatibility of `Prod.kernelIso` with kernel inclusions. -/
@[reassoc]
theorem Prod.kernelIso_hom_comp {X Y : C × D} (f : X ⟶ Y) :
    (Prod.kernelIso f).hom ≫ ((kernel.ι f.1, kernel.ι f.2) : (kernel f.1, kernel f.2) ⟶ X) =
      kernel.ι f :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (Prod.kernelIsLimit f)
    WalkingParallelPair.zero

/-- First-component compatibility of `Prod.kernelIso` with kernel inclusions. -/
@[simp]
theorem Prod.kernelIso_hom_fst_comp_ι {X Y : C × D} (f : X ⟶ Y) :
    (Prod.kernelIso f).hom.1 ≫ kernel.ι f.1 = (kernel.ι f).1 :=
  congrArg _root_.Prod.fst (Prod.kernelIso_hom_comp f)

/-- Second-component compatibility of `Prod.kernelIso` with kernel inclusions. -/
@[simp]
theorem Prod.kernelIso_hom_snd_comp_ι {X Y : C × D} (f : X ⟶ Y) :
    (Prod.kernelIso f).hom.2 ≫ kernel.ι f.2 = (kernel.ι f).2 :=
  congrArg _root_.Prod.snd (Prod.kernelIso_hom_comp f)

/-- Canonical isomorphism `cokernel f ≅ (cokernel f.1, cokernel f.2)` in `C × D`. -/
@[expose]
def Prod.cokernelIso {X Y : C × D} (f : X ⟶ Y) : cokernel f ≅ (cokernel f.1, cokernel f.2) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (Prod.cokernelIsColimit f)

/-- Compatibility of `Prod.cokernelIso` with cokernel projections. -/
@[reassoc]
theorem Prod.π_comp_cokernelIso_hom {X Y : C × D} (f : X ⟶ Y) :
    cokernel.π f ≫ (Prod.cokernelIso f).hom =
      ((cokernel.π f.1, cokernel.π f.2) : Y ⟶ (cokernel f.1, cokernel f.2)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) (Prod.cokernelIsColimit f)
    WalkingParallelPair.one

/-- First-component compatibility of `Prod.cokernelIso` with cokernel projections. -/
@[simp]
theorem Prod.π_fst_comp_cokernelIso_hom_fst {X Y : C × D} (f : X ⟶ Y) :
    (cokernel.π f).1 ≫ (Prod.cokernelIso f).hom.1 = cokernel.π f.1 :=
  congrArg _root_.Prod.fst (Prod.π_comp_cokernelIso_hom f)

/-- Second-component compatibility of `Prod.cokernelIso` with cokernel projections. -/
@[simp]
theorem Prod.π_snd_comp_cokernelIso_hom_snd {X Y : C × D} (f : X ⟶ Y) :
    (cokernel.π f).2 ≫ (Prod.cokernelIso f).hom.2 = cokernel.π f.2 :=
  congrArg _root_.Prod.snd (Prod.π_comp_cokernelIso_hom f)

/-- Canonical isomorphism `Abelian.image f ≅ (Abelian.image f.1, Abelian.image f.2)` in
`C × D`. -/
@[expose]
def Prod.imageIso {X Y : C × D} (f : X ⟶ Y) :
    Abelian.image f ≅ (Abelian.image f.1, Abelian.image f.2) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) <|
    KernelFork.isLimitOfIsLimitOfIff'
      (Prod.kernelIsLimit
        ((cokernel.π f.1, cokernel.π f.2) : Y ⟶ (cokernel f.1, cokernel f.2)))
      (cokernel.π f) fun _ _ ↦ by
        rw [← Prod.π_comp_cokernelIso_hom f, ← Category.assoc]
        exact ⟨fun h ↦ (cancel_mono (Prod.cokernelIso f).hom).mp (by simpa using h),
          fun h ↦ by rw [h, zero_comp]⟩

/-- Compatibility of `Prod.imageIso` with image inclusions. -/
@[reassoc]
theorem Prod.imageIso_hom_comp {X Y : C × D} (f : X ⟶ Y) :
    (Prod.imageIso f).hom ≫
      ((Abelian.image.ι f.1, Abelian.image.ι f.2) :
        (Abelian.image f.1, Abelian.image f.2) ⟶ Y) =
      Abelian.image.ι f :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) _ WalkingParallelPair.zero

/-- Canonical isomorphism `Abelian.coimage f ≅ (Abelian.coimage f.1, Abelian.coimage f.2)` in
`C × D`. -/
@[expose]
def Prod.coimageIso {X Y : C × D} (f : X ⟶ Y) :
    Abelian.coimage f ≅ (Abelian.coimage f.1, Abelian.coimage f.2) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) <|
    CokernelCofork.isColimitOfIsColimitOfIff'
      (Prod.cokernelIsColimit
        ((kernel.ι f.1, kernel.ι f.2) : (kernel f.1, kernel f.2) ⟶ X))
      (kernel.ι f) fun _ _ ↦ by
        rw [← Prod.kernelIso_hom_comp f, Category.assoc]
        exact ⟨fun h ↦ by rw [h, comp_zero],
          fun h ↦ (cancel_epi (Prod.kernelIso f).hom).mp (by simpa using h)⟩

/-- Compatibility of `Prod.coimageIso` with coimage projections. -/
@[reassoc]
theorem Prod.π_comp_coimageIso_hom {X Y : C × D} (f : X ⟶ Y) :
    Abelian.coimage.π f ≫ (Prod.coimageIso f).hom =
      ((Abelian.coimage.π f.1, Abelian.coimage.π f.2) :
        X ⟶ (Abelian.coimage f.1, Abelian.coimage f.2)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) _ WalkingParallelPair.one

/-- The coimage--image comparison morphism of `f` in `C × D` is conjugate under `Prod.coimageIso`
and `Prod.imageIso` to the pair of component coimage--image comparison morphisms. -/
theorem Prod.coimageImageComparison_eq {X Y : C × D} (f : X ⟶ Y) :
    Abelian.coimageImageComparison f =
      (Prod.coimageIso f).hom ≫
        ((Abelian.coimageImageComparison f.1, Abelian.coimageImageComparison f.2) :
          (Abelian.coimage f.1, Abelian.coimage f.2) ⟶
            (Abelian.image f.1, Abelian.image f.2)) ≫
        (Prod.imageIso f).inv := by
  rw [← cancel_epi (Abelian.coimage.π f), ← cancel_mono (Abelian.image.ι f)]
  simp only [Category.assoc, Abelian.coimage_image_factorisation, Prod.π_comp_coimageIso_hom_assoc]
  have hinv : (Prod.imageIso f).inv ≫ Abelian.image.ι f =
      ((Abelian.image.ι f.1, Abelian.image.ι f.2) :
        (Abelian.image f.1, Abelian.image f.2) ⟶ Y) := by
    rw [Iso.inv_comp_eq, Prod.imageIso_hom_comp]
  rw [hinv]
  exact Prod.hom_ext (Abelian.coimage_image_factorisation f.1).symm
    (Abelian.coimage_image_factorisation f.2).symm

/-- A morphism in `C × D` is a normal monomorphism if and only if both components are normal
monomorphisms. -/
theorem Prod.nonempty_normalMono_iff {X Y : C × D} (f : X ⟶ Y) :
    Nonempty (NormalMono f) ↔ Nonempty (NormalMono f.1) ∧ Nonempty (NormalMono f.2) := by
  rw [nonempty_normalMono_iff_isIso_factorThruImage,
    nonempty_normalMono_iff_isIso_factorThruImage,
    nonempty_normalMono_iff_isIso_factorThruImage]
  let p : X ⟶ (Abelian.image f.1, Abelian.image f.2) :=
    (Abelian.factorThruImage f.1, Abelian.factorThruImage f.2)
  let ι : (Abelian.image f.1, Abelian.image f.2) ⟶ Y :=
    (Abelian.image.ι f.1, Abelian.image.ι f.2)
  have : Mono ι := (Prod.mono_iff ι).mpr ⟨inferInstance, inferInstance⟩
  have hfac : Abelian.factorThruImage f ≫ (Prod.imageIso f).hom = p := by
    rw [← cancel_mono ι, Category.assoc, Prod.imageIso_hom_comp, Abelian.image.fac]
    exact Prod.hom_ext (Abelian.image.fac f.1).symm (Abelian.image.fac f.2).symm
  constructor
  · intro _
    have : IsIso p := by rw [← hfac]; infer_instance
    exact (Prod.isIso_iff p).mp this
  · rintro ⟨_, _⟩
    have : IsIso (Abelian.factorThruImage f ≫ (Prod.imageIso f).hom) := by
      rw [hfac]; exact (Prod.isIso_iff p).mpr ⟨inferInstance, inferInstance⟩
    exact IsIso.of_isIso_comp_right (Abelian.factorThruImage f) (Prod.imageIso f).hom

/-- A morphism in `C × D` is a normal epimorphism if and only if both components are normal
epimorphisms. -/
theorem Prod.nonempty_normalEpi_iff {X Y : C × D} (f : X ⟶ Y) :
    Nonempty (NormalEpi f) ↔ Nonempty (NormalEpi f.1) ∧ Nonempty (NormalEpi f.2) := by
  rw [nonempty_normalEpi_iff_isIso_factorThruCoimage,
    nonempty_normalEpi_iff_isIso_factorThruCoimage,
    nonempty_normalEpi_iff_isIso_factorThruCoimage]
  let π : X ⟶ (Abelian.coimage f.1, Abelian.coimage f.2) :=
    (Abelian.coimage.π f.1, Abelian.coimage.π f.2)
  let i : (Abelian.coimage f.1, Abelian.coimage f.2) ⟶ Y :=
    (Abelian.factorThruCoimage f.1, Abelian.factorThruCoimage f.2)
  have : Epi π := (Prod.epi_iff π).mpr ⟨inferInstance, inferInstance⟩
  have hfac : (Prod.coimageIso f).inv ≫ Abelian.factorThruCoimage f = i := by
    rw [← cancel_epi π]
    have hπ : π ≫ (Prod.coimageIso f).inv ≫ Abelian.factorThruCoimage f = f := by
      have h1 := Prod.π_comp_coimageIso_hom f
      change Abelian.coimage.π f ≫ (Prod.coimageIso f).hom = π at h1
      rw [← h1, Category.assoc, Iso.hom_inv_id_assoc, Abelian.coimage.fac]
    rw [hπ]
    exact Prod.hom_ext (Abelian.coimage.fac f.1).symm (Abelian.coimage.fac f.2).symm
  constructor
  · intro _
    have : IsIso i := by rw [← hfac]; infer_instance
    exact (Prod.isIso_iff i).mp this
  · rintro ⟨_, _⟩
    have : IsIso ((Prod.coimageIso f).inv ≫ Abelian.factorThruCoimage f) := by
      rw [hfac]; exact (Prod.isIso_iff i).mpr ⟨inferInstance, inferInstance⟩
    exact IsIso.of_isIso_comp_left (Prod.coimageIso f).inv (Abelian.factorThruCoimage f)

/-- A morphism in `C × D` is strict if and only if both components are strict. -/
theorem Prod.isStrictMorphism_iff {X Y : C × D} (f : X ⟶ Y) :
    IsStrictMorphism f ↔ IsStrictMorphism f.1 ∧ IsStrictMorphism f.2 := by
  rw [Preabelian.isStrictMorphism_iff, Preabelian.isStrictMorphism_iff,
    Preabelian.isStrictMorphism_iff, Prod.coimageImageComparison_eq]
  let m : (Abelian.coimage f.1, Abelian.coimage f.2) ⟶
      (Abelian.image f.1, Abelian.image f.2) :=
    (Abelian.coimageImageComparison f.1, Abelian.coimageImageComparison f.2)
  constructor
  · intro _
    have : IsIso (m ≫ (Prod.imageIso f).inv) :=
      IsIso.of_isIso_comp_left (Prod.coimageIso f).hom _
    have : IsIso m := IsIso.of_isIso_comp_right m (Prod.imageIso f).inv
    exact (Prod.isIso_iff m).mp this
  · rintro ⟨_, _⟩
    have : IsIso m := (Prod.isIso_iff m).mpr ⟨inferInstance, inferInstance⟩
    infer_instance

end CanonicalIsos

section Inheritance

open scoped ZeroObject

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable [Preadditive C] [Preadditive D] [IsPreabelian C] [IsPreabelian D]

private lemma pullback_stability_prod_iff
    {P_C : ∀ {X Y : C}, (X ⟶ Y) → Prop} {P_D : ∀ {X Y : D}, (X ⟶ Y) → Prop}
    {P_CD : ∀ {X Y : C × D}, (X ⟶ Y) → Prop}
    {Q_C : ∀ {X Y : C}, (X ⟶ Y) → Prop} {Q_D : ∀ {X Y : D}, (X ⟶ Y) → Prop}
    {Q_CD : ∀ {X Y : C × D}, (X ⟶ Y) → Prop}
    (hP : ∀ {X Y : C × D} (f : X ⟶ Y), P_CD f ↔ P_C f.1 ∧ P_D f.2)
    (hQ : ∀ {X Y : C × D} (f : X ⟶ Y), Q_CD f ↔ Q_C f.1 ∧ Q_D f.2)
    (hP_idC : P_C (𝟙 (0 : C))) (hP_idD : P_D (𝟙 (0 : D))) :
    (∀ {A B E F : C × D} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ F} {d : E ⟶ F},
      IsPullback a b c d → P_CD d → Q_CD a) ↔
    (∀ {A B E F : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ F} {d : E ⟶ F},
      IsPullback a b c d → P_C d → Q_C a) ∧
    (∀ {A B E F : D} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ F} {d : E ⟶ F},
      IsPullback a b c d → P_D d → Q_D a) := by
  constructor
  · intro h
    refine ⟨fun {A B E F a b c d} sq hd ↦ ?_, fun {A B E F a b c d} sq hd ↦ ?_⟩
    · have sq' : IsPullback ((a, 𝟙 (0 : D)) : (A, (0 : D)) ⟶ (B, (0 : D)))
          ((b, 𝟙 (0 : D)) : (A, (0 : D)) ⟶ (E, (0 : D)))
          ((c, 𝟙 (0 : D)) : (B, (0 : D)) ⟶ (F, (0 : D)))
          ((d, 𝟙 (0 : D)) : (E, (0 : D)) ⟶ (F, (0 : D))) :=
        IsPullback.prod sq (IsPullback.of_id_fst (f := 𝟙 (0 : D)))
      exact ((hQ _).mp (h sq' ((hP _).mpr ⟨hd, hP_idD⟩))).1
    · have sq' : IsPullback ((𝟙 (0 : C), a) : ((0 : C), A) ⟶ ((0 : C), B))
          ((𝟙 (0 : C), b) : ((0 : C), A) ⟶ ((0 : C), E))
          ((𝟙 (0 : C), c) : ((0 : C), B) ⟶ ((0 : C), F))
          ((𝟙 (0 : C), d) : ((0 : C), E) ⟶ ((0 : C), F)) :=
        IsPullback.prod (IsPullback.of_id_fst (f := 𝟙 (0 : C))) sq
      exact ((hQ _).mp (h sq' ((hP _).mpr ⟨hP_idC, hd⟩))).2
  · rintro ⟨hC, hD⟩ A B E F a b c d sq hd
    rcases (hP d).mp hd with ⟨hd1, hd2⟩
    exact (hQ a).mpr ⟨hC sq.fst hd1, hD sq.snd hd2⟩

private lemma pushout_stability_prod_iff
    {P_C : ∀ {X Y : C}, (X ⟶ Y) → Prop} {P_D : ∀ {X Y : D}, (X ⟶ Y) → Prop}
    {P_CD : ∀ {X Y : C × D}, (X ⟶ Y) → Prop}
    {Q_C : ∀ {X Y : C}, (X ⟶ Y) → Prop} {Q_D : ∀ {X Y : D}, (X ⟶ Y) → Prop}
    {Q_CD : ∀ {X Y : C × D}, (X ⟶ Y) → Prop}
    (hP : ∀ {X Y : C × D} (f : X ⟶ Y), P_CD f ↔ P_C f.1 ∧ P_D f.2)
    (hQ : ∀ {X Y : C × D} (f : X ⟶ Y), Q_CD f ↔ Q_C f.1 ∧ Q_D f.2)
    (hP_idC : P_C (𝟙 (0 : C))) (hP_idD : P_D (𝟙 (0 : D))) :
    (∀ {A B E F : C × D} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ F} {d : E ⟶ F},
      IsPushout a b c d → P_CD a → Q_CD d) ↔
    (∀ {A B E F : C} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ F} {d : E ⟶ F},
      IsPushout a b c d → P_C a → Q_C d) ∧
    (∀ {A B E F : D} {a : A ⟶ B} {b : A ⟶ E} {c : B ⟶ F} {d : E ⟶ F},
      IsPushout a b c d → P_D a → Q_D d) := by
  constructor
  · intro h
    refine ⟨fun {A B E F a b c d} sq ha ↦ ?_, fun {A B E F a b c d} sq ha ↦ ?_⟩
    · have sq' : IsPushout ((a, 𝟙 (0 : D)) : (A, (0 : D)) ⟶ (B, (0 : D)))
          ((b, 𝟙 (0 : D)) : (A, (0 : D)) ⟶ (E, (0 : D)))
          ((c, 𝟙 (0 : D)) : (B, (0 : D)) ⟶ (F, (0 : D)))
          ((d, 𝟙 (0 : D)) : (E, (0 : D)) ⟶ (F, (0 : D))) :=
        IsPushout.prod sq (IsPushout.of_id_fst (f := 𝟙 (0 : D)))
      exact ((hQ _).mp (h sq' ((hP _).mpr ⟨ha, hP_idD⟩))).1
    · have sq' : IsPushout ((𝟙 (0 : C), a) : ((0 : C), A) ⟶ ((0 : C), B))
          ((𝟙 (0 : C), b) : ((0 : C), A) ⟶ ((0 : C), E))
          ((𝟙 (0 : C), c) : ((0 : C), B) ⟶ ((0 : C), F))
          ((𝟙 (0 : C), d) : ((0 : C), E) ⟶ ((0 : C), F)) :=
        IsPushout.prod (IsPushout.of_id_fst (f := 𝟙 (0 : C))) sq
      exact ((hQ _).mp (h sq' ((hP _).mpr ⟨hP_idC, ha⟩))).2
  · rintro ⟨hC, hD⟩ A B E F a b c d sq ha
    rcases (hP a).mp ha with ⟨ha1, ha2⟩
    exact (hQ d).mpr ⟨hC sq.fst ha1, hD sq.snd ha2⟩

/-- `C × D` is left semi-abelian if and only if both `C` and `D` are left semi-abelian. -/
theorem isLeftSemiAbelian_prod_iff :
    IsLeftSemiAbelian (C × D) ↔ IsLeftSemiAbelian C ∧ IsLeftSemiAbelian D := by
  rw [isLeftSemiAbelian_iff, isLeftSemiAbelian_iff, isLeftSemiAbelian_iff]
  exact pullback_stability_prod_iff
    (fun f ↦ Prod.nonempty_normalEpi_iff f) (fun f ↦ Prod.epi_iff f)
    ⟨normalEpiId (0 : C)⟩ ⟨normalEpiId (0 : D)⟩

/-- `C × D` is right semi-abelian if and only if both `C` and `D` are right semi-abelian. -/
theorem isRightSemiAbelian_prod_iff :
    IsRightSemiAbelian (C × D) ↔ IsRightSemiAbelian C ∧ IsRightSemiAbelian D := by
  rw [isRightSemiAbelian_iff, isRightSemiAbelian_iff, isRightSemiAbelian_iff]
  exact pushout_stability_prod_iff
    (fun f ↦ Prod.nonempty_normalMono_iff f) (fun f ↦ Prod.mono_iff f)
    ⟨normalMonoId (0 : C)⟩ ⟨normalMonoId (0 : D)⟩

/-- `C × D` is semi-abelian if and only if both `C` and `D` are semi-abelian. -/
theorem isSemiAbelian_prod_iff :
    IsSemiAbelian (C × D) ↔ IsSemiAbelian C ∧ IsSemiAbelian D := by
  rw [isSemiAbelian_iff, isSemiAbelian_iff, isSemiAbelian_iff,
    isLeftSemiAbelian_prod_iff, isRightSemiAbelian_prod_iff]
  tauto

/-- `C × D` is left integral if and only if both `C` and `D` are left integral. -/
theorem isLeftIntegral_prod_iff :
    IsLeftIntegral (C × D) ↔ IsLeftIntegral C ∧ IsLeftIntegral D := by
  rw [isLeftIntegral_iff, isLeftIntegral_iff, isLeftIntegral_iff]
  exact pullback_stability_prod_iff
    (fun f ↦ Prod.epi_iff f) (fun f ↦ Prod.epi_iff f) inferInstance inferInstance

/-- `C × D` is right integral if and only if both `C` and `D` are right integral. -/
theorem isRightIntegral_prod_iff :
    IsRightIntegral (C × D) ↔ IsRightIntegral C ∧ IsRightIntegral D := by
  rw [isRightIntegral_iff, isRightIntegral_iff, isRightIntegral_iff]
  exact pushout_stability_prod_iff
    (fun f ↦ Prod.mono_iff f) (fun f ↦ Prod.mono_iff f) inferInstance inferInstance

/-- `C × D` is integral if and only if both `C` and `D` are integral. -/
theorem isIntegral_prod_iff :
    IsIntegral (C × D) ↔ IsIntegral C ∧ IsIntegral D := by
  rw [isIntegral_iff, isIntegral_iff, isIntegral_iff,
    isLeftIntegral_prod_iff, isRightIntegral_prod_iff]
  tauto

/-- `C × D` is left quasi-abelian if and only if both `C` and `D` are left quasi-abelian. -/
theorem isLeftQuasiAbelian_prod_iff :
    IsLeftQuasiAbelian (C × D) ↔ IsLeftQuasiAbelian C ∧ IsLeftQuasiAbelian D := by
  rw [isLeftQuasiAbelian_iff, isLeftQuasiAbelian_iff, isLeftQuasiAbelian_iff]
  exact pullback_stability_prod_iff
    (fun f ↦ Prod.nonempty_normalEpi_iff f) (fun f ↦ Prod.nonempty_normalEpi_iff f)
    ⟨normalEpiId (0 : C)⟩ ⟨normalEpiId (0 : D)⟩

/-- `C × D` is right quasi-abelian if and only if both `C` and `D` are right quasi-abelian. -/
theorem isRightQuasiAbelian_prod_iff :
    IsRightQuasiAbelian (C × D) ↔ IsRightQuasiAbelian C ∧ IsRightQuasiAbelian D := by
  rw [isRightQuasiAbelian_iff, isRightQuasiAbelian_iff, isRightQuasiAbelian_iff]
  exact pushout_stability_prod_iff
    (fun f ↦ Prod.nonempty_normalMono_iff f) (fun f ↦ Prod.nonempty_normalMono_iff f)
    ⟨normalMonoId (0 : C)⟩ ⟨normalMonoId (0 : D)⟩

/-- `C × D` is quasi-abelian if and only if both `C` and `D` are quasi-abelian. -/
theorem isQuasiAbelian_prod_iff :
    IsQuasiAbelian (C × D) ↔ IsQuasiAbelian C ∧ IsQuasiAbelian D := by
  rw [isQuasiAbelian_iff, isQuasiAbelian_iff, isQuasiAbelian_iff,
    isLeftQuasiAbelian_prod_iff, isRightQuasiAbelian_prod_iff]
  tauto

/-- The product of two left semi-abelian preabelian categories is left semi-abelian. -/
instance instIsLeftSemiAbelianProd [IsLeftSemiAbelian C] [IsLeftSemiAbelian D] :
    IsLeftSemiAbelian (C × D) :=
  isLeftSemiAbelian_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two right semi-abelian preabelian categories is right semi-abelian. -/
instance instIsRightSemiAbelianProd [IsRightSemiAbelian C] [IsRightSemiAbelian D] :
    IsRightSemiAbelian (C × D) :=
  isRightSemiAbelian_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two semi-abelian preabelian categories is semi-abelian. -/
instance instIsSemiAbelianProd [IsSemiAbelian C] [IsSemiAbelian D] :
    IsSemiAbelian (C × D) :=
  isSemiAbelian_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two left integral preabelian categories is left integral. -/
instance instIsLeftIntegralProd [IsLeftIntegral C] [IsLeftIntegral D] :
    IsLeftIntegral (C × D) :=
  isLeftIntegral_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two right integral preabelian categories is right integral. -/
instance instIsRightIntegralProd [IsRightIntegral C] [IsRightIntegral D] :
    IsRightIntegral (C × D) :=
  isRightIntegral_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two integral preabelian categories is integral. -/
instance instIsIntegralProd [IsIntegral C] [IsIntegral D] :
    IsIntegral (C × D) :=
  isIntegral_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two left quasi-abelian preabelian categories is left quasi-abelian. -/
instance instIsLeftQuasiAbelianProd [IsLeftQuasiAbelian C] [IsLeftQuasiAbelian D] :
    IsLeftQuasiAbelian (C × D) :=
  isLeftQuasiAbelian_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two right quasi-abelian preabelian categories is right quasi-abelian. -/
instance instIsRightQuasiAbelianProd [IsRightQuasiAbelian C] [IsRightQuasiAbelian D] :
    IsRightQuasiAbelian (C × D) :=
  isRightQuasiAbelian_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The product of two quasi-abelian preabelian categories is quasi-abelian. -/
instance instIsQuasiAbelianProd [IsQuasiAbelian C] [IsQuasiAbelian D] :
    IsQuasiAbelian (C × D) :=
  isQuasiAbelian_prod_iff.mpr ⟨inferInstance, inferInstance⟩

end Inheritance

end CategoryTheory.Preabelian

end PaperLib
