module

public import PaperLib.RepresentationTheory.TauTilting.Pair

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt

/-!
# Linear Independence of $\delta$-Vectors, Summand Bound, and Uniqueness of $P$

Building on `PaperLib.RepresentationTheory.TauTilting.Pair`, this module establishes
Proposition 2 of Adachi–Iyama–Reiten's $\tau$-tilting theory over an arbitrary field `k` and
finite-dimensional `k`-algebra `Λ`:

1. `ModuleCat.linearIndependent_deltaVector_of_isTauRigidPair`: the $\delta$-vectors of the
   indecomposable direct summands of a $\tau$-rigid pair `(M, P)` (negated on `P`) are
   $\mathbb{Z}$-linearly independent.
2. `ModuleCat.numIndecSummands_add_le_regular_of_isTauRigidPair`: `|M| + |P| ≤ |Λ|`.
3. `ModuleCat.nonempty_iso_proj_of_isBasicTauTiltingPair`: if `(M, P)` and `(M', P')` are basic
   $\tau$-tilting pairs with `M ≅ M'`, then `P ≅ P'`.

## Main declarations

* `ModuleCat.linearIndependent_deltaVector_of_isTauRigidPair`
* `ModuleCat.numIndecSummands_add_le_regular_of_isTauRigidPair`
* `ModuleCat.nonempty_iso_proj_of_isBasicTauTiltingPair`

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

section Helpers

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

private lemma finiteDimensional_of_retract_li {X M : ModuleCat.{u} Λ}
    [FiniteDimensional k M] (r : Retract X M) : FiniteDimensional k X :=
  have : Mono r.i := ⟨fun _ _ h ↦ by simpa [Category.assoc, r.retract] using congrArg (· ≫ r.r) h⟩
  (finDimProp k Λ).prop_of_mono r.i (by rwa [finDimProp_iff])

private lemma finiteDimensional_biproduct_li {ι : Type} [Finite ι] {U : ι → ModuleCat.{u} Λ}
    (hfin : ∀ i, FiniteDimensional k (U i)) :
    FiniteDimensional k (biproduct U : ModuleCat.{u} Λ) :=
  (finDimProp_iff k Λ _).mp (prop_biproduct_finite U fun i ↦ (finDimProp_iff k Λ _).mpr (hfin i))

private lemma moduleFinite_biproduct_li {ι : Type} [Finite ι] {U : ι → ModuleCat.{u} Λ}
    (hU : ∀ i, Module.Finite Λ (U i)) : Module.Finite Λ (biproduct U : ModuleCat.{u} Λ) :=
  let _ := Fintype.ofFinite ι
  Module.Finite.equiv ((TauCeti.biproductDirectSumEquiv U).trans
    (DirectSum.linearEquivFunOnFintype Λ ι fun i ↦ (U i : Type u))).symm

private lemma biproduct_elem_decomp_li {ι : Type} [Fintype ι] (F : ι → ModuleCat.{u} Λ)
    (x : (biproduct F : ModuleCat.{u} Λ)) :
    x = ∑ i : ι, (biproduct.ι F i).hom ((biproduct.π F i).hom x) := by
  have htot : (∑ i : ι, biproduct.π F i ≫ biproduct.ι F i).hom x = x := by
    rw [biproduct.total]; rfl
  conv_lhs => rw [← htot]
  rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]; rfl

private lemma epi_biproduct_map_li {d : ℕ} {A B : ModuleCat.{u} Λ} (f : A ⟶ B) [hf : Epi f] :
    Epi (biproduct.map (fun _ : Fin d ↦ f)) := by
  rw [ModuleCat.epi_iff_surjective]; intro y
  choose v hv using fun j : Fin d ↦
    (ModuleCat.epi_iff_surjective f).mp hf ((biproduct.π (fun _ : Fin d ↦ B) j).hom y)
  refine ⟨∑ j : Fin d, (biproduct.ι (fun _ : Fin d ↦ A) j).hom (v j), ?_⟩
  apply (ModuleCat.mono_iff_injective (biproductIsoPi _).hom).mp inferInstance
  funext j
  change (biproduct.π (fun _ : Fin d ↦ B) j).hom ((biproduct.map (fun _ : Fin d ↦ f)).hom _) =
    (biproduct.π (fun _ : Fin d ↦ B) j).hom y
  rw [map_sum, map_sum, Finset.sum_eq_single j]
  · change (biproduct.ι (fun _ : Fin d ↦ A) j ≫ biproduct.map (fun _ : Fin d ↦ f) ≫
      biproduct.π (fun _ : Fin d ↦ B) j).hom (v j) = _
    rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_π_self, Category.comp_id,
      hv j]
  · intro j' _ hne
    change (biproduct.ι (fun _ : Fin d ↦ A) j' ≫ biproduct.map (fun _ : Fin d ↦ f) ≫
      biproduct.π (fun _ : Fin d ↦ B) j).hom (v j') = 0
    rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_π_ne _ hne, comp_zero]; rfl
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma epi_biproductFinMulHom_li (r s : ℕ) (M : ModuleCat.{u} Λ) :
    Epi (biproduct.lift fun j : Fin r ↦ biproduct.lift fun l : Fin s ↦
      biproduct.π (fun _ : Fin (r * s) ↦ M) (finProdFinEquiv (j, l))) := by
  let eMul : (⨁ fun _ : Fin (r * s) ↦ M) ⟶ (⨁ fun _ : Fin r ↦ (⨁ fun _ : Fin s ↦ M)) :=
    biproduct.lift fun j ↦ biproduct.lift fun l ↦
      biproduct.π (fun _ : Fin (r * s) ↦ M) (finProdFinEquiv (j, l))
  let eInv : (⨁ fun _ : Fin r ↦ (⨁ fun _ : Fin s ↦ M)) ⟶ (⨁ fun _ : Fin (r * s) ↦ M) :=
    biproduct.desc fun j ↦ biproduct.desc fun l ↦
      biproduct.ι (fun _ : Fin (r * s) ↦ M) (finProdFinEquiv (j, l))
  have hsec : eInv ≫ eMul = 𝟙 _ := by
    apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext'; intro l
    apply biproduct.hom_ext; intro j'; apply biproduct.hom_ext; intro l'
    by_cases hj : j = j'
    · subst hj; by_cases hl : l = l'
      · subst hl; simp [eMul, eInv]
      · have hne : finProdFinEquiv (j, l) ≠ finProdFinEquiv (j, l') :=
          fun h ↦ hl (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [eMul, eInv, biproduct.ι_π_ne _ hl, biproduct.ι_π_ne _ hne]
    · have hne : finProdFinEquiv (j, l) ≠ finProdFinEquiv (j', l') :=
        fun h ↦ hj (congrArg Prod.fst (finProdFinEquiv.injective h))
      simp [eMul, eInv, biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ hne]
  have : Epi (eInv ≫ eMul) := by rw [hsec]; infer_instance
  exact epi_of_epi eInv eMul

private noncomputable def biproductDirectSumFin {m : ℕ} (F : Fin m → ModuleCat.{u} Λ) :
    ((biproduct F : ModuleCat.{u} Λ) : Type u) ≃ₗ[Λ] DirectSum (Fin m) fun a ↦ (F a : Type u) :=
  TauCeti.biproductDirectSumEquiv F

private lemma indecomposableMultiplicity_biproduct_double
    {b : ℕ} (Q : Fin b → ModuleCat.{u} Λ) (P : ModuleCat.{u} Λ)
    (hQfin : ∀ s', FiniteDimensional k (Q s'))
    (hQind : ∀ s', Indecomposable (Q s'))
    (hQneq : ∀ s' s'', s' ≠ s'' → ¬ Nonempty (Q s' ≅ Q s''))
    (s : Fin b) (eQi : Q s ≅ P) (c : Fin b → ℕ) :
    let Fb : Fin b → ModuleCat.{u} Λ := fun s' ↦ biproduct (fun _ : Fin (c s') ↦ Q s')
    let Y : ModuleCat.{u} Λ := biproduct Fb
    have : IsNoetherian Λ Y :=
      have : FiniteDimensional k Y := finiteDimensional_biproduct_li (k := k) fun s' ↦
        finiteDimensional_biproduct_li (k := k) fun _ ↦ hQfin s'
      isNoetherian_of_tower k inferInstance
    have : IsArtinian Λ Y :=
      have : FiniteDimensional k Y := finiteDimensional_biproduct_li (k := k) fun s' ↦
        finiteDimensional_biproduct_li (k := k) fun _ ↦ hQfin s'
      isArtinian_of_tower k inferInstance
    TauCeti.indecomposableMultiplicity Λ Y P = c s := by
  classical
  intro Fb Y _ _
  have hsub_fin : ∀ s', IsNoetherian Λ (Fb s') ∧ IsArtinian Λ (Fb s') := fun s' ↦ by
    have : FiniteDimensional k (Fb s') :=
      finiteDimensional_biproduct_li (k := k) fun _ ↦ hQfin s'
    exact ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩
  let : ∀ s', IsNoetherian Λ (Fb s') := fun s' ↦ (hsub_fin s').1
  let : ∀ s', IsArtinian Λ (Fb s') := fun s' ↦ (hsub_fin s').2
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (biproductDirectSumFin Fb),
    Module.indecomposableMultiplicity_directSum]
  have hQ_fin_Λ : ∀ s', IsNoetherian Λ (Q s') ∧ IsArtinian Λ (Q s') := fun s' ↦
    have := hQfin s'
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩
  let : ∀ s', IsNoetherian Λ (Q s') := fun s' ↦ (hQ_fin_Λ s').1
  let : ∀ s', IsArtinian Λ (Q s') := fun s' ↦ (hQ_fin_Λ s').2
  have hterm : ∀ s', TauCeti.indecomposableMultiplicity Λ (Fb s') P =
      if s' = s then c s else 0 := fun s' ↦ by
    rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv
        (biproductDirectSumFin (fun _ : Fin (c s') ↦ Q s')),
      Module.indecomposableMultiplicity_directSum]
    split_ifs with hs'
    · subst hs'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [TauCeti.indecomposableMultiplicity_self
        ((TauCeti.indecomposable_iff_isIndecomposableModule (Q s')).mp (hQind s'))
        eQi.toLinearEquiv, mul_one]
    · refine Finset.sum_eq_zero fun _ _ ↦ ?_
      refine TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv
        ((TauCeti.indecomposable_iff_isIndecomposableModule (Q s')).mp (hQind s'))
        ⟨fun e ↦ hs' (by by_contra hne; exact hQneq s' s hne ⟨e.toModuleIso ≪≫ eQi.symm⟩)⟩
  simp_rw [hterm]
  simp

variable [FiniteDimensional k Λ]

private lemma isTauRigid_of_additiveClosure {M₀ M : ModuleCat.{u} Λ}
    [FiniteDimensional k M₀] [FiniteDimensional k M]
    (hM₀ : let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
      IsTauRigid k M₀)
    (hadd : TauCeti.additiveClosure M₀ M) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    IsTauRigid k M := by
  dsimp only
  let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  have hsplit := (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M₀ M₀).mp hM₀
  have hfac := facClass_le_of_additiveClosure k hadd
  rw [isTauRigid_iff]
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mpr fun Y hY ↦ ?_
  exact isExtOneSplit_of_retract r.i r.r r.retract
    (isExtOneSplit_biproduct (fun _ : Fin d ↦ M₀) Y fun _ ↦ hsplit Y (hfac Y hY))

private lemma projective_of_additiveClosure {P₀ P : ModuleCat.{u} Λ}
    [Projective P₀] (hadd : TauCeti.additiveClosure P₀ P) : Projective P := by
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  have : Projective (biproduct (fun _ : Fin d ↦ P₀)) := ⟨fun {E Z} u e _ ↦ by
    have hcomp : ∀ i : Fin d, ∃ v : P₀ ⟶ E, v ≫ e = biproduct.ι (fun _ : Fin d ↦ P₀) i ≫ u :=
      fun i ↦ ⟨Projective.factorThru _ e, Projective.factorThru_comp _ e⟩
    choose v hv using hcomp
    exact ⟨biproduct.desc v, biproduct.hom_ext' _ _ fun i ↦ by
      rw [← Category.assoc, biproduct.ι_desc, hv i]⟩⟩
  exact Retract.projective r

private lemma subsingleton_hom_of_additiveClosure {P₀ P M₀ M : ModuleCat.{u} Λ}
    (h : Subsingleton (P₀ ⟶ M₀))
    (hP : TauCeti.additiveClosure P₀ P) (hM : TauCeti.additiveClosure M₀ M) :
    Subsingleton (P ⟶ M) := by
  obtain ⟨dP, ⟨rP⟩⟩ := TauCeti.additiveClosure_iff.mp hP
  obtain ⟨dM, ⟨rM⟩⟩ := TauCeti.additiveClosure_iff.mp hM
  refine ⟨fun f g ↦ ?_⟩
  suffices hz : ∀ φ : P ⟶ M, φ = 0 by rw [hz f, hz g]
  intro φ
  have hz_mid : rP.r ≫ φ ≫ rM.i = 0 := by
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro j
    simpa [Category.assoc] using h.elim _ 0
  calc φ = (rP.i ≫ rP.r) ≫ φ ≫ (rM.i ≫ rM.r) := by
        rw [rP.retract, rM.retract, Category.id_comp, Category.comp_id]
    _ = rP.i ≫ (rP.r ≫ φ ≫ rM.i) ≫ rM.r := by simp only [Category.assoc]
    _ = 0 := by rw [hz_mid, zero_comp, comp_zero]

private lemma isTauRigidPair_of_additiveClosure {M₀ P₀ M P : ModuleCat.{u} Λ}
    [FiniteDimensional k M₀] [FiniteDimensional k M]
    (h0 : let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
      IsTauRigidModulePair k M₀ P₀)
    (hM : TauCeti.additiveClosure M₀ M) (hP : TauCeti.additiveClosure P₀ P) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    IsTauRigidModulePair k M P := by
  dsimp only
  have : Projective P₀ := h0.1
  exact ⟨projective_of_additiveClosure hP, isTauRigid_of_additiveClosure h0.2.1 hM,
    subsingleton_hom_of_additiveClosure h0.2.2 hP hM⟩

private noncomputable def biproductSnocIso {r : ℕ} (F : Fin (r + 1) → ModuleCat.{u} Λ) :
    biproduct F ≅ biproduct (fun a : Fin r ↦ F a.castSucc) ⊞ F (Fin.last r) :=
  let F' : Fin r → ModuleCat.{u} Λ := fun a ↦ F a.castSucc
  { hom := biprod.lift (biproduct.lift fun a ↦ biproduct.π F a.castSucc)
      (biproduct.π F (Fin.last r))
    inv := biprod.desc (biproduct.desc fun a ↦ biproduct.ι F a.castSucc)
      (biproduct.ι F (Fin.last r))
    hom_inv_id := by
      apply biproduct.hom_ext'; intro a
      rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add]
      refine Fin.lastCases ?_ (fun j ↦ ?_) a
      · have h0 : biproduct.ι F (Fin.last r) ≫
            (biproduct.lift fun a : Fin r ↦ biproduct.π F a.castSucc) = 0 := by
          apply biproduct.hom_ext; intro l
          simp [biproduct.ι_π_ne F (Fin.castSucc_ne_last l).symm]
        rw [← Category.assoc, h0, zero_comp, zero_add, ← Category.assoc]; simp
      · have h1 : biproduct.ι F j.castSucc ≫
            (biproduct.lift fun a : Fin r ↦ biproduct.π F a.castSucc) = biproduct.ι F' j := by
          apply biproduct.hom_ext; intro l
          by_cases h : j = l
          · subst h; simp [F']
          · simp [F', biproduct.ι_π_ne F' h,
              biproduct.ι_π_ne F ((Fin.castSucc_injective _).ne h)]
        rw [← Category.assoc, h1, ← Category.assoc,
          biproduct.ι_π_ne F (Fin.castSucc_ne_last j), zero_comp, add_zero]
        change biproduct.ι F' j ≫ biproduct.desc (fun a ↦ biproduct.ι F a.castSucc) = _
        rw [biproduct.ι_desc]
    inv_hom_id := by
      apply biprod.hom_ext'
      · apply biproduct.hom_ext'; intro j; apply biprod.hom_ext
        · apply biproduct.hom_ext; intro l
          by_cases h : j = l
          · subst h; simp
          · simp only [biprod.inl_desc_assoc, biproduct.ι_desc_assoc, Category.assoc,
              biprod.lift_fst, biproduct.lift_π, Category.comp_id, BinaryBicone.inl_fst]
            rw [biproduct.ι_π_ne F ((Fin.castSucc_injective _).ne h), biproduct.ι_π_ne F' h]
        · simp [Fin.castSucc_ne_last j]
      · apply biprod.hom_ext
        · apply biproduct.hom_ext; intro j
          simp [(Fin.castSucc_ne_last j).symm]
        · simp }

private lemma deltaVector_biproduct_linearCombination [IsArtinianRing Λ] {n r : ℕ}
    (Pfam : Fin n → ModuleCat.{u} Λ) (U : Fin r → ModuleCat.{u} Λ)
    (hU : ∀ a, Module.Finite Λ (U a)) (c : Fin r → ℕ) :
    let X : ModuleCat.{u} Λ := biproduct (fun a : Fin r ↦ biproduct (fun _ : Fin (c a) ↦ U a))
    have : Module.Finite Λ X :=
      moduleFinite_biproduct_li fun a ↦ moduleFinite_biproduct_li fun _ ↦ hU a
    deltaVector Pfam X = ∑ a : Fin r, (c a : ℤ) • deltaVector Pfam (U a) := by
  classical
  dsimp only
  have hconst : ∀ (m : ℕ) (W : ModuleCat.{u} Λ) [Module.Finite Λ W],
      have : Module.Finite Λ (biproduct (fun _ : Fin m ↦ W) : ModuleCat.{u} Λ) :=
        moduleFinite_biproduct_li (U := fun _ : Fin m ↦ W) fun _ ↦ inferInstance
      deltaVector Pfam (biproduct (fun _ : Fin m ↦ W)) = (m : ℤ) • deltaVector Pfam W := by
    intro m W _; induction m with
    | zero =>
      have hz : IsZero (biproduct (fun _ : Fin 0 ↦ W)) := TauCeti.isZero_biproduct_of_isEmpty _
      let : Subsingleton (0 : ModuleCat.{u} Λ) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      let : Module.Finite Λ (0 : ModuleCat.{u} Λ) := inferInstance
      let h0 : Module.Finite Λ (biproduct (fun _ : Fin 0 ↦ W) : ModuleCat.{u} Λ) :=
        moduleFinite_biproduct_li (U := fun _ : Fin 0 ↦ W) fun _ ↦ inferInstance
      have heq := deltaVector_of_iso Pfam (hz.iso (isZero_zero _))
      rw [deltaVector_zero] at heq
      convert heq using 1
      simp
    | succ m ihm =>
      let G : Fin (m + 1) → ModuleCat.{u} Λ := fun _ ↦ W
      let G' : Fin m → ModuleCat.{u} Λ := fun _ ↦ W
      have hG : Module.Finite Λ (biproduct G : ModuleCat.{u} Λ) :=
        moduleFinite_biproduct_li (U := G) fun _ ↦ inferInstance
      have hG' : Module.Finite Λ (biproduct G' : ModuleCat.{u} Λ) :=
        moduleFinite_biproduct_li (U := G') fun _ ↦ inferInstance
      have hBip : Module.Finite Λ (biproduct G' ⊞ W : ModuleCat.{u} Λ) :=
        Module.Finite.equiv (ModuleCat.biprodIsoProd (biproduct G') W).symm.toLinearEquiv
      have h1 : deltaVector Pfam (biproduct G) = deltaVector Pfam (biproduct G' ⊞ W) :=
        deltaVector_of_iso Pfam (biproductSnocIso G)
      have h2 : deltaVector Pfam (biproduct G' ⊞ W) = deltaVector Pfam (biproduct G') +
          deltaVector Pfam W :=
        deltaVector_biprod Pfam (biproduct G') W
      change deltaVector Pfam (biproduct G) = _
      rw [h1, h2, ihm, Nat.cast_succ, add_smul, one_smul]
  induction r with
  | zero =>
    have hz : IsZero (biproduct (fun a : Fin 0 ↦ biproduct (fun _ : Fin (c a) ↦ U a))) :=
      TauCeti.isZero_biproduct_of_isEmpty _
    let : Subsingleton (0 : ModuleCat.{u} Λ) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    let : Module.Finite Λ (0 : ModuleCat.{u} Λ) := inferInstance
    let h0 : Module.Finite Λ
        (biproduct (fun a : Fin 0 ↦ biproduct (fun _ : Fin (c a) ↦ U a)) : ModuleCat.{u} Λ) :=
      moduleFinite_biproduct_li fun a ↦ moduleFinite_biproduct_li fun _ ↦ hU a
    have heq := deltaVector_of_iso Pfam (hz.iso (isZero_zero _))
    rw [deltaVector_zero] at heq
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    convert heq
  | succ r ih =>
    let F : Fin (r + 1) → ModuleCat.{u} Λ := fun a ↦ biproduct (fun _ : Fin (c a) ↦ U a)
    let F' : Fin r → ModuleCat.{u} Λ := fun a ↦ F a.castSucc
    have hFfin : ∀ a, Module.Finite Λ (F a) := fun a ↦
      moduleFinite_biproduct_li (U := fun _ : Fin (c a) ↦ U a) fun _ ↦ hU a
    have hF : Module.Finite Λ (biproduct F : ModuleCat.{u} Λ) :=
      moduleFinite_biproduct_li (U := F) hFfin
    have hF' : Module.Finite Λ (biproduct F' : ModuleCat.{u} Λ) :=
      moduleFinite_biproduct_li (U := F') fun a ↦ hFfin a.castSucc
    have hFlast : Module.Finite Λ (F (Fin.last r)) := hFfin (Fin.last r)
    have hBip : Module.Finite Λ (biproduct F' ⊞ F (Fin.last r) : ModuleCat.{u} Λ) :=
      Module.Finite.equiv
        (ModuleCat.biprodIsoProd (biproduct F') (F (Fin.last r))).symm.toLinearEquiv
    have h1 : deltaVector Pfam (biproduct F) =
        deltaVector Pfam (biproduct F' ⊞ F (Fin.last r)) :=
      deltaVector_of_iso Pfam (biproductSnocIso F)
    have h2 : deltaVector Pfam (biproduct F' ⊞ F (Fin.last r)) =
        deltaVector Pfam (biproduct F') + deltaVector Pfam (F (Fin.last r)) :=
      deltaVector_biprod Pfam (biproduct F') (F (Fin.last r))
    rw [h1, h2, ih (fun a ↦ U a.castSucc) (fun a ↦ hU a.castSucc) (fun a ↦ c a.castSucc),
      Fin.sum_univ_castSucc, hconst (c (Fin.last r)) (U (Fin.last r))]

omit [FiniteDimensional k Λ] in
private lemma isZero_of_hom_biproduct_surj {n₁ n₂ : ℕ} (U₁ : Fin n₁ → ModuleCat.{u} Λ)
    (U₂ : Fin n₂ → ModuleCat.{u} Λ)
    (hfin₁ : ∀ a, FiniteDimensional k (U₁ a))
    (hind₁ : ∀ a, Indecomposable (U₁ a)) (hind₂ : ∀ b, Indecomposable (U₂ b))
    (hneq₁ : ∀ a a', a ≠ a' → ¬ Nonempty (U₁ a ≅ U₁ a'))
    (hdisj : ∀ a b, ¬ Nonempty (U₁ a ≅ U₂ b))
    (h12 : ∃ (r : ℕ) (p : (⨁ fun _ : Fin r ↦ biproduct U₂) ⟶ biproduct U₁), Epi p)
    (h21 : ∃ (s : ℕ) (q : (⨁ fun _ : Fin s ↦ biproduct U₁) ⟶ biproduct U₂), Epi q) :
    IsZero (biproduct U₁) := by
  obtain ⟨r, p, hp⟩ := h12
  obtain ⟨s, q, hq⟩ := h21
  let A := biproduct U₁
  have hAfin : FiniteDimensional k A := finiteDimensional_biproduct_li (k := k) hfin₁
  obtain ⟨Nnil, _, hNnil⟩ := exists_radPow_eq_bot (k := k) U₁ hfin₁ hind₁ hneq₁
  have hcomp_rad : ∀ (i : Fin r) (j : Fin s),
      (biproduct.ι (fun _ : Fin s ↦ A) j ≫ q ≫
        biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p) ∈
      radSubmodule (k := k) U₁ hfin₁ hind₁ hneq₁ := fun i j ↦ by
    rw [mem_radSubmodule_iff]
    intro a
    have : FiniteDimensional k (U₁ a) := hfin₁ a
    have : IsLocalRing (End (U₁ a)) := isLocalRing_end_of_indecomposable (k := k) (hind₁ a)
    have hsum : biproduct.ι U₁ a ≫
        (biproduct.ι (fun _ : Fin s ↦ A) j ≫ q ≫
          biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p) ≫
        biproduct.π U₁ a =
        ∑ b : Fin n₂,
          (biproduct.ι U₁ a ≫ biproduct.ι (fun _ : Fin s ↦ A) j ≫ q ≫ biproduct.π U₂ b) ≫
          (biproduct.ι U₂ b ≫ biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p ≫
            biproduct.π U₁ a) := by
      calc biproduct.ι U₁ a ≫ _
          = biproduct.ι U₁ a ≫ biproduct.ι (fun _ : Fin s ↦ A) j ≫ q ≫
              (∑ b : Fin n₂, biproduct.π U₂ b ≫ biproduct.ι U₂ b) ≫
              biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p ≫ biproduct.π U₁ a := by
            rw [biproduct.total, Category.id_comp]; simp only [Category.assoc]
        _ = _ := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [hsum]
    refine not_isIso_sum_of_indecomposable (k := k) (hind₁ a) Finset.univ _ fun b _ ↦ ?_
    exact not_isIso_comp_of_not_nonempty_iso (hind₁ a) (hind₂ b) (hdisj a b) _ _
  have hsurj_pow : ∀ m : ℕ, ∃ (d : ℕ) (f : Fin d → (A ⟶ A)),
      (∀ t, f t ∈ radPow (k := k) U₁ hfin₁ hind₁ hneq₁ m) ∧
      Function.Surjective (biproduct.desc f).hom := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨1, fun _ ↦ 𝟙 A, fun _ ↦ Submodule.mem_top, fun x ↦ ?_⟩
      refine ⟨(biproduct.ι (fun _ : Fin 1 ↦ A) 0).hom x, ?_⟩
      change (biproduct.ι (fun _ : Fin 1 ↦ A) 0 ≫ biproduct.desc _).hom x = x
      rw [biproduct.ι_desc]; rfl
    | succ m ih =>
      obtain ⟨d, f, hf_mem, hf_surj⟩ := ih
      let g : Fin r × Fin s → (A ⟶ A) := fun ⟨i, j⟩ ↦
        biproduct.ι (fun _ : Fin s ↦ A) j ≫ q ≫
          biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p
      have hg_surj : Function.Surjective (biproduct.desc fun p : Fin r × Fin s ↦ g p).hom := by
        intro x
        obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective p).mp hp x
        have hy_decomp := biproduct_elem_decomp_li (fun _ : Fin r ↦ biproduct U₂) y
        choose z hz using fun i : Fin r ↦
          (ModuleCat.epi_iff_surjective q).mp hq
            ((biproduct.π (fun _ : Fin r ↦ biproduct U₂) i).hom y)
        refine ⟨∑ i : Fin r, ∑ j : Fin s,
            (biproduct.ι (fun _ : Fin r × Fin s ↦ A) (i, j)).hom
              ((biproduct.π (fun _ : Fin s ↦ A) j).hom (z i)), ?_⟩
        rw [map_sum]; simp_rw [map_sum]
        conv_rhs => rw [hy_decomp, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hzi := biproduct_elem_decomp_li (fun _ : Fin s ↦ A) (z i)
        have hzi' : q.hom (z i) = (biproduct.π (fun _ : Fin r ↦ biproduct U₂) i).hom y := hz i
        have hsum_rhs : (p.hom ((biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i).hom
            ((biproduct.π (fun _ : Fin r ↦ biproduct U₂) i).hom y))) =
            ∑ j : Fin s, (biproduct.desc fun p : Fin r × Fin s ↦ g p).hom
              ((biproduct.ι (fun _ : Fin r × Fin s ↦ A) (i, j)).hom
                ((biproduct.π (fun _ : Fin s ↦ A) j).hom (z i))) := by
          calc (p.hom ((biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i).hom
                ((biproduct.π (fun _ : Fin r ↦ biproduct U₂) i).hom y)))
              = (biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p).hom (q.hom (z i)) := by
                rw [hzi']; rfl
            _ = (biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p).hom (q.hom
                  (∑ j : Fin s, (biproduct.ι (fun _ : Fin s ↦ A) j).hom
                    ((biproduct.π (fun _ : Fin s ↦ A) j).hom (z i)))) := by
                rw [← hzi]
            _ = ∑ j : Fin s, (biproduct.ι (fun _ : Fin s ↦ A) j ≫ q ≫
                  biproduct.ι (fun _ : Fin r ↦ biproduct U₂) i ≫ p).hom
                  ((biproduct.π (fun _ : Fin s ↦ A) j).hom (z i)) := by
                rw [map_sum, map_sum]; rfl
            _ = ∑ j : Fin s, (biproduct.desc fun p : Fin r × Fin s ↦ g p).hom
                  ((biproduct.ι (fun _ : Fin r × Fin s ↦ A) (i, j)).hom
                    ((biproduct.π (fun _ : Fin s ↦ A) j).hom (z i))) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hgi : (biproduct.ι (fun _ : Fin r × Fin s ↦ A) (i, j) ≫
                    biproduct.desc fun p : Fin r × Fin s ↦ g p) = g (i, j) :=
                  biproduct.ι_desc _ _
                change (g (i, j)).hom _ = (biproduct.ι (fun _ : Fin r × Fin s ↦ A) (i, j) ≫
                  biproduct.desc fun p : Fin r × Fin s ↦ g p).hom _
                rw [hgi]
        exact hsum_rhs.symm
      let eProd : Fin (r * s * d) ≃ (Fin r × Fin s) × Fin d :=
        finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
      let fg : Fin (r * s * d) → (A ⟶ A) := fun t ↦ g (eProd t).1 ≫ f (eProd t).2
      refine ⟨r * s * d, fg, fun t ↦ ?_, fun x ↦ ?_⟩
      · exact Submodule.subset_span
          ⟨g (eProd t).1, (radPow_one_eq U₁ hfin₁ hind₁ hneq₁).symm ▸
            hcomp_rad (eProd t).1.1 (eProd t).1.2, f (eProd t).2, hf_mem (eProd t).2, rfl⟩
      · obtain ⟨u, hu⟩ := hf_surj x
        have hu_decomp := biproduct_elem_decomp_li (fun _ : Fin d ↦ A) u
        choose w hw using fun b : Fin d ↦
          hg_surj ((biproduct.π (fun _ : Fin d ↦ A) b).hom u)
        refine ⟨∑ b : Fin d, ∑ ij : Fin r × Fin s,
            (biproduct.ι (fun _ : Fin (r * s * d) ↦ A) (eProd.symm (ij, b))).hom
              ((biproduct.π (fun _ : Fin r × Fin s ↦ A) ij).hom (w b)), ?_⟩
        rw [map_sum]; simp_rw [map_sum]
        conv_rhs => rw [← hu, hu_decomp, map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hwb := biproduct_elem_decomp_li (fun _ : Fin r × Fin s ↦ A) (w b)
        have hwb' := hw b
        conv_rhs =>
          change (biproduct.ι (fun _ : Fin d ↦ A) b ≫ biproduct.desc f).hom _
          rw [biproduct.ι_desc, ← hwb', hwb, map_sum, map_sum]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        have hfg_eq : biproduct.ι (fun _ : Fin (r * s * d) ↦ A) (eProd.symm (ij, b)) ≫
            biproduct.desc fg =
            (biproduct.ι (fun _ : Fin r × Fin s ↦ A) ij ≫
              biproduct.desc (fun p : Fin r × Fin s ↦ g p)) ≫ f b := by
          rw [biproduct.ι_desc]
          have : biproduct.ι (fun _ : Fin r × Fin s ↦ A) ij ≫
              biproduct.desc (fun p : Fin r × Fin s ↦ g p) = g ij := biproduct.ι_desc _ _
          rw [this]
          simp [fg]
        exact ConcreteCategory.congr_hom hfg_eq
          ((biproduct.π (fun _ : Fin r × Fin s ↦ A) ij).hom (w b))
  obtain ⟨d, f, hf_mem, hf_surj⟩ := hsurj_pow Nnil
  rw [hNnil] at hf_mem
  have hf_zero : ∀ t, f t = 0 := fun t ↦ (Submodule.mem_bot k).mp (hf_mem t)
  have hdesc_zero : biproduct.desc f = 0 := biproduct.hom_ext' _ _ fun t ↦ by simp [hf_zero t]
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := hf_surj x
  rw [← hy, hdesc_zero]; simp

private lemma exists_epi_biproduct_posCoeff {n : ℕ} (U : Fin n → ModuleCat.{u} Λ) (c : Fin n → ℕ) :
    let idx := {r : Fin n // 0 < c r}
    let eIdx : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
    let Usub : Fin (Fintype.card idx) → ModuleCat.{u} Λ := fun t ↦ U (eIdx t).val
    let X : ModuleCat.{u} Λ := biproduct (fun r : Fin n ↦ biproduct (fun _ : Fin (c r) ↦ U r))
    (∃ (k1 : ℕ) (f1 : (⨁ fun _ : Fin k1 ↦ biproduct Usub) ⟶ X), Epi f1) ∧
    (∃ (f2 : X ⟶ biproduct Usub), Epi f2) := by
  classical
  intro idx eIdx Usub X
  let maxC : ℕ := Finset.univ.sup c
  let f1 : (⨁ fun _ : Fin maxC ↦ biproduct Usub) ⟶ X :=
    biproduct.desc fun m ↦ biproduct.lift fun r ↦
      biproduct.lift fun s : Fin (c r) ↦
        if h : 0 < c r then
          if hs : s.val = m.val then
            biproduct.π Usub (eIdx.symm ⟨r, h⟩) ≫
              eqToHom (congrArg (fun j : idx ↦ U j.val) (eIdx.apply_symm_apply ⟨r, h⟩))
          else 0
        else 0
  have hf1_epi : Epi f1 := by
    rw [ModuleCat.epi_iff_surjective]; intro x
    let gCoord (r : Fin n) (s : Fin (c r)) : U r :=
      ((biproduct.π (fun r' : Fin n ↦ biproduct (fun _ : Fin (c r') ↦ U r')) r ≫
        biproduct.π (fun _ : Fin (c r) ↦ U r) s).hom x)
    let xPre : (⨁ fun _ : Fin maxC ↦ biproduct Usub : ModuleCat.{u} Λ) :=
      ∑ m : Fin maxC, (biproduct.ι (fun _ : Fin maxC ↦ biproduct Usub) m).hom
        (∑ t : Fin (Fintype.card idx),
          if hm : m.val < c (eIdx t).val then
            (biproduct.ι Usub t).hom (gCoord (eIdx t).val ⟨m.val, hm⟩)
          else 0)
    refine ⟨xPre, ?_⟩
    apply (ModuleCat.mono_iff_injective (biproductIsoPi _).hom).mp inferInstance
    funext r
    apply (ModuleCat.mono_iff_injective (biproductIsoPi _).hom).mp inferInstance
    funext s
    change (f1 ≫ biproduct.π _ r ≫ biproduct.π _ s).hom xPre = gCoord r s
    have hpos : 0 < c r := lt_of_le_of_lt (Nat.zero_le s.val) s.isLt
    have hsm : s.val < maxC := lt_of_lt_of_le s.isLt (Finset.le_sup (Finset.mem_univ r))
    let m₀ : Fin maxC := ⟨s.val, hsm⟩
    let t₀ : Fin (Fintype.card idx) := eIdx.symm ⟨r, hpos⟩
    have hm_t0 : m₀.val < c (eIdx t₀).val := by
      change s.val < c (eIdx (eIdx.symm ⟨r, hpos⟩)).val
      rw [eIdx.apply_symm_apply]; exact s.isLt
    calc (f1 ≫ biproduct.π _ r ≫ biproduct.π _ s).hom xPre
        = ∑ m : Fin maxC, ∑ t : Fin (Fintype.card idx),
            ((biproduct.ι (fun _ : Fin maxC ↦ biproduct Usub) m ≫
              f1 ≫ biproduct.π _ r ≫ biproduct.π _ s).hom
              (if hm : m.val < c (eIdx t).val then
                (biproduct.ι Usub t).hom (gCoord (eIdx t).val ⟨m.val, hm⟩) else 0)) := by
            simp only [xPre, map_sum]; rfl
      _ = ∑ m : Fin maxC, ∑ t : Fin (Fintype.card idx),
            if hm : m.val < c (eIdx t).val then
              if m.val = s.val then
                ((biproduct.ι Usub t ≫ biproduct.π Usub t₀ ≫
                  eqToHom (congrArg (fun j : idx ↦ U j.val)
                    (eIdx.apply_symm_apply ⟨r, hpos⟩))).hom
                  (gCoord (eIdx t).val ⟨m.val, hm⟩))
              else 0
            else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          split_ifs with hm hms
          · have hcomp : biproduct.ι (fun _ : Fin maxC ↦ biproduct Usub) m ≫
                f1 ≫ biproduct.π _ r ≫ biproduct.π _ s =
                biproduct.π Usub t₀ ≫
                  eqToHom (congrArg (fun j : idx ↦ U j.val)
                    (eIdx.apply_symm_apply ⟨r, hpos⟩)) := by
              rw [← Category.assoc, ← Category.assoc, biproduct.ι_desc]
              change ((biproduct.lift fun r' ↦ biproduct.lift fun s' : Fin (c r') ↦ _) ≫
                  biproduct.π (fun r' : Fin n ↦ biproduct (fun _ : Fin (c r') ↦ U r')) r) ≫
                biproduct.π (fun _ : Fin (c r) ↦ U r) s = _
              rw [biproduct.lift_π, biproduct.lift_π, dite_eq_left hpos, dite_eq_left hms.symm]
            exact ConcreteCategory.congr_hom hcomp _
          · have hcomp : biproduct.ι (fun _ : Fin maxC ↦ biproduct Usub) m ≫
                f1 ≫ biproduct.π _ r ≫ biproduct.π _ s = 0 := by
              rw [← Category.assoc, ← Category.assoc, biproduct.ι_desc]
              change ((biproduct.lift fun r' ↦ biproduct.lift fun s' : Fin (c r') ↦ _) ≫
                  biproduct.π (fun r' : Fin n ↦ biproduct (fun _ : Fin (c r') ↦ U r')) r) ≫
                biproduct.π (fun _ : Fin (c r) ↦ U r) s = 0
              rw [biproduct.lift_π, biproduct.lift_π, dite_eq_left hpos,
                dite_eq_right (fun h : s.val = m.val ↦ hms h.symm)]
            exact ConcreteCategory.congr_hom hcomp _
          · simp
      _ = (biproduct.ι Usub t₀ ≫ biproduct.π Usub t₀ ≫
            eqToHom (congrArg (fun j : idx ↦ U j.val) (eIdx.apply_symm_apply ⟨r, hpos⟩))).hom
            (gCoord (eIdx t₀).val ⟨m₀.val, hm_t0⟩) := by
          rw [Finset.sum_eq_single m₀]
          · rw [Finset.sum_eq_single t₀]
            · rw [dite_eq_left hm_t0]; split_ifs with hms'
              · rfl
              · exact (hms' rfl).elim
            · intro t _ ht
              split_ifs with hm' hms'
              · have h0 : biproduct.ι Usub t ≫ biproduct.π Usub t₀ ≫
                    eqToHom (congrArg (fun j : idx ↦ U j.val)
                      (eIdx.apply_symm_apply ⟨r, hpos⟩)) = 0 := by
                  rw [biproduct.ι_π_ne_assoc Usub ht, zero_comp]
                exact ConcreteCategory.congr_hom h0 _
              · rfl
              · rfl
            · intro ht0; exact (ht0 (Finset.mem_univ t₀)).elim
          · intro m _ hm
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            split_ifs with hm' hms
            · exact (hm (Fin.ext hms)).elim
            · rfl
            · rfl
          · intro hm0; exact (hm0 (Finset.mem_univ m₀)).elim
      _ = gCoord r s := by
          rw [biproduct.ι_π_self_assoc]
          have hg_eq : ∀ (j : idx) (hj : j = ⟨r, hpos⟩) (m' : Fin (c j.val))
              (hm' : (⟨m'.val, hj ▸ m'.isLt⟩ : Fin (c r)) = s),
              (eqToHom (congrArg (fun j' : idx ↦ U j'.val) hj)).hom (gCoord j.val m') =
                  gCoord r s := by
            rintro _ rfl m' rfl; rfl
          exact hg_eq (eIdx t₀) (eIdx.apply_symm_apply ⟨r, hpos⟩) ⟨m₀.val, hm_t0⟩ (Fin.ext rfl)
  let f2 : X ⟶ biproduct Usub :=
    biproduct.lift fun t ↦
      biproduct.π (fun r : Fin n ↦ biproduct (fun _ : Fin (c r) ↦ U r)) (eIdx t).val ≫
        biproduct.π (fun _ : Fin (c (eIdx t).val) ↦ U (eIdx t).val) ⟨0, (eIdx t).property⟩
  have hf2_epi : Epi f2 := by
    rw [ModuleCat.epi_iff_surjective]; intro y
    let x : X := ∑ t : Fin (Fintype.card idx),
      (biproduct.ι (fun r : Fin n ↦ biproduct (fun _ : Fin (c r) ↦ U r)) (eIdx t).val).hom
        ((biproduct.ι (fun _ : Fin (c (eIdx t).val) ↦ U (eIdx t).val) ⟨0, (eIdx t).property⟩).hom
          ((biproduct.π Usub t).hom y))
    refine ⟨x, ?_⟩
    apply (ModuleCat.mono_iff_injective (biproductIsoPi _).hom).mp inferInstance
    funext t
    change (f2 ≫ biproduct.π Usub t).hom x = (biproduct.π Usub t).hom y
    rw [biproduct.lift_π]
    simp only [x, map_sum]
    rw [Finset.sum_eq_single t]
    · change ((biproduct.ι _ ⟨0, (eIdx t).property⟩ ≫
        (biproduct.ι (fun r : Fin n ↦ biproduct (fun _ : Fin (c r) ↦ U r)) (eIdx t).val ≫
          biproduct.π _ (eIdx t).val)) ≫ biproduct.π _ ⟨0, (eIdx t).property⟩).hom
          ((biproduct.π Usub t).hom y) = _
      rw [biproduct.ι_π_self, Category.comp_id, biproduct.ι_π_self]; rfl
    · intro t' _ ht'
      have hne : (eIdx t').val ≠ (eIdx t).val := fun heq ↦ ht' (eIdx.injective (Subtype.ext heq))
      change (biproduct.ι _ ⟨0, (eIdx t').property⟩ ≫
        (biproduct.ι (fun r : Fin n ↦ biproduct (fun _ : Fin (c r) ↦ U r)) (eIdx t').val ≫
          biproduct.π _ (eIdx t).val) ≫ biproduct.π _ ⟨0, (eIdx t).property⟩).hom _ = 0
      rw [biproduct.ι_π_ne _ hne, zero_comp, comp_zero]; rfl
    · intro ht; exact (ht (Finset.mem_univ t)).elim
  exact ⟨⟨maxC, f1, hf1_epi⟩, ⟨f2, hf2_epi⟩⟩

end Helpers

section MainLinearIndependence

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- **$\mathbb{Z}$-linear independence of $\delta$-vectors of a $\tau$-rigid pair**
( (a)): if `(M, P)` is a $\tau$-rigid pair with pairwise non-isomorphic
indecomposable summands `U: Fin a → ModuleCat Λ` of `M` and `Q: Fin b → ModuleCat Λ` of `P`,
then the vectors `Sum.elim (fun r ↦ deltaVector Pfam (U r)) (fun s ↦ - deltaVector Pfam (Q s))`
are $\mathbb{Z}$-linearly independent in `Fin n → ℤ`. -/
theorem linearIndependent_deltaVector_of_isTauRigidPair
    {n a b : ℕ} (Pfam Sfam : Fin n → ModuleCat.{u} Λ)
    (πfam : ∀ i, (Pfam i : Type u) →ₗ[Λ] (Sfam i : Type u))
    (hPfin : ∀ i, FiniteDimensional k (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ Pfam i))
    (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i)) (hπcov : ∀ i, TauCeti.IsProjectiveCover (πfam i))
    {M P : ModuleCat.{u} Λ} [FiniteDimensional k M]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigidModulePair k M P)
    (U : Fin a → ModuleCat.{u} Λ) (Q : Fin b → ModuleCat.{u} Λ)
    (hUadd : ∀ r, TauCeti.additiveClosure M (U r))
    (hQadd : ∀ s, TauCeti.additiveClosure P (Q s))
    (hUfin : ∀ r, FiniteDimensional k (U r)) (hQfin : ∀ s, FiniteDimensional k (Q s))
    (hUind : ∀ r, Indecomposable (U r)) (hQind : ∀ s, Indecomposable (Q s))
    (hUneq : ∀ r r', r ≠ r' → ¬ Nonempty (U r ≅ U r'))
    (hQneq : ∀ s s', s ≠ s' → ¬ Nonempty (Q s ≅ Q s')) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : ∀ r, Module.Finite Λ (U r) := fun r ↦
      have := hUfin r; Module.Finite.of_restrictScalars_finite k Λ (U r)
    let : ∀ s, Module.Finite Λ (Q s) := fun s ↦
      have := hQfin s; Module.Finite.of_restrictScalars_finite k Λ (Q s)
    LinearIndependent ℤ
      (Sum.elim (fun r ↦ deltaVector Pfam (U r)) (fun s ↦ - deltaVector Pfam (Q s))) := by
  classical
  dsimp only
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : ∀ r, Module.Finite Λ (U r) := fun r ↦
    have := hUfin r; Module.Finite.of_restrictScalars_finite k Λ (U r)
  let : ∀ s, Module.Finite Λ (Q s) := fun s ↦
    have := hQfin s; Module.Finite.of_restrictScalars_finite k Λ (Q s)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let cPos : Fin a → ℕ := fun r ↦ (g (Sum.inl r)).toNat
  let cNeg : Fin a → ℕ := fun r ↦ (- g (Sum.inl r)).toNat
  let dPos : Fin b → ℕ := fun s ↦ (g (Sum.inr s)).toNat
  let dNeg : Fin b → ℕ := fun s ↦ (- g (Sum.inr s)).toNat
  let Mpos : ModuleCat.{u} Λ :=
    biproduct (fun r : Fin a ↦ biproduct (fun _ : Fin (cPos r) ↦ U r))
  let Mneg : ModuleCat.{u} Λ :=
    biproduct (fun r : Fin a ↦ biproduct (fun _ : Fin (cNeg r) ↦ U r))
  let Ppos : ModuleCat.{u} Λ :=
    biproduct (fun s : Fin b ↦ biproduct (fun _ : Fin (dPos s) ↦ Q s))
  let Pneg : ModuleCat.{u} Λ :=
    biproduct (fun s : Fin b ↦ biproduct (fun _ : Fin (dNeg s) ↦ Q s))
  have hMpos_fin : FiniteDimensional k Mpos := finiteDimensional_biproduct_li (k := k) fun r ↦
    finiteDimensional_biproduct_li (k := k) fun _ ↦ hUfin r
  have hMneg_fin : FiniteDimensional k Mneg := finiteDimensional_biproduct_li (k := k) fun r ↦
    finiteDimensional_biproduct_li (k := k) fun _ ↦ hUfin r
  have hPpos_fin : FiniteDimensional k Ppos := finiteDimensional_biproduct_li (k := k) fun s ↦
    finiteDimensional_biproduct_li (k := k) fun _ ↦ hQfin s
  have hPneg_fin : FiniteDimensional k Pneg := finiteDimensional_biproduct_li (k := k) fun s ↦
    finiteDimensional_biproduct_li (k := k) fun _ ↦ hQfin s
  let : Module.Finite Λ Mpos := Module.Finite.of_restrictScalars_finite k Λ Mpos
  let : Module.Finite Λ Mneg := Module.Finite.of_restrictScalars_finite k Λ Mneg
  let : Module.Finite Λ Ppos := Module.Finite.of_restrictScalars_finite k Λ Ppos
  let : Module.Finite Λ Pneg := Module.Finite.of_restrictScalars_finite k Λ Pneg
  have hMpos_add : TauCeti.additiveClosure M Mpos :=
    prop_biproduct_fin _ fun r ↦ prop_biproduct_fin _ fun _ ↦ hUadd r
  have hMneg_add : TauCeti.additiveClosure M Mneg :=
    prop_biproduct_fin _ fun r ↦ prop_biproduct_fin _ fun _ ↦ hUadd r
  have hPpos_add : TauCeti.additiveClosure P Ppos :=
    prop_biproduct_fin _ fun s ↦ prop_biproduct_fin _ fun _ ↦ hQadd s
  have hPneg_add : TauCeti.additiveClosure P Pneg :=
    prop_biproduct_fin _ fun s ↦ prop_biproduct_fin _ fun _ ↦ hQadd s
  have hPpos_proj : Projective Ppos := have := hMP.1; projective_of_additiveClosure hPpos_add
  have hPneg_proj : Projective Pneg := have := hMP.1; projective_of_additiveClosure hPneg_add
  have hdelta_eq : deltaVector Pfam Mpos + deltaVector Pfam Pneg =
      deltaVector Pfam Mneg + deltaVector Pfam Ppos := by
    have hMP0 := deltaVector_biproduct_linearCombination Pfam U (fun r ↦ inferInstance) cPos
    have hMN0 := deltaVector_biproduct_linearCombination Pfam U (fun r ↦ inferInstance) cNeg
    have hPP0 := deltaVector_biproduct_linearCombination Pfam Q (fun s ↦ inferInstance) dPos
    have hPN0 := deltaVector_biproduct_linearCombination Pfam Q (fun s ↦ inferInstance) dNeg
    rw [hMP0, hMN0, hPP0, hPN0]
    rw [Fintype.sum_sum_type] at hg
    have hg' : ∑ r : Fin a, g (Sum.inl r) • deltaVector Pfam (U r) +
        ∑ s : Fin b, g (Sum.inr s) • (- deltaVector Pfam (Q s)) = 0 := hg
    have hsplit_a : ∀ r : Fin a, g (Sum.inl r) = (cPos r : ℤ) - (cNeg r : ℤ) := fun r ↦ by
      dsimp only [cPos, cNeg]; omega
    have hsplit_b : ∀ s : Fin b, g (Sum.inr s) = (dPos s : ℤ) - (dNeg s : ℤ) := fun s ↦ by
      dsimp only [dPos, dNeg]; omega
    simp_rw [hsplit_a, hsplit_b, sub_smul, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      at hg'
    exact sub_eq_zero.mp (by rw [← hg']; abel_nf)
  have hdim_eq : ∀ X : ModuleCat.{u} Λ, FiniteDimensional k X →
      (Module.finrank k (Mpos ⟶ X) : ℤ) - (Module.finrank k (X ⟶ arTranslate k k Mpos) : ℤ) +
        (Module.finrank k (Pneg ⟶ X) : ℤ) =
      (Module.finrank k (Mneg ⟶ X) : ℤ) - (Module.finrank k (X ⟶ arTranslate k k Mneg) : ℤ) +
        (Module.finrank k (Ppos ⟶ X) : ℤ) := fun X _ ↦ by
    let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    have hE : ∀ 𝔪 : Ideal k, 𝔪.IsMaximal → Nontrivial (k ⧸ 𝔪 →ₗ[k] k) := fun 𝔪 h𝔪 ↦ by
      have hbot : 𝔪 = ⊥ := (Ideal.eq_bot_or_top 𝔪).resolve_right h𝔪.ne_top
      rw [hbot]
      exact ⟨⟨(Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap, 0, fun h ↦ by
        simpa using LinearMap.congr_fun h (Submodule.Quotient.mk 1)⟩⟩
    have hL1 := hom_sub_hom_arTranslate_eq_sum_deltaVector k Pfam Sfam πfam hPfin hPneq
      hPexh hSsimp hπcov Mpos X
    have hL2 := hom_sub_hom_arTranslate_eq_sum_deltaVector k Pfam Sfam πfam hPfin hPneq
      hPexh hSsimp hπcov Pneg X
    have hL2_0 : IsZero (arTranslate k k Pneg) :=
      (isZero_arTranslate_iff (A := Λ) (E := k) hE Pneg).mpr hPneg_proj
    have hSub2 : Subsingleton (X ⟶ arTranslate k k Pneg) := ⟨fun a b ↦ hL2_0.eq_of_tgt a b⟩
    have hfinL2 : Module.finrank k (X ⟶ arTranslate k k Pneg) = 0 :=
      Module.finrank_zero_of_subsingleton
    change _ = (Module.finrank k (Pneg ⟶ X) : ℤ) - ↑(Module.finrank k (X ⟶ arTranslate k k Pneg))
      at hL2
    rw [hfinL2, Nat.cast_zero, sub_zero] at hL2
    have hR1 := hom_sub_hom_arTranslate_eq_sum_deltaVector k Pfam Sfam πfam hPfin hPneq
      hPexh hSsimp hπcov Mneg X
    have hR2 := hom_sub_hom_arTranslate_eq_sum_deltaVector k Pfam Sfam πfam hPfin hPneq
      hPexh hSsimp hπcov Ppos X
    have hR2_0 : IsZero (arTranslate k k Ppos) :=
      (isZero_arTranslate_iff (A := Λ) (E := k) hE Ppos).mpr hPpos_proj
    have hSubR2 : Subsingleton (X ⟶ arTranslate k k Ppos) := ⟨fun a b ↦ hR2_0.eq_of_tgt a b⟩
    have hfinR2 : Module.finrank k (X ⟶ arTranslate k k Ppos) = 0 :=
      Module.finrank_zero_of_subsingleton
    change _ = (Module.finrank k (Ppos ⟶ X) : ℤ) - ↑(Module.finrank k (X ⟶ arTranslate k k Ppos))
      at hR2
    rw [hfinR2, Nat.cast_zero, sub_zero] at hR2
    rw [← hL1, ← hL2, ← hR1, ← hR2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun hdelta_eq i
    simp only [Pi.add_apply] at hi
    calc deltaVector Pfam Mpos i * (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ) +
          deltaVector Pfam Pneg i * (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ)
        = (deltaVector Pfam Mpos i + deltaVector Pfam Pneg i) *
            (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ) := by ring
      _ = (deltaVector Pfam Mneg i + deltaVector Pfam Ppos i) *
            (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ) := by rw [hi]
      _ = _ := by ring
  have hsub_tau_fac : ∀ (A Y : ModuleCat.{u} Λ) [FiniteDimensional k A] [FiniteDimensional k Y],
      let : Module.Finite Λ A := Module.Finite.of_restrictScalars_finite k Λ A
      TauCeti.additiveClosure M A → facClass k M Y → Subsingleton (Y ⟶ arTranslate k k A) := by
    intro A Y _ _ _ hAadd hY
    have hsplitM := (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mp hMP.2.1
    refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) A Y).mpr fun Z hZ ↦ ?_
    obtain ⟨rZ, pZ, hpZ⟩ := hZ.1
    obtain ⟨rY, pY, hpY⟩ := hY.1
    have hZM : (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) Z := by
      let prodMap : (⨁ fun _ : Fin rZ ↦ (⨁ fun _ : Fin rY ↦ M)) ⟶ (⨁ fun _ : Fin rZ ↦ Y) :=
        biproduct.map fun _ ↦ pY
      have hEpi_prod : Epi prodMap := epi_biproduct_map_li pY
      let eMul := biproduct.lift fun j : Fin rZ ↦ biproduct.lift fun l : Fin rY ↦
        biproduct.π (fun _ : Fin (rZ * rY) ↦ M) (finProdFinEquiv (j, l))
      have : Epi eMul := epi_biproductFinMulHom_li rZ rY M
      have : Epi (prodMap ≫ pZ) := epi_comp prodMap pZ
      exact ⟨⟨rZ * rY, eMul ≫ prodMap ≫ pZ, epi_comp eMul (prodMap ≫ pZ)⟩, hZ.2⟩
    obtain ⟨dA, ⟨rA⟩⟩ := TauCeti.additiveClosure_iff.mp hAadd
    exact isExtOneSplit_of_retract rA.i rA.r rA.retract
      (isExtOneSplit_biproduct (fun _ : Fin dA ↦ M) Z fun _ ↦ hsplitM Z hZM)
  have hfac_surj_of_eq : ∀ (A B PA PB : ModuleCat.{u} Λ)
      [FiniteDimensional k A] [FiniteDimensional k B]
      [FiniteDimensional k PA] [FiniteDimensional k PB],
      let : Module.Finite Λ A := Module.Finite.of_restrictScalars_finite k Λ A
      let : Module.Finite Λ B := Module.Finite.of_restrictScalars_finite k Λ B
      TauCeti.additiveClosure M A → TauCeti.additiveClosure M B →
      TauCeti.additiveClosure P PA → TauCeti.additiveClosure P PB →
      (∀ X : ModuleCat.{u} Λ, FiniteDimensional k X →
        (Module.finrank k (A ⟶ X) : ℤ) - (Module.finrank k (X ⟶ arTranslate k k A) : ℤ) +
          (Module.finrank k (PA ⟶ X) : ℤ) =
        (Module.finrank k (B ⟶ X) : ℤ) - (Module.finrank k (X ⟶ arTranslate k k B) : ℤ) +
          (Module.finrank k (PB ⟶ X) : ℤ)) →
      ∃ (r : ℕ) (p : (⨁ fun _ : Fin r ↦ B) ⟶ A), Epi p := by
    intro A B PA PB _ _ _ _ _ _ hAadd hBadd hPAadd hPBadd hdimAB
    let : Module.Finite Λ A := Module.Finite.of_restrictScalars_finite k Λ A
    let : Module.Finite Λ B := Module.Finite.of_restrictScalars_finite k Λ B
    let T : Submodule Λ A := ⨆ f : B ⟶ A, LinearMap.range f.hom
    let X : ModuleCat.{u} Λ := ModuleCat.of Λ (A ⧸ T)
    let q : A ⟶ X := ModuleCat.ofHom T.mkQ
    have hq_epi : Epi q := (ModuleCat.epi_iff_surjective q).mpr T.mkQ_surjective
    have hXfin : FiniteDimensional k X := Module.Finite.of_surjective
      ({ toFun := fun a ↦ T.mkQ a, map_add' := fun _ _ ↦ map_add _ _ _,
         map_smul' := fun c a ↦ map_smul T.mkQ (algebraMap k Λ c) a } : A →ₗ[k] X)
      T.mkQ_surjective
    have hTfin : FiniteDimensional k T := FiniteDimensional.of_injective
      ({ toFun := fun t ↦ t.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        T →ₗ[k] A)
      T.injective_subtype
    have hT_fac_B : ∃ (rT : ℕ) (πT : biproduct (fun _ : Fin rT ↦ B) ⟶ ModuleCat.of Λ T),
        Epi πT := by
      let bT := Module.finBasis k T
      have hfin_supp : ∃ (S : Finset (B ⟶ A)), ∀ t,
          (bT t : A) ∈ ⨆ f ∈ S, LinearMap.range f.hom := by
        have hx : ∀ t, ∃ S : Finset (B ⟶ A), (bT t : A) ∈ ⨆ f ∈ S, LinearMap.range f.hom := by
          intro t
          have ht : (bT t : A) ∈ T := (bT t).property
          have hsup : T = Submodule.span Λ (⋃ f : B ⟶ A, Set.range f.hom) := by
            refine le_antisymm (iSup_le fun f ↦ ?_) (Submodule.span_le.mpr ?_)
            · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨f, x, rfl⟩)
            · rintro _ hx; obtain ⟨f, y, rfl⟩ := Set.mem_iUnion.mp hx
              exact Submodule.mem_iSup_of_mem f ⟨y, rfl⟩
          have hmem_span : (bT t : A) ∈ Submodule.span Λ (⋃ f : B ⟶ A, Set.range f.hom) :=
            hsup ▸ ht
          obtain ⟨s, hsGen, hsMem⟩ := Submodule.mem_span_finite_of_mem_span hmem_span
          have hs_ex : ∀ y : s, ∃ f : B ⟶ A, (y.val : A) ∈ LinearMap.range f.hom := fun y ↦ by
            obtain ⟨f, x, hx⟩ := Set.mem_iUnion.mp (hsGen y.property); exact ⟨f, x, hx⟩
          choose fs hfs using hs_ex
          refine ⟨Finset.univ.image fs, ?_⟩
          refine Submodule.span_le.mpr ?_ hsMem
          intro y hy
          have hy_s : y ∈ s := Finset.mem_coe.mp hy
          let ySub : s := ⟨y, hy_s⟩
          let f0 : B ⟶ A := fs ySub
          have hmem : f0 ∈ Finset.univ.image fs :=
            Finset.mem_image_of_mem fs (Finset.mem_univ ySub)
          have hr : y ∈ LinearMap.range f0.hom := hfs ySub
          exact le_iSup₂ (f := fun (f : B ⟶ A) (_ : f ∈ Finset.univ.image fs) ↦
              LinearMap.range f.hom) f0 hmem hr
        choose Ss hSs using hx
        refine ⟨Finset.univ.biUnion Ss, fun t ↦ ?_⟩
        exact (iSup₂_le fun (f : B ⟶ A) (hf : f ∈ Ss t) ↦
          le_iSup₂ (f := fun (f : B ⟶ A) (_ : f ∈ Finset.univ.biUnion Ss) ↦
            LinearMap.range f.hom) f
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hf⟩))
          (hSs t)
      obtain ⟨S, hS⟩ := hfin_supp
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
      let πT : biproduct (fun _ : Fin S.card ↦ B) ⟶ ModuleCat.of Λ T :=
        biproduct.desc fun i ↦ ModuleCat.ofHom
          ((eS i).val.hom.codRestrict T fun b ↦ le_iSup (fun f : B ⟶ A ↦ LinearMap.range f.hom)
            (eS i).val ⟨b, rfl⟩)
      refine ⟨S.card, πT, (ModuleCat.epi_iff_surjective πT).mpr fun y ↦ ?_⟩
      have hy_mem : (y : A) ∈ ⨆ f ∈ S, LinearMap.range f.hom := by
        have hy_eq : (y : A) = ∑ t, bT.repr y t • (bT t : A) := by
          have h := (bT.sum_repr y).symm
          calc (y : A) = (∑ t, bT.repr y t • bT t : T).val := congrArg Subtype.val h
            _ = ∑ t, bT.repr y t • (bT t : A) := by
              rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun t _ ↦ rfl
        rw [hy_eq]
        refine Submodule.sum_mem _ fun t _ ↦ ?_
        rw [← algebraMap_smul Λ (bT.repr y t) (bT t : A)]
        exact Submodule.smul_mem _ _ (hS t)
      have hsup_eq : (⨆ f ∈ S, LinearMap.range f.hom) =
          LinearMap.range (T.subtype.comp πT.hom) := by
        refine le_antisymm (iSup₂_le fun f hf ↦ ?_) ?_
        · rintro _ ⟨b, rfl⟩
          let i := eS.symm ⟨f, hf⟩
          refine ⟨(biproduct.ι (fun _ : Fin S.card ↦ B) i).hom b, ?_⟩
          change T.subtype ((biproduct.ι (fun _ : Fin S.card ↦ B) i ≫ πT).hom b) = f.hom b
          rw [biproduct.ι_desc]; simp [i]
        · rintro _ ⟨z, rfl⟩
          rw [biproduct_elem_decomp_li (fun _ : Fin S.card ↦ B) z, map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          change T.subtype ((biproduct.ι _ i ≫ πT).hom _) ∈ _
          rw [biproduct.ι_desc]
          exact le_iSup₂ (f := fun (f : B ⟶ A) (_ : f ∈ S) ↦ LinearMap.range f.hom)
            (eS i).val (eS i).property ⟨_, rfl⟩
      obtain ⟨z, hz⟩ := hsup_eq ▸ hy_mem
      exact ⟨z, Subtype.ext hz⟩
    obtain ⟨rT, πT, hπT_epi⟩ := hT_fac_B
    have hX_fac : facClass k M X :=
      (facClass k M).prop_of_epi q
        (facClass_le_of_additiveClosure k hAadd A (facClass_self k A))
    have hX_tauA : Subsingleton (X ⟶ arTranslate k k A) := hsub_tau_fac A X hAadd hX_fac
    have hX_tauB : Subsingleton (X ⟶ arTranslate k k B) := hsub_tau_fac B X hBadd hX_fac
    have hPA_X : Subsingleton (PA ⟶ X) := ⟨fun f g ↦ by
      have : Projective PA := have := hMP.1; projective_of_additiveClosure hPAadd
      have hSubPM : Subsingleton (PA ⟶ A) :=
        subsingleton_hom_of_additiveClosure hMP.2.2 hPAadd hAadd
      rw [← Projective.factorThru_comp f q, ← Projective.factorThru_comp g q,
        hSubPM.elim (Projective.factorThru f q) (Projective.factorThru g q)]⟩
    have hPB_X : Subsingleton (PB ⟶ X) := ⟨fun f g ↦ by
      have : Projective PB := have := hMP.1; projective_of_additiveClosure hPBadd
      have hSubPM : Subsingleton (PB ⟶ A) :=
        subsingleton_hom_of_additiveClosure hMP.2.2 hPBadd hAadd
      rw [← Projective.factorThru_comp f q, ← Projective.factorThru_comp g q,
        hSubPM.elim (Projective.factorThru f q) (Projective.factorThru g q)]⟩
    have hBX : Subsingleton (B ⟶ X) := ⟨fun f g ↦ by
      suffices hz : ∀ φ : B ⟶ X, φ = 0 by rw [hz f, hz g]
      intro φ
      have hB_tau : IsTauRigid k B := isTauRigid_of_additiveClosure hMP.2.1 hBadd
      have hsplitB : IsExtOneSplit B (ModuleCat.of Λ T) :=
        (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) B B).mp hB_tau
          (ModuleCat.of Λ T) ⟨⟨rT, πT, hπT_epi⟩, (finDimProp_iff k Λ _).mpr hTfin⟩
      let Esub : Submodule Λ (A × B) :=
        { carrier := {ab | q.hom ab.1 = φ.hom ab.2},
          zero_mem' := by simp,
          add_mem' := fun ha hb ↦ by
            change q.hom (_ + _) = φ.hom (_ + _); rw [map_add, map_add, ha, hb],
          smul_mem' := fun r a ha ↦ by
            change q.hom (_ • _) = φ.hom (_ • _); rw [map_smul, map_smul, ha] }
      let E : ModuleCat.{u} Λ := ModuleCat.of Λ Esub
      let fst : E ⟶ A := ModuleCat.ofHom ((LinearMap.fst Λ A B).comp Esub.subtype)
      let snd : E ⟶ B := ModuleCat.ofHom ((LinearMap.snd Λ A B).comp Esub.subtype)
      have hsq : fst ≫ q = snd ≫ φ := by ext ⟨⟨a, b⟩, hab⟩; exact hab
      let iT : ModuleCat.of Λ T ⟶ E := ModuleCat.ofHom
        { toFun := fun t ↦ ⟨(t.val, 0), by
            change T.mkQ t.val = φ.hom 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr t.property, map_zero]⟩,
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp),
          map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
      have hiT_fst : iT ≫ fst = ModuleCat.ofHom T.subtype := by ext t; rfl
      have hiT_snd : iT ≫ snd = 0 := by ext t; rfl
      have : Mono (ModuleCat.ofHom (X := ModuleCat.of Λ T) (Y := A) T.subtype) :=
        (ModuleCat.mono_iff_injective _).mpr T.injective_subtype
      have : Mono iT := by
        have : Mono (iT ≫ fst) := by rw [hiT_fst]; infer_instance
        exact mono_of_mono iT fst
      have : Epi snd := (ModuleCat.epi_iff_surjective snd).mpr fun b ↦ by
        obtain ⟨a, ha⟩ := T.mkQ_surjective (φ.hom b)
        exact ⟨⟨(a, b), ha⟩, rfl⟩
      let SP : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk iT snd hiT_snd
      have hSP_ex : SP.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]; rintro ⟨⟨a, b⟩, hab⟩ hb0
        change b = 0 at hb0; subst hb0
        have haT : a ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (hab.trans (map_zero _))
        exact ⟨⟨a, haT⟩, Subtype.ext (by ext <;> rfl)⟩
      obtain ⟨s, hs⟩ := hsplitB SP (ShortComplex.ShortExact.mk hSP_ex) rfl rfl
      have hlift : (s ≫ fst) ≫ q = φ := by
        rw [Category.assoc, hsq, ← Category.assoc, hs, Category.id_comp]
      rw [← hlift]
      ext b
      change T.mkQ ((s ≫ fst).hom b) = 0
      exact (Submodule.Quotient.mk_eq_zero T).mpr (le_iSup (fun f : B ⟶ A ↦ LinearMap.range f.hom)
        (s ≫ fst) ⟨b, rfl⟩)⟩
    have hAB_dim := hdimAB X hXfin
    have hfin1 : Module.finrank k (X ⟶ arTranslate k k A) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfin2 : Module.finrank k (X ⟶ arTranslate k k B) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfin3 : Module.finrank k (PA ⟶ X) = 0 := Module.finrank_zero_of_subsingleton
    have hfin4 : Module.finrank k (PB ⟶ X) = 0 := Module.finrank_zero_of_subsingleton
    have hfin5 : Module.finrank k (B ⟶ X) = 0 := Module.finrank_zero_of_subsingleton
    rw [hfin1, hfin2, hfin3, hfin4, hfin5] at hAB_dim
    have hAX_zero : Module.finrank k (A ⟶ X) = 0 := by omega
    have hAX_lin_fin : FiniteDimensional k (A →ₗ[Λ] X) :=
      Module.Finite.of_injective
        ({ toFun := fun f ↦ f.restrictScalars k,
           map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
          (A →ₗ[Λ] X) →ₗ[k] (A →ₗ[k] X))
        fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
    have hAX_fin : FiniteDimensional k (A ⟶ X) :=
      Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k)).symm
    have hAX_sub : Subsingleton (A ⟶ X) :=
      (Module.finrank_zero_iff (R := k) (M := A ⟶ X)).mp hAX_zero
    have hq_zero : q = 0 := hAX_sub.elim q 0
    have hX_zero : IsZero X := (IsZero.iff_id_eq_zero X).mpr
      ((cancel_epi q).mp (by rw [hq_zero, zero_comp, comp_zero]))
    have hX_sub : Subsingleton X := ModuleCat.isZero_iff_subsingleton.mp hX_zero
    have hT_top : T = ⊤ := eq_top_iff.mpr fun a _ ↦ (Submodule.Quotient.mk_eq_zero T).mp
      (hX_sub.elim (T.mkQ a) 0)
    let eT : ModuleCat.of Λ T ≅ A :=
      ((LinearEquiv.ofEq T ⊤ hT_top).trans Submodule.topEquiv).toModuleIso
    exact ⟨rT, πT ≫ eT.hom, epi_comp πT eT.hom⟩
  obtain ⟨r12, p12, hp12⟩ :=
    hfac_surj_of_eq Mpos Mneg Pneg Ppos hMpos_add hMneg_add hPneg_add hPpos_add hdim_eq
  obtain ⟨r21, p21, hp21⟩ :=
    hfac_surj_of_eq Mneg Mpos Ppos Pneg hMneg_add hMpos_add hPpos_add hPneg_add
      (fun X hX ↦ (hdim_eq X hX).symm)
  let posIdx := {r : Fin a // 0 < cPos r}
  let negIdx := {r : Fin a // 0 < cNeg r}
  let ePosIdx : Fin (Fintype.card posIdx) ≃ posIdx := (Fintype.equivFin posIdx).symm
  let Upos : Fin (Fintype.card posIdx) → ModuleCat.{u} Λ := fun t ↦ U (ePosIdx t).val
  let eNegIdx : Fin (Fintype.card negIdx) ≃ negIdx := (Fintype.equivFin negIdx).symm
  let Uneg : Fin (Fintype.card negIdx) → ModuleCat.{u} Λ := fun t ↦ U (eNegIdx t).val
  have hUpos_fin : ∀ t, FiniteDimensional k (Upos t) := fun t ↦ hUfin _
  have hUneg_fin : ∀ t, FiniteDimensional k (Uneg t) := fun t ↦ hUfin _
  have hUpos_ind : ∀ t, Indecomposable (Upos t) := fun t ↦ hUind _
  have hUneg_ind : ∀ t, Indecomposable (Uneg t) := fun t ↦ hUind _
  have hUpos_neq : ∀ t t', t ≠ t' → ¬ Nonempty (Upos t ≅ Upos t') := fun t t' htt' ↦
    hUneq _ _ fun heq ↦ htt' (ePosIdx.injective (Subtype.ext heq))
  have hUneg_neq : ∀ t t', t ≠ t' → ¬ Nonempty (Uneg t ≅ Uneg t') := fun t t' htt' ↦
    hUneq _ _ fun heq ↦ htt' (eNegIdx.injective (Subtype.ext heq))
  have hUpos_disj : ∀ t t', ¬ Nonempty (Upos t ≅ Uneg t') := fun t t' ⟨e⟩ ↦ by
    have hne : (ePosIdx t).val ≠ (eNegIdx t').val := fun heq ↦ by
      have h1 : 0 < cPos (ePosIdx t).val := (ePosIdx t).property
      have h2 : 0 < cNeg (ePosIdx t).val := heq ▸ (eNegIdx t').property
      dsimp only [cPos, cNeg] at h1 h2; omega
    exact hUneq _ _ hne ⟨e⟩
  obtain ⟨⟨kPos1, fPos1, hfPos1⟩, ⟨fPos2, hfPos2⟩⟩ := exists_epi_biproduct_posCoeff U cPos
  obtain ⟨⟨kNeg1, fNeg1, hfNeg1⟩, ⟨fNeg2, hfNeg2⟩⟩ := exists_epi_biproduct_posCoeff U cNeg
  have hPos_from_Neg : ∃ (r : ℕ) (p : (⨁ fun _ : Fin r ↦ biproduct Uneg) ⟶ biproduct Upos),
      Epi p := by
    let eMul := biproduct.lift fun j : Fin r12 ↦ biproduct.lift fun l : Fin kNeg1 ↦
      biproduct.π (fun _ : Fin (r12 * kNeg1) ↦ biproduct Uneg) (finProdFinEquiv (j, l))
    have : Epi eMul := epi_biproductFinMulHom_li r12 kNeg1 (biproduct Uneg)
    have : Epi (biproduct.map fun _ : Fin r12 ↦ fNeg1) := epi_biproduct_map_li fNeg1
    have : Epi (biproduct.map (fun _ : Fin r12 ↦ fNeg1) ≫ p12 ≫ fPos2) :=
      epi_comp (biproduct.map fun _ : Fin r12 ↦ fNeg1) (p12 ≫ fPos2)
    exact ⟨r12 * kNeg1, eMul ≫ biproduct.map (fun _ : Fin r12 ↦ fNeg1) ≫ p12 ≫ fPos2,
      epi_comp eMul _⟩
  have hNeg_from_Pos : ∃ (s : ℕ) (q : (⨁ fun _ : Fin s ↦ biproduct Upos) ⟶ biproduct Uneg),
      Epi q := by
    let eMul := biproduct.lift fun j : Fin r21 ↦ biproduct.lift fun l : Fin kPos1 ↦
      biproduct.π (fun _ : Fin (r21 * kPos1) ↦ biproduct Upos) (finProdFinEquiv (j, l))
    have : Epi eMul := epi_biproductFinMulHom_li r21 kPos1 (biproduct Upos)
    have : Epi (biproduct.map fun _ : Fin r21 ↦ fPos1) := epi_biproduct_map_li fPos1
    have : Epi (biproduct.map (fun _ : Fin r21 ↦ fPos1) ≫ p21 ≫ fNeg2) :=
      epi_comp (biproduct.map fun _ : Fin r21 ↦ fPos1) (p21 ≫ fNeg2)
    exact ⟨r21 * kPos1, eMul ≫ biproduct.map (fun _ : Fin r21 ↦ fPos1) ≫ p21 ≫ fNeg2,
      epi_comp eMul _⟩
  have hUpos_zero : IsZero (biproduct Upos) :=
    isZero_of_hom_biproduct_surj Upos Uneg hUpos_fin hUpos_ind hUneg_ind hUpos_neq hUpos_disj
      hPos_from_Neg hNeg_from_Pos
  have hUneg_zero : IsZero (biproduct Uneg) :=
    isZero_of_hom_biproduct_surj Uneg Upos hUneg_fin hUneg_ind hUpos_ind hUneg_neq
      (fun t t' ⟨e⟩ ↦ hUpos_disj t' t ⟨e.symm⟩) hNeg_from_Pos hPos_from_Neg
  have hcPos0 : ∀ r : Fin a, cPos r = 0 := fun r ↦ by
    by_contra hr
    have hpos : 0 < cPos r := Nat.pos_of_ne_zero hr
    let t := ePosIdx.symm ⟨r, hpos⟩
    have hU0 : IsZero (Upos t) := IsZero.of_mono (biproduct.ι Upos t) hUpos_zero
    exact (hUind (ePosIdx t).val).1 hU0
  have hcNeg0 : ∀ r : Fin a, cNeg r = 0 := fun r ↦ by
    by_contra hr
    have hpos : 0 < cNeg r := Nat.pos_of_ne_zero hr
    let t := eNegIdx.symm ⟨r, hpos⟩
    have hU0 : IsZero (Uneg t) := IsZero.of_mono (biproduct.ι Uneg t) hUneg_zero
    exact (hUind (eNegIdx t).val).1 hU0
  have hMpos0 : IsZero Mpos := by
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext'; intro r
    apply biproduct.hom_ext'; intro s
    exact Fin.elim0 (hcPos0 r ▸ s)
  have hMneg0 : IsZero Mneg := by
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext'; intro r
    apply biproduct.hom_ext'; intro s
    exact Fin.elim0 (hcNeg0 r ▸ s)
  have hdelta_P : deltaVector Pfam Ppos = deltaVector Pfam Pneg := by
    have hMP0 : deltaVector Pfam Mpos = 0 := by
      let : Subsingleton (0 : ModuleCat.{u} Λ) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      let : Module.Finite Λ (0 : ModuleCat.{u} Λ) := inferInstance
      rw [deltaVector_of_iso Pfam (hMpos0.iso (isZero_zero _)), deltaVector_zero]
    have hMN0 : deltaVector Pfam Mneg = 0 := by
      let : Subsingleton (0 : ModuleCat.{u} Λ) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      let : Module.Finite Λ (0 : ModuleCat.{u} Λ) := inferInstance
      rw [deltaVector_of_iso Pfam (hMneg0.iso (isZero_zero _)), deltaVector_zero]
    rw [hMP0, hMN0, zero_add, zero_add] at hdelta_eq
    exact hdelta_eq.symm
  have hMultP : ∀ s : Fin b, dPos s = dNeg s := fun s ↦ by
    let : IsNoetherian Λ Ppos := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ Ppos := isArtinian_of_tower k inferInstance
    let : IsNoetherian Λ Pneg := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ Pneg := isArtinian_of_tower k inferInstance
    let : Module.Projective Λ Ppos := ModuleCat.projective_of_module_projective Ppos
    let : Module.Projective Λ Pneg := ModuleCat.projective_of_module_projective Pneg
    have hQs_proj : Projective (Q s) := have := hMP.1; projective_of_additiveClosure (hQadd s)
    obtain ⟨i, ⟨eQi⟩⟩ := hPexh (Q s) (hQfin s) hQs_proj (hQind s)
    have hPpos_eq := deltaVector_projective Pfam Ppos
    have hPneg_eq := deltaVector_projective Pfam Pneg
    have hi_eq := congrFun hdelta_P i
    rw [hPpos_eq, hPneg_eq] at hi_eq
    have hi_nat : TauCeti.indecomposableMultiplicity Λ Ppos (Pfam i) =
        TauCeti.indecomposableMultiplicity Λ Pneg (Pfam i) := Int.ofNat.inj hi_eq
    have h1 :=
      indecomposableMultiplicity_biproduct_double Q (Pfam i) hQfin hQind hQneq s eQi dPos
    have h2 :=
      indecomposableMultiplicity_biproduct_double Q (Pfam i) hQfin hQind hQneq s eQi dNeg
    change TauCeti.indecomposableMultiplicity Λ Ppos (Pfam i) = dPos s at h1
    change TauCeti.indecomposableMultiplicity Λ Pneg (Pfam i) = dNeg s at h2
    rw [h1, h2] at hi_nat
    exact hi_nat
  intro i
  rcases i with r | s
  · have h1 := hcPos0 r; have h2 := hcNeg0 r
    dsimp only [cPos, cNeg] at h1 h2; omega
  · have h3 := hMultP s
    dsimp only [dPos, dNeg] at h3; omega

/-- **Summand bound for $\tau$-rigid pairs** ( (a)):
for every $\tau$-rigid pair `(M, P)` of finite-dimensional `Λ`-modules,
`|M| + |P| ≤ |Λ|`. -/
theorem numIndecSummands_add_le_regular_of_isTauRigidPair
    {M P : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigidModulePair k M P) :
    numIndecSummands M + numIndecSummands P ≤ numIndecSummands (ModuleCat.of Λ Λ) := by
  classical
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  obtain ⟨M₀, hM₀fin, hM₀basic, hM₀add, _, hM₀num⟩ := exists_basic_version (k := k) M
  obtain ⟨P₀, hP₀fin, hP₀basic, hP₀add, _, hP₀num⟩ := exists_basic_version (k := k) P
  let : IsArtinian Λ M₀ := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P₀ := isArtinian_of_tower k inferInstance
  have hM₀P₀ : let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
      IsTauRigidModulePair k M₀ P₀ :=
    isTauRigidPair_of_additiveClosure hMP (hM₀add ▸ TauCeti.additiveClosure_self M₀)
      (hP₀add ▸ TauCeti.additiveClosure_self P₀)
  obtain ⟨a, U, hUind, hUneq, ⟨eM₀⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) M₀).mp
    (hM₀basic inferInstance)
  obtain ⟨b, Q, hQind, hQneq, ⟨eP₀⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) P₀).mp
    (hP₀basic inferInstance)
  have hUfin : ∀ r, FiniteDimensional k (U r) := fun r ↦ finiteDimensional_of_retract_li (k := k)
    { i := biproduct.ι U r ≫ eM₀.inv, r := eM₀.hom ≫ biproduct.π U r, retract := by simp }
  have hQfin : ∀ s, FiniteDimensional k (Q s) := fun s ↦ finiteDimensional_of_retract_li (k := k)
    { i := biproduct.ι Q s ≫ eP₀.inv, r := eP₀.hom ≫ biproduct.π Q s, retract := by simp }
  have hUadd : ∀ r, TauCeti.additiveClosure M₀ (U r) := fun r ↦
    (TauCeti.additiveClosure M₀).prop_of_retract
      { i := biproduct.ι U r ≫ eM₀.inv, r := eM₀.hom ≫ biproduct.π U r, retract := by simp }
      (TauCeti.additiveClosure_self M₀)
  have hQadd : ∀ s, TauCeti.additiveClosure P₀ (Q s) := fun s ↦
    (TauCeti.additiveClosure P₀).prop_of_retract
      { i := biproduct.ι Q s ≫ eP₀.inv, r := eP₀.hom ≫ biproduct.π Q s, retract := by simp }
      (TauCeti.additiveClosure_self P₀)
  obtain ⟨n, Pfam, Sfam, πfam, hPfin, _, _, hPneq, hPexh, _, hSsimp, _, _, hπcov, hn⟩ :=
    exists_exhaustive_indecProj_simple_family (k := k) (Λ := Λ)
  have hlin := linearIndependent_deltaVector_of_isTauRigidPair (k := k) Pfam Sfam πfam
    hPfin hPneq hPexh hSsimp hπcov hM₀P₀ U Q hUadd hQadd hUfin hQfin hUind hQind hUneq hQneq
  have hle : Fintype.card (Fin a ⊕ Fin b) ≤ Module.finrank ℤ (Fin n → ℤ) :=
    hlin.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Module.finrank_pi, hn] at hle
  rw [← hM₀num, ← hP₀num, numIndecSummands_of_iso eM₀, numIndecSummands_of_iso eP₀,
    numIndecSummands_biproduct_eq (k := k) U hUfin hUind hUneq,
    numIndecSummands_biproduct_eq (k := k) Q hQfin hQind hQneq]
  simpa using hle

/-- **Uniqueness of the projective component of a basic $\tau$-tilting pair**
( (b)): if `(M, P)` and `(M', P')` are basic $\tau$-tilting pairs with
`Nonempty (M ≅ M')`, then `Nonempty (P ≅ P')`. -/
theorem nonempty_iso_proj_of_isBasicTauTiltingPair
    {M P M' P' : ModuleCat.{u} Λ}
    [FiniteDimensional k M] [FiniteDimensional k P]
    [FiniteDimensional k M'] [FiniteDimensional k P']
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P)
    (hMP' : let : Module.Finite Λ M' := Module.Finite.of_restrictScalars_finite k Λ M'
      let : IsArtinian Λ M' := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P' := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M' P')
    (heM : Nonempty (M ≅ M')) : Nonempty (P ≅ P') := by
  classical
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ M' := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P' := isArtinian_of_tower k inferInstance
  obtain ⟨eM⟩ := heM
  obtain ⟨n, Pfam, _, _, hPfin, hPproj, hPind, hPneq, hPexh, _, _, _, _, _, _⟩ :=
    exists_exhaustive_indecProj_simple_family (k := k) (Λ := Λ)
  let I_M := {i : Fin n // Subsingleton (Pfam i ⟶ M)}
  let Pmax : ModuleCat.{u} Λ := biproduct (fun i : I_M ↦ Pfam i.val)
  have hPmax_fin : FiniteDimensional k Pmax :=
    finiteDimensional_biproduct_li (k := k) fun i : I_M ↦ hPfin i.val
  have hPmax_proj : Projective Pmax := ⟨fun {E Z} u e _ ↦ by
    have hcomp : ∀ i : I_M, ∃ v : Pfam i.val ⟶ E, v ≫ e = biproduct.ι _ i ≫ u := fun i ↦
      have := hPproj i.val; ⟨Projective.factorThru _ e, Projective.factorThru_comp _ e⟩
    choose v hv using hcomp
    exact ⟨biproduct.desc v, biproduct.hom_ext' _ _ fun i ↦ by
      rw [← Category.assoc, biproduct.ι_desc, hv i]⟩⟩
  have hPmax_hom : Subsingleton (Pmax ⟶ M) := ⟨fun f g ↦ biproduct.hom_ext' _ _ fun i ↦
    i.property.elim _ _⟩
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  obtain ⟨hMP_tilt, -, -⟩ := (isBasicTauTiltingPair_iff k M P).mp hMP
  have hMPmax_rigid : IsTauRigidModulePair k M Pmax := ⟨hPmax_proj, hMP_tilt.1.2.1, hPmax_hom⟩
  have hle_max : numIndecSummands M + numIndecSummands Pmax ≤
      numIndecSummands (ModuleCat.of Λ Λ) :=
    numIndecSummands_add_le_regular_of_isTauRigidPair hMPmax_rigid
  have heI : Fin (Fintype.card I_M) ≃ I_M := (Fintype.equivFin I_M).symm
  let ePmax : Pmax ≅ biproduct (fun t : Fin (Fintype.card I_M) ↦ Pfam (heI t).val) :=
    (biproduct.whiskerEquiv heI fun _ ↦ Iso.refl _).symm
  have hPmax_num : numIndecSummands Pmax = Fintype.card I_M := by
    rw [numIndecSummands_of_iso ePmax]
    exact numIndecSummands_biproduct_eq (k := k) _ (fun t ↦ hPfin _) (fun t ↦ hPind _)
      fun t t' htt' ↦ hPneq _ _ fun heq ↦ htt' (heI.injective (Subtype.ext heq))
  have h_add_eq : ∀ (Q : ModuleCat.{u} Λ) [FiniteDimensional k Q],
      let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance
      let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsBasicTauTiltingPair k M Q → Nonempty (Q ≅ Pmax) := by
    intro Q _ _ _ hMQ
    obtain ⟨hMQ_tilt, -, hQ_basic⟩ := (isBasicTauTiltingPair_iff k M Q).mp hMQ
    obtain ⟨b, U, hUind, hUneq, ⟨eQ⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) Q).mp hQ_basic
    have hUfin : ∀ s, FiniteDimensional k (U s) := fun s ↦ finiteDimensional_of_retract_li (k := k)
      { i := biproduct.ι U s ≫ eQ.inv, r := eQ.hom ≫ biproduct.π U s, retract := by simp }
    have hUproj : ∀ s, Projective (U s) := fun s ↦
      have := hMQ_tilt.1.1
      Retract.projective
        { i := biproduct.ι U s ≫ eQ.inv, r := eQ.hom ≫ biproduct.π U s, retract := by simp }
    choose idx hidx using fun s : Fin b ↦ hPexh (U s) (hUfin s) (hUproj s) (hUind s)
    have hidx_inj : Function.Injective idx := fun s₁ s₂ h ↦ by
      by_contra hne
      exact hUneq s₁ s₂ hne ⟨(hidx s₁).some ≪≫ eqToIso (congrArg Pfam h) ≪≫ (hidx s₂).some.symm⟩
    have hidx_mem : ∀ s : Fin b, Subsingleton (Pfam (idx s) ⟶ M) := fun s ↦ ⟨fun f g ↦ by
      let rU : Retract (U s) Q :=
        { i := biproduct.ι U s ≫ eQ.inv, r := eQ.hom ≫ biproduct.π U s, retract := by simp }
      have h1 := hMQ_tilt.1.2.2.elim (rU.r ≫ (hidx s).some.hom ≫ f) (rU.r ≫ (hidx s).some.hom ≫ g)
      have h2 := congrArg (fun φ ↦ (hidx s).some.inv ≫ rU.i ≫ φ) h1
      simpa [Category.assoc, rU.retract] using h2⟩
    have hQ_num : numIndecSummands Q = b := by
      rw [numIndecSummands_of_iso eQ]
      exact numIndecSummands_biproduct_eq (k := k) U hUfin hUind hUneq
    have hcard_eq : b = Fintype.card I_M := by
      have h1 := hMQ_tilt.2
      have hsub_card : b ≤ Fintype.card I_M := by
        have hle_b := Fintype.card_le_of_injective (fun s : Fin b ↦ (⟨idx s, hidx_mem s⟩ : I_M))
          fun s₁ s₂ h ↦ hidx_inj (congrArg Subtype.val h)
        simpa using hle_b
      omega
    let fMap : Fin b → I_M := fun s ↦ ⟨idx s, hidx_mem s⟩
    have hfMap_inj : Function.Injective fMap := fun s₁ s₂ h ↦
      hidx_inj (congrArg Subtype.val h)
    have hfMap_bij : Function.Bijective fMap :=
      (Fintype.bijective_iff_injective_and_card fMap).mpr
        ⟨hfMap_inj, by rw [Fintype.card_fin, hcard_eq]⟩
    let σ : Fin b ≃ I_M := Equiv.ofBijective fMap hfMap_bij
    let eQPmax : biproduct U ≅ Pmax :=
      biproduct.whiskerEquiv σ fun s ↦ (hidx s).some.symm
    exact ⟨eQ.trans eQPmax⟩
  have hMP'_as_M : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P' := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P' := by
    let : Module.Finite Λ M' := Module.Finite.of_restrictScalars_finite k Λ M'
    let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
    let : IsNoetherian Λ P' := isNoetherian_of_tower k inferInstance
    let : IsNoetherian Λ M' := isNoetherian_of_tower k inferInstance
    exact hMP'.of_iso eM.symm (Iso.refl P')
  obtain ⟨e1⟩ := h_add_eq P hMP
  obtain ⟨e2⟩ := h_add_eq P' hMP'_as_M
  exact ⟨e1.trans e2.symm⟩

end MainLinearIndependence

end ModuleCat
