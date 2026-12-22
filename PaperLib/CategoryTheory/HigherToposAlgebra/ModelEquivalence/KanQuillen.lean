/-
Copyright (c) 2026 PaperLib. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib
-/
module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.AnodyneWeakEquiv
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RealizationFibration
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.Topology.Homotopy.SerreFibration.Connected

/-!
# The Kan–Quillen Model Category Structure on Simplicial Sets

This module establishes the Kan–Quillen model category structure on `SSet.{u}`
(`SSet.modelCategoryQuillen.instModelCategory`), in which:

* cofibrations are monomorphisms (`monomorphisms SSet.{u}`),
* fibrations are Kan fibrations (`modelCategoryQuillen.J.rlp`), and
* weak equivalences are morphisms whose geometric realization is a weak homotopy equivalence
  (`TauCeti.TopCat.weakEquivalences.inverseImage SSet.toTop`).

## Main declarations

* `SSet.mem_serreFibrations_toTop_of_fibration`
* `SSet.isIso_to_stdSimplex_zero_of_isMinimalKanComplex_weakEquivalence`
* `SSet.isIso_of_isMinimalFibration_weakEquivalence`
* `SSet.modelCategoryQuillen.rlp_monomorphisms_of_fibration_weakEquivalence`
* `SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms`
* `SSet.modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions`
* `SSet.modelCategoryQuillen.instModelCategory`
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MorphismProperty HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

/-! ### 0. Auxiliary Combinatorial Lemmas -/

/-- Any morphism `γ : Δ ⟶ ⦋n + 1⦌` in `SimplexCategory` whose image misses `j : Fin (n + 2)`
factors through `SimplexCategory.δ j`. -/
private lemma exists_comp_δ_of_notMem_range {Δ : SimplexCategory} {n : ℕ}
    (γ : Δ ⟶ ⦋n + 1⦌) (j : Fin (n + 2)) (hj : j ∉ Set.range γ.toOrderHom) :
    ∃ γ' : Δ ⟶ ⦋n⦌, γ = γ' ≫ SimplexCategory.δ j := by
  let f : Fin (Δ.len + 1) → Fin (n + 1) := fun a ↦
    if h : (γ.toOrderHom a).val < j.val then ⟨(γ.toOrderHom a).val, by
      have hjlt := j.isLt; omega⟩
    else ⟨(γ.toOrderHom a).val - 1, by
      have hlt : (γ.toOrderHom a).val < n + 2 := (γ.toOrderHom a).isLt
      have hne : γ.toOrderHom a ≠ j := fun heq ↦ hj ⟨a, heq⟩
      have hval : (γ.toOrderHom a).val ≠ j.val := fun heq ↦ hne (Fin.ext heq)
      omega⟩
  have hf_mono : Monotone f := by
    intro a b hab
    have hle : (γ.toOrderHom a).val ≤ (γ.toOrderHom b).val := γ.toOrderHom.monotone hab
    have hnea : (γ.toOrderHom a).val ≠ j.val := fun heq ↦ hj ⟨a, Fin.ext heq⟩
    have hneb : (γ.toOrderHom b).val ≠ j.val := fun heq ↦ hj ⟨b, Fin.ext heq⟩
    change (f a).val ≤ (f b).val
    dsimp only [f]
    split_ifs <;> dsimp only <;> omega
  refine ⟨SimplexCategory.Hom.mk ⟨f, hf_mono⟩, ?_⟩
  ext a
  have hne : (γ.toOrderHom a).val ≠ j.val := fun heq ↦ hj ⟨a, Fin.ext heq⟩
  change (γ.toOrderHom a).val = (j.succAbove (f a)).val
  dsimp only [f, Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Every simplex of `∂Δ[1]` is constant on vertices. -/
private lemma boundary_one_toOrderHom_const {Δ : SimplexCategoryᵒᵖ}
    (s : (∂Δ[1] : SSet.{u}).obj Δ) (k : Fin (Δ.unop.len + 1)) :
    (stdSimplex.objEquiv s.val).toOrderHom k = (stdSimplex.objEquiv s.val).toOrderHom 0 := by
  have hs := s.property
  change s.val ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋Δ.unop.len⦌) at hs
  rw [mem_boundary_iff_notMem_range] at hs
  obtain ⟨j, hj⟩ := hs
  have h0 : ((stdSimplex.objEquiv s.val).toOrderHom 0).val ≠ j.val := fun h ↦ hj ⟨0, Fin.ext h⟩
  have hk : ((stdSimplex.objEquiv s.val).toOrderHom k).val ≠ j.val := fun h ↦ hj ⟨k, Fin.ext h⟩
  have h0lt : ((stdSimplex.objEquiv s.val).toOrderHom 0).val < 2 :=
    ((stdSimplex.objEquiv s.val).toOrderHom 0).isLt
  have hklt : ((stdSimplex.objEquiv s.val).toOrderHom k).val < 2 :=
    ((stdSimplex.objEquiv s.val).toOrderHom k).isLt
  have hjlt : j.val < 2 := j.isLt
  exact Fin.ext (by omega)

/-! ### 1. Geometric Realization of Arbitrary Kan Fibrations -/

/-- A monomorphism admitting a strong deformation retraction is an anodyne extension. -/
private lemma anodyneExtensions_of_sdr {M E : SSet.{u}} (i : M ⟶ E) [Mono i]
    (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E)
    (hi_r : i ≫ r = 𝟙 M)
    (hH₀ : ι₀ ≫ H = 𝟙 E)
    (hH₁ : ι₁ ≫ H = r ≫ i)
    (hHi : i ▷ Δ[1] ≫ H = fst M Δ[1] ≫ i) :
    anodyneExtensions i := by
  intro X Y f hf
  refine ⟨fun {a b} sq ↦ ?_⟩
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[1, 1].ι
  have hP : anodyneExtensions P.ι := anodyneExtensions_pushoutObjObjι P (.horn_ι 1)
  have _ : HasLiftingProperty P.ι f := hP f hf
  have hΛ1 : ∀ Z : SSet.{u}, Z ◁ Λ[1, 1].ι = fst Z Λ[1, 1] ≫ ι₁ := by
    intro Z
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [horn_one_ι_eq_const, comp_const]
  let φ : P.pt ⟶ X := P.isPushout.desc (fst _ _ ≫ r ≫ a) (fst _ _ ≫ a) (by
    dsimp [curriedTensor]
    have h1 : (i ▷ (Λ[1, 1] : SSet.{u})) ≫ fst E Λ[1, 1] = fst M Λ[1, 1] ≫ i := by simp
    have h2 : (M ◁ Λ[1, 1].ι) ≫ fst M Δ[1] = fst M Λ[1, 1] := by simp
    rw [reassoc_of% h1, reassoc_of% hi_r, reassoc_of% h2])
  have sq' : CommSq φ P.ι f (H ≫ b) := ⟨P.hom_ext
    (by
      have hcomm : P.inl ≫ φ = fst E Λ[1, 1] ≫ r ≫ a := P.isPushout.inl_desc _ _ _
      rw [reassoc_of% hcomm, sq.w]
      symm
      rw [P.inl_ι_assoc]
      change (E ◁ Λ[1, 1].ι) ≫ H ≫ b = _
      rw [hΛ1, Category.assoc, reassoc_of% hH₁])
    (by
      have hcomm : P.inr ≫ φ = fst M Δ[1] ≫ a := P.isPushout.inr_desc _ _ _
      rw [reassoc_of% hcomm, sq.w]
      symm
      rw [P.inr_ι_assoc]
      change (i ▷ Δ[1]) ≫ H ≫ b = _
      rw [reassoc_of% hHi])⟩
  refine ⟨⟨{ l := ι₀ ≫ sq'.lift
             fac_left := by
               have he : i ▷ Δ[1] = P.inr ≫ P.ι := P.inr_ι.symm
               rw [← ι₀_comp_assoc, he, Category.assoc, sq'.fac_left]
               have hcomm : P.inr ≫ φ = fst M Δ[1] ≫ a := P.isPushout.inr_desc _ _ _
               rw [hcomm, ι₀_fst_assoc]
             fac_right := by
               rw [Category.assoc, sq'.fac_right, reassoc_of% hH₀] }⟩⟩

/-- A Kan fibration admitting an anodyne section is a trivial fibration (has RLP against all
monomorphisms). -/
private lemma rlp_monomorphisms_of_anodyne_section {M E' : SSet.{u}} {t : E' ⟶ M} [Fibration t]
    {j : M ⟶ E'} (hj : anodyneExtensions j) (hjt : j ≫ t = 𝟙 M) :
    (monomorphisms SSet.{u}).rlp t := by
  classical
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j (boundary.{u} 1).ι
  have hP : anodyneExtensions P.ι := anodyneExtensions_pushoutObjObjι' P hj
  have _ : HasLiftingProperty P.ι t := hP t (mem_fibrations t)
  let ψ : E' ⊗ (∂Δ[1] : SSet.{u}) ⟶ E' :=
    { app := fun Δ ↦ TypeCat.ofHom fun p ↦
        if (stdSimplex.objEquiv p.2.val).toOrderHom 0 = 0 then (t ≫ j).app Δ p.1 else p.1
      naturality := fun Δ Δ' f ↦ by
        ext ⟨x, s⟩
        have hval : (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map f s).val).toOrderHom 0 =
            (stdSimplex.objEquiv s.val).toOrderHom 0 := by
          have h1 : (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map f s).val).toOrderHom 0 =
              (stdSimplex.objEquiv s.val).toOrderHom (f.unop.toOrderHom 0) := rfl
          rw [h1]
          exact boundary_one_toOrderHom_const s (f.unop.toOrderHom 0)
        change (if (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map f s).val).toOrderHom 0 = 0
            then (t ≫ j).app Δ' (E'.map f x) else E'.map f x) =
          E'.map f (if (stdSimplex.objEquiv s.val).toOrderHom 0 = 0
            then (t ≫ j).app Δ x else x)
        rw [hval]
        split_ifs
        · exact ConcreteCategory.congr_hom ((t ≫ j).naturality f) x
        · rfl }
  have hψ_compat : (j ▷ (∂Δ[1] : SSet.{u})) ≫ ψ = fst M (∂Δ[1] : SSet.{u}) ≫ j := by
    ext Δ ⟨m, s⟩
    change (if (stdSimplex.objEquiv s.val).toOrderHom 0 = 0
        then (t ≫ j).app Δ (j.app Δ m) else j.app Δ m) = j.app Δ m
    split_ifs
    · have h : j ≫ t ≫ j = j := by rw [reassoc_of% hjt]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) m
    · rfl
  have hψ_t : ψ ≫ t = fst E' (∂Δ[1] : SSet.{u}) ≫ t := by
    ext Δ ⟨x, s⟩
    change t.app Δ (if (stdSimplex.objEquiv s.val).toOrderHom 0 = 0
        then (t ≫ j).app Δ x else x) = t.app Δ x
    split_ifs
    · have h : (t ≫ j) ≫ t = t := by rw [Category.assoc, hjt, Category.comp_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) x
    · rfl
  let φ : P.pt ⟶ E' := P.isPushout.desc ψ (fst M Δ[1] ≫ j) (by
    dsimp [curriedTensor]
    rw [hψ_compat]
    simp)
  have sq : CommSq φ P.ι t (fst E' Δ[1] ≫ t) := ⟨P.hom_ext
    (by
      have hcomm : P.inl ≫ φ = ψ := P.isPushout.inl_desc _ _ _
      rw [reassoc_of% hcomm, hψ_t]
      symm
      rw [P.inl_ι_assoc]
      simp)
    (by
      have hcomm : P.inr ≫ φ = fst M Δ[1] ≫ j := P.isPushout.inr_desc _ _ _
      rw [reassoc_of% hcomm, hjt, Category.comp_id]
      symm
      rw [P.inr_ι_assoc]
      simp [hjt])⟩
  let K : E' ⊗ Δ[1] ⟶ E' := sq.lift
  have hK₀ : ι₀ ≫ K = t ≫ j := by
    let v₀ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
      Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
        intro Δ y hy
        change y ∈ Set.range ((stdSimplex.δ (1 : Fin 2)).app Δ) at hy
        obtain ⟨x, rfl⟩ := hy
        change (stdSimplex.δ (1 : Fin 2)).app Δ x ∈
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋Δ.unop.len⦌)
        rw [mem_boundary_iff_notMem_range]
        refine ⟨1, ?_⟩
        rintro ⟨k, hk⟩
        have hlt : ((stdSimplex.objEquiv x).toOrderHom k).val < 1 :=
          ((stdSimplex.objEquiv x).toOrderHom k).isLt
        have hx0 : (stdSimplex.objEquiv x).toOrderHom k = 0 :=
          Fin.ext (Nat.lt_one_iff.1 hlt)
        have hv : (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 2)).app Δ x)).toOrderHom k = 0 := by
          change (1 : Fin 2).succAbove ((stdSimplex.objEquiv x).toOrderHom k) = 0
          rw [hx0]
          decide
        exact absurd (hv.symm.trans hk) (by decide))
    have hv₀ : v₀ ≫ (boundary.{u} 1).ι = stdSimplex.δ (1 : Fin 2) := Subcomplex.lift_ι _ _
    have hι₀ : ι₀ = (fstStdSimplexZeroIso E').inv ≫ (E' ◁ v₀) ≫ P.inl ≫ P.ι := by
      rw [P.inl_ι]
      change ι₀ = (fstStdSimplexZeroIso E').inv ≫ (E' ◁ v₀) ≫ (E' ◁ (boundary.{u} 1).ι)
      rw [← MonoidalCategory.whiskerLeft_comp, hv₀,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one]
    rw [hι₀, Category.assoc, Category.assoc, Category.assoc, sq.fac_left]
    have hcomm : P.inl ≫ φ = ψ := P.isPushout.inl_desc _ _ _
    rw [hcomm]
    ext Δ x
    have hfst : ((fstStdSimplexZeroIso E').inv.app Δ x).1 = x := by
      have h : (fstStdSimplexZeroIso E').inv ≫ fst E' Δ[0] = 𝟙 E' := by
        rw [← fstStdSimplexZeroIso_hom, Iso.inv_hom_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) x
    have h0 : (stdSimplex.objEquiv (v₀.app Δ
        ((fstStdSimplexZeroIso E').inv.app Δ x).2).val).toOrderHom 0 = 0 := by
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hv₀ Δ)
        ((fstStdSimplexZeroIso E').inv.app Δ x).2
      change (stdSimplex.objEquiv ((v₀ ≫ (boundary.{u} 1).ι).app Δ _)).toOrderHom 0 = 0
      rw [hv, stdSimplex.δ_one_eq_const]
      rfl
    change (if (stdSimplex.objEquiv (v₀.app Δ
        ((fstStdSimplexZeroIso E').inv.app Δ x).2).val).toOrderHom 0 = 0
        then (t ≫ j).app Δ ((fstStdSimplexZeroIso E').inv.app Δ x).1
        else ((fstStdSimplexZeroIso E').inv.app Δ x).1) = (t ≫ j).app Δ x
    simp only [h0, ↓reduceIte, hfst]
  have hK₁ : ι₁ ≫ K = 𝟙 E' := by
    let v₁ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
      Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
        intro Δ y hy
        change y ∈ Set.range ((stdSimplex.δ (0 : Fin 2)).app Δ) at hy
        obtain ⟨x, rfl⟩ := hy
        change (stdSimplex.δ (0 : Fin 2)).app Δ x ∈
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋Δ.unop.len⦌)
        rw [mem_boundary_iff_notMem_range]
        refine ⟨0, ?_⟩
        rintro ⟨k, hk⟩
        have hlt : ((stdSimplex.objEquiv x).toOrderHom k).val < 1 :=
          ((stdSimplex.objEquiv x).toOrderHom k).isLt
        have hx0 : (stdSimplex.objEquiv x).toOrderHom k = 0 :=
          Fin.ext (Nat.lt_one_iff.1 hlt)
        have hv : (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app Δ x)).toOrderHom k = 1 := by
          change (0 : Fin 2).succAbove ((stdSimplex.objEquiv x).toOrderHom k) = 1
          rw [hx0]
          decide
        exact absurd (hv.symm.trans hk) (by decide))
    have hv₁ : v₁ ≫ (boundary.{u} 1).ι = stdSimplex.δ (0 : Fin 2) := Subcomplex.lift_ι _ _
    have hι₁ : ι₁ = (fstStdSimplexZeroIso E').inv ≫ (E' ◁ v₁) ≫ P.inl ≫ P.ι := by
      rw [P.inl_ι]
      change ι₁ = (fstStdSimplexZeroIso E').inv ≫ (E' ◁ v₁) ≫ (E' ◁ (boundary.{u} 1).ι)
      rw [← MonoidalCategory.whiskerLeft_comp, hv₁,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero]
    rw [hι₁, Category.assoc, Category.assoc, Category.assoc, sq.fac_left]
    have hcomm : P.inl ≫ φ = ψ := P.isPushout.inl_desc _ _ _
    rw [hcomm]
    ext Δ x
    have hfst : ((fstStdSimplexZeroIso E').inv.app Δ x).1 = x := by
      have h : (fstStdSimplexZeroIso E').inv ≫ fst E' Δ[0] = 𝟙 E' := by
        rw [← fstStdSimplexZeroIso_hom, Iso.inv_hom_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) x
    have h1 : (stdSimplex.objEquiv (v₁.app Δ
        ((fstStdSimplexZeroIso E').inv.app Δ x).2).val).toOrderHom 0 = (1 : Fin 2) := by
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hv₁ Δ)
        ((fstStdSimplexZeroIso E').inv.app Δ x).2
      change (stdSimplex.objEquiv ((v₁ ≫ (boundary.{u} 1).ι).app Δ _)).toOrderHom 0 = 1
      rw [hv, stdSimplex.δ_zero_eq_const]
      rfl
    change (if (stdSimplex.objEquiv (v₁.app Δ
        ((fstStdSimplexZeroIso E').inv.app Δ x).2).val).toOrderHom 0 = 0
        then (t ≫ j).app Δ ((fstStdSimplexZeroIso E').inv.app Δ x).1
        else ((fstStdSimplexZeroIso E').inv.app Δ x).1) = x
    simp only [h1, one_ne_zero, ↓reduceIte, hfst]
  exact Shrinking.rlp_monomorphisms ⟨j, hjt, .mk' K hK₀ hK₁, sq.fac_right⟩

/-- **Every Kan fibration realizes to a Serre fibration.** -/
theorem mem_serreFibrations_toTop_of_fibration {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    TauCeti.TopCat.serreFibrations (toTop.map p) := by
  obtain ⟨M, r, H, hmin, hMr, hrp, hH₀, hH₁, hHM, _⟩ := exists_minimal_subcomplex_sdr p
  have hMi_anod : anodyneExtensions M.ι := anodyneExtensions_of_sdr M.ι r H hMr hH₀ hH₁ hHM
  let fac := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u}) r
  have hj_anod : anodyneExtensions fac.i := fac.hi
  have _ : Fibration fac.p := (modelCategoryQuillen.fibration_iff fac.p).2 fac.hp
  have hMij_anod : anodyneExtensions (M.ι ≫ fac.i) :=
    anodyneExtensions.comp_mem _ _ hMi_anod hj_anod
  have hMij_t : (M.ι ≫ fac.i) ≫ fac.p = 𝟙 (M : SSet.{u}) := by
    rw [Category.assoc, fac.fac, hMr]
  have ht_triv : (monomorphisms SSet.{u}).rlp fac.p :=
    rlp_monomorphisms_of_anodyne_section hMij_anod hMij_t
  have _ : HasLiftingProperty fac.i p := hj_anod p (mem_fibrations p)
  have sq : CommSq (𝟙 E) fac.i p (fac.p ≫ M.ι ≫ p) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, fac.fac, hrp]⟩
  let s : fac.Z ⟶ E := sq.lift
  have hret : RetractArrow p (fac.p ≫ M.ι ≫ p) :=
    { i := Arrow.homMk fac.i (𝟙 B) (by
        dsimp
        rw [Category.comp_id, ← Category.assoc, fac.fac, hrp])
      r := Arrow.homMk s (𝟙 B) (by simp [s, sq.fac_right])
      retract := by
        apply Arrow.hom_ext
        · exact sq.fac_left
        · exact Category.id_comp (𝟙 B) }
  have hret_top : RetractArrow (toTop.map p) (toTop.map fac.p ≫ toTop.map (M.ι ≫ p)) := by
    have hmap := hret.map toTop
    rw [toTop.map_comp] at hmap
    exact hmap
  have hserre_t : TauCeti.TopCat.serreFibrations (toTop.map fac.p) :=
    mem_serreFibrations_toTop_of_rlp_monomorphisms ht_triv
  have hserre_min : TauCeti.TopCat.serreFibrations (toTop.map (M.ι ≫ p)) :=
    mem_serreFibrations_toTop_of_isMinimalFibration hmin
  exact TauCeti.TopCat.serreFibrations.of_retract hret_top
    (TauCeti.TopCat.serreFibrations.comp_mem _ _ hserre_t hserre_min)

/-! ### 2. Based Décalage Path Space and Weakly Contractible Minimal Kan Complexes -/

/-- Shifts a morphism `f : m ⟶ n` in `SimplexCategory` to `⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌`
fixing `0` and acting by `f` on positive indices. -/
private def shiftHom {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 (fun i ↦ (f.toOrderHom i).succ), by
    intro a b hab
    refine Fin.cases ?_ (fun i ↦ ?_) a hab
    · intro _; exact Fin.zero_le _
    · refine Fin.cases (fun h ↦ absurd h (by simp)) (fun j h ↦ ?_) b
      exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))⟩

private lemma shiftHom_id (m : SimplexCategory) : shiftHom (𝟙 m) = 𝟙 ⦋m.len + 1⦌ := by
  ext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma shiftHom_comp {m n k : SimplexCategory} (f : m ⟶ n) (g : n ⟶ k) :
    shiftHom (f ≫ g) = shiftHom f ≫ shiftHom g := by
  ext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma const_zero_comp_shiftHom {m n : SimplexCategory} (f : m ⟶ n) :
    ⦋0⦌.const ⦋m.len + 1⦌ 0 ≫ shiftHom f = ⦋0⦌.const ⦋n.len + 1⦌ 0 := by
  ext i; rfl

private lemma δ_zero_comp_shiftHom {m n : SimplexCategory} (f : m ⟶ n) :
    SimplexCategory.δ (n := m.len) 0 ≫ shiftHom f = f ≫ SimplexCategory.δ (n := n.len) 0 := by
  ext i; rfl

private lemma shiftHom_δ {m : ℕ} (j : Fin (m + 2)) :
    shiftHom (SimplexCategory.δ (n := m) j) = SimplexCategory.δ (n := m + 1) j.succ := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · change (0 : ℕ) = (j.succ.succAbove 0).val
    simp [Fin.succAbove]
  · change ((j.succAbove k).succ).val = (j.succ.succAbove k.succ).val
    dsimp only [Fin.succAbove]
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The based décalage path space `P₀(F, v₀)`: its `m`-simplices are `(m + 1)`-simplices of `F`
whose `0`-th vertex is `v₀`. -/
private def decPath (F : SSet.{u}) (v₀ : F _⦋0⦌) : SSet.{u} where
  obj Δ := { τ : F.obj (op ⦋Δ.unop.len + 1⦌) // F.map (⦋0⦌.const ⦋Δ.unop.len + 1⦌ 0).op τ = v₀ }
  map f := TypeCat.ofHom fun τ ↦ ⟨F.map (shiftHom f.unop).op τ.val, by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, const_zero_comp_shiftHom]
    exact τ.property⟩
  map_id Δ := by
    ext τ
    change F.map (shiftHom (𝟙 Δ.unop)).op τ.val = τ.val
    rw [shiftHom_id, op_id, F.map_id]
    rfl
  map_comp f g := by
    ext τ
    change F.map (shiftHom (g.unop ≫ f.unop)).op τ.val =
      F.map (shiftHom g.unop).op (F.map (shiftHom f.unop).op τ.val)
    rw [shiftHom_comp, op_comp, F.map_comp, ConcreteCategory.comp_apply]

/-- The endpoint projection `d₀ : decPath F v₀ ⟶ F`. -/
private def decPathProj (F : SSet.{u}) (v₀ : F _⦋0⦌) : decPath F v₀ ⟶ F where
  app Δ := TypeCat.ofHom fun τ ↦ F.map (SimplexCategory.δ (n := Δ.unop.len) 0).op τ.val
  naturality Δ Δ' f := by
    ext τ
    change F.map (SimplexCategory.δ (n := Δ'.unop.len) 0).op (F.map (shiftHom f.unop).op τ.val) =
      F.map f (F.map (SimplexCategory.δ (n := Δ.unop.len) 0).op τ.val)
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← F.map_comp, ← f.op_unop, ← op_comp, δ_zero_comp_shiftHom]
    rfl

/-- `decPath F v₀` is simplicially contractible, hence `decPath F v₀ ⟶ Δ[0]` is a weak
equivalence. -/
private lemma weakEquivalence_decPath (F : SSet.{u}) (v₀ : F _⦋0⦌) :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from (decPath F v₀)) := by
  let toPt : decPath F v₀ ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from (decPath F v₀)
  let base : (decPath F v₀) _⦋0⦌ := ⟨F.map (⦋1⦌.const ⦋0⦌ 0).op v₀, by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
    have hc : ⦋0⦌.const ⦋1⦌ 0 ≫ ⦋1⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
    rw [hc, op_id, F.map_id]
    rfl⟩
  let pt : Δ[0] ⟶ decPath F v₀ := yonedaEquiv.symm base
  let contractMap (m : SimplexCategory) (β : Δ[1].obj (op m)) : ⦋m.len + 1⦌ ⟶ ⦋m.len + 1⦌ :=
    SimplexCategory.Hom.mk
      ⟨Fin.cases 0 (fun i ↦ if (stdSimplex.objEquiv β).toOrderHom i = 0 then 0 else i.succ), by
        intro a b hab
        refine Fin.cases ?_ (fun i ↦ ?_) a hab
        · intro _; exact Fin.zero_le _
        · refine Fin.cases (fun h ↦ absurd h (by simp)) (fun j h ↦ ?_) b
          dsimp only [Fin.cases_succ]
          by_cases hi : (stdSimplex.objEquiv β).toOrderHom i = 0 <;>
            by_cases hj : (stdSimplex.objEquiv β).toOrderHom j = 0
          · simp [hi, hj]
          · simp [hi, hj]
          · exfalso
            have hij : i ≤ j := Fin.succ_le_succ_iff.1 h
            have hmono := (stdSimplex.objEquiv β).toOrderHom.monotone hij
            rw [hj] at hmono
            exact hi (le_antisymm hmono (Fin.zero_le _))
          · simp [hi, hj, h]⟩
  let H : decPath F v₀ ⊗ Δ[1] ⟶ decPath F v₀ :=
    { app := fun Δ ↦ TypeCat.ofHom fun p ↦ ⟨F.map (contractMap Δ.unop p.2).op p.1.val, by
        rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
        have hc : ⦋0⦌.const ⦋Δ.unop.len + 1⦌ 0 ≫ contractMap Δ.unop p.2 =
            ⦋0⦌.const ⦋Δ.unop.len + 1⦌ 0 := by ext i; rfl
        rw [hc]
        exact p.1.property⟩
      naturality := fun Δ Δ' f ↦ by
        ext ⟨τ, β⟩
        apply Subtype.ext
        change F.map (contractMap Δ'.unop (Δ[1].map f β)).op (F.map (shiftHom f.unop).op τ.val) =
          F.map (shiftHom f.unop).op (F.map (contractMap Δ.unop β).op τ.val)
        rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp,
          ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
        have hcomp : contractMap Δ'.unop (Δ[1].map f β) ≫ shiftHom f.unop =
            shiftHom f.unop ≫ contractMap Δ.unop β := by
          ext i
          refine Fin.cases rfl (fun k ↦ ?_) i
          change ((shiftHom f.unop).toOrderHom
              (if (stdSimplex.objEquiv β).toOrderHom (f.unop.toOrderHom k) = 0
                then 0 else k.succ)).val =
            (if (stdSimplex.objEquiv β).toOrderHom (f.unop.toOrderHom k) = 0
              then (0 : Fin (Δ.unop.len + 2)) else (f.unop.toOrderHom k).succ).val
          split_ifs <;> rfl
        rw [hcomp] }
  have hH₀ : ι₀ ≫ H = toPt ≫ pt := by
    ext Δ τ
    apply Subtype.ext
    have hmap : contractMap Δ.unop ((ι₀.app Δ τ).2) =
        ⦋Δ.unop.len + 1⦌.const ⦋0⦌ 0 ≫ ⦋0⦌.const ⦋Δ.unop.len + 1⦌ 0 := by
      ext i
      refine Fin.cases rfl (fun k ↦ ?_) i
      have h0 : (stdSimplex.objEquiv (ι₀.app Δ τ).2).toOrderHom k = 0 := rfl
      change (if (stdSimplex.objEquiv (ι₀.app Δ τ).2).toOrderHom k = 0
        then (0 : Fin (Δ.unop.len + 2)) else k.succ).val = 0
      rw [h0]; rfl
    have hpt : ((toPt ≫ pt).app Δ τ).val =
        F.map (⦋Δ.unop.len + 1⦌.const ⦋0⦌ 0).op v₀ := by
      change (F.map (shiftHom (Δ.unop.const ⦋0⦌ 0)).op (F.map (⦋1⦌.const ⦋0⦌ 0).op v₀)) = _
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
      have hc : shiftHom (Δ.unop.const ⦋0⦌ 0) ≫ ⦋1⦌.const ⦋0⦌ 0 = ⦋Δ.unop.len + 1⦌.const ⦋0⦌ 0 := by
        ext i
        have h1 : ((shiftHom (Δ.unop.const ⦋0⦌ 0) ≫ ⦋1⦌.const ⦋0⦌ 0).toOrderHom i).val < 1 :=
          ((shiftHom (Δ.unop.const ⦋0⦌ 0) ≫ ⦋1⦌.const ⦋0⦌ 0).toOrderHom i).isLt
        have h2 : ((⦋Δ.unop.len + 1⦌.const ⦋0⦌ 0).toOrderHom i).val < 1 :=
          ((⦋Δ.unop.len + 1⦌.const ⦋0⦌ 0).toOrderHom i).isLt
        omega
      rw [hc]
    change F.map (contractMap Δ.unop (ι₀.app Δ τ).2).op τ.val = ((toPt ≫ pt).app Δ τ).val
    rw [hmap, op_comp, F.map_comp, ConcreteCategory.comp_apply, τ.property, hpt]
  have hH₁ : ι₁ ≫ H = 𝟙 (decPath F v₀) := by
    ext Δ τ
    apply Subtype.ext
    have hmap : contractMap Δ.unop ((ι₁.app Δ τ).2) = 𝟙 ⦋Δ.unop.len + 1⦌ := by
      ext i
      refine Fin.cases rfl (fun k ↦ ?_) i
      have h1 : (stdSimplex.objEquiv (ι₁.app Δ τ).2).toOrderHom k = (1 : Fin 2) := rfl
      change (if (stdSimplex.objEquiv (ι₁.app Δ τ).2).toOrderHom k = 0
        then (0 : Fin (Δ.unop.len + 2)) else k.succ).val = k.succ.val
      rw [h1]; rfl
    change F.map (contractMap Δ.unop (ι₁.app Δ τ).2).op τ.val = τ.val
    rw [hmap, op_id, F.map_id]
    rfl
  exact modelCategoryQuillen.weakEquivalence_of_homotopyEquiv toPt pt (.mk' H hH₀ hH₁)
    (RelativeMorphism.Homotopy.ofEq (congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- If `F` is a Kan complex, then `decPathProj F v₀ : decPath F v₀ ⟶ F` is a Kan fibration. -/
private lemma fibration_decPathProj (F : SSet.{u}) [KanComplex F] (v₀ : F _⦋0⦌) :
    Fibration (decPathProj F v₀) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, k_val, hk_lt⟩ := hi
  let k : Fin (n + 2) := ⟨k_val, hk_lt⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let f : ∀ (j : Fin (n + 3)), j ≠ k.succ → ((Δ[n + 1] : SSet.{u}) ⟶ F) :=
    Fin.cases (motive := fun j ↦ j ≠ k.succ → ((Δ[n + 1] : SSet.{u}) ⟶ F))
      (fun _ ↦ b)
      (fun r hr ↦
        yonedaEquiv.symm (yonedaEquiv (horn.ι k r (fun h ↦ hr (congrArg Fin.succ h)) ≫ a)).val)
  have hf_zero : f 0 (Fin.succ_ne_zero k).symm = b := rfl
  have hf_succ : ∀ (r : Fin (n + 2)) (hr : r ≠ k),
      f r.succ (Fin.succ_inj.ne.2 hr) =
        yonedaEquiv.symm (yonedaEquiv (horn.ι k r hr ≫ a)).val := fun _ _ ↦ rfl
  have hcompat : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j₁ j₂ hj₁ hj₂ hlt
    refine Fin.cases ?_ (fun r₁ hr₁ ↦ ?_) j₁ hj₁ hlt
    · intro hj0 hlt0
      obtain ⟨r₂, rfl⟩ := j₂.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt0)
      have hr₂ : r₂ ≠ k := fun h ↦ hj₂ (congrArg Fin.succ h)
      rw [hf_zero, hf_succ r₂ hr₂, Fin.pred_succ]
      have hcast : (0 : Fin (n + 3)).castPred (Fin.ne_last_of_lt hlt0) = 0 := rfl
      rw [hcast]
      have hsq_r : horn.ι k r₂ hr₂ ≫ a ≫ decPathProj F v₀ =
          stdSimplex.δ r₂ ≫ b := by
        rw [sq.w, ← Category.assoc, horn.ι_ι]
      apply yonedaEquiv.injective
      rw [← hsq_r, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, yonedaEquiv_comp]
      rfl
    · intro hlt1
      obtain ⟨r₂, rfl⟩ := j₂.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt1)
      have hr₁' : r₁ ≠ k := fun h ↦ hr₁ (congrArg Fin.succ h)
      have hr₂' : r₂ ≠ k := fun h ↦ hj₂ (congrArg Fin.succ h)
      have hrlt : r₁ < r₂ := Fin.succ_lt_succ_iff.1 hlt1
      rw [hf_succ r₁ hr₁', hf_succ r₂ hr₂']
      obtain _ | n' := n
      · exfalso
        have hk2 : k.val < 2 := k.isLt
        have hr12 : r₁.val < 2 := r₁.isLt
        have hr22 : r₂.val < 2 := r₂.isLt
        have h1 : r₁.val ≠ k.val := fun h ↦ hr₁' (Fin.ext h)
        have h2 : r₂.val ≠ k.val := fun h ↦ hr₂' (Fin.ext h)
        have h12 : r₁.val < r₂.val := hrlt
        omega
      · have hcomp_a := (horn.IsCompatible.of_hom a).δ_pred_comp r₁ r₂ hr₁' hr₂' hrlt
        have hval : ((decPath F v₀).map (SimplexCategory.δ (n := n')
            (r₂.pred (Fin.ne_zero_of_lt hrlt))).op (yonedaEquiv (horn.ι k r₁ hr₁' ≫ a))).val =
          ((decPath F v₀).map (SimplexCategory.δ (n := n')
            (r₁.castPred (Fin.ne_last_of_lt hrlt))).op (yonedaEquiv
                (horn.ι k r₂ hr₂' ≫ a))).val := by
          have hL := congrArg yonedaEquiv
            (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv (horn.ι k r₁ hr₁' ≫ a))
              (r₂.pred (Fin.ne_zero_of_lt hrlt)))
          have hR := congrArg yonedaEquiv
            (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv (horn.ι k r₂ hr₂' ≫ a))
              (r₁.castPred (Fin.ne_last_of_lt hrlt)))
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hL hR
          exact congrArg Subtype.val (hL.symm.trans ((congrArg yonedaEquiv hcomp_a).trans hR))
        apply yonedaEquiv.injective
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have h1 : SimplexCategory.δ (n := n' + 1) (r₂.succ.pred (Fin.ne_zero_of_lt hlt1)) =
            shiftHom (SimplexCategory.δ (n := n') (r₂.pred (Fin.ne_zero_of_lt hrlt))) := by
          rw [shiftHom_δ]
          congr 1
          ext; simp
        have h2 : SimplexCategory.δ (n := n' + 1) (r₁.succ.castPred (Fin.ne_last_of_lt hlt1)) =
            shiftHom (SimplexCategory.δ (n := n') (r₁.castPred (Fin.ne_last_of_lt hrlt))) := by
          rw [shiftHom_δ]
          congr 1
        change F.map
            (SimplexCategory.δ (n := n' + 1) (r₂.succ.pred (Fin.ne_zero_of_lt hlt1))).op _ =
          F.map
            (SimplexCategory.δ (n := n' + 1) (r₁.succ.castPred (Fin.ne_last_of_lt hlt1))).op _
        rw [h1, h2]
        exact hval
  let α : (Λ[n + 2, k.succ] : SSet.{u}) ⟶ F := hcompat.desc
  have _ : HasLiftingProperty Λ[n + 2, k.succ].ι (terminal.from F) :=
    (modelCategoryQuillen.fibration_iff (terminal.from F)).1 inferInstance _
      (modelCategoryQuillen.horn_ι_mem_J (n + 2) k.succ)
  have sqF : CommSq α Λ[n + 2, k.succ].ι (terminal.from F) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let β : (Δ[n + 2] : SSet.{u}) ⟶ F := sqF.lift
  let τ : F _⦋n + 2⦌ := yonedaEquiv β
  have hτ_face : ∀ (j : Fin (n + 3)) (hj : j ≠ k.succ),
      F.map (SimplexCategory.δ (n := n + 1) j).op τ = yonedaEquiv (f j hj) := by
    intro j hj
    have h1 : stdSimplex.δ j ≫ β = f j hj := by
      rw [← horn.ι_ι k.succ j hj, Category.assoc, sqF.fac_left, hcompat.ι_desc]
    rw [← h1]
    have h2 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm τ j)
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h2
    exact h2.symm
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (n + 2), r₀ ≠ k := by
    by_cases h0 : (0 : Fin (n + 2)) = k
    · exact ⟨1, fun h ↦ by have hv := congrArg Fin.val (h.trans h0.symm); simp at hv⟩
    · exact ⟨0, h0⟩
  have hτ₀ : F.map (⦋0⦌.const ⦋n + 2⦌ 0).op τ = v₀ := by
    have hcomp : ⦋0⦌.const ⦋n + 1⦌ 0 ≫ SimplexCategory.δ (n := n + 1) r₀.succ =
        ⦋0⦌.const ⦋n + 2⦌ 0 := by
      ext i
      change (r₀.succ.succAbove 0).val = 0
      simp [Fin.succAbove]
    rw [← hcomp, op_comp, F.map_comp, ConcreteCategory.comp_apply,
      hτ_face r₀.succ (Fin.succ_inj.ne.2 hr₀), hf_succ r₀ hr₀, Equiv.apply_symm_apply]
    exact (yonedaEquiv (horn.ι k r₀ hr₀ ≫ a)).property
  let τ' : (decPath F v₀) _⦋n + 1⦌ := ⟨τ, hτ₀⟩
  let l : (Δ[n + 1] : SSet.{u}) ⟶ decPath F v₀ := yonedaEquiv.symm τ'
  refine ⟨⟨{ l := l
             fac_left := by
               apply horn.hom_ext'
               intro r hr
               apply yonedaEquiv.injective
               apply Subtype.ext
               have h1 : (yonedaEquiv (horn.ι k r hr ≫ Λ[n + 1, k].ι ≫ l)).val =
                   F.map (SimplexCategory.δ (n := n + 1) r.succ).op τ := by
                 rw [← Category.assoc, horn.ι_ι]
                 have h2 := congrArg (fun z : (decPath F v₀) _⦋n⦌ ↦ z.val)
                   (congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm τ' r))
                 rw [Equiv.apply_symm_apply] at h2
                 exact h2.trans (by
                   change F.map (shiftHom (SimplexCategory.δ (n := n) r)).op τ = _
                   rw [shiftHom_δ])
               rw [h1, hτ_face r.succ (Fin.succ_inj.ne.2 hr), hf_succ r hr, Equiv.apply_symm_apply]
             fac_right := by
               apply yonedaEquiv.injective
               rw [yonedaEquiv_comp]
               have hl : yonedaEquiv l = τ' := Equiv.apply_symm_apply yonedaEquiv τ'
               rw [hl]
               change F.map (SimplexCategory.δ (n := n + 1) 0).op τ = yonedaEquiv b
               rw [hτ_face 0 (Fin.succ_ne_zero k).symm, hf_zero] }⟩⟩

/-- If `p : E ⟶ B` is a Kan fibration and a weak equivalence, then for every vertex `b : B _⦋0⦌`,
the fiber `fiber p b` has weakly contractible realization (`WeakEquivalence (fiber p b ⟶ Δ[0])`). -/
private lemma weakEquivalence_fiber_to_stdSimplex_zero {E B : SSet.{u}} (p : E ⟶ B)
    [Fibration p] [WeakEquivalence p] (b : B _⦋0⦌) :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from (fiber p b : SSet.{u})) := by
  have hserre : TauCeti.TopCat.serreFibrations (toTop.map p) :=
    mem_serreFibrations_toTop_of_fibration p
  have hwhe : (toTop.map p).hom.IsWeakHomotopyEquivalence :=
    (modelCategoryQuillen.weakEquivalence_iff p).1 inferInstance
  obtain ⟨hne, hsub⟩ :=
    ((TauCeti.TopCat.isWeakHomotopyEquivalence_iff_of_mem_serreFibrations hserre).1 hwhe)
      (toTopPoint b)
  let e : |(fiber p b : SSet.{u})| ≃ₜ (toTop.map p).fiber (toTopPoint b) :=
    toTopFiberHomeomorph p b
  have hne' : Nonempty |(fiber p b : SSet.{u})| := ⟨e.symm hne.some⟩
  have hpc0 : PathConnectedSpace |(Δ[0] : SSet.{u})| := inferInstance
  rw [modelCategoryQuillen.weakEquivalence_iff]
  refine ⟨fun y ↦ ⟨hne'.some, hpc0.joined _ y⟩, fun n x ↦ ?_⟩
  · have hsub_dom : Subsingleton (HomotopyGroup (Fin n) |(fiber p b : SSet.{u})| x) := by
      have hbij : Function.Bijective
          (HomotopyGroup.map (N := Fin n) e.toHomotopyEquiv.toFun (rfl : e x = e x)) :=
        e.toHomotopyEquiv.isWeakHomotopyEquivalence.bijective n x
      have _ := hsub (e x) n
      exact hbij.1.subsingleton
    have hsub_cod : Subsingleton (HomotopyGroup (Fin n) |(Δ[0] : SSet.{u})|
        (toTop.map (stdSimplex.isTerminalObj₀.from (fiber p b : SSet.{u})) x)) := by
      let c : C(|(Δ[0] : SSet.{u})|, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
      have hc : c.IsWeakHomotopyEquivalence :=
        ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace c
      have hbij := hc.bijective n
        (toTop.map (stdSimplex.isTerminalObj₀.from (fiber p b : SSet.{u})) x)
      have hsub_unit : Subsingleton (HomotopyGroup (Fin n) PUnit.{u + 1} PUnit.unit) := by
        refine ⟨fun a b ↦ ?_⟩
        induction a using Quotient.ind with | _ g₁ =>
        induction b using Quotient.ind with | _ g₂ =>
        apply Quotient.sound
        have heq : g₁ = g₂ := by ext t
        exact heq ▸ ContinuousMap.HomotopicRel.refl _
      exact hbij.1.subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦
      ⟨Quotient.mk _ (GenLoop.const), Subsingleton.elim _ _⟩⟩

/-- Auxiliary rel-boundary homotopy step: given `ω : F _⦋n + 2⦌` in a minimal Kan complex `F`
whose faces `d_j ω` (`j ∉ {r + 1, r + 2}`) are constant at `v₀`, and whose faces `d_{r + 1} ω`,
`d_{r + 2} ω` have boundaries constant at `v₀`, we have `d_{r + 1} ω = d_{r + 2} ω`. -/
private lemma eq_faces_of_simplex_const_others {F : SSet.{u}} [IsMinimalKanComplex F]
    (v₀ : F _⦋0⦌) {n : ℕ} (r : Fin (n + 1)) (ω : F _⦋n + 2⦌)
    (hothers : ∀ j : Fin (n + 3), j ≠ r.succ.castSucc → j ≠ r.succ.succ →
      F.map (SimplexCategory.δ (n := n + 1) j).op ω = F.map (⦋n + 1⦌.const ⦋0⦌ 0).op v₀)
    (hbd : ∀ (x : F _⦋n + 1⦌),
      (x = F.map (SimplexCategory.δ (n := n + 1) r.succ.castSucc).op ω ∨
        x = F.map (SimplexCategory.δ (n := n + 1) r.succ.succ).op ω) →
      ∀ j : Fin (n + 2),
        F.map (SimplexCategory.δ (n := n) j).op x = F.map (⦋n⦌.const ⦋0⦌ 0).op v₀) :
    F.map (SimplexCategory.δ (n := n + 1) r.succ.succ).op ω =
      F.map (SimplexCategory.δ (n := n + 1) r.succ.castSucc).op ω := by
  let σ : Δ[n + 1] ⟶ F :=
    yonedaEquiv.symm (F.map (SimplexCategory.δ (n := n + 1) r.succ.succ).op ω)
  let τ : Δ[n + 1] ⟶ F :=
    yonedaEquiv.symm (F.map (SimplexCategory.δ (n := n + 1) r.succ.castSucc).op ω)
  let ψVal (i : Fin (n + 2)) (t : Fin 2) : Fin (n + 3) :=
    if i.val < r.val + 1 then i.castSucc
    else if i.val = r.val + 1 then (if t = 0 then r.succ.castSucc else r.succ.succ)
    else i.succ
  have hψ_mono : ∀ {i₁ i₂ : Fin (n + 2)} {t₁ t₂ : Fin 2},
      i₁ ≤ i₂ → t₁ ≤ t₂ → ψVal i₁ t₁ ≤ ψVal i₂ t₂ := by
    intro i₁ i₂ t₁ t₂ hi ht
    change (ψVal i₁ t₁).val ≤ (ψVal i₂ t₂).val
    have hi' : i₁.val ≤ i₂.val := hi
    have ht' : t₁.val ≤ t₂.val := ht
    dsimp only [ψVal]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hψ_zero : ∀ i : Fin (n + 2), ψVal i 0 = r.succ.succ.succAbove i := by
    intro i
    have hr : r.val < n + 1 := r.isLt
    have hi : i.val < n + 2 := i.isLt
    apply Fin.ext
    dsimp only [ψVal, Fin.succAbove]
    simp only [↓reduceIte]
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hψ_one : ∀ i : Fin (n + 2), ψVal i 1 = r.succ.castSucc.succAbove i := by
    intro i
    have hr : r.val < n + 1 := r.isLt
    have hi : i.val < n + 2 := i.isLt
    apply Fin.ext
    dsimp only [ψVal, Fin.succAbove]
    simp only [one_ne_zero, ↓reduceIte]
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  let H : Δ[n + 1] ⊗ Δ[1] ⟶ F :=
    { app := fun Δ ↦ TypeCat.ofHom fun p ↦
        let φ : Δ.unop ⟶ ⦋n + 2⦌ := SimplexCategory.Hom.mk
          ⟨fun a ↦ ψVal ((stdSimplex.objEquiv p.1).toOrderHom a)
              ((stdSimplex.objEquiv p.2).toOrderHom a),
            fun a b hab ↦ hψ_mono ((stdSimplex.objEquiv p.1).toOrderHom.monotone hab)
              ((stdSimplex.objEquiv p.2).toOrderHom.monotone hab)⟩
        F.map φ.op ω
      naturality := fun Δ Δ' f ↦ by
        ext ⟨p₁, p₂⟩
        change F.map _ ω = F.map f (F.map _ ω)
        rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← f.op_unop, ← op_comp]
        exact congrArg (fun g : Δ'.unop ⟶ ⦋n + 2⦌ ↦ F.map g.op ω) (by ext a; rfl) }
  have hH₀ : ι₀ ≫ H = σ := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change F.map _ ω = F.map (SimplexCategory.δ (n := n + 1) r.succ.succ).op ω
    exact congrArg (fun g : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ ↦ F.map g.op ω)
      (by ext i; exact congrArg Fin.val (hψ_zero i))
  have hH₁ : ι₁ ≫ H = τ := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change F.map _ ω = F.map (SimplexCategory.δ (n := n + 1) r.succ.castSucc).op ω
    exact congrArg (fun g : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ ↦ F.map g.op ω)
      (by ext i; exact congrArg Fin.val (hψ_one i))
  have hconst_face : ∀ {Δ : SimplexCategory} (γ : Δ ⟶ ⦋n + 1⦌)
      (hmiss : ∃ j : Fin (n + 2), j ∉ Set.range γ.toOrderHom) (x : F _⦋n + 1⦌),
      (x = F.map (SimplexCategory.δ (n := n + 1) r.succ.castSucc).op ω ∨
        x = F.map (SimplexCategory.δ (n := n + 1) r.succ.succ).op ω) →
      F.map γ.op x = F.map (Δ.const ⦋0⦌ 0).op v₀ := by
    intro Δ γ ⟨j, hj⟩ x hx
    obtain ⟨γ', hγ'⟩ := exists_comp_δ_of_notMem_range γ j hj
    rw [hγ', op_comp, F.map_comp, ConcreteCategory.comp_apply, hbd x hx j,
      ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
    have hc : γ' ≫ ⦋n⦌.const ⦋0⦌ 0 = Δ.const ⦋0⦌ 0 := by
      ext i
      have h1 : ((γ' ≫ ⦋n⦌.const ⦋0⦌ 0).toOrderHom i).val < 1 :=
        ((γ' ≫ ⦋n⦌.const ⦋0⦌ 0).toOrderHom i).isLt
      have h2 : ((Δ.const ⦋0⦌ 0).toOrderHom i).val < 1 := ((Δ.const ⦋0⦌ 0).toOrderHom i).isLt
      omega
    rw [hc]
  have hbd_eq : ∂Δ[n + 1].ι ≫ σ = ∂Δ[n + 1].ι ≫ τ := by
    apply NatTrans.ext
    funext Δ
    ext x
    rcases x with ⟨u, hu⟩
    have hu' : u ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋Δ.unop.len⦌) := hu
    rw [mem_boundary_iff_notMem_range] at hu'
    change F.map (stdSimplex.objEquiv u).op
        (F.map (SimplexCategory.δ (n := n + 1) r.succ.succ).op ω) =
      F.map (stdSimplex.objEquiv u).op
        (F.map (SimplexCategory.δ (n := n + 1) r.succ.castSucc).op ω)
    rw [hconst_face _ hu' _ (Or.inr rfl), hconst_face _ hu' _ (Or.inl rfl)]
  have hrel : ∂Δ[n + 1].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n + 1].ι ≫ σ := by
    apply NatTrans.ext
    funext Δ
    ext x
    rcases x with ⟨⟨u, hu⟩, β⟩
    have hu' : u ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋Δ.unop.len⦌) := hu
    rw [mem_boundary_iff_notMem_range] at hu'
    obtain ⟨j, hj⟩ := hu'
    let φ : Δ.unop ⟶ ⦋n + 2⦌ := SimplexCategory.Hom.mk
      ⟨fun a ↦ ψVal ((stdSimplex.objEquiv u).toOrderHom a)
          ((stdSimplex.objEquiv β).toOrderHom a),
        fun a b hab ↦ hψ_mono ((stdSimplex.objEquiv u).toOrderHom.monotone hab)
          ((stdSimplex.objEquiv β).toOrderHom.monotone hab)⟩
    have hrhs : ((fst _ _ ≫ ∂Δ[n + 1].ι ≫ σ).app Δ (⟨u, hu⟩, β)) =
        F.map (Δ.unop.const ⦋0⦌ 0).op v₀ :=
      hconst_face (stdSimplex.objEquiv u) ⟨j, hj⟩ _ (Or.inr rfl)
    change F.map φ.op ω = ((fst _ _ ≫ ∂Δ[n + 1].ι ≫ σ).app Δ (⟨u, hu⟩, β))
    rw [hrhs]
    by_cases hjr : j.val = r.val + 1
    · have hφ_eq : φ = stdSimplex.objEquiv u ≫ SimplexCategory.δ (n := n + 1) r.succ.castSucc := by
        ext a
        have hne : (stdSimplex.objEquiv u).toOrderHom a ≠ j := fun h ↦ hj ⟨a, h⟩
        have hne' : ((stdSimplex.objEquiv u).toOrderHom a).val ≠ r.val + 1 := by
          intro heq; exact hne (Fin.ext (heq.trans hjr.symm))
        change (ψVal ((stdSimplex.objEquiv u).toOrderHom a)
            ((stdSimplex.objEquiv β).toOrderHom a)).val =
          (r.succ.castSucc.succAbove ((stdSimplex.objEquiv u).toOrderHom a)).val
        dsimp only [ψVal, Fin.succAbove]
        split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
      rw [hφ_eq, op_comp, F.map_comp, ConcreteCategory.comp_apply]
      exact hconst_face (stdSimplex.objEquiv u) ⟨j, hj⟩ _ (Or.inl rfl)
    · let j' : Fin (n + 3) := if j.val < r.val + 1 then j.castSucc else j.succ
      have hj'1 : j' ≠ r.succ.castSucc := by
        intro h; have hv := congrArg Fin.val h
        dsimp only [j'] at hv
        split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
      have hj'2 : j' ≠ r.succ.succ := by
        intro h; have hv := congrArg Fin.val h
        dsimp only [j'] at hv
        split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
      have hj'_not : j' ∉ Set.range φ.toOrderHom := by
        rintro ⟨a, ha⟩
        have hne : (stdSimplex.objEquiv u).toOrderHom a ≠ j := fun h ↦ hj ⟨a, h⟩
        have hv := congrArg Fin.val ha
        change (ψVal ((stdSimplex.objEquiv u).toOrderHom a)
            ((stdSimplex.objEquiv β).toOrderHom a)).val = j'.val at hv
        dsimp only [ψVal, j'] at hv
        split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
      obtain ⟨φ', hφ'⟩ := exists_comp_δ_of_notMem_range φ j' hj'_not
      rw [hφ', op_comp, F.map_comp, ConcreteCategory.comp_apply, hothers j' hj'1 hj'2,
        ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
      have hc : φ' ≫ ⦋n + 1⦌.const ⦋0⦌ 0 = Δ.unop.const ⦋0⦌ 0 := by
        ext a
        have h1 : ((φ' ≫ ⦋n + 1⦌.const ⦋0⦌ 0).toOrderHom a).val < 1 :=
          ((φ' ≫ ⦋n + 1⦌.const ⦋0⦌ 0).toOrderHom a).isLt
        have h2 : ((Δ.unop.const ⦋0⦌ 0).toOrderHom a).val < 1 :=
          ((Δ.unop.const ⦋0⦌ 0).toOrderHom a).isLt
        omega
      rw [hc]
  have hστ : σ = τ := IsMinimalKanComplex.eq_of_relBoundary_homotopy hbd_eq H hH₀ hH₁ hrel
  exact yonedaEquiv.symm.injective hστ

/-- Helper for the inductive step of `unique_simplex_of_isMinimalKanComplex_weakEquivalence`:
given a deformation retraction `M ⊆ fiber (decPathProj F v₀) v₀` with `M _⦋k⦌` unique for `k ≤ m`
and `F _⦋k⦌` unique for `k ≤ m`, every `(m + 1)`-simplex of `F` equals the image of `M`'s unique
`m`-simplex. -/
private lemma eq_of_minimal_loop_sdr {F : SSet.{u}} [IsMinimalKanComplex F]
    (v₀ : F _⦋0⦌) {m : ℕ}
    (hF_eq : ∀ {k : ℕ}, k ≤ m → ∀ x : F _⦋k⦌, x = F.map (⦋k⦌.const ⦋0⦌ 0).op v₀)
    {M : (fiber (decPathProj F v₀) v₀ : SSet.{u}).Subcomplex}
    (r : (fiber (decPathProj F v₀) v₀ : SSet.{u}) ⟶ M)
    (H : (fiber (decPathProj F v₀) v₀ : SSet.{u}) ⊗ Δ[1] ⟶
      (fiber (decPathProj F v₀) v₀ : SSet.{u}))
    (hH₀ : ι₀ ≫ H = 𝟙 _) (hH₁ : ι₁ ≫ H = r ≫ M.ι) (hHM : M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι)
    (hUM : ∀ k ≤ m, Nonempty (Unique ((M : SSet.{u}) _⦋k⦌)))
    (w_m : (M : SSet.{u}) _⦋m⦌) (σ : F _⦋m + 1⦌) :
    σ = ((M.ι.app (op ⦋m⦌) w_m).val : (decPath F v₀) _⦋m⦌).val := by
  let P := decPath F v₀
  let p : P ⟶ F := decPathProj F v₀
  let Ω : SSet.{u} := (fiber p v₀ : SSet.{u})
  let degen (k : ℕ) : F _⦋k⦌ := F.map (⦋k⦌.const ⦋0⦌ 0).op v₀
  have hdegen0 : degen 0 = v₀ := by
    have hid : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
    change F.map (⦋0⦌.const ⦋0⦌ 0).op v₀ = v₀
    rw [hid, op_id, F.map_id]; rfl
  obtain ⟨hUM_m⟩ := hUM m le_rfl
  let w₀_F : F _⦋m + 1⦌ := ((M.ι.app (op ⦋m⦌) w_m).val : P _⦋m⦌).val
  have hw₀_degen : 0 < m → w₀_F = degen (m + 1) := by
    intro hm
    obtain ⟨hUM_0⟩ := hUM 0 (Nat.zero_le m)
    let w0 : (M : SSet.{u}) _⦋0⦌ := hUM_0.default
    let w0_P : P _⦋0⦌ := (M.ι.app (op ⦋0⦌) w0).val
    have hw0_eq : w0_P.val = degen 1 := hF_eq hm _
    have hwm_eq : w_m = (M : SSet.{u}).map (⦋m⦌.const ⦋0⦌ 0).op w0 :=
      let _ : Unique ((M : SSet.{u}) _⦋m⦌) := hUM_m; Subsingleton.elim _ _
    have hnat := ConcreteCategory.congr_hom (M.ι.naturality (⦋m⦌.const ⦋0⦌ 0).op) w0
    have hval : w₀_F = F.map (shiftHom (⦋m⦌.const ⦋0⦌ 0)).op w0_P.val := by
      dsimp only [w₀_F]
      rw [hwm_eq]
      exact congrArg (fun z : Ω _⦋m⦌ ↦ (z.val : P _⦋m⦌).val) hnat
    rw [hval, hw0_eq]
    dsimp only [degen]
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
    have hc : shiftHom (⦋m⦌.const ⦋0⦌ 0) ≫ ⦋1⦌.const ⦋0⦌ 0 = ⦋m + 1⦌.const ⦋0⦌ 0 := by
      ext i
      have h1 : ((shiftHom (⦋m⦌.const ⦋0⦌ 0) ≫ ⦋1⦌.const ⦋0⦌ 0).toOrderHom i).val < 1 :=
        ((shiftHom (⦋m⦌.const ⦋0⦌ 0) ≫ ⦋1⦌.const ⦋0⦌ 0).toOrderHom i).isLt
      have h2 : ((⦋m + 1⦌.const ⦋0⦌ 0).toOrderHom i).val < 1 :=
        ((⦋m + 1⦌.const ⦋0⦌ 0).toOrderHom i).isLt
      omega
    rw [hc]
  have hσ_mem_P : F.map (⦋0⦌.const ⦋m + 1⦌ 0).op σ = v₀ :=
    (hF_eq (Nat.zero_le m) _).trans hdegen0
  let σ_P : P _⦋m⦌ := ⟨σ, hσ_mem_P⟩
  have hσ_mem_Ω : σ_P ∈ (fiber p v₀).obj (op ⦋m⦌) := by
    rw [mem_fiber_iff]
    exact hF_eq le_rfl _
  let σ_Ω : Ω _⦋m⦌ := ⟨σ_P, hσ_mem_Ω⟩
  let K : Δ[m] ⊗ Δ[1] ⟶ Ω := (yonedaEquiv.symm σ_Ω ▷ Δ[1]) ≫ H
  let γ (t : Fin (m + 2)) : (Δ[m] ⊗ Δ[1]) _⦋m⦌ :=
    (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌),
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦ if i.val < t.val then 0 else 1, by
          intro a b hab
          change (if a.val < t.val then (0 : Fin 2) else 1) ≤
            (if b.val < t.val then (0 : Fin 2) else 1)
          have hab' : a.val ≤ b.val := hab
          split_ifs
          · exact le_rfl
          · exact Fin.zero_le _
          · omega
          · exact le_rfl⟩))
  let α (t : Fin (m + 2)) : F _⦋m + 1⦌ := ((K.app (op ⦋m⦌) (γ t)).val : P _⦋m⦌).val
  have hα_last : α (Fin.last (m + 1)) = σ := by
    have hγ : γ (Fin.last (m + 1)) = ι₀.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) := by
      apply Prod.ext
      · rfl
      · apply stdSimplex.objEquiv.injective
        ext i
        change (if i.val < m + 1 then (0 : Fin 2) else 1).val = 0
        simp [i.isLt]
    dsimp only [α]
    rw [hγ]
    have hK0 : ι₀ ≫ K = yonedaEquiv.symm σ_Ω := by
      dsimp only [K]
      rw [ι₀_comp_assoc, hH₀, Category.comp_id]
    have hye : yonedaEquiv (ι₀ ≫ K) = σ_Ω := by
      rw [hK0, Equiv.apply_symm_apply]
    exact congrArg (fun z : Ω _⦋m⦌ ↦ (z.val : P _⦋m⦌).val) hye
  have hα_zero : α 0 = w₀_F := by
    have hγ : γ 0 = ι₁.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) := by
      apply Prod.ext
      · rfl
      · apply stdSimplex.objEquiv.injective
        ext i
        change (if i.val < 0 then (0 : Fin 2) else 1).val = 1
        simp
    dsimp only [α]
    rw [hγ]
    have hK1 : ι₁ ≫ K = yonedaEquiv.symm σ_Ω ≫ r ≫ M.ι := by
      dsimp only [K]
      rw [ι₁_comp_assoc, hH₁]
    have hye : yonedaEquiv (ι₁ ≫ K) = (r ≫ M.ι).app (op ⦋m⦌) σ_Ω := by
      rw [hK1, yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hr_eq : r.app (op ⦋m⦌) σ_Ω = w_m :=
      let _ : Unique ((M : SSet.{u}) _⦋m⦌) := hUM_m; Subsingleton.elim _ _
    have hval := congrArg (fun z : Ω _⦋m⦌ ↦ (z.val : P _⦋m⦌).val) hye
    change ((yonedaEquiv (ι₁ ≫ K)).val : P _⦋m⦌).val = w₀_F
    rw [hval]
    change ((M.ι.app (op ⦋m⦌) (r.app (op ⦋m⦌) σ_Ω)).val : P _⦋m⦌).val = w₀_F
    rw [hr_eq]
  have hstep : ∀ s : Fin (m + 1), α s.succ = α s.castSucc := by
    intro s
    let τ_s : (Δ[m] ⊗ Δ[1]) _⦋m + 1⦌ :=
      (stdSimplex.objEquiv.symm (SimplexCategory.σ (n := m) s),
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if i.val ≤ s.val then 0 else 1, by
            intro a b hab
            change (if a.val ≤ s.val then (0 : Fin 2) else 1) ≤
              (if b.val ≤ s.val then (0 : Fin 2) else 1)
            have hab' : a.val ≤ b.val := hab
            split_ifs
            · exact le_rfl
            · exact Fin.zero_le _
            · omega
            · exact le_rfl⟩))
    let ω_P : P _⦋m + 1⦌ := (K.app (op ⦋m + 1⦌) τ_s).val
    let ω : F _⦋m + 2⦌ := ω_P.val
    have hface_castSucc : F.map (SimplexCategory.δ (n := m + 1) s.succ.castSucc).op ω =
        α s.castSucc := by
      have h1 : (Δ[m] ⊗ Δ[1]).map (SimplexCategory.δ (n := m) s.castSucc).op τ_s =
          γ s.castSucc := by
        apply Prod.ext
        · apply stdSimplex.objEquiv.injective
          exact SimplexCategory.δ_comp_σ_self
        · apply stdSimplex.objEquiv.injective
          ext i
          change (if (s.castSucc.succAbove i).val ≤ s.val then (0 : Fin 2) else 1).val =
            (if i.val < s.val then (0 : Fin 2) else 1).val
          dsimp only [Fin.succAbove]
          split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
      have hnat := congrArg (fun z : Ω _⦋m⦌ ↦ (z.val : P _⦋m⦌).val)
        (ConcreteCategory.congr_hom (K.naturality (SimplexCategory.δ (n := m) s.castSucc).op) τ_s)
      simp only [ConcreteCategory.comp_apply] at hnat
      rw [h1] at hnat
      change F.map (SimplexCategory.δ (n := m + 1) s.succ.castSucc).op ω =
        ((K.app (op ⦋m⦌) (γ s.castSucc)).val : P _⦋m⦌).val
      rw [hnat]
      change F.map (SimplexCategory.δ (n := m + 1) s.succ.castSucc).op ω =
        F.map (shiftHom (SimplexCategory.δ (n := m) s.castSucc)).op ω
      rw [shiftHom_δ]
      rfl
    have hface_succ : F.map (SimplexCategory.δ (n := m + 1) s.succ.succ).op ω = α s.succ := by
      have h1 : (Δ[m] ⊗ Δ[1]).map (SimplexCategory.δ (n := m) s.succ).op τ_s = γ s.succ := by
        apply Prod.ext
        · apply stdSimplex.objEquiv.injective
          exact SimplexCategory.δ_comp_σ_succ
        · apply stdSimplex.objEquiv.injective
          ext i
          change (if (s.succ.succAbove i).val ≤ s.val then (0 : Fin 2) else 1).val =
            (if i.val < s.val + 1 then (0 : Fin 2) else 1).val
          dsimp only [Fin.succAbove]
          split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
      have hnat := congrArg (fun z : Ω _⦋m⦌ ↦ (z.val : P _⦋m⦌).val)
        (ConcreteCategory.congr_hom (K.naturality (SimplexCategory.δ (n := m) s.succ).op) τ_s)
      simp only [ConcreteCategory.comp_apply] at hnat
      rw [h1] at hnat
      change F.map (SimplexCategory.δ (n := m + 1) s.succ.succ).op ω =
        ((K.app (op ⦋m⦌) (γ s.succ)).val : P _⦋m⦌).val
      rw [hnat]
      change F.map (SimplexCategory.δ (n := m + 1) s.succ.succ).op ω =
        F.map (shiftHom (SimplexCategory.δ (n := m) s.succ)).op ω
      rw [shiftHom_δ]
    rw [← hface_succ, ← hface_castSucc]
    refine eq_faces_of_simplex_const_others v₀ s ω ?_ ?_
    · intro j hj1 hj2
      refine Fin.cases ?_ (fun t ht1 ht2 ↦ ?_) j hj1 hj2
      · intro _ _
        have hmem := (K.app (op ⦋m + 1⦌) τ_s).property
        rw [mem_fiber_iff] at hmem
        exact hmem
      · have hm_pos : 0 < m := by
          by_contra hm0
          have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
          subst hm'
          fin_cases s; fin_cases t <;> simp_all
        have hnsurj : ¬ Function.Surjective
            (SimplexCategory.δ (n := m) t ≫ SimplexCategory.σ (n := m) s).toOrderHom := by
          intro hsurj
          have ht1' : t.val ≠ s.val := fun h ↦ ht1 (Fin.ext (by simp [h]))
          have ht2' : t.val ≠ s.val + 1 := fun h ↦ ht2 (Fin.ext (by simp [h]))
          have hs_lt : s.val < m + 1 := s.isLt
          have ht_lt : t.val < m + 2 := t.isLt
          let q : Fin (m + 1) :=
            if h : t.val < s.val then ⟨t.val, by omega⟩
            else ⟨t.val - 1, by omega⟩
          obtain ⟨i, hi⟩ := hsurj q
          have hi_lt : i.val < m + 1 := i.isLt
          have hδ : (t.succAbove i).val = if i.val < t.val then i.val else i.val + 1 := by
            dsimp only [Fin.succAbove]
            by_cases h : i.castSucc < t
            · have hlt : i.val < t.val := by simpa [Fin.lt_def] using h
              simp only [h, hlt, ↓reduceIte, Fin.val_castSucc]
            · have hge : ¬ i.val < t.val := by simpa [Fin.lt_def] using h
              simp only [h, hge, ↓reduceIte, Fin.val_succ]
          have hσ : ∀ x : Fin (m + 2),
              (s.predAbove x).val = if x.val ≤ s.val then x.val else x.val - 1 := by
            intro x
            dsimp only [Fin.predAbove]
            by_cases h : s.castSucc < x
            · have hgt : ¬ x.val ≤ s.val := by
                have hlt : s.val < x.val := by simpa [Fin.lt_def] using h
                omega
              simp only [h, hgt, ↓reduceDIte, ↓reduceIte, Fin.val_pred]
            · have hle : x.val ≤ s.val := by
                have hge : ¬ s.val < x.val := by simpa [Fin.lt_def] using h
                omega
              simp only [h, hle, ↓reduceDIte, ↓reduceIte]
              rfl
          have hq : q.val = if t.val < s.val then t.val else t.val - 1 := by
            dsimp only [q]
            split_ifs <;> rfl
          have hv := congrArg Fin.val hi
          change (s.predAbove (t.succAbove i)).val = q.val at hv
          rw [hσ, hδ, hq] at hv
          split_ifs at hv <;> omega
        have hex : ∃ u : Fin (m + 1), u ∉ Set.range
            (SimplexCategory.δ (n := m) t ≫ SimplexCategory.σ (n := m) s).toOrderHom := by
          by_contra h; push Not at h; exact hnsurj h
        obtain ⟨u, hu⟩ := hex
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
        obtain ⟨φ', hφ'⟩ := exists_comp_δ_of_notMem_range
          (SimplexCategory.δ (n := m' + 1) t ≫ SimplexCategory.σ (n := m' + 1) s) u hu
        have hsub_Ω : Subsingleton (Ω _⦋m'⦌) := ⟨fun a b ↦
          Subtype.ext (Subtype.ext (by
            have h1 := hF_eq le_rfl (a.val : P _⦋m'⦌).val
            have h2 := hF_eq le_rfl (b.val : P _⦋m'⦌).val
            exact h1.trans h2.symm))⟩
        obtain ⟨hUM_m'⟩ := hUM m' (Nat.le_succ m')
        let zM : (M : SSet.{u}) _⦋m'⦌ := hUM_m'.default
        have hdu_in_M : Ω.map (SimplexCategory.δ (n := m') u).op σ_Ω =
            M.ι.app (op ⦋m'⦌) zM := @Subsingleton.elim _ hsub_Ω _ _
        have hnat := congrArg (fun z : Ω _⦋m' + 1⦌ ↦ (z.val : P _⦋m' + 1⦌).val)
          (ConcreteCategory.congr_hom (K.naturality (SimplexCategory.δ (n := m' + 1) t).op) τ_s)
        simp only [ConcreteCategory.comp_apply] at hnat
        have hK_eq : K.app (op ⦋m' + 1⦌)
            ((Δ[m' + 1] ⊗ Δ[1]).map (SimplexCategory.δ (n := m' + 1) t).op τ_s) =
            M.ι.app (op ⦋m' + 1⦌) ((M : SSet.{u}).map φ'.op zM) := by
          let β' : Δ[1] _⦋m' + 1⦌ :=
            ((Δ[m' + 1] ⊗ Δ[1]).map (SimplexCategory.δ (n := m' + 1) t).op τ_s).2
          change H.app (op ⦋m' + 1⦌)
            (Ω.map (SimplexCategory.δ (n := m' + 1) t ≫ SimplexCategory.σ (n := m' + 1) s).op
              σ_Ω, β') = _
          rw [hφ', op_comp, Ω.map_comp, ConcreteCategory.comp_apply, hdu_in_M]
          have hnatM := ConcreteCategory.congr_hom (M.ι.naturality φ'.op) zM
          simp only [ConcreteCategory.comp_apply] at hnatM
          rw [← hnatM]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hHM (op ⦋m' + 1⦌))
            (((M : SSet.{u}).map φ'.op zM, β') : ((M : SSet.{u}) ⊗ Δ[1]) _⦋m' + 1⦌)
        have hM_unique : (M : SSet.{u}).map φ'.op zM = w_m :=
          let _ : Unique ((M : SSet.{u}) _⦋m' + 1⦌) := hUM_m; Subsingleton.elim _ _
        have hface_eq : F.map (SimplexCategory.δ (n := m' + 2) t.succ).op ω = w₀_F := by
          rw [← shiftHom_δ]
          change ((Ω.map (SimplexCategory.δ (n := m' + 1) t).op
            (K.app (op ⦋m' + 2⦌) τ_s)).val : P _⦋m' + 1⦌).val = w₀_F
          rw [← hnat, hK_eq, hM_unique]
        rw [hface_eq, hw₀_degen (Nat.succ_pos m')]
    · intro x _ j
      exact hF_eq le_rfl _
  have hchain : ∀ k (hk : k ≤ m + 1), α ⟨k, Nat.lt_succ_of_le hk⟩ = α 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro hk
      exact (hstep ⟨k, hk⟩).trans (ihk (Nat.le_of_succ_le hk))
  change σ = w₀_F
  rw [← hα_last, ← hα_zero]
  exact hchain (m + 1) le_rfl

/-- Every minimal Kan complex whose geometric realization is weakly contractible has a unique
`n`-simplex for every `n : ℕ`. -/
private lemma unique_simplex_of_isMinimalKanComplex_weakEquivalence :
    ∀ (n : ℕ) (F : SSet.{u}) [IsMinimalKanComplex F],
      WeakEquivalence (stdSimplex.isTerminalObj₀.from F) →
      Nonempty (Unique (F _⦋n⦌)) := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  intro F _ hF
  cases n with
  | zero =>
    have hbij_to : Function.Bijective (mapπ₀ (stdSimplex.isTerminalObj₀.from F)) :=
      bijective_mapπ₀_of_weakEquivalence (stdSimplex.isTerminalObj₀.from F)
    have hbij_mk : Function.Bijective (π₀.mk : F _⦋0⦌ → π₀ F) := bijective_π₀_mk
    let hUπ : Unique (π₀ (Δ[0] : SSet.{u})) :=
      { default := π₀.mk (stdSimplex.obj₀Equiv.symm 0)
        uniq := fun c ↦ by
          induction c using π₀.rec with | mk x =>
          congr 1
          exact stdSimplex.objEquiv.injective (by
            ext i
            have h1 : ((stdSimplex.objEquiv x).toOrderHom i).val < 1 :=
              ((stdSimplex.objEquiv x).toOrderHom i).isLt
            have h2 : ((stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm 0)).toOrderHom i).val < 1 :=
              ((stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm 0)).toOrderHom i).isLt
            omega) }
    let e : F _⦋0⦌ ≃ π₀ (Δ[0] : SSet.{u}) :=
      (Equiv.ofBijective _ hbij_mk).trans (Equiv.ofBijective _ hbij_to)
    exact ⟨@Equiv.unique _ _ hUπ e⟩
  | succ m =>
    have huniq_le : ∀ k ≤ m, Nonempty (Unique (F _⦋k⦌)) := fun k hk ↦
      ih k (Nat.lt_succ_of_le hk) F hF
    obtain ⟨hU0⟩ := huniq_le 0 (Nat.zero_le m)
    let v₀ : F _⦋0⦌ := hU0.default
    have hF_eq : ∀ {k : ℕ} (hk : k ≤ m) (x : F _⦋k⦌), x = F.map (⦋k⦌.const ⦋0⦌ 0).op v₀ := by
      intro k hk x
      obtain ⟨hUk⟩ := huniq_le k hk
      let _ : Unique (F _⦋k⦌) := hUk
      exact Subsingleton.elim _ _
    let P := decPath F v₀
    let p : P ⟶ F := decPathProj F v₀
    have _ : Fibration p := fibration_decPathProj F v₀
    have hP_we : WeakEquivalence (stdSimplex.isTerminalObj₀.from P) :=
      weakEquivalence_decPath F v₀
    have hp_we : WeakEquivalence p := by
      have hcomp : p ≫ stdSimplex.isTerminalObj₀.from F = stdSimplex.isTerminalObj₀.from P :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have hP_mem : weakEquivalences SSet.{u} (stdSimplex.isTerminalObj₀.from P) :=
        (HomotopicalAlgebra.weakEquivalence_iff _).1 hP_we
      have hF_mem : weakEquivalences SSet.{u} (stdSimplex.isTerminalObj₀.from F) :=
        (HomotopicalAlgebra.weakEquivalence_iff _).1 hF
      exact (HomotopicalAlgebra.weakEquivalence_iff p).2
        ((weakEquivalences SSet.{u}).of_postcomp p (stdSimplex.isTerminalObj₀.from F)
          hF_mem (hcomp.symm ▸ hP_mem))
    let Ω : SSet.{u} := (fiber p v₀ : SSet.{u})
    have hΩ_we : WeakEquivalence (stdSimplex.isTerminalObj₀.from Ω) :=
      weakEquivalence_fiber_to_stdSimplex_zero p v₀
    have _ : Fibration (stdSimplex.isTerminalObj₀.from Ω) := by
      have hpb := fiber.isPullback p v₀
      have hfib_top : modelCategoryQuillen.J.rlp (stdSimplex.isTerminalObj₀.from Ω) :=
        (MorphismProperty.rlp_isStableUnderBaseChange modelCategoryQuillen.J).of_isPullback
          (by convert hpb using 1)
          ((modelCategoryQuillen.fibration_iff p).1 inferInstance)
      exact (modelCategoryQuillen.fibration_iff _).2 hfib_top
    obtain ⟨M, r, H, hMmin, hMr, _, hH₀, hH₁, hHM, _⟩ :=
      exists_minimal_subcomplex_sdr (stdSimplex.isTerminalObj₀.from Ω)
    have _ : IsMinimalKanComplex (M : SSet.{u}) :=
      (isMinimalKanComplex_iff_isMinimalFibration_to_stdSimplex_zero
        (M.ι ≫ stdSimplex.isTerminalObj₀.from Ω)).2 hMmin
    have hMi_we : WeakEquivalence M.ι := by
      let hhe : ContinuousMap.HomotopyEquiv |(M : SSet.{u})| |Ω| :=
        { toFun := (toTop.map M.ι).hom
          invFun := (toTop.map r).hom
          left_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast
            (by rw [← TopCat.hom_comp, ← toTop.map_comp, hMr, toTop.map_id]; rfl) rfl⟩
          right_inv := ⟨(Homotopy.mk' H hH₀ hH₁).toTop.symm.cast
            (by rw [← TopCat.hom_comp, ← toTop.map_comp])
            (by rw [toTop.map_id]; rfl)⟩ }
      exact (modelCategoryQuillen.weakEquivalence_iff M.ι).2 hhe.isWeakHomotopyEquivalence
    have hM_we : WeakEquivalence (stdSimplex.isTerminalObj₀.from (M : SSet.{u})) := by
      have hcomp : M.ι ≫ stdSimplex.isTerminalObj₀.from Ω =
          stdSimplex.isTerminalObj₀.from (M : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have h1 : weakEquivalences SSet.{u} M.ι := (HomotopicalAlgebra.weakEquivalence_iff _).1 hMi_we
      have h2 : weakEquivalences SSet.{u} (stdSimplex.isTerminalObj₀.from Ω) :=
        (HomotopicalAlgebra.weakEquivalence_iff _).1 hΩ_we
      rw [← hcomp]
      exact (HomotopicalAlgebra.weakEquivalence_iff _).2
        ((weakEquivalences SSet.{u}).comp_mem _ _ h1 h2)
    have hUM : ∀ k ≤ m, Nonempty (Unique ((M : SSet.{u}) _⦋k⦌)) := fun k hk ↦
      ih k (Nat.lt_succ_of_le hk) (M : SSet.{u}) hM_we
    obtain ⟨hUM_m⟩ := hUM m le_rfl
    let w_m : (M : SSet.{u}) _⦋m⦌ := hUM_m.default
    exact ⟨{ default := ((M.ι.app (op ⦋m⦌) w_m).val : P _⦋m⦌).val
             uniq := fun σ ↦ eq_of_minimal_loop_sdr v₀ hF_eq r H hH₀ hH₁ hHM hUM w_m σ }⟩

/-- **A minimal Kan complex whose geometric realization is weakly contractible is terminal**
(`F ⟶ Δ[0]` is an isomorphism). -/
theorem isIso_to_stdSimplex_zero_of_isMinimalKanComplex_weakEquivalence
    (F : SSet.{u}) [IsMinimalKanComplex F]
    [WeakEquivalence (stdSimplex.isTerminalObj₀.from F)] :
    IsIso (stdSimplex.isTerminalObj₀.from F) := by
  have _ : ∀ Δ : SimplexCategoryᵒᵖ, IsIso ((stdSimplex.isTerminalObj₀.from F).app Δ) := by
    intro Δ
    obtain ⟨hU⟩ := unique_simplex_of_isMinimalKanComplex_weakEquivalence Δ.unop.len F inferInstance
    let _ : Unique (F _⦋Δ.unop.len⦌) := hU
    rw [isIso_iff_bijective]
    refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨hU.default, ?_⟩⟩
    exact stdSimplex.objEquiv.injective (by
      ext i
      have h1 : ((stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from F).app Δ
        hU.default)).toOrderHom i).val < 1 :=
        ((stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from F).app Δ
          hU.default)).toOrderHom i).isLt
      have h2 : ((stdSimplex.objEquiv y).toOrderHom i).val < 1 :=
        ((stdSimplex.objEquiv y).toOrderHom i).isLt
      omega)
  exact NatIso.isIso_of_isIso_app (stdSimplex.isTerminalObj₀.from F)

/-! ### 3. Trivial Fibrations, Trivial Cofibrations, and the Kan–Quillen Model Structure -/

/-- **Every minimal Kan fibration that is a weak equivalence is an isomorphism.** -/
theorem isIso_of_isMinimalFibration_weakEquivalence {M B : SSet.{u}} (q : M ⟶ B)
    [IsMinimalFibration q] [WeakEquivalence q] : IsIso q := by
  have _ : ∀ Δ : SimplexCategoryᵒᵖ, IsIso (q.app Δ) := by
    intro Δ
    rw [isIso_iff_bijective]
    suffices h : ∀ x : B.obj Δ, ∃! y : M.obj Δ, q.app Δ y = x by
      refine ⟨fun y₁ y₂ heq ↦ ?_, fun x ↦ let ⟨y, hy, _⟩ := h x; ⟨y, hy⟩⟩
      obtain ⟨y, _, huniq⟩ := h (q.app Δ y₁)
      exact (huniq y₁ rfl).trans (huniq y₂ heq.symm).symm
    intro x
    let n : ℕ := Δ.unop.len
    let σ : (Δ[n] : SSet.{u}) ⟶ B := yonedaEquiv.symm x
    let pb := IsPullback.of_hasPullback q σ
    let q_σ : pullback q σ ⟶ Δ[n] := pullback.snd q σ
    have hmin_σ : IsMinimalFibration q_σ := IsMinimalFibration.of_isPullback pb
    obtain ⟨φ, hφ⟩ := trivial_minimal_fibration_over_stdSimplex q_σ hmin_σ
    let v₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplexVertexZero n
    let b₀ : B _⦋0⦌ := σ.app (op ⦋0⦌) v₀
    have hpb_fib_σ : IsPullback (fiber q_σ v₀).ι
        (stdSimplex.isTerminalObj₀.from (fiber q_σ v₀ : SSet.{u})) q_σ
        (const (X := (Δ[0] : SSet.{u})) v₀) := by
      convert fiber.isPullback q_σ v₀ using 1
    have hpb_fib_q : IsPullback (fiber q b₀).ι
        (stdSimplex.isTerminalObj₀.from (fiber q b₀ : SSet.{u})) q
        (const (X := (Δ[0] : SSet.{u})) b₀) := by
      convert fiber.isPullback q b₀ using 1
    have hpb_paste : IsPullback ((fiber q_σ v₀).ι ≫ pullback.fst q σ)
        (stdSimplex.isTerminalObj₀.from (fiber q_σ v₀ : SSet.{u})) q
        (const (X := (Δ[0] : SSet.{u})) b₀) := by
      have hv₀ : const (X := (Δ[0] : SSet.{u})) v₀ ≫ σ =
          const (X := (Δ[0] : SSet.{u})) b₀ := by
        apply yonedaEquiv.injective
        simp [b₀]
      rw [← hv₀]
      exact hpb_fib_σ.paste_horiz pb
    let e_fib : (fiber q_σ v₀ : SSet.{u}) ≅ (fiber q b₀ : SSet.{u}) :=
      IsPullback.isoPullback hpb_paste ≪≫ (IsPullback.isoPullback hpb_fib_q).symm
    have _ : IsMinimalKanComplex (fiber q b₀ : SSet.{u}) := fiber.isMinimalKanComplex q b₀
    have _ : WeakEquivalence (stdSimplex.isTerminalObj₀.from (fiber q b₀ : SSet.{u})) :=
      weakEquivalence_fiber_to_stdSimplex_zero q b₀
    have _ : IsIso (stdSimplex.isTerminalObj₀.from (fiber q b₀ : SSet.{u})) :=
      isIso_to_stdSimplex_zero_of_isMinimalKanComplex_weakEquivalence (fiber q b₀ : SSet.{u})
    have _ : IsIso (stdSimplex.isTerminalObj₀.from (fiber q_σ v₀ : SSet.{u})) := by
      have heq : stdSimplex.isTerminalObj₀.from (fiber q_σ v₀ : SSet.{u}) =
          e_fib.hom ≫ stdSimplex.isTerminalObj₀.from (fiber q b₀ : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [heq]
      infer_instance
    have _ : IsIso (snd (fiber q_σ v₀ : SSet.{u}) (Δ[n] : SSet.{u})) := by
      let iso0 : (Δ[0] : SSet.{u}) ⊗ (Δ[n] : SSet.{u}) ≅ Δ[n] :=
        { hom := snd _ _
          inv := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
          hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
            (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
          inv_hom_id := by simp }
      have h1 : snd (fiber q_σ v₀ : SSet.{u}) (Δ[n] : SSet.{u}) =
          ((MonoidalCategory.tensorRight (Δ[n] : SSet.{u})).map
            (stdSimplex.isTerminalObj₀.from (fiber q_σ v₀ : SSet.{u}))) ≫ iso0.hom := by
        simp [iso0]
      have h_iso1 : IsIso ((MonoidalCategory.tensorRight (Δ[n] : SSet.{u})).map
          (stdSimplex.isTerminalObj₀.from (fiber q_σ v₀ : SSet.{u}))) :=
        Functor.map_isIso _ _
      rw [h1]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h_iso1 iso0.isIso_hom
    have _ : IsIso q_σ := by
      have h1 : q_σ = φ.inv ≫ snd (fiber q_σ v₀ : SSet.{u}) (Δ[n] : SSet.{u}) := by
        rw [← hφ, Iso.inv_hom_id_assoc]
      rw [h1]
      infer_instance
    let y₀ : M.obj Δ := yonedaEquiv (inv q_σ ≫ pullback.fst q σ)
    refine ⟨y₀, ?_, fun y hy ↦ ?_⟩
    · have hq : (inv q_σ ≫ pullback.fst q σ) ≫ q = σ := by
        rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
      change (yonedaEquiv ((inv q_σ ≫ pullback.fst q σ) ≫ q)) = x
      rw [hq, Equiv.apply_symm_apply]
    · have hlift : yonedaEquiv.symm y ≫ q = σ := by
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hy
      let s : (Δ[n] : SSet.{u}) ⟶ pullback q σ := pullback.lift (yonedaEquiv.symm y) (𝟙 _) (by
        rw [Category.id_comp, hlift])
      have hs : s = inv q_σ := by
        rw [← cancel_mono q_σ, IsIso.inv_hom_id]
        exact pullback.lift_snd _ _ _
      have hy_eq : yonedaEquiv.symm y = inv q_σ ≫ pullback.fst q σ := by
        rw [← hs]
        exact (pullback.lift_fst _ _ _).symm
      exact yonedaEquiv.symm.injective (hy_eq.trans (Equiv.symm_apply_apply yonedaEquiv _).symm)
  exact NatIso.isIso_of_isIso_app q

namespace modelCategoryQuillen

/-- **Every trivial Kan fibration has the right lifting property with respect to all
monomorphisms.** -/
theorem rlp_monomorphisms_of_fibration_weakEquivalence {E B : SSet.{u}} (p : E ⟶ B)
    [Fibration p] [WeakEquivalence p] : (monomorphisms SSet.{u}).rlp p := by
  obtain ⟨M, r, H, hmin, hMr, hrp, hH₀, hH₁, hHM, _⟩ := exists_minimal_subcomplex_sdr p
  have hMi_anod : anodyneExtensions M.ι := anodyneExtensions_of_sdr M.ι r H hMr hH₀ hH₁ hHM
  have hMi_we : weakEquivalences SSet.{u} M.ι := weakEquivalence_of_anodyneExtensions M.ι hMi_anod
  have _ : WeakEquivalence (M.ι ≫ p) :=
    (HomotopicalAlgebra.weakEquivalence_iff _).2
      ((weakEquivalences SSet.{u}).comp_mem _ _ hMi_we
        ((HomotopicalAlgebra.weakEquivalence_iff p).1 inferInstance))
  have _ : IsIso (M.ι ≫ p) := isIso_of_isMinimalFibration_weakEquivalence (M.ι ≫ p)
  have hr_eq : r = p ≫ inv (M.ι ≫ p) := by
    rw [← cancel_mono (M.ι ≫ p), Category.assoc, IsIso.inv_hom_id, Category.comp_id, hrp]
  have _ : Fibration r := by
    rw [hr_eq]
    exact (HomotopicalAlgebra.fibration_iff _).2
      ((fibrations SSet.{u}).comp_mem _ _ (mem_fibrations p) (MorphismProperty.of_isIso _ _))
  have hr_rlp : (monomorphisms SSet.{u}).rlp r :=
    rlp_monomorphisms_of_anodyne_section hMi_anod hMr
  rw [← hrp]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hr_rlp (MorphismProperty.of_isIso _ _)

/-- The trivial fibrations of the Kan–Quillen model structure are precisely the morphisms with
the right lifting property with respect to all monomorphisms. -/
theorem trivialFibrations_eq_rlp_monomorphisms :
    trivialFibrations SSet.{u} = (monomorphisms SSet.{u}).rlp := by
  ext X Y p
  rw [mem_trivialFibrations_iff]
  constructor
  · rintro ⟨_, _⟩
    exact rlp_monomorphisms_of_fibration_weakEquivalence p
  · intro hp
    exact ⟨(rlp_monomorphisms_iff.1 hp).1, weakEquivalence_of_rlp_monomorphisms hp⟩

/-- The trivial cofibrations of the Kan–Quillen model structure are precisely the anodyne
extensions. -/
theorem trivialCofibrations_eq_anodyneExtensions :
    trivialCofibrations SSet.{u} = anodyneExtensions.{u} := by
  ext A B i
  rw [mem_trivialCofibrations_iff]
  constructor
  · rintro ⟨hc, hw⟩
    have _ : Mono i := (cofibration_iff i).1 hc
    let fac := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u}) i
    have hj_we : weakEquivalences SSet.{u} fac.i :=
      weakEquivalence_of_anodyneExtensions fac.i fac.hi
    have _ : Fibration fac.p := (fibration_iff fac.p).2 fac.hp
    have _ : WeakEquivalence fac.p :=
      (HomotopicalAlgebra.weakEquivalence_iff _).2
        ((weakEquivalences SSet.{u}).of_precomp fac.i fac.p hj_we
          (fac.fac.symm ▸ (HomotopicalAlgebra.weakEquivalence_iff _).1 hw))
    have hp_rlp : (monomorphisms SSet.{u}).rlp fac.p :=
      rlp_monomorphisms_of_fibration_weakEquivalence fac.p
    have _ : HasLiftingProperty i fac.p := hp_rlp i (monomorphisms.infer_property i)
    have sq : CommSq fac.i i fac.p (𝟙 B) := ⟨by rw [Category.comp_id, fac.fac]⟩
    have hret : RetractArrow i fac.i :=
      { i := Arrow.homMk (𝟙 A) sq.lift (by simp [sq.fac_left])
        r := Arrow.homMk (𝟙 A) fac.p (by simp [fac.fac])
        retract := by
          apply Arrow.hom_ext
          · exact Category.id_comp (𝟙 A)
          · exact sq.fac_right }
    exact anodyneExtensions.of_retract hret fac.hi
  · intro hi
    exact ⟨(cofibration_iff i).2 (anodyneExtensions_le_monomorphisms i hi),
      (HomotopicalAlgebra.weakEquivalence_iff _).2 (weakEquivalence_of_anodyneExtensions i hi)⟩

/-- **The Kan–Quillen model category structure on simplicial sets `SSet.{u}`.** -/
scoped instance instModelCategory : ModelCategory SSet.{u} where
  cm4a {A B X Y} i p _ _ _ := by
    have hi : anodyneExtensions i := by
      rw [← trivialCofibrations_eq_anodyneExtensions, mem_trivialCofibrations_iff]
      exact ⟨inferInstance, inferInstance⟩
    exact hi p (mem_fibrations p)
  cm4b {A B X Y} i p _ _ _ := by
    have hp : (monomorphisms SSet.{u}).rlp p := by
      rw [← trivialFibrations_eq_rlp_monomorphisms, mem_trivialFibrations_iff]
      exact ⟨inferInstance, inferInstance⟩
    have _ : Mono i := (cofibration_iff i).1 inferInstance
    exact hp i (monomorphisms.infer_property i)
  cm5a := by
    rw [trivialCofibrations_eq_anodyneExtensions]
    infer_instance
  cm5b := by
    rw [trivialFibrations_eq_rlp_monomorphisms, isWeakFactorizationSystem_monomorphisms.rlp]
    change MorphismProperty.HasFactorization (monomorphisms SSet.{u}) modelCategoryQuillen.I.rlp
    infer_instance

end modelCategoryQuillen

end SSet
