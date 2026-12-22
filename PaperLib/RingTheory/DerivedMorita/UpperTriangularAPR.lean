module

public import PaperLib.RingTheory.DerivedMorita.UpperTriangularProjective.Projective
public import PaperLib.RingTheory.Morita.TiltingComplex.Defs

import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Invariants
import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Morita
import PaperLib.RingTheory.DerivedMorita.UpperTriangularProjective.GrothendieckGroup
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# APR Two-Term Tilting Complex and Strictly Silting Separation over $T_2(K)$

Over every field $K$, the bounded homotopy category $K^b(\mathrm{proj}\text{-}T_2(K))$ of finitely
generated projective left modules over the upper-triangular $2 \times 2$ matrix algebra $T_2(K)$
exhibits both genuine two-term Auslander--Platzeck--Reiten (APR) tilting and the strict separation
between tilting and silting objects:

1. **Auslander--Platzeck--Reiten two-term tilting complex $T_{\mathrm{APR}} = P_2[0] \oplus C(u)$**:
   lifting `HomotopyCategory.twoTerm (upperTriangularProjIncl K)` into
   $K^b(\mathrm{proj}\text{-}T_2(K))$
   as `TauCeti.aprConeComplex K`, the biproduct `TauCeti.aprTiltingComplex K` is a tilting object
   (`TauCeti.isTilting_aprTiltingComplex`) whose cone summand has non-projective zeroth cohomology
   $P_2 / u(P_1)$ (`TauCeti.not_projective_quotient_upperTriangularProjIncl`), is not isomorphic to
   any single-degree complex $Q[0]$ (`TauCeti.isEmpty_aprTiltingComplex_iso_single`), and has
   opposite endomorphism $K$-algebra isomorphic to $T_2(K)$ (`TauCeti.aprTiltingEndOpAlgEquiv`).
2. **Strictly silting complex $S = P_1[-1] \oplus P_2[0]$**:
   `TauCeti.strictlySiltingComplex K` is a silting object in $K^b(\mathrm{proj}\text{-}T_2(K))$
   (`TauCeti.isSilting_strictlySiltingComplex`) whose opposite endomorphism $K$-algebra is
   isomorphic to $K \times K$ (`TauCeti.strictlySiltingEndOpAlgEquiv`), whereas its degree-$(-1)$
   shifted morphism space $\mathrm{Hom}(S, S[-1])$ is canonically $1$-dimensional over $K$
   (`TauCeti.strictlySiltingHomShiftNegOneLinearEquiv`), so $S$ is neither pretilting nor tilting
   (`TauCeti.not_isPretilting_strictlySiltingComplex`,
   `TauCeti.not_isTilting_strictlySiltingComplex`).

## Main declarations

* `TauCeti.aprConeComplex`, `TauCeti.aprTiltingComplex`, `TauCeti.isPretilting_aprTiltingComplex`,
  `TauCeti.isTilting_aprTiltingComplex`,
  `TauCeti.not_projective_quotient_upperTriangularProjIncl`,
  `TauCeti.isEmpty_aprTiltingComplex_iso_single`, `TauCeti.aprTiltingEndOpAlgEquiv`: two-term APR
  cone and tilting complexes, tilting proof, non-projectivity of $P_2 / u(P_1)$, non-single-degree
  witness, and opposite endomorphism $K$-algebra equivalence $T_2(K) \simeq_{\mathrm{Alg}/K}
  \mathrm{End}(T_{\mathrm{APR}})^{\mathrm{op}}$.
* `TauCeti.not_isDerivedMoritaEquivalent_upperTriangularTwo_prod`: over any field $K$,
  $T_2(K)$ and $K \times K$ are not derived Morita equivalent over $K$ despite having isomorphic
  projective Grothendieck groups $\mathbb{Z}^2$.
* `TauCeti.strictlySiltingComplex`, `TauCeti.isPresilting_strictlySiltingComplex`,
  `TauCeti.isSilting_strictlySiltingComplex`,
  `TauCeti.strictlySiltingHomShiftNegOneLinearEquiv`,
  `TauCeti.instNontrivialHomStrictlySiltingShiftNegOne`,
  `TauCeti.not_isPretilting_strictlySiltingComplex`,
  `TauCeti.not_isTilting_strictlySiltingComplex`, `TauCeti.strictlySiltingEndOpAlgEquiv`:
  strictly silting complex, silting proof, one-dimensional negative-shift morphism space, failure
  of pretilting and tilting, and opposite endomorphism $K$-algebra equivalence
  $K \times K \simeq_{\mathrm{Alg}/K} \mathrm{End}(S)^{\mathrm{op}}$.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject Matrix
open scoped ModuleCat.Algebra

universe v u

namespace TauCeti
open PaperLib.RingTheory.Morita

/-! ### 1. Bounded Homotopy Linearity, Vanishing, Generation, and Biproduct Endomorphism Helpers -/

section BoundedHomotopyHelpers

private noncomputable def homLinearEquivOfUniqueSmul (K : Type*) [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hspan : ∀ v : V, ∃ k : K, v = k • v₀) : V ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K V v₀)
    ⟨fun k₁ k₂ h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
        change (k₁ - k₂) • v₀ = 0; rw [sub_smul, sub_eq_zero]; exact h)).resolve_right hv₀),
      fun v ↦ let ⟨k, hk⟩ := hspan v; ⟨k, hk.symm⟩⟩).symm

private lemma homLinearEquivOfUniqueSmul_self (K : Type*) [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hspan : ∀ v : V, ∃ k : K, v = k • v₀) :
    homLinearEquivOfUniqueSmul K hv₀ hspan v₀ = 1 := by
  apply (homLinearEquivOfUniqueSmul K hv₀ hspan).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (one_smul K v₀).symm

private lemma hom_biprod_shift_eq_zero {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ k : ℤ, (shiftFunctor C k).Additive] {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂] {n : ℤ}
    (h11 : ∀ ψ : X₁ ⟶ X₁⟦n⟧, ψ = 0) (h12 : ∀ ψ : X₁ ⟶ X₂⟦n⟧, ψ = 0)
    (h21 : ∀ ψ : X₂ ⟶ X₁⟦n⟧, ψ = 0) (h22 : ∀ ψ : X₂ ⟶ X₂⟦n⟧, ψ = 0)
    (γ : X₁ ⊞ X₂ ⟶ (X₁ ⊞ X₂)⟦n⟧) : γ = 0 := by
  have htot : (shiftFunctor C n).map (biprod.fst : X₁ ⊞ X₂ ⟶ X₁) ≫
      (shiftFunctor C n).map biprod.inl +
      (shiftFunctor C n).map (biprod.snd : X₁ ⊞ X₂ ⟶ X₂) ≫
      (shiftFunctor C n).map biprod.inr = 𝟙 ((X₁ ⊞ X₂)⟦n⟧) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
      CategoryTheory.Functor.map_id]
  apply biprod.hom_ext'
  · have c1 : (biprod.inl ≫ γ) ≫ (shiftFunctor C n).map biprod.fst = 0 := by
      rw [Category.assoc]; exact h11 _
    have c2 : (biprod.inl ≫ γ) ≫ (shiftFunctor C n).map biprod.snd = 0 := by
      rw [Category.assoc]; exact h12 _
    rw [comp_zero, ← Category.comp_id (biprod.inl ≫ γ), ← htot, Preadditive.comp_add,
      ← Category.assoc, ← Category.assoc, c1, c2, zero_comp, zero_comp, add_zero]
  · have c1 : (biprod.inr ≫ γ) ≫ (shiftFunctor C n).map biprod.fst = 0 := by
      rw [Category.assoc]; exact h21 _
    have c2 : (biprod.inr ≫ γ) ≫ (shiftFunctor C n).map biprod.snd = 0 := by
      rw [Category.assoc]; exact h22 _
    rw [comp_zero, ← Category.comp_id (biprod.inr ≫ γ), ← htot, Preadditive.comp_add,
      ← Category.assoc, ← Category.assoc, c1, c2, zero_comp, zero_comp, add_zero]

private noncomputable def biprodShiftCornerLinearEquiv (K : Type*) [Field K]
    {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C] [HasShift C ℤ]
    [∀ k : ℤ, (shiftFunctor C k).Additive]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂] {n : ℤ}
    (h11 : ∀ f : X₁ ⟶ X₁⟦n⟧, f = 0) (h21 : ∀ f : X₂ ⟶ X₁⟦n⟧, f = 0)
    (h22 : ∀ f : X₂ ⟶ X₂⟦n⟧, f = 0) :
    (X₁ ⊞ X₂ ⟶ (X₁ ⊞ X₂)⟦n⟧) ≃ₗ[K] (X₁ ⟶ X₂⟦n⟧) where
  toFun φ := biprod.inl ≫ φ ≫ (shiftFunctor C n).map biprod.snd
  invFun ψ := biprod.fst ≫ ψ ≫ (shiftFunctor C n).map biprod.inr
  left_inv φ := by
    have htot : (shiftFunctor C n).map (biprod.fst : X₁ ⊞ X₂ ⟶ X₁) ≫
        (shiftFunctor C n).map biprod.inl +
        (shiftFunctor C n).map (biprod.snd : X₁ ⊞ X₂ ⟶ X₂) ≫
        (shiftFunctor C n).map biprod.inr = 𝟙 ((X₁ ⊞ X₂)⟦n⟧) := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
        CategoryTheory.Functor.map_id]
    apply biprod.hom_ext'
    · dsimp only
      have c11 : (biprod.inl ≫ φ) ≫ (shiftFunctor C n).map biprod.fst = 0 := by
        rw [Category.assoc]; exact h11 _
      rw [biprod.inl_fst_assoc, ← Category.comp_id (biprod.inl ≫ φ), ← htot,
        Preadditive.comp_add, ← Category.assoc, ← Category.assoc, c11, zero_comp, zero_add]
      simp only [Category.assoc]
    · dsimp only
      have c21 : (biprod.inr ≫ φ) ≫ (shiftFunctor C n).map biprod.fst = 0 := by
        rw [Category.assoc]; exact h21 _
      have c22 : (biprod.inr ≫ φ) ≫ (shiftFunctor C n).map biprod.snd = 0 := by
        rw [Category.assoc]; exact h22 _
      rw [biprod.inr_fst_assoc, zero_comp, ← Category.comp_id (biprod.inr ≫ φ), ← htot,
        Preadditive.comp_add, ← Category.assoc, ← Category.assoc, c21, c22,
        zero_comp, zero_comp, add_zero]
  right_inv ψ := by
    simp [Category.assoc, ← Functor.map_comp]
  map_add' _ _ := by simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' _ _ := by simp [Linear.comp_smul, Linear.smul_comp]

private lemma hom_twoTerm_shift_eq_zero_of_lt_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (h0 : ∀ f : P₀ ⟶ Q₁, f = 0) {n : ℤ} (hn : n < 0)
    (φ : HomotopyCategory.twoTerm dP ⟶ (HomotopyCategory.twoTerm dQ)⟦n⟧) : φ = 0 := by
  let Q := HomotopyCategory.quotient C (.up ℤ)
  let e : (HomotopyCategory.twoTerm dQ)⟦n⟧ ≅ Q.obj ((CochainComplex.twoTerm dQ)⟦n⟧) :=
    ((Q.commShiftIso n).app (CochainComplex.twoTerm dQ)).symm
  obtain ⟨ψ, hψ⟩ := Q.map_surjective (φ ≫ e.hom)
  have hψ0 : ψ = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
    by_cases hi1 : i = -1
    · subst hi1
      exact (CochainComplex.isZero_twoTerm_X_of_ne dQ (i := -1 + n)
        (by omega) (by omega)).eq_of_tgt _ _
    · by_cases hi0 : i = 0
      · subst hi0
        by_cases hn1 : n = -1
        · subst hn1
          let f : P₀ ⟶ Q₁ := (CochainComplex.twoTermXZeroIso dP).inv ≫ ψ.f 0 ≫
            eqToHom (show ((CochainComplex.twoTerm dQ)⟦(-1 : ℤ)⟧).X 0 =
              (CochainComplex.twoTerm dQ).X (-1) from rfl) ≫
            (CochainComplex.twoTermXNegOneIso dQ).hom
          have h' := (CochainComplex.twoTermXZeroIso dP).hom ≫= (h0 f) =≫
            ((CochainComplex.twoTermXNegOneIso dQ).inv ≫
              eqToHom (show (CochainComplex.twoTerm dQ).X (-1) =
                ((CochainComplex.twoTerm dQ)⟦(-1 : ℤ)⟧).X 0 from rfl))
          simpa [f, Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl,
            -CochainComplex.twoTerm_X_zero, -CochainComplex.twoTerm_X_neg_one] using h'
        · exact (CochainComplex.isZero_twoTerm_X_of_ne dQ (i := 0 + n)
            (by omega) (by omega)).eq_of_tgt _ _
      · exact (CochainComplex.isZero_twoTerm_X_of_ne dP hi1 hi0).eq_of_src _ _
  have h1 : φ ≫ e.hom = 0 := hψ.symm.trans ((congrArg Q.map hψ0).trans (Q.map_zero _ _))
  rw [← Category.comp_id φ, ← e.hom_inv_id, ← Category.assoc, h1, zero_comp]

private lemma hom_boundedSingle_eq_zero_of_ne {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] {X Y : C} {m n : ℤ} (hne : m ≠ n)
    (φ : (HomotopyCategory.Bounded.singleFunctor C m).obj X ⟶
      (HomotopyCategory.Bounded.singleFunctor C n).obj Y) : φ = 0 := by
  let ι := HomotopyCategory.Bounded.ι C
  apply ι.map_injective; rw [ι.map_zero]
  let eL := (HomotopyCategory.Bounded.singleFunctorCompιIso C m).app X
  let eR := (HomotopyCategory.Bounded.singleFunctorCompιIso C n).app Y
  let ψ' := eL.inv ≫ ι.map φ ≫ eR.hom
  obtain ⟨ψ, hψ⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective ψ'
  have hψ0 : ψ = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
    by_cases hi : i = m
    · subst hi
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n Y i hne).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) m X i hi).eq_of_src _ _
  have h0 : ψ' = 0 := hψ.symm.trans
    ((congrArg _ hψ0).trans ((HomotopyCategory.quotient C (.up ℤ)).map_zero _ _))
  have h' := eL.hom ≫= h0 =≫ eR.inv
  simpa [ψ', Category.assoc] using h'

private lemma hom_boundedSingle_shift_eq_zero_of_ne {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] {X Y : C} {m n k : ℤ} (hne : m ≠ n - k)
    (φ : (HomotopyCategory.Bounded.singleFunctor C m).obj X ⟶
      ((HomotopyCategory.Bounded.singleFunctor C n).obj Y)⟦k⟧) : φ = 0 := by
  let e : ((HomotopyCategory.Bounded.singleFunctor C n).obj Y)⟦k⟧ ≅
      (HomotopyCategory.Bounded.singleFunctor C (n - k)).obj Y :=
    ((HomotopyCategory.Bounded.singleFunctors C).shiftIso k (n - k) n (by omega)).app Y
  have h0 := hom_boundedSingle_eq_zero_of_ne hne (φ ≫ e.hom)
  rw [← Category.comp_id φ, ← e.hom_inv_id, ← Category.assoc, h0, zero_comp]

private lemma isClassicalTriangulatedGenerator_bounded {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] [HasFiniteBiproducts C]
    {T : HomotopyCategory.Bounded C} {R : C}
    (hGen : ∀ X : C, additiveClosure R X)
    (hR : (ObjectProperty.singleton T).triangEnvelope
      ((HomotopyCategory.Bounded.singleFunctor C 0).obj R)) :
    (ObjectProperty.singleton T).IsClassicalTriangulatedGenerator := by
  let E : ObjectProperty (HomotopyCategory.Bounded C) := (ObjectProperty.singleton T).triangEnvelope
  have : (ObjectProperty.singleton T).Nonempty :=
    ⟨T, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  intro K _
  obtain ⟨L, rfl⟩ := HomotopyCategory.Bounded.quotient_obj_surjective K
  refine HomotopyCategory.Bounded.prop_quotient_obj E L fun n ↦ ?_
  have hadd : additiveClosure ((HomotopyCategory.Bounded.singleFunctor C 0).obj R)
      ((HomotopyCategory.Bounded.singleFunctor C 0).obj (L.obj.X n)) :=
    (additiveClosure_map_iff (HomotopyCategory.Bounded.singleFunctor C 0) R (L.obj.X n)).mpr
      (hGen (L.obj.X n))
  exact additiveClosure_le_triangEnvelope hR _ hadd

private noncomputable def biprodEndOpAlgEquivUpperTriangularTwo
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (e11 : (X₁ ⟶ X₁) ≃ₗ[K] K) (e12 : (X₁ ⟶ X₂) ≃ₗ[K] K) (e22 : (X₂ ⟶ X₂) ≃ₗ[K] K)
    (h21 : ∀ g : X₂ ⟶ X₁, g = 0)
    (hmul11 : ∀ f g : X₁ ⟶ X₁, e11 (f ≫ g) = e11 f * e11 g)
    (hmul22 : ∀ f g : X₂ ⟶ X₂, e22 (f ≫ g) = e22 f * e22 g)
    (hmul12_left : ∀ (f : X₁ ⟶ X₁) (g : X₁ ⟶ X₂), e12 (f ≫ g) = e11 f * e12 g)
    (hmul12_right : ∀ (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₂), e12 (f ≫ g) = e12 f * e22 g) :
    UpperTriangularTwo K ≃ₐ[K] (End (X₁ ⊞ X₂))ᵐᵒᵖ where
  toFun M := MulOpposite.op <| End.of <|
    biprod.desc
      (biprod.lift (e11.symm (M.val 0 0)) (e12.symm (M.val 0 1)))
      (biprod.lift 0 (e22.symm (M.val 1 1)))
  invFun φ := ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => e11 (biprod.inl ≫ φ.unop.asHom ≫ biprod.fst)
    | 0, 1 => e12 (biprod.inl ≫ φ.unop.asHom ≫ biprod.snd)
    | 1, 0 => 0
    | 1, 1 => e22 (biprod.inr ≫ φ.unop.asHom ≫ biprod.snd),
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact absurd hij (by decide)
      · rfl
      · exact absurd hij (lt_irrefl _)⟩
  left_inv M := by
    apply Subtype.ext; ext i j
    have h10 : M.val 1 0 = 0 := M.property (by decide : (0 : Fin 2) < 1)
    fin_cases i <;> fin_cases j <;> simp [h10]
  right_inv φ := by
    apply MulOpposite.unop_injective; apply End.ext
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp
    · simp
    · simp [h21 (biprod.inr ≫ φ.unop.asHom ≫ biprod.fst)]
    · simp
  map_add' _ _ := by
    apply MulOpposite.unop_injective; apply End.ext
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [map_add]
  map_mul' M N := by
    apply MulOpposite.unop_injective; apply End.ext
    change biprod.desc
        (biprod.lift (e11.symm ((M * N).val 0 0)) (e12.symm ((M * N).val 0 1)))
        (biprod.lift 0 (e22.symm ((M * N).val 1 1))) =
      biprod.desc (biprod.lift (e11.symm (M.val 0 0)) (e12.symm (M.val 0 1)))
        (biprod.lift 0 (e22.symm (M.val 1 1))) ≫
      biprod.desc (biprod.lift (e11.symm (N.val 0 0)) (e12.symm (N.val 0 1)))
        (biprod.lift 0 (e22.symm (N.val 1 1)))
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp only [biprod.inl_desc_assoc, biprod.inl_desc, biprod.lift_fst, Category.assoc,
        biprod.lift_desc, Preadditive.add_comp, comp_zero, add_zero]
      apply e11.injective
      have h00 : (M * N).val 0 0 = M.val 0 0 * N.val 0 0 := by
        have hN10 : N.val 1 0 = 0 := N.property (by decide : (0 : Fin 2) < 1)
        change (M.val * N.val) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, hN10]
      rw [e11.apply_symm_apply, hmul11, e11.apply_symm_apply, e11.apply_symm_apply, h00]
    · simp only [biprod.inl_desc_assoc, biprod.inl_desc, biprod.lift_snd, Category.assoc,
        biprod.lift_desc, Preadditive.add_comp]
      apply e12.injective
      have h01 : (M * N).val 0 1 = M.val 0 0 * N.val 0 1 + M.val 0 1 * N.val 1 1 := by
        change (M.val * N.val) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e12.apply_symm_apply, map_add, hmul12_left, hmul12_right]
      simp only [e11.apply_symm_apply, e12.apply_symm_apply, e22.apply_symm_apply, h01]
    · simp
    · simp only [biprod.inr_desc_assoc, biprod.inr_desc, biprod.lift_snd, Category.assoc,
        biprod.lift_desc, zero_comp, zero_add]
      apply e22.injective
      have h11 : (M * N).val 1 1 = M.val 1 1 * N.val 1 1 := by
        have hM10 : M.val 1 0 = 0 := M.property (by decide : (0 : Fin 2) < 1)
        change (M.val * N.val) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, hM10]
      rw [e22.apply_symm_apply, hmul22, e22.apply_symm_apply, e22.apply_symm_apply, h11]
  map_smul' _ _ := by
    apply MulOpposite.unop_injective; apply End.ext
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [-smul_eq_mul]

private noncomputable def biprodEndOpAlgEquivUpperTriangularTwoOfSpan
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂] {g12 : X₁ ⟶ X₂}
    (hid1_ne : (𝟙 X₁ : X₁ ⟶ X₁) ≠ 0) (hspan11 : ∀ φ : X₁ ⟶ X₁, ∃ k : K, φ = k • 𝟙 X₁)
    (hg12_ne : g12 ≠ 0) (hspan12 : ∀ φ : X₁ ⟶ X₂, ∃ k : K, φ = k • g12)
    (hid2_ne : (𝟙 X₂ : X₂ ⟶ X₂) ≠ 0) (hspan22 : ∀ φ : X₂ ⟶ X₂, ∃ k : K, φ = k • 𝟙 X₂)
    (h21 : ∀ g : X₂ ⟶ X₁, g = 0) :
    UpperTriangularTwo K ≃ₐ[K] (End (X₁ ⊞ X₂))ᵐᵒᵖ := by
  let e11 : (X₁ ⟶ X₁) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid1_ne hspan11
  let e12 : (X₁ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hg12_ne hspan12
  let e22 : (X₂ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid2_ne hspan22
  have hid1 : e11 (𝟙 X₁) = 1 := homLinearEquivOfUniqueSmul_self K hid1_ne hspan11
  have hid2 : e22 (𝟙 X₂) = 1 := homLinearEquivOfUniqueSmul_self K hid2_ne hspan22
  have hg12 : e12 g12 = 1 := homLinearEquivOfUniqueSmul_self K hg12_ne hspan12
  refine biprodEndOpAlgEquivUpperTriangularTwo K e11 e12 e22 h21
    (fun f g ↦ ?_) (fun f g ↦ ?_) (fun f g ↦ ?_) (fun f g ↦ ?_)
  · obtain ⟨a, rfl⟩ := hspan11 f; obtain ⟨b, rfl⟩ := hspan11 g
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, map_smul, hid1,
      map_smul, map_smul, hid1]; simp
  · obtain ⟨a, rfl⟩ := hspan22 f; obtain ⟨b, rfl⟩ := hspan22 g
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, map_smul, hid2,
      map_smul, map_smul, hid2]; simp
  · obtain ⟨a, rfl⟩ := hspan11 f; obtain ⟨b, rfl⟩ := hspan12 g
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, map_smul, hg12,
      map_smul, hid1, map_smul, hg12]; simp
  · obtain ⟨a, rfl⟩ := hspan12 f; obtain ⟨b, rfl⟩ := hspan22 g
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, map_smul, hg12,
      map_smul, hg12, map_smul, hid2]; simp

private lemma biprodEndOpAlgEquivUpperTriangularTwoOfSpan_idemOne
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂] {g12 : X₁ ⟶ X₂}
    (hid1_ne : (𝟙 X₁ : X₁ ⟶ X₁) ≠ 0) (hspan11 : ∀ φ : X₁ ⟶ X₁, ∃ k : K, φ = k • 𝟙 X₁)
    (hg12_ne : g12 ≠ 0) (hspan12 : ∀ φ : X₁ ⟶ X₂, ∃ k : K, φ = k • g12)
    (hid2_ne : (𝟙 X₂ : X₂ ⟶ X₂) ≠ 0) (hspan22 : ∀ φ : X₂ ⟶ X₂, ∃ k : K, φ = k • 𝟙 X₂)
    (h21 : ∀ g : X₂ ⟶ X₁, g = 0) :
    ((biprodEndOpAlgEquivUpperTriangularTwoOfSpan K hid1_ne hspan11 hg12_ne hspan12 hid2_ne
      hspan22 h21 (upperTriangularIdemOne K)).unop).asHom =
      biprod.desc (biprod.lift (𝟙 X₁) 0) 0 := by
  let e11 : (X₁ ⟶ X₁) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid1_ne hspan11
  let e12 : (X₁ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hg12_ne hspan12
  let e22 : (X₂ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid2_ne hspan22
  change biprod.desc
      (biprod.lift (e11.symm ((upperTriangularIdemOne K : Matrix (Fin 2) (Fin 2) K) 0 0))
        (e12.symm ((upperTriangularIdemOne K : Matrix (Fin 2) (Fin 2) K) 0 1)))
      (biprod.lift 0 (e22.symm ((upperTriangularIdemOne K : Matrix (Fin 2) (Fin 2) K) 1 1))) = _
  have h00 : (upperTriangularIdemOne K : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 := by simp [single]
  have h01 : (upperTriangularIdemOne K : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by simp [single]
  have h11 : (upperTriangularIdemOne K : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 := by simp [single]
  have he11 : e11.symm 1 = 𝟙 X₁ := e11.injective (by
    rw [e11.apply_symm_apply, homLinearEquivOfUniqueSmul_self])
  rw [h00, h01, h11, he11, map_zero, map_zero]
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

private lemma biprodEndOpAlgEquivUpperTriangularTwoOfSpan_idemTwo
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂] {g12 : X₁ ⟶ X₂}
    (hid1_ne : (𝟙 X₁ : X₁ ⟶ X₁) ≠ 0) (hspan11 : ∀ φ : X₁ ⟶ X₁, ∃ k : K, φ = k • 𝟙 X₁)
    (hg12_ne : g12 ≠ 0) (hspan12 : ∀ φ : X₁ ⟶ X₂, ∃ k : K, φ = k • g12)
    (hid2_ne : (𝟙 X₂ : X₂ ⟶ X₂) ≠ 0) (hspan22 : ∀ φ : X₂ ⟶ X₂, ∃ k : K, φ = k • 𝟙 X₂)
    (h21 : ∀ g : X₂ ⟶ X₁, g = 0) :
    ((biprodEndOpAlgEquivUpperTriangularTwoOfSpan K hid1_ne hspan11 hg12_ne hspan12 hid2_ne
      hspan22 h21 (upperTriangularIdemTwo K)).unop).asHom =
      biprod.desc 0 (biprod.lift 0 (𝟙 X₂)) := by
  let e11 : (X₁ ⟶ X₁) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid1_ne hspan11
  let e12 : (X₁ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hg12_ne hspan12
  let e22 : (X₂ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid2_ne hspan22
  change biprod.desc
      (biprod.lift (e11.symm ((upperTriangularIdemTwo K : Matrix (Fin 2) (Fin 2) K) 0 0))
        (e12.symm ((upperTriangularIdemTwo K : Matrix (Fin 2) (Fin 2) K) 0 1)))
      (biprod.lift 0 (e22.symm ((upperTriangularIdemTwo K : Matrix (Fin 2) (Fin 2) K) 1 1))) = _
  have h00 : (upperTriangularIdemTwo K : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := by simp [single]
  have h01 : (upperTriangularIdemTwo K : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by simp [single]
  have h11 : (upperTriangularIdemTwo K : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by simp [single]
  have he22 : e22.symm 1 = 𝟙 X₂ := e22.injective (by
    rw [e22.apply_symm_apply, homLinearEquivOfUniqueSmul_self])
  rw [h00, h01, h11, he22, map_zero, map_zero]
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

private noncomputable def biprodEndOpAlgEquivProd
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (e11 : (X₁ ⟶ X₁) ≃ₗ[K] K) (e22 : (X₂ ⟶ X₂) ≃ₗ[K] K)
    (h12 : ∀ f : X₁ ⟶ X₂, f = 0) (h21 : ∀ g : X₂ ⟶ X₁, g = 0)
    (hmul11 : ∀ f g : X₁ ⟶ X₁, e11 (f ≫ g) = e11 f * e11 g)
    (hmul22 : ∀ f g : X₂ ⟶ X₂, e22 (f ≫ g) = e22 f * e22 g) :
    (K × K) ≃ₐ[K] (End (X₁ ⊞ X₂))ᵐᵒᵖ where
  toFun p := MulOpposite.op <| End.of <|
    biprod.desc (biprod.lift (e11.symm p.1) 0) (biprod.lift 0 (e22.symm p.2))
  invFun φ := (e11 (biprod.inl ≫ φ.unop.asHom ≫ biprod.fst),
    e22 (biprod.inr ≫ φ.unop.asHom ≫ biprod.snd))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv φ := by
    apply MulOpposite.unop_injective; apply End.ext
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp
    · simp [h12 (biprod.inl ≫ φ.unop.asHom ≫ biprod.snd)]
    · simp [h21 (biprod.inr ≫ φ.unop.asHom ≫ biprod.fst)]
    · simp
  map_add' _ _ := by
    apply MulOpposite.unop_injective; apply End.ext
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [map_add]
  map_mul' p q := by
    apply MulOpposite.unop_injective; apply End.ext
    change biprod.desc (biprod.lift (e11.symm (p * q).1) 0) (biprod.lift 0 (e22.symm (p * q).2)) =
      biprod.desc (biprod.lift (e11.symm p.1) 0) (biprod.lift 0 (e22.symm p.2)) ≫
      biprod.desc (biprod.lift (e11.symm q.1) 0) (biprod.lift 0 (e22.symm q.2))
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp only [biprod.inl_desc_assoc, biprod.inl_desc, biprod.lift_fst, Category.assoc,
        biprod.lift_desc, zero_comp, add_zero]
      apply e11.injective
      rw [e11.apply_symm_apply, hmul11, e11.apply_symm_apply, e11.apply_symm_apply]; rfl
    · simp
    · simp
    · simp only [biprod.inr_desc_assoc, biprod.inr_desc, biprod.lift_snd, Category.assoc,
        biprod.lift_desc, zero_comp, zero_add]
      apply e22.injective
      rw [e22.apply_symm_apply, hmul22, e22.apply_symm_apply, e22.apply_symm_apply]; rfl
  map_smul' _ _ := by
    apply MulOpposite.unop_injective; apply End.ext
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [-smul_eq_mul]

private noncomputable def biprodEndOpAlgEquivProdOfSpan
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (hid1_ne : (𝟙 X₁ : X₁ ⟶ X₁) ≠ 0) (hspan11 : ∀ φ : X₁ ⟶ X₁, ∃ k : K, φ = k • 𝟙 X₁)
    (hid2_ne : (𝟙 X₂ : X₂ ⟶ X₂) ≠ 0) (hspan22 : ∀ φ : X₂ ⟶ X₂, ∃ k : K, φ = k • 𝟙 X₂)
    (h12 : ∀ f : X₁ ⟶ X₂, f = 0) (h21 : ∀ g : X₂ ⟶ X₁, g = 0) :
    (K × K) ≃ₐ[K] (End (X₁ ⊞ X₂))ᵐᵒᵖ := by
  let e11 : (X₁ ⟶ X₁) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid1_ne hspan11
  let e22 : (X₂ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid2_ne hspan22
  have hid1 : e11 (𝟙 X₁) = 1 := homLinearEquivOfUniqueSmul_self K hid1_ne hspan11
  have hid2 : e22 (𝟙 X₂) = 1 := homLinearEquivOfUniqueSmul_self K hid2_ne hspan22
  refine biprodEndOpAlgEquivProd K e11 e22 h12 h21 (fun f g ↦ ?_) (fun f g ↦ ?_)
  · obtain ⟨a, rfl⟩ := hspan11 f; obtain ⟨b, rfl⟩ := hspan11 g
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, map_smul, hid1,
      map_smul, map_smul, hid1]; simp
  · obtain ⟨a, rfl⟩ := hspan22 f; obtain ⟨b, rfl⟩ := hspan22 g
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, map_smul, hid2,
      map_smul, map_smul, hid2]; simp

private lemma biprodEndOpAlgEquivProdOfSpan_fstIdem
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (hid1_ne : (𝟙 X₁ : X₁ ⟶ X₁) ≠ 0) (hspan11 : ∀ φ : X₁ ⟶ X₁, ∃ k : K, φ = k • 𝟙 X₁)
    (hid2_ne : (𝟙 X₂ : X₂ ⟶ X₂) ≠ 0) (hspan22 : ∀ φ : X₂ ⟶ X₂, ∃ k : K, φ = k • 𝟙 X₂)
    (h12 : ∀ f : X₁ ⟶ X₂, f = 0) (h21 : ∀ g : X₂ ⟶ X₁, g = 0) :
    ((biprodEndOpAlgEquivProdOfSpan K hid1_ne hspan11 hid2_ne hspan22 h12 h21
      (1, 0)).unop).asHom = biprod.desc (biprod.lift (𝟙 X₁) 0) 0 := by
  let e11 : (X₁ ⟶ X₁) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid1_ne hspan11
  let e22 : (X₂ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid2_ne hspan22
  change biprod.desc (biprod.lift (e11.symm 1) 0) (biprod.lift 0 (e22.symm 0)) = _
  have he11 : e11.symm 1 = 𝟙 X₁ := e11.injective (by
    rw [e11.apply_symm_apply, homLinearEquivOfUniqueSmul_self])
  rw [he11, map_zero]
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

private lemma biprodEndOpAlgEquivProdOfSpan_sndIdem
    (K : Type u) [Field K] {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear K C]
    {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (hid1_ne : (𝟙 X₁ : X₁ ⟶ X₁) ≠ 0) (hspan11 : ∀ φ : X₁ ⟶ X₁, ∃ k : K, φ = k • 𝟙 X₁)
    (hid2_ne : (𝟙 X₂ : X₂ ⟶ X₂) ≠ 0) (hspan22 : ∀ φ : X₂ ⟶ X₂, ∃ k : K, φ = k • 𝟙 X₂)
    (h12 : ∀ f : X₁ ⟶ X₂, f = 0) (h21 : ∀ g : X₂ ⟶ X₁, g = 0) :
    ((biprodEndOpAlgEquivProdOfSpan K hid1_ne hspan11 hid2_ne hspan22 h12 h21
      (0, 1)).unop).asHom = biprod.desc 0 (biprod.lift 0 (𝟙 X₂)) := by
  let e11 : (X₁ ⟶ X₁) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid1_ne hspan11
  let e22 : (X₂ ⟶ X₂) ≃ₗ[K] K := homLinearEquivOfUniqueSmul K hid2_ne hspan22
  change biprod.desc (biprod.lift (e11.symm 0) 0) (biprod.lift 0 (e22.symm 1)) = _
  have he22 : e22.symm 1 = 𝟙 X₂ := e22.injective (by
    rw [e22.apply_symm_apply, homLinearEquivOfUniqueSmul_self])
  rw [he22, map_zero]
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

end BoundedHomotopyHelpers

/-! ### 2. Two-Term APR Tilting Complex $T_{\mathrm{APR}} = P_2[0] \oplus C(u)$ -/

section APRTilting
variable (K : Type u) [Field K]

/-- The two-term APR cone complex $C(u) = (P_1 \xrightarrow{u} P_2)$ in
$K^b(\mathrm{proj}\text{-}T_2(K))$. -/
@[expose] noncomputable def aprConeComplex :
    HomotopyCategory.Bounded (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory :=
  ⟨HomotopyCategory.twoTerm (upperTriangularProjIncl K),
    HomotopyCategory.bounded_twoTerm (upperTriangularProjIncl K)⟩

theorem aprConeComplex_def :
    aprConeComplex K =
      ⟨HomotopyCategory.twoTerm (upperTriangularProjIncl K),
        HomotopyCategory.bounded_twoTerm (upperTriangularProjIncl K)⟩ := rfl

@[simp, grind =]
theorem aprConeComplex_obj :
    (aprConeComplex K).obj = HomotopyCategory.twoTerm (upperTriangularProjIncl K) := rfl

/-- The two-term Auslander--Platzeck--Reiten tilting complex
$T_{\mathrm{APR}} := P_2[0] \oplus C(u)$ in $K^b(\mathrm{proj}\text{-}T_2(K))$. -/
@[expose] noncomputable def aprTiltingComplex :
    HomotopyCategory.Bounded (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory :=
  (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K) ⊞
    aprConeComplex K

theorem aprTiltingComplex_def :
    aprTiltingComplex K =
      ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K) ⊞
        aprConeComplex K) := rfl

private lemma exists_distTriang_aprConeComplex :
    ∃ (g : (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K) ⟶
        aprConeComplex K)
      (h : aprConeComplex K ⟶
        ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjOne K))⟦(1 : ℤ)⟧),
      Triangle.mk ((HomotopyCategory.Bounded.singleFunctor _ 0).map (upperTriangularProjIncl K))
        g h ∈ distTriang _ := by
  obtain ⟨g₀, h₀, hT₀⟩ := HomotopyCategory.twoTermDistinguishedTriangle (upperTriangularProjIncl K)
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let ι := HomotopyCategory.Bounded.ι C
  let sIso := HomotopyCategory.Bounded.singleFunctorCompιIso C 0
  let e₁ : ι.obj ((HomotopyCategory.Bounded.singleFunctor C 0).obj (upperTriangularProjOne K)) ≅
      (HomotopyCategory.singleFunctor C 0).obj (upperTriangularProjOne K) := sIso.app _
  let e₂ : ι.obj ((HomotopyCategory.Bounded.singleFunctor C 0).obj (upperTriangularProjTwo K)) ≅
      (HomotopyCategory.singleFunctor C 0).obj (upperTriangularProjTwo K) := sIso.app _
  let e₃ : ι.obj (aprConeComplex K) ≅ HomotopyCategory.twoTerm (upperTriangularProjIncl K) :=
    eqToIso rfl
  let cIso := (ι.commShiftIso (1 : ℤ)).app
    ((HomotopyCategory.Bounded.singleFunctor C 0).obj (upperTriangularProjOne K))
  let g : (HomotopyCategory.Bounded.singleFunctor C 0).obj (upperTriangularProjTwo K) ⟶
      aprConeComplex K := ι.preimage (e₂.hom ≫ g₀ ≫ e₃.inv)
  let h : aprConeComplex K ⟶
      ((HomotopyCategory.Bounded.singleFunctor C 0).obj (upperTriangularProjOne K))⟦(1 : ℤ)⟧ :=
    ι.preimage (e₃.hom ≫ h₀ ≫ (shiftFunctor _ (1 : ℤ)).map e₁.inv ≫ cIso.inv)
  refine ⟨g, h, ?_⟩
  rw [← ι.map_distinguished_iff]
  refine isomorphic_distinguished _ hT₀ _ (Triangle.isoMk _ _ e₁ e₂ e₃ ?_ ?_ ?_)
  · exact sIso.hom.naturality (upperTriangularProjIncl K)
  · change ι.map g ≫ e₃.hom = e₂.hom ≫ g₀
    have hg : ι.map g = e₂.hom ≫ g₀ ≫ e₃.inv := ι.map_preimage _
    rw [hg, Category.assoc, Category.assoc, e₃.inv_hom_id, Category.comp_id]
  · change (ι.map h ≫ cIso.hom) ≫ (shiftFunctor _ (1 : ℤ)).map e₁.hom = e₃.hom ≫ h₀
    have hh : ι.map h = e₃.hom ≫ h₀ ≫ (shiftFunctor _ (1 : ℤ)).map e₁.inv ≫ cIso.inv :=
      ι.map_preimage _
    have hshift : (shiftFunctor _ (1 : ℤ)).map e₁.inv ≫ (shiftFunctor _ (1 : ℤ)).map e₁.hom =
        𝟙 _ := by
      rw [← (shiftFunctor _ (1 : ℤ)).map_comp, e₁.inv_hom_id, (shiftFunctor _ (1 : ℤ)).map_id]
    rw [hh, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      cIso.inv_hom_id_assoc, hshift, Category.comp_id]

/-- `TauCeti.aprTiltingComplex K` is a pretilting object in $K^b(\mathrm{proj}\text{-}T_2(K))$. -/
theorem isPretilting_aprTiltingComplex : IsPretilting (aprTiltingComplex K) := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let ι := HomotopyCategory.Bounded.ι C
  rw [← isPretilting_map_iff ι]
  let _ : PreservesBinaryBiproducts ι := preservesBinaryBiproducts_of_preservesBiproducts ι
  let eBip : ι.obj (aprTiltingComplex K) ≅
      (HomotopyCategory.singleFunctor C 0).obj (upperTriangularProjTwo K) ⊞
        HomotopyCategory.twoTerm (upperTriangularProjIncl K) :=
    ι.mapBiprod _ _ ≪≫
      biprod.mapIso ((HomotopyCategory.Bounded.singleFunctorCompιIso C 0).app _) (Iso.refl _)
  rw [isPretilting_iff_of_iso eBip]
  have hPresilt : IsPresilting
      ((HomotopyCategory.singleFunctor C 0).obj (upperTriangularProjTwo K) ⊞
        HomotopyCategory.twoTerm (upperTriangularProjIncl K)) :=
    (isPresilting_iff_of_iso (biprod.braiding _ _)).mp
      (HomotopyCategory.isPresilting_twoTerm_biprod_single
        (isLeftMinimalApproximation_upperTriangularProjIncl K).isLeftApproximation)
  let eTwo : (HomotopyCategory.singleFunctor C 0).obj (upperTriangularProjTwo K) ⊞
      HomotopyCategory.twoTerm (upperTriangularProjIncl K) ≅
      HomotopyCategory.twoTerm (0 : (0 : C) ⟶ upperTriangularProjTwo K) ⊞
        HomotopyCategory.twoTerm (upperTriangularProjIncl K) :=
    biprod.mapIso (HomotopyCategory.twoTermZeroIsoSingleZero _).symm (Iso.refl _)
  rw [isPretilting_iff]
  intro n hn f
  by_cases hpos : 0 < n
  · exact hPresilt n hpos f
  · have hneg : n < 0 := by omega
    have hg_eq : eTwo.inv ≫ f ≫ (shiftFunctor _ n).map eTwo.hom = 0 :=
      hom_biprod_shift_eq_zero
        (hom_twoTerm_shift_eq_zero_of_lt_zero _ _ (fun h ↦ (isZero_zero C).eq_of_tgt h 0) hneg)
        (hom_twoTerm_shift_eq_zero_of_lt_zero _ _
          (hom_upperTriangularProjTwo_projOne_eq_zero K) hneg)
        (hom_twoTerm_shift_eq_zero_of_lt_zero _ _ (fun h ↦ (isZero_zero C).eq_of_tgt h 0) hneg)
        (hom_twoTerm_shift_eq_zero_of_lt_zero _ _
          (hom_upperTriangularProjTwo_projOne_eq_zero K) hneg) _
    have hf' := eTwo.hom ≫= hg_eq =≫ (shiftFunctor _ n).map eTwo.inv
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, eTwo.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, zero_comp, comp_zero] using hf'

/-- `TauCeti.aprTiltingComplex K` is a tilting object in $K^b(\mathrm{proj}\text{-}T_2(K))$. -/
theorem isTilting_aprTiltingComplex : IsTilting (aprTiltingComplex K) := by
  refine ⟨isPretilting_aprTiltingComplex K, ?_⟩
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let S := HomotopyCategory.Bounded.singleFunctor C 0
  let E := (ObjectProperty.singleton (aprTiltingComplex K)).triangEnvelope
  have : (ObjectProperty.singleton (aprTiltingComplex K)).Nonempty :=
    ⟨aprTiltingComplex K, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hT_mem : E (aprTiltingComplex K) :=
    (ObjectProperty.singleton _).le_triangEnvelope _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hP2_mem : E (S.obj (upperTriangularProjTwo K)) :=
    E.prop_of_retract (BinaryBiproduct.bicone _ _).retract_left hT_mem
  have hCone_mem : E (aprConeComplex K) :=
    E.prop_of_retract (BinaryBiproduct.bicone _ _).retract_right hT_mem
  obtain ⟨g, h, hTri⟩ := exists_distTriang_aprConeComplex K
  have hP1_mem : E (S.obj (upperTriangularProjOne K)) :=
    E.ext_of_isTriangulatedClosed₁ _ hTri hP2_mem hCone_mem
  have hReg_mem : E (S.obj (finiteProjectiveRegularObj (UpperTriangularTwo K))) := by
    let _ : PreservesBinaryBiproducts S := preservesBinaryBiproducts_of_preservesBiproducts S
    have hBip : E (S.obj (upperTriangularProjOne K) ⊞ S.obj (upperTriangularProjTwo K)) :=
      E.prop_of_iso (biprod.isoProd _ _).symm (E.prop_prod _ _ hP1_mem hP2_mem)
    exact E.prop_of_iso (S.mapIso (upperTriangularRegularIsoBiprod K) ≪≫ S.mapBiprod _ _).symm hBip
  exact isClassicalTriangulatedGenerator_bounded
    (additiveClosure_finiteProjectiveRegularObj (A := UpperTriangularTwo K)) hReg_mem

/-- The zeroth cohomology quotient $P_2 / u(P_1)$ of $C(u)$ is not projective over $T_2(K)$. -/
theorem not_projective_quotient_upperTriangularProjIncl :
    ¬ Module.Projective (UpperTriangularTwo K)
      ((upperTriangularProjTwo K).obj ⧸
        LinearMap.range (ModuleCat.Hom.hom (upperTriangularProjIncl K).hom)) := by
  intro hProj
  let mkQ := (LinearMap.range (ModuleCat.Hom.hom (upperTriangularProjIncl K).hom)).mkQ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let gen2 : (upperTriangularProjTwo K).obj :=
    (⟨upperTriangularIdemTwo K, upperTriangularIdemTwo_mul_self K⟩ :
      ↥(upperTriangularProjTwoSubmodule K))
  let v : ↥(upperTriangularProjTwoSubmodule K) := s (mkQ gen2)
  have hv_mk : mkQ v = mkQ gen2 := LinearMap.congr_fun hs (mkQ gen2)
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).mp hv_mk.symm
  have hv11 : (v.val : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
    have h := congr_fun (congr_fun (congrArg (fun z : (upperTriangularProjTwo K).obj ↦
      ((z : ↥(upperTriangularProjTwoSubmodule K)).val : Matrix (Fin 2) (Fin 2) K)) hx) 1) 1
    let x' : ↥(upperTriangularProjOneSubmodule K) := x
    have hx10 := (mem_upperTriangularTwoSubalgebra_iff).mp x'.val.property
    change (((upperTriangularProjInclLinearMap K x').val : Matrix (Fin 2) (Fin 2) K) 1 1) =
      ((gen2 : ↥(upperTriangularProjTwoSubmodule K)).val : Matrix (Fin 2) (Fin 2) K) 1 1 -
        (v.val : Matrix (Fin 2) (Fin 2) K) 1 1 at h
    have hx11 : ((upperTriangularProjInclLinearMap K x').val : Matrix (Fin 2) (Fin 2) K) 1 1 =
        0 := by
      simp [upperTriangularProjInclLinearMap_apply_coe, Matrix.mul_apply, single, hx10]
    rw [hx11] at h
    have hg11 : ((gen2 : ↥(upperTriangularProjTwoSubmodule K)).val :
        Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by simp [gen2, single]
    rw [hg11, eq_comm, sub_eq_zero] at h; exact h.symm
  have hann : upperTriangularUnitOneTwo K • mkQ gen2 = 0 := by
    rw [← mkQ.map_smul]
    refine (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(⟨upperTriangularIdemOne K, upperTriangularIdemOne_mul_self K⟩ :
        ↥(upperTriangularProjOneSubmodule K)), ?_⟩
    change upperTriangularProjInclLinearMap K
      ⟨upperTriangularIdemOne K, upperTriangularIdemOne_mul_self K⟩ =
      upperTriangularUnitOneTwo K •
        (⟨upperTriangularIdemTwo K, upperTriangularIdemTwo_mul_self K⟩ :
          ↥(upperTriangularProjTwoSubmodule K))
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [single]
  have hsv0 : upperTriangularUnitOneTwo K • v = 0 := by
    change upperTriangularUnitOneTwo K • s (mkQ gen2) = 0
    rw [← s.map_smul, hann, map_zero]
  have h01 : ((upperTriangularUnitOneTwo K • v).val : Matrix (Fin 2) (Fin 2) K) 0 1 = 1 := by
    change ((upperTriangularUnitOneTwo K : Matrix (Fin 2) (Fin 2) K) *
      (v.val : Matrix (Fin 2) (Fin 2) K)) 0 1 = 1
    simp [Matrix.mul_apply, single, hv11]
  rw [hsv0] at h01; exact zero_ne_one h01

/-- `TauCeti.aprTiltingComplex K` is not isomorphic in $K^b(\mathrm{proj}\text{-}T_2(K))$ to $Q[0]$
for any $Q \in \mathrm{proj}\text{-}T_2(K)$. -/
theorem isEmpty_aprTiltingComplex_iso_single
    (Q : (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory) :
    IsEmpty (aprTiltingComplex K ≅ (HomotopyCategory.Bounded.singleFunctor _ 0).obj Q) := by
  refine ⟨fun eIso ↦ ?_⟩
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let ι := HomotopyCategory.Bounded.ι C
  let rB : Retract (aprConeComplex K) ((HomotopyCategory.Bounded.singleFunctor C 0).obj Q) :=
    (BinaryBiproduct.bicone _ _).retract_right.trans eIso.retract
  let rK : Retract (HomotopyCategory.twoTerm (upperTriangularProjIncl K))
      ((HomotopyCategory.singleFunctor C 0).obj Q) :=
    (rB.map ι).trans (((HomotopyCategory.Bounded.singleFunctorCompιIso C 0).app Q).retract)
  let eZ := (HomotopyCategory.twoTermZeroIsoSingleZero Q).symm
  obtain ⟨f₁, f₀, hf, hri⟩ := HomotopyCategory.exists_twoTermHom (rK.i ≫ eZ.hom)
  obtain ⟨g₁, g₀, hg, hrr⟩ := HomotopyCategory.exists_twoTermHom (eZ.inv ≫ rK.r)
  have hcomp : (rK.i ≫ eZ.hom) ≫ (eZ.inv ≫ rK.r) =
      𝟙 (HomotopyCategory.twoTerm (upperTriangularProjIncl K)) := by simp [rK.retract]
  rw [hri, hrr, HomotopyCategory.twoTermHom_comp,
    ← HomotopyCategory.twoTermHom_id (upperTriangularProjIncl K),
    HomotopyCategory.twoTermHom_eq_iff] at hcomp
  obtain ⟨h, hh, _⟩ := hcomp
  have hf1 : f₁ = 0 := (isZero_zero C).eq_of_tgt f₁ 0
  have hh0 : h = 0 := hom_upperTriangularProjTwo_projOne_eq_zero K h
  rw [hf1, hh0, zero_comp, comp_zero, zero_add] at hh
  exact not_isZero_upperTriangularProjOne K ((IsZero.iff_id_eq_zero _).mpr hh.symm)

private noncomputable def aprSingleTwoIso :
    (HomotopyCategory.Bounded.ι
      (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory).obj
      ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K)) ≅
      HomotopyCategory.twoTerm
        (0 : (0 : (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory) ⟶
          upperTriangularProjTwo K) :=
  ((HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).app (upperTriangularProjTwo K)) ≪≫
    (HomotopyCategory.twoTermZeroIsoSingleZero (upperTriangularProjTwo K)).symm

private noncomputable def aprConeIso :
    (HomotopyCategory.Bounded.ι
      (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory).obj (aprConeComplex K) ≅
      HomotopyCategory.twoTerm (upperTriangularProjIncl K) :=
  eqToIso rfl

private noncomputable def aprSingleToConeGen :
    (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K) ⟶
      aprConeComplex K :=
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  (HomotopyCategory.Bounded.ι C).preimage
    ((aprSingleTwoIso K).hom ≫
      HomotopyCategory.twoTermHom (0 : (0 : C) ⟶ upperTriangularProjTwo K)
        (upperTriangularProjIncl K) 0 (𝟙 _) (by simp) ≫
      (aprConeIso K).inv)

private lemma aprSingleToConeGen_ne_zero : aprSingleToConeGen K ≠ 0 := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let ι := HomotopyCategory.Bounded.ι C
  intro h0
  have hmap : ι.map (aprSingleToConeGen K) = 0 := by rw [h0, ι.map_zero]
  have hpre : ι.map (aprSingleToConeGen K) =
      (aprSingleTwoIso K).hom ≫
        HomotopyCategory.twoTermHom (0 : (0 : C) ⟶ upperTriangularProjTwo K)
          (upperTriangularProjIncl K) 0 (𝟙 _) (by simp) ≫
        (aprConeIso K).inv := ι.map_preimage _
  rw [hpre] at hmap
  have h1 : HomotopyCategory.twoTermHom (0 : (0 : C) ⟶ upperTriangularProjTwo K)
      (upperTriangularProjIncl K) 0 (𝟙 _) (by simp) = 0 := by
    have h1' := (aprSingleTwoIso K).inv ≫= hmap =≫ (aprConeIso K).hom
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      zero_comp, comp_zero] using h1'
  rw [HomotopyCategory.twoTermHom_eq_zero_iff] at h1
  obtain ⟨h, _, hh0⟩ := h1
  rw [hom_upperTriangularProjTwo_projOne_eq_zero K h, zero_comp] at hh0
  exact not_isZero_upperTriangularProjTwo K ((IsZero.iff_id_eq_zero _).mpr hh0)

private lemma hom_aprCone_single_eq_zero
    (φ : aprConeComplex K ⟶
      (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K)) : φ = 0 := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let ι := HomotopyCategory.Bounded.ι C
  apply ι.map_injective; rw [ι.map_zero]
  let ψ := (aprConeIso K).inv ≫ ι.map φ ≫ (aprSingleTwoIso K).hom
  obtain ⟨f₁, f₀, hcomm, hφ⟩ := HomotopyCategory.exists_twoTermHom ψ
  have hf1 : f₁ = 0 := (isZero_zero C).eq_of_tgt f₁ 0
  let c := upperTriangularProjTwoEndAlgEquiv K (End.of f₀)
  have hf0 : f₀ = c • 𝟙 _ := eq_smul_id_of_end_upperTriangularProjTwo K f₀
  have hc0 : c = 0 := by
    have huc : c • upperTriangularProjIncl K = 0 := by
      simpa [hf0, hf1, Linear.comp_smul, Category.comp_id] using hcomm
    exact (smul_eq_zero.mp huc).resolve_right (upperTriangularProjIncl_ne_zero K)
  have hf0_zero : f₀ = 0 := by rw [hf0, hc0, zero_smul]
  have h0 : (aprConeIso K).inv ≫ ι.map φ ≫ (aprSingleTwoIso K).hom = 0 :=
    hφ.trans (by subst hf1 hf0_zero; exact HomotopyCategory.twoTermHom_zero _ _)
  have h' := (aprConeIso K).hom ≫= h0 =≫ (aprSingleTwoIso K).inv
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    zero_comp, comp_zero] using h'

private lemma exists_smul_id_aprCone (φ : aprConeComplex K ⟶ aprConeComplex K) :
    ∃ k : K, φ = k • 𝟙 (aprConeComplex K) := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let ι := HomotopyCategory.Bounded.ι C
  let ψ := (aprConeIso K).inv ≫ ι.map φ ≫ (aprConeIso K).hom
  obtain ⟨f₁, f₀, hcomm, hφ⟩ := HomotopyCategory.exists_twoTermHom ψ
  let k₁ := upperTriangularProjOneEndAlgEquiv K (End.of f₁)
  let k₀ := upperTriangularProjTwoEndAlgEquiv K (End.of f₀)
  have hf1 : f₁ = k₁ • 𝟙 _ := eq_smul_id_of_end_upperTriangularProjOne K f₁
  have hf0 : f₀ = k₀ • 𝟙 _ := eq_smul_id_of_end_upperTriangularProjTwo K f₀
  have hk : k₀ = k₁ := by
    have hsub : (k₀ - k₁) • upperTriangularProjIncl K = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa [hf1, hf0, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
        using hcomm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (upperTriangularProjIncl_ne_zero K))
  refine ⟨k₀, ι.map_injective ?_⟩
  have hf1' : f₁ = k₀ • 𝟙 _ := by rw [hf1, ← hk]
  have hψ : (aprConeIso K).inv ≫ ι.map φ ≫ (aprConeIso K).hom =
      k₀ • 𝟙 (HomotopyCategory.twoTerm (upperTriangularProjIncl K)) := by
    have hsmul := HomotopyCategory.twoTermHom_smul
      (upperTriangularProjIncl K) (upperTriangularProjIncl K) k₀ (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp])
    rw [HomotopyCategory.twoTermHom_id] at hsmul
    refine hφ.trans (Eq.trans ?_ hsmul.symm)
    exact (HomotopyCategory.twoTermHom_eq_iff _ _ _ _ _ _ _ _).mpr
      ⟨0, by simp [hf1'], by simp [hf0]⟩
  have h' : ι.map φ = k₀ • 𝟙 (ι.obj (aprConeComplex K)) := by
    have h0 := (aprConeIso K).hom ≫= hψ =≫ (aprConeIso K).inv
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp, Linear.comp_smul, Linear.smul_comp] using h0
  rw [ι.map_smul, CategoryTheory.Functor.map_id, h']

private lemma exists_smul_aprSingleToConeGen
    (φ : (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K) ⟶
      aprConeComplex K) : ∃ k : K, φ = k • aprSingleToConeGen K := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let ι := HomotopyCategory.Bounded.ι C
  let ψ := (aprSingleTwoIso K).inv ≫ ι.map φ ≫ (aprConeIso K).hom
  obtain ⟨f₁, f₀, hcomm, hφ⟩ := HomotopyCategory.exists_twoTermHom ψ
  let k := upperTriangularProjTwoEndAlgEquiv K (End.of f₀)
  have hf1 : f₁ = k • (0 : (0 : C) ⟶ upperTriangularProjOne K) :=
    (isZero_zero C).eq_of_src f₁ _
  have hf0 : f₀ = k • 𝟙 _ := eq_smul_id_of_end_upperTriangularProjTwo K f₀
  refine ⟨k, ι.map_injective ?_⟩
  have h1 : (aprSingleTwoIso K).inv ≫ ι.map φ ≫ (aprConeIso K).hom =
      k • HomotopyCategory.twoTermHom (0 : (0 : C) ⟶ upperTriangularProjTwo K)
        (upperTriangularProjIncl K) 0 (𝟙 _) (by simp) := by
    have hsmul := HomotopyCategory.twoTermHom_smul
      (0 : (0 : C) ⟶ upperTriangularProjTwo K) (upperTriangularProjIncl K) k 0 (𝟙 _) (by simp)
    refine hφ.trans (Eq.trans ?_ hsmul.symm)
    exact (HomotopyCategory.twoTermHom_eq_iff _ _ _ _ _ _ _ _).mpr ⟨0, by simp [hf1], by simp [hf0]⟩
  have h2 : ι.map φ = k • ((aprSingleTwoIso K).hom ≫
      HomotopyCategory.twoTermHom (0 : (0 : C) ⟶ upperTriangularProjTwo K)
        (upperTriangularProjIncl K) 0 (𝟙 _) (by simp) ≫
      (aprConeIso K).inv) := by
    have h2' := (aprSingleTwoIso K).hom ≫= h1 =≫ (aprConeIso K).inv
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Linear.comp_smul, Linear.smul_comp] using h2'
  have hpre : ι.map (aprSingleToConeGen K) =
      (aprSingleTwoIso K).hom ≫
        HomotopyCategory.twoTermHom (0 : (0 : C) ⟶ upperTriangularProjTwo K)
          (upperTriangularProjIncl K) 0 (𝟙 _) (by simp) ≫
        (aprConeIso K).inv := ι.map_preimage _
  rw [ι.map_smul, hpre, h2]

private lemma exists_smul_id_singleProjTwo
    (φ : (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K) ⟶
      (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K)) :
    ∃ k : K, φ = k • 𝟙 _ := by
  let S := HomotopyCategory.Bounded.singleFunctor
    (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory 0
  obtain ⟨f, rfl⟩ := S.map_surjective φ
  refine ⟨upperTriangularProjTwoEndAlgEquiv K (End.of f), ?_⟩
  conv_lhs => rw [eq_smul_id_of_end_upperTriangularProjTwo K f]
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

private lemma id_singleProjTwo_ne_zero :
    (𝟙 ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K))) ≠ 0 := by
  let S := HomotopyCategory.Bounded.singleFunctor
    (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory 0
  intro h0
  exact not_isZero_upperTriangularProjTwo K ((IsZero.iff_id_eq_zero _).mpr
    (S.map_injective (by rw [CategoryTheory.Functor.map_id, S.map_zero]; exact h0)))

private lemma id_aprCone_ne_zero : (𝟙 (aprConeComplex K)) ≠ 0 := fun h0 ↦ by
  have h := aprSingleToConeGen K ≫= h0
  rw [Category.comp_id, comp_zero] at h
  exact aprSingleToConeGen_ne_zero K h

/-- Canonical $K$-algebra isomorphism
$T_2(K) \xrightarrow{\sim}
\mathrm{End}_{K^b(\mathrm{proj}\text{-}T_2(K))}(T_{\mathrm{APR}})^{\mathrm{op}}$. -/
noncomputable def aprTiltingEndOpAlgEquiv :
    UpperTriangularTwo K ≃ₐ[K] (End (aprTiltingComplex K))ᵐᵒᵖ :=
  biprodEndOpAlgEquivUpperTriangularTwoOfSpan K
    (id_singleProjTwo_ne_zero K) (exists_smul_id_singleProjTwo K)
    (aprSingleToConeGen_ne_zero K) (exists_smul_aprSingleToConeGen K)
    (id_aprCone_ne_zero K) (exists_smul_id_aprCone K)
    (hom_aprCone_single_eq_zero K)

@[simp, grind =]
theorem aprTiltingEndOpAlgEquiv_idemOne :
    ((aprTiltingEndOpAlgEquiv K (upperTriangularIdemOne K)).unop :
      End (aprTiltingComplex K)).asHom =
      biprod.desc (biprod.lift (𝟙 _) 0) 0 :=
  biprodEndOpAlgEquivUpperTriangularTwoOfSpan_idemOne K _ _ _ _ _ _ _

@[simp, grind =]
theorem aprTiltingEndOpAlgEquiv_idemTwo :
    ((aprTiltingEndOpAlgEquiv K (upperTriangularIdemTwo K)).unop :
      End (aprTiltingComplex K)).asHom =
      biprod.desc 0 (biprod.lift 0 (𝟙 _)) :=
  biprodEndOpAlgEquivUpperTriangularTwoOfSpan_idemTwo K _ _ _ _ _ _ _

end APRTilting

/-! ### 3. Strictly Silting Complex $S = P_1[-1] \oplus P_2[0]$ -/

section StrictlySilting
variable (K : Type u) [Field K]

/-- The strictly silting complex $S := P_1[-1] \oplus P_2[0]$ in
$K^b(\mathrm{proj}\text{-}T_2(K))$. -/
@[expose] noncomputable def strictlySiltingComplex :
    HomotopyCategory.Bounded (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory :=
  ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjOne K))⟦(-1 : ℤ)⟧ ⊞
    (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K)

theorem strictlySiltingComplex_def :
    strictlySiltingComplex K =
      (((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjOne K))⟦(-1 : ℤ)⟧ ⊞
        (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K)) := rfl

private lemma isPretilting_boundedSingle {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) (n : ℤ) :
    IsPretilting ((HomotopyCategory.Bounded.singleFunctor C n).obj X) := by
  rw [← isPretilting_map_iff (HomotopyCategory.Bounded.ι C)]
  exact (isPretilting_iff_of_iso
    ((HomotopyCategory.Bounded.singleFunctorCompιIso C n).app X)).mpr
      (HomotopyCategory.isPretilting_singleFunctor_obj X n)

/-- `TauCeti.strictlySiltingComplex K` is presilting in $K^b(\mathrm{proj}\text{-}T_2(K))$. -/
theorem isPresilting_strictlySiltingComplex : IsPresilting (strictlySiltingComplex K) := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let F := HomotopyCategory.Bounded.singleFunctor C
  let e1 : (F 0).obj (upperTriangularProjOne K)⟦(-1 : ℤ)⟧ ≅ (F 1).obj (upperTriangularProjOne K) :=
    ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (-1 : ℤ) 1 0 (by omega)).app _
  rw [strictlySiltingComplex_def, isPresilting_iff_of_iso (biprod.mapIso e1 (Iso.refl _)),
    isPresilting_biprod_iff]
  refine ⟨(isPretilting_boundedSingle _ 1).isPresilting,
    (isPretilting_boundedSingle _ 0).isPresilting, fun n hn φ ↦ ?_, fun n hn φ ↦ ?_⟩
  · exact hom_boundedSingle_shift_eq_zero_of_ne (by omega) φ
  · by_cases hn1 : n = 1
    · subst hn1
      let eShift : ((F 1).obj (upperTriangularProjOne K))⟦(1 : ℤ)⟧ ≅
          (F 0).obj (upperTriangularProjOne K) :=
        ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (1 : ℤ) 0 1 (by omega)).app _
      obtain ⟨g, hg⟩ := (F 0).map_surjective (φ ≫ eShift.hom)
      have h0 : φ ≫ eShift.hom = 0 := by
        rw [← hg, hom_upperTriangularProjTwo_projOne_eq_zero K g, Functor.map_zero]
      rw [← Category.comp_id φ, ← eShift.hom_inv_id, ← Category.assoc, h0, zero_comp]
    · exact hom_boundedSingle_shift_eq_zero_of_ne (by omega) φ

/-- `TauCeti.strictlySiltingComplex K` is a silting object in $K^b(\mathrm{proj}\text{-}T_2(K))$. -/
theorem isSilting_strictlySiltingComplex : IsSilting (strictlySiltingComplex K) := by
  refine ⟨isPresilting_strictlySiltingComplex K, ?_⟩
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let S := HomotopyCategory.Bounded.singleFunctor C 0
  let E := (ObjectProperty.singleton (strictlySiltingComplex K)).triangEnvelope
  have : (ObjectProperty.singleton (strictlySiltingComplex K)).Nonempty :=
    ⟨strictlySiltingComplex K, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hS_mem : E (strictlySiltingComplex K) :=
    (ObjectProperty.singleton _).le_triangEnvelope _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hP1Shift_mem : E ((S.obj (upperTriangularProjOne K))⟦(-1 : ℤ)⟧) :=
    E.prop_of_retract (BinaryBiproduct.bicone _ _).retract_left hS_mem
  have hP2_mem : E (S.obj (upperTriangularProjTwo K)) :=
    E.prop_of_retract (BinaryBiproduct.bicone _ _).retract_right hS_mem
  have hP1_mem : E (S.obj (upperTriangularProjOne K)) :=
    E.prop_of_iso ((shiftFunctorCompIsoId _ (-1 : ℤ) (1 : ℤ) (by omega)).app _)
      (E.le_shift (1 : ℤ) _ hP1Shift_mem)
  have hReg_mem : E (S.obj (finiteProjectiveRegularObj (UpperTriangularTwo K))) := by
    let _ : PreservesBinaryBiproducts S := preservesBinaryBiproducts_of_preservesBiproducts S
    have hBip : E (S.obj (upperTriangularProjOne K) ⊞ S.obj (upperTriangularProjTwo K)) :=
      E.prop_of_iso (biprod.isoProd _ _).symm (E.prop_prod _ _ hP1_mem hP2_mem)
    exact E.prop_of_iso (S.mapIso (upperTriangularRegularIsoBiprod K) ≪≫ S.mapBiprod _ _).symm hBip
  exact isClassicalTriangulatedGenerator_bounded
    (additiveClosure_finiteProjectiveRegularObj (A := UpperTriangularTwo K)) hReg_mem

/-- Canonical $K$-linear isomorphism
$\mathrm{Hom}_{K^b(\mathrm{proj}\text{-}T_2(K))}(S, S[-1]) \xrightarrow{\sim} K$ witnessing the
one-dimensional negative-degree morphism space $\mathrm{Hom}(S, S[-1]) \cong
\mathrm{Hom}_{T_2(K)}(P_1, P_2) \cong K$. -/
noncomputable def strictlySiltingHomShiftNegOneLinearEquiv :
    (strictlySiltingComplex K ⟶ (strictlySiltingComplex K)⟦(-1 : ℤ)⟧) ≃ₗ[K] K := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let F := HomotopyCategory.Bounded.singleFunctor C
  let X₁ := (F 0).obj (upperTriangularProjOne K)⟦(-1 : ℤ)⟧
  let X₂ := (F 0).obj (upperTriangularProjTwo K)
  let eX₁ : X₁ ≅ (F 1).obj (upperTriangularProjOne K) :=
    ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (-1 : ℤ) 1 0 (by omega)).app _
  let eX₂Shift : X₂⟦(-1 : ℤ)⟧ ≅ (F 1).obj (upperTriangularProjTwo K) :=
    ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (-1 : ℤ) 1 0 (by omega)).app _
  have h11 : ∀ f : X₁ ⟶ X₁⟦(-1 : ℤ)⟧, f = 0 := fun f ↦ by
    have h0 := hom_boundedSingle_shift_eq_zero_of_ne (by omega)
      (eX₁.inv ≫ f ≫ (shiftFunctor _ (-1 : ℤ)).map eX₁.hom)
    have h' := eX₁.hom ≫= h0 =≫ (shiftFunctor _ (-1 : ℤ)).map eX₁.inv
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, eX₁.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, zero_comp, comp_zero] using h'
  have h21 : ∀ f : X₂ ⟶ X₁⟦(-1 : ℤ)⟧, f = 0 := fun f ↦ by
    have h0 := hom_boundedSingle_shift_eq_zero_of_ne (by omega)
      (f ≫ (shiftFunctor _ (-1 : ℤ)).map eX₁.hom)
    have h' := h0 =≫ (shiftFunctor _ (-1 : ℤ)).map eX₁.inv
    simpa only [Category.assoc, ← Functor.map_comp, eX₁.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, zero_comp, comp_zero] using h'
  have h22 : ∀ f : X₂ ⟶ X₂⟦(-1 : ℤ)⟧, f = 0 :=
    hom_boundedSingle_shift_eq_zero_of_ne (by omega)
  exact (biprodShiftCornerLinearEquiv K h11 h21 h22).trans <|
    (Linear.homCongr K eX₁ eX₂Shift).trans <|
      ((F 1).homLinearEquiv K _ _).symm.trans (upperTriangularHomOneTwoLinearEquiv K)

/-- `Hom(S, S[-1])` is nontrivial over any field $K$. -/
instance instNontrivialHomStrictlySiltingShiftNegOne :
    Nontrivial (strictlySiltingComplex K ⟶ (strictlySiltingComplex K)⟦(-1 : ℤ)⟧) :=
  (strictlySiltingHomShiftNegOneLinearEquiv K).toEquiv.nontrivial

/-- `TauCeti.strictlySiltingComplex K` is not pretilting because
$\mathrm{Hom}(S, S[-1]) \neq \{0\}$. -/
theorem not_isPretilting_strictlySiltingComplex : ¬ IsPretilting (strictlySiltingComplex K) := by
  intro hPre
  have : Nontrivial (strictlySiltingComplex K ⟶ (strictlySiltingComplex K)⟦(-1 : ℤ)⟧) :=
    instNontrivialHomStrictlySiltingShiftNegOne K
  obtain ⟨f, g, hfg⟩ := exists_pair_ne
    (strictlySiltingComplex K ⟶ (strictlySiltingComplex K)⟦(-1 : ℤ)⟧)
  exact hfg ((hPre (-1) (by omega) f).trans (hPre (-1) (by omega) g).symm)

/-- `TauCeti.strictlySiltingComplex K` is not tilting in $K^b(\mathrm{proj}\text{-}T_2(K))$. -/
theorem not_isTilting_strictlySiltingComplex : ¬ IsTilting (strictlySiltingComplex K) :=
  fun hTilt ↦ not_isPretilting_strictlySiltingComplex K hTilt.isPretilting

private lemma hom_shiftNegOneProjOne_projTwo_eq_zero
    (f : ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjOne K))⟦(-1 : ℤ)⟧ ⟶
      (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K)) : f = 0 := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let eX₁ := ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (-1 : ℤ) 1 0 (by omega)).app
    (upperTriangularProjOne K)
  have h0 := hom_boundedSingle_eq_zero_of_ne (by omega) (eX₁.inv ≫ f)
  simpa using eX₁.hom ≫= h0

private lemma hom_projTwo_shiftNegOneProjOne_eq_zero
    (g : (HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjTwo K) ⟶
      ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjOne K))⟦(-1 : ℤ)⟧) :
    g = 0 := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let eX₁ := ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (-1 : ℤ) 1 0 (by omega)).app
    (upperTriangularProjOne K)
  have h0 := hom_boundedSingle_eq_zero_of_ne (by omega) (g ≫ eX₁.hom)
  simpa using h0 =≫ eX₁.inv

private lemma exists_smul_id_shiftNegOneProjOne
    (φ : ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjOne K))⟦(-1 : ℤ)⟧ ⟶
      ((HomotopyCategory.Bounded.singleFunctor _ 0).obj (upperTriangularProjOne K))⟦(-1 : ℤ)⟧) :
    ∃ k : K, φ = k • 𝟙 _ := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let F := HomotopyCategory.Bounded.singleFunctor C
  let eX₁ := ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (-1 : ℤ) 1 0 (by omega)).app
    (upperTriangularProjOne K)
  obtain ⟨f, hf⟩ := (F 1).map_surjective (eX₁.inv ≫ φ ≫ eX₁.hom)
  refine ⟨upperTriangularProjOneEndAlgEquiv K (End.of f), ?_⟩
  have hf' : eX₁.inv ≫ φ ≫ eX₁.hom = upperTriangularProjOneEndAlgEquiv K (End.of f) • 𝟙 _ := by
    rw [← hf]
    conv_lhs => rw [eq_smul_id_of_end_upperTriangularProjOne K f]
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  have h' := eX₁.hom ≫= hf' =≫ eX₁.inv
  simpa [Category.assoc, Linear.smul_comp, Linear.comp_smul] using h'

private lemma id_shiftNegOneProjOne_ne_zero :
    (𝟙 (((HomotopyCategory.Bounded.singleFunctor _ 0).obj
      (upperTriangularProjOne K))⟦(-1 : ℤ)⟧)) ≠ 0 := by
  let C := (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
  let F := HomotopyCategory.Bounded.singleFunctor C
  let eX₁ := ((HomotopyCategory.Bounded.singleFunctors C).shiftIso (-1 : ℤ) 1 0 (by omega)).app
    (upperTriangularProjOne K)
  intro h0
  have h1 : 𝟙 ((F 1).obj (upperTriangularProjOne K)) = 0 := by
    simpa using eX₁.inv ≫= h0 =≫ eX₁.hom
  exact not_isZero_upperTriangularProjOne K ((IsZero.iff_id_eq_zero _).mpr
    ((F 1).map_injective (by rw [CategoryTheory.Functor.map_id, (F 1).map_zero]; exact h1)))

/-- Canonical $K$-algebra isomorphism
$K \times K \xrightarrow{\sim} \mathrm{End}_{K^b(\mathrm{proj}\text{-}T_2(K))}(S)^{\mathrm{op}}$. -/
noncomputable def strictlySiltingEndOpAlgEquiv :
    (K × K) ≃ₐ[K] (End (strictlySiltingComplex K))ᵐᵒᵖ :=
  biprodEndOpAlgEquivProdOfSpan K
    (id_shiftNegOneProjOne_ne_zero K) (exists_smul_id_shiftNegOneProjOne K)
    (id_singleProjTwo_ne_zero K) (exists_smul_id_singleProjTwo K)
    (hom_shiftNegOneProjOne_projTwo_eq_zero K) (hom_projTwo_shiftNegOneProjOne_eq_zero K)

@[simp, grind =]
theorem strictlySiltingEndOpAlgEquiv_fstIdem :
    ((strictlySiltingEndOpAlgEquiv K (1, 0)).unop :
      End (strictlySiltingComplex K)).asHom =
      biprod.desc (biprod.lift (𝟙 _) 0) 0 :=
  biprodEndOpAlgEquivProdOfSpan_fstIdem K _ _ _ _ _ _

@[simp, grind =]
theorem strictlySiltingEndOpAlgEquiv_sndIdem :
    ((strictlySiltingEndOpAlgEquiv K (0, 1)).unop :
      End (strictlySiltingComplex K)).asHom =
      biprod.desc 0 (biprod.lift 0 (𝟙 _)) :=
  biprodEndOpAlgEquivProdOfSpan_sndIdem K _ _ _ _ _ _

end StrictlySilting

/-! ### 4. Concrete Rational Separation Witnesses -/

section RationalWitnesses

/-- Concrete positive tilting witness over $\mathbb{Q}$: `aprTiltingComplex ℚ` is a tilting object
not isomorphic to any single-degree projective $Q[0]$, whereas `strictlySiltingComplex ℚ` is a
silting object that fails to be tilting. -/
theorem exists_tilting_and_strictlySilting_rat :
    (∃ T : HomotopyCategory.Bounded
        (finiteProjectiveModules (UpperTriangularTwo ℚ)).FullSubcategory,
      IsTilting T ∧
        ∀ Q : (finiteProjectiveModules (UpperTriangularTwo ℚ)).FullSubcategory,
          IsEmpty (T ≅ (HomotopyCategory.Bounded.singleFunctor _ 0).obj Q)) ∧
    (∃ S : HomotopyCategory.Bounded
        (finiteProjectiveModules (UpperTriangularTwo ℚ)).FullSubcategory,
      IsSilting S ∧ ¬ IsTilting S) :=
  ⟨⟨aprTiltingComplex ℚ, isTilting_aprTiltingComplex ℚ, isEmpty_aprTiltingComplex_iso_single ℚ⟩,
   ⟨strictlySiltingComplex ℚ, isSilting_strictlySiltingComplex ℚ,
     not_isTilting_strictlySiltingComplex ℚ⟩⟩

/-- Over any field $K$, the upper-triangular $2 \times 2$ matrix algebra $T_2(K)$ and the product
algebra $K \times K$ are not $K$-linearly derived Morita equivalent, even though
$\mathrm{SplitK0}(\mathrm{proj}\text{-}T_2(K)) \cong \mathbb{Z}^2 \cong
\mathrm{SplitK0}(\mathrm{proj}\text{-}(K \times K))$. -/
theorem not_isDerivedMoritaEquivalent_upperTriangularTwo_prod (K : Type u) [Field K] :
    ¬ IsDerivedMoritaEquivalent K (UpperTriangularTwo K) (K × K) :=
  not_isDerivedMoritaEquivalent_prod fun _ hc ↦
    isIdempotentElem_center_upperTriangularTwo_iff.mp hc

/-- Symmetric form of `not_isDerivedMoritaEquivalent_upperTriangularTwo_prod`: the opposite
endomorphism $K$-algebra $K \times K$ of the strictly silting complex $S = P_1[-1] \oplus P_2[0]$ is
not $K$-linearly derived Morita equivalent to $T_2(K)$. -/
theorem not_isDerivedMoritaEquivalent_prod_upperTriangularTwo (K : Type u) [Field K] :
    ¬ IsDerivedMoritaEquivalent K (K × K) (UpperTriangularTwo K) :=
  fun h ↦ not_isDerivedMoritaEquivalent_upperTriangularTwo_prod K h.symm

end RationalWitnesses

end TauCeti
