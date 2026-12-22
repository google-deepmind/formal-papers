module

public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import PaperLib.RepresentationTheory.SiltingMutation.TwoTerm

/-!
# Shifted Morphism Formulas and Bounded Two-Term Subcategory

This module computes shifted morphism groups and modules between two-term homotopy complexes
`HomotopyCategory.twoTerm` in degrees `-1`, `+1`, and `|n| ≥ 2` in `K(C)`, derives single-degree
criteria for `CategoryTheory.Triangulated.IsPresilting` and
`CategoryTheory.Triangulated.IsPretilting`, and lifts the two-term object, morphism,
distinguished-triangle, and shifted-Hom calculus to `TauCeti.HomotopyCategory.Bounded C` and its
two-term subcategory `K^{[-1,0]}(C)` (`TauCeti.HomotopyCategory.Bounded.IsTwoTerm`).

## Main declarations

* `HomotopyCategory.twoTermNegShiftAddSubgroup`, `HomotopyCategory.twoTermNegShiftSubmodule`,
  `HomotopyCategory.twoTermHomShiftNegOneOf`, `HomotopyCategory.twoTermHomShiftNegOneAddEquiv`,
  `HomotopyCategory.twoTermHomShiftNegOneLinearEquiv`: Xie–Yang–Zhang degree-`(-1)` shifted-Hom
  subgroup/submodule `{ u : T₀ ⟶ U₁ | dT ≫ u = 0 ∧ u ≫ dU = 0 }` and equivalences with
  `twoTerm dT ⟶ (twoTerm dU)⟦-1⟧`.
* `HomotopyCategory.twoTermShiftOneAddSubgroup`, `HomotopyCategory.twoTermShiftOneSubmodule`,
  `HomotopyCategory.twoTermHomShiftOneAddHom`, `HomotopyCategory.twoTermHomShiftOneLinearMap`,
  `HomotopyCategory.twoTermHomShiftOneQuotAddEquiv`,
  `HomotopyCategory.twoTermHomShiftOneQuotLinearEquiv`,
  `HomotopyCategory.forall_hom_twoTerm_shift_one_eq_zero_iff`: degree-`(+1)` quotient formulas.
* `HomotopyCategory.hom_twoTerm_shift_eq_zero_of_ge_two`,
  `HomotopyCategory.hom_twoTerm_shift_eq_zero_of_le_neg_two`,
  `HomotopyCategory.isPresilting_twoTerm_iff`, `HomotopyCategory.isPretilting_twoTerm_iff`:
  higher-shift vanishing (`|n| ≥ 2`) and single-degree presilting/pretilting criteria.
* `CochainComplex.twoTermZeroRightIsoSingleZeroShiftOne`,
  `TauCeti.HomotopyCategory.Bounded.IsTwoTerm`, `TauCeti.HomotopyCategory.Bounded.twoTerm`,
  `TauCeti.HomotopyCategory.Bounded.twoTermHom`,
  `TauCeti.HomotopyCategory.Bounded.twoTermZeroIsoSingleZero`,
  `TauCeti.HomotopyCategory.Bounded.twoTermZeroRightIsoSingleZeroShiftOne`,
  `TauCeti.HomotopyCategory.Bounded.twoTermDistinguishedTriangle`, and bounded shifted-Hom APIs.
* `ModuleCat.mulTwoZModFourEnd`,
  `TauCeti.HomotopyCategory.Bounded.nontrivial_twoTerm_mulTwoZModFourEnd_shift_neg_one`,
  `TauCeti.HomotopyCategory.Bounded.not_isPretilting_twoTerm_mulTwoZModFourEnd`: domain-authentic
  `ModuleCat.{0} (ZMod 4)` non-vacuity witnesses.

## References

* Jing He, Panyue Zhou, *A negative answer to a question on tilting objects and two-term
  complexes*, arXiv:2609.02023 (2026) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ZeroObject

namespace CochainComplex
section ZeroRight
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- Outside degree `-1`, every term of `CochainComplex.twoTerm (0 : P₁ ⟶ 0)` is a zero object. -/
lemma isZero_twoTerm_zero_right_of_ne_neg_one (P₁ : C) {i : ℤ} (hi1 : i ≠ -1) :
    IsZero ((twoTerm (0 : P₁ ⟶ (0 : C))).X i) :=
  if hi0 : i = 0 then hi0 ▸ (isZero_zero C).of_iso (twoTermXZeroIso _)
  else isZero_twoTerm_X_of_ne (0 : P₁ ⟶ (0 : C)) hi1 hi0

private lemma isZero_single_zero_shift_one_of_ne_neg_one (P₁ : C) {i : ℤ} (hi1 : i ≠ -1) :
    IsZero ((((singleFunctor C 0).obj P₁)⟦(1 : ℤ)⟧).X i) :=
  (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₁ (i + 1) (by omega)).of_iso
    (eqToIso (shiftFunctor_obj_X' ((singleFunctor C 0).obj P₁) 1 i))

/-- Canonical cochain isomorphism identifying $\mathrm{twoTerm}(0 : P_1 \to 0)$ with
$(P_1[0])[1]$. -/
noncomputable def twoTermZeroRightIsoSingleZeroShiftOne (P₁ : C) :
    twoTerm (0 : P₁ ⟶ (0 : C)) ≅ ((singleFunctor C 0).obj P₁)⟦(1 : ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ if hi1 : i = -1 then
        eqToIso ((congrArg (twoTerm (0 : P₁ ⟶ (0 : C))).X hi1).trans (twoTerm_X_neg_one _)) ≪≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₁).symm ≪≫
          (shiftFunctorObjXIso ((singleFunctor C 0).obj P₁) 1 i 0 (by omega)).symm
      else (isZero_twoTerm_zero_right_of_ne_neg_one P₁ hi1).iso
        (isZero_single_zero_shift_one_of_ne_neg_one P₁ hi1))
    (fun i j hij ↦ by
      have hj : i + 1 = j := hij
      by_cases hi1 : i = -1
      · subst hi1; obtain rfl : j = 0 := by omega
        exact (isZero_single_zero_shift_one_of_ne_neg_one P₁ (by omega)).eq_of_tgt _ _
      · exact (isZero_twoTerm_zero_right_of_ne_neg_one P₁ hi1).eq_of_src _ _)

@[simp, grind =]
lemma twoTermZeroRightIsoSingleZeroShiftOne_hom_f_zero (P₁ : C) :
    (twoTermZeroRightIsoSingleZeroShiftOne P₁).hom.f 0 = 0 :=
  (isZero_twoTerm_zero_right_of_ne_neg_one P₁ (by omega)).eq_of_src _ _

end ZeroRight
end CochainComplex

namespace HomotopyCategory
section ShiftSubgroups
variable {C : Type*} [Category* C] [Preadditive C]

/-- Additive subgroup `{ u : T₀ ⟶ U₁ | dT ≫ u = 0 ∧ u ≫ dU = 0 }` of morphisms annihilated by
pre-composition with `dT` and post-composition with `dU`. -/
def twoTermNegShiftAddSubgroup {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    AddSubgroup (T₀ ⟶ U₁) where
  carrier := { u : T₀ ⟶ U₁ | dT ≫ u = 0 ∧ u ≫ dU = 0 }
  zero_mem' := ⟨comp_zero, zero_comp⟩
  add_mem' {u v} hu hv := ⟨by rw [Preadditive.comp_add, hu.1, hv.1, add_zero],
    by rw [Preadditive.add_comp, hu.2, hv.2, add_zero]⟩
  neg_mem' {u} hu := ⟨by rw [Preadditive.comp_neg, hu.1, neg_zero],
    by rw [Preadditive.neg_comp, hu.2, neg_zero]⟩

@[simp, grind =]
lemma mem_twoTermNegShiftAddSubgroup_iff {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (u : T₀ ⟶ U₁) : u ∈ twoTermNegShiftAddSubgroup dT dU ↔ dT ≫ u = 0 ∧ u ≫ dU = 0 := Iff.rfl

/-- Carrier set unfolding of `HomotopyCategory.twoTermNegShiftAddSubgroup`. -/
theorem twoTermNegShiftAddSubgroup_def {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTermNegShiftAddSubgroup dT dU : Set (T₀ ⟶ U₁)) =
      { u : T₀ ⟶ U₁ | dT ≫ u = 0 ∧ u ≫ dU = 0 } :=
  Set.ext (mem_twoTermNegShiftAddSubgroup_iff dT dU)

/-- `K`-submodule `{ u : T₀ ⟶ U₁ | dT ≫ u = 0 ∧ u ≫ dU = 0 }`. -/
def twoTermNegShiftSubmodule (K : Type*) [Semiring K] [Linear K C] {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) : Submodule K (T₀ ⟶ U₁) where
  carrier := { u : T₀ ⟶ U₁ | dT ≫ u = 0 ∧ u ≫ dU = 0 }
  zero_mem' := ⟨comp_zero, zero_comp⟩
  add_mem' {u v} hu hv := ⟨by rw [Preadditive.comp_add, hu.1, hv.1, add_zero],
    by rw [Preadditive.add_comp, hu.2, hv.2, add_zero]⟩
  smul_mem' c {u} hu := ⟨by rw [Linear.comp_smul, hu.1, smul_zero],
    by rw [Linear.smul_comp, hu.2, smul_zero]⟩

@[simp, grind =]
lemma mem_twoTermNegShiftSubmodule_iff (K : Type*) [Semiring K] [Linear K C] {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (u : T₀ ⟶ U₁) :
    u ∈ twoTermNegShiftSubmodule K dT dU ↔ dT ≫ u = 0 ∧ u ≫ dU = 0 := Iff.rfl

/-- Carrier set unfolding of `HomotopyCategory.twoTermNegShiftSubmodule`. -/
theorem twoTermNegShiftSubmodule_def (K : Type*) [Semiring K] [Linear K C] {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTermNegShiftSubmodule K dT dU : Set (T₀ ⟶ U₁)) =
      { u : T₀ ⟶ U₁ | dT ≫ u = 0 ∧ u ≫ dU = 0 } :=
  Set.ext (mem_twoTermNegShiftSubmodule_iff K dT dU)

/-- Additive subgroup `{ w : T₁ ⟶ U₀ | ∃ f₁ f₀, w = f₁ ≫ dU + dT ≫ f₀ }`. -/
def twoTermShiftOneAddSubgroup {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    AddSubgroup (T₁ ⟶ U₀) where
  carrier := { w : T₁ ⟶ U₀ | ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ }
  zero_mem' := ⟨0, 0, by rw [zero_comp, comp_zero, add_zero]⟩
  add_mem' := fun ⟨f₁, f₀, hf⟩ ⟨g₁, g₀, hg⟩ ↦ ⟨f₁ + g₁, f₀ + g₀, by
    rw [hf, hg, Preadditive.add_comp, Preadditive.comp_add, add_add_add_comm]⟩
  neg_mem' := fun ⟨f₁, f₀, hf⟩ ↦ ⟨-f₁, -f₀, by
    rw [hf, Preadditive.neg_comp, Preadditive.comp_neg, neg_add]⟩

@[simp, grind =]
lemma mem_twoTermShiftOneAddSubgroup_iff {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (w : T₁ ⟶ U₀) : w ∈ twoTermShiftOneAddSubgroup dT dU ↔
      ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ := Iff.rfl

/-- Carrier set unfolding of `HomotopyCategory.twoTermShiftOneAddSubgroup`. -/
theorem twoTermShiftOneAddSubgroup_def {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTermShiftOneAddSubgroup dT dU : Set (T₁ ⟶ U₀)) =
      { w : T₁ ⟶ U₀ | ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ } :=
  Set.ext (mem_twoTermShiftOneAddSubgroup_iff dT dU)

/-- `K`-submodule `{ w : T₁ ⟶ U₀ | ∃ f₁ f₀, w = f₁ ≫ dU + dT ≫ f₀ }`. -/
def twoTermShiftOneSubmodule (K : Type*) [Semiring K] [Linear K C] {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) : Submodule K (T₁ ⟶ U₀) where
  carrier := { w : T₁ ⟶ U₀ | ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ }
  zero_mem' := ⟨0, 0, by rw [zero_comp, comp_zero, add_zero]⟩
  add_mem' := fun ⟨f₁, f₀, hf⟩ ⟨g₁, g₀, hg⟩ ↦ ⟨f₁ + g₁, f₀ + g₀, by
    rw [hf, hg, Preadditive.add_comp, Preadditive.comp_add, add_add_add_comm]⟩
  smul_mem' := fun c _ ⟨f₁, f₀, hf⟩ ↦ ⟨c • f₁, c • f₀, by
    rw [hf, smul_add, Linear.smul_comp, Linear.comp_smul]⟩

@[simp, grind =]
lemma mem_twoTermShiftOneSubmodule_iff (K : Type*) [Semiring K] [Linear K C] {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (w : T₁ ⟶ U₀) : w ∈ twoTermShiftOneSubmodule K dT dU ↔
      ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ := Iff.rfl

/-- Carrier set unfolding of `HomotopyCategory.twoTermShiftOneSubmodule`. -/
theorem twoTermShiftOneSubmodule_def (K : Type*) [Semiring K] [Linear K C] {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTermShiftOneSubmodule K dT dU : Set (T₁ ⟶ U₀)) =
      { w : T₁ ⟶ U₀ | ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ } :=
  Set.ext (mem_twoTermShiftOneSubmodule_iff K dT dU)

end ShiftSubgroups

section ShiftedHomFormulas
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

private lemma isZero_twoTerm_shift_X {P₁ P₀ : C} (d : P₁ ⟶ P₀) (n i : ℤ)
    (h1 : i + n ≠ -1) (h0 : i + n ≠ 0) : IsZero (((CochainComplex.twoTerm d)⟦n⟧).X i) :=
  (CochainComplex.isZero_twoTerm_X_of_ne d h1 h0).of_iso
    (eqToIso (CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm d) n i))

private lemma twoTerm_shift_d_eq {P₁ P₀ : C} (d : P₁ ⟶ P₀) (n i j : ℤ)
    (hi : i + n = -1) (hj : j + n = 0) :
    ((CochainComplex.twoTerm d)⟦n⟧).d i j =
      n.negOnePow • (eqToHom ((CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm d) n i
        ).trans ((congrArg (CochainComplex.twoTerm d).X hi).trans
          (CochainComplex.twoTerm_X_neg_one d))) ≫ d ≫
        eqToHom ((CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm d) n j).trans
          ((congrArg (CochainComplex.twoTerm d).X hj).trans
            (CochainComplex.twoTerm_X_zero d))).symm) := by
  rw [CochainComplex.shiftFunctor_obj_d']
  have hd : (CochainComplex.twoTerm d).d (i + n) (j + n) =
      eqToHom ((congrArg (CochainComplex.twoTerm d).X hi).trans
        (CochainComplex.twoTerm_X_neg_one d)) ≫ d ≫
      eqToHom ((congrArg (CochainComplex.twoTerm d).X hj).trans
        (CochainComplex.twoTerm_X_zero d)).symm := by
    revert hi hj; generalize i + n = a, j + n = b; rintro rfl rfl
    exact CochainComplex.twoTerm_d_neg_one_zero_eq d
  rw [hd]

private noncomputable def twoTermShiftIso {P₁ P₀ : C} (d : P₁ ⟶ P₀) (n : ℤ) :
    (twoTerm d)⟦n⟧ ≅ (quotient C (.up ℤ)).obj ((CochainComplex.twoTerm d)⟦n⟧) :=
  (shiftFunctor _ n).mapIso (eqToIso (twoTerm_def d)) ≪≫
    (((quotient C (.up ℤ)).commShiftIso n).app (CochainComplex.twoTerm d)).symm

private noncomputable def cochainTwoTermHomShiftNegOneOf {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀} (u : T₀ ⟶ U₁) (hT : dT ≫ u = 0) (hU : u ≫ dU = 0) :
    CochainComplex.twoTerm dT ⟶ (CochainComplex.twoTerm dU)⟦(-1 : ℤ)⟧ where
  f i := if hi : i = 0 then
      eqToHom ((congrArg (CochainComplex.twoTerm dT).X hi).trans
        (CochainComplex.twoTerm_X_zero dT)) ≫ u ≫
      eqToHom ((congrArg ((CochainComplex.twoTerm dU)⟦(-1 : ℤ)⟧).X hi).trans
        ((CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) (-1) 0).trans
          (CochainComplex.twoTerm_X_neg_one dU))).symm
    else 0
  comm' i j hij := by
    have hj : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1; obtain rfl : j = 0 := by omega
      have hne : ¬((-1 : ℤ) = 0) := by omega
      simp only [hne, dite_false, zero_comp, dite_true, CochainComplex.twoTerm_d_neg_one_zero_eq,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc dT u, hT, zero_comp, comp_zero]
    · by_cases hi0 : i = 0
      · subst hi0; obtain rfl : j = 1 := by omega
        have hne : ¬((1 : ℤ) = 0) := by omega
        simp only [dite_true, hne, dite_false, comp_zero,
          twoTerm_shift_d_eq dU (-1) 0 1 (by omega) (by omega), Units.smul_def,
          Preadditive.comp_zsmul, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [← Category.assoc u dU, hU, zero_comp, comp_zero, smul_zero]
      · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _

/-- Explicit morphism `twoTerm dT ⟶ (twoTerm dU)⟦-1⟧` in `K(C)` induced in degree `0` by a
morphism `u : T₀ ⟶ U₁` satisfying `dT ≫ u = 0` and `u ≫ dU = 0`. -/
noncomputable def twoTermHomShiftNegOneOf {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (u : T₀ ⟶ U₁) (hT : dT ≫ u = 0) (hU : u ≫ dU = 0) :
    twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧ :=
  eqToHom (twoTerm_def dT) ≫ (quotient C (.up ℤ)).map (cochainTwoTermHomShiftNegOneOf u hT hU) ≫
    (twoTermShiftIso dU (-1 : ℤ)).inv

private noncomputable def cochainTwoTermFShiftNegOne {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (ψ : CochainComplex.twoTerm dT ⟶ (CochainComplex.twoTerm dU)⟦(-1 : ℤ)⟧) :
    twoTermNegShiftAddSubgroup dT dU :=
  let hX0 : (CochainComplex.twoTerm dT).X 0 = T₀ := CochainComplex.twoTerm_X_zero dT
  let hU0 : ((CochainComplex.twoTerm dU)⟦(-1 : ℤ)⟧).X 0 = U₁ :=
    (CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) (-1) 0).trans
      (CochainComplex.twoTerm_X_neg_one dU)
  let u : T₀ ⟶ U₁ := eqToHom hX0.symm ≫ ψ.f 0 ≫ eqToHom hU0
  ⟨u, by
    refine ⟨?_, ?_⟩
    · have h := (ψ.comm (-1) 0).symm
      rw [(isZero_twoTerm_shift_X dU (-1) (-1) (by omega) (by omega)).eq_of_tgt (ψ.f (-1)) 0,
        zero_comp] at h
      have hc := eqToHom (CochainComplex.twoTerm_X_neg_one dT).symm ≫= h =≫ eqToHom hU0
      rw [CochainComplex.twoTerm_d_neg_one_zero_eq, zero_comp, comp_zero] at hc
      simpa only [u, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hc
    · have h := ψ.comm 0 1
      rw [(CochainComplex.isZero_twoTerm_X_of_ne dT (i := 1) (by omega) (by omega)).eq_of_src
        (ψ.f 1) 0, comp_zero] at h
      have hc := eqToHom hX0.symm ≫= h =≫
        eqToHom ((CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) (-1) 1).trans
          (CochainComplex.twoTerm_X_zero dU))
      have hpow : (-1 : ℤ).negOnePow = -1 := by decide
      rw [twoTerm_shift_d_eq dU (-1) 0 1 (by omega) (by omega), hpow, Units.neg_smul, one_smul,
        zero_comp, comp_zero, Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_neg,
        neg_eq_zero] at hc
      simpa only [u, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hc⟩

private lemma cochainTwoTermFShiftNegOne_eq_of_homotopy {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    {ψ₁ ψ₂ : CochainComplex.twoTerm dT ⟶ (CochainComplex.twoTerm dU)⟦(-1 : ℤ)⟧}
    (H : Homotopy ψ₁ ψ₂) : cochainTwoTermFShiftNegOne ψ₁ = cochainTwoTermFShiftNegOne ψ₂ := by
  ext1
  have hc := H.comm 0
  have hz1 : (CochainComplex.twoTerm dT).d 0 1 ≫ H.hom 1 0 = 0 :=
    (CochainComplex.isZero_twoTerm_X_of_ne dT (i := 1) (by omega) (by omega)).eq_of_tgt
      ((CochainComplex.twoTerm dT).d 0 1) 0 ▸ zero_comp
  have hz2 : H.hom 0 (-1) ≫ ((CochainComplex.twoTerm dU)⟦(-1 : ℤ)⟧).d (-1) 0 = 0 :=
    (isZero_twoTerm_shift_X dU (-1) (-1) (by omega) (by omega)).eq_of_tgt
      (H.hom 0 (-1)) 0 ▸ zero_comp
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
    hz1, hz2, add_zero, zero_add] at hc
  change eqToHom _ ≫ ψ₁.f 0 ≫ eqToHom _ = eqToHom _ ≫ ψ₂.f 0 ≫ eqToHom _; rw [hc]

private lemma eq_cochainTwoTermHomShiftNegOneOf {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (ψ : CochainComplex.twoTerm dT ⟶ (CochainComplex.twoTerm dU)⟦(-1 : ℤ)⟧) :
    ψ = cochainTwoTermHomShiftNegOneOf (cochainTwoTermFShiftNegOne ψ).val
      (cochainTwoTermFShiftNegOne ψ).property.1 (cochainTwoTermFShiftNegOne ψ).property.2 := by
  ext i
  by_cases hi0 : i = 0
  · subst hi0
    simp only [cochainTwoTermHomShiftNegOneOf, cochainTwoTermFShiftNegOne, dite_true,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  · by_cases hi1 : i = -1
    · subst hi1; exact (isZero_twoTerm_shift_X dU (-1) (-1) (by omega) (by omega)).eq_of_tgt _ _
    · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _

private noncomputable def twoTermHomShiftNegOneInv {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (φ : twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧) : twoTermNegShiftAddSubgroup dT dU :=
  cochainTwoTermFShiftNegOne (((quotient C (.up ℤ)).map_surjective
    (eqToHom (twoTerm_def dT).symm ≫ φ ≫ (twoTermShiftIso dU (-1 : ℤ)).hom)).choose)

/-- Additive isomorphism identifying `twoTerm dT ⟶ (twoTerm dU)⟦-1⟧` in `K(C)` with
`twoTermNegShiftAddSubgroup dT dU`. -/
noncomputable def twoTermHomShiftNegOneAddEquiv {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧) ≃+ twoTermNegShiftAddSubgroup dT dU :=
  AddEquiv.symm
    { toFun := fun u ↦ twoTermHomShiftNegOneOf u.val u.property.1 u.property.2
      invFun := twoTermHomShiftNegOneInv
      left_inv := fun u ↦ by
        dsimp only [twoTermHomShiftNegOneInv]
        have hspec := ((quotient C (.up ℤ)).map_surjective
          (eqToHom (twoTerm_def dT).symm ≫ twoTermHomShiftNegOneOf u.val u.property.1 u.property.2 ≫
            (twoTermShiftIso dU (-1 : ℤ)).hom)).choose_spec
        have hmid : eqToHom (twoTerm_def dT).symm ≫ twoTermHomShiftNegOneOf u.val u.property.1
            u.property.2 ≫
            (twoTermShiftIso dU (-1 : ℤ)).hom =
            (quotient C (.up ℤ)).map
                (cochainTwoTermHomShiftNegOneOf u.val u.property.1 u.property.2) := by
          simp only [twoTermHomShiftNegOneOf, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [cochainTwoTermFShiftNegOne_eq_of_homotopy (homotopyOfEq _ _ (hspec.trans hmid))]
        ext1; simp only [cochainTwoTermFShiftNegOne, cochainTwoTermHomShiftNegOneOf, dite_true,
          Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
          Category.comp_id]
      right_inv := fun φ ↦ by
        dsimp only [twoTermHomShiftNegOneInv]
        have hψ := ((quotient C (.up ℤ)).map_surjective
          (eqToHom (twoTerm_def dT).symm ≫ φ ≫ (twoTermShiftIso dU (-1 : ℤ)).hom)).choose_spec
        simp only [twoTermHomShiftNegOneOf]; rw [← eq_cochainTwoTermHomShiftNegOneOf, hψ]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
      map_add' := fun u v ↦ by
        have hadd : cochainTwoTermHomShiftNegOneOf (u + v).val (u + v).property.1 (u +
            v).property.2 =
            cochainTwoTermHomShiftNegOneOf u.val u.property.1 u.property.2 +
              cochainTwoTermHomShiftNegOneOf v.val v.property.1 v.property.2 := by
          ext i; by_cases hi : i = 0
          · subst hi; simp only [cochainTwoTermHomShiftNegOneOf, dite_true,
              HomologicalComplex.add_f_apply, AddSubgroup.coe_add, Preadditive.comp_add,
              Preadditive.add_comp]
          · simp [cochainTwoTermHomShiftNegOneOf, hi]
        simp only [twoTermHomShiftNegOneOf, hadd, Functor.map_add, Preadditive.add_comp,
          Preadditive.comp_add] }

@[simp, grind =]
lemma twoTermHomShiftNegOneAddEquiv_symm_apply {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (u : twoTermNegShiftAddSubgroup dT dU) :
    (twoTermHomShiftNegOneAddEquiv dT dU).symm u =
      twoTermHomShiftNegOneOf u.val
          ((mem_twoTermNegShiftAddSubgroup_iff dT dU u.val).mp u.property).1
        ((mem_twoTermNegShiftAddSubgroup_iff dT dU u.val).mp u.property).2 := by rfl

@[simp, grind =]
lemma twoTermHomShiftNegOneAddEquiv_apply_twoTermHomShiftNegOneOf {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (u : T₀ ⟶ U₁) (hT : dT ≫ u = 0) (hU : u ≫ dU = 0) :
    twoTermHomShiftNegOneAddEquiv dT dU (twoTermHomShiftNegOneOf u hT hU) =
      ⟨u, (mem_twoTermNegShiftAddSubgroup_iff dT dU u).mpr ⟨hT, hU⟩⟩ :=
  (twoTermHomShiftNegOneAddEquiv dT dU).apply_symm_apply
    ⟨u, (mem_twoTermNegShiftAddSubgroup_iff dT dU u).mpr ⟨hT, hU⟩⟩

/-- `K`-linear isomorphism identifying `twoTerm dT ⟶ (twoTerm dU)⟦-1⟧` in `K(C)` with
`twoTermNegShiftSubmodule K dT dU`. -/
noncomputable def twoTermHomShiftNegOneLinearEquiv (K : Type*) [Semiring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧) ≃ₗ[K] twoTermNegShiftSubmodule K dT dU :=
  LinearEquiv.symm
    { toFun := fun u ↦ twoTermHomShiftNegOneOf u.val u.property.1 u.property.2
      invFun := fun φ ↦ ⟨(twoTermHomShiftNegOneAddEquiv dT dU φ).val,
        (twoTermHomShiftNegOneAddEquiv dT dU φ).property⟩
      left_inv := fun u ↦ Subtype.ext (congrArg Subtype.val
        ((twoTermHomShiftNegOneAddEquiv dT dU).apply_symm_apply ⟨u.val, u.property⟩))
      right_inv := fun φ ↦ (twoTermHomShiftNegOneAddEquiv dT dU).symm_apply_apply φ
      map_add' := fun u v ↦
        (twoTermHomShiftNegOneAddEquiv dT dU).symm.map_add ⟨u.val, u.property⟩ ⟨v.val, v.property⟩
      map_smul' := fun c u ↦ by
        have hsmul : cochainTwoTermHomShiftNegOneOf (c • u).val (c • u).property.1
            (c • u).property.2 =
            c • cochainTwoTermHomShiftNegOneOf u.val u.property.1 u.property.2 := by
          ext i; by_cases hi : i = 0
          · subst hi; simp only [cochainTwoTermHomShiftNegOneOf, dite_true,
              HomologicalComplex.smul_f_apply, Submodule.coe_smul, Linear.comp_smul,
              Linear.smul_comp]
          · simp [cochainTwoTermHomShiftNegOneOf, hi]
        dsimp only [RingHom.id_apply]
        simp only [twoTermHomShiftNegOneOf, hsmul, Functor.map_smul, Linear.smul_comp,
          Linear.comp_smul] }

@[simp, grind =]
lemma twoTermHomShiftNegOneLinearEquiv_symm_apply (K : Type*) [Semiring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (u : twoTermNegShiftSubmodule K dT dU) :
    (twoTermHomShiftNegOneLinearEquiv K dT dU).symm u =
      twoTermHomShiftNegOneOf u.val
          ((mem_twoTermNegShiftSubmodule_iff K dT dU u.val).mp u.property).1
        ((mem_twoTermNegShiftSubmodule_iff K dT dU u.val).mp u.property).2 := by rfl

@[simp, grind =]
lemma twoTermHomShiftNegOneLinearEquiv_apply_twoTermHomShiftNegOneOf (K : Type*) [Semiring K]
    [Linear K C] {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (u : T₀ ⟶ U₁)
    (hT : dT ≫ u = 0) (hU : u ≫ dU = 0) :
    twoTermHomShiftNegOneLinearEquiv K dT dU (twoTermHomShiftNegOneOf u hT hU) =
      ⟨u, (mem_twoTermNegShiftSubmodule_iff K dT dU u).mpr ⟨hT, hU⟩⟩ :=
  (twoTermHomShiftNegOneLinearEquiv K dT dU).apply_symm_apply
    ⟨u, (mem_twoTermNegShiftSubmodule_iff K dT dU u).mpr ⟨hT, hU⟩⟩

private noncomputable def cochainTwoTermHomShiftOneOf {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (w : T₁ ⟶ U₀) :
    CochainComplex.twoTerm dT ⟶ (CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧ where
  f i := if hi : i = -1 then
      eqToHom ((congrArg (CochainComplex.twoTerm dT).X hi).trans
        (CochainComplex.twoTerm_X_neg_one dT)) ≫ w ≫
      eqToHom ((congrArg ((CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧).X hi).trans
        ((CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) 1 (-1)).trans
          (CochainComplex.twoTerm_X_zero dU))).symm
    else 0
  comm' i j hij := by
    have hj : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1; obtain rfl : j = 0 := by omega
      exact (isZero_twoTerm_shift_X dU 1 0 (by omega) (by omega)).eq_of_tgt _ _
    · by_cases hi0 : i = 0
      · subst hi0; obtain rfl : j = 1 := by omega
        exact (isZero_twoTerm_shift_X dU 1 1 (by omega) (by omega)).eq_of_tgt _ _
      · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _

/-- Canonical surjective additive homomorphism `(T₁ ⟶ U₀) →+ (twoTerm dT ⟶ (twoTerm dU)⟦1⟧)`
placing a morphism `w : T₁ ⟶ U₀` in cohomological degree `-1`. -/
noncomputable def twoTermHomShiftOneAddHom {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (T₁ ⟶ U₀) →+ (twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧) where
  toFun w := eqToHom (twoTerm_def dT) ≫
    (quotient C (.up ℤ)).map (cochainTwoTermHomShiftOneOf dT dU w) ≫
    (twoTermShiftIso dU (1 : ℤ)).inv
  map_zero' := by
    have hz : cochainTwoTermHomShiftOneOf dT dU 0 = 0 := by
      ext i; simp [cochainTwoTermHomShiftOneOf]
    rw [hz, Functor.map_zero, zero_comp, comp_zero]
  map_add' w₁ w₂ := by
    have hadd : cochainTwoTermHomShiftOneOf dT dU (w₁ + w₂) =
        cochainTwoTermHomShiftOneOf dT dU w₁ + cochainTwoTermHomShiftOneOf dT dU w₂ := by
      ext i; by_cases hi : i = -1
      · subst hi; simp only [cochainTwoTermHomShiftOneOf, dite_true,
          HomologicalComplex.add_f_apply, Preadditive.comp_add, Preadditive.add_comp]
      · simp [cochainTwoTermHomShiftOneOf, hi]
    rw [hadd, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Canonical surjective `K`-linear map `(T₁ ⟶ U₀) →ₗ[K] (twoTerm dT ⟶ (twoTerm dU)⟦1⟧)` placing a
morphism `w : T₁ ⟶ U₀` in cohomological degree `-1`. -/
noncomputable def twoTermHomShiftOneLinearMap (K : Type*) [Semiring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (T₁ ⟶ U₀) →ₗ[K] (twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧) where
  toAddHom := (twoTermHomShiftOneAddHom dT dU).toAddHom
  map_smul' c w := by
    have hsmul : cochainTwoTermHomShiftOneOf dT dU (c • w) =
        c • cochainTwoTermHomShiftOneOf dT dU w := by
      ext i; by_cases hi : i = -1
      · subst hi; simp only [cochainTwoTermHomShiftOneOf, dite_true,
          HomologicalComplex.smul_f_apply, Linear.comp_smul, Linear.smul_comp]
      · simp [cochainTwoTermHomShiftOneOf, hi]
    dsimp only [AddMonoidHom.toAddHom_coe, RingHom.id_apply]
    change eqToHom (twoTerm_def dT) ≫
      (quotient C (.up ℤ)).map (cochainTwoTermHomShiftOneOf dT dU (c • w)) ≫
      (twoTermShiftIso dU (1 : ℤ)).inv = _
    rw [hsmul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]; rfl

@[simp, grind =]
lemma twoTermHomShiftOneLinearMap_apply (K : Type*) [Semiring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (w : T₁ ⟶ U₀) :
    twoTermHomShiftOneLinearMap K dT dU w = twoTermHomShiftOneAddHom dT dU w := by rfl

/-- `HomotopyCategory.twoTermHomShiftOneAddHom dT dU` is surjective onto
`twoTerm dT ⟶ (twoTerm dU)⟦1⟧`. -/
theorem twoTermHomShiftOneAddHom_surjective {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    Function.Surjective (twoTermHomShiftOneAddHom dT dU) := fun φ ↦ by
  obtain ⟨ψ, hψ⟩ := (quotient C (.up ℤ)).map_surjective
    (eqToHom (twoTerm_def dT).symm ≫ φ ≫ (twoTermShiftIso dU (1 : ℤ)).hom)
  let hT1 : (CochainComplex.twoTerm dT).X (-1) = T₁ := CochainComplex.twoTerm_X_neg_one dT
  let hU0 : ((CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧).X (-1) = U₀ :=
    (CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) 1 (-1)).trans
      (CochainComplex.twoTerm_X_zero dU)
  refine ⟨eqToHom hT1.symm ≫ ψ.f (-1) ≫ eqToHom hU0, ?_⟩
  have hψeq :
      cochainTwoTermHomShiftOneOf dT dU (eqToHom hT1.symm ≫ ψ.f (-1) ≫ eqToHom hU0) = ψ := by
    ext i; by_cases hi1 : i = -1
    · subst hi1; simp only [cochainTwoTermHomShiftOneOf, dite_true, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    · by_cases hi0 : i = 0
      · subst hi0; exact (isZero_twoTerm_shift_X dU 1 0 (by omega) (by omega)).eq_of_tgt _ _
      · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _
  change eqToHom (twoTerm_def dT) ≫
    (quotient C (.up ℤ)).map (cochainTwoTermHomShiftOneOf dT dU _) ≫
    (twoTermShiftIso dU (1 : ℤ)).inv = φ
  rw [hψeq, hψ]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

private noncomputable def cochainShiftOneNullHomotopy {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀} {w : T₁ ⟶ U₀}
    (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀) (hw : w = f₁ ≫ dU + dT ≫ f₀) :
    Homotopy (cochainTwoTermHomShiftOneOf dT dU w) 0 where
  hom i j :=
    if hi1 : i = -1 then if hj2 : j = -2 then
        eqToHom ((congrArg (CochainComplex.twoTerm dT).X hi1).trans
          (CochainComplex.twoTerm_X_neg_one dT)) ≫ (-f₁) ≫
        eqToHom ((congrArg ((CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧).X hj2).trans
          ((CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) 1 (-2)).trans
            (CochainComplex.twoTerm_X_neg_one dU))).symm
      else 0
    else if hi0 : i = 0 then if hj1 : j = -1 then
        eqToHom ((congrArg (CochainComplex.twoTerm dT).X hi0).trans
          (CochainComplex.twoTerm_X_zero dT)) ≫ f₀ ≫
        eqToHom ((congrArg ((CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧).X hj1).trans
          ((CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) 1 (-1)).trans
            (CochainComplex.twoTerm_X_zero dU))).symm
      else 0
    else 0
  zero i j hij := by
    by_cases hi1 : i = -1
    · subst hi1; by_cases hj2 : j = -2
      · exact (hij (by subst hj2; rfl)).elim
      · simp only [dite_true, hj2, dite_false]
    · by_cases hi0 : i = 0
      · subst hi0; by_cases hj1 : j = -1
        · exact (hij (by subst hj1; rfl)).elim
        · simp only [hi1, dite_false, dite_true, hj1]
      · simp only [hi1, hi0, dite_false]
  comm i := by
    by_cases hi1 : i = -1
    · subst hi1
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
      have hne0 : ¬((0 : ℤ) = -1) := by omega
      simp only [cochainTwoTermHomShiftOneOf, dite_true, HomologicalComplex.zero_f_apply, add_zero,
        hne0, dite_false, CochainComplex.twoTerm_d_neg_one_zero_eq,
        twoTerm_shift_d_eq dU 1 (-2) (-1) (by omega) (by omega), Int.negOnePow_one, Units.neg_smul,
        one_smul, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hw, Preadditive.add_comp,
        Preadditive.comp_add]
      exact add_comm _ _
    · by_cases hi0 : i = 0
      · subst hi0; exact (isZero_twoTerm_shift_X dU 1 0 (by omega) (by omega)).eq_of_tgt _ _
      · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _

/-- Null-homotopy criterion for `HomotopyCategory.twoTermHomShiftOneAddHom`: `w : T₁ ⟶ U₀` maps to
`0` in `twoTerm dT ⟶ (twoTerm dU)⟦1⟧` if and only if `w = f₁ ≫ dU + dT ≫ f₀` for some `f₁` and
`f₀`. -/
@[simp, grind =]
theorem twoTermHomShiftOneAddHom_eq_zero_iff {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (w : T₁ ⟶ U₀) : twoTermHomShiftOneAddHom dT dU w = 0 ↔
      ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ := by
  constructor
  · intro hz
    have hmap : (quotient C (.up ℤ)).map (cochainTwoTermHomShiftOneOf dT dU w) = 0 := by
      have hz' := eqToHom (twoTerm_def dT).symm ≫= hz =≫ (twoTermShiftIso dU (1 : ℤ)).hom
      simpa only [twoTermHomShiftOneAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        zero_comp, comp_zero] using hz'
    obtain ⟨H⟩ := (quotient_map_eq_zero_iff _).mp hmap
    let hT1 : (CochainComplex.twoTerm dT).X (-1) = T₁ := CochainComplex.twoTerm_X_neg_one dT
    let hT0 : (CochainComplex.twoTerm dT).X 0 = T₀ := CochainComplex.twoTerm_X_zero dT
    let hU0 : ((CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧).X (-1) = U₀ :=
      (CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) 1 (-1)).trans
        (CochainComplex.twoTerm_X_zero dU)
    let hU1 : ((CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧).X (-2) = U₁ :=
      (CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm dU) 1 (-2)).trans
        (CochainComplex.twoTerm_X_neg_one dU)
    let g₁ : T₁ ⟶ U₁ := eqToHom hT1.symm ≫ H.hom (-1) (-2) ≫ eqToHom hU1
    let f₀ : T₀ ⟶ U₀ := eqToHom hT0.symm ≫ H.hom 0 (-1) ≫ eqToHom hU0
    refine ⟨-g₁, f₀, ?_⟩
    have hc0 := H.comm (-1)
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp),
      HomologicalComplex.zero_f_apply, add_zero] at hc0
    have hc := eqToHom hT1.symm ≫= hc0 =≫ eqToHom hU0
    have hw' :
        eqToHom hT1.symm ≫ (cochainTwoTermHomShiftOneOf dT dU w).f (-1) ≫ eqToHom hU0 = w := by
      simp only [cochainTwoTermHomShiftOneOf, dite_true, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    have hdT' : eqToHom hT1.symm ≫ ((CochainComplex.twoTerm dT).d (-1) 0 ≫ H.hom 0 (-1)) ≫
        eqToHom hU0 = dT ≫ f₀ := by
      simp only [f₀, CochainComplex.twoTerm_d_neg_one_zero_eq, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hdU' : eqToHom hT1.symm ≫
        (H.hom (-1) (-2) ≫ ((CochainComplex.twoTerm dU)⟦(1 : ℤ)⟧).d (-2) (-1)) ≫ eqToHom hU0 =
        (-g₁) ≫ dU := by
      rw [twoTerm_shift_d_eq dU 1 (-2) (-1) (by omega) (by omega), Int.negOnePow_one,
        Units.neg_smul, one_smul]
      simp only [g₁, Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    rw [Preadditive.add_comp, Preadditive.comp_add, hw', hdT', hdU', add_comm] at hc; exact hc
  · rintro ⟨f₁, f₀, hw⟩
    have hmap : (quotient C (.up ℤ)).map (cochainTwoTermHomShiftOneOf dT dU w) = 0 :=
      (quotient_map_eq_zero_iff _).mpr ⟨cochainShiftOneNullHomotopy f₁ f₀ hw⟩
    change eqToHom (twoTerm_def dT) ≫
      (quotient C (.up ℤ)).map (cochainTwoTermHomShiftOneOf dT dU w) ≫
      (twoTermShiftIso dU (1 : ℤ)).inv = 0
    rw [hmap, zero_comp, comp_zero]

private lemma ker_twoTermHomShiftOneAddHom_eq {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTermHomShiftOneAddHom dT dU).ker = twoTermShiftOneAddSubgroup dT dU :=
  AddSubgroup.ext fun w ↦ AddMonoidHom.mem_ker.trans
    ((twoTermHomShiftOneAddHom_eq_zero_iff dT dU w).trans
      (mem_twoTermShiftOneAddSubgroup_iff dT dU w).symm)

/-- Additive isomorphism identifying `(T₁ ⟶ U₀) ⧸ twoTermShiftOneAddSubgroup dT dU` with
`twoTerm dT ⟶ (twoTerm dU)⟦1⟧` in `K(C)`. -/
noncomputable def twoTermHomShiftOneQuotAddEquiv {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    ((T₁ ⟶ U₀) ⧸ twoTermShiftOneAddSubgroup dT dU) ≃+ (twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧) :=
  QuotientAddGroup.liftEquiv (twoTermShiftOneAddSubgroup dT dU)
    (twoTermHomShiftOneAddHom_surjective dT dU) (ker_twoTermHomShiftOneAddHom_eq dT dU).symm

@[simp, grind =]
lemma twoTermHomShiftOneQuotAddEquiv_mk {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (w : T₁ ⟶ U₀) : twoTermHomShiftOneQuotAddEquiv dT dU (QuotientAddGroup.mk w) =
      twoTermHomShiftOneAddHom dT dU w := by rfl

/-- `K`-linear isomorphism identifying `(T₁ ⟶ U₀) ⧸ twoTermShiftOneSubmodule K dT dU` with
`twoTerm dT ⟶ (twoTerm dU)⟦1⟧` in `K(C)` over any ring `K`. -/
noncomputable def twoTermHomShiftOneQuotLinearEquiv (K : Type*) [Ring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    ((T₁ ⟶ U₀) ⧸ twoTermShiftOneSubmodule K dT dU) ≃ₗ[K] (twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧) :=
  Submodule.quotEquivOfEq (twoTermShiftOneSubmodule K dT dU)
      (LinearMap.ker (twoTermHomShiftOneLinearMap K dT dU)) (Submodule.ext fun w ↦
        (mem_twoTermShiftOneSubmodule_iff K dT dU w).trans
          (twoTermHomShiftOneAddHom_eq_zero_iff dT dU w).symm) ≪≫ₗ
    (twoTermHomShiftOneLinearMap K dT dU).quotKerEquivOfSurjective
      (twoTermHomShiftOneAddHom_surjective dT dU)

@[simp, grind =]
lemma twoTermHomShiftOneQuotLinearEquiv_mk (K : Type*) [Ring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (w : T₁ ⟶ U₀) :
    twoTermHomShiftOneQuotLinearEquiv K dT dU (Submodule.Quotient.mk w) =
      twoTermHomShiftOneAddHom dT dU w := by rfl

/-- Every morphism `twoTerm dT ⟶ (twoTerm dU)⟦1⟧` in `K(C)` vanishes if and only if every morphism
`w : T₁ ⟶ U₀` decomposes as `w = f₁ ≫ dU + dT ≫ f₀`. -/
theorem forall_hom_twoTerm_shift_one_eq_zero_iff {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (∀ φ : twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧, φ = 0) ↔
      ∀ w : T₁ ⟶ U₀, ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ :=
  ⟨fun h w ↦ (twoTermHomShiftOneAddHom_eq_zero_iff dT dU w).mp (h _), fun h φ ↦ by
    obtain ⟨w, rfl⟩ := twoTermHomShiftOneAddHom_surjective dT dU φ
    exact (twoTermHomShiftOneAddHom_eq_zero_iff dT dU w).mpr (h w)⟩

private lemma hom_twoTerm_shift_eq_zero_of_disjoint {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀} {n : ℤ}
    (hn1 : -1 + n ≠ -1 ∧ -1 + n ≠ 0) (hn0 : 0 + n ≠ -1 ∧ 0 + n ≠ 0)
    (φ : twoTerm dT ⟶ (twoTerm dU)⟦n⟧) : φ = 0 := by
  obtain ⟨ψ, hψ⟩ := (quotient C (.up ℤ)).map_surjective
    (eqToHom (twoTerm_def dT).symm ≫ φ ≫ (twoTermShiftIso dU n).hom)
  have hψ0 : ψ = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
    by_cases hi1 : i = -1
    · subst hi1; exact (isZero_twoTerm_shift_X dU n (-1) hn1.1 hn1.2).eq_of_tgt _ _
    · by_cases hi0 : i = 0
      · subst hi0; exact (isZero_twoTerm_shift_X dU n 0 hn0.1 hn0.2).eq_of_tgt _ _
      · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _
  have hmid : eqToHom (twoTerm_def dT).symm ≫ φ ≫ (twoTermShiftIso dU n).hom = 0 :=
    hψ.symm.trans ((congrArg (quotient C (.up ℤ)).map hψ0).trans
      ((quotient C (.up ℤ)).map_zero _ _))
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, zero_comp, comp_zero] using
    (eqToHom (twoTerm_def dT) ≫= hmid =≫ (twoTermShiftIso dU n).inv)

/-- Every morphism `twoTerm dT ⟶ (twoTerm dU)⟦n⟧` in `K(C)` vanishes when `n ≥ 2`. -/
theorem hom_twoTerm_shift_eq_zero_of_ge_two {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    {n : ℤ} (hn : 2 ≤ n) (φ : twoTerm dT ⟶ (twoTerm dU)⟦n⟧) : φ = 0 :=
  hom_twoTerm_shift_eq_zero_of_disjoint ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ φ

/-- Every morphism `twoTerm dT ⟶ (twoTerm dU)⟦n⟧` in `K(C)` vanishes when `n ≤ -2`. -/
theorem hom_twoTerm_shift_eq_zero_of_le_neg_two {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    {n : ℤ} (hn : n ≤ -2) (φ : twoTerm dT ⟶ (twoTerm dU)⟦n⟧) : φ = 0 :=
  hom_twoTerm_shift_eq_zero_of_disjoint ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ φ

/-- A two-term homotopy complex `twoTerm d` is presilting in `K(C)` if and only if every degree-`1`
shifted endomorphism `twoTerm d ⟶ (twoTerm d)⟦1⟧` vanishes. -/
theorem isPresilting_twoTerm_iff {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    IsPresilting (twoTerm d) ↔ ∀ φ : twoTerm d ⟶ (twoTerm d)⟦(1 : ℤ)⟧, φ = 0 := by
  refine ⟨fun h ↦ h 1 Int.zero_lt_one, fun h1 n hn φ ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1; exact h1 φ
  · exact hom_twoTerm_shift_eq_zero_of_ge_two (by omega) φ

/-- A two-term homotopy complex `twoTerm d` is pretilting in `K(C)` if and only if all shifted
morphisms in degrees `+1` and `-1` vanish. -/
theorem isPretilting_twoTerm_iff {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    IsPretilting (twoTerm d) ↔ (∀ φ : twoTerm d ⟶ (twoTerm d)⟦(1 : ℤ)⟧, φ = 0) ∧
      (∀ ψ : twoTerm d ⟶ (twoTerm d)⟦(-1 : ℤ)⟧, ψ = 0) := by
  refine ⟨fun h ↦ ⟨h 1 one_ne_zero, h (-1) (by omega)⟩, fun ⟨h1, hm1⟩ n hn φ ↦ ?_⟩
  by_cases hge : 2 ≤ n
  · exact hom_twoTerm_shift_eq_zero_of_ge_two hge φ
  · by_cases hle : n ≤ -2
    · exact hom_twoTerm_shift_eq_zero_of_le_neg_two hle φ
    · by_cases heq1 : n = 1
      · subst heq1; exact h1 φ
      · obtain rfl : n = -1 := by omega
        exact hm1 φ

end ShiftedHomFormulas
end HomotopyCategory

namespace TauCeti.HomotopyCategory.Bounded
section TwoTermSubcategory
variable {C : Type*} [Category* C] [Preadditive C]

variable (C) in
/-- Object property cutting out the full subcategory `K^{[-1,0]}(C)` of two-term objects inside
`TauCeti.HomotopyCategory.Bounded C`. -/
@[expose]
def IsTwoTerm : ObjectProperty (TauCeti.HomotopyCategory.Bounded C) :=
  fun X ↦ _root_.HomotopyCategory.IsTwoTerm ((ι C).obj X)

lemma isTwoTerm_def : IsTwoTerm C = fun X ↦ _root_.HomotopyCategory.IsTwoTerm ((ι C).obj X) := rfl

@[simp, grind =]
lemma isTwoTerm_iff (X : TauCeti.HomotopyCategory.Bounded C) :
    IsTwoTerm C X ↔ _root_.HomotopyCategory.IsTwoTerm ((ι C).obj X) := Iff.rfl

/-- `TauCeti.HomotopyCategory.Bounded.IsTwoTerm` is closed under isomorphisms in `Kᵇ(C)`. -/
instance instIsClosedUnderIsomorphismsIsTwoTerm :
    (IsTwoTerm C).IsClosedUnderIsomorphisms where
  of_iso e hX := hX.of_iso ((ι C).mapIso e)

/-- `TauCeti.HomotopyCategory.Bounded.IsTwoTerm` contains a zero object when `C` has a zero
object. -/
instance instContainsZeroIsTwoTerm [HasZeroObject C] : (IsTwoTerm C).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (_root_.HomotopyCategory.isTwoTerm_single_zero (0 : C)).of_iso
    (((_root_.HomotopyCategory.singleFunctor C 0).map_isZero (isZero_zero C)).iso
      ((ι C).map_isZero (isZero_zero _)))⟩

private noncomputable def biprodFunctorIso {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive] (X Y : A)
    [HasBinaryBiproduct X Y] [HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

private lemma isTwoTerm_biprod_homotopyCategory [HasZeroObject C] [HasBinaryBiproducts C]
    {X Y : _root_.HomotopyCategory C (.up ℤ)}
    (hX : _root_.HomotopyCategory.IsTwoTerm X) (hY : _root_.HomotopyCategory.IsTwoTerm Y) :
    _root_.HomotopyCategory.IsTwoTerm (X ⊞ Y) := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := hX; obtain ⟨L, hL, ⟨eL⟩⟩ := hY
  let KL : CochainComplex C ℤ :=
    { X := fun i ↦ K.X i ⊞ L.X i
      d := fun i j ↦ biprod.map (K.d i j) (L.d i j)
      shape := fun i j hij ↦ by
        rw [K.shape i j hij, L.shape i j hij]; apply biprod.hom_ext' <;> simp
      d_comp_d' := fun _ _ _ _ _ ↦ by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp }
  have hKL : KL.IsTwoTerm := fun i h1 h0 ↦
    (biprod_isZero_iff (K.X i) (L.X i)).mpr ⟨hK i h1 h0, hL i h1 h0⟩
  let inlKL : K ⟶ KL := { f := fun _ ↦ biprod.inl, comm' := fun _ _ _ ↦ by simp [KL] }
  let inrKL : L ⟶ KL := { f := fun _ ↦ biprod.inr, comm' := fun _ _ _ ↦ by simp [KL] }
  let fstKL : KL ⟶ K := { f := fun _ ↦ biprod.fst, comm' := fun _ _ _ ↦ by simp [KL] }
  let sndKL : KL ⟶ L := { f := fun _ ↦ biprod.snd, comm' := fun _ _ _ ↦ by simp [KL] }
  have hinl_fst : inlKL ≫ fstKL = 𝟙 K := by ext i; simp [inlKL, fstKL]
  have hinr_snd : inrKL ≫ sndKL = 𝟙 L := by ext i; simp [inrKL, sndKL]
  have hinl_snd : inlKL ≫ sndKL = 0 := by ext i; simp [inlKL, sndKL]
  have hinr_fst : inrKL ≫ fstKL = 0 := by ext i; simp [inrKL, fstKL]
  have htot : fstKL ≫ inlKL + sndKL ≫ inrKL = 𝟙 KL :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ biprod.total
  let Q := _root_.HomotopyCategory.quotient C (.up ℤ)
  let eBiprod : Q.obj K ⊞ Q.obj L ≅ Q.obj KL :=
    { hom := biprod.desc (Q.map inlKL) (Q.map inrKL)
      inv := biprod.lift (Q.map fstKL) (Q.map sndKL)
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [← Q.map_comp, hinl_fst, hinr_snd, hinl_snd, hinr_fst]
      inv_hom_id := by
        rw [biprod.lift_desc, ← Q.map_comp, ← Q.map_comp, ← Q.map_add, htot, Q.map_id] }
  exact ⟨KL, hKL, ⟨biprod.mapIso eK eL ≪≫ eBiprod⟩⟩

/-- Binary biproducts preserve `TauCeti.HomotopyCategory.Bounded.IsTwoTerm`. -/
theorem isTwoTerm_biprod [HasZeroObject C] [HasBinaryBiproducts C]
    {X Y : TauCeti.HomotopyCategory.Bounded C} (hX : IsTwoTerm C X) (hY : IsTwoTerm C Y) :
    IsTwoTerm C (X ⊞ Y) :=
  (isTwoTerm_biprod_homotopyCategory hX hY).of_iso (biprodFunctorIso (ι C) X Y).symm

/-- `TauCeti.HomotopyCategory.Bounded.IsTwoTerm` is closed under binary products when `C` has a zero
object and binary biproducts. -/
instance instIsClosedUnderBinaryProductsIsTwoTerm [HasZeroObject C] [HasBinaryBiproducts C] :
    (IsTwoTerm C).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod (IsTwoTerm C)
    (fun _ _ hX hY ↦ isTwoTerm_biprod hX hY)

end TwoTermSubcategory

section BoundedTwoTermCalculus
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- Explicit two-term complex $P_1 \xrightarrow{d} P_0$ as an object of
`TauCeti.HomotopyCategory.Bounded C`. -/
@[expose]
noncomputable def twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : TauCeti.HomotopyCategory.Bounded C :=
  ⟨_root_.HomotopyCategory.twoTerm d, _root_.HomotopyCategory.bounded_twoTerm d⟩

lemma twoTerm_def {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    twoTerm d = ⟨_root_.HomotopyCategory.twoTerm d, _root_.HomotopyCategory.bounded_twoTerm d⟩ :=
  rfl

@[simp, grind =]
lemma twoTerm_obj {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    (twoTerm d).obj = _root_.HomotopyCategory.twoTerm d := rfl

/-- Every explicit `TauCeti.HomotopyCategory.Bounded.twoTerm d` satisfies `IsTwoTerm C`. -/
lemma isTwoTerm_twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : IsTwoTerm C (twoTerm d) :=
  _root_.HomotopyCategory.isTwoTerm_twoTerm d

/-- Morphism in `TauCeti.HomotopyCategory.Bounded C` between two-term complexes induced by a
commutative square `(f₁, f₀)` (`dP ≫ f₀ = f₁ ≫ dQ`). -/
@[expose]
noncomputable def twoTermHom {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) : twoTerm dP ⟶ twoTerm dQ :=
  ObjectProperty.homMk (_root_.HomotopyCategory.twoTermHom dP dQ f₁ f₀ hcomm)

lemma twoTermHom_def {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) : twoTermHom dP dQ f₁ f₀ hcomm =
      ObjectProperty.homMk (_root_.HomotopyCategory.twoTermHom dP dQ f₁ f₀ hcomm) := rfl

@[simp, grind =]
lemma twoTermHom_hom {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) :
    (twoTermHom dP dQ f₁ f₀ hcomm).hom = _root_.HomotopyCategory.twoTermHom dP dQ f₁ f₀ hcomm := rfl

@[simp, grind =]
lemma twoTermHom_id {P₁ P₀ : C} (dP : P₁ ⟶ P₀) :
    twoTermHom dP dP (𝟙 P₁) (𝟙 P₀) (by rw [Category.comp_id, Category.id_comp]) = 𝟙 (twoTerm dP) :=
  (ι C).map_injective (_root_.HomotopyCategory.twoTermHom_id dP)

@[simp, grind =]
lemma twoTermHom_zero {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) :
    twoTermHom dP dQ 0 0 (by rw [comp_zero, zero_comp]) = 0 :=
  (ι C).map_injective (_root_.HomotopyCategory.twoTermHom_zero dP dQ)

@[simp, grind =]
lemma twoTermHom_comp {P₁ P₀ Q₁ Q₀ R₁ R₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) (dR : R₁ ⟶ R₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : Q₁ ⟶ R₁) (g₀ : Q₀ ⟶ R₀) (hg : dQ ≫ g₀ = g₁ ≫ dR) :
    twoTermHom dP dQ f₁ f₀ hf ≫ twoTermHom dQ dR g₁ g₀ hg = twoTermHom dP dR (f₁ ≫ g₁) (f₀ ≫ g₀)
      (by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]) :=
  (ι C).map_injective (_root_.HomotopyCategory.twoTermHom_comp dP dQ dR f₁ f₀ hf g₁ g₀ hg)

@[simp, grind =]
lemma twoTermHom_add {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf + twoTermHom dP dQ g₁ g₀ hg = twoTermHom dP dQ (f₁ + g₁) (f₀ + g₀)
      (by rw [Preadditive.comp_add, Preadditive.add_comp, hf, hg]) :=
  (ι C).map_injective (_root_.HomotopyCategory.twoTermHom_add dP dQ f₁ f₀ hf g₁ g₀ hg)

@[simp, grind =]
lemma twoTermHom_neg {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) : -twoTermHom dP dQ f₁ f₀ hf =
      twoTermHom dP dQ (-f₁) (-f₀) (by rw [Preadditive.comp_neg, Preadditive.neg_comp, hf]) :=
  (ι C).map_injective (_root_.HomotopyCategory.twoTermHom_neg dP dQ f₁ f₀ hf)

@[simp, grind =]
lemma twoTermHom_sub {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf - twoTermHom dP dQ g₁ g₀ hg = twoTermHom dP dQ (f₁ - g₁) (f₀ - g₀)
      (by rw [Preadditive.comp_sub, Preadditive.sub_comp, hf, hg]) :=
  (ι C).map_injective (_root_.HomotopyCategory.twoTermHom_sub dP dQ f₁ f₀ hf g₁ g₀ hg)

@[simp, grind =]
lemma twoTermHom_smul {K : Type*} [Semiring K] [Linear K C] {P₁ P₀ Q₁ Q₀ : C}
    (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) (c : K) (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) :
    c • twoTermHom dP dQ f₁ f₀ hf =
      twoTermHom dP dQ (c • f₁) (c • f₀) (by rw [Linear.comp_smul, Linear.smul_comp, hf]) :=
  (ι C).map_injective (_root_.HomotopyCategory.twoTermHom_smul dP dQ c f₁ f₀ hf)

/-- Homotopy-equality criterion for two `TauCeti.HomotopyCategory.Bounded.twoTermHom` morphisms in
`Kᵇ(C)`. -/
theorem twoTermHom_eq_iff {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf = twoTermHom dP dQ g₁ g₀ hg ↔
      ∃ h : P₀ ⟶ Q₁, f₁ = dP ≫ h + g₁ ∧ f₀ = h ≫ dQ + g₀ :=
  ⟨fun heq ↦ (_root_.HomotopyCategory.twoTermHom_eq_iff dP dQ f₁ f₀ hf g₁ g₀ hg).mp
    (congrArg InducedCategory.Hom.hom heq),
    fun hex ↦ (ι C).map_injective
      ((_root_.HomotopyCategory.twoTermHom_eq_iff dP dQ f₁ f₀ hf g₁ g₀ hg).mpr hex)⟩

/-- Null-homotopy criterion for `TauCeti.HomotopyCategory.Bounded.twoTermHom` in `Kᵇ(C)`. -/
@[simp, grind =]
theorem twoTermHom_eq_zero_iff {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf = 0 ↔ ∃ h : P₀ ⟶ Q₁, f₁ = dP ≫ h ∧ f₀ = h ≫ dQ := by
  rw [← twoTermHom_zero dP dQ, twoTermHom_eq_iff]; simp only [add_zero]

/-- Every morphism between explicit two-term objects in `Kᵇ(C)` is represented by
`TauCeti.HomotopyCategory.Bounded.twoTermHom`. -/
theorem exists_twoTermHom {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) : ∃ (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ),
      φ = twoTermHom dP dQ f₁ f₀ hf := by
  obtain ⟨f₁, f₀, hf, hφ⟩ := _root_.HomotopyCategory.exists_twoTermHom φ.hom
  exact ⟨f₁, f₀, hf, (ι C).map_injective hφ⟩

/-- Canonical isomorphism $\mathrm{twoTerm}(0 : 0 \to P_0) \cong P_0[0]$ in `Kᵇ(C)`. -/
noncomputable def twoTermZeroIsoSingleZero (P₀ : C) :
    twoTerm (0 : (0 : C) ⟶ P₀) ≅ (singleFunctor C 0).obj P₀ :=
  (fullyFaithfulι C).preimageIso
    (_root_.HomotopyCategory.twoTermZeroIsoSingleZero P₀ ≪≫
      ((singleFunctorCompιIso C 0).app P₀).symm)

/-- Canonical isomorphism $\mathrm{twoTerm}(0 : P_1 \to 0) \cong (P_1[0])[1]$ in `Kᵇ(C)`. -/
noncomputable def twoTermZeroRightIsoSingleZeroShiftOne (P₁ : C) :
    twoTerm (0 : P₁ ⟶ (0 : C)) ≅ ((singleFunctor C 0).obj P₁)⟦(1 : ℤ)⟧ :=
  (fullyFaithfulι C).preimageIso
    ((_root_.HomotopyCategory.quotient C (.up ℤ)).mapIso
        (CochainComplex.twoTermZeroRightIsoSingleZeroShiftOne P₁) ≪≫
      (((_root_.HomotopyCategory.quotient C (.up ℤ)).commShiftIso (1 : ℤ)).app
        ((CochainComplex.singleFunctor C 0).obj P₁)) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        (((_root_.HomotopyCategory.singleFunctorPostcompQuotientIso C 0).app P₁).symm ≪≫
          ((singleFunctorCompιIso C 0).app P₁).symm) ≪≫
      (((ι C).commShiftIso (1 : ℤ)).app ((singleFunctor C 0).obj P₁)).symm)

/-- Every degree-`0` single complex `P₀[0]` in `Kᵇ(C)` satisfies `IsTwoTerm C`. -/
lemma isTwoTerm_single_zero (P₀ : C) : IsTwoTerm C ((singleFunctor C 0).obj P₀) :=
  (IsTwoTerm C).prop_of_iso (twoTermZeroIsoSingleZero P₀) (isTwoTerm_twoTerm _)

/-- Every shifted degree-`0` single complex `(P₁[0])⟦1⟧` in `Kᵇ(C)` satisfies `IsTwoTerm C`. -/
lemma isTwoTerm_shift_one_single_zero (P₁ : C) :
    IsTwoTerm C (((singleFunctor C 0).obj P₁)⟦(1 : ℤ)⟧) :=
  (IsTwoTerm C).prop_of_iso (twoTermZeroRightIsoSingleZeroShiftOne P₁) (isTwoTerm_twoTerm _)

/-- Distinguished triangle $P_1[0] \xrightarrow{f[0]} P_0[0] \to \mathrm{twoTerm}(f) \to P_1[0][1]$
in `TauCeti.HomotopyCategory.Bounded C`. -/
theorem twoTermDistinguishedTriangle [HasBinaryBiproducts C] {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    ∃ (g : (singleFunctor C 0).obj P₀ ⟶ twoTerm f)
      (h : twoTerm f ⟶ ((singleFunctor C 0).obj P₁)⟦(1 : ℤ)⟧),
      Triangle.mk ((singleFunctor C 0).map f) g h ∈
        distTriang (TauCeti.HomotopyCategory.Bounded C) := by
  obtain ⟨g', h', hT'⟩ := _root_.HomotopyCategory.twoTermDistinguishedTriangle f
  let e₁ := (singleFunctorCompιIso C 0).app P₁; let e₂ := (singleFunctorCompιIso C 0).app P₀
  let e₃ : (ι C).obj (twoTerm f) ≅ _root_.HomotopyCategory.twoTerm f := eqToIso (twoTerm_obj f)
  refine ⟨(fullyFaithfulι C).preimage (e₂.hom ≫ g' ≫ e₃.inv),
    (fullyFaithfulι C).preimage
      (e₃.hom ≫ h' ≫ e₁.inv⟦(1 : ℤ)⟧' ≫ (((bounded C).ι.commShiftIso (1 : ℤ)).inv.app _)),
    isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ e₁ e₂ e₃
      ((singleFunctorCompιIso C 0).hom.naturality f) ?_ ?_)⟩
  · dsimp only [Functor.mapTriangle_obj, Triangle.mk]
    rw [(fullyFaithfulι C).map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · dsimp only [Functor.mapTriangle_obj, Triangle.mk]
    rw [(fullyFaithfulι C).map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp,
      e₁.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

private noncomputable def homShiftBoundedAddEquiv (X Y : TauCeti.HomotopyCategory.Bounded C)
    (n : ℤ) : (X ⟶ Y⟦n⟧) ≃+ ((ι C).obj X ⟶ ((ι C).obj Y)⟦n⟧) where
  toFun φ := (ι C).map φ ≫ ((ι C).commShiftIso n).hom.app Y
  invFun ψ := (fullyFaithfulι C).preimage (ψ ≫ ((ι C).commShiftIso n).inv.app Y)
  left_inv φ := (ι C).map_injective (by
    dsimp only; rw [(fullyFaithfulι C).map_preimage, Category.assoc]
    exact Iso.hom_inv_id_app ((ι C).commShiftIso n) Y ▸ Category.comp_id ((ι C).map φ))
  right_inv ψ := by
    dsimp only; rw [(fullyFaithfulι C).map_preimage, Category.assoc]
    exact Iso.inv_hom_id_app ((ι C).commShiftIso n) Y ▸ Category.comp_id ψ
  map_add' φ₁ φ₂ := by rw [CategoryTheory.Functor.map_add, Preadditive.add_comp]

private noncomputable def homShiftBoundedLinearEquiv (K : Type*) [Semiring K] [Linear K C]
    (X Y : TauCeti.HomotopyCategory.Bounded C) (n : ℤ) :
    (X ⟶ Y⟦n⟧) ≃ₗ[K] ((ι C).obj X ⟶ ((ι C).obj Y)⟦n⟧) where
  toAddHom := (homShiftBoundedAddEquiv X Y n).toAddHom
  map_smul' c φ := by
    dsimp only [AddEquiv.toAddHom_eq_coe, AddHom.toFun_eq_coe, AddEquiv.coe_toAddHom,
      RingHom.id_apply]
    change (ι C).map (c • φ) ≫ ((ι C).commShiftIso n).hom.app Y =
      c • ((ι C).map φ ≫ ((ι C).commShiftIso n).hom.app Y)
    rw [CategoryTheory.Functor.map_smul, Linear.smul_comp]
  invFun := (homShiftBoundedAddEquiv X Y n).symm
  left_inv := (homShiftBoundedAddEquiv X Y n).left_inv
  right_inv := (homShiftBoundedAddEquiv X Y n).right_inv

/-- Explicit morphism `twoTerm dT ⟶ (twoTerm dU)⟦-1⟧` in `Kᵇ(C)` induced in degree `0` by a
morphism `u : T₀ ⟶ U₁` satisfying `dT ≫ u = 0` and `u ≫ dU = 0`. -/
noncomputable def twoTermHomShiftNegOneOf {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (u : T₀ ⟶ U₁) (hT : dT ≫ u = 0) (hU : u ≫ dU = 0) : twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧ :=
  (homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) (-1 : ℤ)).symm
    (_root_.HomotopyCategory.twoTermHomShiftNegOneOf u hT hU)

/-- Additive isomorphism identifying `twoTerm dT ⟶ (twoTerm dU)⟦-1⟧` in `Kᵇ(C)` with
`HomotopyCategory.twoTermNegShiftAddSubgroup dT dU`. -/
noncomputable def twoTermHomShiftNegOneAddEquiv {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧) ≃+
      _root_.HomotopyCategory.twoTermNegShiftAddSubgroup dT dU :=
  (homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) (-1 : ℤ)).trans
    (_root_.HomotopyCategory.twoTermHomShiftNegOneAddEquiv dT dU)

@[simp, grind =]
lemma twoTermHomShiftNegOneAddEquiv_symm_apply {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (u : _root_.HomotopyCategory.twoTermNegShiftAddSubgroup dT dU) :
    (twoTermHomShiftNegOneAddEquiv dT dU).symm u =
      twoTermHomShiftNegOneOf u.val
        ((_root_.HomotopyCategory.mem_twoTermNegShiftAddSubgroup_iff dT dU u.val).mp
          u.property).1
        ((_root_.HomotopyCategory.mem_twoTermNegShiftAddSubgroup_iff dT dU u.val).mp
          u.property).2 := by
  rfl

@[simp, grind =]
lemma twoTermHomShiftNegOneAddEquiv_apply_twoTermHomShiftNegOneOf {T₁ T₀ U₁ U₀ : C}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (u : T₀ ⟶ U₁) (hT : dT ≫ u = 0) (hU : u ≫ dU = 0) :
    twoTermHomShiftNegOneAddEquiv dT dU (twoTermHomShiftNegOneOf u hT hU) =
      ⟨u, (_root_.HomotopyCategory.mem_twoTermNegShiftAddSubgroup_iff dT dU u).mpr ⟨hT, hU⟩⟩ := by
  simpa using (twoTermHomShiftNegOneAddEquiv dT dU).apply_symm_apply
    ⟨u, (_root_.HomotopyCategory.mem_twoTermNegShiftAddSubgroup_iff dT dU u).mpr ⟨hT, hU⟩⟩

/-- `K`-linear isomorphism identifying `twoTerm dT ⟶ (twoTerm dU)⟦-1⟧` in `Kᵇ(C)` with
`HomotopyCategory.twoTermNegShiftSubmodule K dT dU`. -/
noncomputable def twoTermHomShiftNegOneLinearEquiv (K : Type*) [Semiring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧) ≃ₗ[K]
      _root_.HomotopyCategory.twoTermNegShiftSubmodule K dT dU :=
  (homShiftBoundedLinearEquiv K (twoTerm dT) (twoTerm dU) (-1 : ℤ)) ≪≫ₗ
    _root_.HomotopyCategory.twoTermHomShiftNegOneLinearEquiv K dT dU

@[simp, grind =]
lemma twoTermHomShiftNegOneLinearEquiv_symm_apply (K : Type*) [Semiring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (u : _root_.HomotopyCategory.twoTermNegShiftSubmodule K dT dU) :
    (twoTermHomShiftNegOneLinearEquiv K dT dU).symm u =
      twoTermHomShiftNegOneOf u.val
        ((_root_.HomotopyCategory.mem_twoTermNegShiftSubmodule_iff K dT dU u.val).mp
          u.property).1
        ((_root_.HomotopyCategory.mem_twoTermNegShiftSubmodule_iff K dT dU u.val).mp
          u.property).2 := by
  rfl

@[simp, grind =]
lemma twoTermHomShiftNegOneLinearEquiv_apply_twoTermHomShiftNegOneOf (K : Type*) [Semiring K]
    [Linear K C] {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) (u : T₀ ⟶ U₁)
    (hT : dT ≫ u = 0) (hU : u ≫ dU = 0) :
    twoTermHomShiftNegOneLinearEquiv K dT dU (twoTermHomShiftNegOneOf u hT hU) =
      ⟨u, (_root_.HomotopyCategory.mem_twoTermNegShiftSubmodule_iff K dT dU u).mpr ⟨hT, hU⟩⟩ := by
  simpa using (twoTermHomShiftNegOneLinearEquiv K dT dU).apply_symm_apply
    ⟨u, (_root_.HomotopyCategory.mem_twoTermNegShiftSubmodule_iff K dT dU u).mpr ⟨hT, hU⟩⟩

/-- Additive isomorphism identifying
`(T₁ ⟶ U₀) ⧸ HomotopyCategory.twoTermShiftOneAddSubgroup dT dU` with
`twoTerm dT ⟶ (twoTerm dU)⟦1⟧` in `Kᵇ(C)`. -/
noncomputable def twoTermHomShiftOneQuotAddEquiv {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    ((T₁ ⟶ U₀) ⧸ _root_.HomotopyCategory.twoTermShiftOneAddSubgroup dT dU) ≃+
      (twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧) :=
  (_root_.HomotopyCategory.twoTermHomShiftOneQuotAddEquiv dT dU).trans
    (homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) (1 : ℤ)).symm

/-- `K`-linear isomorphism identifying
`(T₁ ⟶ U₀) ⧸ HomotopyCategory.twoTermShiftOneSubmodule K dT dU` with
`twoTerm dT ⟶ (twoTerm dU)⟦1⟧` in `Kᵇ(C)` over any ring `K`. -/
noncomputable def twoTermHomShiftOneQuotLinearEquiv (K : Type*) [Ring K] [Linear K C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    ((T₁ ⟶ U₀) ⧸ _root_.HomotopyCategory.twoTermShiftOneSubmodule K dT dU) ≃ₗ[K]
      (twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧) :=
  _root_.HomotopyCategory.twoTermHomShiftOneQuotLinearEquiv K dT dU ≪≫ₗ
    (homShiftBoundedLinearEquiv K (twoTerm dT) (twoTerm dU) (1 : ℤ)).symm

/-- Every morphism `twoTerm dT ⟶ (twoTerm dU)⟦1⟧` in `Kᵇ(C)` vanishes if and only if every morphism
`w : T₁ ⟶ U₀` decomposes as `w = f₁ ≫ dU + dT ≫ f₀`. -/
theorem forall_hom_twoTerm_shift_one_eq_zero_iff {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (∀ φ : twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧, φ = 0) ↔
      ∀ w : T₁ ⟶ U₀, ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), w = f₁ ≫ dU + dT ≫ f₀ := by
  rw [← _root_.HomotopyCategory.forall_hom_twoTerm_shift_one_eq_zero_iff dT dU]
  let e := homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) (1 : ℤ)
  exact ⟨fun h ψ ↦ e.apply_symm_apply ψ ▸ (congrArg e (h (e.symm ψ))).trans e.map_zero,
    fun h φ ↦ e.symm_apply_apply φ ▸ (congrArg e.symm (h (e φ))).trans e.symm.map_zero⟩

/-- Every morphism `twoTerm dT ⟶ (twoTerm dU)⟦n⟧` in `Kᵇ(C)` vanishes when `n ≥ 2`. -/
theorem hom_twoTerm_shift_eq_zero_of_ge_two {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    {n : ℤ} (hn : 2 ≤ n) (φ : twoTerm dT ⟶ (twoTerm dU)⟦n⟧) : φ = 0 :=
  (homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) n).injective
    ((_root_.HomotopyCategory.hom_twoTerm_shift_eq_zero_of_ge_two hn _).trans
      (homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) n).map_zero.symm)

/-- Every morphism `twoTerm dT ⟶ (twoTerm dU)⟦n⟧` in `Kᵇ(C)` vanishes when `n ≤ -2`. -/
theorem hom_twoTerm_shift_eq_zero_of_le_neg_two {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    {n : ℤ} (hn : n ≤ -2) (φ : twoTerm dT ⟶ (twoTerm dU)⟦n⟧) : φ = 0 :=
  (homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) n).injective
    ((_root_.HomotopyCategory.hom_twoTerm_shift_eq_zero_of_le_neg_two hn _).trans
      (homShiftBoundedAddEquiv (twoTerm dT) (twoTerm dU) n).map_zero.symm)

/-- A two-term object `twoTerm d` in `Kᵇ(C)` is presilting if and only if every degree-`1` shifted
endomorphism `twoTerm d ⟶ (twoTerm d)⟦1⟧` vanishes. -/
theorem isPresilting_twoTerm_iff {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    IsPresilting (twoTerm d) ↔ ∀ φ : twoTerm d ⟶ (twoTerm d)⟦(1 : ℤ)⟧, φ = 0 := by
  refine ⟨fun h ↦ h 1 Int.zero_lt_one, fun h1 n hn φ ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1; exact h1 φ
  · exact hom_twoTerm_shift_eq_zero_of_ge_two (by omega) φ

/-- A two-term object `twoTerm d` in `Kᵇ(C)` is pretilting if and only if all shifted endomorphisms
in degrees `+1` and `-1` vanish. -/
theorem isPretilting_twoTerm_iff {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    IsPretilting (twoTerm d) ↔ (∀ φ : twoTerm d ⟶ (twoTerm d)⟦(1 : ℤ)⟧, φ = 0) ∧
      (∀ ψ : twoTerm d ⟶ (twoTerm d)⟦(-1 : ℤ)⟧, ψ = 0) := by
  refine ⟨fun h ↦ ⟨h 1 one_ne_zero, h (-1) (by omega)⟩, fun ⟨h1, hm1⟩ n hn φ ↦ ?_⟩
  by_cases hge : 2 ≤ n
  · exact hom_twoTerm_shift_eq_zero_of_ge_two hge φ
  · by_cases hle : n ≤ -2
    · exact hom_twoTerm_shift_eq_zero_of_le_neg_two hle φ
    · by_cases heq1 : n = 1
      · subst heq1; exact h1 φ
      · obtain rfl : n = -1 := by omega
        exact hm1 φ

end BoundedTwoTermCalculus
end TauCeti.HomotopyCategory.Bounded

section NonVacuityWitnesses
namespace ModuleCat

/-- Multiplication-by-`2` endomorphism `2 • 𝟙 _` on `ModuleCat.of (ZMod 4) (ZMod 4)`. -/
def mulTwoZModFourEnd : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
  (2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4))

lemma mulTwoZModFourEnd_def :
    mulTwoZModFourEnd = (2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)) := by rfl

/-- The square `mulTwoZModFourEnd ≫ mulTwoZModFourEnd` vanishes in `ModuleCat.{0} (ZMod 4)`. -/
theorem mulTwoZModFourEnd_comp_self : mulTwoZModFourEnd ≫ mulTwoZModFourEnd = 0 := by
  rw [mulTwoZModFourEnd_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  have h4 : (2 : ZMod 4) * 2 = 0 := by decide
  rw [h4, zero_smul]

/-- The multiplication-by-`2` endomorphism `mulTwoZModFourEnd` is nonzero in
`ModuleCat.{0} (ZMod 4)`. -/
theorem mulTwoZModFourEnd_ne_zero : mulTwoZModFourEnd ≠ 0 := fun h0 ↦
  (by decide : (2 : ZMod 4) ≠ 0)
    (by simpa [mulTwoZModFourEnd_def] using DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h0) 1)

/-- `mulTwoZModFourEnd` lies in `HomotopyCategory.twoTermNegShiftAddSubgroup` with respect to
itself. -/
theorem mem_twoTermNegShiftAddSubgroup_mulTwoZModFourEnd :
    mulTwoZModFourEnd ∈
      HomotopyCategory.twoTermNegShiftAddSubgroup mulTwoZModFourEnd mulTwoZModFourEnd :=
  (HomotopyCategory.mem_twoTermNegShiftAddSubgroup_iff _ _ _).mpr
    ⟨mulTwoZModFourEnd_comp_self, mulTwoZModFourEnd_comp_self⟩

end ModuleCat

namespace TauCeti.HomotopyCategory.Bounded

/-- Domain-authentic non-vacuity witness: on `ModuleCat.{0} (ZMod 4)` with `d₂ = 2 • 𝟙 _`, the
degree-`(-1)` shifted morphism group `twoTerm d₂ ⟶ (twoTerm d₂)⟦-1⟧` in
`TauCeti.HomotopyCategory.Bounded (ModuleCat.{0} (ZMod 4))` is `Nontrivial`. -/
theorem nontrivial_twoTerm_mulTwoZModFourEnd_shift_neg_one :
    Nontrivial
      (twoTerm ModuleCat.mulTwoZModFourEnd ⟶ (twoTerm ModuleCat.mulTwoZModFourEnd)⟦(-1 : ℤ)⟧) := by
  let u : _root_.HomotopyCategory.twoTermNegShiftAddSubgroup
      ModuleCat.mulTwoZModFourEnd ModuleCat.mulTwoZModFourEnd :=
    ⟨ModuleCat.mulTwoZModFourEnd, ModuleCat.mem_twoTermNegShiftAddSubgroup_mulTwoZModFourEnd⟩
  have hu : u ≠ 0 := fun h0 ↦ ModuleCat.mulTwoZModFourEnd_ne_zero (congrArg Subtype.val h0)
  have : Nontrivial (_root_.HomotopyCategory.twoTermNegShiftAddSubgroup
      ModuleCat.mulTwoZModFourEnd ModuleCat.mulTwoZModFourEnd) := ⟨⟨u, 0, hu⟩⟩
  exact (twoTermHomShiftNegOneAddEquiv
    ModuleCat.mulTwoZModFourEnd ModuleCat.mulTwoZModFourEnd).toEquiv.nontrivial

/-- Domain-authentic negative witness: on `ModuleCat.{0} (ZMod 4)` with `d₂ = 2 • 𝟙 _`, the bounded
two-term complex `twoTerm d₂` is not pretilting. -/
theorem not_isPretilting_twoTerm_mulTwoZModFourEnd :
    ¬ IsPretilting (twoTerm ModuleCat.mulTwoZModFourEnd) := by
  rw [isPretilting_twoTerm_iff]; rintro ⟨_, hm1⟩
  have : Nontrivial
      (twoTerm ModuleCat.mulTwoZModFourEnd ⟶ (twoTerm ModuleCat.mulTwoZModFourEnd)⟦(-1 : ℤ)⟧) :=
    nontrivial_twoTerm_mulTwoZModFourEnd_shift_neg_one
  obtain ⟨ψ₁, ψ₂, hne⟩ := exists_pair_ne
    (twoTerm ModuleCat.mulTwoZModFourEnd ⟶ (twoTerm ModuleCat.mulTwoZModFourEnd)⟦(-1 : ℤ)⟧)
  exact hne ((hm1 ψ₁).trans (hm1 ψ₂).symm)

end TauCeti.HomotopyCategory.Bounded
end NonVacuityWitnesses
