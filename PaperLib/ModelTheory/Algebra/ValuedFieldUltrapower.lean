/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence

import PaperLib.RingTheory.HahnSeries.PClosed
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.ModelTheory.Skolem
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Ultrapowers of Valued Fields, $t$-Henselianity, Embedded Residues, and $\mathbb{Z}$-Largeness

This module constructs ultrapowers of fields (`UltrapowerField`) and valuation subrings
(`ultrapower`), proves residue-field commutation with ultrapowers and transfer of parameter
definability, and establishes the model-theoretic field notions `PaperLib.Field.IsTHenselian`,
`PaperLib.Field.HasEmbeddedResidue`, and `PaperLib.Field.IsZLarge` together with their
elementary-equivalence invariance and foundational base cases (`not_isTHenselian_of_finite`,
`isZLarge_of_isAlgClosed`).

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.FirstOrder.ValuedField.UltrapowerField`,
  `PaperLib.FirstOrder.ValuedField.ultrapower`,
  `PaperLib.FirstOrder.ValuedField.valElemEquiv_ultrapower`,
  `PaperLib.FirstOrder.ValuedField.ringElemEquiv_ultrapowerField`,
  `PaperLib.FirstOrder.ValuedField.residueFieldUltrapowerEquiv`,
  `PaperLib.FirstOrder.ValuedField.residueFieldUltrapowerEquiv_residue_ofFun`,
  `PaperLib.FirstOrder.ValuedField.isRingDefinable_ultrapower_const_params`,
  `PaperLib.FirstOrder.ValuedField.isRingDefinable_ultrapower_of_isRingDefinable`.
- `PaperLib.Field.IsTHenselian`, `PaperLib.Field.HasEmbeddedResidue`,
  `PaperLib.Field.IsZLarge`, `PaperLib.Field.not_isTHenselian_of_finite`,
  `PaperLib.Field.isZLarge_of_isAlgClosed`.

## References

- S. Anscombe and A. Fehm, *Characterizing diophantine henselian valuation rings and valuation
  ideals*, Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322.
  DOI: `10.1112/plms.12042`.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**, Cambridge
  University Press, 1993. DOI: `10.1017/CBO9780511551574`.
- A. Prestel and M. Ziegler, *Model theoretic methods in the theory of topological fields*,
  J. Reine Angew. Math. **299/300** (1978), 318–341. DOI: `10.1515/crll.1978.299-300.318`.
* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

public section

universe u v w

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Polynomial

/-! ### Ultrapowers of Fields and Valued Fields -/

namespace PaperLib.FirstOrder.ValuedField

open _root_.FirstOrder.ValuedField

/-- The ultrapower of a field $K$ along an ultrafilter $\mathcal{U}$ on an index type $I$, wrapped
as a dedicated type carrying its coordinatewise `Field` instance without colliding with instances
on `Filter.Germ`. -/
@[expose] def UltrapowerField {I : Type v} (U : Ultrafilter I) (K : Type u) :
    Type (max u v) :=
  Language.Ultrapower U K

namespace UltrapowerField

variable {I : Type v} {K : Type u}

/-- Equivalence between `UltrapowerField U K` and `Filter.Germ (U : Filter I) K`. -/
@[expose] def toGerm (U : Ultrafilter I) (K : Type u) :
    UltrapowerField U K ≃ Filter.Germ (U : Filter I) K :=
  _root_.Equiv.refl _

/-- Equivalence between `UltrapowerField U K` and `Language.Ultrapower U K`. -/
@[expose] def toUltrapower (U : Ultrafilter I) (K : Type u) :
    UltrapowerField U K ≃ Language.Ultrapower U K :=
  _root_.Equiv.refl _

/-- Construct an element of `UltrapowerField U K` from a sequence `f : I → K`. -/
@[expose] def ofFun (U : Ultrafilter I) (f : I → K) : UltrapowerField U K :=
  (f : Filter.Germ (U : Filter I) K)

/-- The canonical diagonal element `const U x` in `UltrapowerField U K`. -/
@[expose] def const (U : Ultrafilter I) (x : K) : UltrapowerField U K :=
  ofFun U (fun _ ↦ x)

/-- Definitional equality for `UltrapowerField.const`. -/
theorem const_def (U : Ultrafilter I) (x : K) : const U x = ofFun U (fun _ ↦ x) := rfl

/-- Two sequences represent the same element of `UltrapowerField U K` if and only if they agree
$\mathcal{U}$-almost everywhere. -/
theorem ofFun_eq_iff (U : Ultrafilter I) {f g : I → K} :
    ofFun U f = ofFun U g ↔ ∀ᶠ i in (U : Filter I), f i = g i :=
  Filter.Germ.coe_eq

/-- Every element of `UltrapowerField U K` is represented by some sequence `f : I → K`. -/
theorem exists_ofFun {U : Ultrafilter I} (x : UltrapowerField U K) :
    ∃ f : I → K, ofFun U f = x :=
  Quotient.exists_rep x

/-- Induction principle on `UltrapowerField U K`. -/
theorem induction_on {U : Ultrafilter I} {P : UltrapowerField U K → Prop}
    (x : UltrapowerField U K) (h : ∀ f : I → K, P (ofFun U f)) : P x := by
  obtain ⟨f, rfl⟩ := exists_ofFun x
  exact h f

/-- The coordinatewise field structure on `UltrapowerField U K`. -/
noncomputable instance instField (U : Ultrafilter I) (K : Type u) [_root_.Field K] :
    _root_.Field (UltrapowerField U K) :=
  let _ : CommRing (UltrapowerField U K) :=
    inferInstanceAs (CommRing (Filter.Germ (U : Filter I) K))
  let _ : Inv (UltrapowerField U K) := ⟨Filter.Germ.map Inv.inv⟩
  let _ : Div (UltrapowerField U K) := ⟨fun x y ↦ x * y⁻¹⟩
  let _ : NNRatCast (UltrapowerField U K) := ⟨NNRat.castRec⟩
  let _ : RatCast (UltrapowerField U K) := ⟨Rat.castRec⟩
  { exists_pair_ne := ⟨0, 1, fun h01 ↦ by
      have h : ∀ᶠ _ in (U : Filter I), (0 : K) = 1 := (ofFun_eq_iff U).mp h01
      have hne : ∀ᶠ _ in (U : Filter I), (0 : K) ≠ 1 :=
        Filter.Eventually.of_forall fun _ ↦ zero_ne_one
      have hf : ∀ᶠ _ in (U : Filter I), False := (h.and hne).mono fun _ ⟨h1, h2⟩ ↦ h2 h1
      exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hf)⟩
    mul_inv_cancel := fun x hx ↦ by
      obtain ⟨f, rfl⟩ := exists_ofFun x
      have hne : ∀ᶠ i in (U : Filter I), f i ≠ 0 :=
        U.eventually_not.mpr fun h ↦ hx ((ofFun_eq_iff U).mpr h)
      change ofFun U f * ofFun U (fun i ↦ (f i)⁻¹) = ofFun U (fun _ ↦ 1)
      have hmul : ofFun U f * ofFun U (fun i ↦ (f i)⁻¹) = ofFun U (fun i ↦ f i * (f i)⁻¹) := rfl
      rw [hmul, ofFun_eq_iff]
      filter_upwards [hne] with i hi
      exact mul_inv_cancel₀ hi
    inv_zero := by
      change ofFun U (fun _ : I ↦ (0 : K)⁻¹) = ofFun U (fun _ ↦ 0)
      rw [ofFun_eq_iff]
      exact Filter.Eventually.of_forall fun _ ↦ inv_zero
    nnqsmul := fun q x ↦ (q : UltrapowerField U K) * x
    qsmul := fun q x ↦ (q : UltrapowerField U K) * x }

section OfFunRingOps

variable [_root_.Field K]

@[simp] theorem ofFun_zero (U : Ultrafilter I) :
    ofFun U (fun _ : I ↦ (0 : K)) = 0 := rfl

@[simp] theorem ofFun_one (U : Ultrafilter I) :
    ofFun U (fun _ : I ↦ (1 : K)) = 1 := rfl

@[simp] theorem ofFun_add (U : Ultrafilter I) (f g : I → K) :
    ofFun U f + ofFun U g = ofFun U (fun i ↦ f i + g i) := rfl

@[simp] theorem ofFun_mul (U : Ultrafilter I) (f g : I → K) :
    ofFun U f * ofFun U g = ofFun U (fun i ↦ f i * g i) := rfl

@[simp] theorem ofFun_neg (U : Ultrafilter I) (f : I → K) :
    -ofFun U f = ofFun U (fun i ↦ -f i) := rfl

@[simp] theorem ofFun_inv (U : Ultrafilter I) (f : I → K) :
    (ofFun U f)⁻¹ = ofFun U (fun i ↦ (f i)⁻¹) := rfl

end OfFunRingOps

end UltrapowerField

/-- The ultrapower of a valuation subring `A : ValuationSubring K` inside `UltrapowerField U K`,
consisting of germs of sequences that lie in `A` $\mathcal{U}$-almost everywhere. -/
noncomputable def ultrapower {I : Type v} (U : Ultrafilter I) {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) : ValuationSubring (UltrapowerField U K) where
  carrier := {x : UltrapowerField U K |
    ∃ f : I → K, UltrapowerField.ofFun U f = x ∧ ∀ᶠ i in (U : Filter I), f i ∈ A}
  zero_mem' := ⟨fun _ ↦ 0, rfl, Filter.Eventually.of_forall fun _ ↦ A.zero_mem⟩
  one_mem' := ⟨fun _ ↦ 1, rfl, Filter.Eventually.of_forall fun _ ↦ A.one_mem⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨fun i ↦ f i + g i, (UltrapowerField.ofFun_add U f g).symm, ?_⟩
    filter_upwards [hf, hg] with i hfi hgi
    exact add_mem hfi hgi
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨fun i ↦ f i * g i, (UltrapowerField.ofFun_mul U f g).symm, ?_⟩
    filter_upwards [hf, hg] with i hfi hgi
    exact mul_mem hfi hgi
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    refine ⟨fun i ↦ -f i, (UltrapowerField.ofFun_neg U f).symm, ?_⟩
    filter_upwards [hf] with i hfi
    exact neg_mem hfi
  mem_or_inv_mem' := fun x ↦ by
    obtain ⟨f, rfl⟩ := UltrapowerField.exists_ofFun x
    have hall : ∀ᶠ i in (U : Filter I), f i ∈ A ∨ (f i)⁻¹ ∈ A :=
      Filter.Eventually.of_forall fun i ↦ A.mem_or_inv_mem (f i)
    rcases U.eventually_or.mp hall with hf | hfi
    · exact Or.inl ⟨f, rfl, hf⟩
    · exact Or.inr ⟨fun i ↦ (f i)⁻¹, (UltrapowerField.ofFun_inv U f).symm, hfi⟩

/-- Membership of `UltrapowerField.ofFun U f` in `ultrapower U A` is equivalent to
$\mathcal{U}$-almost-everywhere membership in `A`. -/
theorem mem_ultrapower_ofFun_iff {I : Type v} (U : Ultrafilter I) {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (f : I → K) :
    UltrapowerField.ofFun U f ∈ ultrapower U A ↔ ∀ᶠ i in (U : Filter I), f i ∈ A := by
  constructor
  · intro h
    change ∃ g : I → K, UltrapowerField.ofFun U g = UltrapowerField.ofFun U f ∧
      ∀ᶠ i in (U : Filter I), g i ∈ A at h
    rcases h with ⟨g, hgf, hg⟩
    have heq := (UltrapowerField.ofFun_eq_iff U).mp hgf
    filter_upwards [hg, heq] with i hgi hi
    rwa [← hi]
  · exact fun hf ↦ ⟨f, rfl, hf⟩

/-- Canonical $\mathcal{L}_{\mathrm{val}}$-isomorphism between
`(UltrapowerField U K, ultrapower U A)`
and the model-theoretic ultrapower of `(K, valStructure A)`. -/
private noncomputable def ultrapowerValEquiv {I : Type v} (U : Ultrafilter I) {K : Type u}
    [_root_.Field K] (A : ValuationSubring K) :
    let _ := valStructure A
    let _ := valStructure (ultrapower U A)
    Language.valuedRing.Equiv (UltrapowerField U K) (Language.Ultrapower U K) := by
  let _ := valStructure A
  let _ := valStructure (ultrapower U A)
  refine
    { toEquiv := UltrapowerField.toUltrapower U K
      map_fun' := ?_
      map_rel' := ?_ }
  · intro n f x
    choose g hg using fun j : Fin n ↦ UltrapowerField.exists_ofFun (x j)
    have hx_eq : x = fun j ↦ UltrapowerField.ofFun U (g j) := funext fun j ↦ (hg j).symm
    rw [hx_eq]
    have hcomp : ((UltrapowerField.toUltrapower U K).toFun ∘ fun j ↦ UltrapowerField.ofFun U (g j))
        = fun j ↦ ((g j : (U : Filter I).Product (fun _ ↦ K)) : Language.Ultrapower U K) := rfl
    rw [hcomp]
    have hcast := Language.Ultraproduct.funMap_cast
      (L := Language.valuedRing) (M := fun _ ↦ K) (u := U) f g
    refine Eq.trans ?_ hcast.symm
    rcases f with f | f
    · rw [valStructure_funMap_inl]
      cases f <;> rfl
    · exact Empty.elim f
  · intro n r x
    rcases r with r | r
    · exact Empty.elim r
    · cases n with
      | zero => exact Empty.elim r
      | succ m =>
        cases m with
        | zero =>
          rcases r with ⟨⟩
          have hr : (Sum.inr () : Language.valuedRing.Relations 1) =
              Language.valuedRing.valRel := Language.valuedRing.valRel_def.symm
          rw [hr, valStructure_relMap_valRel]
          obtain ⟨g, hg⟩ := UltrapowerField.exists_ofFun (x 0)
          have h0eq : ((UltrapowerField.toUltrapower U K).toFun ∘ x) =
              fun _ : Fin 1 ↦ (g : Language.Ultrapower U K) := by
            ext i
            fin_cases i
            exact congrArg (UltrapowerField.toUltrapower U K) hg.symm
          rw [h0eq, ← hg]
          change (∀ᶠ j in (U : Filter I),
              @Language.Structure.RelMap _ K (valStructure A) 1
                Language.valuedRing.valRel (fun _ : Fin 1 ↦ g j)) ↔
            UltrapowerField.ofFun U g ∈ ultrapower U A
          have h1 : ∀ j : I, (fun _ : Fin 1 ↦ g j) = ![g j] := fun j ↦ by
            ext k; fin_cases k; rfl
          simp_rw [h1, valStructure_relMap_valRel, Matrix.cons_val_zero, mem_ultrapower_ofFun_iff]
        | succ k => exact Empty.elim r

/-- A valued field `(K, A)` is $\mathcal{L}_{\mathrm{val}}$-elementarily equivalent to its
ultrapower `(UltrapowerField U K, ultrapower U A)`. -/
theorem valElemEquiv_ultrapower {I : Type v} (U : Ultrafilter I) {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) :
    ValElemEquiv A (ultrapower U A) := by
  let _ := valStructure A
  let _ := valStructure (ultrapower U A)
  have h1 : Language.ElementarilyEquivalent Language.valuedRing K (Language.Ultrapower U K) :=
    Language.Ultrapower.elementarilyEquivalent Language.valuedRing K U
  have h2 : Language.ElementarilyEquivalent Language.valuedRing (Language.Ultrapower U K)
      (UltrapowerField U K) :=
    (ultrapowerValEquiv U A).symm.toElementaryEmbedding.elementarilyEquivalent
  exact h1.trans h2

/-- A field `K` is $\mathcal{L}_{\mathrm{ring}}$-elementarily equivalent to its ultrapower
`UltrapowerField U K`. -/
theorem ringElemEquiv_ultrapowerField {I : Type v} (U : Ultrafilter I) (K : Type u)
    [_root_.Field K] :
    RingElemEquiv K (UltrapowerField U K) :=
  (valElemEquiv_ultrapower U (⊤ : ValuationSubring K)).ringElemEquiv

/-- The ultrapower valuation subring `ultrapower U A` is proper if and only if `A` is proper. -/
theorem ultrapower_ne_top_iff {I : Type v} (U : Ultrafilter I) {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) :
    ultrapower U A ≠ ⊤ ↔ A ≠ ⊤ :=
  (valElemEquiv_ultrapower U A).ne_top_iff.symm

private noncomputable def residueFieldUltrapowerToFunAux {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    (a : ultrapower U A) : UltrapowerField U (IsLocalRing.ResidueField A) := by
  classical
  exact Quotient.liftOn' a.val
    (fun f ↦ UltrapowerField.ofFun U fun i ↦
      if h : f i ∈ A then IsLocalRing.residue A ⟨f i, h⟩ else 0)
    (fun _ _ hfg ↦ by
      dsimp only
      rw [UltrapowerField.ofFun_eq_iff]
      filter_upwards [hfg] with i hfi
      simp [hfi])

private noncomputable def residueFieldUltrapowerHom {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    ultrapower U A →+* UltrapowerField U (IsLocalRing.ResidueField A) where
  toFun := residueFieldUltrapowerToFunAux U A
  map_one' := by
    classical
    change UltrapowerField.ofFun U _ = UltrapowerField.ofFun U (fun _ ↦ 1)
    rw [UltrapowerField.ofFun_eq_iff]
    exact Filter.Eventually.of_forall fun _ ↦ by
      simp only [A.one_mem, ↓reduceDIte]; exact map_one (IsLocalRing.residue A)
  map_zero' := by
    classical
    change UltrapowerField.ofFun U _ = UltrapowerField.ofFun U (fun _ ↦ 0)
    rw [UltrapowerField.ofFun_eq_iff]
    exact Filter.Eventually.of_forall fun _ ↦ by
      simp only [A.zero_mem, ↓reduceDIte]; exact map_zero (IsLocalRing.residue A)
  map_add' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    classical
    obtain ⟨f, rfl⟩ := UltrapowerField.exists_ofFun x
    obtain ⟨g, rfl⟩ := UltrapowerField.exists_ofFun y
    have hf := (mem_ultrapower_ofFun_iff U A f).mp hx
    have hg := (mem_ultrapower_ofFun_iff U A g).mp hy
    change UltrapowerField.ofFun U _ = UltrapowerField.ofFun U _ + UltrapowerField.ofFun U _
    rw [UltrapowerField.ofFun_add, UltrapowerField.ofFun_eq_iff]
    filter_upwards [hf, hg] with i hfi hgi
    simp only [add_mem hfi hgi, hfi, hgi, ↓reduceDIte]
    exact map_add (IsLocalRing.residue A) ⟨f i, hfi⟩ ⟨g i, hgi⟩
  map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    classical
    obtain ⟨f, rfl⟩ := UltrapowerField.exists_ofFun x
    obtain ⟨g, rfl⟩ := UltrapowerField.exists_ofFun y
    have hf := (mem_ultrapower_ofFun_iff U A f).mp hx
    have hg := (mem_ultrapower_ofFun_iff U A g).mp hy
    change UltrapowerField.ofFun U _ = UltrapowerField.ofFun U _ * UltrapowerField.ofFun U _
    rw [UltrapowerField.ofFun_mul, UltrapowerField.ofFun_eq_iff]
    filter_upwards [hf, hg] with i hfi hgi
    simp only [mul_mem hfi hgi, hfi, hgi, ↓reduceDIte]
    exact map_mul (IsLocalRing.residue A) ⟨f i, hfi⟩ ⟨g i, hgi⟩

private lemma residueFieldUltrapowerHom_surjective {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    Function.Surjective (residueFieldUltrapowerHom U A) := fun r ↦ by
  classical
  obtain ⟨g, rfl⟩ := UltrapowerField.exists_ofFun r
  choose a ha using fun i ↦ IsLocalRing.residue_surjective (g i)
  have ha_mem : UltrapowerField.ofFun U (fun i ↦ (a i : K)) ∈ ultrapower U A :=
    (mem_ultrapower_ofFun_iff U A _).mpr (Filter.Eventually.of_forall fun i ↦ (a i).property)
  refine ⟨⟨UltrapowerField.ofFun U (fun i ↦ (a i : K)), ha_mem⟩, ?_⟩
  change UltrapowerField.ofFun U _ = UltrapowerField.ofFun U g
  rw [UltrapowerField.ofFun_eq_iff]
  refine Filter.Eventually.of_forall fun i ↦ ?_
  simp only [(a i).property, ↓reduceDIte, Subtype.coe_eta]
  exact ha i

private lemma ker_residueFieldUltrapowerHom {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    RingHom.ker (residueFieldUltrapowerHom U A) = IsLocalRing.maximalIdeal (ultrapower U A) := by
  classical
  ext a
  rcases a with ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := UltrapowerField.exists_ofFun x
  have hf : ∀ᶠ i in (U : Filter I), f i ∈ A := (mem_ultrapower_ofFun_iff U A f).mp hx
  rw [RingHom.mem_ker]
  change UltrapowerField.ofFun U _ = 0 ↔ _
  rw [← UltrapowerField.ofFun_zero, UltrapowerField.ofFun_eq_iff]
  have hmax : (⟨UltrapowerField.ofFun U f, hx⟩ : ultrapower U A) ∈
      IsLocalRing.maximalIdeal (ultrapower U A) ↔
      ¬ IsUnit (⟨UltrapowerField.ofFun U f, hx⟩ : ultrapower U A) :=
    (IsLocalRing.mem_maximalIdeal _).trans mem_nonunits_iff
  rw [hmax]
  have hunit_iff : ∀ (g : I → K) (hg_mem : UltrapowerField.ofFun U g ∈ ultrapower U A),
      IsUnit (⟨UltrapowerField.ofFun U g, hg_mem⟩ : ultrapower U A) ↔
        ∀ᶠ i in (U : Filter I), ∃ h : g i ∈ A, IsUnit (⟨g i, h⟩ : A) := by
    intro g hg_mem
    have hg : ∀ᶠ i in (U : Filter I), g i ∈ A := (mem_ultrapower_ofFun_iff U A g).mp hg_mem
    constructor
    · intro hu
      obtain ⟨⟨y, hy⟩, hgy⟩ := isUnit_iff_exists_inv.mp hu
      obtain ⟨k, rfl⟩ := UltrapowerField.exists_ofFun y
      have hk : ∀ᶠ i in (U : Filter I), k i ∈ A := (mem_ultrapower_ofFun_iff U A k).mp hy
      have hprod : ∀ᶠ i in (U : Filter I), g i * k i = 1 :=
        (UltrapowerField.ofFun_eq_iff U).mp (congrArg Subtype.val hgy)
      filter_upwards [hg, hk, hprod] with i hgi hki h1
      exact ⟨hgi, isUnit_iff_exists_inv.mpr ⟨⟨k i, hki⟩, Subtype.ext h1⟩⟩
    · intro hu
      have hinv : ∀ᶠ i in (U : Filter I), (g i)⁻¹ ∈ A ∧ g i * (g i)⁻¹ = 1 := by
        filter_upwards [hu] with i ⟨hgi, hiu⟩
        obtain ⟨⟨b, hb⟩, hgb⟩ := isUnit_iff_exists_inv.mp hiu
        have hgb' : g i * b = 1 := congrArg Subtype.val hgb
        have hbi : b = (g i)⁻¹ := eq_inv_of_mul_eq_one_right hgb'
        exact ⟨hbi ▸ hb, hbi ▸ hgb'⟩
      have hinv_mem : UltrapowerField.ofFun U (fun i ↦ (g i)⁻¹) ∈ ultrapower U A :=
        (mem_ultrapower_ofFun_iff U A _).mpr (hinv.mono fun _ h ↦ h.1)
      refine isUnit_iff_exists_inv.mpr ⟨⟨UltrapowerField.ofFun U (fun i ↦ (g i)⁻¹),
        hinv_mem⟩, Subtype.ext ?_⟩
      change UltrapowerField.ofFun U g * UltrapowerField.ofFun U (fun i ↦ (g i)⁻¹) = 1
      rw [UltrapowerField.ofFun_mul, ← UltrapowerField.ofFun_one, UltrapowerField.ofFun_eq_iff]
      exact hinv.mono fun _ h ↦ h.2
  rw [hunit_iff f hx]
  constructor
  · intro h0 hu
    have hfalse : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h0, hu] with i hi ⟨hfi, hiu⟩
      simp only [hfi, ↓reduceDIte] at hi
      exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hi) hiu
    exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
  · intro hnot
    have hne : ∀ᶠ i in (U : Filter I), ¬ ∃ h : f i ∈ A, IsUnit (⟨f i, h⟩ : A) :=
      U.eventually_not.mpr hnot
    filter_upwards [hf, hne] with i hfi hni
    simp only [hfi, ↓reduceDIte]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ hni ⟨hfi, hu⟩))

/-- The residue field of an ultrapower valued field is canonically isomorphic to the ultrapower
of the residue field. -/
noncomputable def residueFieldUltrapowerEquiv {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    IsLocalRing.ResidueField (ultrapower U A) ≃+*
      UltrapowerField U (IsLocalRing.ResidueField A) :=
  (Ideal.quotEquivOfEq (ker_residueFieldUltrapowerHom U A).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residueFieldUltrapowerHom_surjective U A))

/-- Evaluation of `residueFieldUltrapowerEquiv` on the residue of a sequence element
`UltrapowerField.ofFun U f ∈ ultrapower U A`. -/
@[simp]
theorem residueFieldUltrapowerEquiv_residue_ofFun {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    (f : I → K) (hf : UltrapowerField.ofFun U f ∈ ultrapower U A) :
    residueFieldUltrapowerEquiv U A
        (IsLocalRing.residue (ultrapower U A) ⟨UltrapowerField.ofFun U f, hf⟩) =
      let _ := Classical.propDecidable
      UltrapowerField.ofFun U
        (fun i ↦ if h : f i ∈ A then IsLocalRing.residue A ⟨f i, h⟩ else 0) := by
  classical
  change (RingHom.quotientKerEquivOfSurjective (residueFieldUltrapowerHom_surjective U A))
    ((Ideal.quotEquivOfEq (ker_residueFieldUltrapowerHom U A).symm)
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ultrapower U A))
        ⟨UltrapowerField.ofFun U f, hf⟩)) = _
  rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- `residueFieldUltrapowerEquiv` commutes with the diagonal residue embeddings. -/
@[simp]
theorem residueFieldUltrapowerEquiv_residue_const {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] (A : ValuationSubring K) (a : A) :
    residueFieldUltrapowerEquiv U A
        (IsLocalRing.residue (ultrapower U A)
          ⟨UltrapowerField.const U (a : K),
            (mem_ultrapower_ofFun_iff U A _).mpr
                (Filter.Eventually.of_forall fun _ ↦ a.property)⟩) =
      UltrapowerField.const U (IsLocalRing.residue A a) := by
  classical
  have h := residueFieldUltrapowerEquiv_residue_ofFun U A (fun _ ↦ (a : K))
    ((mem_ultrapower_ofFun_iff U A _).mpr (Filter.Eventually.of_forall fun _ ↦ a.property))
  refine h.trans ?_
  simp only [a.property, ↓reduceDIte, Subtype.coe_eta]
  rfl

/-- Explicit-parameter form of `isRingDefinable_ultrapower_of_isRingDefinable`: if a formula
`φ` with parameters `c : Fin n → K` defines `A` in `K`, then the same formula `φ` with diagonal
parameters `fun j ↦ UltrapowerField.const U (c j)` defines `ultrapower U A` in
`UltrapowerField U K`. -/
theorem isRingDefinable_ultrapower_const_params {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] {A : ValuationSubring K} {n : ℕ}
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K)
    (hφ : ∀ x : K, x ∈ A ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ (Sum.elim ![x] c)) :
    ∀ x : UltrapowerField U K, x ∈ ultrapower U A ↔
      @Language.Formula.Realize Language.ring (UltrapowerField U K)
        (FirstOrder.Ring.compatibleRingOfRing (UltrapowerField U K)).toStructure _ φ
        (Sum.elim ![x] (fun j ↦ UltrapowerField.const U (c j))) := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.ring.Structure (UltrapowerField U K) :=
    (FirstOrder.Ring.compatibleRingOfRing (UltrapowerField U K)).toStructure
  let eRing : Language.ring.Equiv (UltrapowerField U K) (Language.Ultrapower U K) :=
    { toEquiv := UltrapowerField.toUltrapower U K
      map_fun' := by
        intro m f x
        choose g hg using fun j : Fin m ↦ UltrapowerField.exists_ofFun (x j)
        have hx_eq : x = fun j ↦ UltrapowerField.ofFun U (g j) := funext fun j ↦ (hg j).symm
        rw [hx_eq]
        have hcomp :
            ((UltrapowerField.toUltrapower U K).toFun ∘ fun j ↦ UltrapowerField.ofFun U (g j)) =
            fun j ↦ ((g j : (U : Filter I).Product (fun _ ↦ K)) : Language.Ultrapower U K) := rfl
        rw [hcomp]
        have hcast := Language.Ultraproduct.funMap_cast
          (L := Language.ring) (M := fun _ ↦ K) (u := U) f g
        refine Eq.trans ?_ hcast.symm
        cases f <;> rfl
      map_rel' := fun r _ ↦ Empty.elim r }
  intro x
  obtain ⟨f, rfl⟩ := UltrapowerField.exists_ofFun x
  rw [mem_ultrapower_ofFun_iff]
  have h1 : ∀ i : I, f i ∈ A ↔ φ.Realize (Sum.elim ![f i] c) := fun i ↦ hφ (f i)
  have heq : (∀ᶠ i in (U : Filter I), f i ∈ A) ↔
      (∀ᶠ i in (U : Filter I), φ.Realize (Sum.elim ![f i] c)) :=
    Filter.eventually_congr (Filter.Eventually.of_forall h1)
  rw [heq]
  have hlos : φ.Realize (fun z : Fin 1 ⊕ Fin n ↦
        ((fun i : I ↦ Sum.elim ![f i] c z) : Language.Ultrapower U K)) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize (Sum.elim ![f i] c) :=
    Language.Ultraproduct.realize_formula_cast (L := Language.ring) (M := fun _ ↦ K) (u := U)
      φ (fun z i ↦ Sum.elim ![f i] c z)
  rw [← hlos]
  have hcomp :
      eRing ∘ Sum.elim ![UltrapowerField.ofFun U f] (fun j ↦ UltrapowerField.const U (c j)) =
      fun z ↦ ((fun i : I ↦ Sum.elim ![f i] c z) : Language.Ultrapower U K) := by
    ext z
    cases z with
    | inl k => fin_cases k; rfl
    | inr j => rfl
  rw [← hcomp]
  exact StrongHomClass.realize_formula (g := eRing) φ

/-- Parameter-definability in $\mathcal{L}_{\mathrm{ring}}$ transfers to ultrapowers via Łoś's
theorem. -/
theorem isRingDefinable_ultrapower_of_isRingDefinable {I : Type v} (U : Ultrafilter I)
    {K : Type u} [_root_.Field K] {A : ValuationSubring K} (hA : A.IsRingDefinable) :
    (ultrapower U A).IsRingDefinable := by
  rw [ValuationSubring.isRingDefinable_def] at hA ⊢
  obtain ⟨n, φ, c, hφ⟩ := hA
  exact ⟨n, φ, fun j ↦ UltrapowerField.const U (c j),
    isRingDefinable_ultrapower_const_params U φ c hφ⟩

end PaperLib.FirstOrder.ValuedField

/-! ### $t$-Henselian, Embedded-Residue, and $\mathbb{Z}$-Large Fields -/

namespace PaperLib.Field

open _root_.FirstOrder.ValuedField PaperLib.FirstOrder.ValuedField

/-- A field $K$ is $t$-henselian if it is elementarily equivalent in $\mathcal{L}_{\mathrm{ring}}$
to a field carrying a nontrivial henselian valuation subring. -/
@[expose] def IsTHenselian (K : Type u) [_root_.Field K] : Prop :=
  ∃ (L : Type u) (_ : _root_.Field L) (A : ValuationSubring L),
    RingElemEquiv K L ∧ A ≠ ⊤ ∧ HenselianLocalRing A

/-- Definitional equality for `PaperLib.Field.IsTHenselian`. -/
theorem isTHenselian_def (K : Type u) [_root_.Field K] :
    IsTHenselian K =
      ∃ (L : Type u) (_ : _root_.Field L) (A : ValuationSubring L),
        RingElemEquiv K L ∧ A ≠ ⊤ ∧ HenselianLocalRing A :=
  rfl

/-- A field $K$ has an embedded residue field if some elementarily equivalent field $K'$ carries a
nontrivial valuation subring whose residue field embeds into $K'$. -/
@[expose] def HasEmbeddedResidue (K : Type u) [_root_.Field K] : Prop :=
  ∃ (K' : Type u) (_ : _root_.Field K') (A : ValuationSubring K'),
    RingElemEquiv K K' ∧ A ≠ ⊤ ∧ Nonempty (IsLocalRing.ResidueField A →+* K')

/-- Definitional equality for `PaperLib.Field.HasEmbeddedResidue`. -/
theorem hasEmbeddedResidue_def (K : Type u) [_root_.Field K] :
    HasEmbeddedResidue K =
      ∃ (K' : Type u) (_ : _root_.Field K') (A : ValuationSubring K'),
        RingElemEquiv K K' ∧ A ≠ ⊤ ∧ Nonempty (IsLocalRing.ResidueField A →+* K') :=
  rfl

/-- A field $K$ is $\mathbb{Z}$-large if some elementarily equivalent field $K'$ contains a
subfield $E$ carrying a nontrivial henselian valuation subring whose residue field is isomorphic
to $K'$. -/
@[expose] def IsZLarge (K : Type u) [_root_.Field K] : Prop :=
  ∃ (K' : Type u) (_ : _root_.Field K') (E : Subfield K') (A : ValuationSubring E),
    RingElemEquiv K K' ∧ A ≠ ⊤ ∧ HenselianLocalRing A ∧
      Nonempty (IsLocalRing.ResidueField A ≃+* K')

/-- Definitional equality for `PaperLib.Field.IsZLarge`. -/
theorem isZLarge_def (K : Type u) [_root_.Field K] :
    IsZLarge K =
      ∃ (K' : Type u) (_ : _root_.Field K') (E : Subfield K') (A : ValuationSubring E),
        RingElemEquiv K K' ∧ A ≠ ⊤ ∧ HenselianLocalRing A ∧
          Nonempty (IsLocalRing.ResidueField A ≃+* K') :=
  rfl

private inductive FieldAuxFun0 : Type | zero | one

private inductive FieldAuxFun1 : Type | neg | resMap | invLift

private inductive FieldAuxFun2 : Type | add | mul

private inductive FieldAuxRel1 : Type | subPred | valPred

private lemma finite_fieldAuxFun0 : Finite FieldAuxFun0 :=
  Finite.of_injective (fun | .zero => (0 : Fin 2) | .one => 1)
    (fun a b h ↦ by cases a <;> cases b <;> first | rfl | cases h)

private lemma finite_fieldAuxFun1 : Finite FieldAuxFun1 :=
  Finite.of_injective (fun | .neg => (0 : Fin 3) | .resMap => 1 | .invLift => 2)
    (fun a b h ↦ by cases a <;> cases b <;> first | rfl | cases h)

private lemma finite_fieldAuxFun2 : Finite FieldAuxFun2 :=
  Finite.of_injective (fun | .add => (0 : Fin 2) | .mul => 1)
    (fun a b h ↦ by cases a <;> cases b <;> first | rfl | cases h)

private lemma finite_fieldAuxRel1 : Finite FieldAuxRel1 :=
  Finite.of_injective (fun | .subPred => (0 : Fin 2) | .valPred => 1)
    (fun a b h ↦ by cases a <;> cases b <;> first | rfl | cases h)

private def fieldAuxLang : Language.{0, 0} where
  Functions
    | 0 => FieldAuxFun0
    | 1 => FieldAuxFun1
    | 2 => FieldAuxFun2
    | _ => Empty
  Relations
    | 1 => FieldAuxRel1
    | _ => Empty

private lemma card_fieldAuxLang_le_aleph0 : fieldAuxLang.card ≤ Cardinal.aleph0 := by
  have hfn : ∀ n, Cardinal.mk (fieldAuxLang.Functions n) ≤ Cardinal.aleph0 := fun n ↦ by
    rcases n with _ | _ | _ | n
    · exact (@Cardinal.mk_lt_aleph0 FieldAuxFun0 finite_fieldAuxFun0).le
    · exact (@Cardinal.mk_lt_aleph0 FieldAuxFun1 finite_fieldAuxFun1).le
    · exact (@Cardinal.mk_lt_aleph0 FieldAuxFun2 finite_fieldAuxFun2).le
    · exact (Cardinal.mk_lt_aleph0 Empty).le
  have hrel : ∀ n, Cardinal.mk (fieldAuxLang.Relations n) ≤ Cardinal.aleph0 := fun n ↦ by
    rcases n with _ | _ | n
    · exact (Cardinal.mk_lt_aleph0 Empty).le
    · exact (@Cardinal.mk_lt_aleph0 FieldAuxRel1 finite_fieldAuxRel1).le
    · exact (Cardinal.mk_lt_aleph0 Empty).le
  have hf : Cardinal.sum (fun n ↦ Cardinal.mk (fieldAuxLang.Functions n)) ≤ Cardinal.aleph0 :=
    (Cardinal.sum_le_sum _ _ hfn).trans_eq <| by simp [Cardinal.sum_const]
  have hr : Cardinal.sum (fun n ↦ Cardinal.mk (fieldAuxLang.Relations n)) ≤ Cardinal.aleph0 :=
    (Cardinal.sum_le_sum _ _ hrel).trans_eq <| by simp [Cardinal.sum_const]
  rw [Language.card, Language.Symbols, Cardinal.mk_sum, Cardinal.mk_sigma, Cardinal.mk_sigma]
  simp only [Cardinal.lift_id]
  exact (add_le_add hf hr).trans_eq Cardinal.aleph0_add_aleph0

private noncomputable def ringToFieldAuxLHom : Language.ring →ᴸ fieldAuxLang where
  onFunction {n} fn := match n, fn with
    | 0, .zero => .zero
    | 0, .one => .one
    | 1, .neg => .neg
    | 2, .add => .add
    | 2, .mul => .mul
  onRelation := fun _ r ↦ Empty.elim r

private noncomputable def valToFieldAuxLHom : Language.valuedRing →ᴸ fieldAuxLang where
  onFunction {_} fn := match fn with
    | .inl f => ringToFieldAuxLHom.onFunction f
    | .inr f => Empty.elim f
  onRelation {n} := match n with
    | 0 => fun | .inl r => Empty.elim r | .inr r => Empty.elim r
    | 1 => fun | .inl r => Empty.elim r | .inr _ => .valPred
    | _ + 2 => fun | .inl r => Empty.elim r | .inr r => Empty.elim r

@[instance_reducible]
private noncomputable def fieldAuxStructure {M : Type*} [_root_.Field M]
    (E : Subfield M) (A : ValuationSubring E) (f g : M → M) :
    fieldAuxLang.Structure M where
  funMap {n} fn x := match n, fn with
    | 0, .zero => 0
    | 0, .one => 1
    | 1, .neg => -x 0
    | 1, .resMap => f (x 0)
    | 1, .invLift => g (x 0)
    | 2, .add => x 0 + x 1
    | 2, .mul => x 0 * x 1
  RelMap {n} rl x := match n, rl with
    | 1, .subPred => x 0 ∈ E
    | 1, .valPred => ∃ h : x 0 ∈ E, (⟨x 0, h⟩ : E) ∈ A

private noncomputable def relativizeSubPred :
    ∀ {n : ℕ}, Language.valuedRing.BoundedFormula Empty n → fieldAuxLang.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => valToFieldAuxLHom.onTerm t₁ =' valToFieldAuxLHom.onTerm t₂
  | _, .rel r ts =>
      Relations.boundedFormula (valToFieldAuxLHom.onRelation r)
        (fun i ↦ valToFieldAuxLHom.onTerm (ts i))
  | _, .imp φ₁ φ₂ => relativizeSubPred φ₁ ⟹ relativizeSubPred φ₂
  | n, .all φ =>
      ∀' (@Relations.boundedFormula₁ fieldAuxLang _ _ FieldAuxRel1.subPred &(Fin.last n) ⟹
        relativizeSubPred φ)

private lemma realize_term_valToFieldAux {M : Type*} [_root_.Field M]
    (E : Subfield M) (A : ValuationSubring E) (f g : M → M)
    {α : Type*} (t : Language.valuedRing.Term α) (v : α → E) :
    @Term.realize fieldAuxLang M (fieldAuxStructure E A f g) α (fun a ↦ (v a : M))
        (valToFieldAuxLHom.onTerm t) =
      (@Term.realize Language.valuedRing E (valStructure A) α v t : M) := by
  let _ := fieldAuxStructure E A f g
  let _ := valStructure A
  let _ := FirstOrder.Ring.compatibleRingOfRing E
  induction t with
  | var a => rfl
  | func fn ts ih =>
    rcases fn with fn | fn
    · erw [show valToFieldAuxLHom.onTerm (Term.func (Sum.inl fn) ts) =
          Term.func (valToFieldAuxLHom.onFunction (Sum.inl fn))
            (fun i ↦ valToFieldAuxLHom.onTerm (ts i)) from rfl,
        Term.realize_func, Term.realize_func, valStructure_funMap_inl]
      cases fn with
      | zero => rfl
      | one => rfl
      | add =>
        change _ + _ = (((@Structure.funMap _ _ (FirstOrder.Ring.compatibleRingOfRing E).toStructure
          2 FirstOrder.Ring.addFunc _ : E) : M))
        rw [FirstOrder.Ring.CompatibleRing.funMap_add]; simp [ih]
      | mul =>
        change _ * _ = (((@Structure.funMap _ _ (FirstOrder.Ring.compatibleRingOfRing E).toStructure
          2 FirstOrder.Ring.mulFunc _ : E) : M))
        rw [FirstOrder.Ring.CompatibleRing.funMap_mul]; simp [ih]
      | neg =>
        change -_ = (((@Structure.funMap _ _ (FirstOrder.Ring.compatibleRingOfRing E).toStructure
          1 FirstOrder.Ring.negFunc _ : E) : M))
        rw [FirstOrder.Ring.CompatibleRing.funMap_neg]; simp [ih]
    · exact Empty.elim fn

private lemma realize_relativizeSubPred {M : Type*} [_root_.Field M]
    (E : Subfield M) (A : ValuationSubring E) (f g : M → M) :
    ∀ {n : ℕ} (φ : Language.valuedRing.BoundedFormula Empty n) (xs : Fin n → E),
      @BoundedFormula.Realize fieldAuxLang M (fieldAuxStructure E A f g) Empty n
          (relativizeSubPred φ) Empty.elim (fun i ↦ (xs i : M)) ↔
        @BoundedFormula.Realize Language.valuedRing E (valStructure A) Empty n φ Empty.elim xs := by
  let _ := fieldAuxStructure E A f g
  let _ := valStructure A
  intro n φ
  induction φ with
  | falsum => intro _; rfl
  | equal t₁ t₂ =>
    intro xs
    simp only [relativizeSubPred, BoundedFormula.realize_bdEqual]
    have ht₁ := realize_term_valToFieldAux E A f g t₁ (Sum.elim Empty.elim xs)
    have ht₂ := realize_term_valToFieldAux E A f g t₂ (Sum.elim Empty.elim xs)
    have hsum : (Sum.elim (Empty.elim : Empty → M) (fun i ↦ (xs i : M))) =
        (fun a ↦ ((Sum.elim (Empty.elim : Empty → E) xs a : E) : M)) := by
      ext a
      rcases a with a | a
      · exact a.elim
      · rfl
    erw [BoundedFormula.realize_bdEqual]
    rw [hsum, ht₁, ht₂, Subtype.val_inj]
  | @rel n l r ts =>
    intro xs
    rcases r with r | r
    · exact Empty.elim r
    · rcases l with _ | _ | l
      · exact Empty.elim r
      · cases r
        simp only [relativizeSubPred, BoundedFormula.realize_rel]
        have hsum : (Sum.elim (Empty.elim : Empty → M) (fun i ↦ (xs i : M))) =
            (fun a ↦ ((Sum.elim (Empty.elim : Empty → E) xs a : E) : M)) := by
          ext a
          rcases a with a | a
          · exact a.elim
          · rfl
        have ht0 := realize_term_valToFieldAux E A f g (ts 0) (Sum.elim Empty.elim xs)
        have hrel : (valStructure A).RelMap (Sum.inr () : Language.valuedRing.Relations 1)
            (fun i ↦ Term.realize (Sum.elim Empty.elim xs) (ts i)) ↔
            Term.realize (Sum.elim Empty.elim xs) (ts 0) ∈ A :=
          valStructure_relMap_valRel A _
        erw [BoundedFormula.realize_rel, hrel]
        change (∃ h : Term.realize _ (valToFieldAuxLHom.onTerm (ts 0)) ∈ E, ⟨_, h⟩ ∈ A) ↔ _
        simp_rw [hsum, ht0]
        exact ⟨fun ⟨_, ha⟩ ↦ ha,
          fun ha ↦ ⟨(Term.realize (Sum.elim (Empty.elim : Empty → E) xs) (ts 0)).property, ha⟩⟩
      · exact Empty.elim r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp only [relativizeSubPred, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    intro xs
    simp only [relativizeSubPred, BoundedFormula.realize_all, BoundedFormula.realize_imp]
    have hsub : ∀ (y : M),
        (@Relations.boundedFormula₁ fieldAuxLang _ _ FieldAuxRel1.subPred
            &(Fin.last _)).Realize Empty.elim (Fin.snoc (fun i ↦ (xs i : M)) y) ↔ y ∈ E :=
      fun y ↦ by
        dsimp only [Relations.boundedFormula₁]
        erw [BoundedFormula.realize_rel]
        change (Term.realize (Sum.elim Empty.elim (Fin.snoc (fun i ↦ (xs i : M)) y))
            &(Fin.last _) ∈ E) ↔ y ∈ E
        simp
    simp_rw [hsub]
    constructor
    · intro h x
      have hx := h (x : M) x.property
      have hsnoc : (fun i : Fin (_ + 1) ↦ (Fin.snoc (α := fun _ ↦ ↥E) xs x i : M)) =
          Fin.snoc (fun i ↦ (xs i : M)) (x : M) := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      rw [← hsnoc] at hx
      exact (ih (Fin.snoc xs x)).mp hx
    · intro h x hx
      have h' := (ih (Fin.snoc xs ⟨x, hx⟩)).mpr (h ⟨x, hx⟩)
      have hsnoc : (fun i : Fin (_ + 1) ↦ (Fin.snoc (α := fun _ ↦ ↥E) xs ⟨x, hx⟩ i : M)) =
          Fin.snoc (fun i ↦ (xs i : M)) x := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      rwa [hsnoc] at h'

private noncomputable def equivRingEquiv {α : Type*} {β : Type*} [_root_.Field α]
    (e : α ≃ β) :
    let _ : _root_.Field β := e.symm.field
    α ≃+* β :=
  let _ : _root_.Field β := e.symm.field
  { toEquiv := e
    map_mul' := fun x y ↦ by change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp
    map_add' := fun x y ↦ by change e (x + y) = e (e.symm (e x) + e.symm (e y)); simp }

private lemma isExpansionOn_ringToFieldAux {M : Type*} [_root_.Field M]
    (E : Subfield M) (A : ValuationSubring E) (f g : M → M) :
    @LHom.IsExpansionOn Language.ring fieldAuxLang ringToFieldAuxLHom M
      (FirstOrder.Ring.compatibleRingOfRing M).toStructure (fieldAuxStructure E A f g) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing M
  let _ := fieldAuxStructure E A f g
  refine ⟨fun {n} fn x ↦ ?_, fun {n} r _ ↦ Empty.elim r⟩
  cases fn with
  | zero => exact (FirstOrder.Ring.CompatibleRing.funMap_zero Fin.elim0).symm
  | one => exact (FirstOrder.Ring.CompatibleRing.funMap_one Fin.elim0).symm
  | add => rw [FirstOrder.Ring.CompatibleRing.funMap_add]; rfl
  | mul => rw [FirstOrder.Ring.CompatibleRing.funMap_mul]; rfl
  | neg => rw [FirstOrder.Ring.CompatibleRing.funMap_neg]; rfl

private lemma realize_boundedFormula_ringToFieldAux {M : Type*} [_root_.Field M]
    (E : Subfield M) (A : ValuationSubring E) (f g : M → M)
    {n : ℕ} (φ : Language.ring.BoundedFormula Empty n) (xs : Fin n → M) :
    @BoundedFormula.Realize fieldAuxLang M (fieldAuxStructure E A f g) Empty n
        (ringToFieldAuxLHom.onBoundedFormula φ) Empty.elim xs ↔
      @BoundedFormula.Realize Language.ring M
        (FirstOrder.Ring.compatibleRingOfRing M).toStructure Empty n φ Empty.elim xs := by
  let _ := fieldAuxStructure E A f g
  let _ := (FirstOrder.Ring.compatibleRingOfRing M).toStructure
  have _ := isExpansionOn_ringToFieldAux E A f g
  exact LHom.realize_onBoundedFormula ringToFieldAuxLHom φ

private structure DownwardCarrier : Type w where
  val : ULift.{w} ℕ

private lemma valuationSubring_eq_top_of_finite {K : Type*} [_root_.Field K] [Finite K]
    (A : ValuationSubring K) : A = ⊤ := by
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0
  · exact hx0 ▸ A.zero_mem
  · rcases A.mem_or_inv_mem x with hx | hxi
    · exact hx
    · obtain ⟨n, hn, hpow⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (Units.mk0 x hx0))
      have h1 : x * x ^ (n - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hn]; exact congrArg Units.val hpow
      have h2 : (x⁻¹) ^ (n - 1) * x ^ (n - 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
      rw [mul_right_cancel₀ (pow_ne_zero (n - 1) hx0) (h1.trans h2.symm)]
      exact pow_mem hxi (n - 1)

private lemma exists_downward_fieldAux {M : Type u} [_root_.Field M]
    (E : Subfield M) (A : ValuationSubring E) (hA_ne : A ≠ ⊤) (f g : M → M) :
    ∃ (M' : Type w) (_ : _root_.Field M') (E' : Subfield M') (A' : ValuationSubring E')
      (f' g' : M' → M') (emb : M' →+* M),
      Function.Injective emb ∧
      (∀ x : M', x ∈ E' ↔ emb x ∈ E) ∧
      (∀ (x : M') (hx : x ∈ E') (hEx : emb x ∈ E), (⟨x, hx⟩ : E') ∈ A' ↔ (⟨emb x, hEx⟩ : E) ∈ A) ∧
      (∀ x : M', emb (f' x) = f (emb x)) ∧
      (∀ x : M', emb (g' x) = g (emb x)) ∧
      RingElemEquiv M M' ∧ ValElemEquiv A' A ∧ A' ≠ ⊤ := by
  classical
  let _ := fieldAuxStructure E A f g
  have hInfE : Infinite E :=
    not_finite_iff_infinite.mp fun _ ↦ hA_ne (valuationSubring_eq_top_of_finite A)
  have _ : Infinite M := Infinite.of_injective (Subtype.val : E → M) Subtype.val_injective
  obtain ⟨S, -, hScard⟩ := fieldAuxLang.exists_elementarySubstructure_card_eq (∅ : Set M)
    (Cardinal.aleph0.{u}) le_rfl (by simp)
    ((Cardinal.lift_le.{u}.mpr card_fieldAuxLang_le_aleph0).trans_eq (by simp))
    (by simp [Cardinal.aleph0_le_mk])
  have hS_aleph0 : Cardinal.mk S = Cardinal.aleph0.{u} := by simpa using hScard
  have hDown_card : Cardinal.mk DownwardCarrier.{w} = Cardinal.aleph0.{w} := by
    have eD : DownwardCarrier.{w} ≃ ULift.{w} ℕ :=
      ⟨DownwardCarrier.val, DownwardCarrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Cardinal.mk_congr eD, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hS_down : Nonempty (S ≃ DownwardCarrier.{w}) := by
    rw [← Cardinal.lift_mk_eq.{u, w, max u w}, hS_aleph0, hDown_card]; simp [Cardinal.lift_aleph0]
  obtain ⟨eM⟩ := hS_down
  let S₀ : Subfield M :=
    { carrier := (S : Set M)
      zero_mem' := S.toSubstructure.fun_mem (n := 0)
        (FieldAuxFun0.zero : fieldAuxLang.Functions 0) Fin.elim0 fun i ↦ i.elim0
      one_mem' := S.toSubstructure.fun_mem (n := 0)
        (FieldAuxFun0.one : fieldAuxLang.Functions 0) Fin.elim0 fun i ↦ i.elim0
      add_mem' := fun {a b} ha hb ↦
        S.toSubstructure.fun_mem (n := 2) (FieldAuxFun2.add : fieldAuxLang.Functions 2) ![a, b]
          (fun i ↦ by fin_cases i <;> assumption)
      mul_mem' := fun {a b} ha hb ↦
        S.toSubstructure.fun_mem (n := 2) (FieldAuxFun2.mul : fieldAuxLang.Functions 2) ![a, b]
          (fun i ↦ by fin_cases i <;> assumption)
      neg_mem' := fun {a} ha ↦
        S.toSubstructure.fun_mem (n := 1) (FieldAuxFun1.neg : fieldAuxLang.Functions 1) ![a]
          (fun i ↦ by fin_cases i; exact ha)
      inv_mem' := fun {a} ha ↦ by
        by_cases h0 : a = 0
        · subst h0; rw [inv_zero]
          exact S.toSubstructure.fun_mem (n := 0)
            (FieldAuxFun0.zero : fieldAuxLang.Functions 0) Fin.elim0 fun i ↦ i.elim0
        · let φ : fieldAuxLang.Formula Unit :=
            ∃' ((@Term.func fieldAuxLang (Unit ⊕ Fin 1) 2 FieldAuxFun2.mul
                  ![Term.var (Sum.inl ()), &0]) ='
              @Term.func fieldAuxLang (Unit ⊕ Fin 1) 0 FieldAuxFun0.one Fin.elim0)
          have hM : @Formula.Realize fieldAuxLang M (fieldAuxStructure E A f g) Unit φ
              (fun _ ↦ a) := by
            rw [Formula.Realize, BoundedFormula.realize_ex]
            refine ⟨a⁻¹, ?_⟩
            rw [BoundedFormula.realize_bdEqual]
            change a * a⁻¹ = 1
            exact mul_inv_cancel₀ h0
          have hS' := (S.subtype.map_formula φ (fun _ ↦ (⟨a, ha⟩ : S))).mp hM
          rw [Formula.Realize, BoundedFormula.realize_ex] at hS'
          obtain ⟨⟨b, hb⟩, hmul⟩ := hS'
          rw [BoundedFormula.realize_bdEqual] at hmul
          have hmul' : a * b = 1 := congrArg Subtype.val hmul
          rwa [show a⁻¹ = b from inv_eq_of_mul_eq_one_right hmul'] }
  let M' : Type w := DownwardCarrier.{w}
  let eM₀ : S₀ ≃ M' := eM
  let _ : _root_.Field M' := eM₀.symm.field
  let eR : S₀ ≃+* M' := equivRingEquiv eM₀
  let E' : Subfield M' := (E.comap S₀.subtype).comap eR.symm.toRingHom
  let ιE : E' →+* E :=
    { toFun := fun x ↦ ⟨(eR.symm x.val : S₀).val, x.property⟩
      map_one' := Subtype.ext (congrArg (fun z : S₀ ↦ (z : M)) (map_one eR.symm))
      map_mul' := fun x y ↦ Subtype.ext
        (congrArg (fun z : S₀ ↦ (z : M)) (map_mul eR.symm x.val y.val))
      map_zero' := Subtype.ext (congrArg (fun z : S₀ ↦ (z : M)) (map_zero eR.symm))
      map_add' := fun x y ↦ Subtype.ext
        (congrArg (fun z : S₀ ↦ (z : M)) (map_add eR.symm x.val y.val)) }
  let A' : ValuationSubring E' := A.comap ιE
  let f' : M' → M' := fun x ↦ eM ⟨f (eM.symm x).val,
    S.toSubstructure.fun_mem (n := 1) (FieldAuxFun1.resMap : fieldAuxLang.Functions 1)
      ![(eM.symm x).val] (fun i ↦ by fin_cases i; exact (eM.symm x).property)⟩
  let g' : M' → M' := fun x ↦ eM ⟨g (eM.symm x).val,
    S.toSubstructure.fun_mem (n := 1) (FieldAuxFun1.invLift : fieldAuxLang.Functions 1)
      ![(eM.symm x).val] (fun i ↦ by fin_cases i; exact (eM.symm x).property)⟩
  let _ := fieldAuxStructure E' A' f' g'
  let eAux : @Language.Equiv fieldAuxLang M' S
      (fieldAuxStructure E' A' f' g') (inferInstance : fieldAuxLang.Structure S) :=
    { toEquiv := eM.symm
      map_fun' := fun {m} fn xs ↦ by
        rcases m with _ | _ | _ | k
        · cases fn with
          | zero => apply Subtype.ext; exact congrArg Subtype.val (map_zero eR.symm)
          | one => apply Subtype.ext; exact congrArg Subtype.val (map_one eR.symm)
        · cases fn with
          | neg => apply Subtype.ext; exact congrArg Subtype.val (map_neg eR.symm (xs 0))
          | resMap =>
            apply Subtype.ext; exact congrArg (fun z : S ↦ (z : M)) (eM.symm_apply_apply _)
          | invLift =>
            apply Subtype.ext; exact congrArg (fun z : S ↦ (z : M)) (eM.symm_apply_apply _)
        · cases fn with
          | add => apply Subtype.ext; exact congrArg Subtype.val (map_add eR.symm (xs 0) (xs 1))
          | mul => apply Subtype.ext; exact congrArg Subtype.val (map_mul eR.symm (xs 0) (xs 1))
        · exact Empty.elim fn
      map_rel' := fun {m} rl xs ↦ by
        rcases m with _ | _ | k
        · exact Empty.elim rl
        · cases rl with | subPred => rfl | valPred => rfl
        · exact Empty.elim rl }
  let embAux : @Language.ElementaryEmbedding fieldAuxLang M' M
      (fieldAuxStructure E' A' f' g') (fieldAuxStructure E A f g) :=
    S.subtype.comp eAux.toElementaryEmbedding
  let embRing : M' →+* M := S₀.subtype.comp eR.symm.toRingHom
  have hRingEq : RingElemEquiv M M' := by
    rw [ringElemEquiv_iff]
    intro σ
    have h1 := realize_boundedFormula_ringToFieldAux E A f g σ Fin.elim0
    have h2 := realize_boundedFormula_ringToFieldAux E' A' f' g' σ Fin.elim0
    have h3 : (M' ⊨ ringToFieldAuxLHom.onSentence σ) ↔
        (M ⊨ ringToFieldAuxLHom.onSentence σ) :=
      embAux.map_sentence (ringToFieldAuxLHom.onSentence σ)
    dsimp only [Sentence.Realize] at h3 ⊢
    rw [show (default : Empty → M) = Empty.elim from funext fun a ↦ a.elim,
      show (default : Empty → M') = Empty.elim from funext fun a ↦ a.elim] at h3 ⊢
    exact (h1.symm.trans h3.symm).trans h2
  have hValEq : ValElemEquiv A' A := by
    rw [valElemEquiv_iff]
    intro σ
    have h1 := realize_relativizeSubPred E' A' f' g' σ Fin.elim0
    have h2 := realize_relativizeSubPred E A f g σ Fin.elim0
    have h3 : (M' ⊨ relativizeSubPred σ) ↔ (M ⊨ relativizeSubPred σ) :=
      embAux.map_sentence (relativizeSubPred σ)
    dsimp only [Sentence.Realize, Formula.Realize] at h3 ⊢
    rw [show (default : Empty → E') = Empty.elim from funext fun a ↦ a.elim,
      show (default : Empty → E) = Empty.elim from funext fun a ↦ a.elim]
    rw [show (default : Empty → M') = Empty.elim from funext fun a ↦ a.elim,
      show (default : Empty → M) = Empty.elim from funext fun a ↦ a.elim] at h3
    rw [show (default : Fin 0 → E') = Fin.elim0 from funext fun i ↦ i.elim0,
      show (default : Fin 0 → E) = Fin.elim0 from funext fun i ↦ i.elim0]
    rw [show (default : Fin 0 → M') = Fin.elim0 from funext fun i ↦ i.elim0,
      show (default : Fin 0 → M) = Fin.elim0 from funext fun i ↦ i.elim0] at h3
    have h1' : @BoundedFormula.Realize fieldAuxLang M' (fieldAuxStructure E' A' f' g') Empty 0
        (relativizeSubPred σ) Empty.elim Fin.elim0 ↔
        @BoundedFormula.Realize Language.valuedRing E' (valStructure A') Empty 0
          σ Empty.elim Fin.elim0 := by convert h1
    have h2' : @BoundedFormula.Realize fieldAuxLang M (fieldAuxStructure E A f g) Empty 0
        (relativizeSubPred σ) Empty.elim Fin.elim0 ↔
        @BoundedFormula.Realize Language.valuedRing E (valStructure A) Empty 0
          σ Empty.elim Fin.elim0 := by convert h2
    exact (h1'.symm.trans h3).trans h2'
  have hA'_ne : A' ≠ ⊤ := hValEq.ne_top_iff.mpr hA_ne
  refine ⟨M', inferInstance, E', A', f', g', embRing, embRing.injective,
    fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl,
    fun x ↦ congrArg (fun z : S ↦ (z : M)) (eM.symm_apply_apply _),
    fun x ↦ congrArg (fun z : S ↦ (z : M)) (eM.symm_apply_apply _),
    hRingEq, hValEq, hA'_ne⟩

private lemma henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  refine ⟨fun f hmon a₀ hfev hderiv ↦ ?_⟩
  let fR : R[X] := f.map e.symm.toRingHom
  have hmonR : fR.Monic := hmon.map e.symm.toRingHom
  have hfevR : fR.eval (e.symm.toRingHom a₀) ∈ IsLocalRing.maximalIdeal R := by
    dsimp only [fR]; rw [Polynomial.eval_map_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huS : IsUnit (f.eval a₀) := by have := hu.map e.toRingHom; simpa using this
    exact (IsLocalRing.mem_maximalIdeal _).mp hfev huS
  have hderivR : IsUnit (fR.derivative.eval (e.symm.toRingHom a₀)) := by
    dsimp only [fR]; rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact hderiv.map e.symm.toRingHom
  obtain ⟨a, ha_root, ha_diff⟩ :=
    HenselianLocalRing.is_henselian fR hmonR (e.symm.toRingHom a₀) hfevR hderivR
  refine ⟨e a, ?_, ?_⟩
  · change f.eval (e a) = 0
    have h1 : e (fR.eval a) = f.eval (e a) := by
      dsimp only [fR]; rw [Polynomial.eval_map]
      simpa using (Polynomial.hom_eval₂ f e.symm.toRingHom e.toRingHom a)
    rw [← h1, ha_root, map_zero]
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huR : IsUnit (a - e.symm.toRingHom a₀) := by
      have := hu.map e.symm.toRingHom; simpa using this
    exact (IsLocalRing.mem_maximalIdeal _).mp ha_diff huR

private lemma exists_downward_singleField {M : Type u} [_root_.Field M]
    (A : ValuationSubring M) (hA : A ≠ ⊤) (f : M → M) :
    ∃ (M' : Type w) (_ : _root_.Field M') (A'' : ValuationSubring M') (f' : M' → M')
      (emb : M' →+* M), Function.Injective emb ∧ (∀ x : M', x ∈ A'' ↔ emb x ∈ A) ∧
      (∀ x : M', emb (f' x) = f (emb x)) ∧ RingElemEquiv M M' ∧
      (HenselianLocalRing A → HenselianLocalRing A'') ∧ A'' ≠ ⊤ := by
  let eTop : M ≃+* (⊤ : Subfield M) :=
    { toFun := fun x ↦ ⟨x, Subfield.mem_top x⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let A_top : ValuationSubring (⊤ : Subfield M) := A.comap eTop.symm.toRingHom
  have hTopEquiv : A ≃+* A_top :=
    { toFun := fun x ↦ ⟨eTop x.val, by simp [A_top]⟩, invFun :=
        fun y ↦ ⟨eTop.symm y.val, y.property⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hA_top_ne : A_top ≠ ⊤ := fun htop ↦ hA <| by
    ext x; simp only [ValuationSubring.mem_top, iff_true]
    have hmem : eTop x ∈ A_top := by rw [htop]; exact ValuationSubring.mem_top _
    exact hmem
  obtain ⟨M', _, E', A', f', _, emb, hemb_inj, hE', hA', hf', _, hRingEq, hValEq, hA'_ne⟩ :=
    exists_downward_fieldAux.{_, w} (⊤ : Subfield M) A_top hA_top_ne f id
  let eE' : M' ≃+* E' :=
    { toFun := fun x ↦ ⟨x, (hE' x).mpr (Subfield.mem_top _)⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let A'' : ValuationSubring M' := A'.comap eE'.toRingHom
  have hA''Equiv : A' ≃+* A'' :=
    { toFun := fun x ↦ ⟨eE'.symm x.val, by simp [A'', eE']⟩, invFun :=
        fun y ↦ ⟨eE' y.val, y.property⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hA''_ne : A'' ≠ ⊤ := fun htop ↦ hA'_ne <| by
    ext x; simp only [ValuationSubring.mem_top, iff_true]
    have hmem : eE'.symm x ∈ A'' := by rw [htop]; exact ValuationSubring.mem_top _
    exact hmem
  refine ⟨M', inferInstance, A'', f', emb, hemb_inj,
    fun x ↦ hA' x ((hE' x).mpr (Subfield.mem_top _)) (Subfield.mem_top _), hf', hRingEq,
    fun _ ↦ ?_, hA''_ne⟩
  have _ : HenselianLocalRing A' :=
    henselianLocalRing_of_valElemEquiv hValEq.symm (henselianLocalRing_of_ringEquiv hTopEquiv)
  exact henselianLocalRing_of_ringEquiv hA''Equiv

/-- $t$-henselianity is preserved under $\mathcal{L}_{\mathrm{ring}}$-elementary equivalence. -/
theorem IsTHenselian.of_ringElemEquiv {K : Type u} {L : Type w} [_root_.Field K] [_root_.Field L]
    (hK : IsTHenselian K) (hKL : RingElemEquiv K L) : IsTHenselian L := by
  obtain ⟨M, _, A, hKM, hne, hHens⟩ := hK
  obtain ⟨M', _, A'', _, _, _, _, _, hRingEq, hHens', hA''_ne⟩ :=
    exists_downward_singleField.{_, w} A hne id
  exact ⟨M', inferInstance, A'', hKL.symm.trans (hKM.trans hRingEq), hA''_ne, hHens' hHens⟩

/-- Equivalence of $t$-henselianity under $\mathcal{L}_{\mathrm{ring}}$-elementary equivalence. -/
theorem isTHenselian_iff_of_ringElemEquiv {K : Type u} {L : Type w}
    [_root_.Field K] [_root_.Field L]
    (hKL : RingElemEquiv K L) : IsTHenselian K ↔ IsTHenselian L :=
  ⟨fun h ↦ h.of_ringElemEquiv hKL, fun h ↦ h.of_ringElemEquiv hKL.symm⟩

/-- `HasEmbeddedResidue` is preserved under $\mathcal{L}_{\mathrm{ring}}$-elementary equivalence. -/
theorem HasEmbeddedResidue.of_ringElemEquiv {K : Type u} {L : Type w}
    [_root_.Field K] [_root_.Field L]
    (hK : HasEmbeddedResidue K) (hKL : RingElemEquiv K L) : HasEmbeddedResidue L := by
  classical
  obtain ⟨M, _, A, hKM, hne, ⟨ι⟩⟩ := hK
  let f : M → M := fun x ↦ if hx : x ∈ A then ι (IsLocalRing.residue A ⟨x, hx⟩) else 0
  obtain ⟨M', _, A'', f', emb, hemb_inj, hmem_A, hf', hRingEq, _, hA''_ne⟩ :=
    exists_downward_singleField.{_, w} A hne f
  let toA : A'' →+* A :=
    { toFun := fun a ↦ ⟨emb a.val, (hmem_A a.val).mp a.property⟩
      map_one' := Subtype.ext (map_one emb)
      map_zero' := Subtype.ext (map_zero emb)
      map_add' := fun a b ↦ Subtype.ext (map_add emb a.val b.val)
      map_mul' := fun a b ↦ Subtype.ext (map_mul emb a.val b.val) }
  have hf_val : ∀ a : A'', emb (f' a.val) = ι (IsLocalRing.residue A (toA a)) := fun a ↦ by
    rw [hf' a.val]; dsimp only [f]; rw [dite_eq_left ((hmem_A a.val).mp a.property)]; rfl
  let φ : A'' →+* M' :=
    { toFun := fun a ↦ f' a.val
      map_one' := hemb_inj <| by rw [hf_val 1, map_one, map_one, map_one, map_one]
      map_zero' := hemb_inj <| by rw [hf_val 0, map_zero, map_zero, map_zero, map_zero]
      map_add' := fun a b ↦ hemb_inj <| by
        rw [hf_val (a + b), map_add emb, hf_val a, hf_val b, map_add, map_add, map_add]
      map_mul' := fun a b ↦ hemb_inj <| by
        rw [hf_val (a * b), map_mul emb, hf_val a, hf_val b, map_mul, map_mul, map_mul] }
  have hker : ∀ a ∈ IsLocalRing.maximalIdeal A'', φ a = 0 := by
    intro a ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    apply hemb_inj
    rw [map_zero]; change emb (f' a.val) = 0; rw [hf_val a]
    have ha_nonunit : ¬ IsUnit (toA a) := by
      rintro ⟨u, h⟩
      apply ha
      have ha0 : a.val ≠ 0 := fun h0 ↦ u.ne_zero <| Subtype.ext <| by
        rw [congrArg Subtype.val h]; change emb a.val = 0; rw [h0, map_zero]
      have hinv_mem : a.val⁻¹ ∈ A'' := by
        refine (hmem_A a.val⁻¹).mpr ?_
        rw [map_inv₀]
        have h1 : emb a.val * ((u⁻¹ : Aˣ) : M) = 1 := by
          have hmul : ((u : A) : M) * ((u⁻¹ : Aˣ) : M) = 1 :=
            congrArg (fun z : A ↦ (z : M)) u.val_inv
          rwa [congrArg (fun z : A ↦ (z : M)) h] at hmul
        rw [← eq_inv_of_mul_eq_one_right h1]; exact (u⁻¹ : Aˣ).val.property
      exact isUnit_iff_exists_inv.mpr ⟨⟨a.val⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr ha_nonunit),
      map_zero]
  exact ⟨M', inferInstance, A'', hKL.symm.trans (hKM.trans hRingEq), hA''_ne,
    ⟨Ideal.Quotient.lift (IsLocalRing.maximalIdeal A'') φ hker⟩⟩

/-- Equivalence of `HasEmbeddedResidue` under $\mathcal{L}_{\mathrm{ring}}$-elementary
equivalence. -/
theorem hasEmbeddedResidue_iff_of_ringElemEquiv {K : Type u} {L : Type w}
    [_root_.Field K] [_root_.Field L]
    (hKL : RingElemEquiv K L) : HasEmbeddedResidue K ↔ HasEmbeddedResidue L :=
  ⟨fun h ↦ h.of_ringElemEquiv hKL, fun h ↦ h.of_ringElemEquiv hKL.symm⟩

/-- `IsZLarge` is preserved under $\mathcal{L}_{\mathrm{ring}}$-elementary equivalence. -/
theorem IsZLarge.of_ringElemEquiv {K : Type u} {L : Type w} [_root_.Field K] [_root_.Field L]
    (hK : IsZLarge K) (hKL : RingElemEquiv K L) : IsZLarge L := by
  classical
  obtain ⟨M, _, E, A, hKM, hne, hHens, ⟨eRes⟩⟩ := hK
  let f : M → M := fun x ↦
    if hx : x ∈ E then
      if ha : (⟨x, hx⟩ : E) ∈ A then eRes (IsLocalRing.residue A ⟨⟨x, hx⟩, ha⟩) else 0
    else 0
  let g : M → M := fun y ↦
    ((Classical.choose (IsLocalRing.residue_surjective (eRes.symm y)) : A) : E).val
  obtain ⟨M', _, E', A', f', g', emb, hemb_inj, hE', hA', hf', hg', hRingEq, hValEq, hA'_ne⟩ :=
    exists_downward_fieldAux.{_, w} E A hne f g
  have _ : HenselianLocalRing A' := henselianLocalRing_of_valElemEquiv hValEq.symm hHens
  let toA : A' →+* A :=
    { toFun := fun a ↦
        ⟨⟨emb a.val.val, (hE' _).mp a.val.property⟩, (hA' _ a.val.property _).mp a.property⟩
      map_one' := Subtype.ext (Subtype.ext (map_one emb))
      map_zero' := Subtype.ext (Subtype.ext (map_zero emb))
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add emb a.val.val b.val.val))
      map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul emb a.val.val b.val.val)) }
  have hf_val : ∀ a : A', emb (f' a.val.val) = eRes (IsLocalRing.residue A (toA a)) := by
    intro a
    rw [hf' a.val.val]; dsimp only [f]
    rw [dite_eq_left ((hE' _).mp a.val.property),
      dite_eq_left ((hA' _ a.val.property _).mp a.property)]
    rfl
  let φ : A' →+* M' :=
    { toFun := fun a ↦ f' a.val.val
      map_one' := hemb_inj <| by rw [hf_val 1, map_one, map_one, map_one, map_one]
      map_zero' := hemb_inj <| by rw [hf_val 0, map_zero, map_zero, map_zero, map_zero]
      map_add' := fun a b ↦ hemb_inj <| by
        rw [hf_val (a + b), map_add emb, hf_val a, hf_val b, map_add, map_add, map_add]
      map_mul' := fun a b ↦ hemb_inj <| by
        rw [hf_val (a * b), map_mul emb, hf_val a, hf_val b, map_mul, map_mul, map_mul] }
  have hker : ∀ a ∈ IsLocalRing.maximalIdeal A', φ a = 0 := by
    intro a ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    apply hemb_inj
    rw [map_zero]; change emb (f' a.val.val) = 0; rw [hf_val a]
    have ha_nonunit : ¬ IsUnit (toA a) := by
      rintro ⟨u, h⟩
      apply ha
      have haE0 : a.val ≠ 0 := fun h0 ↦ u.ne_zero <| Subtype.ext <| Subtype.ext <| by
        rw [congrArg (fun z : A ↦ z.val.val) h]
        change emb a.val.val = 0; rw [congrArg Subtype.val h0]; exact map_zero emb
      have hinv_mem : a.val⁻¹ ∈ A' := by
        have h1 : (toA a).val * (u⁻¹ : Aˣ).val.val = 1 := by
          have hmul : (u : A).val * (u⁻¹ : Aˣ).val.val = 1 := congrArg Subtype.val u.val_inv
          rwa [congrArg Subtype.val h] at hmul
        have hmem_inv : (toA a).val⁻¹ ∈ A := by
          rw [← eq_inv_of_mul_eq_one_right h1]; exact (u⁻¹ : Aˣ).val.property
        refine (hA' a.val⁻¹.val a.val⁻¹.property ((hE' a.val⁻¹.val).mp a.val⁻¹.property)).mpr ?_
        convert hmem_inv using 1; ext; exact map_inv₀ emb a.val.val
      exact isUnit_iff_exists_inv.mpr ⟨⟨a.val⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ haE0)⟩
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr ha_nonunit),
      map_zero]
  let ψ : IsLocalRing.ResidueField A' →+* M' :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal A') φ hker
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    have hg_prop : ∀ z : M, g z ∈ E ∧ (∃ h : g z ∈ E, (⟨g z, h⟩ : E) ∈ A) ∧ f (g z) = z :=
      fun z ↦ by
        let a₀ := Classical.choose (IsLocalRing.residue_surjective (eRes.symm z))
        have ha₀ : IsLocalRing.residue A a₀ = eRes.symm z :=
          Classical.choose_spec (IsLocalRing.residue_surjective (eRes.symm z))
        refine ⟨a₀.val.property, ⟨a₀.val.property, a₀.property⟩, ?_⟩
        dsimp only [f]; rw [dite_eq_left a₀.val.property, dite_eq_left a₀.property]
        change eRes (IsLocalRing.residue A a₀) = z; rw [ha₀, eRes.apply_symm_apply]
    have hy_prop := hg_prop (emb y)
    have hg_E : g' y ∈ E' := (hE' (g' y)).mpr (by rw [hg' y]; exact hy_prop.1)
    have hg_A : (⟨g' y, hg_E⟩ : E') ∈ A' := by
      refine (hA' (g' y) hg_E ((hE' (g' y)).mp hg_E)).mpr ?_
      obtain ⟨hE, hA⟩ := hy_prop.2.1; convert hA using 1; ext; exact hg' y
    refine ⟨IsLocalRing.residue A' ⟨⟨g' y, hg_E⟩, hg_A⟩, hemb_inj ?_⟩
    have hψ : ψ (IsLocalRing.residue A' ⟨⟨g' y, hg_E⟩, hg_A⟩) = f' (g' y) :=
      Ideal.Quotient.lift_mk (IsLocalRing.maximalIdeal A') φ hker
    rw [hψ, hf' (g' y), hg' y]; exact hy_prop.2.2
  exact ⟨M', inferInstance, E', A', hKL.symm.trans (hKM.trans hRingEq), hA'_ne,
    inferInstance, ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, hψ_surj⟩⟩⟩

/-- Equivalence of `IsZLarge` under $\mathcal{L}_{\mathrm{ring}}$-elementary equivalence. -/
theorem isZLarge_iff_of_ringElemEquiv {K : Type u} {L : Type w}
    [_root_.Field K] [_root_.Field L]
    (hKL : RingElemEquiv K L) : IsZLarge K ↔ IsZLarge L :=
  ⟨fun h ↦ h.of_ringElemEquiv hKL, fun h ↦ h.of_ringElemEquiv hKL.symm⟩

/-- No finite field is $t$-henselian, since every valuation subring of a finite field is trivial. -/
theorem not_isTHenselian_of_finite {K : Type u} [_root_.Field K] [Finite K] :
    ¬ IsTHenselian K := by
  rintro ⟨L, _, A, hKL, hne, _⟩
  have _ : Finite L := hKL.finite_iff.mp ‹Finite K›
  exact hne (valuationSubring_eq_top_of_finite A)

/-- Every algebraically closed field is $\mathbb{Z}$-large. -/
theorem isZLarge_of_isAlgClosed {K : Type u} [_root_.Field K] [IsAlgClosed K] :
    IsZLarge K := by
  let p := ringChar K
  have hcharK : CharP K p := ringChar.charP K
  have hp : p.Prime ∨ p = 0 := CharP.char_is_prime_or_zero K p
  have hbase : ∃ (F₀ : Type u) (_ : _root_.Field F₀) (_ : CharP F₀ p),
      Cardinal.mk F₀ ≤ Cardinal.aleph0.{u} := by
    rcases hp with hprime | hp0
    · have : Fact p.Prime := ⟨hprime⟩
      refine ⟨ULift.{u} (ZMod p), inferInstance, inferInstance, ?_⟩
      rw [Cardinal.mk_uLift]
      exact (Cardinal.lift_le.{u}.mpr (Cardinal.mk_lt_aleph0 (ZMod p)).le).trans_eq
        Cardinal.lift_aleph0
    · have hchar0 : CharP ℚ p := hp0 ▸ inferInstance
      refine ⟨ULift.{u} ℚ, inferInstance, inferInstance, ?_⟩
      rw [Cardinal.mk_uLift]
      exact (Cardinal.lift_le.{u}.mpr (Cardinal.mk_le_aleph0 (α := ℚ))).trans_eq
        Cardinal.lift_aleph0
  obtain ⟨F₀, _, _, hF₀_card⟩ := hbase
  let k : Type u := AlgebraicClosure (HahnSeries ℤ F₀)
  let L₁ : Type u := HahnSeries ℤ k
  let K' : Type u := AlgebraicClosure L₁
  have hZ_card : Cardinal.mk (ULift.{u} ℤ) = Cardinal.aleph0.{u} := by
    rw [Cardinal.mk_uLift, Cardinal.mk_int, Cardinal.lift_aleph0]
  have hN_card : Cardinal.mk (ULift.{u} ℕ) = Cardinal.aleph0.{u} := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hcard_hahn : ∀ (F : Type u) [_root_.Field F],
      Cardinal.mk F ≤ Cardinal.lift.{u} Cardinal.continuum →
      Cardinal.mk (HahnSeries ℤ F) = Cardinal.lift.{u} Cardinal.continuum := by
    intro F _ hF
    refine le_antisymm ?_ ?_
    · have hinj : Function.Injective
          (fun (x : HahnSeries ℤ F) (z : ULift.{u} ℤ) ↦ x.coeff z.down) :=
        fun x y h ↦ by ext z; exact congrFun h (ULift.up z)
      calc
        Cardinal.mk (HahnSeries ℤ F) ≤ Cardinal.mk (ULift.{u} ℤ → F) :=
          Cardinal.mk_le_of_injective hinj
        _ = (Cardinal.mk F) ^ Cardinal.mk (ULift.{u} ℤ) := by simp
        _ = (Cardinal.mk F) ^ Cardinal.aleph0.{u} := by rw [hZ_card]
        _ ≤ (Cardinal.lift.{u} Cardinal.continuum) ^ Cardinal.aleph0.{u} :=
          Cardinal.power_le_power_right hF
        _ = Cardinal.lift.{u} (Cardinal.continuum ^ Cardinal.aleph0) := by
          rw [Cardinal.lift_power, Cardinal.lift_aleph0]
        _ = Cardinal.lift.{u} Cardinal.continuum := by rw [Cardinal.continuum_power_aleph0]
    · have hinj : Function.Injective
          (fun f : ULift.{u} ℕ → ULift.{u} Bool ↦
            HahnSeries.ofSuppBddBelow
              (fun z : ℤ ↦
                if 0 ≤ z then (if (f (ULift.up z.toNat)).down then (1 : F) else 0) else 0)
              ⟨0, fun z hz ↦ by
                by_contra hlt
                exact hz (by simp [not_le.mpr (lt_of_not_ge hlt)])⟩) := by
        intro f g hfg; ext ⟨n⟩
        have hc := congrArg (fun s : HahnSeries ℤ F ↦ s.coeff (n : ℤ)) hfg
        change (if 0 ≤ (n : ℤ) then
            (if (f (ULift.up (n : ℤ).toNat)).down then (1 : F) else 0) else 0) =
          (if 0 ≤ (n : ℤ) then
            (if (g (ULift.up (n : ℤ).toNat)).down then (1 : F) else 0) else 0) at hc
        simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hc
        cases hb₁ : (f (ULift.up n)).down <;> cases hb₂ : (g (ULift.up n)).down <;> simp_all
      have hB_card : Cardinal.mk (ULift.{u} Bool) = 2 := by
        rw [Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_two]
      calc
        Cardinal.lift.{u} Cardinal.continuum = (2 : Cardinal.{u}) ^ Cardinal.aleph0.{u} := by
          rw [Cardinal.continuum, Cardinal.lift_power, Cardinal.lift_two, Cardinal.lift_aleph0]
        _ = Cardinal.mk (ULift.{u} ℕ → ULift.{u} Bool) := by
          have harr : Cardinal.mk (ULift.{u} ℕ → ULift.{u} Bool) =
              Cardinal.mk (ULift.{u} Bool) ^ Cardinal.mk (ULift.{u} ℕ) := by simp
          rw [harr, hB_card, hN_card]
        _ ≤ Cardinal.mk (HahnSeries ℤ F) := Cardinal.mk_le_of_injective hinj
  have hcard_algClos : ∀ (F : Type u) [_root_.Field F],
      Cardinal.mk F = Cardinal.lift.{u} Cardinal.continuum →
      Cardinal.mk (AlgebraicClosure F) = Cardinal.lift.{u} Cardinal.continuum := by
    intro F _ hF
    refine le_antisymm ?_ ?_
    · calc
        Cardinal.mk (AlgebraicClosure F) ≤ max (Cardinal.mk F) Cardinal.aleph0.{u} :=
          Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)
        _ = Cardinal.lift.{u} Cardinal.continuum := by
          rw [hF, max_eq_left]
          simpa using Cardinal.lift_le.{u}.mpr Cardinal.aleph0_le_continuum
    · rw [← hF]
      exact Cardinal.mk_le_of_injective (algebraMap F (AlgebraicClosure F)).injective
  have hF₀_le : Cardinal.mk F₀ ≤ Cardinal.lift.{u} Cardinal.continuum :=
    hF₀_card.trans (by simpa using Cardinal.lift_le.{u}.mpr Cardinal.aleph0_le_continuum)
  have hk_card : Cardinal.mk k = Cardinal.lift.{u} Cardinal.continuum :=
    hcard_algClos (HahnSeries ℤ F₀) (hcard_hahn F₀ hF₀_le)
  have hK'_card : Cardinal.mk K' = Cardinal.lift.{u} Cardinal.continuum :=
    hcard_algClos L₁ (hcard_hahn k hk_card.le)
  have _ : CharP (HahnSeries ℤ F₀) p :=
    (RingHom.charP_iff_charP (HahnSeries.C : F₀ →+* HahnSeries ℤ F₀) p).mp inferInstance
  have _ : CharP k p :=
    (RingHom.charP_iff_charP (algebraMap (HahnSeries ℤ F₀) k) p).mp inferInstance
  have _ : CharP L₁ p :=
    (RingHom.charP_iff_charP (HahnSeries.C : k →+* L₁) p).mp inferInstance
  have _ : CharP K' p :=
    (RingHom.charP_iff_charP (algebraMap L₁ K') p).mp inferInstance
  have hk_gt : Cardinal.aleph0.{u} < Cardinal.mk k := by
    rw [hk_card]
    simpa using Cardinal.lift_lt.{u}.mpr Cardinal.aleph0_lt_continuum
  have hkeq : Nonempty (k ≃+* K') :=
    IsAlgClosed.ringEquiv_of_equiv_of_char_eq p hk_gt
      (Cardinal.eq.mp (hk_card.trans hK'_card.symm))
  obtain ⟨ek⟩ := hkeq
  let E : Subfield K' := (algebraMap L₁ K').fieldRange
  let eE : L₁ ≃+* E :=
    RingEquiv.ofBijective ((algebraMap L₁ K').rangeRestrictField)
      ⟨fun x y h ↦ (algebraMap L₁ K').injective (congrArg Subtype.val h),
        fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let O : ValuationSubring L₁ := (HahnSeries.valuation ℤ k).valuationSubring
  let A : ValuationSubring E := O.comap eE.symm.toRingHom
  have hOA_equiv : O ≃+* A :=
    { toFun := fun x ↦ ⟨eE x.val, by simp [A]⟩
      invFun := fun y ↦ ⟨eE.symm y.val, y.property⟩
      left_inv := fun x ↦ Subtype.ext (eE.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eE.apply_symm_apply y.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eE x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add eE x.val y.val) }
  have hA_ne : A ≠ ⊤ := by
    intro htop
    have hX : HahnSeries.single (-1 : ℤ) (1 : k) ∈ O := by
      have : eE (HahnSeries.single (-1 : ℤ) (1 : k)) ∈ A := htop ▸ ValuationSubring.mem_top _
      have hmem : eE.symm (eE (HahnSeries.single (-1 : ℤ) (1 : k))) ∈ O := this
      rwa [eE.symm_apply_apply] at hmem
    have hnonneg : HahnSeries.single (-1 : ℤ) (1 : k) ∈ HahnSeries.nonnegSubring ℤ k :=
      ((HahnSeries.nonnegSubringRingEquivValuationSubring ℤ k).symm
        ⟨HahnSeries.single (-1 : ℤ) (1 : k), hX⟩).property
    have hge : (0 : ℤ) ≤ -1 :=
      (HahnSeries.single_mem_nonnegSubring_iff (one_ne_zero : (1 : k) ≠ 0)).mp hnonneg
    omega
  have hHensA : HenselianLocalRing A :=
    henselianLocalRing_of_ringEquiv hOA_equiv
  have hresO : IsLocalRing.ResidueField O ≃+* k :=
    (IsLocalRing.ResidueField.mapEquiv
      (HahnSeries.nonnegSubringRingEquivValuationSubring ℤ k).symm).trans
      (HahnSeries.residueFieldNonnegSubringEquivField ℤ k)
  have hresA : IsLocalRing.ResidueField A ≃+* K' :=
    (IsLocalRing.ResidueField.mapEquiv hOA_equiv.symm).trans (hresO.trans ek)
  exact ⟨K', inferInstance, E, A,
    RingElemEquiv.of_isAlgClosed_same_char p, hA_ne, hHensA, ⟨hresA⟩⟩

end PaperLib.Field

end
