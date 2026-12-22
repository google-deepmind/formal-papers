/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.DerivedMorita.TwistedTotalization
public import PaperLib.CategoryTheory.DG.PretriangulatedInvariance
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic

import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Triangulated Totalization of Twisted Complexes into Bounded Homotopy Categories

This module equips `TauCeti.totHomotopyFunctor` with its `ℤ`-shift compatibility (`CommShift ℤ`)
and proves that it is a triangulated functor (`IsTriangulated`), by constructing:

1. the canonical shift isomorphism `totShiftIso : totObj (P⟦n⟧) ≅ (totObj P)⟦n⟧`, compatible with
   the DG shift comparisons `fromShift`, `toShift`, and `shiftAddHom`;
2. the canonical cone isomorphism `totConeIso : totObj (cone u) ≅ mappingCone (totMap u)` via
   Mathlib's universal mapping cone morphisms `mappingCone.lift` and `mappingCone.desc`, yielding
   the triangle isomorphism `totConeTriangleIso`;
3. the bounded totalization functor `totBoundedFunctor` sending `H⁰(pretr(C))` into `Kᵇ(V)` for
   any DG functor `F : C ⟶ Ch(V)` landing in bounded cochain complexes, preserving `R`-linear,
   `CommShift ℤ`, triangulated, and (when `F` is quasi-fully faithful) fully faithful structure.

## Main declarations

* `TauCeti.totShiftIso`: canonical degreewise shift isomorphism `totObj (P⟦n⟧) ≅ (totObj P)⟦n⟧`.
* `TauCeti.instCommShiftTotHomotopyFunctor`: `ℤ`-shift compatibility of `totHomotopyFunctor`.
* `TauCeti.totConeIso` and `TauCeti.totConeTriangleIso`: canonical cone and distinguished triangle
  isomorphisms identifying totalized DG cones with mapping cones in `K(V)`.
* `TauCeti.instIsTriangulatedTotHomotopyFunctor`: triangulated functor structure on
  `totHomotopyFunctor`.
* `TauCeti.totBoundedFunctor`: bounded `R`-linear triangulated totalization functor
  `H⁰(pretr(C)) ⥤ Kᵇ(V)` together with its full-faithfulness criteria for quasi-fully faithful DG
  functors.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex.HomComplex

namespace TauCeti

universe v u u₁

/-! ### 1. Shift Compatibility of Totalization -/

section ShiftCompatibility

variable (R : Type v) [CommRing R]
variable (V : Type u) [Category.{v} V] [Preadditive V] [Linear R V] [HasFiniteBiproducts V]

omit [HasFiniteBiproducts V] in
private theorem xIsoOfEq_hom_d {K : CochainComplex V ℤ} {a a' b b' : ℤ}
    (ha : a = a') (hb : b = b') :
    (K.XIsoOfEq ha).hom ≫ K.d a' b' = K.d a b ≫ (K.XIsoOfEq hb).hom := by
  subst ha
  subst hb
  simp

omit [HasFiniteBiproducts V] in
private theorem xIsoOfEq_hom_cochain_v {K L : CochainComplex V ℤ} {n : ℤ} (c : Cochain K L n)
    {a a' b b' : ℤ} (ha : a = a') (hb : b = b') (h : a + n = b) :
    (K.XIsoOfEq ha).hom ≫ c.v a' b' (by omega) = c.v a b h ≫ (L.XIsoOfEq hb).hom := by
  subst ha
  subst hb
  simp

omit [HasFiniteBiproducts V] in
private theorem units_smul_cochain_v {K L : CochainComplex V ℤ} {n : ℤ}
    (u : ℤˣ) (z : DGHom R n K L) (p q : ℤ) (hpq : p + n = q) :
    ((u • z : DGHom R n K L) : Cochain K L n).v p q hpq =
      u • ((z : Cochain K L n).v p q hpq) :=
  rfl

omit [HasFiniteBiproducts V] in
private theorem ofHom_id_v {K : CochainComplex V ℤ} {a b : ℤ} (h : a + 0 = b) :
    (Cochain.ofHom (𝟙 K)).v a b h = (K.XIsoOfEq (by omega)).hom := by
  have hab : a = b := by omega
  subst hab
  simp

/-- Canonical degreewise isomorphism `totObj (P⟦n⟧) ≅ (totObj P)⟦n⟧` reindexing each summand
along `(p + (rᵢ + n)) = ((p + n) + rᵢ)`. -/
noncomputable def totShiftIso
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) (n : ℤ) :
    totObj R V ((DGTwistedObject.shiftFunctor R n).obj P) ≅ (totObj R V P)⟦n⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      { hom := totDesc R V ((DGTwistedObject.shiftFunctor R n).obj P) p fun i ↦
          ((P.obj.X i).obj.XIsoOfEq (show p + ((P.obj.X i).shift + n) =
            (p + n) + (P.obj.X i).shift by omega)).hom ≫ totι R V P (p + n) i
        inv := totDesc R V P (p + n) fun i ↦
          ((P.obj.X i).obj.XIsoOfEq (show p + ((P.obj.X i).shift + n) =
            (p + n) + (P.obj.X i).shift by omega)).inv ≫
            totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i
        hom_inv_id := by
          apply tot_hom_ext'
          intro i
          simp [Category.assoc]
        inv_hom_id := by
          apply tot_hom_ext'
          intro i
          simp [Category.assoc] })
    (fun p q hpq ↦ by
      have hpq' : p + 1 = q := hpq
      apply tot_hom_ext'
      intro i₀
      apply tot_hom_ext
      intro j₀
      have hL :
          totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i₀ ≫
            (totObj R V ((DGTwistedObject.shiftFunctor R n).obj P)).d p q ≫
              (totDesc R V ((DGTwistedObject.shiftFunctor R n).obj P) q fun i ↦
                ((P.obj.X i).obj.XIsoOfEq (show q + ((P.obj.X i).shift + n) =
                  (q + n) + (P.obj.X i).shift by omega)).hom ≫ totι R V P (q + n) i) ≫
                totπ R V P (q + n) j₀ =
            (totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i₀ ≫
              (totObj R V ((DGTwistedObject.shiftFunctor R n).obj P)).d p q ≫
              totπ R V ((DGTwistedObject.shiftFunctor R n).obj P) q j₀) ≫
              ((P.obj.X j₀).obj.XIsoOfEq (show q + ((P.obj.X j₀).shift + n) =
                (q + n) + (P.obj.X j₀).shift by omega)).hom := by
        have hπ :
            (totDesc R V ((DGTwistedObject.shiftFunctor R n).obj P) q fun i ↦
                ((P.obj.X i).obj.XIsoOfEq (show q + ((P.obj.X i).shift + n) =
                  (q + n) + (P.obj.X i).shift by omega)).hom ≫ totι R V P (q + n) i) ≫
              totπ R V P (q + n) j₀ =
              totπ R V ((DGTwistedObject.shiftFunctor R n).obj P) q j₀ ≫
                ((P.obj.X j₀).obj.XIsoOfEq (show q + ((P.obj.X j₀).shift + n) =
                  (q + n) + (P.obj.X j₀).shift by omega)).hom := by
          apply tot_hom_ext'
          intro k
          rcases eq_or_ne k j₀ with rfl | hne
          · simp
          · rw [totι_totDesc_assoc, Category.assoc, totι_totπ_ne R V P (q + n) hne, comp_zero,
              totι_totπ_ne_assoc R V ((DGTwistedObject.shiftFunctor R n).obj P) q hne, zero_comp]
        rw [hπ, Category.assoc, Category.assoc]
      have hR :
          totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i₀ ≫
            (totDesc R V ((DGTwistedObject.shiftFunctor R n).obj P) p fun i ↦
              ((P.obj.X i).obj.XIsoOfEq (show p + ((P.obj.X i).shift + n) =
                (p + n) + (P.obj.X i).shift by omega)).hom ≫ totι R V P (p + n) i) ≫
              ((totObj R V P)⟦n⟧).d p q ≫ totπ R V P (q + n) j₀ =
            ((P.obj.X i₀).obj.XIsoOfEq (show p + ((P.obj.X i₀).shift + n) =
              (p + n) + (P.obj.X i₀).shift by omega)).hom ≫
              (n.negOnePow • (totι R V P (p + n) i₀ ≫ (totObj R V P).d (p + n) (q + n) ≫
                totπ R V P (q + n) j₀)) := by
        rw [totι_totDesc_assoc, CochainComplex.shiftFunctor_obj_d', Linear.units_smul_comp,
          Category.assoc, Linear.comp_units_smul (totι R V P (p + n) i₀)]
      change (totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i₀ ≫
          (totDesc R V ((DGTwistedObject.shiftFunctor R n).obj P) p fun i ↦
            ((P.obj.X i).obj.XIsoOfEq (show p + ((P.obj.X i).shift + n) =
              (p + n) + (P.obj.X i).shift by omega)).hom ≫ totι R V P (p + n) i) ≫
            ((totObj R V P)⟦n⟧).d p q) ≫ totπ R V P (q + n) j₀ =
        (totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i₀ ≫
          (totObj R V ((DGTwistedObject.shiftFunctor R n).obj P)).d p q ≫
            (totDesc R V ((DGTwistedObject.shiftFunctor R n).obj P) q fun i ↦
              ((P.obj.X i).obj.XIsoOfEq (show q + ((P.obj.X i).shift + n) =
                (q + n) + (P.obj.X i).shift by omega)).hom ≫ totι R V P (q + n) i)) ≫
            totπ R V P (q + n) j₀
      simp only [Category.assoc]
      rw [hR, hL]
      have htw :
          (DGShiftClosure.dgHomEquiv R (((DGTwistedObject.shiftFunctor R n).obj P).obj.X i₀)
              (((DGTwistedObject.shiftFunctor R n).obj P).obj.X j₀) 1
            (DGAdditiveClosure.dgHomEquiv R _ _ 1
              ((DGTwistedObject.shiftFunctor R n).obj P).twist i₀ j₀) :
            Cochain (P.obj.X i₀).obj (P.obj.X j₀).obj
              (1 + (((P.obj.X j₀).shift + n) - ((P.obj.X i₀).shift + n)))).v
            (p + ((P.obj.X i₀).shift + n)) (q + ((P.obj.X j₀).shift + n))
              (by
                change (p + ((P.obj.X i₀).shift + n)) +
                  (1 + (((P.obj.X j₀).shift + n) - ((P.obj.X i₀).shift + n))) =
                  q + ((P.obj.X j₀).shift + n)
                omega) ≫
          ((P.obj.X j₀).obj.XIsoOfEq (show q + ((P.obj.X j₀).shift + n) =
            (q + n) + (P.obj.X j₀).shift by omega)).hom =
          ((P.obj.X i₀).obj.XIsoOfEq (show p + ((P.obj.X i₀).shift + n) =
            (p + n) + (P.obj.X i₀).shift by omega)).hom ≫
          (DGShiftClosure.dgHomEquiv R (P.obj.X i₀) (P.obj.X j₀) 1
            (DGAdditiveClosure.dgHomEquiv R P.obj P.obj 1 P.twist i₀ j₀) :
            Cochain (P.obj.X i₀).obj (P.obj.X j₀).obj
              (1 + ((P.obj.X j₀).shift - (P.obj.X i₀).shift))).v
            ((p + n) + (P.obj.X i₀).shift) ((q + n) + (P.obj.X j₀).shift) (by omega) := by
        have h1 :
            DGShiftClosure.dgHomEquiv R (((DGTwistedObject.shiftFunctor R n).obj P).obj.X i₀)
                (((DGTwistedObject.shiftFunctor R n).obj P).obj.X j₀) 1
              (DGAdditiveClosure.dgHomEquiv R _ _ 1
                ((DGTwistedObject.shiftFunctor R n).obj P).twist i₀ j₀) =
            ((dgHomComplex R (P.obj.X i₀).obj (P.obj.X j₀).obj).XIsoOfEq
              (show 1 + ((P.obj.X j₀).shift - (P.obj.X i₀).shift) =
                1 + (((P.obj.X j₀).shift + n) - ((P.obj.X i₀).shift + n)) by omega)).hom
              (DGShiftClosure.dgHomEquiv R (P.obj.X i₀) (P.obj.X j₀) 1
                (DGAdditiveClosure.dgHomEquiv R P.obj P.obj 1 P.twist i₀ j₀)) := by
          rw [DGTwistedObject.dgHomEquiv_twist_shiftFunctor_obj,
            DGShiftClosure.dgHomEquiv_shiftHomEquiv, castDeg_def]
        rw [h1, xIsoOfEq_hom_v]
        exact (xIsoOfEq_hom_cochain_v V _ _ _ (by omega)).symm
      rcases eq_or_ne i₀ j₀ with rfl | hne
      · rw [ι_totObj_d_π_self R V ((DGTwistedObject.shiftFunctor R n).obj P) p q hpq' i₀,
          ι_totObj_d_π_self R V P (p + n) (q + n) (by omega) i₀]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp,
          Linear.comp_units_smul, smul_add, smul_smul]
        congr 1
        · have hsign : ((P.obj.X i₀).shift + n).negOnePow =
              n.negOnePow * (P.obj.X i₀).shift.negOnePow := by
            rw [Int.negOnePow_add, mul_comm]
          rw [← xIsoOfEq_hom_d V (show p + ((P.obj.X i₀).shift + n) =
              (p + n) + (P.obj.X i₀).shift by omega)
              (show q + ((P.obj.X i₀).shift + n) = (q + n) + (P.obj.X i₀).shift by omega)]
          exact congrArg (· • _) hsign.symm
        · have hsign : (((P.obj.X i₀).shift + n) * 1).negOnePow =
              n.negOnePow * ((P.obj.X i₀).shift * 1).negOnePow := by
            rw [mul_one, mul_one, Int.negOnePow_add, mul_comm]
          rw [htw]
          exact congrArg (· • _) hsign.symm
      · rw [ι_totObj_d_π_ne R V ((DGTwistedObject.shiftFunctor R n).obj P) p q hpq' hne,
          ι_totObj_d_π_ne R V P (p + n) (q + n) (by omega) hne]
        simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
        have hsign : (((P.obj.X i₀).shift + n) * 1).negOnePow =
            n.negOnePow * ((P.obj.X i₀).shift * 1).negOnePow := by
          rw [mul_one, mul_one, Int.negOnePow_add, mul_comm]
        rw [htw]
        exact congrArg (· • _) hsign.symm)

@[reassoc (attr := simp)]
theorem totι_totShiftIso_hom_f
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (n p : ℤ) (i : P.obj.ι) :
    totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i ≫ (totShiftIso R V P n).hom.f p =
      ((P.obj.X i).obj.XIsoOfEq (show p + ((P.obj.X i).shift + n) =
        (p + n) + (P.obj.X i).shift by omega)).hom ≫ totι R V P (p + n) i := by
  dsimp only [totShiftIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  exact totι_totDesc R V ((DGTwistedObject.shiftFunctor R n).obj P) p _ i

@[reassoc (attr := simp)]
theorem totShiftIso_hom_f_totπ
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (n p : ℤ) (j : P.obj.ι) :
    (totShiftIso R V P n).hom.f p ≫ totπ R V P (p + n) j =
      totπ R V ((DGTwistedObject.shiftFunctor R n).obj P) p j ≫
        ((P.obj.X j).obj.XIsoOfEq (show p + ((P.obj.X j).shift + n) =
          (p + n) + (P.obj.X j).shift by omega)).hom := by
  apply tot_hom_ext'
  intro i
  rw [totι_totShiftIso_hom_f_assoc]
  rcases eq_or_ne i j with rfl | hne
  · simp
  · rw [totι_totπ_ne R V P (p + n) hne, comp_zero,
      totι_totπ_ne_assoc R V ((DGTwistedObject.shiftFunctor R n).obj P) p hne, zero_comp]

@[reassoc (attr := simp)]
theorem totι_totShiftIso_inv_f
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (n p : ℤ) (i : P.obj.ι) :
    totι R V P (p + n) i ≫ (totShiftIso R V P n).inv.f p =
      ((P.obj.X i).obj.XIsoOfEq (show p + ((P.obj.X i).shift + n) =
        (p + n) + (P.obj.X i).shift by omega)).inv ≫
        totι R V ((DGTwistedObject.shiftFunctor R n).obj P) p i := by
  dsimp only [totShiftIso, HomologicalComplex.Hom.isoOfComponents_inv_f]
  exact totι_totDesc R V P (p + n) _ i

@[reassoc (attr := simp)]
theorem totShiftIso_inv_f_totπ
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (n p : ℤ) (j : P.obj.ι) :
    (totShiftIso R V P n).inv.f p ≫ totπ R V ((DGTwistedObject.shiftFunctor R n).obj P) p j =
      totπ R V P (p + n) j ≫
        ((P.obj.X j).obj.XIsoOfEq (show p + ((P.obj.X j).shift + n) =
          (p + n) + (P.obj.X j).shift by omega)).inv := by
  apply tot_hom_ext'
  intro i
  rw [totι_totShiftIso_inv_f_assoc]
  rcases eq_or_ne i j with rfl | hne
  · simp
  · rw [totι_totπ_ne R V ((DGTwistedObject.shiftFunctor R n).obj P) p hne, comp_zero,
      totι_totπ_ne_assoc R V P (p + n) hne, zero_comp]

/-- Naturality of `totShiftIso` with respect to closed degree-zero morphisms. -/
theorem totShiftIso_naturality
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (n : ℤ) (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    totMap R V ((DGTwistedObject.shiftFunctor R n).dgMap 0 u)
        ((mem_dgCycles R).mp ((DGTwistedObject.shiftFunctor R n).dgMap_mem_dgCycles
          ((mem_dgCycles R).mpr hu))) ≫
      (totShiftIso R V Q n).hom =
      (totShiftIso R V P n).hom ≫ (totMap R V u hu)⟦n⟧' := by
  ext p
  apply tot_hom_ext'
  intro i₀
  apply tot_hom_ext
  intro j₀
  have hL := ι_totMap_f_π R V ((DGTwistedObject.shiftFunctor R n).dgMap 0 u)
    ((mem_dgCycles R).mp ((DGTwistedObject.shiftFunctor R n).dgMap_mem_dgCycles
      ((mem_dgCycles R).mpr hu))) p i₀ j₀
  have hR := ι_totMap_f_π R V u hu (p + n) i₀ j₀
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
    Category.assoc, Category.assoc, totShiftIso_hom_f_totπ, totι_totShiftIso_hom_f_assoc,
    Category.assoc, Category.assoc, reassoc_of% hL]
  change _ = _ ≫ totι R V P (p + n) i₀ ≫ (totMap R V u hu).f (p + n) ≫ totπ R V Q (p + n) j₀
  rw [hR]
  have h1 :
      DGShiftClosure.dgHomEquiv R (((DGTwistedObject.shiftFunctor R n).obj P).obj.X i₀)
          (((DGTwistedObject.shiftFunctor R n).obj Q).obj.X j₀) 0
        (DGAdditiveClosure.dgHomEquiv R _ _ 0
          (DGTwistedObject.dgHomEquiv R _ _ 0 ((DGTwistedObject.shiftFunctor R n).dgMap 0 u))
          i₀ j₀) =
      ((dgHomComplex R (P.obj.X i₀).obj (Q.obj.X j₀).obj).XIsoOfEq
        (show 0 + ((Q.obj.X j₀).shift - (P.obj.X i₀).shift) =
          0 + (((Q.obj.X j₀).shift + n) - ((P.obj.X i₀).shift + n)) by omega)).hom
        (DGShiftClosure.dgHomEquiv R (P.obj.X i₀) (Q.obj.X j₀) 0
          (DGAdditiveClosure.dgHomEquiv R P.obj Q.obj 0
            (DGTwistedObject.dgHomEquiv R P Q 0 u) i₀ j₀)) := by
    rw [DGTwistedObject.dgHomEquiv_dgMap_shiftFunctor, DGShiftClosure.dgHomEquiv_shiftHomEquiv,
      castDeg_def]
  rw [h1, xIsoOfEq_hom_v]
  exact (xIsoOfEq_hom_cochain_v V _ _ _ (by omega)).symm

/-- Explicit evaluation of `fromShift P n` under totalization: it agrees with `totShiftIso P n`
up to the sign `(-1)^n`. -/
theorem dgMap_tot_fromShift_v
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (n p q : ℤ) (hpq : p + n = q) :
    ((dgTwistedComplexToCochainComplex R V).dgMap n (DGTwistedObject.fromShift P n) :
      Cochain (totObj R V ((DGTwistedObject.shiftFunctor R n).obj P)) (totObj R V P) n).v
        p q hpq =
      n.negOnePow • ((totShiftIso R V P n).hom.f p ≫ ((totObj R V P).XIsoOfEq hpq).hom) := by
  apply tot_hom_ext'
  intro i₀
  apply tot_hom_ext
  intro j₀
  rw [Category.assoc, ι_dgMap_tot_v_π, DGTwistedObject.dgHomEquiv_fromShift]
  rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc, Category.assoc,
    totObj_XIsoOfEq_hom_totπ, totShiftIso_hom_f_totπ_assoc]
  rcases eq_or_ne i₀ j₀ with rfl | hne
  · rw [DGAdditiveClosure.dgHomEquiv_fromShift_self, DGShiftClosure.dgHomEquiv_fromShift,
      units_smul_cochain_v R V, smul_smul, castDeg_def, xIsoOfEq_hom_v, dgId_linearHomComplex,
      ofHom_id_v V, totι_totπ_self_assoc]
    have hsign : (((P.obj.X i₀).shift + n) * n).negOnePow * (n * (P.obj.X i₀).shift).negOnePow =
        n.negOnePow := by
      rw [← Int.negOnePow_add]
      have hpar : ((P.obj.X i₀).shift + n) * n + n * (P.obj.X i₀).shift =
          n + 2 * (n * (P.obj.X i₀).shift) + (n * n - n) := by ring
      have heven : Even (n * n - n) := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨2 * k * k - k, by ring⟩
        · exact ⟨2 * k * k + k, by ring⟩
      rw [hpar, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul _),
        Int.negOnePow_even _ heven, mul_one, mul_one]
    rw [hsign]
    congr 1
    subst hpq
    simp
  · rw [DGAdditiveClosure.dgHomEquiv_fromShift_of_ne (R := R) P.obj n hne, map_zero, Cochain.zero_v,
      smul_zero, totι_totπ_ne_assoc R V ((DGTwistedObject.shiftFunctor R n).obj P) p hne,
      zero_comp, smul_zero]

/-- Explicit evaluation of `toShift P n` under totalization: it agrees with `(totShiftIso P n).inv`
with sign `+1`. -/
theorem dgMap_tot_toShift_v
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (n p q : ℤ) (hpq : p + (-n) = q) :
    ((dgTwistedComplexToCochainComplex R V).dgMap (-n) (DGTwistedObject.toShift P n) :
      Cochain (totObj R V P) (totObj R V ((DGTwistedObject.shiftFunctor R n).obj P)) (-n)).v
        p q hpq =
      ((totObj R V P).XIsoOfEq (show p = q + n by omega)).hom ≫
        (totShiftIso R V P n).inv.f q := by
  apply tot_hom_ext'
  intro i₀
  apply tot_hom_ext
  intro j₀
  rw [Category.assoc, ι_dgMap_tot_v_π, DGTwistedObject.dgHomEquiv_toShift]
  rw [Category.assoc, Category.assoc, totShiftIso_inv_f_totπ,
    ← Category.assoc ((totObj R V P).XIsoOfEq _).hom, totObj_XIsoOfEq_hom_totπ, Category.assoc]
  rcases eq_or_ne i₀ j₀ with rfl | hne
  · rw [DGAdditiveClosure.dgHomEquiv_toShift_self, DGShiftClosure.dgHomEquiv_toShift,
      units_smul_cochain_v R V, smul_smul, castDeg_def, xIsoOfEq_hom_v, dgId_linearHomComplex,
      ofHom_id_v V, totι_totπ_self_assoc]
    have hsign : ((P.obj.X i₀).shift * -n).negOnePow * (n * (P.obj.X i₀).shift).negOnePow = 1 := by
      rw [← Int.negOnePow_add]
      have hzero : (P.obj.X i₀).shift * -n + n * (P.obj.X i₀).shift = 0 := by ring
      rw [hzero, Int.negOnePow_zero]
    rw [hsign, one_smul]
    have hq : p = q + n := by omega
    subst hq
    simp [HomologicalComplex.XIsoOfEq]
  · rw [DGAdditiveClosure.dgHomEquiv_toShift_of_ne (R := R) P.obj n hne, map_zero, Cochain.zero_v,
      smul_zero, totι_totπ_ne_assoc R V P p hne, zero_comp]

/-- `totMap (fromShift P 0)` agrees with `totShiftIso P 0` followed by `shiftFunctorZero`. -/
theorem totMap_fromShift_zero
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) :
    totMap R V (DGTwistedObject.fromShift P 0) (DGTwistedObject.dgDifferential_fromShift P 0) =
      (totShiftIso R V P 0).hom ≫
        (shiftFunctorZero (CochainComplex V ℤ) ℤ).hom.app (totObj R V P) := by
  ext p
  rw [totMap_f, dgMap_tot_fromShift_v R V P 0 p p (add_zero p), Int.negOnePow_zero, one_smul,
    HomologicalComplex.comp_f, CochainComplex.shiftFunctorZero_hom_app_f]

/-- `totMap (shiftAddHom P a b)` agrees with the shift associator on `totObj P`. -/
theorem totMap_shiftAddHom
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (a b : ℤ) :
    totMap R V (DGTwistedObject.shiftAddHom P a b)
        (DGTwistedObject.dgDifferential_shiftAddHom P a b) ≫
      (totShiftIso R V ((DGTwistedObject.shiftFunctor R a).obj P) b).hom ≫
      (totShiftIso R V P a).hom⟦b⟧' =
      (totShiftIso R V P (a + b)).hom ≫
        (shiftFunctorAdd (CochainComplex V ℤ) a b).hom.app (totObj R V P) := by
  ext p
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorAdd_hom_app_f, totMap_f]
  have hsh :
      (dgTwistedComplexToCochainComplex R V).dgMap 0 (DGTwistedObject.shiftAddHom P a b) =
        (a * b).negOnePow •
          dgComp R
            ((dgTwistedComplexToCochainComplex R V).dgMap (a + b)
              (DGTwistedObject.fromShift P (a + b)))
            (dgComp R
              ((dgTwistedComplexToCochainComplex R V).dgMap (-a)
                (DGTwistedObject.toShift P a))
              ((dgTwistedComplexToCochainComplex R V).dgMap (-b)
                (DGTwistedObject.toShift ((DGTwistedObject.shiftFunctor R a).obj P) b))
              (rfl : (-a) + (-b) = -a + -b))
            (show (a + b) + (-a + -b) = 0 by omega) := by
    rw [DGTwistedObject.shiftAddHom_eq_negOnePow_smul_dgComp, map_zsmul_unit,
      EnrichedFunctor.dgMap_dgComp _ _ _ (show (a + b) + (-a + -b) = 0 by omega),
      EnrichedFunctor.dgMap_dgComp _ _ _ (rfl : (-a) + (-b) = -a + -b)]
  rw [hsh, units_smul_cochain_v R V,
    dgComp_v R _ _ (show (a + b) + (-a + -b) = 0 by omega) p (p + (a + b)) p rfl (by omega),
    dgComp_v R _ _ (rfl : (-a) + (-b) = -a + -b) (p + (a + b)) (p + b) p (by omega) (by omega),
    dgMap_tot_fromShift_v R V P (a + b) p (p + (a + b)) rfl,
    dgMap_tot_toShift_v R V P a (p + (a + b)) (p + b) (by omega),
    dgMap_tot_toShift_v R V ((DGTwistedObject.shiftFunctor R a).obj P) b (p + b) p (by omega)]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Category.assoc]
  have hsign :
      (a * b).negOnePow * (((a + b) * (-a + -b)).negOnePow *
        ((-a * -b).negOnePow * (a + b).negOnePow)) = 1 := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
    have hmul : a * b + ((a + b) * (-a + -b) + (-a * -b + (a + b))) =
        2 * (a * b) - ((a + b) * (a + b) - (a + b)) := by ring
    have heven : Even ((a + b) * (a + b) - (a + b)) := by
      rcases Int.even_or_odd (a + b) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨2 * k * k - k, by rw [hk]; ring⟩
      · exact ⟨2 * k * k + k, by rw [hk]; ring⟩
    rw [hmul, sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul _),
      Int.negOnePow_neg, Int.negOnePow_even _ heven, mul_one]
  rw [hsign, one_smul]
  have h1 :
      ((totObj R V ((DGTwistedObject.shiftFunctor R a).obj P)).XIsoOfEq
          (show p + b = p + b by rfl)).hom = 𝟙 _ := by
    simp
  have h2 :
      (totShiftIso R V ((DGTwistedObject.shiftFunctor R a).obj P) b).inv.f p ≫
        (totShiftIso R V ((DGTwistedObject.shiftFunctor R a).obj P) b).hom.f p = 𝟙 _ :=
    congrArg (fun φ ↦ φ.f p)
      (totShiftIso R V ((DGTwistedObject.shiftFunctor R a).obj P) b).inv_hom_id
  have h3 :
      (totShiftIso R V P a).inv.f (p + b) ≫ (totShiftIso R V P a).hom.f (p + b) =
        𝟙 ((totObj R V P).X (p + b + a)) :=
    congrArg (fun φ ↦ φ.f (p + b)) (totShiftIso R V P a).inv_hom_id
  rw [h1, Category.id_comp, reassoc_of% h2, h3, Category.comp_id]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  exact congrArg ((totShiftIso R V P (a + b)).hom.f p ≫ ·) (Category.id_comp _)

/-- Component shift isomorphism
`(totHomotopyFunctor R V).obj (X⟦n⟧) ≅ ((totHomotopyFunctor R V).obj X)⟦n⟧`. -/
@[expose] noncomputable def totHomotopyShiftIso (n : ℤ)
    (X : DGHomotopyCategory R
      (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))) :
    (totHomotopyFunctor R V).obj (X⟦n⟧) ≅ ((totHomotopyFunctor R V).obj X)⟦n⟧ :=
  (HomotopyCategory.quotient V (.up ℤ)).mapIso
      (totShiftIso R V (DGHomotopyCategory.underlying R X) n) ≪≫
    ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso n).app
      (totObj R V (DGHomotopyCategory.underlying R X))

@[simp]
theorem totHomotopyShiftIso_of (n : ℤ)
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) :
    totHomotopyShiftIso R V n (DGHomotopyCategory.of R P) =
      (HomotopyCategory.quotient V (.up ℤ)).mapIso (totShiftIso R V P n) ≪≫
        ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso n).app (totObj R V P) :=
  rfl

/-- Natural shift isomorphism
`shiftFunctor n ⋙ totHomotopyFunctor ≅ totHomotopyFunctor ⋙ shiftFunctor n`. -/
@[expose] noncomputable def totHomotopyShiftNatIso (n : ℤ) :
    shiftFunctor (DGHomotopyCategory R
      (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))) n ⋙
      totHomotopyFunctor R V ≅
    totHomotopyFunctor R V ⋙ shiftFunctor (HomotopyCategory V (.up ℤ)) n :=
  NatIso.ofComponents (totHomotopyShiftIso R V n) fun {X Y} f ↦ by
    obtain ⟨P, rfl⟩ := DGHomotopyCategory.of_surjective R X
    obtain ⟨Q, rfl⟩ := DGHomotopyCategory.of_surjective R Y
    obtain ⟨u, hu, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R f
    have hu' : dgDifferential R 0 u = 0 := (mem_dgCycles R).mp hu
    have hsu : dgDifferential R 0 ((DGTwistedObject.shiftFunctor R n).dgMap 0 u) = 0 :=
      (mem_dgCycles R).mp ((DGTwistedObject.shiftFunctor R n).dgMap_mem_dgCycles hu)
    have h1 :
        (totHomotopyFunctor R V).map ((DGHomotopyCategory.homOf R u hu)⟦n⟧') =
          (HomotopyCategory.quotient V (.up ℤ)).map
            (totMap R V ((DGTwistedObject.shiftFunctor R n).dgMap 0 u) hsu) := by
      rw [DGTwistedObject.shiftFunctor_map_homOf]
      exact totHomotopyFunctor_map_homOf R V _ hsu
    have h2 :
        (totHomotopyFunctor R V).map (DGHomotopyCategory.homOf R u hu) =
          (HomotopyCategory.quotient V (.up ℤ)).map (totMap R V u hu') :=
      totHomotopyFunctor_map_homOf R V u hu'
    have hmain :
        (HomotopyCategory.quotient V (.up ℤ)).map
            (totMap R V ((DGTwistedObject.shiftFunctor R n).dgMap 0 u) hsu) ≫
          ((HomotopyCategory.quotient V (.up ℤ)).map (totShiftIso R V Q n).hom ≫
            ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso n).hom.app (totObj R V Q)) =
          ((HomotopyCategory.quotient V (.up ℤ)).map (totShiftIso R V P n).hom ≫
            ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso n).hom.app (totObj R V P)) ≫
            ((HomotopyCategory.quotient V (.up ℤ)).map (totMap R V u hu'))⟦n⟧' := by
      rw [← Category.assoc, ← Functor.map_comp, totShiftIso_naturality R V n u hu',
        Functor.map_comp, Category.assoc, Category.assoc]
      have hnat := ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso n).hom.naturality
        (totMap R V u hu')
      dsimp only [Functor.comp_map] at hnat
      rw [hnat]
    exact (congrArg (· ≫ _) h1).trans
      (hmain.trans (congrArg (_ ≫ ·) (congrArg (shiftFunctor _ n).map h2.symm)))

/-- `totHomotopyShiftNatIso` agrees with `Functor.CommShift.isoZero` at degree `0`. -/
theorem totHomotopyShiftNatIso_zero :
    totHomotopyShiftNatIso R V 0 = Functor.CommShift.isoZero (totHomotopyFunctor R V) ℤ := by
  ext X
  obtain ⟨P, rfl⟩ := DGHomotopyCategory.of_surjective R X
  have h1 :
      (totHomotopyFunctor R V).map
          ((shiftFunctorZero _ ℤ).hom.app (DGHomotopyCategory.of R P)) =
        (HomotopyCategory.quotient V (.up ℤ)).map
          (totMap R V (DGTwistedObject.fromShift P 0)
            (DGTwistedObject.dgDifferential_fromShift P 0)) := by
    rw [DGTwistedObject.shiftFunctorZero_hom_app_of]
    exact totHomotopyFunctor_map_homOf R V _ _
  have hmain :
      (HomotopyCategory.quotient V (.up ℤ)).map (totShiftIso R V P 0).hom ≫
        ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso 0).hom.app (totObj R V P) =
      (HomotopyCategory.quotient V (.up ℤ)).map
          (totMap R V (DGTwistedObject.fromShift P 0)
            (DGTwistedObject.dgDifferential_fromShift P 0)) ≫
        (shiftFunctorZero (HomotopyCategory V (.up ℤ)) ℤ).inv.app
          ((HomotopyCategory.quotient V (.up ℤ)).obj (totObj R V P)) := by
    have h0 := congrArg (fun τ ↦ τ.hom.app (totObj R V P))
      (Functor.CommShift.commShiftIso_zero (HomotopyCategory.quotient V (.up ℤ)) ℤ)
    simp only [Functor.CommShift.isoZero_hom_app] at h0
    rw [totMap_fromShift_zero R V P, Functor.map_comp, Category.assoc, h0]
  rw [Functor.CommShift.isoZero_hom_app]
  exact hmain.trans (congrArg (· ≫ _) h1.symm)

private theorem totHomotopyShiftNatIso_add_main
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (a b : ℤ) :
    (HomotopyCategory.quotient V (.up ℤ)).map (totShiftIso R V P (a + b)).hom ≫
      ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso (a + b)).hom.app (totObj R V P) =
    (HomotopyCategory.quotient V (.up ℤ)).map
        (totMap R V (DGTwistedObject.shiftAddHom P a b)
          (DGTwistedObject.dgDifferential_shiftAddHom P a b)) ≫
      ((HomotopyCategory.quotient V (.up ℤ)).map
          (totShiftIso R V ((DGTwistedObject.shiftFunctor R a).obj P) b).hom ≫
        ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso b).hom.app
          (totObj R V ((DGTwistedObject.shiftFunctor R a).obj P))) ≫
      (((HomotopyCategory.quotient V (.up ℤ)).map (totShiftIso R V P a).hom ≫
        ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso a).hom.app
          (totObj R V P))⟦b⟧') ≫
      (shiftFunctorAdd (HomotopyCategory V (.up ℤ)) a b).inv.app
        ((HomotopyCategory.quotient V (.up ℤ)).obj (totObj R V P)) := by
  have hnat := ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso b).hom.naturality
    (totShiftIso R V P a).hom
  dsimp only [Functor.comp_map] at hnat
  have hadd := congrArg (fun τ ↦ τ.hom.app (totObj R V P))
    (Functor.CommShift.commShiftIso_add (HomotopyCategory.quotient V (.up ℤ)) a b)
  simp only [Functor.CommShift.isoAdd_hom_app] at hadd
  have hmap := congrArg (HomotopyCategory.quotient V (.up ℤ)).map (totMap_shiftAddHom R V P a b)
  simp only [Functor.map_comp] at hmap
  rw [hadd, Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% hnat,
    reassoc_of% hmap]

/-- `totHomotopyShiftNatIso` agrees with `Functor.CommShift.isoAdd` on sums `a + b`. -/
theorem totHomotopyShiftNatIso_add (a b : ℤ) :
    totHomotopyShiftNatIso R V (a + b) =
      Functor.CommShift.isoAdd (totHomotopyShiftNatIso R V a) (totHomotopyShiftNatIso R V b) := by
  ext X
  obtain ⟨P, rfl⟩ := DGHomotopyCategory.of_surjective R X
  rw [Functor.CommShift.isoAdd_hom_app, DGTwistedObject.shiftFunctorAdd_hom_app_of]
  dsimp only [totHomotopyShiftNatIso, NatIso.ofComponents_hom_app, totHomotopyShiftIso,
    Iso.trans_hom, Functor.mapIso_hom, DGTwistedObject.shiftFunctor_obj_of,
    DGHomotopyCategory.underlying_of, totHomotopyFunctor_obj_of]
  refine (totHomotopyShiftNatIso_add_main R V P a b).trans ?_
  exact congrArg (· ≫ _) (totHomotopyFunctor_map_homOf R V _ _).symm

/-- `totHomotopyFunctor R V` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftTotHomotopyFunctor :
    (totHomotopyFunctor R V).CommShift ℤ where
  commShiftIso := totHomotopyShiftNatIso R V
  commShiftIso_zero := totHomotopyShiftNatIso_zero R V
  commShiftIso_add := totHomotopyShiftNatIso_add R V

@[simp]
theorem totHomotopyFunctor_commShiftIso_of (n : ℤ)
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))) :
    ((totHomotopyFunctor R V).commShiftIso n).app (DGHomotopyCategory.of R P) =
      (HomotopyCategory.quotient V (.up ℤ)).mapIso (totShiftIso R V P n) ≪≫
        ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso n).app (totObj R V P) :=
  Iso.ext rfl

end ShiftCompatibility

/-! ### 2. Cone Isomorphism and Triangulated Structure of Totalization -/

section ConeCompatibility

variable (R : Type v) [CommRing R]
variable (V : Type u) [Category.{v} V] [Preadditive V] [Linear R V] [HasFiniteBiproducts V]
  [HasBinaryBiproducts V]

omit [HasBinaryBiproducts V] in
private theorem ofHom_totMap
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    Cochain.ofHom (totMap R V u hu) =
      ((dgTwistedComplexToCochainComplex R V).dgMap 0 u :
        Cochain (totObj R V P) (totObj R V Q) 0) := by
  ext p
  rw [Cochain.ofHom_v, totMap_f]

/-- Canonical isomorphism `totObj (cone u) ≅ mappingCone (totMap u)` constructed algebraically
from Mathlib's `mappingCone.lift` and `mappingCone.desc`. -/
noncomputable def totConeIso
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    totObj R V (DGTwistedObject.cone u hu) ≅ CochainComplex.mappingCone (totMap R V u hu) :=
  let hcm := DGTwistedObject.dgDifferential_coneMorphism hu
  let inlC := DGTwistedObject.extensionInl R hcm
  let inrC := DGTwistedObject.extensionInr R hcm
  let fstC := DGTwistedObject.extensionFst R hcm
  let sndC := DGTwistedObject.extensionSnd R hcm
  let αLift_dg : DGHom R 1 (DGTwistedObject.cone u hu) P :=
    dgComp R sndC (DGTwistedObject.fromShift P 1) (zero_add 1)
  have hαLift_dg : dgDifferential R 1 αLift_dg = 0 := by
    dsimp only [αLift_dg]
    rw [dgDifferential_dgComp, DGTwistedObject.dgDifferential_extensionSnd,
      DGTwistedObject.dgDifferential_fromShift, zero_dgComp, dgComp_zero, smul_zero, add_zero]
  let αLift : Cocycle (totObj R V (DGTwistedObject.cone u hu)) (totObj R V P) 1 :=
    Cocycle.mk ((dgTwistedComplexToCochainComplex R V).dgMap 1 αLift_dg) 2 rfl (by
      have h1 := dgDifferential_linearHomComplex R 1
        ((dgTwistedComplexToCochainComplex R V).dgMap 1 αLift_dg)
      dsimp only [Int.reduceAdd] at h1
      rw [← h1, ← EnrichedFunctor.dgMap_dgDifferential, hαLift_dg, map_zero])
  let βLift : Cochain (totObj R V (DGTwistedObject.cone u hu)) (totObj R V Q) 0 :=
    (dgTwistedComplexToCochainComplex R V).dgMap 0 fstC
  have hLift : δ 0 1 βLift + αLift.val.comp (Cochain.ofHom (totMap R V u hu)) (add_zero 1) = 0 := by
    have hcomp :
        αLift.val.comp (Cochain.ofHom (totMap R V u hu)) (add_zero 1) =
          ((dgTwistedComplexToCochainComplex R V).dgMap 1
            (dgComp R sndC (DGTwistedObject.coneMorphism R u) (zero_add 1)) :
            Cochain (totObj R V (DGTwistedObject.cone u hu)) (totObj R V Q) 1) := by
      have h1 :
          (dgComp R ((dgTwistedComplexToCochainComplex R V).dgMap 1 αLift_dg)
              ((dgTwistedComplexToCochainComplex R V).dgMap 0 u) (add_zero 1) :
            Cochain (totObj R V (DGTwistedObject.cone u hu)) (totObj R V Q) 1) =
            αLift.val.comp (Cochain.ofHom (totMap R V u hu)) (add_zero 1) := by
        rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul, ofHom_totMap]
        rfl
      rw [← h1, ← EnrichedFunctor.dgMap_dgComp]
      congr 1
      dsimp only [αLift_dg]
      rw [DGTwistedObject.coneMorphism_def, dgComp_assoc R _ _ _ (zero_add 1) (add_zero 1) rfl]
    have hδ :
        δ 0 1 βLift =
          -((dgTwistedComplexToCochainComplex R V).dgMap 1
            (dgComp R sndC (DGTwistedObject.coneMorphism R u) (zero_add 1)) :
            Cochain (totObj R V (DGTwistedObject.cone u hu)) (totObj R V Q) 1) := by
      have h0 := dgDifferential_linearHomComplex R 0
        ((dgTwistedComplexToCochainComplex R V).dgMap 0 fstC)
      dsimp only [Int.reduceAdd] at h0
      dsimp only [βLift]
      rw [← h0, ← EnrichedFunctor.dgMap_dgDifferential,
        DGTwistedObject.dgDifferential_extensionFst, map_neg]
      rfl
    rw [hδ, hcomp, neg_add_cancel]
  let αDesc_dg : DGHom R (-1) P (DGTwistedObject.cone u hu) :=
    dgComp R (DGTwistedObject.toShift P 1) inrC (add_zero (-1))
  let αDesc : Cochain (totObj R V P) (totObj R V (DGTwistedObject.cone u hu)) (-1) :=
    -((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg :
      Cochain (totObj R V P) (totObj R V (DGTwistedObject.cone u hu)) (-1))
  let βDesc : totObj R V Q ⟶ totObj R V (DGTwistedObject.cone u hu) :=
    totMap R V inlC (DGTwistedObject.dgDifferential_extensionInl R hcm)
  have hDesc : δ (-1) 0 αDesc = Cochain.ofHom (totMap R V u hu ≫ βDesc) := by
    have hm1 := dgDifferential_linearHomComplex R (-1)
      ((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg)
    dsimp only [Int.reduceNeg, Int.reduceAdd] at hm1
    dsimp only [αDesc, βDesc]
    rw [δ_neg, ← hm1, ← EnrichedFunctor.dgMap_dgDifferential]
    dsimp only [αDesc_dg]
    rw [DGTwistedObject.dgDifferential_dgComp_toShift_extensionInr_cone hu, map_neg, neg_neg,
      EnrichedFunctor.dgMap_dgComp, dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero,
      one_smul, ← ofHom_totMap R V u hu, ← ofHom_totMap R V inlC, Cochain.ofHom_comp]
  let homC := CochainComplex.mappingCone.lift (totMap R V u hu) αLift βLift hLift
  let invC := CochainComplex.mappingCone.desc (totMap R V u hu) αDesc βDesc hDesc
  { hom := homC
    inv := invC
    hom_inv_id := by
      apply Cochain.ofHom_injective
      rw [Cochain.ofHom_comp, CochainComplex.mappingCone.ofHom_lift,
        CochainComplex.mappingCone.ofHom_desc]
      dsimp only [CochainComplex.mappingCone.liftCochain]
      change (αLift.val.comp (CochainComplex.mappingCone.inl (totMap R V u hu)) (add_neg_cancel 1) +
          βLift.comp (Cochain.ofHom (CochainComplex.mappingCone.inr (totMap R V u hu)))
            (add_zero 0)).comp
          (CochainComplex.mappingCone.descCochain (totMap R V u hu) αDesc
            (Cochain.ofHom βDesc) (neg_add_cancel 1)) (add_zero 0) = _
      rw [Cochain.add_comp,
        Cochain.comp_assoc _ _ _ (add_neg_cancel 1) (add_zero (-1)) (add_zero 0),
        CochainComplex.mappingCone.inl_descCochain,
        Cochain.comp_assoc _ _ _ (add_zero 0) (zero_add 0) (add_zero 0),
        CochainComplex.mappingCone.inr_descCochain]
      have hterm1 :
          αLift.val.comp αDesc (add_neg_cancel 1) =
            ((dgTwistedComplexToCochainComplex R V).dgMap 0
              (dgComp R sndC inrC (add_zero 0)) :
              Cochain (totObj R V (DGTwistedObject.cone u hu))
                (totObj R V (DGTwistedObject.cone u hu)) 0) := by
        have h1 :
            (dgComp R ((dgTwistedComplexToCochainComplex R V).dgMap 1 αLift_dg)
                ((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg)
                (add_neg_cancel 1) :
              Cochain _ _ 0) =
              -(αLift.val.comp
                ((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg :
                  Cochain _ _ (-1)) (add_neg_cancel 1)) := by
          rw [dgComp_linearHomComplex]
          simp only [mul_neg, mul_one, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul,
            one_smul]
          rfl
        dsimp only [αDesc]
        rw [Cochain.comp_neg, ← h1, ← EnrichedFunctor.dgMap_dgComp]
        congr 1
        dsimp only [αLift_dg, αDesc_dg]
        rw [dgComp_assoc R sndC (DGTwistedObject.fromShift P 1) _ (zero_add 1) (add_neg_cancel 1)
          (by omega), ← dgComp_assoc R (DGTwistedObject.fromShift P 1)
          (DGTwistedObject.toShift P 1) inrC (add_neg_cancel 1) (add_zero (-1)) (by omega),
          DGTwistedObject.dgComp_fromShift_toShift, dgId_dgComp]
      have hterm2 :
          βLift.comp (Cochain.ofHom βDesc) (add_zero 0) =
            ((dgTwistedComplexToCochainComplex R V).dgMap 0
              (dgComp R fstC inlC (add_zero 0)) :
              Cochain (totObj R V (DGTwistedObject.cone u hu))
                (totObj R V (DGTwistedObject.cone u hu)) 0) := by
        have h1 :
            (dgComp R ((dgTwistedComplexToCochainComplex R V).dgMap 0 fstC)
                ((dgTwistedComplexToCochainComplex R V).dgMap 0 inlC) (add_zero 0) :
              Cochain _ _ 0) = βLift.comp (Cochain.ofHom βDesc) (add_zero 0) := by
          rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul, ofHom_totMap]
        rw [← h1, ← EnrichedFunctor.dgMap_dgComp]
      rw [hterm1, hterm2, add_comm, ← map_add, DGTwistedObject.extension_total R hcm,
        EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
    inv_hom_id := by
      apply Cochain.ofHom_injective
      rw [CochainComplex.mappingCone.ext_cochain_from_iff (totMap R V u hu) (-1) 0
        (neg_add_cancel 1)]
      constructor
      · rw [CochainComplex.mappingCone.ext_cochain_to_iff (totMap R V u hu) (-1) 0
          (neg_add_cancel 1)]
        constructor
        · rw [Cochain.ofHom_comp,
            ← Cochain.comp_assoc _ _ _ (add_zero (-1)) (add_zero 0) (add_zero (-1)),
            CochainComplex.mappingCone.inl_desc,
            Cochain.comp_assoc _ _ _ (add_zero (-1)) (zero_add 1) (by omega),
            CochainComplex.mappingCone.lift_fst, Cochain.comp_id,
            CochainComplex.mappingCone.inl_fst]
          have h1 :
              (dgComp R ((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg)
                  ((dgTwistedComplexToCochainComplex R V).dgMap 1 αLift_dg)
                  (neg_add_cancel 1) :
                Cochain _ _ 0) =
                -(((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg :
                  Cochain _ _ (-1)).comp αLift.val (neg_add_cancel 1)) := by
            rw [dgComp_linearHomComplex]
            simp only [neg_mul, one_mul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul,
              one_smul]
            rfl
          dsimp only [αDesc]
          rw [Cochain.neg_comp, ← h1, ← EnrichedFunctor.dgMap_dgComp]
          have hcomp : dgComp R αDesc_dg αLift_dg (neg_add_cancel 1) = dgId R P := by
            dsimp only [αDesc_dg, αLift_dg]
            rw [dgComp_assoc R _ inrC _ (add_zero (-1)) (zero_add 1) (by omega),
              ← dgComp_assoc R inrC sndC _ (add_zero 0) (zero_add 1) (by omega),
              DGTwistedObject.dgComp_extensionInr_extensionSnd, dgId_dgComp,
              DGTwistedObject.dgComp_toShift_fromShift]
          rw [hcomp, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
        · rw [Cochain.ofHom_comp,
            ← Cochain.comp_assoc _ _ _ (add_zero (-1)) (add_zero 0) (add_zero (-1)),
            CochainComplex.mappingCone.inl_desc,
            Cochain.comp_assoc _ _ _ (add_zero (-1)) (zero_add 0) (add_zero (-1)),
            CochainComplex.mappingCone.lift_snd, Cochain.comp_id,
            CochainComplex.mappingCone.inl_snd]
          have h1 :
              (dgComp R ((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg)
                  ((dgTwistedComplexToCochainComplex R V).dgMap 0 fstC) (add_zero (-1)) :
                Cochain _ _ (-1)) =
                ((dgTwistedComplexToCochainComplex R V).dgMap (-1) αDesc_dg :
                  Cochain _ _ (-1)).comp βLift (add_zero (-1)) := by
            rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
          dsimp only [αDesc]
          rw [Cochain.neg_comp, ← h1, ← EnrichedFunctor.dgMap_dgComp]
          have hcomp : dgComp R αDesc_dg fstC (add_zero (-1)) = 0 := by
            dsimp only [αDesc_dg]
            rw [dgComp_assoc R _ inrC fstC (add_zero (-1)) (add_zero 0) (by omega),
              DGTwistedObject.dgComp_extensionInr_extensionFst, dgComp_zero]
          rw [hcomp, map_zero, neg_zero]
      · rw [CochainComplex.mappingCone.ext_cochain_to_iff (totMap R V u hu) 0 1 (zero_add 1)]
        constructor
        · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (zero_add 0),
            ← Cochain.ofHom_comp, CochainComplex.mappingCone.inr_desc,
            Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
            CochainComplex.mappingCone.lift_fst, Cochain.comp_id,
            CochainComplex.mappingCone.inr_fst]
          have h1 :
              (dgComp R ((dgTwistedComplexToCochainComplex R V).dgMap 0 inlC)
                  ((dgTwistedComplexToCochainComplex R V).dgMap 1 αLift_dg) (zero_add 1) :
                Cochain _ _ 1) = (Cochain.ofHom βDesc).comp αLift.val (zero_add 1) := by
            rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul, ofHom_totMap]
            rfl
          rw [← h1, ← EnrichedFunctor.dgMap_dgComp]
          have hcomp : dgComp R inlC αLift_dg (zero_add 1) = 0 := by
            dsimp only [αLift_dg]
            rw [← dgComp_assoc R inlC sndC _ (add_zero 0) (zero_add 1) (by omega),
              DGTwistedObject.dgComp_extensionInl_extensionSnd, zero_dgComp]
          rw [hcomp, map_zero]
        · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (zero_add 0),
            ← Cochain.ofHom_comp, CochainComplex.mappingCone.inr_desc,
            Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (zero_add 0),
            CochainComplex.mappingCone.lift_snd, Cochain.comp_id,
            CochainComplex.mappingCone.inr_snd]
          have h1 :
              (dgComp R ((dgTwistedComplexToCochainComplex R V).dgMap 0 inlC)
                  ((dgTwistedComplexToCochainComplex R V).dgMap 0 fstC) (zero_add 0) :
                Cochain _ _ 0) = (Cochain.ofHom βDesc).comp βLift (zero_add 0) := by
            rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul, ofHom_totMap]
          rw [← h1, ← EnrichedFunctor.dgMap_dgComp,
            DGTwistedObject.dgComp_extensionInl_extensionFst,
            EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex] }

/-- `totConeIso.hom` intertwines the cone inclusions. -/
theorem totMap_extensionInl_comp_totConeIso_hom
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    totMap R V (DGTwistedObject.extensionInl R (DGTwistedObject.dgDifferential_coneMorphism hu))
        (DGTwistedObject.dgDifferential_extensionInl R _) ≫
      (totConeIso R V u hu).hom =
      CochainComplex.mappingCone.inr (totMap R V u hu) := by
  have h : CochainComplex.mappingCone.inr (totMap R V u hu) ≫ (totConeIso R V u hu).inv =
      totMap R V (DGTwistedObject.extensionInl R (DGTwistedObject.dgDifferential_coneMorphism hu))
        (DGTwistedObject.dgDifferential_extensionInl R _) := by
    dsimp only [totConeIso]
    exact CochainComplex.mappingCone.inr_desc _ _ _ _
  rw [← h, Category.assoc, (totConeIso R V u hu).inv_hom_id, Category.comp_id]

/-- `totConeIso.hom` intertwines the connecting morphism to `P⟦1⟧`. -/
theorem totConeIso_hom_comp_mappingCone_triangle_mor₃
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    (totConeIso R V u hu).hom ≫ (CochainComplex.mappingCone.triangle (totMap R V u hu)).mor₃ =
      totMap R V (DGTwistedObject.extensionSnd R (DGTwistedObject.dgDifferential_coneMorphism hu))
        (DGTwistedObject.dgDifferential_extensionSnd R _) ≫
      (totShiftIso R V P 1).hom := by
  ext p
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hmor₃ :
      ((CochainComplex.mappingCone.triangle (totMap R V u hu)).mor₃).f p =
        -((CochainComplex.mappingCone.fst (totMap R V u hu)).val.v p (p + 1) rfl) := by
    simp [CochainComplex.mappingCone.triangle, Cochain.rightShift_neg, Cochain.neg_v,
      Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) (p + 1) rfl,
      CochainComplex.shiftFunctorObjXIso]
  rw [hmor₃, Preadditive.comp_neg]
  have hfst :
      (totConeIso R V u hu).hom.f p ≫
          (CochainComplex.mappingCone.fst (totMap R V u hu)).val.v p (p + 1) rfl =
        ((dgTwistedComplexToCochainComplex R V).dgMap 1
          (dgComp R
            (DGTwistedObject.extensionSnd R (DGTwistedObject.dgDifferential_coneMorphism hu))
            (DGTwistedObject.fromShift P 1) (zero_add 1)) :
          Cochain _ _ 1).v p (p + 1) rfl := by
    dsimp only [totConeIso]
    exact CochainComplex.mappingCone.lift_f_fst_v _ _ _ _ p (p + 1) rfl
  rw [hfst, EnrichedFunctor.dgMap_dgComp, dgComp_v R _ _ (zero_add 1) p p (p + 1) (add_zero p) rfl,
    zero_mul, Int.negOnePow_zero, one_smul,
    ← totMap_f R V (DGTwistedObject.extensionSnd R (DGTwistedObject.dgDifferential_coneMorphism hu))
      (DGTwistedObject.dgDifferential_extensionSnd R _),
    dgMap_tot_fromShift_v R V P 1 p (p + 1) rfl]
  simp only [Int.negOnePow_one, Units.neg_smul, one_smul, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Preadditive.comp_neg, neg_neg]
  change _ ≫ ((totShiftIso R V P 1).hom.f p ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- Canonical isomorphism of triangles in `K(V)` identifying the totalized cone triangle with the
standard mapping cone triangle `mappingCone.triangleh (totMap u)`. -/
noncomputable def totConeTriangleIso
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ)))}
    (u : DGHom R 0 P Q) (hu : dgDifferential R 0 u = 0) :
    (totHomotopyFunctor R V).mapTriangle.obj (DGTwistedObject.coneTriangle u hu) ≅
      CochainComplex.mappingCone.triangleh (totMap R V u hu) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    ((HomotopyCategory.quotient V (.up ℤ)).mapIso (totConeIso R V u hu))
    (by
      have h := totHomotopyFunctor_map_homOf R V u hu
      exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm))
    (by
      have h1 := totHomotopyFunctor_map_homOf R V
        (DGTwistedObject.extensionInl R (DGTwistedObject.dgDifferential_coneMorphism hu))
        (DGTwistedObject.dgDifferential_extensionInl R _)
      have h2 :
          (HomotopyCategory.quotient V (.up ℤ)).map
              (totMap R V
                (DGTwistedObject.extensionInl R (DGTwistedObject.dgDifferential_coneMorphism hu))
                (DGTwistedObject.dgDifferential_extensionInl R _)) ≫
              ((HomotopyCategory.quotient V (.up ℤ)).mapIso (totConeIso R V u hu)).hom =
            (HomotopyCategory.quotient V (.up ℤ)).map
              (CochainComplex.mappingCone.inr (totMap R V u hu)) := by
        rw [Functor.mapIso_hom, ← Functor.map_comp, totMap_extensionInl_comp_totConeIso_hom]
      exact (congrArg (· ≫ _) h1).trans (h2.trans (Category.id_comp _).symm))
    (by
      have h1 := totHomotopyFunctor_map_homOf R V
        (DGTwistedObject.extensionSnd R (DGTwistedObject.dgDifferential_coneMorphism hu))
        (DGTwistedObject.dgDifferential_extensionSnd R _)
      have h3 :
          (HomotopyCategory.quotient V (.up ℤ)).map
              (totMap R V
                (DGTwistedObject.extensionSnd R (DGTwistedObject.dgDifferential_coneMorphism hu))
                (DGTwistedObject.dgDifferential_extensionSnd R _)) ≫
              ((HomotopyCategory.quotient V (.up ℤ)).map (totShiftIso R V P 1).hom ≫
                ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso 1).hom.app (totObj R V P)) =
            (HomotopyCategory.quotient V (.up ℤ)).map (totConeIso R V u hu).hom ≫
              (HomotopyCategory.quotient V (.up ℤ)).map
                (CochainComplex.mappingCone.triangle (totMap R V u hu)).mor₃ ≫
              ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso 1).hom.app (totObj R V P) := by
        rw [← Category.assoc, ← Functor.map_comp,
          ← totConeIso_hom_comp_mappingCone_triangle_mor₃, Functor.map_comp, Category.assoc]
      have key : ∀ {X Z : HomotopyCategory V (.up ℤ)} {f g : X ⟶ Z⟦(1 : ℤ)⟧},
          f = g → f ≫ (𝟙 Z)⟦(1 : ℤ)⟧' = g := by
        rintro X Z f g rfl
        simp only [CategoryTheory.Functor.map_id, Category.comp_id]
      exact key ((congrArg (· ≫ _) h1).trans h3))

/-- `totHomotopyFunctor R V` is a triangulated functor. -/
instance instIsTriangulatedTotHomotopyFunctor :
    (totHomotopyFunctor R V).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨P, Q, u, hu, ⟨e⟩⟩ := (DGTwistedObject.mem_distinguishedTriangles_iff (R := R)).mp hT
    exact isomorphic_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished (totMap R V u hu)) _
      ((totHomotopyFunctor R V).mapTriangle.mapIso e ≪≫ totConeTriangleIso R V u hu)

end ConeCompatibility

/-! ### 3. Bounded Totalization Functor from `H⁰(pretr(C))` to `Kᵇ(V)` -/

section BoundedTotalization

variable (R : Type v) [CommRing R]

/-- The canonical one-term one-sided twisted object corresponding to an object `X : C`. -/
noncomputable def oneSidedEmb (C : Type u₁) [DGCategory R C] (X : C) :
    (DGTwistedObject.oneSided R C).FullSubcategory :=
  ⟨DGHomotopyCategory.of R
      ((DGTwistedObject.embedding R).obj
        ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj X))),
    (DGTwistedObject.oneSided_of_iff _).mpr (DGTwistedObject.isOneSided_ofObj _)⟩

/-- `F.mapDGPretriangulated` is an `R`-linear functor. -/
instance instLinearMapDGPretriangulated {C D : Type*} [DGCategory R C] [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGPretriangulated.Linear R where
  map_smul f r := InducedCategory.hom_ext
    (Functor.Linear.map_smul (F := F.mapDGTwistedComplex.mapDGHomotopyCategory) f.hom r)

variable (V : Type u) [Category.{v} V] [Preadditive V] [Linear R V] [HasFiniteBiproducts V]

/-- Totalizing the canonical one-term twisted object of a cochain complex `K` recovers `K`. -/
noncomputable def totObjEmbIso (K : CochainComplex V ℤ) :
    totObj R V
      ((DGTwistedObject.embedding R).obj
        ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj K))) ≅ K :=
  let P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))) :=
    (DGTwistedObject.embedding R).obj
      ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj K))
  let u₀ : P.obj.ι := PUnit.unit
  have hu₀ : ∀ i : P.obj.ι, i = u₀ := fun ⟨⟩ ↦ rfl
  let e (p : ℤ) : ((P.obj.X u₀).obj⟦(P.obj.X u₀).shift⟧).X p ≅ K.X p :=
    K.XIsoOfEq (add_zero p)
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      { hom := totπ R V P p u₀ ≫ (e p).hom
        inv := (e p).inv ≫ totι R V P p u₀
        hom_inv_id := by
          apply tot_hom_ext'
          intro i
          rw [hu₀ i]
          change totι R V P p u₀ ≫ (totπ R V P p u₀ ≫ (e p).hom) ≫ (e p).inv ≫ totι R V P p u₀ =
            totι R V P p u₀ ≫ 𝟙 _
          rw [← Category.assoc, totι_totπ_self_assoc, Iso.hom_inv_id_assoc, Category.comp_id]
        inv_hom_id := by
          rw [Category.assoc, totι_totπ_self_assoc, Iso.inv_hom_id] })
    (fun p q hpq ↦ by
      have hpq' : p + 1 = q := hpq
      apply tot_hom_ext'
      intro i
      rw [hu₀ i]
      change totι R V P p u₀ ≫ (totπ R V P p u₀ ≫ (e p).hom) ≫ K.d p q =
        totι R V P p u₀ ≫ (totObj R V P).d p q ≫ totπ R V P q u₀ ≫ (e q).hom
      rw [← Category.assoc (totι R V P p u₀), totι_totπ_self_assoc,
        ← Category.assoc ((totObj R V P).d p q), ← Category.assoc (totι R V P p u₀),
        ι_totObj_d_π_self R V P p q hpq' u₀]
      have htw : P.twist = 0 := rfl
      rw [htw, map_zero, Pi.zero_apply, Pi.zero_apply, map_zero, Cochain.zero_v, smul_zero,
        add_zero]
      change (K.XIsoOfEq (add_zero p)).hom ≫ K.d p q =
        ((0 : ℤ).negOnePow • K.d (p + 0) (q + 0)) ≫ (K.XIsoOfEq (add_zero q)).hom
      rw [Int.negOnePow_zero, one_smul]
      exact xIsoOfEq_hom_d V (add_zero p) (add_zero q))

/-- Totalizing a twisted complex whose summands are all bounded cochain complexes produces a
bounded cochain complex. -/
theorem bounded_totObj_of_forall_bounded
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure (CochainComplex V ℤ))))
    (hP : ∀ i : P.obj.ι, CochainComplex.bounded V (P.obj.X i).obj) :
    CochainComplex.bounded V (totObj R V P) := by
  classical
  choose s hs using fun i : P.obj.ι ↦
    (CochainComplex.bounded_iff_exists_finset_isZero_X V (P.obj.X i).obj).mp (hP i)
  rw [CochainComplex.bounded_iff_exists_finset_isZero_X]
  refine ⟨Finset.univ.biUnion fun i : P.obj.ι ↦
    (s i).map (Equiv.subRight (P.obj.X i).shift).toEmbedding, fun p hp ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  apply tot_hom_ext'
  intro i
  rw [Category.comp_id, comp_zero]
  have hmem : p + (P.obj.X i).shift ∉ s i := by
    intro h
    apply hp
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ i, Finset.mem_map.mpr ⟨p + (P.obj.X i).shift, h, ?_⟩⟩
    simp
  exact (hs i (p + (P.obj.X i).shift) hmem).eq_of_src _ _

variable {C : Type u₁} [DGCategory R C]

/-- The bounded totalization functor `H⁰(pretr(C)) ⥤ Kᵇ(V)` associated to a DG functor
`F : C ⟶ Ch(V)` landing in bounded cochain complexes. -/
@[expose]
noncomputable def totBoundedFunctor
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X)) :
    (DGTwistedObject.oneSided R C).FullSubcategory ⥤ HomotopyCategory.Bounded V :=
  (HomotopyCategory.bounded V).lift
    (F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
      totHomotopyFunctor R V)
    fun X ↦ by
      let P := DGHomotopyCategory.underlying R X.obj
      have hX : X.obj = DGHomotopyCategory.of R P := (DGHomotopyCategory.of_underlying R X.obj).symm
      change HomotopyCategory.bounded V
        ((totHomotopyFunctor R V).obj
          (F.mapDGTwistedComplex.mapDGHomotopyCategory.obj X.obj))
      rw [hX, EnrichedFunctor.mapDGHomotopyCategory_obj_of, totHomotopyFunctor_obj_of,
        HomotopyCategory.bounded_quotient_obj_iff]
      exact bounded_totObj_of_forall_bounded R V (F.mapDGTwistedComplex.obj P) fun i ↦
        hF (P.obj.X i).obj

/-- `totBoundedFunctor` postcomposed with `HomotopyCategory.Bounded.ι` is canonically isomorphic to
`mapDGPretriangulated ⋙ ι ⋙ totHomotopyFunctor`. -/
noncomputable def totBoundedFunctorCompιIso
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X)) :
    totBoundedFunctor R V F hF ⋙ HomotopyCategory.Bounded.ι V ≅
      F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
        totHomotopyFunctor R V :=
  ObjectProperty.liftCompιIso _ _ _

/-- `totBoundedFunctor R V F hF` is an additive functor. -/
instance instAdditiveTotBoundedFunctor
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X)) :
    (totBoundedFunctor R V F hF).Additive where
  map_add := InducedCategory.hom_ext
    ((F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
      totHomotopyFunctor R V).map_add)

/-- `totBoundedFunctor R V F hF` is an `R`-linear functor. -/
instance instLinearTotBoundedFunctor
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X)) :
    (totBoundedFunctor R V F hF).Linear R where
  map_smul f r := InducedCategory.hom_ext
    (Functor.Linear.map_smul
      (F := F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
        totHomotopyFunctor R V) f r)

/-- `totBoundedFunctor R V F hF` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftTotBoundedFunctor
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X)) :
    (totBoundedFunctor R V F hF).CommShift ℤ :=
  @ObjectProperty.commShiftLift (HomotopyCategory V (.up ℤ)) inferInstance
    (HomotopyCategory.bounded V) ℤ inferInstance inferInstance
    ((DGTwistedObject.oneSided R C).FullSubcategory)
    (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
    (ObjectProperty.hasShift (DGTwistedObject.oneSided R C) (A := ℤ)) inferInstance
    (F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
      totHomotopyFunctor R V)
    _
    inferInstance

/-- `totBoundedFunctor R V F hF` is a triangulated functor. -/
instance instIsTriangulatedTotBoundedFunctor [HasZeroObject V] [HasBinaryBiproducts V]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X)) :
    (totBoundedFunctor R V F hF).IsTriangulated :=
  @ObjectProperty.isTriangulated_lift (HomotopyCategory V (.up ℤ)) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    ((DGTwistedObject.oneSided R C).FullSubcategory)
    (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
    (ObjectProperty.hasShift (DGTwistedObject.oneSided R C) (A := ℤ))
    (HomotopyCategory.bounded V) inferInstance
    (F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
      totHomotopyFunctor R V)
    _
    (Preadditive.fullSubcategory (DGTwistedObject.oneSided R C))
    inferInstance inferInstance inferInstance
    (ObjectProperty.instPretriangulatedFullSubcategory (DGTwistedObject.oneSided R C))
    inferInstance

/-- If `F` is quasi-fully faithful, then `totBoundedFunctor R V F hF` is full. -/
theorem full_totBoundedFunctor_of_isQuasiFullyFaithful
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X))
    (hQFF : F.IsQuasiFullyFaithful) :
    (totBoundedFunctor R V F hF).Full := by
  have ⟨hFull, _⟩ := F.isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated.mp hQFF
  have : (F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
      totHomotopyFunctor R V).Full :=
    inferInstance
  have : (totBoundedFunctor R V F hF ⋙ HomotopyCategory.Bounded.ι V).Full :=
    Functor.Full.of_iso (totBoundedFunctorCompιIso R V F hF).symm
  exact Functor.Full.of_comp_faithful (totBoundedFunctor R V F hF) (HomotopyCategory.Bounded.ι V)

/-- If `F` is quasi-fully faithful, then `totBoundedFunctor R V F hF` is faithful. -/
theorem faithful_totBoundedFunctor_of_isQuasiFullyFaithful
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X))
    (hQFF : F.IsQuasiFullyFaithful) :
    (totBoundedFunctor R V F hF).Faithful := by
  have ⟨_, hFaith⟩ := F.isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated.mp hQFF
  have : (F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
      totHomotopyFunctor R V).Faithful :=
    inferInstance
  have : (totBoundedFunctor R V F hF ⋙ HomotopyCategory.Bounded.ι V).Faithful :=
    Functor.Faithful.of_iso (totBoundedFunctorCompιIso R V F hF).symm
  exact Functor.Faithful.of_comp (totBoundedFunctor R V F hF) (HomotopyCategory.Bounded.ι V)

omit [HasFiniteBiproducts V] in
private theorem mapDGTwistedComplex_obj_embedding
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ)) (X : C) :
    F.mapDGTwistedComplex.obj
        ((DGTwistedObject.embedding R).obj
          ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj X))) =
      (DGTwistedObject.embedding R).obj
        ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj (F.obj X))) := by
  change DGTwistedObject.mk _ (F.mapDGShiftClosure.mapDGAdditiveClosure.dgMap 1 0) _ =
    DGTwistedObject.mk _ 0 _
  simp only [map_zero]
  rfl

/-- On the canonical one-term twisted object `oneSidedEmb R C X`, `totBoundedFunctor` recovers
`HomotopyCategory.Bounded.mk (F.obj X) (hF X)`. -/
noncomputable def totBoundedFunctorEmbIso
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C (CochainComplex V ℤ))
    (hF : ∀ X : C, CochainComplex.bounded V (F.obj X)) (X : C) :
    (totBoundedFunctor R V F hF).obj (oneSidedEmb R C X) ≅
      HomotopyCategory.Bounded.mk (F.obj X) (hF X) :=
  have hobj :
      (F.mapDGPretriangulated ⋙ (DGTwistedObject.oneSided R (CochainComplex V ℤ)).ι ⋙
        totHomotopyFunctor R V).obj (oneSidedEmb R C X) =
        (HomotopyCategory.quotient V (.up ℤ)).obj
          (totObj R V ((DGTwistedObject.embedding R).obj
            ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj (F.obj X))))) := by
    change (totHomotopyFunctor R V).obj
      (F.mapDGTwistedComplex.mapDGHomotopyCategory.obj
        (DGHomotopyCategory.of R ((DGTwistedObject.embedding R).obj
          ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj X))))) = _
    rw [EnrichedFunctor.mapDGHomotopyCategory_obj_of, mapDGTwistedComplex_obj_embedding,
      totHomotopyFunctor_obj_of]
  (HomotopyCategory.Bounded.fullyFaithfulι V).preimageIso
    ((totBoundedFunctorCompιIso R V F hF).app (oneSidedEmb R C X) ≪≫
      eqToIso hobj ≪≫
      (HomotopyCategory.quotient V (.up ℤ)).mapIso (totObjEmbIso R V (F.obj X)))

end BoundedTotalization

end TauCeti
