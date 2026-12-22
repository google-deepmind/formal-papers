/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Morita.TiltingComplex.Defs

import PaperLib.RingTheory.DerivedMorita.KaroubiTriangulated
import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Morita
import PaperLib.RingTheory.DerivedMorita.TwistedTriangulated
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.Algebra.Ring.ULift
import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory
import TauCeti.CategoryTheory.DG.HomComplexData

/-!
# Proof of the Rickard–Keller Tilting-to-Derived-Morita Equivalence

Given a commutative ring `R`, `R`-algebras `A` and `B`, a tilting complex `T ∈ K^b(proj-B)`, and
an `R`-algebra isomorphism `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ`, we construct an `R`-linear triangulated
equivalence `K^b(proj-A) ≌ K^b(proj-B)` following the Rickard–Keller tilting construction.

## Proof overview

1. For `X := HomotopyCategory.Bounded.rep T`, the pretilting condition `Hom(T, T[n]) = 0` (`n ≠ 0`)
   implies exactness of `dgHomComplex R X X` in every nonzero degree.
2. We build three one-object DG categories: the DG endomorphism category `ℰ` of `X`, its
   nonpositive truncation `ℰ_le0` (`τ_{≤ 0} End(X)`), and the concentrated degree-zero endomorphism
   category `ℋ` (`End_{K^b}(T)`). The inclusion `ι_trunc : ℰ_le0 ⟶ ℰ`, the ambient inclusion
   `inc_B : ℰ ⟶ Ch(proj-B)`, the projection `π_trunc : ℰ_le0 ⟶ ℋ`, and the regular realization
   `j_A : ℋ ⟶ Ch(proj-(End T)ᵐᵒᵖ)` are all quasi-fully faithful DG functors.
3. Bounded totalization (`totBoundedFunctor`) turns the roof
   `Ch(proj-(End T)ᵐᵒᵖ) ← ℋ ← ℰ_le0 → ℰ → Ch(proj-B)` into a span of fully faithful `R`-linear
   triangulated functors from `H⁰(pretr(ℰ_le0))` to `K^b(proj-(End T)ᵐᵒᵖ)` and `K^b(proj-B)`
   sending the single generator to `A'[0]` and `T`, both classical triangulated generators.
4. `karoubiSpanEquivalence` yields `DerivedMoritaEquivalence R (End T)ᵐᵒᵖ B` in the same-universe
   case; lifting `R` and `B` to `max w u'` via `ULift` removes all universe constraints.

## Main declarations

* `TauCeti.rickardKeller_derivedEquivalence_of_tilting_proof`: pure-proof in Lean with standard
  axioms of
  `TauCeti.rickardKeller_derivedEquivalence_of_tilting`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated CochainComplex CochainComplex.HomComplex HomologicalComplex
  ZeroObject
open scoped ModuleCat.Algebra

namespace TauCeti
open PaperLib.RingTheory.Morita

universe w v u u'

/-! ### 1. Pretilting Vanishing and Homology Helpers -/

private theorem fullSubcat_zero_hom {C : Type*} [Category* C] [Preadditive C]
    {P : ObjectProperty C} {X Y : P.FullSubcategory} :
    (0 : X ⟶ Y).hom = 0 :=
  rfl

private theorem fullSubcat_add_hom {C : Type*} [Category* C] [Preadditive C]
    {P : ObjectProperty C} {X Y : P.FullSubcategory} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom :=
  InducedCategory.homAddEquiv.map_add f g

private theorem fullSubcat_smul_hom {R : Type*} [Semiring R] {C : Type*} [Category* C]
    [Preadditive C] [Linear R C] {P : ObjectProperty C} {X Y : P.FullSubcategory}
    (r : R) (f : X ⟶ Y) :
    (r • f).hom = r • f.hom :=
  (InducedCategory.homLinearEquiv (R := R)).map_smul r f

section PretiltingExact

variable (R : Type v) [CommRing R]
variable {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V] [HasZeroObject V]
  [HasBinaryBiproducts V]

private theorem pretilting_dgHom_exact
    (T : HomotopyCategory.Bounded V) (hT : IsPretilting T)
    {n : ℤ} (hn : n ≠ 0)
    (z : DGHom R n (HomotopyCategory.Bounded.rep T) (HomotopyCategory.Bounded.rep T))
    (hz : ((dgHomComplex R (HomotopyCategory.Bounded.rep T)
      (HomotopyCategory.Bounded.rep T)).d n (n + 1)).hom z = 0) :
    ∃ h : DGHom R (n - 1) (HomotopyCategory.Bounded.rep T) (HomotopyCategory.Bounded.rep T),
      ((dgHomComplex R (HomotopyCategory.Bounded.rep T)
        (HomotopyCategory.Bounded.rep T)).d (n - 1) n).hom h = z := by
  let X := HomotopyCategory.Bounded.rep T
  have hδz : δ n (n + 1) (z : Cochain X X n) = 0 :=
    (dgDifferential_linearHomComplex R n z).symm.trans hz
  let γ : Cocycle X X n := Cocycle.mk (z : Cochain X X n) (n + 1) rfl hδz
  let f : X ⟶ X⟦n⟧ := Cocycle.equivHomShift.symm γ
  have hPreι : IsPretilting ((HomotopyCategory.Bounded.ι V).obj T) :=
    (isPretilting_map_iff (HomotopyCategory.Bounded.ι V) T).mpr hT
  have hqf : (HomotopyCategory.quotient V (.up ℤ)).map f = 0 := by
    let e0 : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ (HomotopyCategory.Bounded.ι V).obj T :=
      eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
    let e : (HomotopyCategory.quotient V (.up ℤ)).obj (X⟦n⟧) ≅
        ((HomotopyCategory.Bounded.ι V).obj T)⟦n⟧ :=
      ((HomotopyCategory.quotient V (.up ℤ)).commShiftIso n).app X ≪≫
        (CategoryTheory.shiftFunctor _ n).mapIso e0
    have hcomp : e0.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map f ≫ e.hom = 0 :=
      hPreι n hn _
    exact (cancel_epi e0.inv).mp ((cancel_mono e.hom).mp (by simpa [Category.assoc] using hcomp))
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff f).mp hqf
  obtain ⟨h', hh'⟩ := Cochain.equivHomotopy f 0 H
  have hh'0 : δ (-1) 0 h' = Cochain.ofHom f := by
    simpa only [Cochain.ofHom_zero, add_zero] using hh'.symm
  refine ⟨(n.negOnePow • h'.rightUnshift (n - 1) (by omega) : Cochain X X (n - 1)), ?_⟩
  have hd : ((dgHomComplex R X X).d (n - 1) n).hom
      (n.negOnePow • h'.rightUnshift (n - 1) (by omega) : DGHom R (n - 1) X X) =
      δ (n - 1) n (n.negOnePow • h'.rightUnshift (n - 1) (by omega)) :=
    CochainComplex.linearHomComplex_d_hom_apply R X X (n - 1) n _
  rw [hd]
  change δ (n - 1) n (n.negOnePow • h'.rightUnshift (n - 1) (by omega)) = (z : Cochain X X n)
  rw [δ_units_smul, Cochain.δ_rightUnshift h' (n - 1) (by omega) n 0 (zero_add n),
    smul_smul, Int.units_mul_self, one_smul, hh'0]
  have hγ : (Cochain.ofHom f).rightUnshift n (zero_add n) =
      (Cocycle.equivHomShift f : Cochain X X n) :=
    rfl
  rw [hγ, AddEquiv.apply_symm_apply]
  rfl

private theorem isIso_of_isZero_both {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B : C} (f : A ⟶ B) (hA : IsZero A) (hB : IsZero B) : IsIso f :=
  ⟨⟨0, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

private theorem isZero_moduleCat_of_subsingleton {M : ModuleCat.{v} R} [Subsingleton M] :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim _ _

end PretiltingExact

/-! ### 2. One-Object DG Endomorphism, Truncated, and `H⁰` Categories -/

section OneObjectDG

variable (R : Type v) [CommRing R]
variable {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]

/-- Single-object type carrying the DG endomorphism algebra of `X : CochainComplex V ℤ`. -/
private structure EndDGObj (X : CochainComplex V ℤ) where

private noncomputable def endDGCategoryData (X : CochainComplex V ℤ) :
    DGCategoryData R (EndDGObj X) where
  hom _ _ := dgHomComplex R X X
  comp _ _ _ h :=
    { toFun := fun f ↦
        { toFun := fun g ↦ dgComp R f g h
          map_add' := fun g₁ g₂ ↦ dgComp_add R f g₁ g₂ h
          map_smul' := fun r g ↦ dgComp_smul R r f g h }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ add_dgComp R f₁ f₂ g h
      map_smul' := fun r f ↦ LinearMap.ext fun g ↦ smul_dgComp R r f g h }
  id _ := dgId R X
  d_comp h f g := dgDifferential_dgComp R f g h
  comp_assoc hpq hqr h f g k := dgComp_assoc R f g k hpq hqr h
  id_comp g := dgId_dgComp R g
  comp_id f := dgComp_dgId R f

private noncomputable instance instDGCategoryEndDGObj (X : CochainComplex V ℤ) :
    DGCategory R (EndDGObj X) :=
  (endDGCategoryData R X).toDGCategory

private noncomputable def incB (X : CochainComplex V ℤ) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (EndDGObj X) (CochainComplex V ℤ) :=
  EnrichedFunctor.ofDGMap
    (obj := fun _ ↦ X)
    (map := fun _ ↦ LinearMap.id)
    (map_dgDifferential := fun _ _ ↦ rfl)
    (map_dgId := fun _ ↦ (endDGCategoryData R X).dgId_toDGCategory ⟨⟩)
    (map_dgComp := fun f g h ↦ (endDGCategoryData R X).dgComp_toDGCategory f g h)

private theorem isQuasiFullyFaithful_incB (X : CochainComplex V ℤ) :
    (incB R X).IsQuasiFullyFaithful := by
  refine EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ ?_
  have : ∀ n : ℤ, IsIso (((incB R X).map ⟨⟩ ⟨⟩).f n) := fun n ↦
    inferInstanceAs (IsIso (𝟙 ((dgHomComplex R X X).X n)))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The nonpositive smart truncation submodule of `DGHom R n X X`: full in degrees `< 0`,
cycles in degree `0`, and `0` in degrees `> 0`. -/
private noncomputable def truncSubmodule (X : CochainComplex V ℤ) (n : ℤ) :
    Submodule R (DGHom R n X X) :=
  if n < 0 then ⊤
  else if n = 0 then LinearMap.ker ((dgHomComplex R X X).d n (n + 1)).hom
  else ⊥

private theorem truncSubmodule_d_mem (X : CochainComplex V ℤ) {n m : ℤ} (hnm : n + 1 = m)
    {f : DGHom R n X X} (hf : f ∈ truncSubmodule R X n) :
    ((dgHomComplex R X X).d n m).hom f ∈ truncSubmodule R X m := by
  subst hnm
  unfold truncSubmodule at hf ⊢
  by_cases hm : n + 1 < 0
  · simp [hm]
  · by_cases hm0 : n + 1 = 0
    · simp only [hm0, lt_irrefl, ↓reduceIte, LinearMap.mem_ker]
      have hdd := HomologicalComplex.d_comp_d (dgHomComplex R X X) n (n + 1) (n + 1 + 1)
      have := congrArg (fun φ ↦ ModuleCat.Hom.hom φ f) hdd
      simpa only [hm0, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] using this
    · simp only [hm, ↓reduceIte, hm0, Submodule.mem_bot]
      have hn : ¬ n < 0 := by omega
      simp only [hn, ↓reduceIte] at hf
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte, LinearMap.mem_ker] at hf
        subst hn0
        exact hf
      · simp only [hn0, ↓reduceIte, Submodule.mem_bot] at hf
        rw [hf, map_zero]

private theorem truncSubmodule_dgComp_mem (X : CochainComplex V ℤ) {p q n : ℤ} (h : p + q = n)
    {f : DGHom R p X X} (hf : f ∈ truncSubmodule R X p)
    {g : DGHom R q X X} (hg : g ∈ truncSubmodule R X q) :
    dgComp R f g h ∈ truncSubmodule R X n := by
  by_cases hp : 0 < p
  · have hpf : f = 0 := by
      unfold truncSubmodule at hf
      have h1 : ¬ p < 0 := by omega
      have h2 : p ≠ 0 := by omega
      simpa only [h1, h2, ↓reduceIte, Submodule.mem_bot] using hf
    rw [hpf, zero_dgComp]
    exact Submodule.zero_mem _
  · by_cases hq : 0 < q
    · have hqg : g = 0 := by
        unfold truncSubmodule at hg
        have h1 : ¬ q < 0 := by omega
        have h2 : q ≠ 0 := by omega
        simpa only [h1, h2, ↓reduceIte, Submodule.mem_bot] using hg
      rw [hqg, dgComp_zero]
      exact Submodule.zero_mem _
    · by_cases hn : n < 0
      · unfold truncSubmodule
        simp [hn]
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hp0; subst hq0; subst hn0
        unfold truncSubmodule at hf hg ⊢
        simp only [lt_irrefl, ↓reduceIte, LinearMap.mem_ker] at hf hg ⊢
        change dgDifferential R 0 (dgComp R f g h) = 0
        rw [dgDifferential_dgComp]
        have hf' : dgDifferential R 0 f = 0 := hf
        have hg' : dgDifferential R 0 g = 0 := hg
        rw [hf', hg', zero_dgComp, dgComp_zero, smul_zero, add_zero]

private theorem truncSubmodule_dgId_mem (X : CochainComplex V ℤ) :
    dgId R X ∈ truncSubmodule R X 0 := by
  unfold truncSubmodule
  simp only [lt_irrefl, ↓reduceIte, LinearMap.mem_ker]
  exact dgDifferential_dgId R X

private noncomputable def truncComplexD (X : CochainComplex V ℤ) {n m : ℤ} (h : n + 1 = m) :
    ModuleCat.of R (truncSubmodule R X n) ⟶ ModuleCat.of R (truncSubmodule R X m) :=
  ModuleCat.ofHom
    { toFun := fun f ↦ ⟨((dgHomComplex R X X).d n m).hom f.val,
        truncSubmodule_d_mem R X h f.property⟩
      map_add' := fun f g ↦ Subtype.ext (map_add _ f.val g.val)
      map_smul' := fun r f ↦ Subtype.ext (map_smul _ r f.val) }

private noncomputable def truncComplex (X : CochainComplex V ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (truncSubmodule R X n)
  d n m := if h : n + 1 = m then truncComplexD R X h else 0
  shape n m hnm := by
    have hne : ¬ n + 1 = m := by simpa [ComplexShape.up_Rel] using hnm
    simp [hne]
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    ext f
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      hij', hjk', ↓reduceDIte, truncComplexD, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
      ModuleCat.hom_zero, LinearMap.zero_apply, Submodule.coe_zero]
    have hdd := HomologicalComplex.d_comp_d (dgHomComplex R X X) i j k
    have := congrArg (fun φ ↦ ModuleCat.Hom.hom φ f.val) hdd
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using this

private theorem truncComplex_d_apply (X : CochainComplex V ℤ) {i j : ℤ} (h : i + 1 = j)
    (f : (truncComplex R X).X i) :
    (((truncComplex R X).d i j).hom f).val = ((dgHomComplex R X X).d i j).hom f.val := by
  have hd : (truncComplex R X).d i j = truncComplexD R X h := by
    change (if h' : i + 1 = j then truncComplexD R X h' else 0) = truncComplexD R X h
    simp [h]
  rw [hd]
  rfl

private theorem truncSubmodule_zero_mem_dgCycles (X : CochainComplex V ℤ)
    (z : truncSubmodule R X 0) : z.val ∈ dgCycles R X X := by
  rw [mem_dgCycles]
  have hmem := z.property
  unfold truncSubmodule at hmem
  simpa only [lt_irrefl, ↓reduceIte, LinearMap.mem_ker] using hmem

private theorem submodule_add_zsmul_val {M : Type*} [AddCommGroup M] [Module R M]
    (S : Submodule R M) (z : ℤˣ) (a b : S) : (a + z • b : S).val = a.val + z • b.val := by
  rw [Submodule.coe_add, Units.smul_def, ← Int.cast_smul_eq_zsmul R, SetLike.val_smul,
    Int.cast_smul_eq_zsmul, ← Units.smul_def]

/-- Single-object type carrying the nonpositive smart truncation `τ_{≤ 0} End(X)`. -/
private structure TruncEndDGObj (X : CochainComplex V ℤ) where

private noncomputable def truncEndDGCategoryData (X : CochainComplex V ℤ) :
    DGCategoryData R (TruncEndDGObj X) where
  hom _ _ := truncComplex R X
  comp _ _ _ h :=
    { toFun := fun f ↦
        { toFun := fun g ↦ ⟨dgComp R f.val g.val h, truncSubmodule_dgComp_mem R X h f.property
            g.property⟩
          map_add' := fun g₁ g₂ ↦ Subtype.ext (dgComp_add R f.val g₁.val g₂.val h)
          map_smul' := fun r g ↦ Subtype.ext (dgComp_smul R r f.val g.val h) }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ Subtype.ext (add_dgComp R f₁.val f₂.val g.val h)
      map_smul' := fun r f ↦ LinearMap.ext fun g ↦ Subtype.ext (smul_dgComp R r f.val g.val h) }
  id _ := ⟨dgId R X, truncSubmodule_dgId_mem R X⟩
  d_comp {_ _ _ p q n} h f g := by
    apply Subtype.ext
    refine (truncComplex_d_apply R X rfl _).trans ?_
    refine (dgDifferential_dgComp R f.val g.val h).trans ?_
    refine Eq.trans ?_ (submodule_add_zsmul_val R (truncSubmodule R X (n + 1)) p.negOnePow _ _).symm
    change dgComp R (((dgHomComplex R X X).d p (p + 1)).hom f.val) g.val _ +
        p.negOnePow • dgComp R f.val (((dgHomComplex R X X).d q (q + 1)).hom g.val) _ =
      dgComp R ((((truncComplex R X).d p (p + 1)).hom f).val) g.val _ +
        p.negOnePow • dgComp R f.val ((((truncComplex R X).d q (q + 1)).hom g).val) _
    rw [truncComplex_d_apply R X rfl, truncComplex_d_apply R X rfl]
  comp_assoc hpq hqr h f g k := Subtype.ext (dgComp_assoc R f.val g.val k.val hpq hqr h)
  id_comp g := Subtype.ext (dgId_dgComp R g.val)
  comp_id f := Subtype.ext (dgComp_dgId R f.val)

private noncomputable instance instDGCategoryTruncEndDGObj (X : CochainComplex V ℤ) :
    DGCategory R (TruncEndDGObj X) :=
  (truncEndDGCategoryData R X).toDGCategory

private theorem trunc_dgId_val (X : CochainComplex V ℤ) (x : TruncEndDGObj X) :
    (dgId R x : truncSubmodule R X 0).val = dgId R X := by
  rw [(truncEndDGCategoryData R X).dgId_toDGCategory]
  rfl

private theorem trunc_dgComp_val (X : CochainComplex V ℤ) {p q n : ℤ} {x y z : TruncEndDGObj X}
    (f : DGHom R p x y) (g : DGHom R q y z) (h : p + q = n) :
    (dgComp R f g h : truncSubmodule R X n).val = dgComp R f.val g.val h := by
  rw [(truncEndDGCategoryData R X).dgComp_toDGCategory]
  rfl

private noncomputable def ιTrunc (X : CochainComplex V ℤ) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (TruncEndDGObj X) (EndDGObj X) :=
  EnrichedFunctor.ofDGMap
    (obj := fun _ ↦ ⟨⟩)
    (map := fun n ↦ (truncSubmodule R X n).subtype)
    (map_dgDifferential := fun n f ↦ truncComplex_d_apply R X rfl f)
    (map_dgId := fun x ↦ by
      rw [(endDGCategoryData R X).dgId_toDGCategory]
      exact trunc_dgId_val R X x)
    (map_dgComp := fun f g h ↦ by
      rw [(endDGCategoryData R X).dgComp_toDGCategory]
      exact trunc_dgComp_val R X f g h)

private theorem isIso_subtype_truncSubmodule_of_lt_zero (X : CochainComplex V ℤ)
    {k : ℤ} (hk : k < 0) :
    IsIso (ModuleCat.ofHom (truncSubmodule R X k).subtype) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨Subtype.val_injective, fun x ↦ ?_⟩
  exact ⟨⟨x, by unfold truncSubmodule; simp [hk]⟩, rfl⟩

private theorem isQuasiFullyFaithful_ιTrunc [HasZeroObject V] [HasBinaryBiproducts V]
    (T : HomotopyCategory.Bounded V) (hT : IsPretilting T) :
    (ιTrunc R (HomotopyCategory.Bounded.rep T)).IsQuasiFullyFaithful := by
  let X := HomotopyCategory.Bounded.rep T
  rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
  intro _ _ n
  rw [← quasiIsoAt_iff_isIso_homologyMap]
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  let φ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (.up ℤ)
    (n - 1) n (n + 1)).map ((ιTrunc R X).map ⟨⟩ ⟨⟩)
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hIso1 : IsIso φ.τ₁ := isIso_subtype_truncSubmodule_of_lt_zero R X (by omega)
    have hIso2 : IsIso φ.τ₂ := isIso_subtype_truncSubmodule_of_lt_zero R X hn
    have hMono3 : Mono φ.τ₃ := (ModuleCat.mono_iff_injective φ.τ₃).mpr Subtype.val_injective
    exact (ShortComplex.quasiIso_iff φ).mpr
      (ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' φ inferInstance hIso2 hMono3)
  · have hIso1 : IsIso φ.τ₁ := isIso_subtype_truncSubmodule_of_lt_zero R X (by omega)
    have hEpi1 : Epi φ.τ₁ := inferInstance
    have hMono2 : Mono φ.τ₂ := (ModuleCat.mono_iff_injective φ.τ₂).mpr Subtype.val_injective
    let S₁ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (.up ℤ)
      ((0 : ℤ) - 1) 0 (0 + 1)).obj ((⟨⟩ : TruncEndDGObj X) ⟶[CochainComplex (ModuleCat.{v} R) ℤ] ⟨⟩)
    let S₂ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (.up ℤ)
      ((0 : ℤ) - 1) 0 (0 + 1)).obj
        ((ιTrunc R X).obj ⟨⟩ ⟶[CochainComplex (ModuleCat.{v} R) ℤ] (ιTrunc R X).obj ⟨⟩)
    have hCycIso : IsIso (ShortComplex.cyclesMap φ) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      constructor
      · intro c₁ c₂ hc
        have hci : ShortComplex.cyclesMap φ ≫ S₂.iCycles = S₁.iCycles ≫ φ.τ₂ :=
          ShortComplex.cyclesMap_i φ
        have h1 : S₂.iCycles.hom ((ShortComplex.cyclesMap φ).hom c₁) =
            S₂.iCycles.hom ((ShortComplex.cyclesMap φ).hom c₂) := congrArg _ hc
        have h2 : φ.τ₂.hom (S₁.iCycles.hom c₁) = φ.τ₂.hom (S₁.iCycles.hom c₂) := by
          simpa only [← ModuleCat.comp_apply, hci] using h1
        exact (ModuleCat.mono_iff_injective S₁.iCycles).mp inferInstance
          ((ModuleCat.mono_iff_injective φ.τ₂).mp hMono2 h2)
      · intro c
        let z : DGHom R 0 X X := S₂.iCycles.hom c
        have hz : ((dgHomComplex R X X).d 0 (0 + 1)).hom z = 0 := by
          have hcg := congrArg (fun ψ ↦ ModuleCat.Hom.hom ψ c) S₂.iCycles_g
          simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
            ModuleCat.hom_zero, LinearMap.zero_apply] at hcg
          exact hcg
        let z' : truncSubmodule R X 0 := ⟨z, by unfold truncSubmodule; simpa using hz⟩
        have hz' : S₁.g.hom z' = 0 := Subtype.ext ((truncComplex_d_apply R X rfl z').trans hz)
        let zker : S₁.moduleCatLeftHomologyData.K := ⟨z', hz'⟩
        let c₁ : S₁.cycles := S₁.moduleCatCyclesIso.inv.hom zker
        refine ⟨c₁, ?_⟩
        apply (ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance
        have hi : S₁.iCycles.hom c₁ = z' := by
          have hinv := congrArg (fun ψ ↦ ModuleCat.Hom.hom ψ zker)
            S₁.moduleCatCyclesIso_inv_iCycles
          simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hinv
          exact hinv
        have hnat := congrArg (fun ψ ↦ ModuleCat.Hom.hom ψ c₁) (ShortComplex.cyclesMap_i φ)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat
        exact hnat.trans (by rw [hi]; rfl)
    exact (ShortComplex.quasiIso_iff φ).mpr
      (ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi hCycIso hEpi1)
  · have hSub1 : Subsingleton (((truncComplex R X).sc' (n - 1) n (n + 1)).X₂) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha := a.property; have hb := b.property
      unfold truncSubmodule at ha hb
      have h1 : ¬ n < 0 := by omega
      have h2 : n ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, Submodule.mem_bot] at ha hb
      rw [ha, hb]
    have hZ1 : IsZero (((truncComplex R X).sc' (n - 1) n (n + 1)).homology) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_moduleCat_of_subsingleton R)
    have hEx2 : ((dgHomComplex R X X).sc' (n - 1) n (n + 1)).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      exact pretilting_dgHom_exact R T hT (by omega) z hz
    have hZ2 : IsZero (((dgHomComplex R X X).sc' (n - 1) n (n + 1)).homology) :=
      (ShortComplex.exact_iff_isZero_homology _).mp hEx2
    exact (ShortComplex.quasiIso_iff φ).mpr (isIso_of_isZero_both _ hZ1 hZ2)

section H0End

variable [HasZeroObject V] [HasBinaryBiproducts V]

/-- Submodule of `T ⟶ T` equal to `⊤` in degree `0` and `⊥` in all nonzero degrees. -/
private def degZeroSubmodule (T : HomotopyCategory.Bounded V) (n : ℤ) :
    Submodule R (T ⟶ T) :=
  if n = 0 then ⊤ else ⊥

private noncomputable def h0EndComplex (T : HomotopyCategory.Bounded V) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (degZeroSubmodule R T n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

/-- Single-object type carrying the degree-zero DG algebra `End_{K^b}(T)`. -/
private structure H0EndDGObj (T : HomotopyCategory.Bounded V) where

omit [HasZeroObject V] [HasBinaryBiproducts V] in
private theorem degZeroSubmodule_comp_mem (T : HomotopyCategory.Bounded V)
    {p q n : ℤ} (h : p + q = n)
    {f : T ⟶ T} (hf : f ∈ degZeroSubmodule R T p)
    {g : T ⟶ T} (hg : g ∈ degZeroSubmodule R T q) :
    f ≫ g ∈ degZeroSubmodule R T n := by
  by_cases hn : n = 0
  · unfold degZeroSubmodule
    simp [hn]
  · unfold degZeroSubmodule at hf hg ⊢
    simp only [hn, ↓reduceIte, Submodule.mem_bot]
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by omega
      simp only [hq, ↓reduceIte, Submodule.mem_bot] at hg
      rw [hg, comp_zero]
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hf
      rw [hf, zero_comp]

private noncomputable def h0EndDGCategoryData (T : HomotopyCategory.Bounded V) :
    DGCategoryData R (H0EndDGObj T) where
  hom _ _ := h0EndComplex R T
  comp _ _ _ h :=
    { toFun := fun f ↦
        { toFun := fun g ↦ ⟨f.val ≫ g.val, degZeroSubmodule_comp_mem R T h f.property g.property⟩
          map_add' := fun g₁ g₂ ↦ Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
          map_smul' := fun r g ↦ Subtype.ext (Linear.comp_smul _ _ _ _ _ _) }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun r f ↦ LinearMap.ext fun g ↦ Subtype.ext (Linear.smul_comp _ _ _ _ _ _) }
  id _ := ⟨𝟙 T, by unfold degZeroSubmodule; simp⟩
  d_comp _ _ _ := by
    have h0 : ∀ {a b : ℤ} (x : (h0EndComplex R T).X a), ((h0EndComplex R T).d a b).hom x = 0 :=
      fun _ ↦ rfl
    rw [h0, h0, h0, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  comp_assoc _ _ _ f g k := Subtype.ext (Category.assoc f.val g.val k.val)
  id_comp g := Subtype.ext (Category.id_comp g.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)

private noncomputable instance instDGCategoryH0EndDGObj (T : HomotopyCategory.Bounded V) :
    DGCategory R (H0EndDGObj T) :=
  (h0EndDGCategoryData R T).toDGCategory

omit [HasZeroObject V] [HasBinaryBiproducts V] in
private theorem h0End_dgId_val (T : HomotopyCategory.Bounded V) (x : H0EndDGObj T) :
    (dgId R x : degZeroSubmodule R T 0).val = 𝟙 T := by
  rw [(h0EndDGCategoryData R T).dgId_toDGCategory]
  rfl

omit [HasZeroObject V] [HasBinaryBiproducts V] in
private theorem h0End_dgComp_val (T : HomotopyCategory.Bounded V) {p q n : ℤ}
    {x y z : H0EndDGObj T} (f : DGHom R p x y) (g : DGHom R q y z) (h : p + q = n) :
    (dgComp R f g h : degZeroSubmodule R T n).val = f.val ≫ g.val := by
  rw [(h0EndDGCategoryData R T).dgComp_toDGCategory]
  rfl

private noncomputable def πTruncZero (T : HomotopyCategory.Bounded V) :
    truncSubmodule R (HomotopyCategory.Bounded.rep T) 0 →ₗ[R] degZeroSubmodule R T 0 where
  toFun z :=
    let X := HomotopyCategory.Bounded.rep T
    let e : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ T.obj :=
      eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
    ⟨ObjectProperty.homMk
        (e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
          ((cochainHomLinearEquivDGCycles R X X).symm
            ⟨z.val, truncSubmodule_zero_mem_dgCycles R X z⟩) ≫ e.hom),
      by unfold degZeroSubmodule; simp⟩
  map_add' z₁ z₂ := by
    let X := HomotopyCategory.Bounded.rep T
    let e : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ T.obj :=
      eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
    apply Subtype.ext
    apply InducedCategory.hom_ext
    change e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
        ((cochainHomLinearEquivDGCycles R X X).symm
          ⟨(z₁ + z₂).val, truncSubmodule_zero_mem_dgCycles R X (z₁ + z₂)⟩) ≫ e.hom =
      ((ObjectProperty.homMk (e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
          ((cochainHomLinearEquivDGCycles R X X).symm
            ⟨z₁.val, truncSubmodule_zero_mem_dgCycles R X z₁⟩) ≫ e.hom) : T ⟶ T) +
        ObjectProperty.homMk (e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
          ((cochainHomLinearEquivDGCycles R X X).symm
            ⟨z₂.val, truncSubmodule_zero_mem_dgCycles R X z₂⟩) ≫ e.hom)).hom
    rw [fullSubcat_add_hom, ObjectProperty.homMk_hom, ObjectProperty.homMk_hom,
      ← Preadditive.comp_add, ← Preadditive.add_comp, ← CategoryTheory.Functor.map_add, ← map_add]
    rfl
  map_smul' r z := by
    let X := HomotopyCategory.Bounded.rep T
    let e : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ T.obj :=
      eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
    apply Subtype.ext
    apply InducedCategory.hom_ext
    change e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
        ((cochainHomLinearEquivDGCycles R X X).symm
          ⟨(r • z).val, truncSubmodule_zero_mem_dgCycles R X (r • z)⟩) ≫ e.hom =
      (r • (ObjectProperty.homMk (e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
          ((cochainHomLinearEquivDGCycles R X X).symm
            ⟨z.val, truncSubmodule_zero_mem_dgCycles R X z⟩) ≫ e.hom) : T ⟶ T)).hom
    rw [fullSubcat_smul_hom, ObjectProperty.homMk_hom,
      ← Linear.comp_smul, ← Linear.smul_comp, ← Functor.Linear.map_smul, ← map_smul]
    rfl

private noncomputable def πTruncMap (T : HomotopyCategory.Bounded V) (n : ℤ) :
    DGHom R n (⟨⟩ : TruncEndDGObj (HomotopyCategory.Bounded.rep T)) ⟨⟩ →ₗ[R]
      DGHom R n (⟨⟩ : H0EndDGObj T) ⟨⟩ :=
  if hn : n = 0 then
    hn ▸ πTruncZero R T
  else 0

omit [HasZeroObject V] [HasBinaryBiproducts V] in
private theorem πTruncMap_zero (T : HomotopyCategory.Bounded V)
    {x y : TruncEndDGObj (HomotopyCategory.Bounded.rep T)}
    (z : DGHom R 0 x y) :
    πTruncMap R T 0 z = πTruncZero R T z := by
  simp [πTruncMap]
  rfl

omit [HasZeroObject V] [HasBinaryBiproducts V] in
private theorem πTruncMap_of_ne_zero (T : HomotopyCategory.Bounded V) {n : ℤ} (hn : n ≠ 0)
    {x y : TruncEndDGObj (HomotopyCategory.Bounded.rep T)}
    (z : DGHom R n x y) :
    πTruncMap R T n z = 0 := by
  simp [πTruncMap, hn]

private noncomputable def πTrunc (T : HomotopyCategory.Bounded V) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (TruncEndDGObj (HomotopyCategory.Bounded.rep T)) (H0EndDGObj T) :=
  EnrichedFunctor.ofDGMap
    (obj := fun _ ↦ ⟨⟩)
    (map := fun n ↦ πTruncMap R T n)
    (map_dgDifferential := fun n f ↦ by
      let X := HomotopyCategory.Bounded.rep T
      let e : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ T.obj :=
        eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
      change πTruncMap R T (n + 1) _ = 0
      by_cases h0 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn
        let d0 : truncSubmodule R X 0 := dgDifferential R (-1) f
        change πTruncMap R T 0 (d0 : DGHom R 0 _ _) = 0
        rw [πTruncMap_zero]
        apply Subtype.ext
        apply InducedCategory.hom_ext
        have hq : (HomotopyCategory.quotient V (.up ℤ)).map
            ((cochainHomLinearEquivDGCycles R X X).symm
              ⟨d0.val, truncSubmodule_zero_mem_dgCycles R X d0⟩) = 0 := by
          rw [HomotopyCategory.quotient_map_eq_zero_iff]
          rw [← cochainHomLinearEquivDGCycles_sub_mem_dgBoundaries_iff R]
          simp only [map_zero, Submodule.coe_zero, sub_zero, LinearEquiv.apply_symm_apply]
          rw [mem_dgBoundaries]
          exact ⟨f.val, (truncComplex_d_apply R X rfl f).symm⟩
        change e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
          ((cochainHomLinearEquivDGCycles R X X).symm
            ⟨d0.val, truncSubmodule_zero_mem_dgCycles R X d0⟩) ≫ e.hom = (0 : T ⟶ T).hom
        rw [hq, zero_comp, comp_zero, fullSubcat_zero_hom]
      · exact πTruncMap_of_ne_zero R T h0 _)
    (map_dgId := fun x ↦ by
      let X := HomotopyCategory.Bounded.rep T
      let e : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ T.obj :=
        eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
      rw [πTruncMap_zero]
      apply Subtype.ext
      rw [h0End_dgId_val]
      apply InducedCategory.hom_ext
      let id0 : truncSubmodule R X 0 := dgId R x
      have hidVal : id0.val = dgId R X := trunc_dgId_val R X x
      have hid : (cochainHomLinearEquivDGCycles R X X).symm
          ⟨id0.val, truncSubmodule_zero_mem_dgCycles R X id0⟩ = 𝟙 X := by
        apply (cochainHomLinearEquivDGCycles R X X).injective
        apply Subtype.ext
        rw [LinearEquiv.apply_symm_apply, hidVal]
        exact (cochainHomLinearEquivDGCycles_id R X).symm
      change e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
        ((cochainHomLinearEquivDGCycles R X X).symm
          ⟨id0.val, truncSubmodule_zero_mem_dgCycles R X id0⟩) ≫ e.hom = 𝟙 T.obj
      rw [hid, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id])
    (map_dgComp := fun {_ _ _ p q n} f g h ↦ by
      let X := HomotopyCategory.Bounded.rep T
      let e : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ T.obj :=
        eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
      by_cases hn : n = 0
      · subst hn
        by_cases hp : p = 0
        · have hq : q = 0 := by omega
          subst hp; subst hq
          apply Subtype.ext
          rw [h0End_dgComp_val, πTruncMap_zero, πTruncMap_zero, πTruncMap_zero]
          apply InducedCategory.hom_ext
          let fg : truncSubmodule R X 0 := dgComp R f g h
          change e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
              ((cochainHomLinearEquivDGCycles R X X).symm
                ⟨fg.val, truncSubmodule_zero_mem_dgCycles R X fg⟩) ≫ e.hom =
            (e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map _ ≫ e.hom) ≫
              (e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map _ ≫ e.hom)
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp_assoc]
          congr 3
          apply (cochainHomLinearEquivDGCycles R X X).injective
          apply Subtype.ext
          rw [LinearEquiv.apply_symm_apply, cochainHomLinearEquivDGCycles_apply_coe,
            ← dgCompZero_ofHom, ← cochainHomLinearEquivDGCycles_apply_coe,
            ← cochainHomLinearEquivDGCycles_apply_coe,
            LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
            show fg.val = dgComp R f.val g.val h from trunc_dgComp_val R X f g h]
          exact (dgCompZero_def R f.val g.val).symm
        · have hq : q ≠ 0 := by omega
          rw [πTruncMap_of_ne_zero R T hp, πTruncMap_of_ne_zero R T hq, zero_dgComp]
          by_cases hpg : 0 < p
          · have hf0 : f.val = 0 := by
              have hmem := f.property
              unfold truncSubmodule at hmem
              have h1 : ¬ p < 0 := by omega
              simpa only [h1, hp, ↓reduceIte, Submodule.mem_bot] using hmem
            have hcomp0 : dgComp R f g h = 0 := by
              apply Subtype.ext
              rw [trunc_dgComp_val, hf0, zero_dgComp]
              rfl
            rw [hcomp0, map_zero]
          · have hqg : 0 < q := by omega
            have hg0 : g.val = 0 := by
              have hmem := g.property
              unfold truncSubmodule at hmem
              have h1 : ¬ q < 0 := by omega
              simpa only [h1, hq, ↓reduceIte, Submodule.mem_bot] using hmem
            have hcomp0 : dgComp R f g h = 0 := by
              apply Subtype.ext
              rw [trunc_dgComp_val, hg0, dgComp_zero]
              rfl
            rw [hcomp0, map_zero]
      · rw [πTruncMap_of_ne_zero R T hn]
        by_cases hp : p = 0
        · have hq : q ≠ 0 := by omega
          rw [πTruncMap_of_ne_zero R T hq, dgComp_zero]
        · rw [πTruncMap_of_ne_zero R T hp, zero_dgComp])

private theorem isQuasiFullyFaithful_πTrunc (T : HomotopyCategory.Bounded V)
    (hT : IsPretilting T) : (πTrunc R T).IsQuasiFullyFaithful := by
  let X := HomotopyCategory.Bounded.rep T
  let e : (HomotopyCategory.quotient V (.up ℤ)).obj X ≅ T.obj :=
    eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)
  rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
  intro _ _ n
  rw [← quasiIsoAt_iff_isIso_homologyMap]
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  let φ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (.up ℤ)
    (n - 1) n (n + 1)).map ((πTrunc R T).map ⟨⟩ ⟨⟩)
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hEx1 : ((truncComplex R X).sc' (n - 1) n (n + 1)).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      have hz' : ((dgHomComplex R X X).d n (n + 1)).hom z.val = 0 :=
        (truncComplex_d_apply R X rfl z).symm.trans (congrArg Subtype.val hz)
      obtain ⟨h, hh⟩ := pretilting_dgHom_exact R T hT (by omega) z.val hz'
      refine ⟨⟨h, by unfold truncSubmodule; simp [show n - 1 < 0 by omega]⟩, ?_⟩
      apply Subtype.ext
      exact (truncComplex_d_apply R X (by omega) _).trans hh
    have hZ1 : IsZero (((truncComplex R X).sc' (n - 1) n (n + 1)).homology) :=
      (ShortComplex.exact_iff_isZero_homology _).mp hEx1
    have hSub2 : Subsingleton (((h0EndComplex R T).sc' (n - 1) n (n + 1)).X₂) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha := a.property; have hb := b.property
      unfold degZeroSubmodule at ha hb
      have hne : n ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Submodule.mem_bot] at ha hb
      rw [ha, hb]
    have hZ2 : IsZero (((h0EndComplex R T).sc' (n - 1) n (n + 1)).homology) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_moduleCat_of_subsingleton R)
    exact (ShortComplex.quasiIso_iff φ).mpr (isIso_of_isZero_both _ hZ1 hZ2)
  · have hg1 : ((truncComplex R X).sc' ((0 : ℤ) - 1) 0 (0 + 1)).g = 0 := by
      ext z
      apply Subtype.ext
      have hmem := (((truncComplex R X).d 0 (0 + 1)).hom z).property
      unfold truncSubmodule at hmem
      simp only [show ¬ ((0 : ℤ) + 1) < 0 by omega, show ((0 : ℤ) + 1) ≠ 0 by omega,
        ↓reduceIte, Submodule.mem_bot] at hmem
      exact hmem
    rw [ShortComplex.quasiIso_iff_of_zeros' φ hg1 rfl rfl]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      have hz0 : (πTruncZero R T z).val.hom = 0 := by
        have h1 : (πTruncMap R T 0 z).val = 0 := congrArg Subtype.val hz
        rw [πTruncMap_zero] at h1
        exact congrArg InducedCategory.Hom.hom h1
      have hcyc : z.val ∈ dgCycles R X X := truncSubmodule_zero_mem_dgCycles R X z
      have hmap0 : (HomotopyCategory.quotient V (.up ℤ)).map
          ((cochainHomLinearEquivDGCycles R X X).symm ⟨z.val, hcyc⟩) = 0 := by
        change e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map
          ((cochainHomLinearEquivDGCycles R X X).symm ⟨z.val, hcyc⟩) ≫ e.hom = 0 at hz0
        exact (cancel_epi e.inv).mp ((cancel_mono e.hom).mp (by simpa [Category.assoc] using hz0))
      have hH := (HomotopyCategory.quotient_map_eq_zero_iff _).mp hmap0
      have hbd := (cochainHomLinearEquivDGCycles_sub_mem_dgBoundaries_iff R _ 0).mpr hH
      simp only [map_zero, Submodule.coe_zero, sub_zero, LinearEquiv.apply_symm_apply] at hbd
      obtain ⟨h, hh⟩ := (mem_dgBoundaries R).mp hbd
      refine ⟨⟨h, by unfold truncSubmodule; simp⟩, ?_⟩
      apply Subtype.ext
      exact (truncComplex_d_apply R X (by omega) _).trans hh
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨u, hu⟩ := (HomotopyCategory.quotient V (.up ℤ)).map_surjective
        (e.hom ≫ y.val.hom ≫ e.inv)
      let zcyc := cochainHomLinearEquivDGCycles R X X u
      have hzmem : zcyc.val ∈ truncSubmodule R X 0 := by
        unfold truncSubmodule
        simpa only [lt_irrefl, ↓reduceIte, LinearMap.mem_ker] using
            (mem_dgCycles R).mp zcyc.property
      let z0 : DGHom R 0 (⟨⟩ : TruncEndDGObj X) ⟨⟩ := ⟨zcyc.val, hzmem⟩
      refine ⟨z0, ?_⟩
      change πTruncMap R T 0 z0 = y
      rw [πTruncMap_zero]
      apply Subtype.ext
      apply InducedCategory.hom_ext
      simp only [πTruncZero, LinearMap.coe_mk, AddHom.coe_mk, ObjectProperty.homMk_hom]
      have hsymm : (cochainHomLinearEquivDGCycles R X X).symm ⟨zcyc.val, zcyc.property⟩ = u :=
        (cochainHomLinearEquivDGCycles R X X).symm_apply_apply u
      change e.inv ≫ (HomotopyCategory.quotient V (.up ℤ)).map _ ≫ e.hom = y.val.hom
      rw [hsymm, hu]
      simp
  · have hSub1 : Subsingleton (((truncComplex R X).sc' (n - 1) n (n + 1)).X₂) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha := a.property; have hb := b.property
      unfold truncSubmodule at ha hb
      have h1 : ¬ n < 0 := by omega
      have h2 : n ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, Submodule.mem_bot] at ha hb
      rw [ha, hb]
    have hSub2 : Subsingleton (((h0EndComplex R T).sc' (n - 1) n (n + 1)).X₂) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha := a.property; have hb := b.property
      unfold degZeroSubmodule at ha hb
      have h2 : n ≠ 0 := by omega
      simp only [h2, ↓reduceIte, Submodule.mem_bot] at ha hb
      rw [ha, hb]
    have hZ1 : IsZero (((truncComplex R X).sc' (n - 1) n (n + 1)).homology) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_moduleCat_of_subsingleton R)
    have hZ2 : IsZero (((h0EndComplex R T).sc' (n - 1) n (n + 1)).homology) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_moduleCat_of_subsingleton R)
    exact (ShortComplex.quasiIso_iff φ).mpr (isIso_of_isZero_both _ hZ1 hZ2)

end H0End

end OneObjectDG

/-! ### 3. Regular Complex Realization `H⁰(End T) ⟶ Ch(proj-(End T)ᵐᵒᵖ)` -/

section RegularRealization

variable (R : Type v) [CommRing R]
variable {B : Type v} [Ring B] [Algebra R B]

private noncomputable def jAZero
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    degZeroSubmodule R T 0 →ₗ[R]
      DGHom R 0
        ((CochainComplex.singleFunctor (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory 0).obj
          (finiteProjectiveRegularObj (End T)ᵐᵒᵖ))
        ((CochainComplex.singleFunctor (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory 0).obj
          (finiteProjectiveRegularObj (End T)ᵐᵒᵖ)) where
  toFun f :=
    (Cochain.ofHom
      ((CochainComplex.singleFunctor (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory 0).map
        (ObjectProperty.homMk
          (ModuleCat.ofHom (LinearMap.mulRight (End T)ᵐᵒᵖ (MulOpposite.op (End.of f.val)))))) :
      ModuleCat.of R _)
  map_add' f g := by
    have hmul :
        LinearMap.mulRight (End T)ᵐᵒᵖ (MulOpposite.op (End.of (f + g).val)) =
          LinearMap.mulRight (End T)ᵐᵒᵖ (MulOpposite.op (End.of f.val)) +
            LinearMap.mulRight (End T)ᵐᵒᵖ (MulOpposite.op (End.of g.val)) := by
      refine LinearMap.ext fun x ↦ ?_
      simp [LinearMap.mulRight_apply, mul_add]
    change Cochain.ofHom _ = Cochain.ofHom _ + Cochain.ofHom _
    rw [← Cochain.ofHom_add, ← Functor.map_add]
    congr 1
    apply congrArg (CochainComplex.singleFunctor _ 0).map
    apply InducedCategory.hom_ext
    rw [fullSubcat_add_hom]
    apply ModuleCat.hom_ext
    rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom, ObjectProperty.homMk_hom,
      ModuleCat.hom_add]
    exact hmul
  map_smul' r f := by
    change Cochain.ofHom _ = r • Cochain.ofHom _
    rw [← Cochain.ofHom_smul, ← Functor.Linear.map_smul]
    congr 1
    apply congrArg (CochainComplex.singleFunctor _ 0).map
    apply InducedCategory.hom_ext
    rw [fullSubcat_smul_hom]
    apply ModuleCat.hom_ext
    rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom, ModuleCat.hom_smul]
    refine LinearMap.ext fun (x : (End T)ᵐᵒᵖ) ↦ ?_
    change x * MulOpposite.op (End.of (r • f).val) =
      (algebraMap R (End T)ᵐᵒᵖ r) * (x * MulOpposite.op (End.of f.val))
    rw [← mul_assoc, Algebra.commutes, mul_assoc, ← Algebra.smul_def]
    rfl

private noncomputable def jAMap
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) (n : ℤ) :
    DGHom R n (⟨⟩ : H0EndDGObj T) ⟨⟩ →ₗ[R]
      DGHom R n
        ((CochainComplex.singleFunctor (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory 0).obj
          (finiteProjectiveRegularObj (End T)ᵐᵒᵖ))
        ((CochainComplex.singleFunctor (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory 0).obj
          (finiteProjectiveRegularObj (End T)ᵐᵒᵖ)) :=
  if hn : n = 0 then hn ▸ jAZero R T else 0

private theorem jAMap_zero
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    {x y : H0EndDGObj T} (f : DGHom R 0 x y) :
    jAMap R T 0 f = jAZero R T f := by
  simp [jAMap]
  rfl

private theorem jAMap_of_ne_zero
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    {n : ℤ} (hn : n ≠ 0) {x y : H0EndDGObj T} (f : DGHom R n x y) :
    jAMap R T n f = 0 := by
  simp [jAMap, hn]

private theorem jA_map_dgDifferential
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    {x y : H0EndDGObj T} (n : ℤ) (f : DGHom R n x y) :
    jAMap R T (n + 1) (dgDifferential R n f) = dgDifferential R n (jAMap R T n f) := by
  have hlhs : jAMap R T (n + 1) (dgDifferential R n f) = 0 := by
    change jAMap R T (n + 1) 0 = 0
    exact map_zero _
  rw [hlhs]
  by_cases hn : n = 0
  · subst hn
    rw [jAMap_zero, dgDifferential_linearHomComplex]
    exact (δ_ofHom _).symm
  · rw [jAMap_of_ne_zero R T hn, map_zero]

private theorem jA_map_dgId
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (x : H0EndDGObj T) :
    jAMap R T 0 (dgId R x) =
      dgId R ((CochainComplex.singleFunctor
        (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory 0).obj
        (finiteProjectiveRegularObj (End T)ᵐᵒᵖ)) := by
  let A' := (End T)ᵐᵒᵖ
  let V_A := (finiteProjectiveModules A').FullSubcategory
  let Y := (CochainComplex.singleFunctor V_A 0).obj (finiteProjectiveRegularObj A')
  rw [jAMap_zero, dgId_linearHomComplex]
  let id0 : degZeroSubmodule R T 0 := dgId R x
  have h1 : LinearMap.mulRight A' (MulOpposite.op (End.of id0.val)) = LinearMap.id := by
    rw [show id0.val = 𝟙 T from h0End_dgId_val R T x]
    refine LinearMap.ext fun a ↦ ?_
    simp
  change Cochain.ofHom ((CochainComplex.singleFunctor V_A 0).map
      (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight A'
        (MulOpposite.op (End.of id0.val)))))) =
    Cochain.ofHom (𝟙 Y)
  rw [← CategoryTheory.Functor.map_id]
  congr 1
  apply congrArg (CochainComplex.singleFunctor V_A 0).map
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  exact h1

private theorem jA_map_dgComp
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    {x y z : H0EndDGObj T} {p q n : ℤ} (f : DGHom R p x y) (g : DGHom R q y z) (h : p + q = n) :
    jAMap R T n (dgComp R f g h) = dgComp R (jAMap R T p f) (jAMap R T q g) h := by
  let A' := (End T)ᵐᵒᵖ
  let V_A := (finiteProjectiveModules A').FullSubcategory
  by_cases hn : n = 0
  · subst hn
    by_cases hp : p = 0
    · have hq : q = 0 := by omega
      subst hp; subst hq
      rw [jAMap_zero, jAMap_zero, jAMap_zero,
        dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
      let fg : degZeroSubmodule R T 0 := dgComp R f g h
      let φf : finiteProjectiveRegularObj A' ⟶ finiteProjectiveRegularObj A' :=
        ObjectProperty.homMk
          (ModuleCat.ofHom (LinearMap.mulRight A' (MulOpposite.op (End.of f.val))))
      let φg : finiteProjectiveRegularObj A' ⟶ finiteProjectiveRegularObj A' :=
        ObjectProperty.homMk
          (ModuleCat.ofHom (LinearMap.mulRight A' (MulOpposite.op (End.of g.val))))
      let φfg : finiteProjectiveRegularObj A' ⟶ finiteProjectiveRegularObj A' :=
        ObjectProperty.homMk
          (ModuleCat.ofHom (LinearMap.mulRight A' (MulOpposite.op (End.of fg.val))))
      have hφ : φfg = φf ≫ φg := by
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun (a : A') ↦ ?_
        change a * MulOpposite.op (End.of fg.val) =
          (a * MulOpposite.op (End.of f.val)) * MulOpposite.op (End.of g.val)
        rw [show fg.val = f.val ≫ g.val from h0End_dgComp_val R T f g h, mul_assoc]
        rfl
      have hL : jAZero R T fg =
          (Cochain.ofHom ((CochainComplex.singleFunctor V_A 0).map φfg) : Cochain _ _ 0) := rfl
      have hRf : jAZero R T f =
          (Cochain.ofHom ((CochainComplex.singleFunctor V_A 0).map φf) : Cochain _ _ 0) := rfl
      have hRg : jAZero R T g =
          (Cochain.ofHom ((CochainComplex.singleFunctor V_A 0).map φg) : Cochain _ _ 0) := rfl
      change jAZero R T fg = Cochain.comp (jAZero R T f) (jAZero R T g) h
      rw [hL, hRf, hRg, ← Cochain.ofHom_comp, ← CategoryTheory.Functor.map_comp, hφ]
    · have hq : q ≠ 0 := by omega
      rw [jAMap_of_ne_zero R T hp, jAMap_of_ne_zero R T hq, zero_dgComp]
      have hf0 : f.val = 0 := by
        have hmem := f.property
        unfold degZeroSubmodule at hmem
        simpa only [hp, ↓reduceIte, Submodule.mem_bot] using hmem
      have hcomp0 : dgComp R f g h = 0 := by
        apply Subtype.ext
        rw [h0End_dgComp_val, hf0, zero_comp]
        rfl
      exact (congrArg (jAMap R T 0) hcomp0).trans (map_zero (jAMap R T 0))
  · rw [jAMap_of_ne_zero R T hn]
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by omega
      rw [jAMap_of_ne_zero R T hq, dgComp_zero]
    · rw [jAMap_of_ne_zero R T hp, zero_dgComp]

private noncomputable def jA
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (H0EndDGObj T)
      (CochainComplex (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory ℤ) :=
  EnrichedFunctor.ofDGMap
    (obj := fun _ ↦
      (CochainComplex.singleFunctor (finiteProjectiveModules (End T)ᵐᵒᵖ).FullSubcategory 0).obj
        (finiteProjectiveRegularObj (End T)ᵐᵒᵖ))
    (map := fun n ↦ jAMap R T n)
    (map_dgDifferential := fun n f ↦ jA_map_dgDifferential R T n f)
    (map_dgId := fun x ↦ jA_map_dgId R T x)
    (map_dgComp := fun f g h ↦ jA_map_dgComp R T f g h)

private theorem isQuasiFullyFaithful_jA
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    (jA R T).IsQuasiFullyFaithful := by
  let A' := (End T)ᵐᵒᵖ
  let V_A := (finiteProjectiveModules A').FullSubcategory
  let P_A : V_A := finiteProjectiveRegularObj A'
  let Y : CochainComplex V_A ℤ := (CochainComplex.singleFunctor V_A 0).obj P_A
  refine EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ ?_
  have hcomp : ∀ n : ℤ, IsIso (((jA R T).map ⟨⟩ ⟨⟩).f n) := fun n ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    by_cases hn : n = 0
    · subst hn
      let e0 : Y.X 0 ≅ P_A := HomologicalComplex.singleObjXSelf (.up ℤ) 0 P_A
      let inv0 : DGHom R 0 ((jA R T).obj ⟨⟩) ((jA R T).obj ⟨⟩) →
          DGHom R 0 (⟨⟩ : H0EndDGObj T) ⟨⟩ := fun c ↦
        let u : P_A ⟶ P_A := e0.inv ≫ (c : Cochain Y Y 0).v 0 0 (add_zero 0) ≫ e0.hom
        let a : A' := u.hom.hom (1 : A')
        ⟨a.unop.asHom, by unfold degZeroSubmodule; simp⟩
      refine Function.bijective_iff_has_inverse.mpr ⟨inv0, ?_, ?_⟩
      · intro f
        change inv0 (jAMap R T 0 f) = f
        rw [jAMap_zero]
        apply Subtype.ext
        have hv : ((jAZero R T f : Cochain Y Y 0).v 0 0 (add_zero 0)) =
            ((CochainComplex.singleFunctor V_A 0).map
              (ObjectProperty.homMk
                (ModuleCat.ofHom (LinearMap.mulRight A' (MulOpposite.op (End.of f.val)))))).f 0 :=
          Cochain.ofHom_v _ 0
        have he : e0.inv ≫ ((jAZero R T f : Cochain Y Y 0).v 0 0 (add_zero 0)) ≫ e0.hom =
            ObjectProperty.homMk
              (ModuleCat.ofHom (LinearMap.mulRight A' (MulOpposite.op (End.of f.val)))) := by
          rw [hv, HomologicalComplex.single_map_f_self]
          change e0.inv ≫ (e0.hom ≫ _ ≫ e0.inv) ≫ e0.hom = _
          simp
          rfl
        change ((e0.inv ≫ (jAZero R T f : Cochain Y Y 0).v 0 0 (add_zero 0) ≫ e0.hom).hom.hom
          (1 : A')).unop.asHom = f.val
        rw [he]
        change (MulOpposite.unop ((1 : A') * MulOpposite.op (End.of f.val))).asHom = f.val
        simp
      · intro c
        change jAMap R T 0 (inv0 c) = c
        rw [jAMap_zero]
        apply Cochain.ext
        intro p q hpq
        by_cases hp : p = 0
        · subst hp
          have hq : q = 0 := by omega
          subst hq
          let u : P_A ⟶ P_A := e0.inv ≫ (c : Cochain Y Y 0).v 0 0 (add_zero 0) ≫ e0.hom
          let a : A' := u.hom.hom (1 : A')
          have hu : ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight A' a)) = u := by
            apply InducedCategory.hom_ext
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun (x : A') ↦ ?_
            have hsmul : u.hom.hom (x • (1 : A')) = x • u.hom.hom (1 : A') :=
              u.hom.hom.map_smul x (1 : A')
            change x * a = u.hom.hom x
            rw [show x * a = x • u.hom.hom (1 : A') from rfl, ← hsmul, smul_eq_mul, mul_one]
          change (Cochain.ofHom ((CochainComplex.singleFunctor V_A 0).map
            (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight A' a))))).v 0 0 hpq =
            (c : Cochain Y Y 0).v 0 0 hpq
          rw [Cochain.ofHom_v, hu, HomologicalComplex.single_map_f_self]
          let v : Y.X 0 ⟶ Y.X 0 := (c : Cochain Y Y 0).v 0 0 (add_zero 0)
          change e0.hom ≫ (e0.inv ≫ v ≫ e0.hom) ≫ e0.inv = v
          simp
        · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P_A p hp).eq_of_src _ _
    · have hSub1 : Subsingleton (DGHom R n (⟨⟩ : H0EndDGObj T) ⟨⟩) := by
        refine ⟨fun a b ↦ Subtype.ext ?_⟩
        have ha := a.property; have hb := b.property
        unfold degZeroSubmodule at ha hb
        simp only [hn, ↓reduceIte, Submodule.mem_bot] at ha hb
        rw [ha, hb]
      have hSub2 : Subsingleton (DGHom R n ((jA R T).obj ⟨⟩) ((jA R T).obj ⟨⟩)) := by
        refine ⟨fun c₁ c₂ ↦ Cochain.ext _ _ fun p q hpq ↦ ?_⟩
        by_cases hp : p = 0
        · have hq : q ≠ 0 := by omega
          exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P_A q hq).eq_of_tgt _ _
        · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P_A p hp).eq_of_src _ _
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end RegularRealization

/-! ### 4. Same-Universe Rickard–Keller Tilting Equivalence -/

section SameUniverse

private noncomputable def derivedMoritaEquivalence_of_tilting_sameUniv
    (R : Type v) [CommRing R] {B : Type v} [Ring B] [Algebra R B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) :
    DerivedMoritaEquivalence R (End T)ᵐᵒᵖ B := by
  let A' := (End T)ᵐᵒᵖ
  let V_A := (finiteProjectiveModules A').FullSubcategory
  let V_B := (finiteProjectiveModules B).FullSubcategory
  let X := HomotopyCategory.Bounded.rep T
  let G_A := (πTrunc R T).comp (CochainComplex (ModuleCat.{v} R) ℤ) (jA R T)
  let G_B := (ιTrunc R X).comp (CochainComplex (ModuleCat.{v} R) ℤ) (incB R X)
  have hG_A_bdd : ∀ U : TruncEndDGObj X, CochainComplex.bounded V_A (G_A.obj U) := fun _ ↦
    (CochainComplex.bounded_iff V_A _).mpr ⟨0, 0,
      inferInstanceAs (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor V_A 0).obj
        (finiteProjectiveRegularObj A')) 0),
      inferInstanceAs (CochainComplex.IsStrictlyLE ((CochainComplex.singleFunctor V_A 0).obj
        (finiteProjectiveRegularObj A')) 0)⟩
  have hG_B_bdd : ∀ U : TruncEndDGObj X, CochainComplex.bounded V_B (G_B.obj U) := fun _ ↦
    HomotopyCategory.Bounded.bounded_rep T
  have hG_A_qff : G_A.IsQuasiFullyFaithful :=
    (isQuasiFullyFaithful_πTrunc R T hT.isPretilting).comp (isQuasiFullyFaithful_jA R T)
  have hG_B_qff : G_B.IsQuasiFullyFaithful :=
    (isQuasiFullyFaithful_ιTrunc R T hT.isPretilting).comp (isQuasiFullyFaithful_incB R X)
  let F_A := totBoundedFunctor R V_A G_A hG_A_bdd
  let F_B := totBoundedFunctor R V_B G_B hG_B_bdd
  have _ : F_A.Full := full_totBoundedFunctor_of_isQuasiFullyFaithful R V_A G_A hG_A_bdd hG_A_qff
  have _ : F_A.Faithful :=
    faithful_totBoundedFunctor_of_isQuasiFullyFaithful R V_A G_A hG_A_bdd hG_A_qff
  have _ : F_B.Full := full_totBoundedFunctor_of_isQuasiFullyFaithful R V_B G_B hG_B_bdd hG_B_qff
  have _ : F_B.Faithful :=
    faithful_totBoundedFunctor_of_isQuasiFullyFaithful R V_B G_B hG_B_bdd hG_B_qff
  let g : (DGTwistedObject.oneSided R (TruncEndDGObj X)).FullSubcategory :=
    oneSidedEmb R (TruncEndDGObj X) ⟨⟩
  let e_A : F_A.obj g ≅ boundedProjectiveRegularGenerator A' :=
    totBoundedFunctorEmbIso R V_A G_A hG_A_bdd ⟨⟩ ≪≫
      (HomotopyCategory.Bounded.fullyFaithfulι V_A).preimageIso
        ((HomotopyCategory.Bounded.singleFunctorCompιIso V_A 0).app
          (finiteProjectiveRegularObj A')).symm
  let e_B : F_B.obj g ≅ T :=
    totBoundedFunctorEmbIso R V_B G_B hG_B_bdd ⟨⟩ ≪≫
      eqToIso (ObjectProperty.FullSubcategory.ext (HomotopyCategory.Bounded.quotient_obj_rep T))
  have hg_A : (ObjectProperty.singleton (F_A.obj g)).IsClassicalTriangulatedGenerator :=
    ((isTilting_iff_of_iso e_A).mpr (isTilting_boundedProjectiveRegularGenerator A')).generates
  have hg_B : (ObjectProperty.singleton (F_B.obj g)).IsClassicalTriangulatedGenerator :=
    ((isTilting_iff_of_iso e_B).mpr hT).generates
  let res := karoubiSpanEquivalence R F_A F_B g hg_A hg_B
  exact
    { eqv := res.1
      commShift := res.2.1
      isTriangulated := res.2.2.1
      linear := res.2.2.2 }

end SameUniverse

/-! ### 5. Universe Reduction and Main Theorem -/

section UniverseReduction

private theorem isTilting_equivalence_functor_obj_aux
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    {G : C} (hG : IsTilting G) : IsTilting (e.functor.obj G) := by
  have : (ObjectProperty.singleton G).Nonempty := ⟨G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have : (ObjectProperty.singleton (e.functor.obj G)).Nonempty :=
    ⟨e.functor.obj G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  refine (isTilting_iff _).mpr ⟨(isPretilting_map_iff e.functor G).mpr hG.isPretilting, ?_⟩
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  let P : ObjectProperty C :=
    (ObjectProperty.singleton (e.functor.obj G)).triangEnvelope.inverseImage e.functor
  have : P.IsStableUnderRetracts := ⟨fun r hY ↦
    (ObjectProperty.singleton (e.functor.obj G)).triangEnvelope.prop_of_retract
      (r.map e.functor) hY⟩
  have hTop : (⊤ : ObjectProperty C) ≤ P := by
    have hGen := hG.generates
    rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
    rw [← hGen, ObjectProperty.triangEnvelope_le_iff]
    intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    exact (ObjectProperty.singleton (e.functor.obj G)).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  exact fun Y _ ↦ (ObjectProperty.singleton (e.functor.obj G)).triangEnvelope.prop_of_iso
    (e.counitIso.app Y) (hTop (e.inverse.obj Y) trivial)

private theorem smul_eq_smul_bounded
    {R₁ : Type*} [CommRing R₁] {R₂ : Type*} [CommRing R₂]
    {S : Type v} [Ring S] [Algebra R₁ S] [Algebra R₂ S]
    {X Y : HomotopyCategory.Bounded (finiteProjectiveModules S).FullSubcategory}
    (r₁ : R₁) (r₂ : R₂)
    (hMap : algebraMap R₁ S r₁ = algebraMap R₂ S r₂) (f : X ⟶ Y) :
    r₁ • f = r₂ • f := by
  let eX := eqToIso (HomotopyCategory.Bounded.quotient_obj_rep X)
  let eY := eqToIso (HomotopyCategory.Bounded.quotient_obj_rep Y)
  obtain ⟨u, hu⟩ := (HomotopyCategory.quotient _ (.up ℤ)).map_surjective
    (eX.hom ≫ f.hom ≫ eY.inv)
  have hf : f.hom = eX.inv ≫ (HomotopyCategory.quotient _ (.up ℤ)).map u ≫ eY.hom := by
    rw [hu]
    simp
  apply InducedCategory.hom_ext
  have hL : (HomotopyCategory.Bounded.ι _).map (r₁ • f) =
      r₁ • (HomotopyCategory.Bounded.ι _).map f :=
    Functor.Linear.map_smul (R := R₁) f r₁
  have hR : (HomotopyCategory.Bounded.ι _).map (r₂ • f) =
      r₂ • (HomotopyCategory.Bounded.ι _).map f :=
    Functor.Linear.map_smul (R := R₂) f r₂
  change (HomotopyCategory.Bounded.ι _).map (r₁ • f) =
    (HomotopyCategory.Bounded.ι _).map (r₂ • f)
  rw [hL, hR]
  change r₁ • f.hom = r₂ • f.hom
  rw [hf, ← Linear.comp_smul, ← Linear.smul_comp, ← Linear.comp_smul, ← Linear.smul_comp]
  congr 2
  have h1 : r₁ • (HomotopyCategory.quotient _ (.up ℤ)).map u =
      (HomotopyCategory.quotient _ (.up ℤ)).map (r₁ • u) :=
    (Functor.Linear.map_smul (R := R₁) u r₁).symm
  have h2 : r₂ • (HomotopyCategory.quotient _ (.up ℤ)).map u =
      (HomotopyCategory.quotient _ (.up ℤ)).map (r₂ • u) :=
    (Functor.Linear.map_smul (R := R₂) u r₂).symm
  rw [h1, h2]
  congr 1
  ext n x
  change (algebraMap R₁ S r₁) • (u.f n).hom.hom x =
    (algebraMap R₂ S r₂) • (u.f n).hom.hom x
  rw [hMap]

private noncomputable def derivedMoritaEquivalence_of_tilting_general
    (R : Type w) [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    DerivedMoritaEquivalence R A B := by
  let R' := ULift.{u', w} R
  let B' := ULift.{w, u'} B
  let eB : DerivedMoritaEquivalence R B B' :=
    DerivedMoritaEquivalence.ofAlgEquiv (ULift.algEquiv (R := R) (A := B)).symm
  let T' : HomotopyCategory.Bounded (finiteProjectiveModules B').FullSubcategory :=
    eB.eqv.functor.obj T
  have hT' : IsTilting T' := isTilting_equivalence_functor_obj_aux eB.eqv hT
  let eEnd : (End T)ᵐᵒᵖ ≃ₐ[R] (End T')ᵐᵒᵖ :=
    AlgEquiv.op (AlgEquiv.ofBijective (eB.eqv.functor.mapEndAlgHom R T)
      ((eB.eqv.functor.mapEndAlgHom_bijective_iff R T).mpr
        ⟨eB.eqv.functor.map_injective, eB.eqv.functor.map_surjective⟩))
  let _ : Algebra R' B' := ULift.algebra' R B'
  let E' : DerivedMoritaEquivalence R' (End T')ᵐᵒᵖ B' :=
    derivedMoritaEquivalence_of_tilting_sameUniv R' T' hT'
  have hMapB' : ∀ r : R, algebraMap R' B' (ULift.up r) = algebraMap R B' r := fun _ ↦ rfl
  have hMapA' : ∀ r : R,
      algebraMap R' (End T')ᵐᵒᵖ (ULift.up r) = algebraMap R (End T')ᵐᵒᵖ r := fun r ↦ by
    apply MulOpposite.unop_injective
    apply End.ext
    exact smul_eq_smul_bounded (ULift.up.{u'} r) r (hMapB' r) (𝟙 T')
  let E_R : DerivedMoritaEquivalence R (End T')ᵐᵒᵖ B' :=
    { eqv := E'.eqv
      commShift := E'.commShift
      isTriangulated := E'.isTriangulated
      linear :=
        { map_smul := fun f r ↦ by
            rw [← smul_eq_smul_bounded (ULift.up.{u'} r) r (hMapA' r) f,
              ← smul_eq_smul_bounded (ULift.up.{u'} r) r (hMapB' r) (E'.eqv.functor.map f)]
            exact E'.linear.map_smul f (ULift.up r) } }
  exact (DerivedMoritaEquivalence.ofAlgEquiv (φ.trans eEnd)).trans (E_R.trans eB.symm)

end UniverseReduction

public section

/-- Pure-proof under standard Lean axioms of
`TauCeti.rickardKeller_derivedEquivalence_of_tilting`:
given a tilting complex `T ∈ K^b(proj-B)` and an `R`-algebra isomorphism `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ`,
`A` and `B` are derived Morita equivalent over `R`. -/
theorem rickardKeller_derivedEquivalence_of_tilting_proof
    (R : Type w) [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    IsDerivedMoritaEquivalent R A B :=
  ⟨derivedMoritaEquivalence_of_tilting_general R T hT φ⟩

end

end TauCeti
